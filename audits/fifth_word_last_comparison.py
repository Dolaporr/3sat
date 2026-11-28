"""Check the five-probe slice and the last-comparison, two-ALU exclusion."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

AUDITS = Path(__file__).resolve().parent
UNIT = 'two_arithmetic_results_with_unlimited_native_reads.cpp'


def aligned_kernel():
    """Apply the existing word-width patch for precisely this translation unit."""
    patch = (AUDITS / 'five-bit-aligned-native-censuses.patch').read_text()
    sections = re.split(r'(?=^--- a/)', patch, flags=re.M)
    selected = [part for part in sections if part.startswith('--- a/' + UNIT + '\n')]
    assert len(selected) == 1
    return selected[0]


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f'unexpected kernel text: {before}')
    return source.replace(before, after)


def replay(compiler, seed):
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        shutil.copy(AUDITS / UNIT, folder)
        shutil.copy(AUDITS / 'five_bit_native_planes.hpp', folder)
        subprocess.run(['patch', '--silent', '--fuzz=0', '-p1'], cwd=folder,
                       input=aligned_kernel(), text=True, check=True)
        source = (folder / UNIT).read_text()
        for old, new in [
            ('if (!satisfiable(c)) {', 'if (c != 255 && !satisfiable(c)) {'),
            ('37192 : 28855', '37191 : 28854'),
            ('  std::iter_swap(neg.begin(), std::find(neg.begin(), neg.end(), 255));', ''),
            ('threshold = 37', 'threshold = 64'),
            ('g(58241)', f'g({seed})'),
        ]:
            source = replace_once(source, old, new)
        (folder / UNIT).write_text(source)
        binary = folder / 'census'
        subprocess.run([compiler, '-O3', '-std=c++20', '-DPAD_TENTH_VARIABLE',
                        str(folder / UNIT), '-o', str(binary)], check=True)
        report = subprocess.check_output([binary], text=True).strip()
        parsed = re.fullmatch(r'0\.\.99999 of (\d+) tables, (\d+) second quick tables, '
                              r'(\d+) candidates, (\d+) blocks, (\d+) negatives', report)
        assert parsed and int(parsed[1]) == 1669 and int(parsed[5]) == 37191
        print(report)


def check_five_word_cube():
    answers = []
    for word in range(32):
        p, q, low_m, low_n, z = (word >> i & 1 for i in range(5))
        m, n = 30 + low_m, 30 + low_n
        disjoint = not (p & m or q & n)
        answers.append(disjoint and (not z or (m, n) != (31, 31)))
    assert sum(answers) == 17
    exceptional = (0, 0, 31, 31, 1)

    def accepted(row):
        p, q, m, n, z = row
        return not (p & m or q & n) and (not z or (m, n) != (31, 31))

    assert not accepted(exceptional)
    for address in (2, 3, 4):
        neighbor = list(exceptional)
        neighbor[address] -= 1
        assert accepted(neighbor)
        for positive in (0, 1):
            conflict = neighbor.copy()
            conflict[positive] = 31
            assert not accepted(conflict)
    print('32 binary word choices: 17 accepting, 15 rejecting; three positive neighbors')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', default='c++')
    parser.add_argument('--seed', type=int, default=58241)
    args = parser.parse_args()
    check_five_word_cube()
    replay(args.compiler, args.seed)
