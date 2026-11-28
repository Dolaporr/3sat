"""Exhaust arbitrary ternary CNF encodings of parity on seven visible bits.

Optionally supply the path to an LRAT-capable CaDiCaL executable. The synthesis
permits every width-three clause containing at least one auxiliary, unlimited
clauses, arbitrary auxiliary interpretations and multiple witnesses. Shorter
clauses can be padded on unused positions by using both signs. A visible-only
nontrivial clause cannot hold on even parity when there are more than three
visible positions. The all-zero even input can choose the all-zero witness
after complementing auxiliary variables.
"""

import argparse
import itertools
import shutil
from pathlib import Path
import subprocess
import tempfile

from seven_terminal_theta_audit import checked_refutation


def matching_values(width, positions, values):
    mask = sum(1 << i for i in positions)
    pattern = sum(bit << i for i, bit in zip(positions, values))
    return [word for word in range(1 << width) if word & mask == pattern]


def synthesis(visible, auxiliary):
    """Choose forbidden cubes, cover every odd (x,z), and give each even x a z."""
    assert visible > 3
    clauses = []
    witnesses = {}
    odd = {}
    last = 0
    for x in range(1 << visible):
        if x.bit_count() % 2 == 0:
            row = list(range(last + 1, last + 1 + (1 << auxiliary)))
            last = row[-1]
            witnesses[x] = row
            clauses.append(row)
        else:
            for z in range(1 << auxiliary):
                odd[x, z] = []
    clauses.append([witnesses[0][0]])
    selection = {}
    for k in range(3):
        for inputs in itertools.combinations(range(visible), k):
            for hidden in itertools.combinations(range(auxiliary), 3 - k):
                positions = inputs + tuple(visible + j for j in hidden)
                for bits in itertools.product((0, 1), repeat=3):
                    last += 1
                    selection[positions, bits] = last
                    xs = matching_values(visible, inputs, bits[:k])
                    zs = matching_values(auxiliary, hidden, bits[k:])
                    for x in xs:
                        for z in zs:
                            if x in witnesses:
                                clauses.append([-last, -witnesses[x][z]])
                            else:
                                odd[x, z].append(last)
    clauses.extend(odd.values())
    return last, clauses, witnesses, selection


def check_chain(visible):
    """Evaluate the chain encoding inside the same unrestricted synthesis."""
    h = visible - 3
    _, clauses, witnesses, selection = synthesis(visible, h)
    xors = [(0, 1, visible)]
    xors.extend((visible + j - 1, j + 1, visible + j) for j in range(1, h))
    xors.append((visible + h - 1, visible - 2, visible - 1))
    triples = {tuple(sorted(triple)) for triple in xors}
    chosen = {label for (positions, bits), label in selection.items()
              if positions in triples and sum(bits) % 2 == 1}
    assert len(chosen) == 4 * (visible - 2)
    for x, row in witnesses.items():
        z = sum((((x & ((1 << (j + 2)) - 1)).bit_count() % 2) << j)
                for j in range(h))
        chosen.add(row[z])
    assert all(any((abs(lit) in chosen) == (lit > 0) for lit in clause)
               for clause in clauses)


def light_faces(hidden, weight):
    """Every vertex must have a face whose load plus codimension is at most three."""
    vertices = range(1 << hidden)
    faces = [(mask, [u for u in vertices if u & mask == 0])
             for mask in vertices if mask.bit_count() <= 3]
    return all(any(sum(weight[z ^ u] for u in offsets) + mask.bit_count() <= 3
                   for mask, offsets in faces) for z in vertices)


def check_neighbor_cubes():
    count = 0
    for labels in itertools.combinations_with_replacement(range(8), 7):
        weight = [labels.count(z) for z in range(8)]
        assert not light_faces(3, weight)
        count += 1
    assert count == 3432
    # A double witness in a total-eight distribution has a private coordinate.
    # Translate it to 1000. All six remaining weights are on the opposite face.
    normalized = 0
    for labels in itertools.combinations_with_replacement(range(8), 6):
        weight = [labels.count(z) for z in range(8)] + [2] + [0] * 7
        assert not light_faces(4, weight)
        normalized += 1
    assert normalized == 1716

    # The signed four-cycle gives an OR of eight visible bits with four
    # auxiliaries. Every one of its eight binary clauses can be the unique
    # violation. The resulting eight witnesses satisfy the face test.
    failed = {}
    signs = (0, 0, 0, 1)
    for z in range(16):
        violations = []
        for i, sign in enumerate(signs):
            left, right = (z >> i) & 1, (z >> ((i + 1) % 4)) & 1
            if left ^ right != sign:
                violations.append((i, left))
        if len(violations) == 1:
            failed[violations[0]] = z
    assert len(failed) == len(set(failed.values())) == 8
    assert light_faces(4, [int(z in failed.values()) for z in range(16)])


def default_solver():
    executable = shutil.which('cadical')
    if executable:
        return executable
    elan = shutil.which('elan')
    if elan:
        root = Path(__file__).resolve().parents[1]
        toolchain = subprocess.run([elan, 'which', 'lean'], cwd=root,
                                   text=True, capture_output=True)
        if toolchain.returncode == 0:
            bundled = Path(toolchain.stdout.strip()).with_name('cadical')
            if bundled.is_file():
                return str(bundled)
    raise RuntimeError('Supply the path to an LRAT-capable CaDiCaL executable.')


def run(solver):
    check_neighbor_cubes()
    # Check the same width with three auxiliaries on six visible positions,
    # and the matching positive seven-position construction with four.
    check_chain(6)
    check_chain(7)
    variables, clauses, witnesses, selection = synthesis(7, 3)
    assert (variables, len(clauses), len(witnesses), len(selection)) == (
        1192, 44097, 64, 680)
    with tempfile.TemporaryDirectory() as folder:
        formula = Path(folder) / 'parity.cnf'
        proof = Path(folder) / 'parity.lrat'
        with formula.open('w') as out:
            print('p cnf', variables, len(clauses), file=out)
            for clause in clauses:
                print(*clause, 0, file=out)
        result = subprocess.run([solver, '-q', '--plain', '--lrat', '--no-binary',
                                 str(formula), str(proof)], capture_output=True)
        if result.returncode != 20:
            raise RuntimeError((result.returncode, result.stdout, result.stderr))
        checked_refutation(clauses, proof)
    print('Checked 3432 seven-neighbor histograms and 1716 normalized eight-neighbor double-witness cases.')
    print('Checked chains for (6,3) and (7,4).')
    print('Checked the (7,3) LRAT refutation: 680 clause choices, '
          '1192 variables, 44097 constraints.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run the certificate checks with Python assertions enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cadical', nargs='?', help='LRAT-capable CaDiCaL executable')
    run(parser.parse_args().cadical or default_solver())
