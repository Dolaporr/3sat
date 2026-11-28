"""Exact clock on the 64 original six-bit masks after two gap-zero XOR insertions."""

from pathlib import Path
import subprocess
import tempfile

from seven_to_eight_systematic_cycle_clock import replay, synthesize
from small_cyclic_selector_clock import cover, subdivide


def main():
    rows = []
    for source in range(64):
        child = subdivide(source, 6, 0, 'xor')
        grandchild = subdivide(child, 7, 0, 'xor')
        assert cover(source, 6) == cover(child, 7) == cover(grandchild, 8)
        rows.append(grandchild)
    assert len(set(rows)) == 64
    program = synthesize(rows, 7)
    assert all(replay(program, r, 7) == cover(r, 8) for r in rows)
    with tempfile.TemporaryDirectory() as workspace:
        binary = Path(workspace) / 'cycle-census'
        source = Path(__file__).with_name('small_cycle_word_ram_census.cpp')
        subprocess.run(['c++', '-std=c++20', '-O3', str(source), '-o', str(binary)], check=True)
        result = subprocess.run([str(binary), '8', '3', '6', 'rows', *map(str, rows)],
                                capture_output=True, text=True, check=True)
        assert 'rows=64 feasible=false' in result.stdout, result.stdout
    print('Two successive XOR insertions on the original 64 masks give an exact eight-bit clock of seven.')


if __name__ == '__main__':
    main()
