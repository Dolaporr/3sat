"""Exact seven-step continuations of two existing sixteen-row cyclic selector suites."""

from pathlib import Path
import subprocess
import tempfile

from seven_to_eight_systematic_cycle_clock import SUITE, cover, replay, synthesize


IMAGE = (27, 55, 83, 89, 91, 93, 103, 115, 119, 122, 123, 151, 167, 174, 183, 250)
OR_SUITE = (31, 50, 51, 52, 55, 58, 59, 63, 71, 90, 92, 95, 114, 119, 120, 122)
OR_IMAGE = (159, 178, 179, 180, 183, 122, 187, 191, 199, 218, 220, 223, 242, 247, 248, 250)


def four_affine_pieces(x):
    """Two parity tests select an affine word in five source coordinates."""
    pieces = (
        (0, 68, 62, 16, 1, 128),
        (179, 137, 243, 240, 39, 16),
        (229, 3, 213, 172, 40, 105),
        (43, 16, 10, 72, 46, 40),
    )
    branch = (x & 18).bit_count() % 2 + 2*((x & 14).bit_count() % 2)
    constant, *coefficients = pieces[branch]
    result = constant
    for position, coefficient in zip((0, 1, 2, 5, 6), coefficients):
        if x & (1 << position):
            result ^= coefficient
    return result


def two_gaps(x):
    """Insert 1 immediately before or immediately after the old high bit."""
    terms = (13, 28, 37, 41, 42, 48, 50, 52)
    lower = (x >> 6) == 0 and sum((x & mask) == mask for mask in terms) % 2 == 1
    if lower:
        return (x & 63) | 64 | ((x >> 6) << 7)
    return x | 128


def monomial_coefficients(table):
    coeff = list(table)
    for j in range(7):
        for x in range(128):
            if x & (1 << j):
                coeff[x] ^= coeff[x ^ (1 << j)]
    return coeff


def verify(census, table, source, image, degree):
    assert len(table) == 128 and len(set(table)) == 128
    assert all(0 <= y < 256 and cover(x, 7) == cover(y, 8) for x, y in enumerate(table))
    assert sum(cover(x,7) for x in range(128)) == 29
    assert sum(cover(x,8) for x in range(256)) == 47
    assert set(table[x] for x in source) == set(image)
    coef = monomial_coefficients(table)
    assert max(i.bit_count() for i, a in enumerate(coef) if a) == degree
    assert monomial_coefficients(coef) == table
    upper = synthesize(image, 7)
    assert all(replay(upper, x, 7) == cover(x, 8) for x in image)
    result = subprocess.run([str(census), '8', '3', '6', 'rows', *map(str,image)],
                            check=True, capture_output=True, text=True)
    assert 'rows=16 feasible=false ' in result.stdout, result.stdout
    print(f'Degree {degree}, exact instruction count 7. {result.stdout.strip()}')


def main():
    base = Path(__file__).with_name('small_cycle_word_ram_census.cpp')
    with tempfile.TemporaryDirectory() as tmp:
        census = Path(tmp) / 'cycle-census'
        subprocess.run(['c++', '-O3', '-std=c++20', str(base), '-o', str(census)], check=True)
        primary = [four_affine_pieces(x) for x in range(128)]
        assert [primary[x] for x in SUITE] == [
            115, 122, 151, 103, 27, 93, 123, 183, 89, 91, 174, 250, 83, 55, 167, 119,
        ]
        verify(census, primary, SUITE, IMAGE, 3)
        changed = [two_gaps(x) for x in range(128)]
        assert [changed[x] for x in OR_SUITE] == list(OR_IMAGE)
        verify(census, changed, OR_SUITE, OR_IMAGE, 4)


if __name__ == '__main__':
    main()
