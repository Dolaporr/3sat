"""Check affine DIMACS digit supports and mixed 25/49 SAT verdicts with CaDiCaL."""

from functools import lru_cache
from itertools import product
from pathlib import Path
from subprocess import check_output, run

from packed_residue_dimacs import _packed_guard, parse_proper_dimacs, render_proper


WIDTH = 2
RECORDS = 25
EMPTY = b"p cnf 0 0\n"


def digits(weight):
    """Fifty logical selectors represented as 25 two-bit decimal-name records."""
    assert 0 <= weight <= WIDTH * RECORDS
    pairs, tail = divmod(weight, WIDTH)
    return (3,) * pairs + (1,) * tail + (0,) * (RECORDS - pairs - tail)


def polarity_offset(literal, offset):
    return literal + offset if literal > 0 else literal - offset


@lru_cache(maxsize=6)
def module(modulus, records, payload):
    raw = _packed_guard(payload, records, WIDTH, modulus, 10, set(), pass_index=None)
    header, body = raw.split(b"\n", 1)
    _, _, top, count = header.split()
    if modulus == 25:
        return int(top), int(count), body
    assert modulus == 49
    # Add a fixed leading decimal 1. Every original ID fits in four decimal
    # places for the width-two, 25-record test configuration.
    offset = 10_000
    assert int(top) < offset
    clauses = [tuple(polarity_offset(v, offset) for v in row) for row in parse_proper_dimacs(raw)]
    new_top = offset + int(top)
    return new_top, int(count), render_proper(clauses, new_top).split(b"\n", 1)[1]


def physical(left, right, payload=EMPTY):
    top_left, size_left, body_left = module(25, left, payload)
    top_right, size_right, body_right = module(49, right, EMPTY)
    assert top_left < 10_000 < top_right
    return f"p cnf {top_right} {size_left + size_right}\n".encode("ascii") + body_left + body_right


def recover_supports(zero, ones):
    assert len(zero) == len(ones)
    changes = iter(i for i, (a, b) in enumerate(zip(zero, ones, strict=True)) if a != b)
    supports = []
    for modulus in (25, 49):
        for _ in range(RECORDS):
            low, high = [], []
            for _ in range(modulus**2):
                first, second = next(changes), next(changes)
                assert first + 1 == second
                assert zero[first:second+1] == b"00" and ones[first:second+1] == b"11"
                high.append(first)
                low.append(second)
            supports.extend([low, high])
    assert next(changes, None) is None
    return supports


def main():
    prefix = Path(check_output(["lean", "--print-prefix"], text=True).strip())
    solver = prefix / "bin" / "cadical"
    zero = physical(digits(0), digits(0))
    ones = physical(digits(50), digits(50))
    supports = recover_supports(zero, ones)
    assert len(supports) == 100
    cases = [(0, 0), (25, 49), (25, 0), (0, 49), (5, 0), (0, 7), (5, 7), (25, 7), (50, 49)]
    # All these cases, including both SAT and UNSAT verdicts, have identical
    # low residues. Vary the positions of positive selectors within each bank.
    inputs = [(digits(a), tuple(reversed(digits(b)))) for a, b in cases]
    inputs.extend([(digits(1), digits(0)), (digits(0), (0,) * 11 + (2,) + (0,) * 13)])
    inputs.extend([((1,) * RECORDS, (2,) * RECORDS), ((2,) * RECORDS, (1,) * RECORDS)])
    for left, right in inputs:
        data = physical(left, right)
        predicted = bytearray(zero)
        for j, support in enumerate(supports):
            records = left if j < WIDTH * RECORDS else right
            bit = j % (WIDTH * RECORDS)
            if (records[bit // WIDTH] >> (bit % WIDTH)) & 1:
                for pos in support:
                    predicted[pos] ^= 1
        assert data == predicted
        a, b = sum(x.bit_count() for x in left), sum(x.bit_count() for x in right)
        status = run([solver, "-q"], input=data, capture_output=True).returncode
        expected = a % 25 == 0 and b % 49 == 0
        assert status == (10 if expected else 20), (a, b, status)
    clauses = [tuple(i * s for i, s in zip((1, 2, 3), signs)) for signs in product((-1, 1), repeat=3)]
    payload = render_proper(clauses, 3)
    assert run([solver, "-q"], input=physical(digits(25), digits(49), payload),
               capture_output=True).returncode == 20
    parse_proper_dimacs(zero)
    print(f"{len(inputs)+1} CaDiCaL verdicts; 100 disjoint digit supports of 625 or 2401 bytes each.")


if __name__ == "__main__":
    main()
