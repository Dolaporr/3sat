"""Certify the worst clocks of all verdict-preserving single fixed-gap insertions."""

from functools import cache
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from small_cyclic_selector_clock import cover, subdivide


SUITE = (21, 27, 38, 42, 51, 53, 59, 63, 82, 85, 86, 91, 92, 99, 105, 106)
BUDGETS = (5, 5, 5, 6, 6, 6, 6)
UNION_SIZES = (27, 26, 24, 28, 28, 24, 26)
# Every admissible choice of one output per input avoids one entire error set.
WRAP_EXCEPTIONS = ((82, 213, 219), (149, 91), (82, 85, 219), (21, 91), (210, 219))


def choices(gap, row):
    low = (1 << (gap + 1)) - 1
    base = (row & low) | ((row & ~low) << 1)
    return [output for output in (base, base | (1 << (gap + 1)))
            if cover(output, 8) == cover(row, 7)]


def word(row, arg):
    # 0,1,2 are registers holding the corresponding input word; 3..10 are literals.
    return (row >> (3 * arg)) & 7 if arg < 3 else arg - 3


def test(op, a, b):
    if op == "eq":
        return a == b
    if op == "ult":
        return a < b
    assert op == "slt"
    return (a ^ 4) < (b ^ 4)


def synthesize(rows, budget):
    full = (1 << len(rows)) - 1
    target = sum(1 << i for i, row in enumerate(rows) if cover(row, 8))
    guards = [[] for _ in range(8)]
    seen = [set() for _ in range(8)]
    for op, a, b in product(("eq", "ult", "slt"), range(11), range(11)):
        cut = sum(1 << i for i, row in enumerate(rows)
                  if test(op, word(row, a), word(row, b)))
        if cut == 0 or cut == full:
            continue
        for loaded in range(8):
            if any(arg < 3 and not (loaded & (1 << arg)) for arg in (a, b)):
                continue
            if cut in seen[loaded] or (full ^ cut) in seen[loaded]:
                continue
            seen[loaded].add(cut)
            guards[loaded].append((cut, op, a, b))

    @cache
    def search(active, remaining, loaded):
        if not (active & target):
            return False
        if not (active & ~target):
            return True
        if not remaining:
            return None
        for cut, op, a, b in guards[loaded]:
            yes = active & cut
            if not yes or yes == active:
                continue
            left = search(yes, remaining - 1, loaded)
            if left is None:
                continue
            right = search(active ^ yes, remaining - 1, loaded)
            if right is not None:
                return op, a, b, left, right
        for address in range(3):
            if loaded & (1 << address):
                continue
            child = search(active, remaining - 1, loaded | (1 << address))
            if child is not None:
                return address, child
        return None

    tree = search(full, budget, 0)
    assert tree is not None
    return tree


def replay(tree, row, budget):
    registers = {}
    while not isinstance(tree, bool):
        assert budget > 0
        budget -= 1
        if len(tree) == 2:
            addr, tree = tree
            registers[addr] = (row >> (3 * addr)) & 7
        else:
            op, a, b, left, right = tree
            a = registers[a] if a < 3 else a - 3
            b = registers[b] if b < 3 else b - 3
            tree = left if test(op, a, b) else right
    return tree


def check_affine_images():
    """All globally preserving affine extensions by the dihedral classification."""
    maps = set()
    for gap, start, direction in product(range(7), range(8), (1, -1)):
        table = []
        for row in range(128):
            image = subdivide(row, 7, gap, "xor")
            rotated = sum(((image >> ((start + direction * j) % 8)) & 1) << j
                          for j in range(8))
            assert cover(row, 7) == cover(rotated, 8)
            table.append(rotated)
        maps.add(tuple(table))
        rows = [table[row] for row in SUITE]
        tree = synthesize(rows, 6)
        assert all(replay(tree, row, 6) == cover(row, 8) for row in rows)
    assert len(maps) == 112
    print("All 112 globally verdict-preserving affine maps admit six direct steps.")


def main():
    census_source = Path(__file__).with_name("small_cycle_word_ram_census.cpp")
    with tempfile.TemporaryDirectory() as tmp:
        census = Path(tmp) / "cycle-census"
        subprocess.run(["c++", "-O3", "-std=c++20", str(census_source), "-o", str(census)],
                       check=True)
        for gap, budget in enumerate(BUDGETS):
            options = [choices(gap, row) for row in SUITE]
            union = [row for group in options for row in group]
            assert all(options) and len(set(union)) == len(union) == UNION_SIZES[gap]
            exceptions = WRAP_EXCEPTIONS if gap == 6 else ((),)
            for errors in exceptions:
                rows = [row for row in union if row not in errors]
                tree = synthesize(rows, budget)
                assert all(replay(tree, row, budget) == cover(row, 8) for row in rows)
            assert all(any(set(errors).isdisjoint(selection) for errors in exceptions)
                       for selection in product(*options))

            for method in ("xor", "or"):
                inherited = [subdivide(row, 7, gap, method) for row in SUITE]
                assert all(row in group for row, group in zip(inherited, options))
                result = subprocess.run([str(census), "8", "3", str(budget - 1), "rows",
                                         *map(str, inherited)], check=True,
                                        capture_output=True, text=True)
                assert "rows=16 feasible=false " in result.stdout, result.stdout
            print(f"Gap {gap}: {len(union)} allowed rows; verified ceiling {budget},"
                  " attained by XOR and OR.")
    check_affine_images()


if __name__ == "__main__":
    main()
