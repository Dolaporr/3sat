"""Exhaustive short executions of a restricted-address deterministic RAM table."""

from functools import lru_cache
from itertools import combinations, product


def native(files, mem, start, steps):
    pc, r, v = start
    work = list(mem)
    used = {0, 1, r, v}
    changed = set()
    for _ in range(steps):
        if pc == 0:
            v = files[r]
            pc = 1
        elif pc == 1:
            work[r] = v
            changed.add(r)
            pc = 2
        elif pc == 2:
            pc = 3 if v == 0 else 4
        elif pc == 3:
            r = (r + 1) % 4
            pc = 0
        elif pc == 4:
            r = work[v]
            pc = 5
        else:
            r ^= v
            pc = 0
        used.update((r, v))
    return (pc, r, v), tuple(work), changed, used


@lru_cache(maxsize=None)
def compiled_key(files, initial_work, inc, xor, zero, start, steps):
    # None is an unavailable incoming word. An overwrite before a read is legal.
    pc, r, v = start
    work = list(initial_work)
    changed = set()
    for _ in range(steps):
        if pc == 0:
            v = files[r]
            pc = 1
        elif pc == 1:
            work[r] = v
            changed.add(r)
            pc = 2
        elif pc == 2:
            pc = 3 if v == zero else 4
        elif pc == 3:
            r = inc[r]
            pc = 0
        elif pc == 4:
            r = work[v]
            pc = 5
        else:
            r = xor[r][v]
            pc = 0
        if r is None or v is None:
            return None
    return (pc, r, v), tuple((i, work[i]) for i in sorted(changed))


def with_palette(files, mem, start, steps, palette):
    ranks = {value: i for i, value in enumerate(palette)}
    pc, r, v = start
    if not {0, 1, r, v}.issubset(ranks):
        return None
    key = (
        tuple(ranks.get(files[i]) for i in palette),
        tuple(ranks.get(mem[i]) for i in palette),
        tuple(ranks.get((i + 1) % 4) for i in palette),
        tuple(tuple(ranks.get(i ^ j) for j in palette) for i in palette),
        ranks[0], (pc, ranks[r], ranks[v]), steps,
    )
    reply = compiled_key(*key)
    if reply is None:
        return None
    (pc, r, v), written = reply
    work = list(mem)
    for i, new in written:
        work[palette[i]] = palette[new]
    return (pc, palette[r], palette[v]), tuple(work), {palette[i] for i, _ in written}


def main():
    palettes = [p for size in range(2, 5) for p in combinations(range(4), size)
                if 0 in p and 1 in p]
    arrays = tuple(product(range(4), repeat=4))
    checks = 0
    for files in arrays[::31]:
        for mem in arrays[::23]:
            for pc in range(6):
                for r, v in product(range(4), repeat=2):
                    for steps in (1, 4, 9):
                        observed = native(files, mem, (pc, r, v), steps)
                        for palette in palettes:
                            reply = with_palette(files, mem, (pc, r, v), steps, palette)
                            if observed[3].issubset(palette):
                                assert reply == observed[:3]
                            else:
                                assert reply is None
                            checks += 1
    files, mem = (1, 1, 1, 1), (3, 3, 3, 3)
    changed = with_palette(files, mem, (0, 0, 0), 3, (0, 1))
    assert changed is not None and changed[1] == (1, 3, 3, 3)
    assert with_palette(files, mem, (4, 0, 1), 1, (0, 1)) is None
    print(f"{checks:,} palette/clock tests; overwritten and actually consumed unavailable cells checked")


if __name__ == "__main__":
    main()
