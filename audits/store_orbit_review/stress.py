"""Exhaustive word-residue checks. Invoke from any directory."""
from collections import deque
from itertools import product
from operator import add, sub
import json
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from six_slot_store_orbits import reverse_sub

OPS = (add, sub, reverse_sub)


def walk(op, replies, starts, goal=8):
    queue = deque((p, 1 << p, [p]) for p in starts)
    seen = {(p, mask) for p, mask, _ in queue}
    best = []
    for_size = 0
    while queue:
        p, mask, path = queue.popleft()
        count = mask.bit_count()
        if count > for_size:
            best, for_size = path, count
        if count == goal:
            break
        for x in sorted(replies[p]):
            q = op(p, x) % 8
            key = q, mask | (1 << q)
            if key not in seen:
                seen.add(key)
                queue.append((*key, path + [q]))
    return for_size, best


def main():
    original, arbitrary, stamps = [], [], []
    for op in OPS:
        bounds = [0, 0, 0]
        for u, v, c in product(range(8), repeat=3):
            replies = [{0} for _ in range(8)]
            for a in {0, u, v}:
                replies[a].add(u)
            replies[c].add(v)
            bounds[0] = max(bounds[0], walk(op, replies, [0])[0])
            bounds[1] = max(bounds[1], walk(op, replies, range(8))[0])
            stamped = [{0, a} for a in range(8)]
            stamped[c].add(v)
            bounds[2] = max(bounds[2], walk(op, stamped, [0])[0])
        original.append(bounds[0]); arbitrary.append(bounds[1]); stamps.append(bounds[2])
    assert original == [5,4,7] and arbitrary == [5,5,7] and stamps == [4,2,3]
    replies = [{0} for _ in range(8)]
    for a in {0,1,2}:
        replies[a].add(1)
    replies[4].add(2)
    size, bad_start = walk(sub, replies, [4], goal=5)
    assert size == 5
    flexible = [range(8) if p < 4 else (0,) for p in range(8)]
    size, shortest = walk(reverse_sub, flexible, [0])
    assert size == len(shortest) == 8
    # Minimal also in number of distinct nonzero replies: a single constant
    # at four residues suffices. No rewriting or per-visit choices are needed.
    fixed = [{7} if p < 4 else {0} for p in range(8)]
    n, deterministic = walk(reverse_sub, fixed, [0])
    assert n == len(deterministic) == 8
    print(json.dumps(dict(native=original, arbitrary_first=arbitrary, stamp=stamps,
                          subtraction_non_native=bad_start, four_orbits=shortest, fixed_reply_path=deterministic)))


if __name__ == "__main__":
    main()
