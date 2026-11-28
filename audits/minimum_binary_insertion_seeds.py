"""Check shortest inverse histories with and without a regular seed requirement."""
from itertools import product

from binary_neighbor_insertion_languages import expressions


def shorter(word, mask):
    for i in range(1, len(word) - 1):
        triple = (word[i-1] << 2) | (word[i] << 1) | word[i+1]
        if mask >> triple & 1:
            yield word[:i] + word[i+1:]


def parity_seed(word):
    return sum(word) % 2 == 0


def by_gaps(word, regs):
    # For this finite audit a direct interval recurrence is independent of the
    # reverse-history recurrence. Keep the parity of the emitted old letters.
    edges = ''.join('acdb'[2*a+b] for a, b in zip(word, word[1:]))
    dp = [{word[0]: (word[0],)}] + [{} for _ in word[1:]]
    for j in range(1, len(word)):
        for i in range(j):
            if regs[2*word[i] + word[j]].fullmatch(edges[i:j]):
                for parity, prefix in dp[i].items():
                    new = parity ^ word[j]
                    if new not in dp[j] or len(prefix) + 1 < len(dp[j][new]):
                        dp[j][new] = prefix + (word[j],)
    return dp[-1]


def main():
    count = 0
    counterexample = None
    for mask in range(256):
        regs = expressions(mask)
        best = {}
        for n in range(2, 10):
            for word in product(range(2), repeat=n):
                parity = sum(word) % 2
                result = {parity: len(word)}
                for prev in shorter(word, mask):
                    for key, cost in best[prev].items():
                        result[key] = min(result.get(key, n+1), cost)
                best[word] = result
                found = by_gaps(word, regs)
                assert {k: len(v) for k, v in found.items()} == result
                assert all(parity_seed(v) == (k == 0) for k, v in found.items())
                if counterexample is None:
                    greedy = word
                    while (nxt := next(shorter(greedy, mask), None)) is not None:
                        greedy = nxt
                    if len(greedy) != min(result.values()):
                        counterexample = (mask, word, greedy, min(result.values()))
                count += 1
    # How long can an irreducible word be? Each extra symbol advances one
    # pair state. A four-edge path among four states already contains a cycle.
    histogram = {}
    for mask in range(256):
        states = set(range(4))
        for extra in range(4):
            states = {(state % 2) * 2 + bit for state in states for bit in range(2)
                      if not (mask >> (2*state + bit) & 1)}
            if not states:
                bound = 2 + extra
                break
        else:
            bound = 'unbounded'
        histogram[bound] = histogram.get(bound, 0) + 1
    assert histogram == {2: 1, 3: 12, 4: 18, 5: 8, 'unbounded': 217}
    print(f'{count} shortest-ancestor checks for all 256 relations; example defeating leftmost deletion:', counterexample)


if __name__ == '__main__':
    main()
