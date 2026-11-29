"""Count permutations whose cycles separate all designated triples."""
from collections import Counter
from itertools import permutations


def add_triple(profile):
    """Insert three new labelled elements into distinct old cycles or as singletons."""
    old = Counter(profile)
    choices = (0, *old)  # zero starts a new singleton
    increments = Counter()

    def pick(used, count):
        if len(used) == 3:
            result = old.copy()
            for size in used:
                if size:
                    result[size] -= 1
                result[size + 1] += 1
            increments[tuple(sorted(result.elements()))] += count
            return
        for size in choices:
            places = size * (old[size] - used.count(size)) if size else 1
            if places:
                pick((*used, size), count * places)

    pick((), 1)
    return increments


def brute(q):
    size = 3 * q
    counts = Counter()
    for perm in permutations(range(size)):
        cycle = [-1] * size
        number = 0
        for i in range(size):
            if cycle[i] >= 0:
                continue
            j = i
            while cycle[j] < 0:
                cycle[j] = number
                j = perm[j]
            number += 1
        if all(len(set(cycle[i:i + 3])) == 3 for i in range(0, size, 3)):
            counts[number] += 1
    return counts


if __name__ == "__main__":
    profiles = {(): 1}
    for q in range(1, 7):
        updated = Counter()
        for profile, histories in profiles.items():
            for extended, ways in add_triple(profile).items():
                updated[extended] += histories * ways
        profiles = updated
        counts = Counter()
        for profile, histories in profiles.items():
            counts[len(profile)] += histories
        if q <= 3:
            assert counts == brute(q)
        print(q, sum(counts.values()), sorted(counts.items()) if q <= 3 else '')
