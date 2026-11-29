"""Exhaust arbitrary subset-omission questions and adaptive batch strategies."""

from functools import cache
from itertools import combinations
from math import prod


def can_find_hole(universe_size, range_bound, budgets):
    universe = (1 << universe_size) - 1
    ranges = tuple(r for r in range(1, universe) if r.bit_count() <= range_bound)
    # The empty and full subsets have answers independent of the range.
    questions = tuple(range(1, universe))

    @cache
    def win(possible, rounds):
        common_holes = universe
        for candidate_range in possible:
            common_holes &= ~candidate_range
        if common_holes:
            return True
        if not rounds:
            return False

        width = min(rounds[0], len(questions))
        for batch in combinations(questions, width):
            groups = {}
            for candidate_range in possible:
                replies = tuple(bool(q & ~candidate_range) for q in batch)
                groups.setdefault(replies, []).append(candidate_range)
            if all(win(tuple(group), rounds[1:]) for group in groups.values()):
                return True
        return False

    return win(ranges, budgets)


if __name__ == "__main__":
    schedules = [(), (0,), (1,), (2,), (3,), (4,), (1, 1), (2, 1), (1, 2),
                 (1, 0, 1), (1, 1, 1)]
    cases = 0
    for universe_size in range(2, 6):
        for bound in range(1, universe_size):
            for budgets in schedules:
                expected = prod(q + 1 for q in budgets) >= bound + 1
                assert can_find_hole(universe_size, bound, budgets) == expected, (
                    universe_size, bound, budgets)
                cases += 1
    print(f"Verified {cases} universe, range-bound and batch-budget combinations.")
