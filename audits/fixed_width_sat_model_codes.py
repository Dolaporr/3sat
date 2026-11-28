"""Finite arithmetic-code audit with enumerated models and simulated near-counts.

Every subset of v-bit assignments is the model set of some Boolean formula.
This simulator perturbs its exact counts to exercise the coding arithmetic.
"""

from fractions import Fraction
from math import ceil


class ModelCode:
    def __init__(self, variables, models, reverse):
        self.variables = variables
        self.models = models
        self.factor = Fraction(16 * variables + 1, 16 * variables)
        self.reverse = reverse
        root = self.estimate(0, 0)
        self.bits = 0
        while 1 << self.bits < 3 * root / 2:
            self.bits += 1
        self.grid = 1 << self.bits

    def estimate(self, prefix, depth):
        shift = self.variables - depth
        count = sum(value >> shift == prefix for value in self.models)
        if (prefix + depth + self.reverse) % 2:
            return count * self.factor
        return count / self.factor

    def split(self, prefix, depth, low, high):
        left = self.estimate(prefix * 2, depth + 1)
        right = self.estimate(prefix * 2 + 1, depth + 1)
        return low + (high - low) * left / (left + right)

    def encode(self, value):
        low, high, prefix = Fraction(0), Fraction(1), 0
        for depth in range(self.variables):
            split = self.split(prefix, depth, low, high)
            bit = (value >> (self.variables - depth - 1)) & 1
            if bit:
                low = split
            else:
                high = split
            prefix = 2 * prefix + bit
        index = ceil(self.grid * low)
        assert low <= Fraction(index, self.grid) < high
        assert high - low >= Fraction(7, 8 * len(self.models))
        return index

    def decode(self, index):
        point = Fraction(index, self.grid)
        low, high, prefix = Fraction(0), Fraction(1), 0
        for depth in range(self.variables):
            split = self.split(prefix, depth, low, high)
            if point < split:
                high, prefix = split, 2 * prefix
            else:
                low, prefix = split, 2 * prefix + 1
        return prefix


def main():
    codes = round_trips = spare_indices = thresholds = 0
    for variables in range(1, 4):
        universe = 1 << variables
        for mask in range(1 << universe):
            models = [value for value in range(universe) if mask >> value & 1]
            for threshold in range(universe):
                # Put the original relation in the upper half and a known nonempty
                # initial interval in the lower half of the augmented model set.
                augmented = (mask << universe) | ((1 << (universe - threshold)) - 1)
                assert augmented & 1
                optimal_bits = (augmented.bit_count() - 1).bit_length()
                assert (optimal_bits <= variables) == (len(models) <= threshold)
                thresholds += 1
            if not models:
                continue
            for reverse in (False, True):
                code = ModelCode(variables, models, reverse)
                optimum = (len(models) - 1).bit_length()
                assert optimum <= code.bits <= optimum + 1
                used = set()
                for value in models:
                    index = code.encode(value)
                    assert 0 <= index < code.grid and index not in used
                    assert code.decode(index) == value
                    used.add(index)
                    round_trips += 1
                assert code.decode(0) == min(models)
                assert code.decode(code.grid - 1) == max(models)
                for index in set(range(code.grid)) - used:
                    assert code.decode(index) in models
                    spare_indices += 1
                codes += 1
    print(f"{codes} codecs, {round_trips} model round trips, "
          f"{spare_indices} unused indices, {thresholds} padded count comparisons")


if __name__ == "__main__":
    main()
