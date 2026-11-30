"""Properties of LOAD traces and the shared-marker cut model."""
from math import gcd


def residue_mask(trace):
    return sum(1 << a for a in {address % 8 for address, _ in trace})


def marker_ideal(marker):
    return tuple(range(0, 8, gcd(marker, 8)))
