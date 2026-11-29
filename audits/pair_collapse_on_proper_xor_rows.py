"""Check common-pair contraction, residual GF(2) solving and the CNF fallback."""

from collections import defaultdict, deque
from itertools import combinations, product


def pair_collapse(variables, rows):
    """Return a model as a bit mask, or None if the XOR system is inconsistent."""
    first = {}
    neighbors = defaultdict(list)
    for scope, rhs in rows:
        a, b, c = sorted(scope)
        assert 0 <= a < b < c < variables and rhs in (0, 1)
        for pair, tip in (((a, b), c), ((a, c), b), ((b, c), a)):
            if pair in first:
                old_tip, old_rhs = first[pair]
                edge = rhs ^ old_rhs
                neighbors[tip].append((old_tip, edge))
                neighbors[old_tip].append((tip, edge))
            else:
                first[pair] = (tip, rhs)

    component = [-1] * variables
    offset = [0] * variables
    components = 0
    for root in range(variables):
        if component[root] != -1:
            continue
        component[root] = components
        components += 1
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for u, edge in neighbors[v]:
                expected = offset[v] ^ edge
                if component[u] == -1:
                    component[u] = component[v]
                    offset[u] = expected
                    queue.append(u)
                elif offset[u] != expected:
                    return None, None

    residual = {}
    for scope, rhs in rows:
        mask = 0
        for v in scope:
            mask ^= 1 << component[v]
            rhs ^= offset[v]
        if mask in residual and residual[mask] != rhs:
            return None, components
        residual[mask] = rhs

    basis = {}
    for mask, rhs in residual.items():
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = (mask, rhs)
                break
            old_mask, old_rhs = basis[pivot]
            mask ^= old_mask
            rhs ^= old_rhs
        else:
            if rhs:
                return None, components

    representative_bits = 0
    for pivot, (mask, rhs) in sorted(basis.items()):
        if ((representative_bits & mask).bit_count() & 1) ^ rhs:
            representative_bits |= 1 << pivot
    model = sum((((representative_bits >> component[v]) & 1) ^ offset[v]) << v
                for v in range(variables))
    return model, components


def parity(model, scope):
    return sum((model >> v) & 1 for v in scope) & 1


def satisfies_cnf(model, clauses):
    return all(any(((model >> v) ^ (signs >> i)) & 1 for i, v in enumerate(scope))
               for scope, signs in clauses)


def audit_small_xor(variables, choices):
    scopes = list(combinations(range(variables), 3))
    # A word of the brute-force reference contains one bit per full assignment.
    universe = (1 << (1 << variables)) - 1
    possible = {}
    for scope in scopes:
        for rhs in (0, 1):
            possible[scope, rhs] = sum((parity(x, scope) == rhs) << x
                                       for x in range(1 << variables))
    count = 0
    for pattern in product(choices, repeat=len(scopes)):
        rows = [(scope, rhs) for scope, selected in zip(scopes, pattern) for rhs in selected]
        feasible = universe
        for row in rows:
            feasible &= possible[row]
        model, _ = pair_collapse(variables, rows)
        assert (model is None) == (feasible == 0)
        assert model is None or feasible & (1 << model)
        count += 1
    return count


def audit_cnf_fallback():
    # All physical sign choices on one proper scope, with arbitrary subsets of clauses.
    scope = (0, 1, 2)
    sat_without_xor = 0
    for subset in range(256):
        clauses = [(scope, signs) for signs in range(8) if (subset >> signs) & 1]
        rows = [(scope, 1 ^ (s.bit_count() & 1)) for scope, s in clauses]
        model, _ = pair_collapse(3, rows)
        models = [x for x in range(8) if satisfies_cnf(x, clauses)]
        if model is not None:
            assert model in models
        elif models:
            sat_without_xor += 1
    assert sat_without_xor == 224
    return sat_without_xor


def main():
    systems = audit_small_xor(4, ((), (0,), (1,), (0, 1)))
    systems += audit_small_xor(5, ((), (0,), (1,)))
    print(f"Checked {systems:,} proper XOR systems against exhaustive assignments.")

    # This four-row dependency has no two equal pairs. Only the residual solve fails.
    scopes = [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)]
    rows = list(zip(scopes, (1, 0, 0, 0)))
    assert pair_collapse(6, rows) == (None, 6)
    assert satisfies_cnf(63, [(s, 1 ^ rhs) for s, rhs in rows])

    # All tips of the first pair coalesce. The final two rows merge both anchors.
    variables = 32
    planted = 0xDA71B39F
    scopes = [(0, 1, v) for v in range(2, variables)] + [(0, 2, 3), (1, 2, 3)]
    rows = [(s, parity(planted, s)) for s in scopes]
    assert pair_collapse(variables, rows) == (planted, 1)
    print("Checked a residual inconsistency with six singleton components and a 32-to-1 collapse.")
    negatives = audit_cnf_fallback()
    print(f"All 256 one-scope CNFs checked; {negatives} are SAT with inconsistent XOR rows.")


if __name__ == "__main__":
    main()
