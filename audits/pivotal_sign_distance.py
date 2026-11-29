"""Check sharp sign-error distances using actual ternary clauses and directed cuts."""
from itertools import combinations, product
from random import Random


def seed(d):
    """Variables are zero based. A rule (i,j,h) denotes (x_i or x_j or not x_h)."""
    if d < 2:
        raise ValueError("the signs tested are individually pivotal")
    a, b = tuple(range(3)), tuple(range(3, 6))
    n = max(6, d+2)
    o = tuple(range(6, n))
    rules = []
    for i in range(3):
        for j in range(3):
            left, right = a[i], b[j]
            if d < 4:
                heads = [a[(i+1) % 3], b[(j+1) % 3]]
                if d == 3:
                    heads.append(a[(i+2) % 3])
            else:
                heads = [h for h in range(n) if h not in (left, right)]
            rules.extend((left, right, h) for h in heads)
    if 5 <= d <= 8:
        attached_a = o[:(len(o)+1)//2]
        attached_b = o[(len(o)+1)//2:]
    elif d >= 9:
        attached_a = o[2:]
        attached_b = o[:2] + o[4:]
    else:
        attached_a, attached_b = (), ()
    for axes, attached in ((a, attached_a), (b, attached_b)):
        for t in attached:
            rules.extend((axis, t, axes[(i+1) % 3]) for i, axis in enumerate(axes))
    for h in o:
        if d >= 9:
            rules.extend((a[0], t, h) for t in [t for t in o if t != h][4:])
    assert len(set(rules)) == len(rules)
    assert all(len({i,j,h}) == 3 for i,j,h in rules)
    return n, rules


def minimum_rules(d):
    return 9*d if d <= 4 else 12*d-12 if d <= 8 else d*(d+2)


def cut(n, rules, zero_mask):
    return [u for u, (i,j,h) in enumerate(rules)
            if (zero_mask >> i) & (zero_mask >> j) & 1 and not (zero_mask >> h) & 1]


def as_rows(rules, toggles=()):
    toggles = set(toggles)
    return [(-1,-2,-3), (-4,-5,-6)] + [
        (i+1, j+1, h+1 if u in toggles else -h-1)
        for u, (i,j,h) in enumerate(rules)]


def models(rows, n):
    # Every bit position in an integer represents one complete truth assignment.
    complete = (1 << (1 << n)) - 1
    assignments = complete
    positive = [sum(1 << a for a in range(1 << n) if a >> i & 1) for i in range(n)]
    for row in rows:
        union = 0
        for lit in row:
            band = positive[abs(lit)-1]
            union |= band if lit>0 else complete ^ band
        assignments &= union
    return assignments


def verify_bounds():
    for d in range(2, 17):
        n, rules = seed(d)
        assert len(rules) == minimum_rules(d), (d, n, len(rules))
        assert len(cut(n,rules,(1 << 0) | (1 << 3))) == d
        if d <= 12:
            lowest = len(rules)
            for zeros in range((1 << n)-1):
                if zeros & 7 and zeros & 56:
                    lowest = min(lowest, len(cut(n,rules,zeros)))
            assert lowest == d, (d, lowest)
        if d >= 9:
            _, following = seed(d+1)
            assert set(rules) <= set(following)
            assert len(following)-len(rules) == 2*d+3


def check_signs_and_release():
    n, rules = seed(2)
    common = as_rows(rules)
    assert models(common,n) == 1
    assert [i for i in range(len(rules)) if models(as_rows(rules,[i]),n)] == []
    positive_pairs = {p for p in combinations(range(len(rules)),2) if models(as_rows(rules,p),n)}
    assert positive_pairs == {(i,i+1) for i in range(0,18,2)}
    signed_rows = list(product((1,-1),(2,-2),(3,-3)))
    checked = 0
    pins = [(2,5,-k) for k in (7,8,9)] + [(3,6,-k) for k in (7,8,9)]
    for subset in range(1 << 8):
        core = [row for i, row in enumerate(signed_rows) if subset >> i & 1]
        enlarged = [tuple(x+6 if x>0 else x-6 for x in row) for row in core]
        expected = models(core,3)
        for word in range(4):
            flips = [i for i in (0,1) if word >> i & 1]
            got = models(as_rows(rules,flips)+pins+enlarged,9)
            truth = bool(expected & 1) if word == 0 else bool(expected) if word == 3 else False
            assert bool(got) == truth, (core,word)
            checked += 1
    return checked


def random_truth_tests():
    rng = Random(20261129)
    checked = 0
    for _ in range(700):
        n = rng.randrange(3,9)
        rows = [tuple((x+1)*rng.choice((-1,1)) for x in rng.sample(range(n),3))
                for _ in range(rng.randrange(1,23))]
        solutions = models(rows,n)
        if not solutions:
            continue
        pivot = 0
        for i,row in enumerate(rows):
            for j in range(3):
                mod = list(row)
                mod[j] *= -1
                if not models(rows[:i]+[tuple(mod)]+rows[i+1:],n):
                    pivot += 1
        v = len({abs(x) for row in rows for x in row})
        m = len(rows)
        assert 2*v <= pivot+6*(m-pivot)
        if pivot:
            assert pivot <= m-2
        if solutions.bit_count() == 1 and n == v:
            assert pivot <= 2*(m-v-2)
        checked += 1
    return checked


if __name__ == "__main__":
    verify_bounds()
    print("Distances 2 through 12 exhausted over every guard-hitting zero set.")
    print("Compatible additions and exact rule counts checked through distance 16.")
    print("Two-switch signed DIMACS decisions checked:",check_signs_and_release())
    print("Random satisfiable proper clause multisets checked:",random_truth_tests())
