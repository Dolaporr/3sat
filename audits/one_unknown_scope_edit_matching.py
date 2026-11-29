"""Test unmarked scope edits and the two-pass Karp–Sipser matching construction."""
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random


def graph(scopes):
    adj = {}
    for i, row in enumerate(scopes, 1):
        adj[-i] = set(row)
        for v in row:
            adj.setdefault(v, set()).add(-i)
    return adj


def remove(adj, v):
    for u in adj[v]:
        adj[u].remove(v)
    del adj[v]


def step(adj, pivot):
    neighbors = sorted(adj[pivot])
    remove(adj, pivot)
    if not neighbors:
        return (pivot,)
    a = neighbors[0]
    if len(neighbors) == 1:
        remove(adj, a)
        return pivot, a
    assert len(neighbors) == 2
    b = neighbors[1]
    old_a = frozenset(adj[a])
    other = tuple(adj[b])
    remove(adj, b)
    for u in other:
        adj[a].add(u)
        adj[u].add(a)
    return pivot, a, b, old_a


def two_pass(original, rng):
    adj = {v: set(w) for v, w in original.items()}
    records = []
    for side in (1, -1):
        while eligible := [v for v in adj if v * side > 0 and len(adj[v]) <= 2]:
            records.append(step(adj, rng.choice(eligible)))
    assert not any(adj.values()), adj
    mate = {}
    def link(a, b):
        assert a not in mate and b not in mate
        mate[a], mate[b] = b, a
    for record in reversed(records):
        pivot = record[0]
        if len(record) == 2:
            link(pivot, record[1])
        elif len(record) == 4:
            _, a, b, old_a = record
            if a not in mate:
                link(pivot, a)
            elif mate[a] in old_a:
                link(pivot, b)
            else:
                u = mate.pop(a)
                del mate[u]
                link(u, b)
                link(pivot, a)
    assert all(v in original[u] for u,v in mate.items())
    return len(mate) // 2


def families(rng):
    base = [(1, b, c) for b, c in ((2,4),(2,5),(3,6),(3,7)) for _ in range(2)]
    yield base
    for depth, random_row in ((12, False),(15, True),(20, True)):
        scopes = list(base)
        for z in range(8, 8+depth):
            i = rng.randrange(len(scopes)) if random_row else -1
            a, p, b = scopes.pop(i)
            if random_row:
                a, p, b = rng.sample((a,p,b),3)
            scopes.extend(((a,p,z),(b,z,p)))
        yield scopes


def test_edits():
    rng = Random(20261129)
    tests = 0
    for scopes in families(rng):
        n = max(v for row in scopes for v in row)
        assert len(scopes) == n + 1
        assert two_pass(graph(scopes), rng) == n
        for i, row in enumerate(scopes):
            for position in range(3):
                for new in range(1, n+2):
                    if new in row:
                        continue
                    new_row = list(row)
                    new_row[position] = new
                    changed = list(scopes)
                    changed[i] = new_row
                    assert two_pass(graph(changed), rng) == n + (new == n+1)
                    tests += 1
    return tests


def bit_rows(adj):
    cols = sorted(x for x in adj if x > 0 and adj[x])
    return tuple(sorted(sum(1 << j for j, c in enumerate(cols) if c in row)
                        for v, row in adj.items() if v < 0 and row))


def canon(rows):
    if not rows:
        return ()
    k = max(row.bit_length() for row in rows)
    return min(tuple(sorted(sum(1 << perm[j] for j in range(k) if row & (1 << j))
                            for row in rows))
               for perm in permutations(range(k)))


def adj_from_bits(rows):
    return graph([[j+1 for j in range(row.bit_length()) if row & (1 << j)]
                  for row in rows])


@lru_cache(None)
def sinks(rows, side):
    adj = adj_from_bits(rows)
    choices = [v for v in adj if (not side or v*side > 0) and len(adj[v]) <= 2]
    if not choices:
        return frozenset((rows,))
    end = set()
    for v in choices:
        copy = {a:set(b) for a,b in adj.items()}
        step(copy, v)
        end.update(sinks(canon(bit_rows(copy)), side))
    return frozenset(end)


def test_confluence():
    checked = 0
    for rows in product(range(8), repeat=4):
        norm = canon(tuple(r for r in rows if r))
        for side in (0,1,-1):
            assert len(sinks(norm, side)) == 1
        adj = adj_from_bits(norm)
        if sinks(norm, -1) == frozenset(((),)):
            for v in adj:
                if v > 0 and len(adj[v]) <= 2:
                    copy = {a:set(b) for a,b in adj.items()}
                    step(copy,v)
                    assert sinks(canon(bit_rows(copy)), -1) == frozenset(((),))
        checked += 1
    return checked


def mu_signing(scopes):
    """Construct a signing by reversing degree-two unions, or return no tree."""
    if len(scopes) == 1:
        return [()] if not scopes[0] else None
    adj = graph(scopes)
    pivot = next((v for v in adj if v > 0 and len(adj[v]) == 2), None)
    if pivot is None:
        return None
    i, j = sorted(-r-1 for r in adj[pivot])
    remainder = [r for h, r in enumerate(scopes) if h not in (i,j)]
    contracted = (set(scopes[i]) | set(scopes[j])) - {pivot}
    signs = mu_signing(remainder + [contracted])
    if signs is None:
        return None
    merged = signs.pop()
    expanded = iter(signs)
    return [tuple([pivot if h == i else -pivot] + [x for x in merged if abs(x) in row])
            if h in (i,j) else next(expanded) for h,row in enumerate(scopes)]


def remove_row_matching(scopes, removed):
    mate = {}
    def augment(i, seen):
        for x in scopes[i]:
            if x not in seen:
                seen.add(x)
                if x not in mate or augment(mate[x], seen):
                    mate[x] = i
                    return True
        return False
    for i in range(len(scopes)):
        if i != removed:
            assert augment(i,set())
    return mate


def signed_replacements():
    from retained_parent_inventory import is_sat
    rng = Random(83622)
    base = next(families(rng))
    layouts = [base]
    for depth in (1,3):
        shape = list(base)
        for z in range(8,8+depth):
            a, p, b = rng.sample(shape.pop(rng.randrange(len(shape))),3)
            shape.extend(((a,p,z),(b,p,z)))
        layouts.append(shape)
    tested = negative = proper = 0
    for scopes in layouts:
        n = len(scopes)-1
        for i in range(len(scopes)):
            mate = remove_row_matching(scopes,i)
            for d in combinations(range(1,n+1),3):
                if set(d) == set(scopes[i]):
                    continue
                tested += 1
                modified = list(scopes)
                modified[i] = d
                # Fundamental circuit of the added row relative to the row basis.
                reached = {i}
                todo = [i]
                while todo:
                    for x in modified[todo.pop()]:
                        if mate[x] not in reached:
                            reached.add(mate[x])
                            todo.append(mate[x])
                inside = [modified[j] for j in sorted(reached)]
                signing = mu_signing(inside)
                if signing is None:
                    continue
                assert not is_sat(signing)
                assert all(is_sat(signing[:j]+signing[j+1:]) for j in range(len(signing)))
                negative += 1
                proper += len(reached) < len(modified)
                adj = graph(modified)
                while options := [v for v in adj if v>0 and len(adj[v])<=2]:
                    step(adj,rng.choice(options))
                assert not any(adj.values())
    return tested, negative, proper


if __name__ == "__main__":
    print(f"{test_edits()} single-name replacements: two passes exhausted, original-edge maximum matched")
    print(f"{test_confluence()} incidence matrices: confluence and ordered-pass exchange checked")
    print("arbitrary replacement scopes, sign-realizable negatives, proper negative subcores:", signed_replacements())
