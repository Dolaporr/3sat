"""Check token lifetimes and charged return events for unsigned doubled-source histories."""
from collections import Counter, defaultdict
from itertools import permutations
from math import comb
from random import Random


def scope(*xs):
    return tuple(sorted(xs))


def moves(rows):
    for t, n in rows.items():
        if n < 2:
            continue
        for p, q, x in permutations(t):
            for r, count in rows.items():
                if count and r != t and p in r and x in r:
                    y = next(y for y in r if y not in (p, x))
                    yield p, q, x, y


def check(seed, rng, depth):
    rows = Counter(seed)
    tokens = {}
    for t, n in rows.items():
        for _ in range(n//2):
            tokens[len(tokens)] = t
    k = len(tokens)
    bound = 3*k + 2*k*comb(3*k,2)
    data = []
    introduced = set(x for r in seed for x in r)
    states = []
    for _ in range(depth):
        possible = list(moves(rows))
        if not possible:
            break
        p, q, x, y = rng.choice(possible)
        z = max(introduced) + 1
        doubled, feed = scope(p,q,x), scope(p,x,y)
        new, emitted = scope(p,q,z), scope(x,y,z)
        active = {x for t in tokens.values() for x in t}
        states.append((introduced.copy(),active))
        track = next(i for i,t in tokens.items() if t == doubled)
        data.append((p,q,x,y,z,track,new,emitted))
        tokens[track] = new
        if rows[feed] % 2 == 0:
            lost = next(i for i,t in tokens.items() if t == feed)
            del tokens[lost]
        rows[doubled] -= 2
        rows[feed] -= 1
        rows[new] = 3
        rows[emitted] = 1
        assert Counter(tokens.values()) == +Counter({t:n//2 for t,n in rows.items()})
        introduced.add(z)
    bags = [set(x for r in seed for x in r)]
    for i,(old,active) in enumerate(states):
        first = {}
        for j, event in enumerate(data[i:],i):
            for x in event[:4]:
                if x in old and x not in first:
                    first[x] = j
        charged = defaultdict(list)
        for y in first.keys() - active:
            p,_,x,tail,_,track,*_ = data[first[y]]
            assert tail == y and {p,x} <= active
            charged[scope(p,x)].append((x,track))
        for events in charged.values():
            assert len(events)==len(set(events)) and len(events)<=2*k
        assert len(first)<=bound
        bags.append(set(first) | {data[i][4]})
    for x in introduced:
        hits = [i for i,bag in enumerate(bags) if x in bag]
        assert hits==list(range(hits[0],hits[-1]+1))
    assert all(any(set(r)<=bag for bag in bags) for r,n in rows.items() if n)
    return len(data)


def main():
    rng = Random(37473)
    seed1 = [scope(1,2,3)]*3 + [scope(1,3,4),scope(1,2,5),scope(2,3,6)]
    seed2 = seed1 + [scope(1,2,4)]*3 + [scope(2,4,5)]*2
    runs = 60
    count = sum(check(seed1 if i % 2 else seed2,rng,80) for i in range(runs))
    print(f"{runs} histories, {count} applications, every future-tail charge and bag checked")


if __name__ == "__main__":
    main()
