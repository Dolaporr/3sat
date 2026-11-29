"""Finite classification of strict three-parent matching losses with a terminal-only child."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from smallest_projected_matching_loss import falsity_tables, union
from two_parents_with_terminal_only_children import parent_sets, rank


def third_parents():
    for first in parent_sets():
        if len(first) != 2:
            continue
        top = max(abs(x) for row in first for x in row)
        for shared in range(4):
            new_names = tuple(range(top + 1, top + 4 - shared))
            for common in combinations(range(1, top + 1), shared):
                for signs in product((1,-1), repeat=shared):
                    third = tuple(x * s for x,s in zip(common, signs)) + new_names
                    if third not in first:
                        yield first + [third]


@cache
def edge_masks(v):
    all_bits, lit, _ = falsity_tables(v)
    result = []
    for x,y in combinations(range(1,v+1),2):
        for sx,sy in product((1,-1), repeat=2):
            row = (sx*x,sy*y)
            result.append((row,all_bits ^ (lit[row[0]] | lit[row[1]])))
    return result


def candidates(parents, v):
    all_bits, lit, triples = falsity_tables(v)
    masks = [all_bits ^ union(lit[x] for x in row) for row in parents]
    if any(not private_mask(masks,i) for i in range(3)):
        return
    target = union(masks)
    terminal_options = [(r,m) for r,m in triples if not m & ~target]
    edges = edge_masks(v)
    for fixed_count in (1,2):
        for fixed in combinations(terminal_options,fixed_count):
            fixed_masks = [mask for _,mask in fixed]
            terminal_rejects = union(fixed_masks)
            remaining = target & ~terminal_rejects
            if not remaining:
                continue
            # Either two pivot rows with opposite colors, or three with a singleton color.
            for positive, first in edges:
                if remaining & ~first:
                    continue
                eligible = [(r,m) for r,m in edges
                            if first & m & ~terminal_rejects and not (first & m & ~target)]
                for group in combinations(eligible, 3-fixed_count):
                    negative_masks = [m for _,m in group]
                    second = union(negative_masks)
                    if remaining & ~second:
                        continue
                    if any(not (private_mask(negative_masks,i) & first & ~terminal_rejects)
                           for i in range(len(group))):
                        continue
                    if any(not (private_mask(fixed_masks,i) & ~(first & second))
                           for i in range(len(fixed))):
                        continue
                    rows = ([r for r,_ in fixed] + [(*positive,v+1)]
                            + [(*r,-v-1) for r,_ in group])
                    if len({abs(x) for r in rows for x in r})==v+1:
                        yield rows,fixed_count


def private_mask(masks, i):
    return masks[i] & ~union(m for j,m in enumerate(masks) if j != i)


def scope(row):
    return tuple(sorted(map(abs,row)))


# 1=a (the old selector), 2,3=b,c (old pair heads), 4,5=d,e (other carrier names), 6=z.
patterns = [
    [(1,4,5),(2,3,4),(2,3,6),(2,4,6)],
    [(1,4,5),(2,3,4),(2,4,6),(3,4,6)],
    [(1,4,5),(2,3,6),(2,4,6),(2,4,6)],
    [(1,4,5),(2,3,6),(2,4,6),(3,4,6)],
    [(1,4,6),(1,5,6),(2,3,4),(2,3,4)],
    [(1,4,6),(2,3,4),(2,3,4),(4,5,6)],
    [(1,4,6),(2,3,5),(2,3,5),(4,5,6)],
]
labels = {tuple(sorted(rows)):i+1 for i,rows in enumerate(patterns)}


def opposite_names(pair):
    left,right = map(set,pair)
    return {abs(x) for x in left if -x in right}


def shape(parents, children, fresh):
    multiplicity = Counter(map(scope, parents))
    repeated, = [t for t,n in multiplicity.items() if n == 2]
    carrier, = [t for t,n in multiplicity.items() if n == 1]
    shared = set(repeated) & set(carrier)
    assert len(shared)==1 and len(set(repeated) | set(carrier))==5
    assert opposite_names([r for r in parents if scope(r)==repeated]) == shared
    choices = []
    for heads in permutations(set(repeated) - shared):
        for ends in permutations(set(carrier) - shared):
            name = {x:i+1 for i,x in enumerate([*shared,*heads,*ends,fresh])}
            rows = tuple(sorted(tuple(sorted(name[abs(x)] for x in r)) for r in children))
            if rows in labels:
                choices.append((labels[rows],name))
    assert choices and len({n for n,_ in choices}) == 1
    pattern,name = choices[0]
    if pattern==3:
        kept_old, = [r for r in parents if scope(r)==carrier]
        kept_new, = [r for r in children if scope(r)==carrier]
        assert set(kept_old)==set(kept_new)
        dup, = [t for t,n in Counter(map(scope,children)).items() if n==2]
        changed = opposite_names([r for r in children if scope(r)==dup])
        assert {name[x] for x in changed} == {4}
    return pattern


def aliases(chosen, limit):
    if len(chosen) == limit:
        yield {i + 1:v for i,v in enumerate(chosen)}
        return
    for new in range(max(chosen,default=-1) + 2):
        yield from aliases(chosen+(new,),limit)


def check_aliases():
    checked = 0
    source = [(1,2,3),(1,2,3),(1,4,5)]
    for pattern, output in enumerate(patterns,1):
        for f in aliases((),5):
            f[6] = max(f.values())+1
            def image(r):
                return frozenset(f[x] for x in r)
            if any(len(image(r))!=3 for r in source+output):
                continue
            old, carrier = image(source[0]),image(source[2])
            counts = Counter(map(image,output))
            newborn = [r for r in counts if f[6] in r]
            if pattern in (1,2):
                added = image((2,3,4))
                assert len({old,carrier,added})==3 and len(newborn)==2
                assert all(r <= added | {f[6]} for r in newborn)
            elif pattern==3:
                if f[4]==f[3]:
                    assert counts[image((2,3,6))]==3
                else:
                    assert counts[image((2,4,6))]==2 and counts[image((2,3,6))]==1
            elif pattern==4:
                assert len(newborn)==3 and sum(counts[r] for r in newborn)==3
            else:
                moved, = [r for r,count in counts.items() if count==2]
                assert len({old,carrier,moved})==3 and len(newborn)==2
                assert all(r <= carrier | {f[6]} for r in newborn)
            checked += 1
    return checked


def main():
    by_shape, by_terminals = Counter(),Counter()
    for parents in third_parents():
        v = max(abs(x) for r in parents for x in r)
        old = [set(scope(r)) for r in parents]
        independent = [set(a) for k in range(1,4) for a in combinations(range(1,v+1),k)
                       if rank(old,set(a))==k]
        for rows,terminals in candidates(parents,v):
            new = [set(scope(r)) for r in rows]
            if any(rank(new,i | {v+1}) <= len(i) for i in independent):
                by_shape[shape(parents,rows,v+1)] += 1
                by_terminals[v,terminals] += 1
    assert set(by_shape)==set(range(1,8))
    assert by_terminals=={(5,1):48,(5,2):216}
    print("loss descriptions by strict unsigned pattern",dict(sorted(by_shape.items())))
    print("by (old names, terminal-only children)",dict(sorted(by_terminals.items())))
    print(check_aliases(), "proper old-name identification layouts checked")


if __name__ == "__main__":
    main()
