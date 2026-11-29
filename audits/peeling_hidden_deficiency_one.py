"""Check scope contraction, original-leaf matching and arbitrary sign edits.

The reference stores live scopes as dictionaries of original occurrence
representatives. The manuscript gives a deterministic meld bound for tries.
"""
from random import Random
from support_paths_for_matched_clauses import brute, search, tree_clauses


def peel(rows, rng):
    n = len(rows)
    active = {i:{abs(lit):i for lit in row} for i,row in enumerate(rows)}
    history = {}
    while len(active)>1:
        incident = {}
        for comp, scope in active.items():
            for v in scope:
                incident.setdefault(v, []).append(comp)
        choices = [v for v, comps in incident.items() if len(comps)==2]
        if not choices:
            return None
        pivot = rng.choice(choices)
        left,right = incident[pivot]
        sl,sr = active.pop(left),active.pop(right)
        node = n+len(history)
        history[node] = (left,right,pivot,sl[pivot],sr[pivot])
        merged = sl | sr
        del merged[pivot]
        active[node] = merged
    if not active or any(next(iter(active.values()))):
        return None
    root = next(iter(active))
    preorder = {}
    clock = 0
    def visit(node):
        nonlocal clock
        start = clock
        if node<n:
            clock += 1
        else:
            l,r,*_ = history[node]
            visit(l)
            visit(r)
        preorder[node] = (start,clock)
    visit(root)
    unused = rng.randrange(n)
    owner = {}
    def assign(node, reserved):
        if node<n:
            assert node==reserved
            return
        l,r,p,pl,pr = history[node]
        if preorder[l][0] <= preorder[reserved][0] < preorder[l][1]:
            owner[p] = pr
            assign(l,reserved)
            assign(r,pr)
        else:
            owner[p] = pl
            assign(l,pl)
            assign(r,reserved)
    assign(root,unused)
    assert set(owner.values()) == set(range(n))-{unused}
    assert all(any(abs(lit)==v for lit in rows[i]) for v,i in owner.items())
    return owner,unused


def signed_decision(rows, owner, unused):
    base = {name:next(lit>0 for lit in rows[idx] if abs(lit)==name) for name,idx in owner.items()}
    def flip(lit):
        return -abs(lit) if (lit>0)==base[abs(lit)] else abs(lit)
    support = {name:tuple(flip(lit) for lit in rows[idx] if abs(lit)!=name) for name,idx in owner.items()}
    return search(support,[tuple(map(flip,rows[unused]))],len(owner))!='no'


def main():
    rng=Random(9161)
    choices=0
    for k in range(110):
        rows=list(tree_clauses({}))
        for fresh in range(8,8+rng.randrange(0,4)):
            idx=rng.randrange(len(rows)); row=list(rows.pop(idx));rng.shuffle(row)
            a,b,c=row
            rows.extend(((a,b,fresh),(a,c,-fresh)))
        for _ in range(10):
            shuffled=list(rows)
            rng.shuffle(shuffled)
            changed=[tuple(-lit if rng.randrange(2) else lit for lit in row)
                     for row in shuffled]
            found=peel(changed,rng)
            assert found is not None
            assert signed_decision(changed,*found)==brute(changed,len(shuffled)-1)
            choices+=1
        assert not signed_decision(rows,*peel(rows,rng))
    # Arbitrary non-skeleton formulas exercise detection and the fallback marker.
    miscellaneous = 0
    for _ in range(1000):
        n=rng.randrange(3,9)
        rows=[tuple(v if rng.randrange(2) else -v for v in rng.sample(range(1,n+1),3))
              for _ in range(n+1)]
        found=peel(rows,rng)
        if found is not None:
            assert signed_decision(rows,*found)==brute(rows,n)
            miscellaneous+=1
    print(choices,'random sign-edited histories and 110 original negative files checked;',miscellaneous,
          'additional graphs yielded a certified near-perfect matching.')


if __name__=='__main__':
    main()
