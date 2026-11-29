"""Exact adaptive tradeoff between reading parity shares and pinned-parent SAT calls."""
from functools import lru_cache
from itertools import product
from math import inf


def effects(k,s,h):
    samples=1<<(k*s+h)
    raw=[0]*(k*s+h); queries=[0]*(1<<k); positive=0
    for v in range(samples):
        tag=1<<v
        for i in range(k*s+h):
            if (v>>i)&1:
                raw[i]|=tag
        a=sum((((v>>(i*s))&((1<<s)-1)).bit_count()%2)<<i for i in range(k))
        b=(v>>(k*s)).bit_count()%2
        if b:
            queries[a]|=tag
            positive|=tag
    return (1<<samples)-1,tuple(raw),tuple(queries),positive


def frontier(k,s,h):
    universe,raw,queries,pos=effects(k,s,h)

    @lru_cache(None)
    def solve(state,r):
        if not state&pos or not state&~pos:
            return 0
        best=inf
        if r:
            for mask in raw:
                yes,no=state&mask,state&~mask
                if yes and no:
                    best=min(best,max(solve(yes,r-1),solve(no,r-1)))
                    if best==0:
                        return 0
        for mask in queries:
            yes,no=state&mask,state&~mask
            if yes and no:
                # A YES confirms an enabled and matching pattern on the promised files.
                assert not yes&~pos
                best=min(best,1+solve(no,r))
        return best

    return [solve(universe,r) for r in range(h+1)]


def cube_effects(k):
    """On this family, any effective public cube is constant or one pattern test."""
    minimal=[]
    for a in range(1<<k):
        minimal.append(sum((1<<(2*i+((a>>i)&1))) for i in range(k)))
    bad=[w for w in range(1<<(2*k)) if any(((w>>(2*i))&3)==0 for i in range(k))]
    seen=set()
    for pins in product((False,True,None),repeat=2*k):
        def contains(w):
            return all(p is None or p==bool((w>>i)&1) for i,p in enumerate(pins))
        if not any(contains(w) for w in bad):
            hits=tuple(a for a,w in enumerate(minimal) if contains(w))
            assert len(hits)<=1
            seen.update(hits)
    assert seen==set(range(1<<k))
    return 3**(2*k)


def layout(m):
    """Each distinction is an actual minus-byte change in ten proper unit rows."""
    from itertools import combinations
    gap=40*(m+2).bit_length()
    def block(j,bit):
        mark=' ' if bit else '-'
        clones=range(5*j+1,5*j+6)
        return ''.join(' '.join(mark+str(y) for y in tri)+' 0\n' for tri in combinations(clones,3))
    rows=m*10
    base=(f'p cnf {5*m} {rows}\n'+(' '*gap).join(block(i,False) for i in range(m))).encode()
    width=12*(len(base)*8+2).bit_length()
    assert 8*gap>width
    touched=[]
    for i in range(m):
        other=(f'p cnf {5*m} {rows}\n'+(' '*gap).join(block(j,i==j) for j in range(m))).encode()
        diff={8*j+b for j,(v,w) in enumerate(zip(base,other,strict=True))
                     for b in range(8) if (v^w)>>b&1}
        words={i//width for i in diff}
        assert diff and all(words.isdisjoint(prev) for prev in touched)
        touched.append(words)
    return len(base)


if __name__=='__main__':
    cubes=sum(cube_effects(k) for k in range(1,4))
    count=0
    for k,s,h in [(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,2),
                  (2,1,1),(2,1,2),(2,1,3),(2,2,2),(2,2,3),(3,1,1),(3,1,2)]:
        actual=frontier(k,s,h)
        desired=[2**max(0,k-r//s) if r<h else 0 for r in range(h+1)]
        assert actual==desired,(k,s,h,actual,desired)
        count+=len(desired)
    bytes_checked=sum(layout(m) for m in range(1,35))
    print(f'{count} exact adaptive two-resource minimax entries; {cubes} public cubes; '
          f'{bytes_checked} bytes of packed, fixed-length proper sign blocks')
