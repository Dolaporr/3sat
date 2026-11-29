"""Check the optimal pinned-parent query count and two-private-name compiler."""
from functools import lru_cache
from itertools import combinations, product
from random import Random

import pycosat


def subcubes(d):
    return [sum(1<<x for x in range(1<<d)
                if all(v==2 or v==(x>>i)&1 for i,v in enumerate(q)))
            for q in product(range(3),repeat=d)]


def minimax(candidates, queries, target):
    @lru_cache(None)
    def cost(rows):
        if len({bool(s&target) for s in rows})<=1:
            return 0
        options=[]
        for q in queries:
            yes=tuple(s for s in rows if s&q)
            no=tuple(s for s in rows if not s&q)
            if yes and no:
                options.append(1+max(cost(yes),cost(no)))
        return min(options)
    return cost(tuple(sorted(candidates)))


def cover_cost(B,R,queries):
    safe=[q&B for q in queries if q&B and not (q&B&~R)]
    @lru_cache(None)
    def solve(m):
        if m==0:
            return 0
        t=m&-m
        return 1+min(solve(m&~q) for q in safe if q&t)
    return solve(R)


def adaptive_checks():
    count=0
    for d in (1,2,3):
        queries=subcubes(d)
        sets=1<<(1<<d)
        for B in range(sets):
            R=B
            while True:
                if d<3:
                    candidates=[s for s in range(sets) if s&~B==0]
                else:
                    bad=B&~R
                    candidates=[bad]+[bad|(1<<x) for x in range(1<<d) if R>>x&1]
                assert minimax(candidates,queries,R)==cover_cost(B,R,queries)
                count+=1
                if not R: break
                R=(R-1)&B
    return count


class Encoded:
    """All old logical variables are private five-clone majorities at this level."""
    def __init__(self,n,public,logical):
        self.public=set(public)
        self.rows=[]
        self.last=max(public,default=0)
        self.blocks={v:tuple(self.new() for _ in range(5)) for v in range(1,n+1)}
        self.owner={c:v for v,block in self.blocks.items() for c in block}
        self.links={}
        self.wide=[]
        for v in self.public:
            for a,b in combinations(self.blocks[v],2):
                self.rows.extend([(-v,a,b),(v,-a,-b)])
        for clause in logical:
            assert 1<=len(clause)<=3 and len({abs(x) for x in clause})==len(clause)
            triples=[list(combinations([c if l>0 else -c for c in self.blocks[abs(l)]],3)) for l in clause]
            for interleaved in product(*triples):
                self.write_wide(sum(interleaved,()))
        assert all(len(row)==3 and len({abs(l) for l in row})==3 for row in self.rows)

    def new(self):
        self.last+=1
        return self.last

    def write_wide(self,clause):
        n=len(clause)
        if n==3:
            self.rows.append(clause)
            return
        chain=len(self.wide);self.wide.append(clause)
        helper={j:self.new() for j in range(2,n-1)}
        for j,z in helper.items():
            self.links[z]=(chain,j)
        self.rows.append((clause[0],clause[1],helper[2]))
        for j in range(2,n-2):
            self.rows.append((-helper[j],clause[j],helper[j+1]))
        self.rows.append((-helper[n-2],clause[-2],clause[-1]))

    def obligations(self,pins):
        groups=[]; chains={}
        for v,b in pins.items():
            if v in self.owner:
                groups.append((v if b else -v,))
            else:
                chain,pos=self.links[v]
                chains.setdefault(chain,[]).append((pos,b))
        for chain,marks in chains.items():
            clause=self.wide[chain]
            bounds=[(0,True),*sorted(marks),(len(clause),False)]
            groups.extend(clause[i:j] for (i,a),(j,b) in zip(bounds,bounds[1:]) if a and not b)
        assert len(groups)<=len(pins)
        return groups

    def sat(self,pins):
        return pycosat.solve(self.rows+[(v if b else -v,) for v,b in pins.items()])!='UNSAT'


def compatible(groups,owner,x):
    for candidate in product(*groups):
        signed=set(candidate)
        if any(-v in signed for v in signed):
            continue
        wrong=[owner[abs(v)] for v in signed if owner[abs(v)] in x and (v>0)!=x[owner[abs(v)]]]
        if len(set(wrong))==len(wrong):
            return True
    return False


def is_literal(mask,p):
    universe=(1<<(1<<p))-1
    return mask in {0,universe,*[sum(1<<w for w in range(1<<p) if bool(w>>i&1)==b)
                                for i in range(p) for b in (False,True)]}


def obligation_checks():
    # Two public blocks and one hidden block with two coordinates in each.
    owner={i:(i+1)//2 for i in range(1,7)}
    literals=[sign*i for i in owner for sign in (-1,1)]
    sets=[(i,) for i in literals]+list(combinations(literals,2))
    xs=[{1:bool(i&1),2:bool(i&2)} for i in range(4)]
    for a,b in product(sets,sets):
        mask=sum(1<<i for i,x in enumerate(xs) if compatible((a,b),owner,x))
        assert is_literal(mask,2)
    return len(sets)**2


def robust_checks():
    rng=Random(9853); checks=0
    for ternary,trials in [(False,90),(True,16)]:
        n=4 if ternary else 3
        grid=[{1:bool(i&1),2:bool(i&2)} for i in range(4)]
        # B={00}, a=(1,0). The third logical variable secretly enables a.
        body=[(-2,),(-1,3) if not ternary else (-1,3,4)]
        if ternary: body.append((-4,))
        models={bit:Encoded(n,(1,2),body+[(3 if bit else -3,)]) for bit in (False,True)}
        template=models[False]
        assert models[True].links==template.links and models[True].wide==template.wide
        private=list(template.owner)+list(template.links)
        queries=[{}]
        for x,y in combinations(template.blocks[1][:3],2):
            queries.extend([{x:False,y:False},{x:True,y:True},{x:False,y:True}])
        for marks in list(template.links)[:4]:
            queries.append({marks:False}); queries.append({marks:True})
        for _ in range(trials):
            pins=rng.sample(private,2)
            queries.append({v:rng.choice((False,True)) for v in pins})
        for pins in queries:
            groups=template.obligations(pins)
            comp=[compatible(groups,template.owner,x) for x in grid]
            assert is_literal(sum(1<<i for i,r in enumerate(comp) if r),2)
            for b,model in models.items():
                for i,x in enumerate(grid):
                    desired=(not x[2] and (not x[1] or b))
                    assert model.sat({**x,**pins}) == (desired and comp[i])
                    checks+=1
    return checks


def growth():
    for k in range(1,8):
        hard=[tuple(bit if j%2 else not bit for j,bit in enumerate(
               s for s in signature for _ in range(2))) for signature in product((False,True),repeat=k)]
        assert len(set(hard))==2**k
        for a,b in combinations(hard,2):
            assert any(not(a[2*i] and b[2*i]) and not(a[2*i+1] and b[2*i+1]) for i in range(k))
    for p,x,y in product((False,True),repeat=3):
        for edit in (False,True):
            projected=any(((p!=edit) or x or t) and (not t or x or y) for t in (False,True))
            assert projected==((p!=edit) or x or y)


def witness_circuit(k, pattern, bit):
    """Disjoint-source gates. Equality uses four ternary rows with balanced input signs."""
    public=tuple(range(1,2*k+1))
    params=tuple(range(2*k+1,4*k+1))
    switch=4*k+1; last=switch
    rows=[(v if value else -v,) for v,value in zip(params,pattern,strict=True)]
    rows.append((switch if bit else -switch,))

    def gate(op,x,y):
        nonlocal last
        last+=1
        z=last
        if op=='and':
            rows.extend([(-x,-y,z),(x,-z),(y,-z)])
        elif op=='or':
            rows.extend([(x,y,-z),(-x,z),(-y,z)])
        else:
            assert op=='eq'
            for a,b in product((False,True),repeat=2):
                rows.append((-x if a else x,-y if b else y,z if a==b else -z))
        return z

    def combine(op,inputs):
        r,*tail=inputs
        for x in tail:
            r=gate(op,r,x)
        return r

    zero=combine('or',[gate('and',-public[2*i],-public[2*i+1]) for i in range(k)])
    same=combine('and',[gate('eq',x,a) for x,a in zip(public,params)])
    result=gate('or',zero,gate('and',same,switch))
    rows.append((result,))
    return last,public,rows


def predicted_imbalance(k,pattern,bit):
    n,_,rows=witness_circuit(k,pattern,bit)
    weighted=[0]*(n+1)
    for row in rows:
        for l in row:
            weighted[abs(l)]+=(1 if l>0 else -1)*6*10**(len(row)-1)
    return 5*sum(map(abs,weighted))+3*k+abs(4-k)


def scrambled_transport_checks():
    rng=Random(5377)
    total=0
    for k in range(1,13):
        base=predicted_imbalance(k,(False,)*(2*k),False)
        for t in range(18):
            pattern=tuple(rng.choice((False,True)) for i in range(2*k))
            for bit in (False,True):
                expected=base-60*bit
                assert predicted_imbalance(k,pattern,bit)==expected
                if k<=3 and t==0:
                    n,public,logical=witness_circuit(k,pattern,bit)
                    code=Encoded(n,public,logical)
                    p,a,c=(code.new() for _ in range(3))
                    for signs in product((-1,1),repeat=2):
                        code.rows.append((p,a*signs[0],c*signs[1]))
                    for x,y in zip(public[::2],public[1::2]):
                        tvar=code.new()
                        code.rows.extend([(-p,x,tvar),(-tvar,x,y)])
                    assert len(code.rows)==87262*k+24
                    signs=[rng.choice((-1,1)) for _ in range(code.last+1)]
                    ids=list(range(1,code.last+1));rng.shuffle(ids);ids.insert(0,0)
                    balance=[0]*(code.last+1)
                    rng.shuffle(code.rows)
                    for row in code.rows:
                        shift=rng.randrange(3)
                        for l in row[shift:]+row[:shift]:
                            balance[ids[abs(l)]]+=(1 if l>0 else -1)*signs[abs(l)]
                    assert sum(map(abs,balance))==expected
                total+=1
    return total


if __name__=='__main__':
    growth()
    print(f"{adaptive_checks()} adaptive minimax/relative-cover checks, "
          f"{obligation_checks()} two-obligation leak shapes, "
          f"{robust_checks()} proper-CNF/private-pin PicoSAT projections; "
          f"{scrambled_transport_checks()} sign-imbalance checks, including six full scrambled physical files; "
          "one-row split and doubling through seven pairs")
