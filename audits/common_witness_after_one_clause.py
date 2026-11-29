"""Check one common full model and the positive search budget after one split."""
from itertools import combinations, product
from functools import lru_cache

import pycosat

from asymmetric_parent_query_induction import Encoded
from raw_word_parent_query_tradeoff import effects


class Exterior:
    def __init__(self,k,s,h):
        self.k,self.s,self.h=k,s,h
        self.public=tuple(range(1,2*k+1))
        self.last=2*k;self.rows=[];self.gates=[]
        self.pairs=[(self.new(),self.new()) for _ in range(k*s+h)]
        names=[q for _,q in self.pairs]
        different=[self.gate('xor',p,q) for p,q in self.pairs]
        orientations=[self.chain('xor',names[i*s:(i+1)*s]) for i in range(k)]
        enable=self.chain('xor',names[k*s:])
        eq=[]
        for (x,y),a in zip(zip(self.public[::2],self.public[1::2]),orientations):
            eq.extend((self.gate('eq',x,a),self.gate('eq',y,-a)))
        live=self.chain('and',different+eq+[enable])
        bad=self.chain('or',[self.gate('and',-x,-y) for x,y in zip(self.public[::2],self.public[1::2])])
        result=self.gate('or',bad,live)
        self.rows.append((result,))

    def new(self):
        self.last+=1
        return self.last

    @staticmethod
    def op(op,a,b):
        return {'eq':a==b,'xor':a!=b,'or':a or b,'and':a and b}[op]

    def gate(self,op,x,y):
        z=self.new();self.gates.append((z,op,x,y))
        for a,b in product((False,True),repeat=2):
            self.rows.append((-x if a else x,-y if b else y,z if self.op(op,a,b) else -z))
        return z

    def chain(self,op,terms):
        z,*others=terms
        for u in others:
            z=self.gate(op,z,u)
        return z

    def assign(self,public,pairs):
        values=dict(zip(self.public,public))
        for (p,q),(a,b) in zip(self.pairs,pairs):
            values[p]=a;values[q]=b
        for z,op,x,y in self.gates:
            values[z]=self.op(op,literal(values,x),literal(values,y))
        return values


def literal(vals,l):
    return vals[abs(l)]==(l>0)


def allrows(clauses,values):
    return all(any(literal(values,l) for l in clause) for clause in clauses)


def witness(code,logical):
    values={i:logical[i] for i in code.public}
    for v,clones in code.blocks.items():
        for c in clones: values[c]=logical[v]
    for helper,(key,q) in code.links.items():
        values[helper]=not any(literal(values,l) for l in code.wide[key][:q])
    return values


def common_checks():
    checks=0
    for k,s,h in [(1,1,1),(1,2,2),(2,1,2),(2,2,1)]:
        e=Exterior(k,s,h);m=k*s+h
        fixed=e.assign(([True,False]*(k-1))+[False,False],[(True,True)]*m)
        assert allrows(e.rows,fixed)
        # A complete assignment to the actual proper majority/chain encoding.
        physical=Encoded(e.last,e.public,e.rows) if (k,s,h)==(1,2,2) else None
        if physical is not None:
            common=witness(physical,fixed)
            pin,aux1,aux2=(physical.new() for _ in range(3))
            oldpivots=[physical.new() for _ in range(k-1)]
            lastpivot=physical.new()
            common.update({pin:True,aux1:False,aux2:False,**{v:False for v in oldpivots}})
            commonrows=[(pin,aux1*i,aux2*j) for i,j in product((-1,1),repeat=2)]
            for i,z in enumerate(oldpivots):
                x,y=e.public[2*i:2*i+2]
                commonrows.extend([(-pin,x,z),(-z,x,y)])
            x,y=e.public[-2:]
            before=commonrows+[(pin,x,y)]
            after=commonrows+[(-pin,x,lastpivot),(-lastpivot,x,y)]
            assert allrows(physical.rows+before,common)
        for shares in product((0,1),repeat=m):
            units=[(e.pairs[i][bit],) for i,bit in enumerate(shares)]
            assert allrows(units,fixed)
            if physical is not None:
                changing=[c for (v,) in units for c in combinations(physical.blocks[v],3)]
                assert allrows(changing,common)
            a=[sum(shares[i*s:(i+1)*s])%2 for i in range(k)]
            p=[v for side in a for v in (bool(side),not side)]
            b=sum(shares[k*s:])%2
            live=e.assign(p,[(not r,bool(r)) for r in shares])
            assert allrows(e.rows+units,live)==bool(b)
            for w in product((False,True),repeat=2*k):
                pins=[(v if val else -v,) for v,val in zip(e.public,w)]
                valid=pycosat.solve(e.rows+units+pins)!='UNSAT'
                want=any(not(x or y) for x,y in zip(w[::2],w[1::2])) or (bool(b) and list(w)==p)
                assert valid==want
                checks+=1
            if physical is not None and b:
                change=witness(physical,live)
                change.update({pin:True,aux1:False,aux2:False,**{v:not p[2*i] for i,v in enumerate(oldpivots)}})
                change[lastpivot]=not p[-2]
                assert allrows(physical.rows+after+changing,change)
                assert sum(common[v]!=change[v] for pair in e.pairs for v0 in pair
                           for v in physical.blocks[v0])>=3*m
    return checks


def minimax(group_sizes):
    n=sum(group_sizes)
    cache=0
    for parities in product((0,1),repeat=len(group_sizes)):
        rows=[]
        for v in range(1<<n):
            offset=0; p=[]
            for size in group_sizes:
                p.append(((v>>offset)&((1<<size)-1)).bit_count()%2)
                offset+=size
            if tuple(p)==parities: rows.append(v)
        @lru_cache(None)
        def solve(xs):
            if len(xs)==1: return 0
            options=[]
            for j in range(n):
                one=tuple(x for x in xs if x>>j&1); zero=tuple(x for x in xs if not(x>>j&1))
                if one and zero: options.append(max(solve(one),solve(zero)))
            return 1+min(options)
        assert solve(tuple(rows))==n-len(group_sizes)
        cache+=1
    return cache


def tradeoff(k,s,h):
    """Exact worst-case number of equality queries needed to recover all shares on positives."""
    _,raw,queries,positive=effects(k,s,h)
    inf=1000
    @lru_cache(None)
    def solve(state,budget):
        if not state&(state-1): return 0
        best=inf
        if budget:
            for mask in raw:
                x,y=mask&state,state&~mask
                if x and y:
                    best=min(best,max(solve(x,budget-1),solve(y,budget-1)))
        for mask in queries:
            x,y=mask&state,state&~mask
            if x and y:
                best=min(best,1+max(solve(x,budget),solve(y,budget)))
        return best
    minimum=k*(s-1)+h-1
    for r in range(minimum+k+1):
        desired=inf if r<minimum else (1<<max(0,k-r+minimum))-1
        assert solve(positive,r)==desired,(k,s,h,r,solve(positive,r),desired)
    return minimum+k+1


if __name__=='__main__':
    count=sum(minimax(sizes) for sizes in [(1,1),(1,2),(2,2),(2,3),(2,2,2),(1,2,3),(3,3,1)])
    frontier=sum(tradeoff(*v) for v in [(1,1,1),(1,1,3),(1,2,2),(1,3,2),
                                         (2,1,1),(2,1,2),(2,2,1),(2,2,2),(3,1,2)])
    print(f'{frontier} exact mixed positive search frontiers, {common_checks()} complete logical projections; full physical common model '
          f'for all 16 proper compiled exteriors at (1,2,2); {count} exact parity-fiber recovery budgets')
