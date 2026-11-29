"""Check persistent bank reuse, every monotone local clock step, and frozen rows."""
from itertools import product
from collections import Counter, defaultdict, deque
from random import Random

from strict_three_parent_hub import History
from balanced_programmable_circuit_history import cube, names, pair, satisfy, truth
from three_parent_programming import same


# Positions (p,Y,X) (X,Y,Z) (X,Y,Z), numbered from zero.
OR = {(1,1):(5,8,7), (1,-1):(7,), (-1,1):(2,3,5,6,8,7), (-1,-1):(2,3,6,7)}
CHECK = {1:(2,8,7), -1:(3,6,8,7)}


def leaf_flip(f, leaves, old_names, name):
    """Flip all current original copies; keep future multiplicity at most two."""
    todo = [row for row in leaves if name in map(abs,row)]
    for row in todo:
        a = next(x for x in row if abs(x)==name)
        others = [x for x in row if x != a]
        b = next((x for x in others if abs(x) not in old_names),others[0])
        c = next(x for x in others if x != b)
        t = f.fresh()
        new = [(-a,b,t),(-t,b,c)]
        assert names([row]) == (names(new)-{t})
        f.step([row],new)
        leaves.remove(row)
        leaves.extend(new)
    assert 1 <= len(todo) <= 2


def program(f, p, x, y, z, schedule):
    groups = [[(-p,y,-x)], [(x,y,z)], [(x,y,-z)]]
    ordered = [(abs(i), names(group)) for group in groups for i in group[0]]
    for k in schedule:
        name,original = ordered[k]
        leaf_flip(f,groups[k//3],original,name)
    return [same(r) for group in groups for r in group]


class Stages(History):
    def __init__(self):
        super().__init__()
        self.p,self.c,self.d,k,l,bp,bc = [self.fresh() for _ in range(7)]
        p,c,d=self.p,self.c,self.d
        self.bridges={p:(p,d,bp),c:(c,d,bc)}
        self.dispatch={p:self.fresh(),-p:self.fresh()}
        self.add(cube(p,k,l)+pair(p,c,d)+pair(-p,c,d)+list(self.bridges.values()))
        for a,t in self.dispatch.items():
            self.add(pair(a,c,t))
        self.frozen=[]
        self.observe=lambda f:None

    def step(self, old, new):
        super().step(old,new)
        assert Counter(self.frozen) <= Counter(self.rows)
        self.observe(self.rows)

    def append(self,n,source):
        p,c,d=self.p,self.c,self.d
        raw,selector,contact,bank={},{},{},{}
        for a,size in [(p,n),(-p,2*len(source))]:
            bank[a]=[]
            for _ in range(size):
                x,_,raw_x=self.emit(a,c,d)
                bank[a].append(x)
                raw[x]=raw_x
            for x in bank[a]:
                t=self.dispatch[a]
                contact[x]=self.outside(a,c,t)
                selector[x]=t
                self.dispatch[a]=self.swap(c,a,t,x)
        xs,ys=bank[p],bank[-p]

        def route(a,b,t,hub,z,first):
            self.use_contact(a,b,t,hub,first)
            self.bridges[hub]=self.use_contact(a,b,hub,d,self.bridges[hub])
            raw[z]=self.use_contact(a,b,d,z,raw[z])

        def block(x,y,z):
            route(-p,y,selector[y],c,x,contact[y])
            t=selector[x]
            link=self.outside(x,p,t)
            selector[x]=self.swap(p,x,t,y)
            route(x,y,t,p,z,link)
            return x,y,z

        def sign(i):
            return 1 if i>0 else -1

        requests=[]
        for i,(a,b,cc) in enumerate(source):
            u,v=ys[2*i:2*i+2]
            requests.append((block(xs[abs(a)-1],u,xs[abs(b)-1]), OR[sign(a),sign(b)]))
            requests.append((block(xs[abs(cc)-1],v,u), CHECK[sign(cc)]))
        self.honest_rows=list(self.rows)
        self.first_heads=ys[::2]
        for scope,schedule in requests:
            self.frozen.extend(program(self,p,*scope,schedule))
        return xs


def local():
    # Independently test all partial physical steps with the projected rows,
    # including states in which some copies of an inherited sign have flipped.
    p,x,y,z=range(1,5)
    count=0
    jobs=[(False,sa,sb,path) for (sa,sb),path in OR.items()]
    jobs.extend((True,sc,1,path) for sc,path in CHECK.items())
    for check,sa,sb,path in jobs:
        f=History()
        f.count=4
        f.add([(-p,y,-x),(x,y,z),(x,y,-z)])
        states=[list(f.rows)]
        step=f.step
        def capture(old,new):
            step(old,new)
            states.append(list(f.rows))
        f.step=capture
        program(f,p,x,y,z,path)
        for a,b in product((False,True),repeat=2):
            la,lb=(a==(sa>0)),(b==(sb>0))
            wanted=(la or b) if check else True
            fixed={p:True,x:a,z:b}
            for rows in states:
                if wanted:
                    assert satisfy(rows,fixed)
                count+=1
            for yy in (False,True):
                expected=((la or b) and (la or yy)) if check else (yy==(la or lb))
                assert satisfy(f.rows,{**fixed,y:yy})==expected
                count+=1
    return count


def append_only_test():
    seed=(1,2,3)
    def peel(rows):
        if seed not in rows:
            return False
        remaining=list(rows)
        remaining.remove(seed)
        incidence=defaultdict(set)
        for i,row in enumerate(remaining):
            for name in names([row])-set(seed):
                incidence[name].add(i)
        ready=deque(v for v,ids in incidence.items() if len(ids)==1)
        deleted=set()
        while ready:
            v=ready.popleft()
            if len(incidence[v])!=1:
                continue
            i=next(iter(incidence[v]))
            deleted.add(i)
            for w in names([remaining[i]])-set(seed):
                incidence[w].remove(i)
                if len(incidence[w])==1:
                    ready.append(w)
        return len(deleted)==len(remaining)

    rng=Random(970)
    for _ in range(100):
        rows=[seed]
        for n in range(4,15):
            a,b=rng.sample(range(1,n),2)
            rows.append(tuple(k*rng.choice((1,-1)) for k in (a,b,n)))
        rng.shuffle(rows)
        assert peel(rows)
    for _ in range(300):
        rows=[seed]+[tuple(k*rng.choice((1,-1)) for k in rng.sample(range(1,8),3))
                     for _ in range(rng.randrange(1,15))]
        if peel(rows):
            assert satisfy(rows,{})
    return 400


def old_head_distance():
    base=[r for r in product((1,-1),(2,-2),(3,-3)) if r!=(1,2,3)]
    assert not satisfy([r[:2] for r in base],{})
    f=Stages()
    f.append(3,base*3)
    assert satisfy(f.rows,{})
    lost=[]
    for i,(a,b,c) in enumerate(base*3):
        u=f.first_heads[i]
        assert not satisfy(f.honest_rows,{u:False})
        if (a,b)==(1,2):
            assert not satisfy(f.rows,{u:True})
            lost.append(u)
    assert len(lost)==3
    return len(lost)


def main():
    lost=old_head_distance()
    counts=local()
    peel_checks=append_only_test()
    f=Stages()
    pins={f.p:True,f.c:True,f.d:True}
    history=[]
    checks=0
    def observe(rows):
        nonlocal checks
        checks+=1
        assert satisfy(rows,pins)
    f.observe=observe
    extension_checks=0
    rng=Random(345)
    for stage in [[(1,2,3)], [(-1,-2,-3),(-1,2,3)], [(1,-2,3)]*3]:
        # Test complete models, including private old routing bits and d=false.
        old_models=[]
        for old_d in (False,True):
            fixed={f.p:True,f.c:True,f.d:old_d}
            for k in sorted(names(f.rows)-set(fixed)):
                fixed[k]=bool(rng.randrange(2))
                if not satisfy(f.rows,fixed):
                    fixed[k]=not fixed[k]
            assert truth(f.rows,fixed)
            old_models.append(fixed)
        xs=f.append(3,stage)
        for model in old_models:
            for bits in product((False,True),repeat=3):
                assert satisfy(f.rows,{**model,**dict(zip(xs,bits))}) == truth(
                    stage,dict(zip(range(1,4),bits)))
                extension_checks+=1
        history.append((xs,stage))
        for (old_xs,old_formula) in history:
            for bits in product((False,True),repeat=3):
                assert satisfy(f.rows,{**pins,**dict(zip(old_xs,bits))}) == truth(
                    old_formula,dict(zip(range(1,4),bits)))
    # Keep everyone else's witness fixed on this separate terminal NO extension.
    positive_stages=len(history)
    old_steps=f.steps
    f.observe=lambda rows:None
    f.append(3,list(product((1,-1),(2,-2),(3,-3))))
    assert not satisfy(f.rows,{})
    print(f"{lost} forced old head changes; {extension_checks} complete-old-model extensions; {peel_checks} append-only peeling checks; {counts} local admission/endpoint checks; {positive_stages} positive stages, "
          f"{checks} positive intermediate moves; frozen rows survive {f.steps} moves "
          f"including {f.steps-old_steps} for the final independent NO")

if __name__=='__main__':
    main()
