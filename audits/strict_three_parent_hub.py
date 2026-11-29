"""Every update selects <=3 parents and retains every old name in those children."""
from itertools import product
from random import Random

from balanced_programmable_circuit_history import cube, names, pair, satisfy, truth
from three_parent_programming import loose_local_check, same


class History:
    def __init__(self):
        self.rows = []
        self.steps = self.count = 0

    def fresh(self):
        self.count += 1
        return self.count

    def add(self, rows):
        self.rows.extend(map(same, rows))

    def step(self, old, new):
        before = names(self.rows)
        assert len(old) <= 3 and len(new) == len(old)+1
        assert all(len(r) == len(names([r])) == 3 for r in old+new)
        assert names(old) < names(new) and len(names(new)-names(old)) == 1
        for r in old:
            self.rows.remove(same(r))
        self.add(new)
        now = names(self.rows)
        assert before < now and now-before == names(new)-names(old)
        self.steps += 1

    def outside(self, c, e, t):
        h, v = self.fresh(), self.fresh()
        prepared = [(c, e, h), (c, e, -t), (e, t, -h)]
        self.step(pair(c,e,t), prepared)
        contact = (e,t,v)
        self.step(prepared, pair(c,e,t)+[contact,(e,-v,-h)])
        return contact

    def emit(self, a, c, d):
        h, x = self.fresh(), self.fresh()
        prepared = [(a,c,h),(a,c,-d),(a,d,-h)]
        self.step(pair(a,c,d), prepared)
        scar, raw = (a,-c,x),(-x,d,-h)
        self.step(prepared, pair(a,c,d)+[scar,raw])
        return x, scar, raw

    def swap(self, a, b, t, c):
        fresh = self.fresh()
        self.step(pair(a,b,t)+[(-a,b,c)], pair(a,b,fresh)+pair(b,c,t))
        return fresh

    def use_contact(self, a, b, old, new, contact):
        assert len({abs(a),abs(b),old,new})==4
        by_name = {abs(x): x for x in contact}
        t, s = by_name[old], by_name[new]
        w = next(x for x in contact if abs(x) not in {old,new})
        assert not (names([contact]) & {abs(a),abs(b)})
        aux = self.fresh()
        retained = (t,s,aux)
        self.step(pair(a,b,old)+[contact],pair(a,b,new)+[retained,(t,-aux,w)])
        return retained


def local_audit():
    a,c,d,h,z = range(1,6)
    prepared = [(a,c,h),(a,c,-d),(a,d,-h)]
    loose_local_check(pair(a,c,d), prepared)
    loose_local_check(prepared, pair(a,c,d)+[(a,-c,z),(-z,d,-h)])
    loose_local_check(pair(a,c,d)+[(-a,c,h)],pair(a,c,z)+pair(c,h,d))
    t,s,w = range(3,6)
    for signs in product((1,-1),repeat=3):
        lt,ls,lw = [x*b for x,b in zip((t,s,w),signs)]
        loose_local_check(pair(1,2,t)+[(lt,ls,lw)],
                          pair(1,2,s)+[(lt,ls,6),(lt,-6,lw)])


def compile_formula(source, n):
    f = History()
    p,c,d,k,l,bp,bc = [f.fresh() for _ in range(7)]
    bridges = {p:(p,d,bp), c:(c,d,bc)}
    f.add(cube(p,k,l) + pair(p,c,d) + pair(-p,c,d) + list(bridges.values()))
    initial_rows, initial_names = len(f.rows),len(names(f.rows))
    raw, scars = {}, {}
    banks = {}
    for guard, size in ((p,n),(-p,2*len(source))):
        bank = []
        for _ in range(size):
            x,scar,witness = f.emit(guard,c,d)
            bank.append(x)
            scars[x],raw[x] = scar,witness
        banks[guard] = bank

    # Each distributed pin inherits the selector of the old controller.
    selectors,contacts = {}, {}
    for guard, bank in banks.items():
        t = d
        for x in bank:
            contacts[x] = f.outside(guard,c,t)
            selectors[x] = t
            t = f.swap(c,guard,t,x)
    xs,ys = banks[p],banks[-p]

    def route(a,b,t,hub,z,contact):
        if t != d:
            f.use_contact(a,b,t,hub,contact)
            bridges[hub] = f.use_contact(a,b,hub,d,bridges[hub])
        raw[z] = f.use_contact(a,b,d,z,raw[z])

    def block(x,y,z):
        route(-p,y,selectors[y],c,x,contacts[y])
        t = selectors[x]
        witness = f.outside(x,p,t)
        selectors[x] = f.swap(p,x,t,y)
        route(x,y,t,p,z,witness)
        return [(-p,y,-x)] + pair(x,y,z)

    replacements = []
    for i, cls in enumerate(source):
        la,lb,lc = [xs[abs(x)-1] * (1 if x>0 else -1) for x in cls]
        a,b,cc=map(abs,(la,lb,lc))
        u,v=ys[2*i:2*i+2]
        replacements.append((block(a,u,b),[(-p,-la,u),(la,-lb,u),(la,lb,-u)]))
        replacements.append((block(cc,v,u),[(-p,lc,v),(lc,u,v),(lc,u,-v)]))
    assert len(f.rows)==initial_rows+f.steps and len(names(f.rows))==initial_names+f.steps
    assert satisfy(f.rows,{})
    signed = f.rows.copy()
    for old,new in replacements:
        assert sorted(tuple(sorted(map(abs,r))) for r in old)==sorted(
            tuple(sorted(map(abs,r))) for r in new)
        for r in old:
            signed.remove(same(r))
        signed.extend(map(same,new))
    return signed,xs,f.steps


def main():
    local_audit()
    formulas = [(3,[r]) for r in product((1,-1),(2,-2),(3,-3))]
    formulas.append((3,list(product((1,-1),(2,-2),(3,-3)))))
    rng = Random(7481)
    for _ in range(10):
        rows = [tuple(n*rng.choice((-1,1)) for n in rng.sample(range(1,5),3)) for _ in range(4)]
        formulas.append((4,rows))
    moves=checks=0
    for n,formula in formulas:
        target,xs,steps = compile_formula(formula,n)
        moves+=steps
        for bits in product((False,True),repeat=n):
            assert satisfy(target,dict(zip(xs,bits))) == truth(formula,dict(zip(range(1,n+1),bits)))
            checks+=1
    print(f"{len(formulas)} formulas, {moves} strict <=3-parent moves and {checks} SAT projections")
    print("all old selected names and global names retained at every move; local deletions checked")


if __name__=="__main__":
    main()
