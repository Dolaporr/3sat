"""Virtual padded DIMACS and exact affine interval execution in the ALU literal."""
from collections import Counter
from itertools import product
from math import gcd


class BoundaryPair:
    """Thirteen clauses with inter-clause whitespace selecting native width."""
    def __init__(self, width, marker, builder, *, header_spaces=1):
        if width < 256 or width % 16 or not 0 <= marker < 16:
            raise ValueError("expected a native width and a small marker")
        self.w = width
        self.W = width//8
        self.nbytes = 1 << (width-19)
        self.n = self.nbytes*8
        assert 16*((((self.n+1).bit_length())+15)//16) == width
        prior, clause, edit, _ = builder(2)
        forcing = prior.split(b"\n",1)[1].splitlines(keepends=True)
        self.suffix = forcing.pop()
        header = b"p"+b" "*header_spaces+b"cnf 808 13 \n"
        if header_spaces % 2 != 1 or len(header)+len(clause)>self.W:
            raise ValueError("header must be even and leave space for the zero-word control")
        offset = marker*self.W if marker else len(header)
        self.base = header.ljust(offset,b" ") + clause + b"".join(forcing)
        self.peer = self.base[:offset]+edit+self.base[offset+len(edit):]
        assert len(self.base)==len(self.peer) < self.nbytes
        assert {i//self.W for i,(a,b) in enumerate(zip(self.base,self.peer)) if a!=b} == {marker}
        self.marker = marker

    def word(self, address, peer=False):
        pos = address*self.W
        if pos >= self.nbytes:
            return 0
        text = self.peer if peer else self.base
        size = min(self.W,self.nbytes-pos)
        head = text[pos:pos+size].ljust(size,b" ")
        suffix_start = self.nbytes-len(self.suffix)
        if pos+size>suffix_start:
            at=max(pos,suffix_start)
            head=head[:at-pos]+self.suffix[at-suffix_start:pos+size-suffix_start]
        return int.from_bytes(head,"little")

    def ranges(self):
        words = (len(self.base)+self.W-1)//self.W
        last_first=(self.nbytes-len(self.suffix))//self.W
        end=(self.nbytes+self.W-1)//self.W
        yield from ((a,a,self.word(a)) for a in range(words))
        yield words,last_first-1,self.word(words)
        yield from ((a,a,self.word(a)) for a in range(last_first,end))
        yield end,(1 << self.w)-1,0


def assert_sat_flip(pair):
    """Enumerate the five used variables. Padding is entirely whitespace."""
    def satisfiable(text):
        lines = text.splitlines()
        assert lines[0].split() == [b"p",b"cnf",b"808",b"13"]
        clauses = [list(map(int,line.split())) for line in lines[1:] if line.strip()]
        assert len(clauses)==13 and all(len(c)==4 and c[-1]==0 for c in clauses)
        assert all(len(set(map(abs,c[:3])))==3 and all(0<abs(x)<=808 for x in c[:3]) for c in clauses)
        names = sorted({abs(x) for c in clauses for x in c[:3]})
        for bits in product((False,True),repeat=len(names)):
            assign = dict(zip(names,bits))
            if all(any(assign[abs(x)]==(x>0) for x in c[:3]) for c in clauses):
                return True
        return False
    assert satisfiable(pair.base+pair.suffix) and not satisfiable(pair.peer+pair.suffix)
    assert all(value%8==0 and lo<=hi for lo,hi,value in pair.ranges())


def restrict(lo,hi,expr,lower,upper):
    slope,offset = expr
    if not slope:
        return (lo,hi) if lower<=offset<=upper else None
    if slope<0:
        return restrict(lo,hi,(-slope,-offset),-upper,-lower)
    left,right = max(lo,-((offset-lower)//slope)),min(hi,(upper-offset)//slope)
    return (left,right) if left<=right else None


def remove(lo,hi,interval):
    if interval is None:
        yield lo,hi
    else:
        a,b = interval
        if lo<a:
            yield lo,a-1
        if b<hi:
            yield b+1,hi


def reads(lo,hi,p,writes,ranges):
    if writes:
        (pa,pv),*rest = writes
        eq = restrict(lo,hi,(p[0]-pa[0],p[1]-pa[1]),0,0)
        if eq:
            yield *eq,pv
        for a,b in remove(lo,hi,eq):
            yield from reads(a,b,p,rest,ranges)
    else:
        for start,end,value in ranges:
            hit=restrict(lo,hi,p,start,end)
            if hit:
                yield *hit,(0,value)


def reduced(lo,hi,expr,q):
    slope,offset = expr
    z = (slope*lo+offset)//q
    end = (slope*hi+offset)//q
    for multiple in range(min(z,end),max(z,end)+1):
        hit = restrict(lo,hi,expr,multiple*q,(multiple+1)*q-1)
        if hit:
            yield *hit,(slope,offset-multiple*q)


def split(lo,hi,p,target):
    hit=restrict(lo,hi,p,target,target)
    return hit,list(remove(lo,hi,hit))


def sweep(pair, *, store_marker=None, horizon=6):
    """Partition all k=1..Q−1 for both raw-last LOAD-first orders."""
    q=1<<pair.w
    original = tuple(pair.ranges())
    marker = pair.marker
    stored_marker = marker if store_marker is None else store_marker
    pending=[(1,q-1,(0,0),[])]
    result=[]
    for load in range(1,horizon+1):
        following=[]
        for lo,hi,p,writes in pending:
            hit,remaining=split(lo,hi,p,marker)
            if hit:
                result.append((*hit,"read_first",load))
            for left,right in remaining:
                for a,b,x in reads(left,right,p,writes,original):
                    erases,rest=split(a,b,x,marker)
                    if erases:
                        result.append((*erases,"erased",load))
                    for first,last in rest:
                        for c,d,nxt in reduced(first,last,(x[0]-1,x[1]),q):
                            following.append((c,d,nxt,[(x,(0,stored_marker)),(p,p),*writes]))
        pending=following
    result.extend((lo,hi,f"unresolved_by_load_{horizon}",horizon) for lo,hi,_,_ in pending)
    records=sorted(result)
    last=0
    counts=Counter()
    for lo,hi,status,_ in records:
        assert lo==last+1
        last=hi
        size=hi-lo+1
        even=hi//2-(lo-1)//2
        aligned=even if stored_marker%2==0 else 0
        counts["alignment"]+=aligned
        counts[status]+=size-aligned
    assert last==q-1 and sum(counts.values())==q-1
    return records,dict(counts)


def marker_zero_status(k):
    if not k:
        return "zero_alu_literal"
    return "alignment" if gcd(8,k,0)>1 else "word_zero_loaded_first"
