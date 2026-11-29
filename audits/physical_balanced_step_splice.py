"""Byte-exact honest-step validation, optional DIMACS syntax, and nested guest identity."""
from collections import Counter
from itertools import product
from balanced_programmable_circuit_history import satisfy

PREFIX = b"999999999999999999998"
OCTET = tuple(f"{i:03}".encode() for i in range(256))


def decimal(token):
    if not token or any(ch < 48 or ch > 57 for ch in token):
        raise ValueError("unsigned decimal")
    return token.lstrip(b"0") or b"0"


def parse(raw, proper=False):
    lines = [ln for ln in raw.split(b"\n") if ln.strip() and not ln.lstrip().startswith(b"c")]
    if not lines:
        raise ValueError("missing header")
    hdr = lines[0].split()
    if len(hdr)!=4 or hdr[:2]!=[b"p",b"cnf"]:
        raise ValueError("header")
    bound, claimed = map(decimal,hdr[2:])
    rows, row = [], []
    for ln in lines[1:]:
        for token in ln.split():
            neg=token.startswith(b"-")
            n=decimal(token[1:] if neg else token)
            if n==b"0":
                if neg or (proper and (len(row)!=3 or len({v for _,v in row})!=3)):
                    raise ValueError("terminator or improper row")
                rows.append(tuple(row)); row=[]
            else:
                if (len(n),n)>(len(bound),bound):
                    raise ValueError("out of range")
                row.append((neg,n))
    if row or str(len(rows)).encode()!=claimed:
        raise ValueError("incomplete body")
    return bound,rows


def negative(lit):
    sign,n=lit
    return not sign,n


def address(parent, witness):
    return PREFIX+b"".join(OCTET[ch] for ch in parent)+b"256"+b"".join(OCTET[ch] for ch in witness)


def unaddress(spelling):
    if not spelling.startswith(PREFIX):
        raise ValueError("no signature")
    s=spelling[len(PREFIX):]
    if len(s)%3:
        raise ValueError("truncated triplet")
    fields=[bytearray()]
    for i in range(0,len(s),3):
        chunk=s[i:i+3]
        if len(chunk)!=3 or not chunk.isdigit():
            raise ValueError("nondecimal code")
        v=int(chunk)
        if v==256 and len(fields)==1:
            fields.append(bytearray())
        elif v<256:
            fields[-1].append(v)
        else:
            raise ValueError("bad byte")
    if len(fields)!=2:
        raise ValueError("missing separator")
    return tuple(map(bytes,fields))


def emit(bound, rows):
    line=b"p cnf "+bound+b" "+str(len(rows)).encode()+b"\n"
    body=b"".join(b" ".join((b"-" if neg else b"")+n for neg,n in row)+b" 0\n" for row in rows)
    return line+body


def patch(parent,witness):
    _,rows=parse(parent,True)
    selectors=witness.split()
    if len(selectors) not in (2,5):
        raise ValueError("bad witness")
    ix=[]
    for token in selectors[1:]:
        # An index is bounded by the length of the carrier file, not by its header integer.
        if not token.isdigit() or len(token)>len(str(len(parent)+1)):
            raise ValueError("pointer")
        ix.append(int(token))
    tag=address(parent,witness)
    pivot=False,tag
    if selectors[0]==b"s" and len(ix)==1:
        i,=ix
        if i>=len(rows):
            raise ValueError("row index")
        a,b,c=rows[i]
        selected={i}
        new=[(a,b,pivot),(negative(pivot),b,c)]
    elif selectors[0]==b"r" and len(ix)==4:
        i,j,k,pos=ix
        if len({i,j,k})!=3 or max(i,j,k)>=len(rows) or pos>=3:
            raise ValueError("router indices")
        first,other,contact=(rows[v] for v in [i,j,k])
        if {x for _,x in first}!={x for _,x in other}:
            raise ValueError("pin scope")
        changed=set(first)-set(other)
        if len(changed)!=1:
            raise ValueError("pin signs")
        old=changed.pop()[1]
        head=tuple(lit for lit in first if lit[1]!=old)
        new_name=contact[pos][1]
        by_name={n:(sg,n) for sg,n in contact}
        if old not in by_name or old==new_name or {x for _,x in head}&by_name.keys():
            raise ValueError("router contact")
        lt,ls=by_name[old],by_name[new_name]
        w=next(l for l in contact if l not in (lt,ls))
        selected={i,j,k}
        new=[(*head,(False,new_name)),(*head,(True,new_name)),(lt,ls,pivot),(lt,negative(pivot),w)]
    else:
        raise ValueError("unknown operation")
    assert all(tag!=x for row in rows for _,x in row)
    return emit(tag,[row for i,row in enumerate(rows) if i not in selected]+new)


def predecessor(child):
    try:
        # A tag is only accepted in the canonical first header with an exact regenerated body.
        line,sep,_=child.partition(b"\n")
        header=line.split()
        if not sep or len(header)!=4 or header[:2]!=[b"p",b"cnf"]:
            return None
        parent,witness=unaddress(header[2])
        if patch(parent,witness)==child:
            return parent
    except ValueError:
        return None
    return None


def original_solver(raw):
    _,rows=parse(raw)
    ids={s:i+1 for i,s in enumerate(sorted({lit for r in rows for _,lit in r}))}
    return satisfy([tuple(-ids[x] if neg else ids[x] for neg,x in r) for r in rows],{})


def unwrap(child):
    lengths=[]
    while True:
        lengths.append(len(child))
        prev=predecessor(child)
        if prev is None:
            return child,lengths
        assert len(child)>=2*len(prev)
        child=prev


def stress():
    huge=b"8"+b"1"*12000
    name=b"4"+b"7"*9900
    rows=b"0001\t-00002 \n"+name+b" 000\n"
    src=(b"c p cnf 0 42; -123 bogus\r\n  c "+b"x"*25000+b"\n"+
         b"p cnf "+b"00"+huge+b" 00002\r\n"+rows+
         b"c "+b"9"*15000+b"\n"+rows.rstrip())
    d,r=parse(src,True)
    assert len(d)==12001 and len(r)==2 and r[0]==r[1]
    wrapped=patch(src,b"s 1")
    assert predecessor(wrapped)==src and original_solver(wrapped)==original_solver(src)
    bad=wrapped.replace(b" 3\n",b" 6\n",1)
    assert predecessor(bad) is None
    bad=wrapped[:-4]+b"9 0\n"
    assert predecessor(bad) is None
    small=b"p cnf 5 3\n1 2 3 0\n1 2 -3 0\n3 -4 5 0"
    chain=patch(small,b"r 0 1 2 1")
    for _ in range(2):
        chain=patch(chain,b"s 0")
    root,lengths=unwrap(chain)
    assert root==small and sum(lengths)<=2*len(chain)
    assert original_solver(root)==original_solver(chain)
    assert predecessor(patch(small,b"s 0")+b"c extra optional comment\n") is None
    # Alter the source/result relation on an actual contradictory proper instance.
    full=[tuple((x<0,str(abs(x)).encode()) for x in t)
          for t in product((1,-1),(2,-2),(3,-3))]
    unsat=emit(b"3",full)
    assert not original_solver(patch(unsat,b"s 3"))
    # Empty rows and truly wide clauses must be distinguished from an empty body.
    assert not original_solver(b"p cnf 0 1\n0") and original_solver(b"p cnf 0 0\n")
    assert original_solver(b"p cnf 2 1\n"+b"1 "*1000+b"-2 0")
    for invalid in (b"p cnf 9 999999999999999999999999\n",
                    b"p cnf 3 1\n4 2 3 0",b"p cnf 3 1\n1 -2 3"):
        try:
            parse(invalid)
        except ValueError:
            pass
        else:
            raise AssertionError("malformed input accepted")
    counts=[]
    for r in range(1,9):
        a,b=str(r+1).encode(),str(r+2).encode()
        positive=[((False,str(i).encode()),(sa,a),(sb,b)) for i in range(1,r+1)
                  for sa,sb in product((False,True),repeat=2)]
        data=emit(b,positive)
        child=patch(data,b"s 0")
        recovered=predecessor(child)
        assert recovered==data and all(any(not sign for sign,_ in row) for row in parse(recovered)[1])
        tested=0
        for bits in product((False,True), repeat=r+2):
            tested+=1
            if all(any(bits[int(name)-1]!=sg for sg,name in row) for row in positive):
                break
        assert tested==4*((1<<r)-1)+1
        z=False,str(r+3).encode()
        first=positive[0]
        dense=[(first[0],first[1],z),(negative(z),first[1],first[2])] + positive[1:]
        degrees=lambda rs:Counter(name for row in rs for _,name in row)
        assert 2 not in degrees(positive).values() and 2 in degrees(dense).values()
        assert all(any(not sg for sg,_ in row) for row in dense)
        counts.append(tested)
    print("fixed search's exact trial counts on untagged parents",counts)
    print(f"{len(src)} original bytes, {len(wrapped)} child bytes, exact 12001-digit bound")
    print("three-level honest chain in bytes",lengths,"; changed headers and bodies rejected")


if __name__=="__main__":
    stress()
