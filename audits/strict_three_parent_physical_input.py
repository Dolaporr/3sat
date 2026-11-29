"""Byte-level source normalization and shared-OR grouping before strict balanced growth."""
from itertools import product
from random import Random
from physical_balanced_step_splice import parse
from balanced_programmable_circuit_history import satisfy
from strict_three_parent_hub import compile_formula


def properize(raw, h):
    _, rows = parse(raw)
    ordered = list(dict.fromkeys(n for row in rows for _, n in row))
    source = {name:i+1 for i,name in enumerate(ordered)}
    a,b,c = (len(source)+i for i in (1,2,3))
    next_name=c
    # Uniquely fix a,b,c false. Sign syntax in the output is signed integers.
    out = [tuple(-x if bit else x for x,bit in zip((a,b,c),bits))
           for bits in product((0,1),repeat=3) if any(bits)]
    out.extend((x,-a,b) for x in source.values())

    def gate(x,y):
        nonlocal next_name
        if x==y:
            return x
        if x==-y or -a in (x,y):
            return -a
        next_name+=1
        z=next_name
        out.extend([(-x,z,a),(-y,z,a),(x,y,-z)])
        return z

    def combine(items):
        expression=items[0]
        for x in items[1:]:
            expression=gate(expression,x)
        return expression

    cache={}
    def shared(group):
        if group not in cache:
            cache[group]=combine([-source[n] if sign else source[n] for sign,n in group])
        return cache[group]

    for row in dict.fromkeys(rows):
        parts=[]
        group=[]
        used=0
        for neg,name in row:
            size=len(name)+int(neg)+1
            if group and used+size>h:
                parts.append(shared(tuple(group)))
                group=[]
                used=0
            if size>h:
                parts.append(-source[name] if neg else source[name])
            else:
                group.append((neg,name))
                used+=size
        if group:
            parts.append(shared(tuple(group)))
        if not parts:
            out.append((a,b,c))
        else:
            result=combine(parts)
            if result != -a:
                out.append((result,a,b))
    assert all(len(set(map(abs,r)))==3 for r in out)
    return list(dict.fromkeys(out)),source


def cases():
    a=b"1"+b"4"*5273
    b=b"9"*6809
    hdr=b"p cnf "+b"0"*200+b+b" "
    row=b"-000"+a+b" 2 0003 1 2 3 4 1 2 3 4 0"
    yield b"c"+b" padding "*4000+b"\r\n"+hdr+b"00002\r\n"+row+b"\n"+row
    yield hdr+b"00002\n"+a+b" 0\n  c "+b+b"\n-"+a+b" 0"
    yield b"p cnf 0 0"
    yield b"p cnf 0 1\n0\n"
    yield b"p cnf 99999 2\r\n1 1 1\n-1 0\n1 2 -3 0"
    yield b"p cnf 1 1\n"+b"1 "*1200+b"0"
    rng=Random(1471)
    for _ in range(12):
        rows=[[rng.choice((-1,1))*rng.randint(1,4) for _ in range(rng.randrange(8))]
              for _ in range(rng.randrange(1,6))]
        yield b"p cnf 4 "+str(len(rows)).encode()+b"\n"+b"\t".join(
            b" ".join(str(x).encode() for x in row)+b" 0\n" for row in rows)


def main():
    count=pins=end_to_end=0
    for i,raw in enumerate(cases()):
        _,rows=parse(raw)
        for h in (2,5,9):
            proper,index=properize(raw,h)
            ids=list(index)
            for bs in product((False,True),repeat=len(ids)):
                a=dict(zip(ids,bs))
                expected=all(any(a[name]!=neg for neg,name in row) for row in rows)
                assert satisfy(proper,{index[name]:a[name] for name in ids})==expected
                pins+=1
            count+=1
            # Exhaustive DPLL on the final signed formula for small projected supports.
            if h==5 and i in (1,2,3,4,5):
                bound=max(abs(x) for r in proper for x in r)
                output,wires,_ = compile_formula(proper,bound)
                for bs in product((False,True),repeat=len(ids)):
                    a=dict(zip(ids,bs))
                    expected=all(any(a[name]!=neg for neg,name in row) for row in rows)
                    assert satisfy(output,{wires[index[name]-1]:a[name] for name in ids})==expected
                    end_to_end+=1
    print(f"{count} grouping configurations, {pins} exact properized input projections, "
          f"{end_to_end} physical-source to strict-grammar projections")


if __name__=="__main__":
    main()
