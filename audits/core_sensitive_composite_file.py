"""Small proper-DIMACS end-to-end test of the three-switch SAT core construction."""
import subprocess
from itertools import product
from pathlib import Path
from shutil import which

from mixed_name_gip_switches import clause_text, digits
from paired_pivotal_revisit import read_clauses, xor_gate
from three_phase_revisit_audit import dpll, make_layers, physical_file


ANCHOR, SECOND, ENABLE = 11, 21, 15
MASKS = (1, 2, 3)


def build(core_sat):
    """Three GIP triples, two independent 2-bit bilinear forms and a gated core."""
    records = []
    sources = ((1, 1, 1), (1, 0, 1), (1, 1, 1))
    g_wires = []
    for t, source in enumerate(sources):
        old = physical_file(source, make_layers(3, 1, 771)).splitlines()
        def rename(literal):
            a = abs(literal)
            idx = a if a <= 3 else 100*(t+1) + a
            return (1 if literal > 0 else -1)*(10*idx+1)
        rows = [tuple(rename(x) for x in map(int, row.split()[:-1])) for row in old[2:]]
        anchors = rows[:7]
        for j in range(7,16):  # 3 selected flags, 6 fixed implications
            records.append((f"g{t}-" + ("selected" if j<10 else "implication"), [rows[j]], None))
        records.append((f"g{t}-triple", rows[16:-1], None))
        g_wires.append(rows[-1][0])

    x, y = 2, 3
    ip_wires, ip_values = [], []
    for family, lead in enumerate("89"):
        def upper(bits):
            return lead + digits(bits,2)
        def lower(bits):
            return digits(bits,2) + "8"
        def table(u,v):
            # Multiplication by alpha modulo alpha^2+alpha+1 in the second table.
            transformed = v if not family else (v>>1) | (((v ^ (v>>1)) & 1)<<1)
            return (u & transformed).bit_count()%2
        for u,v in product(range(4),repeat=2):
            cell = int(upper(u) + lower(v))
            lit = cell if table(u,v) else -cell
            records.append((f"table{family}", [(lit,ANCHOR,SECOND)], None))
        ip = 10*(20+family)+5
        mixed = int(upper(x)+lower(y))
        for first, signed, last in xor_gate(SECOND, mixed, ip):
            token = ("-" if signed<0 else "") + upper(x)
            records.append((f"left{family}", [], ("left", first, last, token)))
            records.append((f"right{family}", [], ("right", lower(y))))
        ip_wires.append(ip)
        ip_values.append(table(x,y))

    for row in range(8):
        # Replacing one forbidden assignment by a duplicate makes this core SAT.
        mask = 0 if core_sat and row==7 else row
        a,b,c = ((10*(j+1)+4)*(-1 if (mask>>j)&1 else 1) for j in range(3))
        aux = 10*(row+10)+4
        records.append(("core", [(-ENABLE,a,aux),(-aux,b,c)], None))
    d = len(records)+1
    def index(j,t):
        return 3*(j-1)+t+1
    def parity(j,t):
        return 10*index(j,t)+7 if j else SECOND
    terminal, rails = [], []
    for i in range(2):
        state = ip_wires[i]
        for stage, operand in enumerate((g_wires[i],g_wires[2],parity(d,i),parity(d,2))):
            out = 10*(30+4*i+stage)+5
            terminal.extend(xor_gate(state,operand,out))
            state = out
        rails.append(state)
    r0,r1 = rails
    terminal += [(r0,r1,ANCHOR),(r0,ENABLE,ANCHOR),(r1,ENABLE,ANCHOR)]
    records.append(("terminal",terminal,None))
    h = 1
    while 2048*h*(d+1)+2 > 1<<h:
        h += 1
    width = 256*h
    sections, positions, kinds = [], [], []
    count = len(anchors)
    for j,(kind,payload,half) in enumerate(records,1):
        clauses, pin_tokens = [], []
        for t in range(3):
            zero = 10*index(j,t)+2
            pin = (zero,ANCHOR,SECOND)
            pin_tokens.append((clause_text([pin]).encode(), len(str(zero))-1))
            clauses += [pin,(zero,zero+1,ANCHOR),(-zero,-zero-1,ANCHOR)]
            clauses += xor_gate(parity(j-1,t),zero+1,parity(j,t))
        clauses.extend(payload)
        text = clause_text(clauses)
        count += len(clauses)
        if half and half[0]=="left":
            _,first,last,token = half
            text = (text+f"{first} {last} ").ljust(width-len(token))+token
            count += 1
        elif half:
            text = half[1]+" 0\n"+text
        section = text.encode().ljust(width)
        assert len(section)==width
        locations = []
        for token,offset in pin_tokens:
            # At a clause start only; shorter decimal suffixes can also occur.
            pos = section.index(token) if section.startswith(token) else section.index(b"\n"+token)+1
            assert section[pos+offset:pos+offset+1] == b"2"
            locations.append(j*width + pos+offset)
        sections.append(section)
        positions.append(locations)
        kinds.append(kind)
    highest = int("9"+digits(3,2)*2+"8")
    header = (f"p cnf {highest} {count}\n"+clause_text(anchors)).encode().ljust(width)
    raw = header+b"".join(sections)
    assert len(raw)==(d+1)*width and (8*len(raw)+1).bit_length()==h
    assert len(read_clauses(raw))==count
    g = list(map(all,sources))
    base_rails = (ip_values[0]^g[0]^g[2]) | ((ip_values[1]^g[1]^g[2])<<1)
    return raw, width, positions, kinds, base_rails


def solver(raw, cadical):
    clauses = read_clauses(raw)
    if not cadical:
        return dpll(clauses)
    # The fixed sparse decimal table names would cause large unused allocations.
    # Apply one bijection to the variables actually occurring in the parsed file.
    names = {v:i+1 for i,v in enumerate(sorted({abs(t) for c in clauses for t in c}))}
    renamed = [tuple(names[abs(t)] if t>0 else -names[abs(t)] for t in c) for c in clauses]
    data = f"p cnf {len(names)} {len(renamed)}\n" + clause_text(renamed)
    result = subprocess.run([cadical,"-q","-n"],input=data.encode(),capture_output=True)
    assert result.returncode in (10,20), result.stderr
    return result.returncode==10


def verdict(rails,core_sat):
    return rails.bit_count() + int(core_sat) >= 2


def main():
    cadical = which("cadical") or next(iter(sorted(
        (Path.home()/".elan/toolchains").glob("*/bin/cadical"))),None)
    bases = edits = opposite = full_rows = 0
    for core_sat in (False,True):
        blank,width,positions,kinds,initial = build(core_sat)
        samples = list(dict.fromkeys(kinds))
        for rails in range(4):
            raw = bytearray(blank)
            for t in range(2):
                if ((rails^initial)>>t)&1:
                    raw[positions[0][t]] ^= 1
            base = verdict(rails,core_sat)
            assert solver(raw,cadical)==base
            bases += 1
            # Check every word of one base and each distinct type on every base.
            rows = range(len(kinds)) if (core_sat,rails)==(False,0) else [kinds.index(k) for k in samples]
            for j in rows:
                sensitive = 0
                for t,mask in enumerate(MASKS):
                    addr = positions[j][t]
                    assert addr//width == j+1 and raw[addr] in b"23"
                    changed = bytearray(raw)
                    changed[addr] ^= 1
                    assert changed[addr]^raw[addr]==1
                    start,end = (j+1)*width,(j+2)*width
                    assert changed[:start]==raw[:start] and changed[end:]==raw[end:]
                    new = solver(changed,cadical)
                    assert new==verdict(rails^mask,core_sat)
                    sensitive += new!=base
                    edits += 1
                assert sensitive >= 1
                opposite += sensitive
                full_rows += 1
    name = "CaDiCaL" if cadical else "generic DPLL"
    print(f"{name} checked {bases} complete files and {edits} one-bit edits; "
          f"{opposite} opposite verdicts across {full_rows} row tests")


if __name__=="__main__":
    main()
