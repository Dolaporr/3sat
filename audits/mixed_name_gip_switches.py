"""Test packed DIMACS for GIP, two-bank inner product and one switch per word."""

from itertools import product
from random import Random

from paired_pivotal_revisit import read_clauses, unit_result, xor_gate
from three_phase_revisit_audit import dpll, make_layers, physical_file


def digits(value, size):
    assert 0 <= value < 1 << size
    return f"{value:0{size}b}"


def table_name(x, y, size):
    return int("9" + digits(x, size) + digits(y, size) + "8")


def clause_text(clauses):
    return "".join(" ".join(map(str, (*row, 0))) + "\n" for row in clauses)


def render(symbols, layers, xs, ys, size, flags=None):
    """Return bytes, byte width, and the unique private source of each word."""
    n, lanes, r = len(symbols), len(layers), len(xs)
    assert r and r == len(ys) and size >= 1
    anchor, second = 11, 21
    old = physical_file(symbols, layers).splitlines()
    old_rows = [tuple((1 if t > 0 else -1)*(10*abs(t)+1)
                      for t in map(int, row.split()[:-1])) for row in old[2:]]
    core_end = 7 + n*(1 + lanes*(1 << lanes))
    # Each record is a list of complete clauses and optionally one part of a
    # split mixed-name clause. Owners identify the only private source used.
    records = []
    for j, row in enumerate(old_rows[7:core_end]):
        records.append(([row], None, ('s', j) if j < n else None))
    for j in range(core_end, len(old_rows)-1, 10):
        records.append((old_rows[j:j+10], None, None))
    g = old_rows[-1][0]
    for x, y in product(range(1 << size), repeat=2):
        name = table_name(x, y, size)
        lit = name if (x & y).bit_count() % 2 else -name
        records.append(([(lit, anchor, second)], None, None))
    old_ip = second
    for i, (x,y) in enumerate(zip(xs, ys), 1):
        ip = 10*i+5
        mixed = table_name(x,y,size)
        for lp, lm, lo in xor_gate(old_ip, mixed, ip):
            prefix = ("-" if lm < 0 else "") + "9" + digits(x,size)
            suffix = digits(y,size) + "8"
            assert int(prefix+suffix) == lm
            records.append(([], ("left", lp, lo, prefix), ("x",i-1)))
            records.append(([], ("right", suffix), ("y",i-1)))
        old_ip = ip
    d = len(records)+1
    output = 10*(r+1)+5
    final_flag = 10*d+7
    final = xor_gate(g, old_ip, output)
    final += [(output, final_flag, anchor), (-output, -final_flag, anchor)]
    records.append((final, None, None))
    flags = [0]*d if flags is None else flags
    assert len(flags) == d
    h = 1
    while 512*h*(d+1)+2 > 1 << h:
        h += 1
    width = 64*h
    parts = []
    owners = [None]
    count, largest = 7, table_name((1 << size)-1,(1 << size)-1,size)
    old_flag = second
    for j, ((rows, half, owner), flag) in enumerate(zip(records, flags), 1):
        zero, one = 10*j+2, 10*j+3
        next_flag = 10*j+7
        local = [(zero+flag, anchor, second), (zero, one, anchor),
                 (-zero, -one, anchor)] + xor_gate(old_flag, one, next_flag) + rows
        count += len(local)
        largest = max(largest,max(abs(t) for row in local for t in row))
        old_flag = next_flag
        text = clause_text(local)
        if half is None:
            part = text.encode().ljust(width)
        elif half[0] == "left":
            _, lp, lo, prefix = half
            start = text + f"{lp} {lo} "
            assert len(start) + len(prefix) <= width
            part = start.ljust(width-len(prefix)).encode() + prefix.encode()
            count += 1
        else:
            _, suffix = half
            part = (suffix + " 0\n" + text).encode().ljust(width)
        assert len(part) == width
        parts.append(part)
        owners.append(owner)
    header = f"p cnf {largest} {count}\n" + clause_text(old_rows[:7])
    parts.insert(0, header.encode().ljust(width))
    raw = b"".join(parts)
    assert len(raw) == width*(d+1) and (len(raw)*8 + 1).bit_length() == h
    return raw, width, owners


def changed_words(raw, other, width):
    assert len(raw) == len(other)
    return {i//width for i in range(0,len(raw),width)
            if raw[i:i+width] != other[i:i+width]}


def audit():
    rng = Random(3953)
    counts = dict(bases=0, flips=0, owners=0, signs=0, parity_bits=0)
    for n, lanes, r, size in ((3,1,4,1), (3,2,4,2), (6,1,4,1)):
        layers = make_layers(n,lanes,733)
        symbols = [rng.randrange(1 << lanes) for _ in range(n)]
        xs = [rng.randrange(1 << size) for _ in range(r)]
        ys = [rng.randrange(1 << size) for _ in range(r)]
        def verdict(s,x,y,flags):
            g = sum(all(s[v] >> j & 1 for v in t)
                    for j, layer in enumerate(layers) for t in layer)
            ip = sum((u & v).bit_count() for u,v in zip(x,y))
            return bool((g + ip + sum(flags)) % 2)
        _, width, owners = render(symbols, layers, xs, ys, size)
        d = len(owners)-1
        for sign in (0, 1):
            flags = [rng.randrange(2) for _ in range(d)]
            flags[0] ^= sign ^ verdict(symbols, xs, ys, flags)
            raw, check, roles = render(symbols, layers, xs, ys, size, flags)
            assert roles == owners and width == check
            clauses = read_clauses(raw)
            assert dpll(clauses) == unit_result(clauses) == bool(sign)
            counts["bases"] += 1
            for j in range(d):
                flags[j] ^= 1
                changed, _, _ = render(symbols,layers,xs,ys,size,flags)
                flags[j] ^= 1
                assert changed_words(raw,changed,width) == {j+1}
                start, end = (j+1)*width, (j+2)*width
                assert sum((a^b).bit_count() for a,b in zip(raw[start:end],changed[start:end])) == 1
                assert dpll(read_clauses(changed)) == (not sign)
                counts["flips"] += 1
            for tag, values, nbits in (('s',symbols,lanes), ('x',xs,size), ('y',ys,size)):
                for j in range(len(values)):
                    for bit in range(nbits):
                        values[j] ^= 1 << bit
                        changed, _, _ = render(symbols,layers,xs,ys,size,flags)
                        assert changed_words(raw,changed,width) == {
                            i for i,owner in enumerate(owners) if owner == (tag,j)}
                        assert dpll(read_clauses(changed)) == verdict(symbols,xs,ys,flags)
                        values[j] ^= 1 << bit
                        counts["owners"] += 1
        if n == 3 and lanes == 1:
            # With public banks fixed, recover both GIP signs for each choice
            # of the two independent public contributions to the verdict.
            for parity_target, ip_target in product((0,1), repeat=2):
                flags = [parity_target] + [0]*(d-1)
                px, py = [1]+[0]*(r-1), [ip_target]+[0]*(r-1)
                for s in product((0,1),repeat=n):
                    raw, _, _ = render(s,layers,px,py,size,flags)
                    assert dpll(read_clauses(raw)) == (all(s) ^ bool(parity_target ^ ip_target))
                    counts["signs"] += 1
            # With GIP and switches fixed, the full two-party truth table is IP.
            for x, y in product(product((0,1),repeat=r),repeat=2):
                flags = [1] + [0]*(d-1)
                raw, _, _ = render([1]*n,layers,x,y,size,flags)
                assert unit_result(read_clauses(raw)) == bool(sum(u*v for u,v in zip(x,y)) % 2)
                counts["parity_bits"] += 1
    return counts


if __name__ == "__main__":
    print(audit())
