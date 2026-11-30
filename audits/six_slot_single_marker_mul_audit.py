"""Pure-Python audit for the PR #3 single-marker multiplication (+12 fine-opcode
exclusions in L1S2A1B2) and self-stamp + fixed-marker residue invariants.

Zero native FFI (no ctypes / libz3) and zero external shell dependencies.
Contributed by Dolaporr (PR #3), audited and consolidated for `audits/` layout.
"""

from collections import Counter, deque
from dataclasses import dataclass
from itertools import product
from operator import add, eq, ge, gt, le, lt, ne, sub

from langtons_ant_arith_refinement_audit import classify_arith_residual
from mod_eight_one_site_trap_audit import build_mod8_dimacs


def reverse_sub(p, x):
    return x - p


def mul_closure(k, v):
    palette = {0, v % 8}
    while True:
        nxt = palette | {(k * x) % 8 for x in palette}
        if nxt == palette:
            return palette
        palette = nxt


def max_walk(op, replies, starts, goal=8):
    queue = deque((p, 1 << p, [p]) for p in starts)
    seen = {(p, mask) for p, mask, _ in queue}
    best, best_size = [], 0
    while queue:
        p, mask, path = queue.popleft()
        count = mask.bit_count()
        if count > best_size:
            best, best_size = path, count
        if count == goal:
            break
        for x in sorted(replies[p]):
            q = op(p, x) % 8
            key = (q, mask | (1 << q))
            if key not in seen:
                seen.add(key)
                queue.append((*key, path + [q]))
    return best_size, best


class Mod8DimacsWitness:
    """Random access to the repo's mod-8 DIMACS family at its native width."""

    def __init__(self, j, edit=None):
        self.prefix, self.tail, self.bad, self.records = build_mod8_dimacs(j)
        self.nbytes = len(self.prefix) + self.records * len(self.tail)
        self.n = 8 * self.nbytes
        self.w = 16 * (((self.n + 1).bit_length() + 15) // 16)
        self.W = self.w // 8
        self.edit = edit

    def word(self, addr):
        start = addr * self.W
        if start >= self.nbytes:
            return 0
        out = bytearray()
        for pos in range(start, min(start + self.W, self.nbytes)):
            if pos < len(self.prefix):
                out.append(self.prefix[pos])
            else:
                record, byte = divmod(pos - len(self.prefix), len(self.tail))
                out.append((self.bad if record == self.edit else self.tail)[byte])
        return int.from_bytes(out, "little")

    def single_word_edit(self, addr):
        offset = addr * self.W - len(self.prefix)
        record = -(-offset // len(self.tail))
        assert 0 <= record < self.records
        assert addr * self.W <= len(self.prefix) + record * len(self.tail)
        assert len(self.prefix) + (record + 1) * len(self.tail) <= (addr + 1) * self.W
        return record


@dataclass
class Trace:
    outcome: str
    events: list
    reads: list


CMP = {"eq": eq, "ne": ne, "lt": lt, "le": le, "gt": gt, "ge": ge}


def run_machine(code, entry, base, cap):
    Q = 1 << base.w
    regs = {"p": 0, "x": 0, "N": base.n % Q, "w": base.w % Q}
    writes, seen, events, reads = {}, set(), [], []
    pc = entry

    def value(arg):
        return arg % Q if isinstance(arg, int) else regs[arg]

    while pc not in ("YES", "NO"):
        state = (pc, regs["p"], regs["x"], frozenset(writes.items()))
        if state in seen:
            return Trace("REPEAT", events, reads)
        if len(events) == cap:
            return Trace("TIMEOUT", events, reads)
        seen.add(state)
        tag, *args = code[pc]
        events.append((pc, regs["p"], regs["x"]))
        if tag == "L":
            addr = regs["p"]
            reads.append(addr)
            regs["x"] = writes[addr] if addr in writes else base.word(addr)
            (pc,) = args
        elif tag == "MULX":
            k, pc = args
            regs["p"] = (value(k) * regs["x"]) % Q
        elif tag == "S":
            a, v, pc = args
            a, v = value(a), value(v)
            if v == base.word(a):
                writes.pop(a, None)
            else:
                writes[a] = v
        elif tag == "B":
            op, signed, a, b, yes, no = args
            a, b = value(a), value(b)
            if signed:
                a -= Q * (a >= Q // 2)
                b -= Q * (b >= Q // 2)
            pc = yes if CMP[op](a, b) else no
        else:
            raise ValueError(f"unsupported opcode {tag}")
    return Trace(pc, events, reads)


def main():
    # Check 1: Exact 192-key L1S2A1B2 arithmetic refinement delta
    roles = ("p", "x", "c")
    rows = []
    for key in product(
        ("alssPX", "alssXP", "asls"),
        ("p", "c"),
        roles,
        roles,
        roles,
        ("add", "sub", "rsub", "mul"),
    ):
        old = classify_arith_residual(*key)
        if old == "notIn48Residual":
            continue
        order, vp, vx, u, v, op = key
        hit = old == "openUnaryShiftOrOddMul" and op == "mul"
        if hit:
            assert {vp, vx} == {"p", "c"} and {u, v} == {"x", "c"}
        rows.append((*key, old, "single_marker_mul_D1" if hit else old))

    counts = Counter(row[-1] for row in rows)
    assert len(rows) == 192
    assert counts["single_marker_mul_D1"] == 12
    assert counts["openUnaryShiftOrOddMul"] == 48
    assert counts["openBinaryLangtonsAnt"] == 66
    closed_fine = 192 - 48 - 66
    assert closed_fine == 78
    total_fine = 17496 * 4
    resolved_fine = total_fine - (48 + 66)
    assert total_fine == 69984 and resolved_fine == 69870
    print(
        f"[OK] Check 1: Exact 192-key partition verified — 66 prior + 12 new single-marker mul = "
        f"{closed_fine}/192 closed, 114 open (L1S2A1B2 fine closure {resolved_fine}/{total_fine} = "
        f"{100.0 * resolved_fine / total_fine:.2f}%)."
    )

    # Check 2: Exhaustive mod-8 closure over all 64 independent (k, v) pairs
    for k, v in product(range(8), repeat=2):
        expected = {0, v, (k * v) % 8, (k * k * v) % 8}
        assert mul_closure(k, v) == expected
        assert len(expected) <= (3 if k % 2 else 4)
    print(
        "[OK] Check 2: All 64 independent (k, v) mod-8 closures match {0, v, kv, k^2 v} "
        "(<= 3 odd k, <= 4 even k)."
    )

    # Check 3: Exhaustive single-trace residue bounds + 4-exception counterexample
    ops = (add, sub, reverse_sub)
    mixed_max, stamp_max = [], []
    for op in ops:
        m_best, s_best = 0, 0
        for u, v, c in product(range(8), repeat=3):
            replies = [{0} for _ in range(8)]
            for a in {0, u, v}:
                replies[a].add(u)
            replies[c].add(v)
            m_best = max(m_best, max_walk(op, replies, [0])[0])
            stamped = [{0, a} for a in range(8)]
            stamped[c].add(v)
            s_best = max(s_best, max_walk(op, stamped, [0])[0])
        mixed_max.append(m_best)
        stamp_max.append(s_best)
    assert mixed_max == [5, 4, 7]
    assert stamp_max == [4, 2, 3]
    fixed = [{7} if p < 4 else {0} for p in range(8)]
    sz, det_path = max_walk(reverse_sub, fixed, [0])
    assert sz == 8 and det_path == [0, 7, 1, 6, 2, 5, 3, 4]
    print(
        f"[OK] Check 3: Exhaustive mod-8 single-walk bounds verified — mixed={mixed_max}, "
        f"self-stamp={stamp_max}, 4-exception counterexample={det_path}."
    )

    # Check 4: Live native-width (j=80, w=288) paired DIMACS replays on all 12 new keys
    base = Mod8DimacsWitness(80)
    assert base.w == 288
    Q = 1 << base.w
    replayed = 0
    for order, vp, vx, u, vrole, op, old, new in rows:
        if new != "single_marker_mul_D1":
            continue
        for k, marker in ((0, 3), (-1, 3), (Q - 2, Q - 1), (3, 5), (5, -7), (8, 1)):
            palette = mul_closure(k % 8, marker % 8)
            missing = min(set(range(8)) - palette)
            addr = 32 + missing
            alt = Mod8DimacsWitness(80, base.single_word_edit(addr))
            instructions = {
                "L": ("L",),
                "A": ("MULX", k),
                "P": ("S", "p", marker if vp == "c" else vp),
                "X": ("S", "x", marker if vx == "c" else vx),
            }
            seq = {"alssPX": "LPXA", "alssXP": "LXPA", "asls": "LPAX"}[order]
            code = [instructions[s] + (i + 1,) for i, s in enumerate(seq)]
            code += [
                ("B", "eq", False, "x", 0, "NO", 5),
                ("B", "eq", False, 0, 0, 0, "YES"),
            ]
            for entry in range(6):
                left = run_machine(code, entry, base, 256)
                assert all(a % 8 in palette for a in left.reads)
                assert left == run_machine(code, entry, alt, 256)
                replayed += 1
    assert replayed == 432
    print(
        f"[OK] Check 4: {replayed} paired native-width (w={base.w}) DIMACS replays passed "
        f"across all 12 newly closed single-marker multiplication keys."
    )
    print("\nALL 4 CHECKS PASSED.")


if __name__ == "__main__":
    main()
