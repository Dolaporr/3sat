"""Trace the additive-cursor operand slice on six fixed code slots and sparse RAM."""
from dataclasses import dataclass
from operator import eq, ne, lt, le, gt, ge
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from mod_eight_one_site_trap_audit import build_mod8_dimacs


class Witness:
    """Random access to upstream's 10^j-clause DIMACS family at its native width."""
    def __init__(self, j, edit=None):
        self.prefix, self.tail, self.bad, self.records = build_mod8_dimacs(j)
        self.nbytes = len(self.prefix) + self.records * len(self.tail)
        self.n = 8 * self.nbytes
        self.w = 16 * (((self.n + 1).bit_length() + 15) // 16)
        self.W = self.w // 8
        self.edit = edit
        if edit is not None and not 0 <= edit < self.records:
            raise ValueError("tail index outside file")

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
        offset = addr*self.W - len(self.prefix)
        record = -(-offset // len(self.tail))
        if not 0 <= record < self.records or not (
            addr*self.W <= len(self.prefix) + record*len(self.tail)
            and len(self.prefix) + (record+1)*len(self.tail) <= (addr+1)*self.W
        ):
            raise ValueError("no whole tail clause in this word")
        return record


@dataclass
class Trace:
    outcome: str
    events: list
    reads: list


CMP = {"eq": eq, "ne": ne, "lt": lt, "le": le, "gt": gt, "ge": ge}


def run(code, entry, base, cap):
    if len(code) != 6 or not 0 <= entry < 6 or cap < 0:
        raise ValueError("six slots, a valid entry and a nonnegative budget required")
    Q = 1 << base.w
    regs = {"p": 0, "x": 0, "N": base.n % Q, "w": base.w % Q}
    writes, seen, events, reads = {}, set(), [], []
    pc = entry

    def value(arg):
        return arg % Q if isinstance(arg, int) else regs[arg]

    while pc not in ("YES", "NO"):
        if not isinstance(pc, int) or not 0 <= pc < 6:
            raise ValueError("invalid successor")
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
            pc, = args
        elif tag == "A":
            op, pc = args
            p, x = regs["p"], regs["x"]
            regs["p"] = {"add": p+x, "sub": p-x, "rev": x-p}[op] % Q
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
                a -= Q * (a >= Q//2)
                b -= Q * (b >= Q//2)
            pc = yes if CMP[op](a,b) else no
        else:
            raise ValueError(f"unsupported opcode {tag}")
    return Trace(pc, events, reads)
