"""Exact dual-STORE machine with explicit instruction-entry semantics."""
from dataclasses import dataclass


ORDERS = {"alssPX": "LPXA", "alssXP": "LXPA", "aslsLSAS": "LPAX",
          "aslsSLSA": "XLPA"}


@dataclass(frozen=True)
class MachineSpec:
    width: int
    order: str
    entry: int = 0

    def __post_init__(self):
        if self.width < 3 or self.order not in ORDERS or self.entry not in range(4):
            raise ValueError("invalid width, schedule or entry")

    @property
    def memory_size(self):
        return 1 << self.width


@dataclass(frozen=True)
class OperandConfig:
    rule: str
    p_payload: str
    x_payload: str
    p_marker: int = 1
    x_marker: int = 1
    alu_literal: int = 1

    def __post_init__(self):
        if self.rule not in {"x-p", "p+x", "p-x", "x+c", "x-c"}:
            raise ValueError("unsupported cursor rule")
        if {self.p_payload, self.x_payload} - {"p", "x", "c"}:
            raise ValueError("unsupported STORE payload")


def replay(spec, operands, initial, load_limit, *, read_original=None, tagged=False, observer=None):
    q = spec.memory_size
    if any(not 0 <= a < q or not 0 <= v < q for a, v in initial.items()):
        raise ValueError("initial words or addresses out of range")
    memory = initial.copy()
    p = x = 0
    trace = []
    provenance = {}
    code = ORDERS[spec.order]
    for step in range(load_limit * 4):
        site = code[(spec.entry + step) % 4]
        if site == "L":
            x = memory[p] if p in memory else (read_original(p) if read_original else 0)
            source = provenance.get(p, "original")
            trace.append((p, x, source) if tagged else (p, x))
            if observer:
                observer("L",p,x,source,memory)
            if len(trace) == load_limit:
                break
        elif site == "P":
            provenance[p] = "cursor_store"
            memory[p] = {"p": p, "x": x, "c": operands.p_marker % q}[operands.p_payload]
            if observer:
                observer("P",p,memory[p],"cursor_store",memory)
        elif site == "X":
            provenance[x] = "raw_store"
            memory[x] = {"p": p, "x": x, "c": operands.x_marker % q}[operands.x_payload]
            if observer:
                observer("X",x,memory[x],"raw_store",memory)
        else:
            c = operands.alu_literal
            p = {"x-p": x-p, "p+x": p+x, "p-x": p-x, "x+c": x+c, "x-c": x-c}[operands.rule] % q
    return trace


def cluster_keys(rule, payload):
    """Keep the exact operand spellings and ledger schedule names."""
    if rule in {"p+x", "x+c"}:
        other = "p" if rule == "p+x" else "c"
        spellings = (("x", other, "add"), (other, "x", "add"))
    else:
        a, b = rule.split("-")
        spellings = ((a,b,"sub"), (b,a,"rsub"))
    return [(order, *payload, *s) for order in ("alssPX", "alssXP", "asls") for s in spellings]
