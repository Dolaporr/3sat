"""Materialize symbolic read replies, then validate via instruction replay."""
from machine import MachineSpec, OperandConfig, ORDERS, replay
from invariants import residue_mask


def validate_shared(result):
    marked = {0} if result["premarked"] else set()
    memory = {}
    for p, x in result["trace"]:
        if p in marked:
            if x != 1:
                raise ValueError("marked LOAD did not return the marker")
        else:
            if x % 8 or p in memory:
                raise ValueError("fresh LOAD violates the initial memory model")
            memory[p] = x
        marked.update((p,x))
    for name, code in ORDERS.items():
        for entry in range(4):
            prefix = (code[entry:] + code[:entry]).split("L", 1)[0]
            if ("P" in prefix or "X" in prefix) != result["premarked"]:
                continue
            spec = MachineSpec(result["width"], name, entry)
            trace = replay(spec, OperandConfig("x-p","c","c"), memory, result["loads"])
            if trace != result["trace"] or residue_mask(trace) != 255:
                raise ValueError(f"replay failed for {spec}")
    return {a:x for a,x in memory.items() if x}
