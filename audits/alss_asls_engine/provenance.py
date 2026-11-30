"""Exact reverse-subtraction LOAD cuts with ordered STORE provenance."""
import re
import time
from search import solve


def cut_script(width, bound, payload, raw_last, premark, target=4, timeout=3500, raw_after_alu=False):
    ty = f"(_ BitVec {width})"
    bv = lambda n: f"(_ bv{n} {width})"
    emit = ["(set-logic QF_BV)", f"(set-option :timeout {timeout})"]
    emit += [f"(declare-const c {ty})"]
    writes = [(bv(0),bv(0))] if premark == "zero" else [(bv(0),"c")] if premark == "marker" else []
    for i in range(bound):
        emit += [f"(declare-const fresh{i} {ty})",
                 f"(assert (= ((_ extract 2 0) fresh{i}) #b000))"]
        p = bv(0) if i == 0 else f"(bvsub x{i-1} p{i-1})"
        emit.append(f"(define-fun p{i} () {ty} {p})")
        x = f"fresh{i}"
        for addr, value in writes:
            x = f"(ite (= p{i} {addr}) {value} {x})"
        emit.append(f"(define-fun x{i} () {ty} {x})")
        p_store = f"p{i}", "c" if payload == "c/p" else f"p{i}"
        raw_cursor = f"(bvsub x{i} p{i})" if raw_after_alu else f"p{i}"
        x_store = f"x{i}", raw_cursor if payload == "c/p" else "c"
        writes += [p_store,x_store] if raw_last else [x_store,p_store]
    hits = []
    for r in range(8):
        matches = " ".join(f"(= ((_ extract 2 0) p{i}) #b{r:03b})" for i in range(bound))
        hits.append(f"(ite (or {matches}) 1 0)")
    # Use a bit-vector count to stay within QF_BV.
    hits = [s.replace(" 1 0)", " #b0001 #b0000)") for s in hits]
    count = hits[0]
    for hit in hits[1:]:
        count = f"(bvadd {count} {hit})"
    emit += [f"(assert (bvuge {count} (_ bv{target} 4)))", "(check-sat)"]
    return "\n".join(emit) + "\n"


def verify_script(text, fields=()):
    start = time.perf_counter()
    version, result = solve(text)
    record = dict(status=result[0], z3=version, seconds=round(time.perf_counter()-start,5))
    if result[0] == "sat" and fields:
        _, model = solve(text + "(get-value (" + " ".join(fields) + "))\n")
        if model[0] == "sat":
            record["model"] = dict(re.findall(
                r"\(([\w]+) (true|false|#x[0-9a-f]+|#b[01]+)\)", " ".join(model)
            ))
    return record
