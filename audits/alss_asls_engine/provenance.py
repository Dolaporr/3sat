"""Exact LOAD cuts with ordered STORE provenance."""
import re
import time
from search import solve


def cut_script(width, bound, payload, raw_last, premark, target=4, timeout=3500, raw_after_alu=False, rule="x-p", qualified_palette=False, marker_residue=None, initial_cursor=0, prefix_writes=None,
               alu_literal=None, store_marker=None):
    ty = f"(_ BitVec {width})"
    bv = lambda n: f"(_ bv{n} {width})"
    emit = ["(set-logic QF_BV)", f"(set-option :timeout {timeout})"]
    emit += [f"(declare-const c {ty})"]
    writes = [(bv(0),bv(0))] if premark == "zero" else [(bv(0),"c")] if premark == "marker" else []
    if prefix_writes is not None:
        writes = [(bv(a),bv(v)) for a,v in prefix_writes.items()]
    if rule in ("x+c","x-c"):
        emit.append(f"(declare-const k {ty})")
        if alu_literal is not None:
            emit.append(f"(assert (= k {bv(alu_literal)}))")
    if store_marker is not None:
        emit.append(f"(assert (= c {bv(store_marker)}))")
    if marker_residue is not None:
        emit.append(f"(assert (= ((_ extract 2 0) c) #b{marker_residue:03b}))")
    def update(p,x):
        if rule == "x-p":
            return f"(bvsub {x} {p})"
        if rule == "p+x":
            return f"(bvadd {p} {x})"
        if rule == "p-x":
            return f"(bvsub {p} {x})"
        if rule == "x+c":
            return f"(bvadd {x} k)"
        if rule == "x-c":
            return f"(bvsub {x} k)"
        raise ValueError(rule)
    for i in range(bound):
        emit += [f"(declare-const fresh{i} {ty})",
                 f"(assert (= ((_ extract 2 0) fresh{i}) #b000))"]
        p = bv(initial_cursor) if i == 0 else update(f"p{i-1}",f"x{i-1}")
        emit.append(f"(define-fun p{i} () {ty} {p})")
        x = f"fresh{i}"
        for addr, value in writes:
            x = f"(ite (= p{i} {addr}) {value} {x})"
        emit.append(f"(define-fun x{i} () {ty} {x})")
        values = {"p": f"p{i}", "c": "c", "x": f"x{i}"}
        at_p, at_x = payload.split("/")
        p_store = f"p{i}", values[at_p]
        if raw_after_alu:
            values["p"] = update(f"p{i}",f"x{i}")
        x_store = f"x{i}", values[at_x]
        writes += [p_store,x_store] if raw_last else [x_store,p_store]
    if qualified_palette:
        if (rule,payload) != ("x-p","p/c"):
            raise ValueError("the qualified lemma applies only to Batch 4")
        for i in range(bound):
            r = f"((_ extract 2 0) p{i})"
            emit.append(f"(assert (or (= {r} #b000) (= {r} ((_ extract 2 0) c)) "
                        f"(= {r} (bvneg ((_ extract 2 0) c)))))")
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


def qualified_fourth_residue(bound, marker_residue):
    """Drop the transition equations after applying the proved per-LOAD lemma.

    This overapproximation of the exact trace keeps only membership in the
    fixed three-residue palette, so its UNSAT result entails the original
    query. Splitting the marker residue makes all 64 jobs deterministic.
    """
    palette = sorted({0,marker_residue,(-marker_residue)%8})
    text = ["(set-logic QF_BV)", "(set-option :timeout 5000)"]
    for i in range(bound):
        values = " ".join(f"(= p{i} #b{v:03b})" for v in palette)
        text += [f"(declare-const p{i} (_ BitVec 3))",f"(assert (or {values}))"]
    for v in range(8):
        values = " ".join(f"(= p{i} #b{v:03b})" for i in range(bound))
        text.append(f"(define-fun hit{v} () Bool (or {values}))")
    from itertools import combinations
    four_hits = ["(and " + " ".join(f"hit{v}" for v in chosen) + ")"
                 for chosen in combinations(range(8),4)]
    text += ["(assert (or " + " ".join(four_hits) + "))", "(check-sat)"]
    return "\n".join(text)+"\n"
