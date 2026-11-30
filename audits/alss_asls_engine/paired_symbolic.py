"""Refute a difference after the six-LOAD negative-step erasure prefix."""
from provenance import verify_script


def check(width):
    word = f"(_ BitVec {width})"
    heap = f"(Array {word} {word})"
    zero = f"(_ bv0 {width})"
    lines = ["(set-logic QF_AUFBV)","(set-option :timeout 7000)"]
    for name,typ in (("m",heap),("c",word),("k",word),("v",word)):
        lines.append(f"(declare-const {name} {typ})")
    for name,expr in (("h",f"(select m {zero})"),("a","(bvsub h k)"),
                      ("b",f"(bvsub {zero} k)"),("d","(bvsub b k)")):
        lines.append(f"(define-fun {name} () {word} {expr})")
    for left,right in zip((zero,"c","a","h","d"),("c","a","h","d","b")):
        lines.append(f"(assert (bvult {left} {right}))")
    for addr in ("a","b","d"):
        lines.append(f"(assert (= (select m {addr}) {zero}))")
    final = []
    p_logs = []
    for side,mem in (("l","m"),("r","(store m c v)")):
        p = zero
        logs = []
        for i in range(6):
            x = f"x{side}{i}"
            lines.append(f"(define-fun {x} () {word} (select {mem} {p}))")
            nxt = f"p{side}{i}"
            lines.append(f"(define-fun {nxt} () {word} (bvsub {x} k))")
            state = f"m{side}{i}"
            lines.append(f"(define-fun {state} () {heap} (store (store {mem} {p} {p}) {x} c))")
            logs.append((p,x))
            p,mem = nxt,state
        p_logs.append(logs)
        final.append((p,mem))
    bad = [f"(distinct {l} {r})" for lp,rp in zip(*p_logs) for l,r in zip(lp,rp)]
    bad += [f"(= {p} c)" for p,_ in p_logs[0]]
    bad += [f"(distinct {l} {r})" for l,r in zip(*final)]
    lines += ["(assert (or " + " ".join(bad) + "))","(check-sat)"]
    query = "\n".join(lines)+"\n"
    return dict(width=width,**verify_script(query)),query
