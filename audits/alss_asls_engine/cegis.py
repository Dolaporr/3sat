"""Refine a LOAD-cut invariant using separate SMT proof obligations."""
from provenance import verify_script


def query(width, clauses, obligation, rule="x-p"):
    q = 1 << width
    ty = f"(_ BitVec {width})"
    bv = lambda n: f"(_ bv{n} {width})"
    zero = bv(0)
    ar = f"(Array {ty} {ty})"
    lines = ["(set-logic QF_AUFBV)", "(set-option :timeout 6000)",
             f"(declare-const m {ar})", f"(declare-const p {ty})",
             f"(declare-const c {ty})", "(declare-const rawLast Bool)",
             "(declare-const prefixOwn Bool)", "(declare-const prefixMarker Bool)"]
    def low(t):
        return f"((_ extract 2 0) {t})"
    def select(mem,a):
        return f"(select {mem} {a})"
    def palette(cursor):
        c = low("c")
        terms = {
            "x-p": ("#b000",c,f"(bvneg {c})"),
            "p-x": ("#b000",f"(bvneg {c})"),
            "p+x": ("#b000",c,f"(bvadd {c} {c})",f"(bvshl {c} #b010)"),
        }[rule]
        return "(or " + " ".join(f"(= {low(cursor)} {t})" for t in terms) + ")"

    if rule != "x-p":
        lines.append("(assert (not rawLast))")

    def basic(mem, cursor):
        rs = [palette(cursor)]
        terms = ["(or " + " ".join(rs) + ")"]
        if "stable_zero" in clauses:
            terms.append(f"(or (= {select(mem,zero)} {zero}) (= {select(mem,zero)} c))")
        if "address_guard" in clauses:
            for n in range(q):
                a = bv(n)
                value = select(mem,a)
                terms.append(f"(or (= {low(value)} #b000) (= {value} {a}) "
                             f"(and (= {value} c) (or (= {low(a)} #b000) (= {low(a)} {low('c')}))))")
        return "(and " + " ".join(terms) + ")"

    def inv(mem,cursor):
        result = basic(mem,cursor)
        if "reset_sink" in clauses:
            m0 = select(mem,zero)
            mc = select(mem,"c")
            result = f"(or {result} (and (or (= {m0} {zero}) (= {m0} c)) "
            result += f"(or (= {cursor} {zero}) (and (= {cursor} c) (= {mc} c)))))"
        return result

    def turn(mem,cursor):
        lines.append(f"(define-fun x () {ty} {select(mem,cursor)})")
        update = {"x-p":f"(bvsub x {cursor})","p-x":f"(bvsub {cursor} x)",
                  "p+x":f"(bvadd {cursor} x)"}[rule]
        lines.append(f"(define-fun nextP () {ty} {update})")
        lines.append(f"(define-fun nextM () {ar} (ite rawLast "
                     f"(store (store {mem} {cursor} {cursor}) x c) "
                     f"(store (store {mem} x c) {cursor} {cursor})))")
    if obligation == "initialization":
        for a in range(q):
            lines.append(f"(assert (= {low(select('m',bv(a)))} #b000))")
        lines.append(f"(define-fun startM () {ar} (ite prefixMarker (store m {zero} c) "
                     f"(ite prefixOwn (store m {zero} {zero}) m)))")
        turn("startM",zero)
        lines.append(f"(assert (not {inv('nextM','nextP')}))")
    elif obligation == "inductiveness":
        turn("m","p")
        lines += [f"(assert {inv('m','p')})",f"(assert (not {inv('nextM','nextP')}))"]
    else:
        # The desired uniform obstruction uses a fixed three-element palette.
        lines += [f"(assert {inv('m','p')})", f"(assert (not {palette('p')}))"]
    lines.append("(check-sat)")
    fields = ["p","c","rawLast","prefixMarker","prefixOwn"]
    if obligation != "implication":
        fields += ["x","nextP"]
    return "\n".join(lines)+"\n", fields


def synthesize(width):
    clauses = ()
    attempts = []
    for _ in range(4):
        outcomes = {}
        for obligation in ("initialization","inductiveness","implication"):
            text, fields = query(width,clauses,obligation)
            outcomes[obligation] = verify_script(text,fields)
        attempts.append(dict(clauses=clauses,checks=outcomes))
        if all(r["status"] == "unsat" for r in outcomes.values()):
            return dict(width=width,attempts=attempts,finite_candidate=clauses)
        counter = outcomes["inductiveness"].get("model", {})
        if not counter:
            break
        if "address_guard" not in clauses:
            repair = "address_guard"
        elif counter["x"] == counter["p"] and "stable_zero" not in clauses:
            repair = "stable_zero"
        elif counter["x"] == counter["p"] and "reset_sink" not in clauses:
            repair = "reset_sink"
        else:
            break
        attempts[-1]["repair"] = repair
        clauses += (repair,)
    return dict(width=width,attempts=attempts,finite_candidate=None)
