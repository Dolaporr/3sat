"""Check the projected unary invariant obligations for both update signs."""
from provenance import verify_script


def parity_checks(sign, payload):
    op = "bvadd" if sign == "x+c" else "bvsub"
    declared = "(set-logic QF_BV)\n" + "".join(
        f"(declare-const {v} (_ BitVec 3))\n" for v in ("p","x","c","k","a","b"))
    ev = lambda name: f"(= ((_ extract 0 0) {name}) #b0)"
    revised = []
    for guard in (False, True):
        checks = {}
        for obligation in ("initialization","inductiveness","implication"):
            cmds = []
            if obligation == "initialization":
                cmds += ["(assert (= p #b000))","(assert (= x #b000))"]
                cmds += [f"(assert (not {ev('p')}))"]
            elif obligation == "inductiveness":
                cmds += [f"(assert {ev('p')})", f"(assert {ev('k')})"]
                if guard or "c" not in payload:
                    cmds += [f"(assert {ev('c')})"]
                # A LOAD may read original even memory or a STORE payload.
                source = f"(or {ev('x')} (= x c))" if "c" in payload else ev("x")
                cmds += [f"(assert {source})"]
                cmds += [f"(define-fun next () (_ BitVec 3) ({op} x k))",
                         f"(assert (not {ev('next')}))"]
            else:
                cmds += [f"(assert {ev('p')})", "(assert (= ((_ extract 0 0) p) #b1))"]
            checks[obligation] = verify_script(declared+"\n".join(cmds)+"\n(check-sat)\n",
                                               ("p","x","c","k"))
        revised.append(dict(marker_aligned=guard,checks=checks))
        if all(c["status"]=="unsat" for c in checks.values()):
            break
    assert all(c["status"]=="unsat" for c in revised[-1]["checks"].values())
    return revised
