"""Emit QF_BV. Run with python3 audits/six_slot_store_orbits_smt.py | z3 -in."""
from itertools import combinations, product


def bv(n):
    return f"#b{n % 8:03b}"


def name(stage, p, q):
    return f"r_{stage}_{p}_{q}"


def emit_closure(stamp=False):
    print("(set-logic QF_BV)")
    for var in ("u", "v", "c"):
        print(f"(declare-const {var} (_ BitVec 3))")
    print("(declare-const op (_ BitVec 2))")
    print("(assert (bvule op #b10))")
    print("(declare-const unrestricted Bool)")
    pairs = list(product(range(8), repeat=2))
    for p, q in pairs:
        # Solve the three updates for the reply that takes p to q.
        x = f"(ite (= op #b00) {bv(q-p)} (ite (= op #b01) {bv(p-q)} {bv(q+p)}))"
        raw_target = f"(or (= {bv(p)} #b000) (= {bv(p)} u) (= {bv(p)} v))"
        allowed = f"(or unrestricted (= x #b000) (and (= x u) {raw_target}) (and (= x v) (= {bv(p)} c)))"
        if stamp:
            allowed = f"(or unrestricted (= x #b000) (= x {bv(p)}) (and (= x v) (= {bv(p)} c)))"
        edge = "true" if p == q else f"(let ((x {x})) {allowed})"
        print(f"(define-fun {name(0,p,q)} () Bool {edge})")
    for k in range(8):
        for p, q in pairs:
            via = f"(and {name(k,p,k)} {name(k,k,q)})"
            print(f"(define-fun {name(k+1,p,q)} () Bool (or {name(k,p,q)} {via}))")


def main():
    emit_closure()
    for q in range(8):
        print(f"(assert {name(8,0,q)})")
    for p, q in combinations(range(8), 2):
        print(f"(assert (or {name(8,p,q)} {name(8,q,p)}))")
    print("(check-sat-assuming (unrestricted))")
    print("(check-sat-assuming ((not unrestricted)))")


if __name__ == "__main__":
    main()
