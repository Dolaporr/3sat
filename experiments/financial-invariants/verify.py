"""Run with Python 3 and the system Z3 shared library. No network or wallet."""
import ctypes as C
import ctypes.util
import itertools
import json
import re

lib = C.CDLL(ctypes.util.find_library("z3") or "libz3.so.4")


def bind(name, result, *args):
    fn = getattr(lib, "Z3_" + name)
    fn.restype, fn.argtypes = result, args
    return fn


ptr = C.c_void_p
mk_config = bind("mk_config", ptr)
mk_context = bind("mk_context", ptr, ptr)
del_config = bind("del_config", None, ptr)
del_context = bind("del_context", None, ptr)
evaluate = bind("eval_smtlib2_string", C.c_char_p, ptr, C.c_char_p)
version = bind("get_full_version", C.c_char_p)


def query(script):
    config = mk_config()
    ctx = mk_context(config)
    del_config(config)
    try:
        return evaluate(ctx, script.encode()).decode().strip()
    finally:
        del_context(ctx)


names = "payer receiver reserve quantity rate".split()
bounds = (15, 15, 15, 3, 3)
modes = ("reference", "lost_credit", "early_division", "narrow_product", "wrong_reserve")


def replay(state, mode):
    payer, receiver, reserve, quantity, rate = state
    full = quantity * rate // 4
    due = full
    if mode == "early_division":
        due = (quantity // 4) * rate
    if mode == "narrow_product":
        due = (quantity * rate % 8) // 4
    expected = (payer, receiver, reserve)
    if full <= payer and receiver + full <= 15:
        expected = payer - full, receiver + full, reserve
    actual = (payer, receiver, reserve)
    if due <= payer and receiver + due <= 15:
        actual = (payer - due, receiver + (0 if mode == "lost_credit" else due),
                  reserve ^ int(mode == "wrong_reserve" and due > 0))
    return expected, actual


def model(mode):
    parts = [f"(declare-const {n} Int) (assert (<= 0 {n} {b}))" for n, b in zip(names, bounds)]
    def define(n, expr):
        parts.append(f"(define-fun {n} () Int {expr})")
    define("ideal", "(div (* quantity rate) 4)")
    # The implementation multiplies in a finite word; division and guards use Int.
    width = 3 if mode == "narrow_product" else 4
    product = f"(bv2int (bvmul ((_ int2bv {width}) quantity) ((_ int2bv {width}) rate)))"
    define("due", "(* (div quantity 4) rate)" if mode == "early_division" else f"(div {product} 4)")
    def accepted(d):
        return f"(and (<= {d} payer) (<= (+ receiver {d}) 15))"
    for tag, d in (("e", "ideal"), ("a", "due")):
        define(tag+"p", f"(ite {accepted(d)} (- payer {d}) payer)")
        credit = "0" if tag == "a" and mode == "lost_credit" else d
        define(tag+"r", f"(ite {accepted(d)} (+ receiver {credit}) receiver)")
    define("locked", f"(ite (and {accepted('due')} (> due 0)) (+ reserve (ite (= (mod reserve 2) 0) 1 (- 1))) reserve)"
           if mode == "wrong_reserve" else "reserve")
    return "\n".join(parts)


def run(mode):
    pre = model(mode)
    props = {"conservation": "(= (+ payer receiver reserve) (+ ap ar locked))",
             "isolation": "(= reserve locked)", "settlement": "(and (= ep ap) (= er ar))"}
    result = {}
    for label, prop in props.items():
        script = pre + f"\n(assert (not {prop}))\n"
        status = query(script + "(check-sat)")
        if status == "unsat":
            result[label] = status
            continue
        if status != "sat":
            raise RuntimeError(status)
        # Fix the least feasible value per coordinate. This proves lexicographic
        # minimality independently of Z3's arbitrary initial model.
        state = []
        for n, hi in zip(names, bounds):
            low = 0
            while low < hi:
                mid = (low + hi) // 2
                answer = query(script + f"(assert (<= {n} {mid})) (check-sat)")
                if answer == "sat":
                    hi = mid
                elif answer == "unsat":
                    low = mid + 1
                else:
                    raise RuntimeError(answer)
            state.append(low)
            script += f"(assert (= {n} {low}))\n"
        values = query(script + "(check-sat) (get-value (ap ar locked ep er))")
        pairs = dict((n, int(v)) for n, v in re.findall(r"\((\w+) (\d+)\)", values))
        expected, actual = replay(state, mode)
        assert actual == tuple(pairs[n] for n in ("ap","ar","locked"))
        assert expected == (pairs["ep"], pairs["er"], state[2])
        result[label] = {"state":state, "expected":expected, "actual":actual}
    return result


def test():
    results = {m:run(m) for m in modes}
    # Exhaustive, independent concrete check of every status AND least witness.
    for m in modes:
        first = {}
        for state in itertools.product(*(range(b+1) for b in bounds)):
            expected, actual = replay(state, m)
            for key, valid in zip(("conservation","isolation","settlement"),
                    (sum(state[:3]) == sum(actual), state[2] == actual[2], expected[:2] == actual[:2])):
                if not valid:
                    first.setdefault(key, list(state))
        for key, outcome in results[m].items():
            assert first.get(key) == (None if outcome == "unsat" else outcome["state"])
        assert bool(first) == (m != "reference")
    print(json.dumps({"z3":version().decode(),"states_per_mode":65536,"results":results},indent=2))


if __name__ == "__main__":
    test()
