"""Z3 checks for exact single-walk maxima, via reachability without visited masks."""
from contextlib import redirect_stdout
from ctypes import CDLL, c_char_p, c_void_p
from ctypes.util import find_library
from io import StringIO
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from six_slot_store_orbits_smt import emit_closure, name


def query(stamp, bounds):
    emit_closure(stamp)
    print("(assert (not unrestricted))")
    for op, maximum in enumerate(bounds):
        for size in (maximum, maximum+1):
            terms = []
            for sites in combinations(range(8),size):
                conditions = [name(8,0,q) for q in sites]
                for p,q in combinations(sites,2):
                    conditions.append(f"(or {name(8,p,q)} {name(8,q,p)})")
                terms.append("(and " + " ".join(conditions) + ")")
            print("(push 1)")
            print(f"(assert (= op #b{op:02b}))")
            print("(assert (or " + " ".join(terms) + "))")
            print("(check-sat)\n(pop 1)")


def solve(script):
    lib = CDLL(find_library("z3") or "libz3.so.4")
    def bind(name, result, *args):
        f = getattr(lib, name)
        f.restype, f.argtypes = result, args
        return f
    cfg = bind("Z3_mk_config", c_void_p)()
    ctx = bind("Z3_mk_context", c_void_p, c_void_p)(cfg)
    try:
        answer = bind("Z3_eval_smtlib2_string", c_char_p, c_void_p, c_char_p)(ctx,script.encode())
        return bind("Z3_get_full_version",c_char_p)().decode(), answer.decode().split()
    finally:
        bind("Z3_del_context",None,c_void_p)(ctx)
        bind("Z3_del_config",None,c_void_p)(cfg)


if __name__ == "__main__":
    for stamp,bounds in ((False,(5,4,7)),(True,(4,2,3))):
        with redirect_stdout(StringIO()) as output:
            query(stamp,bounds)
        version, answers = solve(output.getvalue())
        assert answers == ["sat","unsat"] * 3
        print(version, "stamp" if stamp else "mixed", bounds, answers)
