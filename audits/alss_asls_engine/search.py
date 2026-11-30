"""QF_BV encoding of the exact shared-marker LOAD cuts for x-p."""
import re
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "store_orbit_review"))
from symbolic import solve


def script(width, bound, model=False, timeout=8000):
    """Both initial prefixes. Normalize odd c to one by a word-ring bijection.

    A previous LOAD and its raw reply are exactly the two addresses marked
    by that turn before the next LOAD. An unmarked address is fresh.
    """
    bv = lambda a: f"(_ bv{a} {width})"
    ty = f"(_ BitVec {width})"
    lines = ["(set-logic QF_BV)", f"(set-option :timeout {timeout})",
             "(declare-const premarked Bool)"]
    for i in range(bound):
        lines.append(f"(declare-const x{i} {ty})")
        p = bv(0) if i == 0 else f"(bvsub x{i-1} p{i-1})"
        lines.append(f"(define-fun p{i} () {ty} {p})")
        tests = [f"(and premarked (= p{i} {bv(0)}))"]
        for j in range(i):
            tests += [f"(= p{i} p{j})", f"(= p{i} x{j})"]
        marked = f"(or {' '.join(tests)})"
        lines.append(f"(assert (ite {marked} (= x{i} {bv(1)}) (= ((_ extract 2 0) x{i}) #b000)))")
    for r in range(8):
        hits = " ".join(f"(= ((_ extract 2 0) p{i}) #b{r:03b})" for i in range(bound))
        lines.append(f"(assert (or {hits}))")
    lines.append("(check-sat)")
    if model:
        fields = " ".join(f"p{i} x{i}" for i in range(bound))
        lines.append(f"(get-value (premarked {fields}))")
    return "\n".join(lines) + "\n"


def search(width, bound, timeout=8000):
    started = time.perf_counter()
    version, result = solve(script(width,bound,timeout=timeout))
    record = {"width": width, "loads": bound, "status": result[0], "z3": version,
              "timeout_ms_per_query": timeout}
    if result[0] == "sat":
        _, answer = solve(script(width,bound,model=True,timeout=timeout))
        if answer[0] != "sat":
            raise RuntimeError("model extraction did not reproduce the SAT result")
        fields = dict(re.findall(r"\((premarked|[px]\d+) (true|false|#x[0-9a-f]+|#b[01]+)\)", " ".join(answer)))
        num = lambda value: int(value[2:], 16 if value[1] == "x" else 2)
        record["trace"] = [(num(fields[f"p{i}"]),num(fields[f"x{i}"])) for i in range(bound)]
        record["premarked"] = fields["premarked"] == "true"
    record["seconds"] = round(time.perf_counter()-started, 6)
    return record


def exhaustive_small(width):
    """Fixed point over all initial memories in the shared-marker cut model."""
    from collections import deque

    q = 1 << width
    queue = deque([(0,0,0),(0,1,0)])
    seen = set(queue)
    maximum = 0
    while queue:
        p, marked, mask = queue.popleft()
        mask |= 1 << (p % 8)
        maximum = max(maximum, mask.bit_count())
        options = (1,) if (marked >> p) & 1 else range(0,q,8)
        for x in options:
            state = ((x-p) % q, marked | (1 << p) | (1 << x), mask)
            if state not in seen:
                seen.add(state)
                queue.append(state)
    return dict(width=width, states=len(seen), max_residues=maximum, method="reachable-state fixed point")
