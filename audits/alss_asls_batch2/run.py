"""Reconcile the residual, check the selected STORE pair, and emit JSON + TSV."""
import argparse
from collections import defaultdict
import csv
import hashlib
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "audits/store_orbit_review"))
from symbolic import solve

UPSTREAM = "5224727a56617baf2268d27d8aa1c0cb0b193d59"
BASE = "43b3a9a8b21a2d9be6c9da581883b1aa90b09b5b"
ORDERS = ("LPXA", "LXPA", "LPAX")
TOP = ("x-p", "c/c")


def cluster(key):
    _, vp, vx, a, b, op = key
    if op == "rsub":
        a, b = b, a
    if op == "add":
        rule = "x+c" if "c" in (a, b) else "p+x"
    else:
        rule = a + "-" + b
    return rule, vp + "/" + vx


def triage(rule, payload):
    if (rule, payload) == TOP:
        return 1, "Selected: fixed replies, reverse subtraction, explicit aliasing"
    if rule == "x-p":
        return 2, "One fixed marker; value/address provenance needed"
    if rule in ("x+c", "x-c"):
        return 4, "Odd translation spans all residues in the palette relaxation"
    if rule == "p+x" and payload == "p/c":
        return 5, "Moving raw-address marker already has a full-scan toy example"
    return 3, "Context-free graph allows an odd reply to span all residues"


def table(upstream):
    if subprocess.check_output(["git", "-C", upstream, "rev-parse", "HEAD"], text=True).strip() != UPSTREAM:
        raise ValueError("checkout must match " + UPSTREAM)
    sys.path.insert(0, str(upstream / "audits"))
    from langtons_ant_arith_refinement_audit import classify_arith_residual

    groups = defaultdict(list)
    fixture = ROOT / "audits/store_orbit_review/residual.tsv"
    with fixture.open() as file:
        rows = [r for r in csv.DictReader(file, delimiter="\t") if r["review"].startswith("open")]
    for row in rows:
        key = tuple(row[field] for field in ("order", "vp", "vx", "u", "v", "op"))
        assert classify_arith_residual(*key) == row["upstream"]
        groups[cluster(key)].append(key)
    expected = set()
    roles = ("p", "x", "c")
    for key in product(("alssPX", "alssXP", "asls"), ("p", "c"), roles, roles, roles,
                       ("add", "sub", "rsub", "mul")):
        verdict = classify_arith_residual(*key)
        if verdict.startswith("open") and key[-1] != "mul":
            expected.add(key)
    assert {key for keys in groups.values() for key in keys} == expected
    assert len(expected) == 114
    assert len(groups) == 19 and all(len(keys) == 6 for keys in groups.values())
    for (rule, payload), keys in groups.items():
        assert len({(order, a, b, op) for order, _, _, a, b, op in keys}) == 6
        assert {key[0] for key in keys} == {"alssPX", "alssXP", "asls"}
    return sorted(groups.items(), key=lambda item: (triage(*item[0])[0], item[0]))


def run(order, entry, width, a, b, nonzero, limit):
    q = 1 << width
    mem = {nonzero: 8} if nonzero is not None else {}
    p = x = 0
    visited = set()
    events = []
    seen = set()
    for step in range(4 * limit):
        pc = (entry + step) % 4
        state = pc, p, x, frozenset(mem.items())
        if state in seen:
            break
        seen.add(state)
        site = order[pc]
        if site == "L":
            x = mem.get(p, 0)
            events.append([p, x])
            visited.add(p % 8)
            if len(visited) == 8:
                return events
        elif site == "P":
            mem[p] = a
        elif site == "X":
            mem[x] = b
        else:
            p = (x - p) % q
    return None


def sparse_exhaustion():
    cases = 0
    best = None
    tied_cases = 0
    for width in (3, 4):
        q = 1 << width
        for support in (0, 1):
            if width == 3 and support == 1:
                continue
            winner = None
            for order, entry, a, b, nonzero in product(
                ORDERS, range(4), range(q), range(q), range(q) if support else [None]
            ):
                trace = run(order, entry, width, a, b, nonzero, len(winner["loads"])-1 if winner else 32)
                if trace:
                    winner = dict(order=order, entry=entry, width=width, p_marker=a,
                                  x_marker=b, nonzero=nonzero, loads=trace)
                if a == b:
                    assert run(order, entry, width, a, b, nonzero, 32) is None
                    tied_cases += 1
                cases += 1
            if winner:
                best = winner
                break
        if best:
            break
    assert best is not None and len(best["loads"]) == 12
    return cases, tied_cases, best


def smt(witness):
    """Bit-vector arrays encode exact STORE aliasing, with one symbolic nonzero word."""
    width, order, entry = (witness[k] for k in ("width", "order", "entry"))
    n = len(witness["loads"])
    bv = lambda v: f"(_ bv{v} {width})"
    ty = f"(_ BitVec {width})"
    lines = ["(set-logic ALL)", f"(declare-const cell {ty})"]
    for name in ("a", "b"):
        lines.append(f"(declare-const {name} {ty})")
    p = x = bv(0)
    mem = f"(store ((as const (Array {ty} {ty})) {bv(0)}) cell {bv(8)})"
    reads = []
    for step in range(4*n):
        site = order[(entry+step)%4]
        if site == "L":
            reads.append(p)
            x = f"(select {mem} {p})"
        elif site == "P":
            mem = f"(store {mem} {p} a)"
        elif site == "X":
            mem = f"(store {mem} {x} b)"
        else:
            p = f"(bvsub {x} {p})"
        for prefix, expr, sort in (("p",p,ty),("x",x,ty),("m",mem,f"(Array {ty} {ty})")):
            lines.append(f"(define-fun {prefix}{step} () {sort} {expr})")
        p,x,mem = f"p{step}",f"x{step}",f"m{step}"
    def hits(reads):
        return "(and " + " ".join(
            "(or " + " ".join(f"(= ((_ extract 2 0) {p}) (_ bv{r} 3))" for p in reads) + ")"
            for r in range(8)) + ")"
    lines += ["(push)", f"(assert {hits(reads[:n-1])})", "(check-sat)", "(pop)",
              f"(assert {hits(reads[:n])})", "(push)", "(assert (= a b))", "(check-sat)", "(pop)"]
    for name, key in (("a","p_marker"),("b","x_marker"),("cell","nonzero")):
        lines.append(f"(assert (= {name} {bv(witness[key])}))")
    lines += ["(check-sat)"]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    started = time.perf_counter()
    args.output.mkdir(parents=True, exist_ok=True)
    groups = table(args.upstream.resolve())
    with (args.output / "cluster-table.tsv").open("w", newline="") as file:
        writer = csv.writer(file, delimiter="\t", lineterminator="\n")
        writer.writerow(("rank", "cursor", "payload_at_p/at_x", "count", "basis"))
        for (rule,payload), keys in groups:
            rank, basis = triage(rule,payload)
            writer.writerow((rank,rule,payload,len(keys),basis))
    with (args.output / "entry-crosswalk.tsv").open("w", newline="") as file:
        writer = csv.writer(file, delimiter="\t", lineterminator="\n")
        writer.writerow(("cursor","payload","order","vp","vx","u","v","opcode"))
        for label, keys in groups:
            writer.writerows((*label,*key) for key in keys)
    checks, tied_checks, witness = sparse_exhaustion()
    query = smt(witness)
    z3, results = solve(query)
    assert results == ["unsat","unsat","sat"], results
    (args.output / "top-cluster.smt2").write_text(query)
    lean = subprocess.check_output([str(args.lean.resolve()), "--version"],text=True).strip()
    runs = subprocess.run(["sh", str(Path(__file__).with_name("check.sh")),
                           str(args.upstream.resolve()), str(args.lean.resolve())],
                          capture_output=True,text=True)
    ledger = dict(upstream=UPSTREAM, research_base=BASE,
        command="python3 audits/alss_asls_batch2/run.py UPSTREAM --lean LEAN --output OUTPUT",
        python=sys.version, lean=lean, z3=z3, cluster_count=19, entries=114,
        exhaustive_sparse_toy_cases=checks, width_and_support_scope="width 3 all zero; width 4 zero or one nonzero word, three cyclic orders, all entries and independent markers, at most 32 LOADs",
        selected_cluster=TOP, tied_sparse_cases_without_all_residue_trace=tied_checks,
        upstream_status="six keys in selected cluster still open",
        status="counterexample to all-residue lockout with independent markers",
        witness=witness, smt_scope="fixed witnessed cyclic order and entry, width 4, one symbolic nonzero word, native zero registers",
        smt_results=dict(independent_at_11=results[0], tied_at_12=results[1], fixed_witness_at_12=results[2]),
        smt_sha256=hashlib.sha256(query.encode()).hexdigest(),
        lean_exit=runs.returncode, lean_output=runs.stdout+runs.stderr,
        elapsed_seconds=round(time.perf_counter()-started,3))
    (args.output / "evidence.json").write_text(json.dumps(ledger,indent=2)+"\n")
    print(json.dumps(ledger,indent=2))
    if runs.returncode:
        raise SystemExit(runs.returncode)


if __name__ == "__main__":
    main()
