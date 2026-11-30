"""Run Batch 3 against its pinned upstream checkout."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from itertools import product
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time

from ledger import write, digest
from machine import MachineSpec, OperandConfig, ORDERS, cluster_keys, replay
from invariants import marker_ideal, residue_mask
from proof import export
from search import exhaustive_small, search, script
from witness import validate_shared

PIN = "15b95d3e82b0d56712ad43b318d47999ab204032"
BASE = "1db15cf36e46e8489f51f6cec87bdd61d59420f9"
ROOT = Path(__file__).resolve().parents[2]


def reconcile(upstream):
    actual = subprocess.check_output(["git","-C",upstream,"rev-parse","HEAD"],text=True).strip()
    if actual != PIN:
        raise ValueError(f"expected upstream {PIN}, got {actual}")
    sys.path.insert(0,str(upstream/"audits"))
    from langtons_ant_arith_refinement_audit import classify_arith_residual

    file = ROOT/"audits/alss_asls_batch2/results/entry-crosswalk.tsv"
    with file.open() as f:
        rows = list(csv.DictReader(f,delimiter="\t"))
    schema = ("order","vp","vx","u","v","opcode")
    keys = {tuple(r[k] for k in schema) for r in rows}
    symbols = ("p","x","c")
    expected = {k for k in product(("alssPX","alssXP","asls"),("p","c"),symbols,symbols,
                                   symbols,("add","sub","rsub"))
                if classify_arith_residual(*k).startswith("open")}
    assert keys == expected and len(keys) == len(rows) == 114
    for row in rows:
        assert tuple(row[k] for k in schema) in cluster_keys(row["cursor"],tuple(row["payload"].split("/")))
    return cluster_keys("x-p",("c","c"))


def screen_neighbor(payload):
    rng = random.Random(43)
    q = 32
    trials = 0
    best = None
    maxim = 0
    for order, entry in product(ORDERS,range(4)):
        spec = MachineSpec(5,order,entry)
        operand = OperandConfig("x-p",*payload)
        for _ in range(256):
            initial = {a:8*rng.randrange(q//8) for a in range(q)}
            prefix = []
            trials += 1
            for pair in replay(spec,operand,initial,48):
                prefix.append(pair)
                size = residue_mask(prefix).bit_count()
                if size > maxim:
                    maxim = size
                    best = dict(order=order,entry=entry,
                                memory={a:x for a,x in initial.items() if x},trace=prefix.copy())
                if size == 8:
                    break
    return dict(payload=payload,width=5,trials=trials,load_horizon=48,
                max_observed_residues=maxim,best_example=best,
                status="finite sample; no closure claimed")


def main():
    args = argparse.ArgumentParser()
    args.add_argument("upstream",type=Path)
    args.add_argument("--lean",required=True,type=Path)
    args.add_argument("--output",required=True,type=Path)
    ns = args.parse_args()
    start = time.perf_counter()
    upstream, lean, out = ns.upstream.resolve(), ns.lean.resolve(), ns.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    keys = reconcile(upstream)
    tasks = [(4,32),*product((5,6),(13,14,15))]
    with ThreadPoolExecutor(4) as pool:
        records = list(pool.map(lambda params: search(*params),tasks))
    assert len(marker_ideal(1)) == 8 and all(len(marker_ideal(c)) <= 4 for c in range(0,8,2))
    witnesses = [r for r in records if r["status"] == "sat"]
    for r in witnesses:
        r["memory"] = validate_shared(r)
    assert len(witnesses) == 2
    for r in records:
        (out/f'w{r["width"]}-n{r["loads"]}.smt2').write_text(script(r["width"],r["loads"]))
    proof = export(witnesses)
    path = out/"SixSlotSharedMarker.lean"
    path.write_text(proof)
    with tempfile.TemporaryDirectory() as temp:
        module = Path(temp)/"LangtonsAntArithRefinement.olean"
        upstream_run = subprocess.run([lean,"-o",module,"LangtonsAntArithRefinement.lean"],
                                      cwd=upstream/"lean",capture_output=True,text=True)
        if upstream_run.returncode:
            raise RuntimeError(upstream_run.stdout+upstream_run.stderr)
        import os
        result = subprocess.run([lean,"-DwarningAsError=true",path.name],
                                cwd=out,env={**os.environ,"LEAN_PATH":temp},
                                text=True,capture_output=True)
    write(out/"evidence.json",dict(upstream=PIN,base=BASE,entries=[
        dict(key=k,status="open in DIMACS; toy residue lockout falsified",
             formal_trace_ref="SixSlotSharedMarker.lean") for k in keys],
        arithmetic_working_set=114,search=records,
        width_four_fixed_point=exhaustive_small(4),
        development_failures=[
            "First validator ignored the wrapped raw-STORE prefix in XLPA; cyclic prefix extraction fixed it.",
            "Initial generated Lean proof relied on simp_all after splitting; replaced it with case splits and kernel decision."
        ],
        assumptions="initial registers zero; every original RAM word multiple of 8; shared marker; both entry prefix states",
        next_clusters=[screen_neighbor(("c","p")),screen_neighbor(("p","c"))],
        command="python3 audits/alss_asls_engine/run.py UPSTREAM --lean LEAN --output OUTPUT",
        python=sys.version,lean=subprocess.check_output([lean,"--version"],text=True).strip(),
        lean_exit=result.returncode,lean_output=result.stdout+result.stderr,
        lean_source_sha256=digest(proof),seconds=round(time.perf_counter()-start,3)))
    print(result.stdout+result.stderr,end="")
    if result.returncode:
        raise SystemExit(result.returncode)
    print([(r["width"],r["loads"],r["status"]) for r in records])


if __name__ == "__main__":
    main()
