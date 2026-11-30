"""Verify Batch 5 against the pinned upstream arithmetic ledger."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from itertools import product

from machine import MachineSpec, OperandConfig, cluster_keys, replay
from cegis import query
from ledger import digest, write
from orbit_search import finite_screen
from provenance import cut_script, qualified_fourth_residue, verify_script

HERE = Path(__file__).resolve().parent
PIN = "c6f59848871f99b0c9b4e35b912425035d154165"
PARENT = "5d2ed6ea1fa4d92d8f913c469a93e2007ad25f02"
FIELDS = ("order","vp","vx","u","v","opcode")


def upstream_keys(upstream):
    assert subprocess.check_output(["git","-C",upstream,"rev-parse","HEAD"],text=True).strip() == PIN
    sys.path.insert(0,str(upstream/"audits"))
    from langtons_ant_arith_refinement_audit import classify_arith_residual

    with (HERE.parent/"alss_asls_batch2/results/entry-crosswalk.tsv").open() as f:
        rows = list(csv.DictReader(f,delimiter="\t"))
    roles = ("p","x","c")
    expected = {k for k in product(("alssPX","alssXP","asls"),("p","c"),roles,roles,roles,
                                   ("add","sub","rsub"))
                if classify_arith_residual(*k).startswith("open")}
    assert len(expected) == 114 and {tuple(r[k] for k in FIELDS) for r in rows} == expected
    scoped = [r for r in rows if not (r["cursor"]=="x-p" and r["payload"]=="p/c")]
    assert len(scoped) == 108
    return scoped


def resolve(out):
    old = json.loads((HERE/"batch4-results/evidence.json").read_text())
    stalled = [r for r in old["sweep"] if r["status"] == "unknown"]
    assert len(stalled) == 8

    def run(item):
        group, residue = item
        seed = stalled[group]
        text = qualified_fourth_residue(seed["loads"],residue)
        result = verify_script(text)
        return dict(query=group,marker_residue=residue,sha256=digest(text),**result)

    with ThreadPoolExecutor(6) as pool:
        splits = list(pool.map(run,product(range(8),range(8))))
    assert all(r["status"] == "unsat" for r in splits)
    return [dict(previous=r,status="unsat_by_checked_lemma_and_exhaustive_marker_split",
                 method="proved palette; erase transition equations; split c mod 8",
                 lemma="SixSlotZeroReset.allRunDual",cases=[s for s in splits if s["query"] == i])
            for i,r in enumerate(stalled)]


def bounded_checks():
    results = []
    for width,rule in product((5,6),("p+x","p-x")):
        for clauses in ((),("address_guard",)):
            checks = {}
            for name in ("initialization","inductiveness","implication"):
                text,fields = query(width,clauses,name,rule=rule)
                checks[name] = verify_script(text,fields)
            results.append(dict(width=width,rule=rule,clauses=clauses,checks=checks))
        assert all(r["status"] == "unsat" for r in checks.values()), results[-1]
    return results


def verify_smt_witnesses(screen):
    output = []
    for rule,payload in product(("p+x","p-x"),("c/c","c/p","c/x","p/c")):
        found = [rec for row in screen if row["width"] <= 4 and (row["rule"],row["payload"])==(rule,payload)
                 for rec in row["outcomes"] if rec["status"] == "coverage"]
        best = min(found,key=lambda r:(r["loads"],r["width"]))
        if best["loads"] > 40:
            # The exact BFS and replay certify the long toy witness. A
            # short unrelated SMT horizon would give no new information.
            output.append(dict(rule=rule,payload=payload,minimum=best["loads"],
                               status="bfs_and_replay",witness=best))
            continue
        last,after,pre = best["cut"]
        prefix = {None:"none",0:"zero",1:"marker"}[pre]
        text = cut_script(best["width"],best["loads"],payload,last,prefix,target=8,
                          rule=rule,raw_after_alu=after)
        result = verify_script(text)
        assert result["status"] == "sat"
        output.append(dict(rule=rule,payload=payload,minimum=best["loads"],witness=best,**result))
    return output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("upstream",type=Path)
    parser.add_argument("--lean",type=Path,required=True)
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    start = time.perf_counter()
    upstream,lean,out = args.upstream.resolve(),args.lean.resolve(),args.output.resolve()
    rows = upstream_keys(upstream)
    out.mkdir(parents=True,exist_ok=True)
    cleanup = resolve(out)
    screen = list(finite_screen())
    assert all(o["status"] != "state_budget" for r in screen if r["width"] <= 4 for o in r["outcomes"])
    witnesses = verify_smt_witnesses(screen)
    screen_summary = [
        {**row, "outcomes":[{k:v for k,v in o.items() if k not in ("trace","initial")}
                            for o in row["outcomes"]]} for row in screen
    ]
    wide_example = []
    for width, (order, entry) in product((3,4,5,6,16,288),(("alssPX",1),("aslsSLSA",0))):
        trace = replay(MachineSpec(width,order,entry),OperandConfig("p-x","p","c"),{},254,tagged=True)
        first = {}
        for i,(address,_,_) in enumerate(trace,1):
            first.setdefault(address%8,i)
        assert len(first) == 8 and max(first.values()) == 254
        wide_example.append(dict(width=width,order=order,entry=entry,marker=1,
                                 initial="all zero",first_load_by_residue=first))
    candidates = bounded_checks()
    with tempfile.TemporaryDirectory() as temp:
        subprocess.run([lean,"-o",Path(temp)/"LangtonsAntArithRefinement.olean",
                        "LangtonsAntArithRefinement.lean"],cwd=upstream/"lean",check=True)
        env = {**os.environ,"LEAN_PATH":temp}
        subprocess.run([lean,"-o",Path(temp)/"ZeroReset.olean","ZeroReset.lean"],
                       cwd=HERE,env=env,check=True)
        checked = subprocess.run([lean,"-DwarningAsError=true","AddSubPalettes.lean"],
                                 cwd=HERE,env=env,check=True,text=True,capture_output=True)
    closed = {k for op in ("p+x","p-x") for k in cluster_keys(op,("p","c")) if k[0]=="alssXP"}
    matched = {tuple(r[k] for k in FIELDS) for r in rows} & closed
    assert len(matched) == 4
    with (out/"entry-health.tsv").open("w",newline="") as f:
        writer = csv.writer(f,delimiter="\t",lineterminator="\n")
        writer.writerow(("cursor","payload",*FIELDS,"status_standard_width"))
        writer.writerows((r["cursor"],r["payload"],*(r[k] for k in FIELDS),
                          "proved exclusion" if tuple(r[k] for k in FIELDS) in matched else "open")
                         for r in rows)
    with (out/"cluster-health.tsv").open("w",newline="") as f:
        writer = csv.writer(f,delimiter="\t",lineterminator="\n")
        writer.writerow(("cursor","payload","baseline_open","excluded_now","open","min_width_3_4_toy_loads","unconditional_order_bound","aligned_marker_bound"))
        for rule,payload in dict.fromkeys((r["cursor"],r["payload"]) for r in rows):
            counts = sum((r["cursor"],r["payload"])==(rule,payload) for r in rows)
            added = 2 if rule in ("p+x","p-x") and payload=="p/c" else 0
            witness = next((r["minimum"] for r in witnesses if (r["rule"],r["payload"])==(rule,payload)),None)
            bound = ("alssXP: 4" if rule=="p+x" else "alssXP: 2") if added else ""
            aligned = "8/d for d>1 dividing gcd(c,8)" if rule in ("p+x","p-x") else ""
            writer.writerow((rule,payload,counts,added,counts-added,witness or "-",bound or "-",aligned or "-"))
    write(out/"evidence.json",dict(upstream=PIN,parent=PARENT,working_set=108,newly_excluded=4,
        remaining=104,cleanup=cleanup,coverage=witnesses,finite_screen=screen_summary,cegis=candidates,
        minimum_scope="widths 3 and 4, all modulo-eight-aligned initial memories and all order/entry pairs; odd marker normalized to 1",
        raw_last_zero_memory_replay=wide_example,
        rejected_attempts=["Solver timeout remained on the split full transition formulas even with the proved palette. The successful replay uses the implied weaker palette-only formula.", "The first Lean version used a reserved theorem identifier; renamed it before compilation."],
        exclusions=sorted(closed),lean_output=checked.stdout+checked.stderr,
        lean_sha256=digest((HERE/"AddSubPalettes.lean").read_text()),
        lean=subprocess.check_output([lean,"--version"],text=True).strip(),
        python=sys.version,seconds=round(time.perf_counter()-start,3),
        command="python3 audits/alss_asls_engine/run_addsub.py UPSTREAM --lean LEAN --output OUTPUT"))
    print(checked.stdout,end="")
    print([(x["rule"],x["payload"],x["minimum"]) for x in witnesses])


if __name__ == "__main__":
    main()
