"""Run the unary sweep and publish schema-v2 cluster evidence."""
import argparse
from collections import Counter
import csv
import importlib.util
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

from machine import MachineSpec, OperandConfig, ORDERS, cluster_keys, replay
from unary import PAYLOADS, Footprint, cut, enumerate_cut, normalized_pairs, triangular_spots
from provenance import cut_script, verify_script
from unary_cegis import parity_checks
from experiment import validate
from ledger import write

HERE = Path(__file__).resolve().parent
PIN = "d3800747d2d6b407894cbd0670ba28b7ceb09b1f"
PARENT = "38d3955d873bab122c70985c7d43a9dbfbdc517f"
COMMAND = "python3 audits/alss_asls_engine/run_unary.py UPSTREAM --lean LEAN --output OUTPUT"


def reconcile(upstream):
    assert subprocess.check_output(["git","-C",upstream,"rev-parse","HEAD"],text=True).strip() == PIN
    sys.path.insert(0,str(upstream/"audits"))
    from langtons_ant_arith_refinement_audit import classify_arith_residual
    with (HERE/"batch5-results/entry-health.tsv").open() as f:
        rows = list(csv.DictReader(f,delimiter="\t"))
    roles = ("p","x","c")
    active = {key for key in product(("alssPX","alssXP","asls"),("p","c"),roles,roles,roles,
                                    ("add","sub","rsub"))
              if classify_arith_residual(*key).startswith("open")}
    assert len(active) == 114
    done = {tuple(k) for k in json.loads((HERE/"batch5-results/evidence.json").read_text())["exclusions"]}
    done |= set(cluster_keys("x-p",("p","c")))
    schema = ("order","vp","vx","u","v","opcode")
    exact = {tuple(r[k] for k in schema) for r in rows if r["status_standard_width"] == "open"}
    assert exact == active-done and len(exact) == 104
    assert all(set(cluster_keys(r,tuple(p.split("/")))) <= exact for r,p in product(("x+c","x-c"),PAYLOADS))
    return rows


def search_cluster(rule,payload):
    maxima = []
    winners = {}
    for width in (3,4,5,6):
        total = Counter()
        cap = 5000 if width <= 4 else 1200
        pairs = normalized_pairs(width,payload) if width <= 4 else ((0,0),(0,1),(1,1),(1,2),(2,1),(1,3),(3,1))
        for c,k in pairs:
            cfg = OperandConfig(rule,*payload.split("/"),c,c,k)
            seen = set()
            for order,entry in product(ORDERS,range(4)):
                spec = MachineSpec(width,order,entry)
                p,mem,last,after,delta = cut(spec,cfg)
                key = p,tuple(sorted(mem.items())),last,after,delta
                if key in seen:
                    continue
                seen.add(key)
                result = enumerate_cut(spec,cfg,cap)
                total[result["status"]] += 1
                if result["status"] == "coverage" and (
                    width not in winners or result["loads"] < winners[width]["loads"]
                ):
                    winners[width] = {**result,"width":width,"order":order,"entry":entry,
                                      "store_marker":c,"alu_literal":k}
        maxima.append(dict(width=width,state_cap_per_cut=cap,counts=dict(total),
                           constants="all up to odd units" if width <= 4 else "seven selected pairs"))
        if width <= 4:
            assert total["budget"] == 0 and width in winners
    return maxima,winners


def measure(rule,payload,w,extra=0,read_original=None):
    cfg = OperandConfig(rule,*payload.split("/"),w["store_marker"],w["store_marker"],w["alu_literal"])
    spec = MachineSpec(w["width"],w["order"],w["entry"])
    fp = Footprint()
    trace = replay(spec,cfg,w["original"],w["loads"]+extra,tagged=True,observer=fp.observe,read_original=read_original)
    return fp.summary(spec.memory_size,cut(spec,cfg)[-1],trace),trace,fp


def native(rule,payload,w):
    path = HERE.parent/"store_orbit_review/machine.py"
    spec = importlib.util.spec_from_file_location("unary_dimacs_witness",path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    base = mod.Witness(80)
    native_w = {**w,"width":base.w,"loads":512,"original":{}}
    summary,trace,fp = measure(rule,payload,native_w,read_original=base.word)
    editable = set(range(32,96))
    summary["editable_window"] = dict(size=len(editable), loaded=len(editable & fp.addresses),
        read_original=len(editable & fp.original_reads), overwritten_first=len(editable & fp.overwritten_first))
    miss = next((a for a in sorted(editable) if a not in fp.original_reads),None)
    if miss is None:
        return {**summary,"width":base.w,"loads":len(trace),"match":None}
    edit = mod.Witness(80,base.single_word_edit(miss))
    assert base.n == edit.n and base.word(miss) != edit.word(miss)
    peer,edited,_ = measure(rule,payload,native_w,read_original=edit.word)
    equal = trace == edited
    return {**summary,"width":base.w,"loads":len(trace),"edited_word":miss,
            "written_before_original_read":miss in fp.overwritten_first,"match":equal,
            "alu_literal":w["alu_literal"],"store_marker":w["store_marker"],
            "order":w["order"],"entry":w["entry"],
            "same_infinite_load_trace":equal and bool(summary["cut_repeat"]) and
                                      summary["cut_repeat"] == peer["cut_repeat"]}


def build(lean,upstream):
    with tempfile.TemporaryDirectory() as root:
        subprocess.run([lean,"-o",Path(root)/"LangtonsAntArithRefinement.olean",
                       "LangtonsAntArithRefinement.lean"],cwd=upstream/"lean",check=True)
        env = {**os.environ,"LEAN_PATH":root}
        for stem in ("ZeroReset","AddSubPalettes"):
            subprocess.run([lean,"-DwarningAsError=true","-o",Path(root)/(stem+".olean"),stem+".lean"],
                           cwd=HERE,env=env,check=True,capture_output=True)
        output = subprocess.check_output([lean,"-DwarningAsError=true","UnaryPalettes.lean"],
                                         cwd=HERE,env=env,text=True)
    axioms = {name:(used.split(", ") if used else []) for name,used in
              re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output)}
    assert len(axioms) == 2 and all(set(a)<={"propext","Quot.sound"} for a in axioms.values()), output
    return output,axioms


def main():
    p = argparse.ArgumentParser()
    p.add_argument("upstream",type=Path)
    p.add_argument("--lean",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    args = p.parse_args()
    start = time.perf_counter()
    up,lean,out = args.upstream.resolve(),args.lean.resolve(),args.output.resolve()
    rows = reconcile(up)
    out.mkdir(parents=True,exist_ok=True)
    output,axioms = build(lean,up)
    experiments = []
    for rule,payload in product(("x+c","x-c"),PAYLOADS):
        search,winners = search_cluster(rule,payload)
        w = winners[3]
        cfg = OperandConfig(rule,*payload.split("/"),w["store_marker"],w["store_marker"],w["alu_literal"])
        spec = MachineSpec(w["width"],w["order"],w["entry"])
        addr,mem,last,after,_ = cut(spec,cfg)
        # SMT replays the exact instruction-entry prefix with concrete literals.
        query = cut_script(w["width"],w["loads"],payload,last,"none",target=8,rule=rule,
                           initial_cursor=addr,prefix_writes=mem,alu_literal=w["alu_literal"],
                           store_marker=w["store_marker"],raw_after_alu=after)
        smt = verify_script(query)
        assert smt["status"] == "sat"
        footprints = {width:measure(rule,payload,win,extra=64)[0] for width,win in winners.items()}
        footprint = footprints[3]
        shared = None
        if "c" in payload:
            tied = []
            for order,entry in product(ORDERS,range(4)):
                result = enumerate_cut(MachineSpec(3,order,entry),OperandConfig(rule,*payload.split("/")),5000)
                if result["status"]=="coverage":
                    tied.append(dict(width=3,order=order,entry=entry,store_marker=1,alu_literal=1,**result))
            assert tied
            shared = min(tied,key=lambda r:r["loads"])
        parity = parity_checks(rule,payload)
        rejected = [dict(id="odd_forces_realized_translation",status="refuted",
                         basis="the shortest realized full-residue trajectory includes nontranslation steps")]
        assert footprint["transition_counts"]["fixed_cursor"]+footprint["transition_counts"]["other"] > 0
        if parity[0]["checks"]["inductiveness"]["status"]=="sat":
            rejected.append(dict(id="literal_alignment_without_marker_guard",status="refuted",
                                 basis=parity[0]["checks"]["inductiveness"]))
        record = validate(dict(schema_version=2,upstream_revision=PIN,operand_keys=cluster_keys(rule,tuple(payload.split("/"))),
          cluster=[rule,payload],machine_spec=dict(original_alignment=8,constants="independent when present",
          initial_registers=[0,0],address_space="all words"),execution_order=ORDERS,
          invariant_candidates=[dict(id="joint_divisor",scope="conditional",status="lean_verified",
                                    lean_theorem="SixSlotUnary.alignedOrbit"),
                                dict(id="zero_literal_palette",scope="conditional",status="lean_verified",
                                    lean_theorem="SixSlotUnary.zeroStepPalette")],
          rejected_conjectures=rejected,search_bounds=search,solver_status=dict(coverage=smt,parity=parity),
          counterexample_traces=[winners[k] for k in sorted(winners)],lean_theorems=list(axioms),
          axiom_dependencies=axioms,reproduction_commands=[COMMAND],
          final_evidence_classification=dict(status="open",basis="conditional Lean proofs and realized aligned toy coverage"),
          metrics=footprints,shared_literal_control=shared,native_dimacs_pair=native(rule,payload,w)))
        write(out/f'{rule.replace("+","-plus-").replace("x-c","x-minus-c")}-{payload.replace("/","")}.json',record)
        experiments.append(record)
        print(rule,payload,{k:w["loads"] for k,w in winners.items()},flush=True)

    with (out/"cluster-health.tsv").open("w",newline="") as f:
        writer = csv.writer(f,delimiter="\t",lineterminator="\n")
        writer.writerow(("rule","payload","open_entries","classification","min_loads_w3_w4","native_pair"))
        with (HERE/"batch5-results/cluster-health.tsv").open() as previous:
            for r in csv.DictReader(previous,delimiter="\t"):
                if r["cursor"] not in ("x+c","x-c"):
                    writer.writerow((r["cursor"],r["payload"],r["open"],"carried forward",
                                     r["min_width_3_4_toy_loads"],"-"))
        for e in experiments:
            results = e["counterexample_traces"][:2]
            writer.writerow((*e["cluster"],len(e["operand_keys"]),"open; conditional Lean proof",
                             "/".join(str(w["loads"]) for w in results),
                             "lasso" if e["native_dimacs_pair"]["same_infinite_load_trace"] else "finite"))
    with (out/"entry-health.tsv").open("w",newline="") as f:
        writer = csv.DictWriter(f,rows[0].keys(),delimiter="\t",lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    write(out/"evidence.json",dict(upstream=PIN,parent=PARENT,remaining=104,screened=48,
         experiments=sorted(p.name for p in out.glob("x-*.json")),proof_output=output,
         lean=subprocess.check_output([lean,"--version"],text=True).strip(),
         development_failures=["The first zero-step Lean proof needed explicit beta reduction before rewrite."],
         triangular_zero_memory=triangular_spots(),command=COMMAND,seconds=round(time.perf_counter()-start,3)))
    print(output,end="")


if __name__ == "__main__":
    main()
