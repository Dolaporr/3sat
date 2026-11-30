"""Reconcile the frontier and check original-information certificates."""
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

from machine import MachineSpec, OperandConfig, ORDERS, cluster_keys, replay
from parameter_coverage import build as coverage_table
from experiment import validate
from information import paired, pc_preemption_bound
from ledger import write
from paired_symbolic import check

HERE = Path(__file__).resolve().parent
PIN = "46f3ec8c42e4d50c97b61e32d0b712bd01e2abbf"
PARENT = "56b534dd9edce7d0138327ca500a971e73866135"
COMMAND = "python3 audits/alss_asls_engine/run_information.py UPSTREAM --lean LEAN --output OUTPUT"


def read_rows(upstream):
    assert subprocess.check_output(["git","-C",upstream,"rev-parse","HEAD"],text=True).strip() == PIN
    sys.path.insert(0,str(upstream/"audits"))
    from langtons_ant_arith_refinement_audit import classify_arith_residual
    with (HERE/"batch6-results/entry-health.tsv").open() as f:
        rows = list(csv.DictReader(f,delimiter="\t"))
    roles = ("p","x","c")
    keys = {k for k in product(("alssPX","alssXP","asls"),("p","c"),roles,roles,roles,("add","sub","rsub"))
            if classify_arith_residual(*k).startswith("open")}
    removed = {tuple(k) for k in json.loads((HERE/"batch5-results/evidence.json").read_text())["exclusions"]}
    removed.update(cluster_keys("x-p",("p","c")))
    active = {tuple(r[field] for field in ("order","vp","vx","u","v","opcode"))
              for r in rows if r["status_standard_width"]=="open"}
    assert active == keys-removed and len(active)==104
    return rows


def witness_class():
    path = HERE.parent/"store_orbit_review/machine.py"
    spec = importlib.util.spec_from_file_location("batch7_witness",path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod.Witness


def pair_at(Witness,j,edit):
    base = Witness(j)
    alt = Witness(j,base.single_word_edit(edit))
    assert base.n == alt.n and base.word(edit) != alt.word(edit)
    return base,alt


def erase_native(Witness):
    records = []
    for j,c,k,order in product((72,80,90,102,110),(17,33,65),(1,3,7),("alssPX","aslsLSAS")):
        base,alt = pair_at(Witness,j,c)
        cfg = OperandConfig("x-c","p","c",c,c,k)
        result = paired(MachineSpec(base.w,order),cfg,base.word,alt.word,c,60)
        assert result["status"]=="coalesced" and result["counts"]["L"]==6
        assert result["edit_original_read"] is None and result["edit_first_load"] is None
        records.append(dict(j=j,width=base.w,marker=c,literal=k,order=order,
                            step=result["first_common_overwrite"],loads=result["counts"]["L"]))
    base,alt = pair_at(Witness,80,33)
    cfg = OperandConfig("x+c","p","c",33,33,1)
    plus = paired(MachineSpec(base.w,"alssPX"),cfg,base.word,alt.word,33,96)
    assert plus["status"]=="coalesced" and plus["counts"]["L"]==8
    cfg = OperandConfig("x-c","p","c",33,33,1)
    halt = {}
    for name,guard in (("before",{"B":("x",33,True)}),("after",{"C":("p",32,True)})):
        halt[name] = paired(MachineSpec(base.w,"alssPX"),cfg,base.word,alt.word,33,96,
                            guard=guard,stop_at_merge=False)
        assert halt[name]["status"]=="matched_halt"
    assert "first_common_overwrite" not in halt["before"] and "first_common_overwrite" in halt["after"]
    return records,plus,halt


def extend_native(Witness):
    output = []
    for source in sorted((HERE/"batch6-results").glob("x-*.json")):
        old = json.loads(source.read_text())
        rule,payload = old["cluster"]
        exemplar = old["native_dimacs_pair"]
        edit = exemplar["edited_word"]
        base,alt = pair_at(Witness,80,edit)
        cfg = OperandConfig(rule,*payload.split("/"),exemplar["store_marker"],
                            exemplar["store_marker"],exemplar["alu_literal"])
        spec = MachineSpec(base.w,exemplar["order"],exemplar["entry"])
        proof = paired(spec,cfg,base.word,alt.word,edit,12288)
        if payload == "c/p":
            assert proof["status"]=="matched_complete_state_cycle" and proof["marker_fixed_law"]
        events = proof.pop("event_prefix")
        proof["event_examples"] = events[:6] + events[-1:]
        output.append(dict(rule=rule,payload=payload,**proof))
    return output


def recurrence_samples(Witness):
    rows = []
    for j, (rule,k) in product((72,73,80,81,90,102,110),(("x+c",1),("x-c",7))):
        a,b = pair_at(Witness,j,33)
        row = paired(MachineSpec(a.w,"aslsLSAS"),OperandConfig(rule,"c","p",1,1,k),
                     a.word,b.word,33,768)
        assert row["status"]=="matched_complete_state_cycle" and row["marker_fixed_law"]
        rows.append(dict(j=j,width=a.w,rule=rule,literal=k,step=row["cycle_start_step"],
                         period=row["cycle_instruction_period"],p=row["cycle_cursor"],x=row["cycle_raw"]))
    return rows


def lean_check(lean,upstream):
    with tempfile.TemporaryDirectory() as path:
        odir = Path(path)
        subprocess.run([lean,"-o",odir/"LangtonsAntArithRefinement.olean","LangtonsAntArithRefinement.lean"],
                        cwd=upstream/"lean",check=True)
        env = {**os.environ,"LEAN_PATH":path}
        for stem in ("ZeroReset","AddSubPalettes","UnaryPalettes"):
            subprocess.run([lean,"-DwarningAsError=true","-o",odir/(stem+".olean"),stem+".lean"],
                           cwd=HERE,env=env,check=True,capture_output=True)
        output = subprocess.check_output([lean,"-DwarningAsError=true","Information.lean"],
                                         cwd=HERE,env=env,text=True)
    ax = {name:(used.split(", ") if used else []) for name,used in
          re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output)}
    for name in ("completeAgreement","overwritePrefix","markerLasso","reverseAligned"):
        assert "SixSlotInformation."+name in ax
    assert all(set(axioms)<={"propext","Quot.sound"} for axioms in ax.values()),output
    return output,ax


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("upstream",type=Path)
    parser.add_argument("--lean",type=Path,required=True)
    parser.add_argument("--output",type=Path,required=True)
    arg = parser.parse_args()
    out = arg.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    upstream,lean = arg.upstream.resolve(),arg.lean.resolve()
    rows = read_rows(upstream)
    text,axioms = lean_check(lean,upstream)
    Witness = witness_class()
    family,plus,halts = erase_native(Witness)
    extended = extend_native(Witness)
    recurrences = recurrence_samples(Witness)
    solvers = []
    for width in (8,16,288):
        result,query = check(width)
        (out/f"paired-{width}.smt2").write_text(query)
        solvers.append(result)
    assert all(s["status"]!="sat" for s in solvers)
    counts = coverage_table(rows,out/"conditional-coverage.tsv")
    for rule in ("x+c","x-c"):
        for payload in ("p/c","c/p"):
            proof = "SixSlotInformation.markerLasso" if payload=="c/p" else "SixSlotInformation.completeAgreement"
            record = validate(dict(schema_version=2,upstream_revision=PIN,
                operand_keys=cluster_keys(rule,tuple(payload.split("/"))),
                machine_spec=dict(input="upstream same-length mod-8 DIMACS edit",width=288,
                                  width_general_lemmas=True),execution_order=ORDERS,
                invariant_candidates=[dict(id="conditional_information",scope="conditional",
                    status="lean_verified",lean_theorem=proof)],
                rejected_conjectures=[dict(id="reaching_address_implies_original_read",
                    basis="Batch 6 p/c width-3 witnesses")],
                search_bounds=dict(native_steps=12288,paired_widths=[8,16,288]),
                solver_status=solvers,counterexample_traces=[r for r in extended
                    if (r["rule"],r["payload"])==(rule,payload)],
                lean_theorems=list(axioms),axiom_dependencies=axioms,reproduction_commands=[COMMAND],
                final_evidence_classification=dict(status="open",basis="conditional certificates")))
            file = rule.replace("+","-plus-").replace("x-c","x-minus-c")+"-"+payload.replace("/","")+".json"
            write(out/file,record)
    with (out/"entry-health.tsv").open("w",newline="") as f:
        w = csv.DictWriter(f,fieldnames=rows[0].keys(),delimiter="\t",lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    with (HERE/"batch6-results/cluster-health.tsv").open() as old,(out/"cluster-health.tsv").open("w",newline="") as new:
        prior = csv.DictReader(old,delimiter="\t")
        w = csv.writer(new,delimiter="\t",lineterminator="\n")
        w.writerow((*prior.fieldnames,"batch7"))
        for r in prior:
            tested = next((s["status"] for s in extended if (s["rule"],s["payload"])==(r["rule"],r["payload"])),None)
            w.writerow((*r.values(),tested or "conditional parameter audit"))
    write(out/"evidence.json",dict(upstream=PIN,parent=PARENT,remaining=104,coverage_counts=counts,
        negative_step_family=family,positive_step_erase=plus,branch_examples=halts,
        complete_state_recurrences=recurrences,extended_native=extended,
        solvers=solvers,lean=text,dependencies=axioms,
        refuted=["Seeing every address implies observing every original word (Batch 6 p/c toy).",
                 "A repeated cursor alone guarantees a complete cycle (the same cursor can read a newly written word).",
                 "The six-LOAD construction erases an editable word for arbitrary markers: a negative marker targets exterior memory."],
        development=["An intermediate unrestricted simp ran out of heartbeats; explicit address inequalities closed the proof."],
        command=COMMAND))
    print(text,end="")
    print("native edits",len(family),"coverage cases",counts,"solver",[(r["width"],r["status"]) for r in solvers])
    print([(r["rule"],r["payload"],r["status"],r["counts"].get("L")) for r in extended])


if __name__ == "__main__":
    main()
