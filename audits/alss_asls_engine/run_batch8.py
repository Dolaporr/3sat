"""Replay the marker boundary and the four native survivors at pinned revisions."""
import argparse
import csv
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from machine import MachineSpec, OperandConfig
from information import paired
from marker_boundary import BoundaryPair, assert_sat_flip, marker_zero_status, sweep
from run_information import witness_class
from state_hash import pair

HERE = Path(__file__).resolve().parent
BASE = "4f9b7205caa5bcd99de4485a5e82d08b17b9aada"
ORIGINAL_PIN = "d3800747d2d6b407894cbd0670ba28b7ceb09b1f"
CHECKED_PIN = "a092b7f268e432cd1023854dad68b14e4de80a3a"
SOURCES = ("lean/LangtonsAntArithRefinement.lean","audits/langtons_ant_arith_refinement_audit.py")


def reconcile(upstream, expected_pin=CHECKED_PIN):
    def git(*args):
        return subprocess.check_output(["git","-C",upstream,*args])
    assert git("rev-parse","HEAD").decode().strip()==expected_pin
    for name in SOURCES:
        assert git("show",ORIGINAL_PIN+":"+name)==(upstream/name).read_bytes()
    sys.path.insert(0,str(upstream/"audits"))
    from langtons_ant_arith_refinement_audit import classify_arith_residual
    from itertools import product
    roles=("p","x","c")
    active={k for k in product(("alssPX","alssXP","asls"),("p","c"),roles,roles,roles,("add","sub","rsub"))
            if classify_arith_residual(*k).startswith("open")}
    removed={tuple(k) for k in json.loads((HERE/"batch5-results/evidence.json").read_text())["exclusions"]}
    from machine import cluster_keys
    removed.update(cluster_keys("x-p",("p","c")))
    with (HERE/"batch7-results/entry-health.tsv").open() as ledger:
        fields=("order","vp","vx","u","v","opcode")
        current={tuple(row[k] for k in fields) for row in csv.DictReader(ledger,delimiter="\t")
                 if row["status_standard_width"]=="open"}
    assert len(active)==114 and len(current)==104 and current==active-removed


def boundary(builder):
    outcomes=[]
    q=1<<288
    for marker in range(16):
        if marker==0:
            witness=BoundaryPair(288,0,builder)
            assert_sat_flip(witness)
            sample=paired(MachineSpec(288,"alssPX"),OperandConfig("x-c","p","c",0,0,1),
                        witness.word,lambda a:witness.word(a,True),0,36)
            assert sample["status"]=="distinguished" and sample["counts"]["L"]==1
            counts={marker_zero_status(2):q//2-1, marker_zero_status(1):q//2}
            outcomes.append(dict(marker=marker,counts=counts,zero_literal=1,
                                 marker_word_pair_available=True,
                                 example=dict(step=1,status="distinguished",loads=1)))
            continue
        witness=BoundaryPair(288,marker,builder)
        assert_sat_flip(witness)
        intervals,counts=sweep(witness)
        samples={}
        for order in ("alssPX","aslsLSAS"):
            indices={status:next(lo for lo,_,value,_ in intervals if value==status)
                     for status in counts if status!="alignment" and counts[status]}
            indices["unit_step"]=1
            samples[order]={}
            for kind,k in indices.items():
                res=paired(MachineSpec(witness.w,order),OperandConfig("x-c","p","c",marker,marker,k),
                           witness.word,lambda a:witness.word(a,True),marker,36)
                expected=next(status for lo,hi,status,_ in intervals if lo<=k<=hi)
                actual={"coalesced":"erased","distinguished":"read_first",
                        "matched_prefix":"unresolved_by_load_6"}[res["status"]]
                assert expected==actual
                samples[order][kind]=dict(step=k,status=actual,loads=res["counts"]["L"])
        assert all(order["unit_step"]["status"]=="erased" for order in samples.values())
        outcomes.append(dict(marker=marker,counts=counts,zero_literal=1,
                             intervals=intervals,samples=samples,marker_word_pair_available=True))
    return outcomes


def survivors(out):
    Witness=witness_class()
    previous=json.loads((HERE/"batch7-results/evidence.json").read_text())
    output=[]
    for info in previous["extended_native"]:
        if info["status"]!="matched_prefix":
            continue
        rule,payload=info["rule"],info["payload"]
        record=rule.replace("+","-plus-").replace("x-c","x-minus-c")+"-"+payload.replace("/","")
        native=json.loads((HERE/"batch6-results"/f"{record}.json").read_text())["native_dimacs_pair"]
        original=Witness(80)
        edit=info["edit"]
        altered=Witness(80,original.single_word_edit(edit))
        assert original.n==altered.n and original.word(edit)!=altered.word(edit)
        spec=MachineSpec(original.w,native["order"],native["entry"])
        cfg=OperandConfig(rule,*payload.split("/"),native["store_marker"],native["store_marker"],native["alu_literal"])
        name=record+".jsonl.gz"
        h=hashlib.sha256()
        with (out/name).open("wb") as raw,gzip.GzipFile(filename="",fileobj=raw,mode="wb",mtime=0) as packed:
            def emit(row):
                data=row.encode()
                h.update(data)
                packed.write(data)
            result=pair(spec,cfg,original.word,altered.word,8192,emit)
        if result["status"]=="distinguished":
            assert result["address"]==edit
            result["original_ram_delta"]={"address":edit,"sat":original.word(edit),"unsat":altered.word(edit)}
        output.append(dict(rule=rule,payload=payload,entry=spec.entry,order=spec.order,width=spec.width,
                           marker=native["store_marker"],alu_literal=native["alu_literal"],edit=edit,
                           trace=name,stream_sha256=h.hexdigest(),**result))
    assert len(output)==4
    return output


def lean_build(lean,upstream,extra_modules=(),batch=8):
    logs=[subprocess.check_output([lean,"--version"],text=True)]
    with tempfile.TemporaryDirectory() as p:
        env={**os.environ,"LEAN_PATH":p}
        modules=[(upstream/"lean","LangtonsAntArithRefinement")]
        modules += [(HERE,x) for x in ("ZeroReset","AddSubPalettes","UnaryPalettes","Information","MarkerBoundary",*extra_modules)]
        for root,name in modules:
            cmd=[lean,"-DwarningAsError=true","-o",Path(p)/(name+".olean"),name+".lean"]
            logs.append(f"build {name}\n")
            logs.append(subprocess.check_output(cmd,text=True,cwd=root,env=env,stderr=subprocess.STDOUT))
    output="".join(logs)
    assert "4.19.0" in output and "sorryAx" not in output
    import re
    axioms = {p for group in re.findall(r"depends on axioms: \[([^\]]*)\]",output)
              for p in group.split(", ")}
    assert axioms <= {"propext","Quot.sound"}
    output += f"Batch {batch} build passed: 0 sorrys, 0 custom axioms\n"
    return output


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("upstream",type=Path)
    parser.add_argument("--lean",type=Path,required=True)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    upstream,lean,out=args.upstream.resolve(),args.lean.resolve(),args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    reconcile(upstream)
    from mod_eight_one_site_trap_audit import build_mod8_dimacs
    rows=boundary(build_mod8_dimacs)
    continuations=survivors(out)
    log=lean_build(lean,upstream)
    (out/"lean-build.log").write_text(log)
    (out/"marker-partition.json").write_text(json.dumps(rows,separators=(",",":"))+"\n")
    summary=[{**{k:v for k,v in r.items() if k!="intervals"},
              "interval_count":len(r.get("intervals",[]))} for r in rows]
    (out/"marker-summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    evidence=dict(schema_version=2,upstream_revision=CHECKED_PIN,reconciled_with=ORIGINAL_PIN,
                  base=BASE,remaining=104,word_width=288,negative_step_domain="canonical magnitudes 1..2^288-1; zero separate",
                  marker_domain="0..15",continuations=continuations,
                  proof="MarkerBoundary.lean for the positive-marker exterior-prefix case",
                  conditional_change="raw-last LOAD entry; fixed integer marker >=16 replaced by fixed positive integer marker; fixed negative step; sufficiently large native width",
                  boundary="marker 0 with odd step open under this proof; marker word is the initial LOAD",
                  solver_history="Batch 7 array query UNSAT at width 8 and UNKNOWN at widths 16 and 288; Batch 8 uses exact interval partitions")
    (out/"evidence.json").write_text(json.dumps(evidence,indent=2)+"\n")
    ledger=(HERE/"batch7-results/conditional-coverage.tsv").read_text()
    (out/"conditional-coverage.tsv").write_text(ledger.replace("marker >= 16","marker > 0"))
    (out/"entry-health.tsv").write_bytes((HERE/"batch7-results/entry-health.tsv").read_bytes())
    with (HERE/"batch7-results/cluster-health.tsv").open() as source, (out/"cluster-health.tsv").open("w",newline="") as dest:
        rows=csv.DictReader(source,delimiter="\t")
        writer=csv.writer(dest,delimiter="\t",lineterminator="\n")
        writer.writerow((*rows.fieldnames,"batch8"))
        for row in rows:
            result=next((r for r in continuations if (r["rule"],r["payload"])==(row["rule"],row["payload"])),None)
            note="-" if result is None else f'{result["status"]} through LOAD {result["load"]}'
            if row["payload"]=="p/c" and row["rule"] in ("x+c","x-c"):
                note += "; six-LOAD negative-step boundary now m>0"
            writer.writerow((*row.values(),note))
    print(log,end="")
    print([(r["rule"],r["payload"],r["status"],r["load"]) for r in continuations])


if __name__=="__main__":
    main()
