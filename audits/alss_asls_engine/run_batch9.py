"""Exact modulo-eight boundary audit and continuation of Batch 8 native pairs."""
import argparse
from collections import Counter
import csv
import gzip
import hashlib
import json
from itertools import product
from pathlib import Path
import subprocess
import sys

from machine import MachineSpec, OperandConfig
from marker_boundary import BoundaryPair, assert_sat_flip, sweep
from state_hash import pair
from run_information import witness_class
from run_batch8 import reconcile, lean_build, ORIGINAL_PIN

HERE = Path(__file__).resolve().parent
PIN = "3e35bf8d62fa9ad90273e607c308b8b94fb231c9"
BASE = "9b511b4996949f48a26aba289dbbb219767f6050"


def residue_count(lo,hi,residue):
    return (hi-residue)//8-(lo-1-residue)//8


def modulo_partition(short,long,marker):
    """Intersect LOAD-6 failures with their later fates without enumerating k."""
    table=[Counter() for _ in range(8)]
    j=0
    for lo,hi,status,_ in short:
        if status=="erased":
            continue
        while long[j][1]<lo:
            j+=1
        index=j
        while index<len(long) and long[index][0]<=hi:
            a,b,later,_=long[index]
            start,end=max(a,lo),min(b,hi)
            if start<=end:
                for r in range(8):
                    fate="alignment_bound" if marker%2==0 and r%2==0 else later
                    count=residue_count(start,end,r)
                    if count:
                        table[r][fate]+=count
            index+=1
    assert sum(sum(r.values()) for r in table)==sum(hi-lo+1 for lo,hi,s,_ in short if s!="erased")
    return [dict(residue=i,**d) for i,d in enumerate(table)]


def read_first_keys(intervals,marker):
    keys=set()
    for lo,hi,outcome,_ in intervals:
        if outcome=="read_first":
            assert hi-lo<=2
            keys.update(k for k in range(lo,hi+1) if marker%2 or k%2)
    return keys


def boundary_audit(builder):
    rows=[]
    for marker in range(1,16):
        orig=BoundaryPair(288,marker,builder)
        second=BoundaryPair(288,marker,builder,header_spaces=3)
        assert_sat_flip(orig)
        assert_sat_flip(second)
        short,_=sweep(orig)
        long,long_counts=sweep(orig,horizon=10)
        alternate,alt_counts=sweep(second,horizon=10)
        assert long_counts.get("unresolved_by_load_10",0)==alt_counts.get("unresolved_by_load_10",0)==0
        bad_first=read_first_keys(long,marker)
        bad_second=read_first_keys(alternate,marker)
        both=bad_first&bad_second
        q=1<<288
        expected={q-marker} if marker%2 else {q-marker//2,q//2-marker//2} if marker%4==2 else set()
        assert both==expected
        controls=[]
        for k in sorted(both):
            sample=BoundaryPair(288,1 if marker!=1 else 2,builder)
            assert_sat_flip(sample)
            residues=set()
            def record(line):
                residues.add(json.loads(line)[2][0])
            r=pair(MachineSpec(288,"alssPX"),OperandConfig("x-c","p","c",marker,marker,k),
                   sample.word,lambda a:sample.word(a,True),2048,record)
            controls.append(dict(step=k,edit=sample.marker,residues=sorted(residues),**r))
        rows.append(dict(marker=marker,load6_failures=modulo_partition(short,long,marker),
                         residual_controls=controls,
                         layout_one_read_first=sorted(bad_first),
                         layout_two_read_first=sorted(bad_second),
                         both_read_first=sorted(both)))
    return rows


def zero_audit(builder):
    orig=BoundaryPair(288,1,builder)
    assert_sat_flip(orig)
    assert orig.word(0)==orig.word(0,True)
    q=1<<orig.w
    records,counts=sweep(orig,store_marker=0,horizon=12)
    report=[]
    for residue in (1,3,5,7):
        d=Counter()
        for lo,hi,status,_ in records:
            d[status]+=residue_count(lo,hi,residue)
        assert sum(d.values())==q//8
        report.append(dict(residue=residue,**d))
    step=orig.word(0)-1
    lines=[]
    sample=pair(MachineSpec(288,"alssPX"),OperandConfig("x-c","p","c",0,0,step),
                orig.word,lambda a:orig.word(a,True),12,lines.append)
    assert sample["status"]=="distinguished" and sample["load"]==2
    replay=[]
    for width,k,order in product((256,288,320),(1,3,7),("alssPX","aslsLSAS")):
        b=BoundaryPair(width,1,builder)
        cut=[]
        spec=MachineSpec(width,order)
        cfg=OperandConfig("x-c","p","c",0,0,k)
        def collect(row):
            cut.append(json.loads(row)[2][1])
        result=pair(spec,cfg,b.word,lambda a:b.word(a,True),8192,collect)
        assert result["status"]=="matched_prefix"
        Q=1<<width
        assert all(cut.index(Q-i*k)+1==2**i+1 for i in range(1,13))
        exponent=Q//(2*k)
        replay.append(dict(width=width,step=k,order=order,matched=8192,
                           certified_segment_words=exponent,
                           first_possible_nonsegment_load=f"2^({exponent}+1)+1"))
    return dict(same_initial_word=orig.word(0),paired_edit=1,
                literal_partition=report,step_counterexample=step,distinguishing=sample,
                native_carry_replays=replay)


def continuations(out):
    Witness=witness_class()
    previous=json.loads((HERE/"batch8-results/evidence.json").read_text())
    output=[]
    for row in previous["continuations"]:
        base=Witness(80)
        edit=row["edit"]
        alt=Witness(80,base.single_word_edit(edit))
        spec=MachineSpec(base.w,row["order"],row["entry"])
        cfg=OperandConfig(row["rule"],*row["payload"].split("/"),row["marker"],row["marker"],row["alu_literal"])
        sha=hashlib.sha256()
        early_hash=hashlib.sha256()
        changes=Counter()
        last=None
        count=0
        with (out/row["trace"]).open("wb") as raw,gzip.GzipFile(filename="",fileobj=raw,mode="wb",mtime=0) as log:
            def emit(line):
                nonlocal last,count
                record=json.loads(line)
                address=record[2][1]
                if last is not None:
                    changes["increase" if address>last else "decrease" if address<last else "equal"]+=1
                last=address
                data=line.encode()
                log.write(data)
                sha.update(data)
                count+=1
                if count<=8192:
                    early_hash.update(data)
            result=pair(spec,cfg,base.word,alt.word,16384,emit)
        assert early_hash.hexdigest()==row["stream_sha256"]
        if result["status"]=="distinguished":
            result["edited_original_words"]=[base.word(edit),alt.word(edit)]
        output.append({**row,**result,"cursor_changes":dict(changes),
                       "batch8_prefix_sha256":early_hash.hexdigest(),"stream_sha256":sha.hexdigest()})
    return output


def main():
    p=argparse.ArgumentParser()
    p.add_argument("upstream",type=Path)
    p.add_argument("--lean",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    args=p.parse_args()
    upstream,lean,out=args.upstream.resolve(),args.lean.resolve(),args.output.resolve()
    out.mkdir(exist_ok=True,parents=True)
    reconcile(upstream,expected_pin=PIN)
    from mod_eight_one_site_trap_audit import build_mod8_dimacs
    boundary=boundary_audit(build_mod8_dimacs)
    zero=zero_audit(build_mod8_dimacs)
    traces=continuations(out)
    log=lean_build(lean,upstream,extra_modules=("ZeroMarkerCarry",),batch=9)
    (out/"lean-build.log").write_text(log)
    (out/"evidence.json").write_text(json.dumps(dict(schema_version=2,
        upstream_revision=PIN,reconciled_with=ORIGINAL_PIN,base=BASE,remaining=104,
        boundary=boundary,zero_marker=zero,continuations=traces,
        command="python3 audits/alss_asls_engine/run_batch9.py UPSTREAM --lean LEAN --output OUTPUT",
        development=["Initial Lean proof used a reserved name for the exterior initializer.",
                     "A first two-layout conjecture missed two exceptions for each marker congruent to two mod four; retained their corrected exact set."],
        solver_history="Batch 7: UNSAT at width 8; UNKNOWN at widths 16 and 288. Batch 9 does not promote either bounded outcome."),indent=2)+"\n")
    with (out/"large-step-mod8.tsv").open("w",newline="") as f:
        writer=csv.writer(f,delimiter="\t",lineterminator="\n")
        writer.writerow(("marker","k_mod_8","erased_by_10","read_first","aligned","unresolved"))
        for row in boundary:
            for cell in row["load6_failures"]:
                writer.writerow((row["marker"],cell["residue"],cell.get("erased",0),
                                 cell.get("read_first",0),cell.get("alignment_bound",0),
                                 cell.get("unresolved_by_load_10",0)))
    (out/"entry-health.tsv").write_bytes((HERE/"batch8-results/entry-health.tsv").read_bytes())
    with (HERE/"batch8-results/conditional-coverage.tsv").open() as a,(out/"conditional-coverage.tsv").open("w",newline="") as b:
        rows=csv.reader(a,delimiter="\t")
        writer=csv.writer(b,delimiter="\t",lineterminator="\n")
        writer.writerow([*next(rows),"batch9"])
        for row in rows:
            note="-"
            if row[0] in ("x-c","x+c") and row[1]=="p/c" and row[-2]=="open":
                note="raw-last LOAD entry: positive m finite two-layout coverage except Q-m; zero m has fixed-negative-step time obstruction only"
            writer.writerow([*row,note])
    with (HERE/"batch8-results/cluster-health.tsv").open() as source, (out/"cluster-health.tsv").open("w",newline="") as dest:
        rows=csv.DictReader(source,delimiter="\t")
        writer=csv.writer(dest,delimiter="\t",lineterminator="\n")
        writer.writerow((*rows.fieldnames,"batch9"))
        for row in rows:
            result=next((r for r in traces if (r["rule"],r["payload"])==(row["rule"],row["payload"])),None)
            writer.writerow((*row.values(),"-" if result is None else f'{result["status"]} through LOAD {result["load"]}'))
    print(log,end="")
    print([(r["rule"],r["payload"],r["status"],r["load"],r["cursor_changes"]) for r in traces])


if __name__=="__main__":
    main()
