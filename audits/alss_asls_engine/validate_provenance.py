"""Run Batch 4's exact sweeps, candidate checks and Lean proof."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import os
import random
import csv
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from machine import ORDERS, MachineSpec, OperandConfig, cluster_keys, replay
from invariants import residue_mask
from cegis import query, synthesize
from ledger import digest, write
from provenance import cut_script, verify_script

PIN = "1a29cbb7aa5f5688b2b4f2328f23e698e852712d"
PARENT = "6801d5aa312436b7d766789a913ed27480d606f6"
HERE = Path(__file__).resolve().parent


def group_entries(payload):
    groups = {}
    for name, code in ORDERS.items():
        start = code.index("L")
        cycle = code[start:] + code[:start]
        raw_last = cycle.index("X") > cycle.index("P")
        after_alu = cycle.index("X") > cycle.index("A")
        for entry in range(4):
            prefix = (code[entry:] + code[:entry]).split("L",1)[0]
            writes = [s for s in prefix if s in "PX"]
            premark = "none" if not writes else ("marker" if writes[-1] == ("X" if payload == "p/c" else "P") else "zero")
            groups.setdefault((raw_last,after_alu if payload == "c/p" else False,premark), []).append((name,entry))
    return groups


def screen(width, payload):
    rng = random.Random(43)
    best = None
    q = 1 << width
    for order, entry in product(ORDERS,range(4)):
        for _ in range(128):
            marker = rng.randrange(q)
            memory = {a: 8*rng.randrange(q//8) for a in range(q)}
            spec = MachineSpec(width,order,entry)
            config = OperandConfig("x-p",*payload,p_marker=marker,x_marker=marker)
            trace = replay(spec,config,memory,48)
            count = residue_mask(trace).bit_count()
            if best is None or count > best["residues"]:
                best = dict(residues=count,order=order,entry=entry,marker=marker,
                            initial={a:v for a,v in memory.items() if v},trace=trace)
    return dict(width=width,payload="/".join(payload),trials=2048,load_horizon=48,best=best)

def native_replay():
    source = HERE.parent/"store_orbit_review/machine.py"
    spec = importlib.util.spec_from_file_location("native_dimacs_witness",source)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    base = mod.Witness(80)
    q = 1 << base.w
    checks = 0
    for marker in (0,1,2,3,q-1,q//2+1):
        palette = {0,marker%8,(-marker)%8}
        address = next(a for a in range(32,40) if a%8 not in palette)
        edit = mod.Witness(80,base.single_word_edit(address))
        assert base.word(address) != edit.word(address) and base.n == edit.n
        cfg = OperandConfig("x-p","p","c",x_marker=marker)
        for order, entry in product(ORDERS,range(4)):
            config = MachineSpec(base.w,order,entry)
            trace = replay(config,cfg,{},64,read_original=base.word,tagged=True)
            peer = replay(config,cfg,{},64,read_original=edit.word,tagged=True)
            assert trace == peer and all(p%8 in palette and p != address for p,_,_ in trace)
            checks += 1
    return dict(width=base.w,j=80,markers=6,entry_pairs=checks,loads=64,status="matched")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--retry-ms",type=int,default=12000)
    args = parser.parse_args()
    started = time.perf_counter()
    upstream, lean, out = args.upstream.resolve(), args.lean.resolve(), args.output.resolve()
    assert subprocess.check_output(["git","-C",upstream,"rev-parse","HEAD"],text=True).strip() == PIN
    sys.path.insert(0,str(upstream/"audits"))
    from langtons_ant_arith_refinement_audit import classify_arith_residual
    keys = cluster_keys("x-p",("p","c"))
    assert len(keys) == 6 and all(classify_arith_residual(*key).startswith("open") for key in keys)
    crosswalk = HERE.parent/"alss_asls_batch2/results/entry-crosswalk.tsv"
    with crosswalk.open() as f:
        rows = list(csv.DictReader(f,delimiter="\t"))
    exact = {tuple(r[k] for k in ("order","vp","vx","u","v","opcode")) for r in rows}
    roles = ("p","x","c")
    upstream_keys = {k for k in product(("alssPX","alssXP","asls"),("p","c"),roles,roles,roles,
                                       ("add","sub","rsub"))
                     if classify_arith_residual(*k).startswith("open")}
    assert exact == upstream_keys and len(exact) == 114
    out.mkdir(parents=True,exist_ok=True)
    groups = group_entries("p/c")
    tasks = list(product((5,6),(12,21,24),groups))
    def execute(task):
        width, bound, (raw_last, after_alu, prefix) = task
        text = cut_script(width,bound,"p/c",raw_last,prefix,raw_after_alu=after_alu)
        result = verify_script(text)
        first = dict(smt_sha256=digest(text),**result)
        history = [first]
        if result["status"] == "unknown" and args.retry_ms:
            text = cut_script(width,bound,"p/c",raw_last,prefix,timeout=args.retry_ms,raw_after_alu=after_alu)
            result = verify_script(text)
            history.append(dict(smt_sha256=digest(text),**result))
        return dict(width=width,loads=bound,threshold=4,orders=groups[task[2]],
                    attempts=history,**result)
    with ThreadPoolExecutor(6) as pool:
        runs = list(pool.map(execute,tasks))
    # Positive boundary check and a separate c/p encoder smoke test.
    controls = []
    for payload,width,threshold in (("p/c",5,3),("c/p",5,3)):
        text = cut_script(width,12,payload,True,"none",target=threshold)
        controls.append(dict(payload=payload,width=width,loads=12,threshold=threshold,
                             **verify_script(text,("c","p0","x0","p1","x1","p2","x2"))))
    candidates = [synthesize(width) for width in (5,6)]
    for candidate in candidates:
        assert candidate["finite_candidate"] == ("address_guard","stable_zero","reset_sink")
    winner = candidates[-1]["finite_candidate"]
    for obligation in ("initialization","inductiveness","implication"):
        (out/f"{obligation}.smt2").write_text(query(6,winner,obligation)[0])
    with tempfile.TemporaryDirectory() as temp:
        subprocess.run([lean,"-o",Path(temp)/"LangtonsAntArithRefinement.olean",
                        "LangtonsAntArithRefinement.lean"],cwd=upstream/"lean",check=True)
        proof = subprocess.run([lean,"-DwarningAsError=true",HERE/"ZeroReset.lean"],
                               env={**os.environ,"LEAN_PATH":temp},capture_output=True,text=True)
    samples = [screen(width,payload) for width,payload in product((5,6),(("p","c"),("c","p")))]
    with (out/"cluster-health.tsv").open("w",newline="") as file:
        writer = csv.writer(file,delimiter="\t",lineterminator="\n")
        writer.writerow(("cluster","keys","theoretical_residues","empirical_max","SMT","status"))
        zeros = sum(r["status"] == "unsat" for r in runs)
        for payload in ("p/c","c/p"):
            tested = max(s["best"]["residues"] for s in samples if s["payload"] == payload)
            writer.writerow(("x-p "+payload,6,3 if payload == "p/c" and not proof.returncode else 8,
                             tested,f"{zeros}/{len(runs)} UNSAT for >=4" if payload=="p/c" else
                             "SAT control for >=3",
                             "Lean-Verified Exclusion" if payload=="p/c" and not proof.returncode else "Open"))
    record = dict(upstream=PIN,parent=PARENT,arithmetic_working_set=len(exact),sweep=runs,cegis=candidates,
                  controls=controls,empirical=samples,native_dimacs_replay=native_replay(),
                  development_failures=[
                    "Lean initial Fin subtraction rewrite used an unavailable lemma; Fin.sub_def corrected it.",
                    "First runner import order selected the legacy machine; loading the engine machine before the solver fixed it."
                  ],
                  proof_scope="Lean residue bound on runDual; native DIMACS witness bridge in the research note",
                  lean_exit=proof.returncode,lean_output=proof.stdout+proof.stderr,
                  lean=subprocess.check_output([lean,"--version"],text=True).strip(),
                  lean_source_sha256=digest((HERE/"ZeroReset.lean").read_text()),
                  command="python3 audits/alss_asls_engine/validate_provenance.py UPSTREAM --lean LEAN --output OUTPUT",
                  python=sys.version,seconds=round(time.perf_counter()-started,3),
                  entries=[dict(key=key,status="Lean-Verified Exclusion" if not proof.returncode else "Open",
                                dimacs_scope="standard width; relies on upstream's editable modulo-eight DIMACS family")
                           for key in keys])
    write(out/"evidence.json",record)
    print(proof.stdout+proof.stderr,end="")
    if proof.returncode:
        raise SystemExit(proof.returncode)


if __name__ == "__main__":
    main()
