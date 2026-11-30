"""Build the native carry bridge and reproduce the bounded scope checks."""
import argparse
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import re
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from machine import MachineSpec, OperandConfig, ORDERS, cluster_keys, replay
from marker_boundary import BoundaryPair, assert_sat_flip
from run_batch8 import reconcile

HERE = Path(__file__).resolve().parent
PIN = "5fe4f5921663279ebc3fe672994f604444138887"
BASE = "43990e4ecf0dc66781a08aa5d57e2ebf7cb36502"
UPSTREAM_MODULES = ("LangtonsAntArithRefinement", "NativeBandWidthSimulation")
LOCAL_MODULES = ("ZeroReset", "AddSubPalettes", "UnaryPalettes", "Information",
                 "ZeroMarkerCarry", "NativeCarryBridge", "NativeCarryWitness")
THEOREMS = (
    "nativeWidthOfInterval", "exponentialInBits", "equalNativeReplies",
    "equalNativeRepliesASLS", "cursorLastKeepsSelf", "polynomialBelowBudget",
    "noFastOppositeVerdicts", "noPolynomialController",
    "PaddedWitness.exactWidth", "PaddedWitness.packed",
    "PaddedWitness.equalExplicitReplies", "PaddedWitness.positiveCore",
    "PaddedWitness.negativeCore", "PaddedWitness.noPolynomialDIMACS",
)


def lake_build(upstream, lake, *, extra_modules=(), theorems=THEOREMS, batch=10):
    lean = lake.with_name("lean")
    version = subprocess.check_output([lean, "--version"], text=True)
    assert "(version 4.19.0," in version
    local_modules = LOCAL_MODULES + extra_modules
    with TemporaryDirectory(prefix=f"alss-batch{batch}-lake-") as tmp:
        work = Path(tmp)
        for source, modules in ((upstream / "lean", UPSTREAM_MODULES),
                                (HERE, local_modules)):
            for name in modules:
                copyfile(source / f"{name}.lean", work / f"{name}.lean")
        roots = json.dumps(UPSTREAM_MODULES + local_modules)
        (work / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n")
        (work / "lakefile.toml").write_text(
            f'name = "Batch{batch}"\ndefaultTargets = ["CarryBridge"]\n\n'
            '[[lean_lib]]\nname = "CarryBridge"\n'
            f'roots = {roots}\nleanOptions = {{ warningAsError = true }}\n'
        )
        env = {**os.environ, "PATH": f"{lake.parent}{os.pathsep}{os.environ['PATH']}"}
        result = subprocess.run([lake, "build"], cwd=work, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = version + "$ lake build\n" + result.stdout
        if result.returncode:
            raise RuntimeError(log)
    deps = {}
    for theorem in theorems:
        prefix = f"'SixSlotNativeCarry.{theorem}'"
        assert prefix in log, theorem
        match = re.search(re.escape(prefix) + r" depends on axioms:\s*\[([^\]]*)\]", log)
        deps[theorem] = sorted({name.strip() for name in match[1].split(",")}) if match else []
    assert "sorryAx" not in log and set().union(*map(set, deps.values())) <= {
        "propext", "Quot.sound", "Classical.choice"
    }
    return log + f"Batch {batch} build passed: 0 sorrys, 0 custom axioms\n", deps


def carry_prefix(trace, q, k):
    """Compare each addressed reply against the initially empty carry tape."""
    filled = set()
    i = 0
    for index, actual in enumerate(trace):
        p = q - (i + 1) * k
        expected = (p, p if i in filled else 0)
        if actual != expected:
            return index, {"expected": expected, "actual": actual}
        if i in filled:
            filled.remove(i)
            i += 1
        else:
            filled.add(i)
            i = 0
    return len(trace), None


def scope(builder, max_loads=8192):
    cases = []
    witness_audits = []
    for width in (256, 288, 320):
        witness = BoundaryPair(width, 1, builder)
        assert_sat_flip(witness)
        q = 1 << width
        H = witness.word(0)
        assert witness.n == 1 << (width - 16) and q//8 <= H < q//4
        assert witness.word(0, True) == H and witness.word(1) != witness.word(1, True)
        witness_audits.append(dict(width=width, bit_length=witness.n,
                                   pad=f"2^{width-19} bytes total", header_word=H,
                                   edited_word=1, assignment_space=32,
                                   evidence="symbolic padding plus finite clause truth tables"))
        for k, order, entry in product((1, 3, 7), ORDERS, range(4)):
            spec = MachineSpec(width, order, entry)
            cfg = OperandConfig("x-c", "p", "c", 0, 0, k)
            left = replay(spec, cfg, {}, max_loads, read_original=witness.word)
            right = replay(spec, cfg, {}, max_loads,
                           read_original=lambda a: witness.word(a, True))
            assert left == right
            start = next(i for i, read in enumerate(left[:3]) if read == (q-k, 0))
            matched, first_mismatch = carry_prefix(left[start:], q, k)
            assert matched == (3 if order == "alssXP" else len(left)-start)
            cases.append(dict(width=width, k=k, order=order, entry=entry,
                              entry_instruction=ORDERS[order][entry],
                              first_exterior_load=start+1, carry_replies=matched,
                              failed_carry_at_load=(start+matched+1 if first_mismatch else None),
                              first_mismatch=first_mismatch, equal_through_load=max_loads))
    return witness_audits, cases


def survivor_scope():
    previous = json.loads((HERE / "batch9-results/evidence.json").read_text())
    cases = []
    for row in previous["continuations"]:
        reasons = []
        if row["marker"] != 0:
            reasons.append("nonzero marker")
        if row["payload"] != "p/c":
            reasons.append("different STORE payload at raw address")
        if row["rule"] != "x-c":
            reasons.append("different ALU operation")
        if ORDERS[row["order"]][row["entry"]] != "L":
            reasons.append("different initial instruction")
        assert reasons
        cases.append({**row, "carry_bridge_applies": False, "reasons": reasons})
    return cases


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--lake", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    upstream, lake, out = args.upstream.resolve(), args.lake.resolve(), args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    start = monotonic()
    reconcile(upstream, expected_pin=PIN)
    from mod_eight_one_site_trap_audit import build_mod8_dimacs

    log, dependencies = lake_build(upstream, lake)
    (out / "lean-build.log").write_text(log)
    witnesses, cases = scope(build_mod8_dimacs)
    hashed = [*(upstream / "lean" / f"{m}.lean" for m in UPSTREAM_MODULES),
              *(HERE / f"{m}.lean" for m in LOCAL_MODULES), HERE / "run_batch10.py",
              upstream / "audits/mod_eight_one_site_trap_audit.py"]
    evidence = dict(
        schema_version=2, batch=10, base=BASE, upstream_revision=PIN, remaining=104,
        operand_keys=cluster_keys("x-c", ("p", "c")),
        conditional_coverage=dict(
            alssPX="exponential time bound for zero marker, fixed negative step, LOAD entry",
            alssXP="binary carry fails at the fourth exterior LOAD in every sampled case",
            asls="exponential time bound for the aslsLSAS LOAD-entry representative",
            working_status="open for every key; no unconditional any-time exclusion",
        ),
        tool_versions=dict(lean=log.splitlines()[0],
                           lake=subprocess.check_output([lake, "--version"], text=True).strip()),
        reproduction_commands=[
            "python3 audits/alss_asls_engine/run_batch10.py UPSTREAM --lake LAKE --output OUTPUT",
            "BATCH9_TRACE_DIR=BATCH9_OUTPUT python3 -m unittest discover -v -s audits/alss_asls_engine",
        ],
        native_rule=dict(N="encoded ASCII DIMACS bit length including padding",
                         width="16 * ceil(log2(N+2)/16)", bit_length="2^(w-16)"),
        lean_theorems=dependencies, sorrys=0, custom_axioms=0,
        assumptions=["PaddedDIMACSSemantics for the exact padded bytes",
                     "zero marker, fixed k > 0, x-k modulo 2^w, p/c payload, raw-last LOAD entry",
                     "termination determined by public N and addressed LOAD replies; each LOAD costs a step"],
        search_bounds=dict(widths=[256, 288, 320], literals=[1, 3, 7], loads=8192),
        solver_status="not run",
        tested_padded_witnesses=witnesses, scope_replays=cases, batch9_survivors=survivor_scope(),
        final_evidence_classification=dict(
            lean="native exponential equal-reply budget; no polynomial controller under explicit semantic certification",
            bounded="144 paired runs; cursor-last carry refutation in 36 cases",
            open="other-entry asymptotic bounds, CPU control extraction, semantic grammar linkage and all-time exclusions",
        ),
        source_sha256={p.name: sha256(p.read_bytes()).hexdigest() for p in hashed},
        runtime_seconds=round(monotonic()-start, 3),
    )
    (out / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n")
    print(log, end="")
    print(f"Reconciled 104 entries and checked {len(cases)} paired scope cases.")


if __name__ == "__main__":
    main()
