"""Build the end-to-end native theorem and independently replay finite prefixes."""
import argparse
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import subprocess
from time import monotonic

from machine import MachineSpec, OperandConfig, cluster_keys, replay
from marker_boundary import BoundaryPair, assert_sat_flip
from run_batch8 import reconcile
from run_batch10 import LOCAL_MODULES, UPSTREAM_MODULES, PIN, carry_prefix, lake_build

HERE = Path(__file__).resolve().parent
BASE = "f9e96439aae8bf5116674c6cbaf53fa799f912c2"
MODULES = ("NativeDIMACS", "NativeCarryRAM")
THEOREMS = (
    "NativeDIMACS.scanExtraWhitespace", "NativeDIMACS.parsedPadded",
    "NativeDIMACS.wordOneDiffers", "NativeDIMACS.paddedSemantics",
    "NativeRAM.sixSlots", "NativeRAM.continuingRefines", "NativeRAM.prefixReplay",
    "NativeRAM.nativePairObservations", "NativeRAM.executionReplay",
    "NativeRAM.traceCost", "NativeRAM.extractController", "NativeRAM.nativePairStepBound",
    "NativeRAM.noPolynomialNativeDIMACS",
)
SCHEDULES = {"alssPX": ("P", "X", "A"), "aslsLSAS": ("P", "A", "X")}


def trace_ram(initial, q, k, schedule, load_limit, branches=()):
    """Independent instruction replay with an explicit clock and sparse RAM."""
    events, reads, ram = [], [], {}
    p = x = 0
    for _ in range(load_limit):
        x = ram[p] if p in ram else initial(p)
        reads.append((p, x))
        events.append(("LOAD", p, x))
        for gap in range(4):
            for at, test, answer in branches:
                if at == gap:
                    taken = test(p, x)
                    events.append(("BRANCH", taken, answer if taken else None))
                    if taken:
                        return reads, events, answer
            if gap == 3:
                continue
            op = SCHEDULES[schedule][gap]
            if op == "A":
                p = (x - k) % q
                events.append(("ALU", p))
            else:
                address, value = (p, p) if op == "P" else (x, 0)
                ram[address] = value
                events.append(("STORE", address, value))
    return reads, events, None


def guarded_cases(pair, k, order):
    q = 1 << pair.w
    H = pair.word(0)
    results = []
    for gaps in combinations_with_replacement(range(4), 2):
        for active in (0, 1):
            branches = tuple((gap, (lambda p, x: x == H) if i == active else (lambda p, x: False),
                              i == 0) for i, gap in enumerate(gaps))
            left = trace_ram(pair.word, q, k, order, 8, branches)
            right = trace_ram(lambda a: pair.word(a, True), q, k, order, 8, branches)
            assert left == right and left[2] == (active == 0)
            assert len(left[1]) == 2 + gaps[active] + active
            results.append(dict(gaps=gaps, exits_at=active, steps=len(left[1]), verdict=left[2]))
    return results


def finite_audit(builder):
    runs, exits, width_dependent = [], [], []
    for width in (256, 288):
        pair = BoundaryPair(width, 1, builder)
        q = 1 << width
        assert_sat_flip(pair)
        assert pair.word(0) == pair.word(0, True) and pair.word(1) != pair.word(1, True)
        for order, k in product(SCHEDULES, (1, 3, 7)):
            cfg = OperandConfig("x-c", "p", "c", 0, 0, k)
            left = trace_ram(pair.word, q, k, order, 2048)
            right = trace_ram(lambda a: pair.word(a, True), q, k, order, 2048)
            assert left == right
            assert left[0] == replay(MachineSpec(width, order), cfg, {}, 2048, read_original=pair.word)
            assert carry_prefix(left[0][2:], q, k) == (2046, None)
            runs.append(dict(width=width, schedule=order, k=k, loads=2048,
                             data_events=len(left[1])))
        for order in SCHEDULES:
            exits.extend(dict(width=width, schedule=order, **row)
                         for row in guarded_cases(pair, 3, order))
        k = pair.word(0)-1
        left = trace_ram(pair.word, q, k, "alssPX", 2)[0]
        right = trace_ram(lambda a: pair.word(a, True), q, k, "alssPX", 2)[0]
        assert left[0] == right[0] and left[1][0] == right[1][0] == 1 and left[1] != right[1]
        width_dependent.append(dict(width=width, k=k, first_different_load=2))
    return dict(continuing_runs=runs, guarded_exits=exits,
                width_dependent_counterexamples=width_dependent)


def covered_keys():
    return [{"operand_key": key, "schedule": "aslsLSAS" if key[0] == "asls" else "alssPX",
             "correctness_excluded": False, "runtime_excluded": True,
             "scope": "zero marker, LOAD entry, fixed k > 0, simple six-vertex cycle"}
            for key in cluster_keys("x-c", ("p", "c")) if key[0] != "alssXP"]


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("upstream", type=Path)
    cli.add_argument("--lake", type=Path, required=True)
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    upstream, lake, output = args.upstream.resolve(), args.lake.resolve(), args.output.resolve()
    start = monotonic()
    reconcile(upstream, expected_pin=PIN)
    from mod_eight_one_site_trap_audit import build_mod8_dimacs

    log, axioms = lake_build(upstream, lake, extra_modules=MODULES, theorems=THEOREMS, batch=11)
    finite = finite_audit(build_mod8_dimacs)
    sources = [*(upstream/"lean"/f"{m}.lean" for m in UPSTREAM_MODULES),
               *(HERE/f"{m}.lean" for m in LOCAL_MODULES+MODULES),
               Path(__file__), HERE/"run_batch10.py",
               upstream/"audits/mod_eight_one_site_trap_audit.py"]
    evidence = dict(
        schema_version=2, base=BASE, upstream_revision=PIN, remaining=104,
        lean_theorems=axioms, sorrys=0, custom_axioms=0,
        tool_versions=dict(lean=log.splitlines()[0],
                           lake=subprocess.check_output([lake, "--version"], text=True).strip()),
        exclusions=covered_keys(), finite=finite,
        prior_evidence=["../batch9-results/evidence.json", "../batch10-results/evidence.json"],
        runtime_seconds=round(monotonic()-start, 3),
        source_sha256={p.name: sha256(p.read_bytes()).hexdigest() for p in sources},
        reproduction_commands=[
            "python3 audits/alss_asls_engine/run_batch11.py UPSTREAM --lake LAKE --output OUTPUT",
            "python3 -m unittest discover -v -s audits/alss_asls_engine",
        ],
        final_evidence_classification=dict(
            runtime_excluded="all fixed polynomial clocks, on the stated subfamily",
            correctness_excluded="none at unrestricted runtime",
            solver_status="no new solver run",
        ),
    )
    output.mkdir(parents=True, exist_ok=True)
    (output/"lean-build.log").write_text(log)
    (output/"evidence.json").write_text(json.dumps(evidence, indent=2)+"\n")
    print(log, end="")
    print(f"Reconciled 104 keys. Replayed {len(finite['continuing_runs'])} continuing pairs "
          f"and {len(finite['guarded_exits'])} timed branch-exit pairs.")


if __name__ == "__main__":
    main()
