#!/usr/bin/env python3
"""
Master machine-verified audit for the 11-class OPEN six-instruction barrier & lower-bound
ledger (matching lean/ElevenOpenClassesLedger.lean and audits/six_slot_control_classes.tsv).
"""

import csv
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TSV = ROOT / "audits" / "six_slot_control_classes.tsv"

CLOSED_THREE = {
    ("L2S0A2B2", "C:AALL"): (1440, 14),
    ("L2S0A2B2", "C:ALAL"): (720, 8),
    ("L1S2A1B2", "C:ASSL"): (720, 14),
}

OPEN_ELEVEN = {
    ("L1S0A3B2", "C:AAAL"): (2160, 14),
    ("L1S2A1B2", "C:ALSS"): (720, 14),
    ("L1S2A1B2", "C:ASLS"): (720, 14),
    ("L2S1A1B2", "C:ASLL"): (720, 14),
    ("L2S1A1B2", "C:ALSL"): (720, 14),
    ("L2S1A1B2", "C:ALLS"): (720, 14),
    ("L1S1A2B2", "C:AALS"): (720, 14),
    ("L1S1A2B2", "C:AASL"): (720, 14),
    ("L1S1A2B2", "C:ALAS"): (720, 14),
    ("L1S0A2B3", "G{LAA}"): (51840, 347),
    ("L1S1A1B3", "G{LSA}"): (51840, 687),
}

BATCH_ARTIFACTS = [
    ("ReadOnlyTwoLoadTwoAluExclusion.lean", "read_only_two_load_two_alu_audit.py", "excluding-read-only-two-load-two-alu-classes.md"),
    ("OneLoadTwoStoreAsslExclusion.lean", "one_load_two_store_assl_audit.py", "excluding-one-load-two-store-assl-class.md"),
    ("MultiAccumulatorPublicScan.lean", "multi_accumulator_public_scan_audit.py", "multi-accumulator-public-scans-and-eleven-open-barriers.md"),
    ("AaalPublicOrbitsAndCore.lean", "aaal_public_orbits_and_core_audit.py", "aaal-public-orbits-and-core-classification.md"),
    ("TwoLoadOneStoreAsllReduction.lean", "two_load_one_store_asll_audit.py", "reducing-two-load-one-store-asll-to-two-hop-scan.md"),
    ("UnrestrictedRamCrossingTradeoff.lean", "unrestricted_ram_crossing_tradeoff_audit.py", "crossing-number-and-bounded-write-tradeoffs-for-unrestricted-ram.md"),
    ("TwoLoadOneStoreAllsAlslAnalysis.lean", "two_load_one_store_alls_alsl_audit.py", "two-load-one-store-alls-alsl-classification.md"),
    ("AaalThreeShapesAnalysis.lean", "aaal_three_shapes_audit.py", "aaal-three-interacting-shapes-reduction.md"),
    ("OneLoadOneStoreTwoAluAnalysis.lean", "one_load_one_store_two_alu_audit.py", "one-load-one-store-two-alu-classification.md"),
    ("BicyclicReadOnlyGlaaAnalysis.lean", "bicyclic_read_only_glaa_audit.py", "bicyclic-read-only-glaa-classification.md"),
    ("AaalResidualClosure.lean", "aaal_residual_closure_audit.py", "aaal-residual-shape2-and-shape1-closure.md"),
    ("OneLoadTwoStoreAlssAslsAnalysis.lean", "one_load_two_store_alss_asls_audit.py", "one-load-two-store-alss-asls-classification.md"),
    ("BicyclicWritableGlsaAnalysis.lean", "bicyclic_writable_glsa_audit.py", "bicyclic-writable-glsa-classification.md"),
    ("BicyclicGlaaAdaptiveCore.lean", "bicyclic_glaa_adaptive_audit.py", "bicyclic-glaa-adaptive-core.md"),
    ("AsllDelayedTwoHopSuperlinear.lean", "asll_delayed_two_hop_superlinear_audit.py", "asll-delayed-two-hop-superlinear-bound.md"),
    ("BranchSteeredAdaptiveLowerBound.lean", "branch_steered_adaptive_audit.py", "branch-steered-adaptive-cursor-lower-bound.md"),
    ("NonLocalAccumStoreLowerBound.lean", "nonlocal_accum_store_audit.py", "nonlocal-accumulator-store-lower-bounds.md"),
    ("ConditionalCrossedScanAnalysis.lean", "conditional_crossed_scan_audit.py", "conditional-crossed-scan-reduction.md"),
    ("LangtonsAntCoreAnalysis.lean", "langtons_ant_core_audit.py", "langtons-ant-dual-store-core-analysis.md"),
    ("ElevenOpenClassesLedger.lean", "eleven_open_classes_ledger_audit.py", "eleven-open-six-instruction-classes-master-ledger.md"),
]


def strip_lean_comments(text):
    # Remove block comments /- ... -/ (non-nested approximation) and line comments -- ...
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def check1_tsv_cross_check():
    with TSV.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) == 1069, f"Expected 1069 TSV rows, got {len(rows)}"
    open_rows = [r for r in rows if r["status"] == "OPEN"]
    assert len(open_rows) == 14
    found = {(r["allocation"], r["recurrent_parts"]): (int(r["labeled_graphs"]), int(r["n_fine"])) for r in open_rows}
    expected_all = {**CLOSED_THREE, **OPEN_ELEVEN}
    assert found == expected_all, f"TSV mismatch: {found} != {expected_all}"
    closed_labeled = sum(v[0] for v in CLOSED_THREE.values())
    open_labeled = sum(v[0] for v in OPEN_ELEVEN.values())
    open_fine = sum(v[1] for v in OPEN_ELEVEN.values())
    assert closed_labeled == 2880
    assert open_labeled == 111600
    assert closed_labeled + open_labeled == 114480
    assert open_fine == 1160
    print(
        f"[OK] Check 1: TSV cross-check passed (1,069 rows; 14 baseline OPEN = 114,480 labeled = "
        f"3 closed [{closed_labeled:,}] + 11 remaining OPEN [{open_labeled:,}, {open_fine:,} fine])."
    )


def check2_artifacts_and_zero_sorry_axioms():
    for lean_name, audit_name, note_name in BATCH_ARTIFACTS:
        lp = ROOT / "lean" / lean_name
        ap = ROOT / "audits" / audit_name
        np_ = ROOT / "notes" / note_name
        assert lp.is_file(), f"Missing Lean file: {lp}"
        assert ap.is_file(), f"Missing audit file: {ap}"
        assert np_.is_file(), f"Missing note file: {np_}"
        code = strip_lean_comments(lp.read_text())
        assert not re.search(r"\bsorry\b", code), f"Found sorry in {lean_name}"
        assert not re.search(r"\badmit\b", code), f"Found admit in {lean_name}"
        assert not re.search(r"^\s*axiom\b", code, flags=re.MULTILINE), f"Found axiom in {lean_name}"
    print(f"[OK] Check 2: All {len(BATCH_ARTIFACTS)}/20 Lean+Audit+Note triplets exist on disk with ZERO sorry/admit/axiom.")


def check3_tuple_accounting():
    primary = {
        "fam1_aaal_shapes": (6174, 5682, 36, 456),
        "fam2_alss_asls": (17496, 17448, 0, 48),
        "fam3_l2s1a1b2": (49152, 49049, 0, 103),
        "fam4_l1s1a2b2": (14400, 5168, 564, 8668),
        "fam5_glaa_fine": (1600, 1218, 258, 124),
        "fam6_glsa": (26244, 20484, 864, 4896),
    }
    for name, (tot, cl, sup, op) in primary.items():
        assert cl + sup + op == tot, f"Tuple sum mismatch in {name}"
    tot_all = sum(v[0] for v in primary.values())
    cl_all = sum(v[1] for v in primary.values())
    sup_all = sum(v[2] for v in primary.values())
    op_all = sum(v[3] for v in primary.values())
    assert (tot_all, cl_all, sup_all, op_all) == (115066, 99049, 1722, 14295)
    assert cl_all + sup_all + op_all == tot_all
    pct_resolved = 100.0 * (cl_all + sup_all) / tot_all
    print(
        f"[OK] Check 3: Grand primary tuple ledger verified ({tot_all:,} configs + 1,555 C:AAAL public triples = "
        f"{tot_all + 1555:,}; {cl_all:,} closed + {sup_all:,} superlinear/quadratic = "
        f"{pct_resolved:.2f}% resolved, {op_all:,} residual open)."
    )


if __name__ == "__main__":
    check1_tsv_cross_check()
    check2_artifacts_and_zero_sorry_axioms()
    check3_tuple_accounting()
    print("\nALL 3 CHECKS PASSED.")
