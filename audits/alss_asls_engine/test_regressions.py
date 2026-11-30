"""Run with python3 -m unittest discover -s audits/alss_asls_engine."""
import copy
import json
from pathlib import Path
import unittest

from experiment import REFUTED, validate
from invariants import residue_mask
from machine import MachineSpec, OperandConfig, cluster_keys, replay
from unary import Footprint, cut, triangular_spots


ROOT = Path(__file__).resolve().parent


def ints(mapping):
    return {int(a):v for a,v in mapping.items()}


def fixture(name):
    return json.loads((ROOT/name).read_text())


class Regression(unittest.TestCase):
    def test_independent_markers_preserve_alias_counterexample(self):
        result = fixture("../alss_asls_batch2/results/evidence.json")["witness"]
        initial = {result["nonzero"]:8}
        cfg = OperandConfig("x-p","c","c",result["p_marker"],result["x_marker"])
        spec = MachineSpec(result["width"],"alssPX",result["entry"])
        self.assertEqual(replay(spec,cfg,initial,len(result["loads"])),[tuple(x) for x in result["loads"]])
        self.assertEqual(residue_mask(replay(spec,cfg,initial,12)),255)

    def test_shared_marker_preserves_two_counterexamples(self):
        for row in fixture("results/evidence.json")["search"]:
            if row["status"] != "sat":
                continue
            spec = MachineSpec(row["width"],"alssPX",int(row["premarked"]))
            cfg = OperandConfig("x-p","c","c")
            observed = replay(spec,cfg,ints(row["memory"]),row["loads"])
            self.assertEqual(observed,[tuple(x) for x in row["trace"]])
            self.assertEqual(residue_mask(observed),255)

    def test_raw_last_still_covers_and_cursor_last_stays_at_zero(self):
        cfg = OperandConfig("p-x","p","c")
        raw = replay(MachineSpec(4,"alssPX",1),cfg,{},254)
        cursor = replay(MachineSpec(4,"alssXP",1),cfg,{},254)
        self.assertEqual(residue_mask(raw),255)
        self.assertEqual(residue_mask(raw[:-1]).bit_count(),7)
        self.assertEqual(residue_mask(cursor),1)

    def test_unary_prefix_may_execute_alu_and_store_at_shifted_address(self):
        cfg = OperandConfig("x-c","p","p",alu_literal=1)
        spec = MachineSpec(3,"aslsLSAS",2)
        p,writes,_,_,delta = cut(spec,cfg)
        self.assertEqual((p,writes,delta),(7,{0:7},7))
        self.assertEqual(replay(spec,cfg,{},1,tagged=True),[(7,0,"original")])

    def test_footprint_does_not_count_post_write_load_as_original(self):
        result = Footprint()
        spec = MachineSpec(3,"alssPX",1)
        cfg = OperandConfig("p-x","p","c")
        trace = replay(spec,cfg,{},254,tagged=True,observer=result.observe)
        metrics = result.summary(8,0,trace)
        self.assertTrue(metrics["full_address_coverage"])
        self.assertLess(metrics["distinct_original_reads"],8)
        self.assertGreater(metrics["loaded_after_overwrite"],0)

    def test_parametric_spots(self):
        self.assertEqual(len(triangular_spots()),24)

    def test_reject_finite_or_conditional_promotion(self):
        record = dict(schema_version=2,upstream_revision="a"*40,
            operand_keys=cluster_keys("x+c",("p","x")),machine_spec={},execution_order={},
            invariant_candidates=[dict(id="parity",scope="conditional",status="lean_verified",lean_theorem="t")],
            rejected_conjectures=[], search_bounds=[],solver_status={},counterexample_traces=[],
            lean_theorems=["t"],axiom_dependencies={"t":[]},reproduction_commands=[],
            final_evidence_classification=dict(status="open"))
        validate(record)
        for name in REFUTED:
            trial = copy.deepcopy(record)
            trial["invariant_candidates"][0]["id"] = name
            with self.assertRaisesRegex(ValueError,"refuted"):
                validate(trial)
        record["native_dimacs_argument"] = "test fixture"
        record["final_evidence_classification"] = dict(status="excluded",basis="parity")
        with self.assertRaisesRegex(ValueError,"conditional"):
            validate(record)
        record["invariant_candidates"][0]["scope"] = "all_operands"
        record["invariant_candidates"][0]["status"] = "bounded_unsat"
        with self.assertRaisesRegex(ValueError,"unrestricted proof"):
            validate(record)


if __name__ == "__main__":
    unittest.main()
