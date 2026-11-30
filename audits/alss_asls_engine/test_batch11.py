import json
from pathlib import Path
import unittest

from marker_boundary import BoundaryPair
from run_batch11 import covered_keys, guarded_cases, trace_ram
from test_batch8 import fixture_builder

HERE = Path(__file__).resolve().parent


class Batch11Tests(unittest.TestCase):
    def test_guarded_exit_at_both_sites_and_all_gap_placements(self):
        pair = BoundaryPair(256, 1, fixture_builder)
        for order in ("alssPX", "aslsLSAS"):
            cases = guarded_cases(pair, 3, order)
            self.assertEqual(len(cases), 20)
            self.assertEqual({row["steps"] for row in cases}, {2, 3, 4, 5, 6})
            self.assertEqual({row["verdict"] for row in cases}, {True, False})

    def test_continuation_counts_exact_instruction_events(self):
        branches = ((0, lambda p, x: False, True), (3, lambda p, x: False, False))
        for order in ("alssPX", "aslsLSAS"):
            reads, events, answer = trace_ram(lambda _: 0, 256, 1, order, 4, branches)
            self.assertEqual(reads, [(0, 0), (255, 0), (255, 255), (254, 0)])
            self.assertEqual(len(events), 4*6)
            self.assertIsNone(answer)

    def test_runtime_exclusion_does_not_close_correctness_key(self):
        keys = covered_keys()
        self.assertEqual(len(keys), 4)
        self.assertEqual({key["schedule"] for key in keys}, {"alssPX", "aslsLSAS"})
        self.assertTrue(all(row["runtime_excluded"] and not row["correctness_excluded"]
                            for row in keys))
        audit = json.loads((HERE/"batch11-results/evidence.json").read_text())
        self.assertEqual(audit["remaining"], 104)
        self.assertEqual(audit["exclusions"], json.loads(json.dumps(keys)))
        self.assertEqual(
            set(audit["lean_theorems"]["NativeRAM.noPolynomialNativeDIMACS"]),
            {"propext", "Classical.choice", "Quot.sound"},
        )
