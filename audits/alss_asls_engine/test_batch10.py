import json
from pathlib import Path
import unittest

from run_batch10 import carry_prefix, survivor_scope
from test_batch8 import fixture_builder
from marker_boundary import BoundaryPair, assert_sat_flip

HERE = Path(__file__).resolve().parent


class Batch10Tests(unittest.TestCase):
    def test_carry_rejects_a_preserved_self_stamp(self):
        q, k = 64, 3
        carry = [(61, 0), (61, 61), (58, 0), (61, 0)]
        self.assertEqual(carry_prefix(carry, q, k), (4, None))
        carry[-1] = (61, 61)
        self.assertEqual(carry_prefix(carry, q, k),
                         (3, {"expected": (61, 0), "actual": (61, 61)}))

    def test_native_pair_geometry(self):
        for width in (256, 288, 320):
            with self.subTest(width=width):
                witness = BoundaryPair(width, 1, fixture_builder)
                assert_sat_flip(witness)
                q = 1 << width
                self.assertEqual(witness.n, q//65536)
                self.assertTrue(q//8 <= witness.word(0) < q//4)
                self.assertEqual(witness.word(0), witness.word(0, True))
                self.assertNotEqual(witness.word(1), witness.word(1, True))
                self.assertEqual(witness.word(q//16), 0)

    def test_prior_survivors_outside_scope(self):
        rows = survivor_scope()
        self.assertEqual(len(rows), 4)
        self.assertTrue(all(row["load"] == 16384 and not row["carry_bridge_applies"]
                            and row["reasons"] for row in rows))

    def test_published_evidence_keeps_bounded_and_proved_separate(self):
        evidence = json.loads((HERE / "batch10-results/evidence.json").read_text())
        self.assertEqual(evidence["remaining"], 104)
        self.assertEqual((evidence["sorrys"], evidence["custom_axioms"]), (0, 0))
        self.assertIn("PaddedWitness.noPolynomialDIMACS", evidence["lean_theorems"])
        cases = evidence["scope_replays"]
        self.assertEqual(len(cases), 144)
        self.assertEqual(sum(case["failed_carry_at_load"] is not None for case in cases), 36)
        self.assertTrue(all(case["equal_through_load"] == 8192 for case in cases))
