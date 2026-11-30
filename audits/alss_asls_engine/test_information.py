import unittest

from information import Tracker, paired, pc_preemption_bound
from machine import MachineSpec, OperandConfig
from parameter_coverage import parameter_cases


class InformationTests(unittest.TestCase):
    def test_equal_numeric_store_still_kills_original_identity(self):
        t = Tracker(lambda a: 3)
        t.store(1,3,1,frozenset({0}))
        word,deps = t.load(1,2,frozenset())
        self.assertEqual((word,deps),(3,frozenset({0})))
        self.assertEqual(t.first_load[1],2)
        self.assertNotIn(1,t.first_original)
        self.assertIn(1,t.overwritten_first)

    def test_distinguish_on_original_read(self):
        spec = MachineSpec(3,"alssPX")
        cfg = OperandConfig("x+c","p","c")
        result = paired(spec,cfg,lambda a:0,lambda a:int(a==0),0,30)
        self.assertEqual(result["status"],"distinguished")
        self.assertEqual(result["distinguishing_load"],1)

    def test_same_overwrite_then_same_branch_halt(self):
        spec = MachineSpec(3,"alssPX",2)
        cfg = OperandConfig("x+c","p","c")
        result = paired(spec,cfg,lambda a:0,lambda a:int(a==0),0,30,
                        guard={"C":("p",1,False)},stop_at_merge=False)
        self.assertEqual(result["status"],"matched_halt")
        self.assertFalse(result["verdict"])
        self.assertIsNone(result["edit_original_read"])
        self.assertLess(result["first_common_overwrite"],result["halt_step"])

    def test_repeated_cursor_does_not_hide_changed_state(self):
        spec = MachineSpec(3,"alssPX")
        cfg = OperandConfig("x+c","p","x")
        result = paired(spec,cfg,lambda a:0,lambda a:0,7,600,stop_at_merge=False)
        self.assertEqual(result["residues"][7],29)
        self.assertEqual(result["status"],"matched_complete_state_cycle")
        self.assertEqual(result["cycle_load_period"],8)
        self.assertEqual(result["cycle_instruction_period"],48)

    def test_preemption_support_and_conditional_residue(self):
        self.assertEqual(pc_preemption_bound({8,16},33),{0,8,16,33})
        cases = list(parameter_cases("x-c","p/c","alssPX"))
        self.assertEqual(sum(r[1]=="open" for r in cases),1)
        self.assertEqual(len(cases),6)
        self.assertIn("complement",cases[-1][0])


if __name__ == "__main__":
    unittest.main()
