import gzip
import hashlib
import json
import os
from pathlib import Path
import unittest

from run_batch9 import residue_count, modulo_partition
from marker_boundary import BoundaryPair, assert_sat_flip, sweep
from test_batch8 import fixture_builder

HERE=Path(__file__).resolve().parent


class Batch9Tests(unittest.TestCase):
    def test_count_signed_residues_by_interval(self):
        for lo in range(-10,10):
            for hi in range(lo,16):
                for r in range(8):
                    self.assertEqual(residue_count(lo,hi,r),sum(k%8==r for k in range(lo,hi+1)))

    def test_partition_tag_order(self):
        old=[(1,15,"unresolved_by_load_6",6)]
        new=[(1,7,"erased",7),(8,15,"read_first",8)]
        buckets=modulo_partition(old,new,2)
        self.assertEqual(sum(r.get("alignment_bound",0) for r in buckets),7)
        self.assertEqual(sum(r.get("erased",0) for r in buckets),4)
        self.assertEqual(sum(r.get("read_first",0) for r in buckets),4)

    def test_zero_store_marker_does_not_force_zero_literal(self):
        b=BoundaryPair(288,1,fixture_builder)
        assert_sat_flip(b)
        self.assertEqual(b.word(0),b.word(0,True))
        k=b.word(0)-1
        self.assertEqual(k%2,1)
        records,_=sweep(b,store_marker=0,horizon=12)
        outcome,when=next((s,n) for lo,hi,s,n in records if lo<=k<=hi)
        self.assertEqual((outcome,when),("read_first",2))

    def test_published_counts_and_full_state_streams(self):
        evidence=json.loads((HERE/"batch9-results/evidence.json").read_text())
        self.assertEqual(evidence["remaining"],104)
        self.assertEqual(sum(len(row["both_read_first"]) for row in evidence["boundary"]),16)
        self.assertEqual(len(evidence["zero_marker"]["native_carry_replays"]),18)
        directory=os.environ.get("BATCH9_TRACE_DIR")
        for trace in evidence["continuations"]:
            self.assertEqual((trace["status"],trace["load"]),("matched_prefix",16384))
            self.assertEqual(sum(trace["cursor_changes"].values()),16383)
            self.assertGreater(trace["cursor_changes"]["increase"],0)
            self.assertGreater(trace["cursor_changes"]["decrease"],0)
            if directory:
                initial,full=hashlib.sha256(),hashlib.sha256()
                with gzip.open(Path(directory)/trace["trace"],"rb") as rows:
                    for index,line in enumerate(rows,1):
                        full.update(line)
                        if index<=8192:
                            initial.update(line)
                        i,pc,left,right,v1,v2=json.loads(line)
                        self.assertEqual(i,index)
                        self.assertEqual(left[:4],right[:4])
                        self.assertEqual(v1,v2)
                self.assertEqual(index,16384)
                self.assertEqual(initial.hexdigest(),trace["batch8_prefix_sha256"])
                self.assertEqual(full.hexdigest(),trace["stream_sha256"])


if __name__=="__main__":
    unittest.main()
