import json
import unittest

from machine import MachineSpec, OperandConfig
from marker_boundary import BoundaryPair, assert_sat_flip, marker_zero_status, sweep
from state_hash import pair, RAM


class Tiny:
    w = 4

    def __init__(self, marker):
        self.marker=marker

    def word(self,a):
        return 8 if a in (0,7,8) else 0

    def ranges(self):
        yield from ((a,a,self.word(a)) for a in range(16))


def fixture_builder(_):
    forcing = []
    for a in (8,80,88):
        for b in (b" 800",b"-800"):
            for c in (b" 808",b"-808"):
                line=b"  "+str(a).encode()+b" "
                if len(line)%2==0:
                    line+=b" "
                line+=b+b" "
                if len(line)%2==0:
                    line+=b" "
                line+=c+b" 0"
                if len(line)%2==0:
                    line+=b" "
                forcing.append(line+b"\n")
    return b"p cnf 808 100\n"+b"".join(forcing),b"  8   80  88 0 \n",b" -8  -80 -88 0 \n",88


class Batch8Tests(unittest.TestCase):
    def test_all_positive_small_marker_layouts_and_word_zero(self):
        for m in range(16):
            pair = BoundaryPair(288,m,fixture_builder)
            assert_sat_flip(pair)
            self.assertNotEqual(pair.word(m),pair.word(m,True))
            self.assertEqual(pair.word(0)==pair.word(0,True),m!=0)
        self.assertEqual(marker_zero_status(1),"word_zero_loaded_first")
        self.assertEqual(marker_zero_status(2),"alignment")
        self.assertEqual(marker_zero_status(0),"zero_alu_literal")

    def test_interval_execution_matches_every_tiny_literal(self):
        for m in range(1,16):
            tiny=Tiny(m)
            rows,counts=sweep(tiny)
            self.assertEqual(sum(counts.values()),15)
            for k in range(1,16):
                tape={a:tiny.word(a) for a in range(16)}
                p=0
                actual="unresolved_by_load_6"
                for load in range(1,7):
                    if p==m:
                        actual="read_first"
                        break
                    x=tape[p]
                    if x==m:
                        actual="erased"
                        break
                    tape[p],tape[x]=p,m
                    p=(x-k)%16
                expected=next(s for lo,hi,s,_ in rows if lo<=k<=hi)
                self.assertEqual(actual,expected)

    def test_incremental_hash_cancels_restored_values(self):
        r=RAM(lambda a:7,8,"test")
        start=r.digest()
        r.store(5,4)
        self.assertNotEqual(r.digest(),start)
        r.store(5,7)
        self.assertEqual(r.digest(),start)
        self.assertEqual(r.overlay,{})

    def test_hashed_state_requires_exact_cycle_and_tracks_r1(self):
        logs=[]
        spec=MachineSpec(8,"alssPX")
        cfg=OperandConfig("x-c","p","c",0,0,0)
        res=pair(spec,cfg,lambda a:0,lambda a:0,8,logs.append)
        self.assertEqual((res["status"],res["entry_load"],res["period"]),("cycle",1,1))
        self.assertEqual(len(json.loads(logs[0])[2]),5)
        report=pair(spec,cfg,lambda a:0,lambda a:int(a==0),8,lambda r:None)
        self.assertEqual(report["next_r1"],{"sat":0,"unsat":1})

    def test_all_four_native_trajectory_artifacts(self):
        from pathlib import Path
        import gzip
        import hashlib
        import os

        base=Path(__file__).resolve().parent/"batch8-results"
        data=json.loads((base/"evidence.json").read_text())
        self.assertEqual(data["remaining"],104)
        entries=data["continuations"]
        self.assertEqual({(r["rule"],r["payload"]) for r in entries},
                         {("x-c","p/c"),("x-c","p/p"),("x-c","p/x"),("x+c","p/c")})
        self.assertTrue(all(r["status"]=="matched_prefix" and r["load"]==8192 for r in entries))
        directory=os.environ.get("BATCH8_TRACE_DIR")
        if directory:
            for record in entries:
                digest=hashlib.sha256()
                with gzip.open(Path(directory)/record["trace"],"rb") as stream:
                    for index,row in enumerate(stream,1):
                        digest.update(row)
                        n,pc,left,right,x,y=json.loads(row)
                        self.assertEqual(index,n)
                        self.assertEqual(left[:4],right[:4])
                        self.assertEqual(x,y)
                self.assertEqual(index,8192)
                self.assertEqual(digest.hexdigest(),record["stream_sha256"])
