"""Check a single fixed marker and arbitrary fixed multiplier in the upstream residual."""
from collections import Counter
from itertools import product
import argparse
import csv
from pathlib import Path
import sys
from machine import Witness, run


def closure(k, v):
    palette = {0, v}
    while True:
        nxt = palette | {(k*x) % 8 for x in palette}
        if nxt == palette:
            return palette
        palette = nxt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("upstream", type=Path, nargs="?")
    parser.add_argument("--tsv",type=Path)
    args = parser.parse_args()
    if args.upstream is None:
        if args.tsv:
            parser.error("--tsv regeneration requires the pinned upstream checkout")
        fixture = Path(__file__).with_name("residual.tsv")
        with fixture.open(newline="") as f:
            reader = csv.reader(f, delimiter="\t")
            next(reader)
            rows = [tuple(row) for row in reader]
        print("Using the committed 192-key fixture; pass the upstream checkout to reclassify")
    else:
        sys.path.insert(0, str(args.upstream.resolve() / "audits"))
        from langtons_ant_arith_refinement_audit import classify_arith_residual
        roles = ("p","x","c")
        rows = []
        for key in product(("alssPX","alssXP","asls"),("p","c"),roles,roles,roles,
                           ("add","sub","rsub","mul")):
            old = classify_arith_residual(*key)
            if old == "notIn48Residual":
                continue
            order, vp, vx, u, v, op = key
            hit = old == "openUnaryShiftOrOddMul" and op == "mul"
            if hit:
                assert {vp,vx} == {"p","c"} and {u,v} == {"x","c"}
            rows.append((*key,old,"single_marker_mul_D1" if hit else old))
    if args.tsv:
        with args.tsv.open("w",newline="") as f:
            writer = csv.writer(f, delimiter="\t",lineterminator="\n")
            writer.writerow(("order","vp","vx","u","v","op","upstream","review"))
            writer.writerows(rows)
    counts = Counter(row[-1] for row in rows)
    assert len(rows) == 192 and counts["single_marker_mul_D1"] == 12
    assert counts["openUnaryShiftOrOddMul"] == 48 and counts["openBinaryLangtonsAnt"] == 66
    for k, v in product(range(8),repeat=2):
        expected = {0,v,k*v%8,k*k*v%8}
        assert closure(k,v) == expected
        assert len(expected) <= (3 if k%2 else 4)
    base = Witness(80)
    q = 1 << base.w
    replayed = 0
    for order, vp, vx, u, vrole, op, old, new in rows:
        if new != "single_marker_mul_D1":
            continue
        for k, marker in ((0,3),(-1,3),(q-2,q-1),(3,5),(5,-7),(8,1)):
            palette = closure(k % 8,marker % 8)
            missing = min(set(range(8))-palette)
            addr = 32 + missing
            alt = Witness(80,base.single_word_edit(addr))
            instructions = {"L":("L",), "A":("MULX",k),
                            "P":("S","p",marker if vp == "c" else vp),
                            "X":("S","x",marker if vx == "c" else vx)}
            seq = {"alssPX":"LPXA","alssXP":"LXPA","asls":"LPAX"}[order]
            code = [instructions[s]+(i+1,) for i,s in enumerate(seq)]
            code += [("B","eq",False,"x",0,"NO",5),("B","eq",False,0,0,0,"YES")]
            for entry in range(6):
                left = run(code,entry,base,256)
                assert all(a % 8 in palette for a in left.reads)
                assert left == run(code,entry,alt,256)
                replayed += 1
    print(f"{replayed} paired native-width replays on the 12 exact tuple keys")
    print("192 keys, 66 prior exclusions, 12 proposed D=1 exclusions, 114 remaining")
    print("64 independent marker/multiplier pairs; closure sizes at most 4 even / 3 odd")


if __name__ == "__main__":
    main()
