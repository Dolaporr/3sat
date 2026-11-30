"""Disjoint parameter cases for the reconciled arithmetic frontier."""
from collections import Counter
import csv


def parameter_cases(rule,payload,order):
    has_marker = "c" in payload
    unary = rule in ("x+c","x-c")
    if unary:
        yield "k = 0 mod Q", "excluded conditionally", "SixSlotUnary.zeroStepPalette"
        parameter = "gcd(8,k,c)" if has_marker else "gcd(8,k)"
        prefix = "k != 0 mod Q; "
    else:
        parameter = "gcd(8,c)"
        prefix = ""
    proof = ("SixSlotUnary.alignedOrbit" if unary else
             "SixSlotAddSub.alignedMarker" if rule in ("p+x","p-x") else
             "SixSlotInformation.reverseAligned")
    for divisor in (8,4,2):
        yield f"{prefix}{parameter} = {divisor}", "excluded conditionally", proof
    residual = f"{prefix}{parameter} = 1"
    if unary and payload == "p/c" and order in ("alssPX","asls"):
        side = "raw-last LOAD entry; fixed negative signed displacement; fixed integer marker >= 16"
        yield f"{residual}; {side}", "excluded conditionally", "SixSlotInformation.overwritePrefix"
        residual += "; complement of negative-step erasure conditions"
    elif unary and payload == "c/p" and order == "asls":
        literal = 1 if rule == "x+c" else 7
        side = f"LSAS LOAD entry; marker 1; literal {literal}"
        yield f"{residual}; {side}", "excluded conditionally", "native replay + SixSlotInformation.markerLasso"
        residual += "; complement of certified LSAS configuration"
    yield residual, "open", "-"


def build(entries,path):
    counts = Counter()
    with path.open("w",newline="") as file:
        writer = csv.writer(file,delimiter="\t",lineterminator="\n")
        identity = ("cursor","payload","order","vp","vx","u","v","opcode")
        writer.writerow((*identity,"disjoint_case","classification","theorem"))
        for row in entries:
            if row["status_standard_width"] != "open":
                continue
            for case,status,proof in parameter_cases(row["cursor"],row["payload"],row["order"]):
                writer.writerow((*(row[k] for k in identity),case,status,proof))
                counts[status] += 1
    return counts
