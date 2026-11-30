"""Contrast the fixed marker address with upstream's moving raw-address marker."""
from itertools import product
from machine import run


class Toy:
    n = 0
    def __init__(self,width):
        self.w = width
    def word(self,addr):
        return 0


def main():
    for w,order in product(range(3,9), ("Lsta","Lsat")):
        q = 1 << w
        sites = {"L":("L",), "s":("S","p","p"), "t":("S","x",1), "a":("A","add")}
        code = [sites[s]+(i+1,) for i,s in enumerate(order)]
        code += [("B","eq",False,0,0,5,"NO"),("B","eq",False,0,0,0,"YES")]
        result = run(code,0,Toy(w),120*q)
        assert len(set(result.reads)) == q
    print("12 zero-memory toy runs: all addresses read for widths 3..8, ALSS and ASLS")

if __name__ == "__main__":
    main()
