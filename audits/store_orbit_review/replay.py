"""Generate both rooted classes; replay paired native-width DIMACS runs."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
import json
from machine import Witness, run
from partition import canonical_cycle


def topologies(schedule):
    """Label L=0, A=1, the STOREs 2,3, branches 4,5. Terminals are ordered."""
    for n in (5, 6):
        for suffix in permutations(range(1,6), n-1):
            cycle = (0,) + suffix
            if set(range(4)) - set(cycle):
                continue
            order = "".join("LASS"[i] for i in cycle if i < 4)
            if order != canonical_cycle(schedule):
                continue
            nxt = {s: cycle[(i+1) % n] for i,s in enumerate(cycle)}
            branches = sorted(set(cycle) & {4,5})
            if n == 6:
                for t1,t2 in permutations(("YES","NO")):
                    edges = {**nxt, 4:(nxt[4],t1), 5:(nxt[5],t2)}
                    for entry in cycle:
                        yield edges, entry
            else:
                b, = branches
                off = 9-b
                exit_edges = {**nxt, b:(nxt[b],off), off:("YES","NO")}
                for entry in cycle:
                    yield exit_edges, entry
                for first, (t1,t2) in product(cycle, permutations(("YES","NO"))):
                    yield {**nxt, b:(nxt[b],t1), off:(first,t2)}, off


def checks():
    base = Witness(80)
    assert base.w == 288
    start = (len(base.prefix) + base.W - 1)//base.W + 1
    addresses = {a % 8:a for a in range(start,start+8)}
    edits = {r:Witness(80,base.single_word_edit(a)) for r,a in addresses.items()}
    for r, edit in edits.items():
        a = addresses[r]
        assert edit.n == base.n and edit.word(a) != base.word(a)
        assert all(edit.word(i) == base.word(i) for i in (0,a-1,a+1))
    assert [i for i,(x,y) in enumerate(zip(base.tail,base.bad)) if x != y] == [1,5,9]
    for file in [base,*edits.values()]:
        file.word = lru_cache(maxsize=4096)(file.word)
    outcomes = Counter()
    checks = 0
    for schedule in ("ALSS","ASLS"):
        graphs = list(topologies(schedule))
        assert len({(tuple(e[k] for k in range(6)),i) for e,i in graphs}) == 720
        for (edge, entry), op, stamp in product(graphs, ("add","sub","rev"), ("p","x")):
            r = 1 if op == "add" else 3
            for c in (0, addresses[r]):
                # Signed comparison exercises wraparound, equality enables repeated runs.
                code = [("L",edge[0]), ("A",op,edge[1]), ("S",stamp,stamp,edge[2]),
                        ("S",c,-1,edge[3]), ("B","lt",True,"p",1,*edge[4]),
                        ("B","eq",False,"p","x",*edge[5])]
                left = run(code,entry,base,100)
                right = run(code,entry,edits[r],100)
                assert addresses[r] not in left.reads and left == right
                checks += 1
                outcomes[left.outcome] += 1
    mixed = 0
    for schedule in ("ALSS","ASLS"):
        for (edge, entry), op in product(topologies(schedule), ("add","sub","rev")):
            code = [("L",edge[0]), ("A",op,edge[1]), ("S","x",-1,edge[2]),
                    ("S",0,2,edge[3]), ("B","lt",True,"p",1,*edge[4]),
                    ("B","eq",False,"p","x",*edge[5])]
            left = run(code,entry,base,100)
            residue_set = {a % 8 for a in left.reads}
            assert len(residue_set) <= {"add":5,"sub":4,"rev":7}[op]
            r = min(set(range(8)) - residue_set)
            assert left == run(code,entry,edits[r],100)
            mixed += 1
    # Deliberately read an edited word before and after a coincident STORE.
    # The arithmetic-site subset starts at zero, so use the native input at
    # address zero in a two-memory alias control.
    class One:
        w, n = 16, 16
        def __init__(self, word):
            self.first = word
        def word(self, p):
            return self.first if p == 0 else 0
    code = [("L",1),("B","eq",False,"x",7,"YES","NO"),("S",0,7,0),
            ("A","sub",0),("S","x","x",0),("B","eq",True,0,0,0,"NO")]
    assert [run(code,0,One(v),6).outcome for v in (7,8)] == ["YES","NO"]
    assert [run(code,2,One(v),6).outcome for v in (7,8)] == ["YES","YES"]
    assert run(code,2,One(7),1).outcome == "TIMEOUT"
    print(json.dumps(dict(native_width=base.w, stamp_pairs=checks, mixed_pairs=mixed, outcomes=outcomes,
                          edit_residues=sorted(addresses), alias_controls=2),sort_keys=True))


if __name__ == "__main__":
    checks()
