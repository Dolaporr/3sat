"""Generate disjoint operand-support cells; F preserves each actual public operand."""
from collections import Counter
from itertools import product
import json


def canonical_cycle(order):
    i = order.index("L")
    return order[i:] + order[:i]


def cell(schedule, alias, load, alu, stores):
    if load == "F":
        return "fixed LOAD"
    if alias:
        return "one mutable destination"
    if load == "x":
        return "self-addressed LOAD"
    overwrite = schedule == "ASLS" and stores[1][0] == "p"
    if alu == "other" and overwrite:
        return "ASLS overwrite before LOAD"
    if alu == "other":
        return "other numerical instruction"
    targets = sorted(a for a, v in stores)
    if targets == ["F", "F"]:
        return "PR3 fixed targets"
    if targets == ["x", "x"] and all(v == "F" for a, v in stores):
        return "PR3 indirect markers"
    if targets == ["F", "x"] and all(v == "F" for a, v in stores):
        return "PR3 mixed markers"
    if ("F", "F") in stores and any(a == v and a != "F" for a,v in stores):
        return "self-stamp and fixed marker"
    if overwrite:
        return "ASLS overwrite before LOAD"
    return "remaining cursor STORE pairs"


def enumerate_cells():
    for order, alias in product(("ALSS","ASLS"), (True, False)):
        roles = ("F","p") if alias else ("F","p","x")
        # With coincident destinations, represent every numerical instruction
        # by its verbatim parameter in a single cell. With distinct destinations,
        # normalize add(x,p) to add(p,x); other includes all remaining ISA forms.
        alus = ("other",) if alias else ("add","sub","rev","other")
        for load, alu, a, v, b, y in product(roles, alus, roles, roles, roles, roles):
            stores = ((a,v),(b,y))
            yield canonical_cycle(order), alias, load, alu, stores, cell(order,alias,load,alu,stores)


if __name__ == "__main__":
    rows = list(enumerate_cells())
    assert len({r[:-1] for r in rows}) == len(rows) == 2008
    print(json.dumps(Counter(r[-1] for r in rows), sort_keys=True))
