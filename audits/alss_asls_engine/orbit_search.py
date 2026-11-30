"""Exact breadth-first exploration of aligned small-word LOAD cuts."""
from collections import deque
from itertools import product
from machine import MachineSpec, OperandConfig, ORDERS, replay


def cuts(payload):
    """Group all entry points by next LOAD and resulting STORE semantics."""
    out = {}
    p_pay,x_pay = payload.split("/")
    for name, order in ORDERS.items():
        for entry in range(4):
            rotated = order[entry:] + order[:entry]
            prefix = rotated.split("L",1)[0]
            cycle = rotated[len(prefix):] + prefix
            prior = [p_pay if op=="P" else x_pay for op in prefix if op in "PX"]
            value = None if not prior else int(prior[-1]=="c")
            last = cycle.index("X") > cycle.index("P")
            after = x_pay == "p" and cycle.index("X") > cycle.index("A")
            out.setdefault((last,after,value),[]).append((name,entry))
    return out


def explore(width, rule, payload, cut, limit):
    """Odd marker normalized to one. A first, unstamped LOAD may choose any aligned word."""
    q = 1 << width
    raw_last, after, prefix = cut
    start = (0, 0, () if prefix is None else ((0,prefix),))
    nodes = {start: (None,None)}
    queue = deque([start])
    best = start
    best_count = 0
    reason = "fixed_point"
    while queue:
        node = queue.popleft()
        p, mask, writes = node
        mask |= 1 << (p%8)
        if mask.bit_count() > best_count:
            best,best_count = node,mask.bit_count()
            if best_count == 8:
                reason = "coverage"
                break
        memory = dict(writes)
        replies = (memory[p],) if p in memory else range(0,q,8)
        for x in replies:
            new_p = (p+x if rule == "p+x" else p-x)%q
            values = {"p":p,"x":x,"c":1}
            a,b = payload.split("/")
            at_p = p,values[a]
            at_x = x,new_p if after and b=="p" else values[b]
            new_mem = memory.copy()
            new_mem.update((at_p,at_x) if raw_last else (at_x,at_p))
            successor = (new_p,mask,tuple(sorted(new_mem.items())))
            if successor in nodes:
                continue
            if len(nodes) >= limit:
                reason = "state_budget"
                queue.clear()
                break
            nodes[successor] = node,x
            queue.append(successor)
    trace = [(best[0],None)]
    while nodes[best][0] is not None:
        best,x = nodes[best]
        trace.append((best[0],x))
    trace.reverse()
    result = dict(width=width,cut=cut,states=len(nodes),status=reason,max_residues=best_count,loads=len(trace))
    if reason == "coverage":
        order,entry = cuts(payload)[cut][0]
        written = {0} if prefix is not None else set()
        initial = {}
        for p,x in trace[:-1]:
            if p not in written:
                initial[p] = x
            written.update((p,x))
        config = OperandConfig(rule,*payload.split("/"))
        actual = replay(MachineSpec(width,order,entry),config,initial,len(trace))
        assert actual[:-1] == trace[:-1] and actual[-1][0] == trace[-1][0]
        assert len({p%8 for p,_ in actual}) == 8
        result.update(order=order,entry=entry,trace=actual,initial={a:v for a,v in initial.items() if v})
    return result


def finite_screen(widths=(3,4,5,6)):
    for rule,payload,width in product(("p+x","p-x"),("c/c","c/p","c/x","p/c"),widths):
        # A state budget bounds the larger exploratory runs. Widths three
        # and four are small enough to certify the minimum when it exists.
        cap = 120000 if width <= 4 else 1000
        outcomes = [explore(width,rule,payload,cut,cap) for cut in cuts(payload)]
        yield dict(rule=rule,payload=payload,width=width,outcomes=outcomes)
