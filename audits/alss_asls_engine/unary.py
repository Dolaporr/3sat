"""Unary LOAD cuts, including pre-LOAD arithmetic and actual write priority."""
from collections import deque
from math import gcd
from machine import MachineSpec, OperandConfig, ORDERS, replay


PAYLOADS = ("c/p","p/c","p/p","p/x")


def cut(spec, cfg):
    code = ORDERS[spec.order]
    rotated = code[spec.entry:] + code[:spec.entry]
    prefix = rotated.split("L",1)[0]
    cycle = rotated[len(prefix):]+prefix
    q = spec.memory_size
    delta = (cfg.alu_literal if cfg.rule == "x+c" else -cfg.alu_literal)%q
    p = 0
    writes = {}
    for site in prefix:
        if site == "A":
            p = delta
        elif site == "P":
            writes[p] = {"p":p,"x":0,"c":cfg.p_marker%q}[cfg.p_payload]
        elif site == "X":
            writes[0] = {"p":p,"x":0,"c":cfg.x_marker%q}[cfg.x_payload]
    return p, writes, cycle.index("X") > cycle.index("P"), cycle.index("X") > cycle.index("A"), delta


def enumerate_cut(spec,cfg,limit):
    q = spec.memory_size
    p,w,last,after,delta = cut(spec,cfg)
    first = (p,0,tuple(sorted(w.items())))
    paths = {first:(None,None)}
    queue = deque([first])
    best = first
    maximum = 0
    status = "fixed_point"
    while queue:
        state = queue.popleft()
        p,mask,stored = state
        mask |= 1 << (p%8)
        if mask.bit_count() > maximum:
            maximum,best = mask.bit_count(),state
            if maximum == 8:
                status = "coverage"
                break
        w = dict(stored)
        for x in (w[p],) if p in w else range(0,q,8):
            nxt = (x+delta)%q
            a = p,{"p":p,"x":x,"c":cfg.p_marker%q}[cfg.p_payload]
            b = x,{"p":nxt if after else p,"x":x,"c":cfg.x_marker%q}[cfg.x_payload]
            next_mem = w.copy()
            next_mem.update((a,b) if last else (b,a))
            dest = (nxt,mask,tuple(sorted(next_mem.items())))
            if dest in paths:
                continue
            if len(paths) >= limit:
                status = "budget"
                queue.clear()
                break
            paths[dest] = state,x
            queue.append(dest)
    record = dict(states=len(paths), max_residues=maximum,status=status)
    if status != "coverage":
        return record
    path = [(best[0],None)]
    while paths[best][0] is not None:
        best,x = paths[best]
        path.append((best[0],x))
    path.reverse()
    _,prefix,_,_,_ = cut(spec,cfg)
    written = set(prefix)
    original = {}
    for p,x in path[:-1]:
        if p not in written:
            original[p] = x
        written.update((p,x))
    actual = replay(spec,cfg,original,len(path),tagged=True)
    assert [(p,x) for p,x,_ in actual[:-1]] == path[:-1] and actual[-1][0] == path[-1][0]
    record.update(loads=len(path),original={a:x for a,x in original.items() if x},trace=actual)
    return record


def normalized_pairs(width,payload):
    """Simultaneous multiplication by odd units preserves aligned memories."""
    q = 1 << width
    units = range(1,q,2)
    claimed = set()
    for c,k in ((c,k) for c in range(q) for k in range(q)):
        if "c" not in payload and c != 0:
            continue
        if (c,k) in claimed:
            continue
        claimed.update(((u*c)%q,(u*k)%q) for u in units)
        yield c,k


class Footprint:
    def __init__(self):
        self.addresses = set()
        self.original_reads = set()
        self.overwritten_first = set()
        self.provenance = {}
        self.first_residues = {}
        self.step = 0
        self._states = {}
        self.repeat = None

    def observe(self, op, address, word, source, memory):
        if op != "L":
            if address not in self.original_reads:
                self.overwritten_first.add(address)
            return
        self.step += 1
        self.addresses.add(address)
        self.first_residues.setdefault(address%8,self.step)
        if source == "original":
            self.original_reads.add(address)
        self.provenance[source] = self.provenance.get(source,0)+1
        if self.repeat is None:
            # At a LOAD cut incoming x is dead and PC is the fixed LOAD.
            state = address,tuple(sorted(memory.items()))
            if state in self._states:
                start = self._states[state]
                self.repeat = {"start_load":start,"period":self.step-start}
                self._states.clear()
            else:
                self._states[state] = self.step

    def summary(self,q,delta,trace):
        kinds = {"translation":0,"reset":0,"fixed_cursor":0,"other":0}
        for (p,x,source),(following,_,_) in zip(trace,trace[1:]):
            if following == p:
                kinds["fixed_cursor"] += 1
            elif x == p:
                kinds["translation"] += 1
            elif following == 0:
                kinds["reset"] += 1
            else:
                kinds["other"] += 1
        return dict(unique_addresses=len(self.addresses),full_address_coverage=len(self.addresses)==q,
                    first_residue_load=self.first_residues,
                    distinct_original_reads=len(self.original_reads),
                    overwritten_without_load=len(self.overwritten_first-self.addresses),
                    loaded_after_overwrite=len(self.overwritten_first & self.addresses),
                    load_provenance=self.provenance,cut_repeat=self.repeat,transition_counts=kinds,
                    ideal_translation_period=q//gcd(q,delta))


def triangular_spots():
    """Check the zero-memory p/x family with no entry-prefix writes."""
    results = []
    for width in (3,4,5,6,7,288):
        q = 1 << width
        for rule in ("x+c","x-c"):
            for divisor in (1,2):
                spec = MachineSpec(width,"alssPX",0)
                cfg = OperandConfig(rule,"p","x",alu_literal=divisor)
                delta = cut(spec,cfg)[-1]
                order = q//gcd(q,delta)
                final = min(order-1,7) if width == 288 else order-1
                target = 1+final*(final+1)//2
                trace = replay(spec,cfg,{},target,tagged=True)
                first = {}
                for step,(p,x,source) in enumerate(trace,1):
                    first.setdefault(p,(step,source,x))
                assert len(first)==final+1
                for i in range(final+1):
                    assert first[(i*delta)%q] == (1+i*(i+1)//2,"original",0)
                results.append(dict(width=width,rule=rule,literal=divisor,coset=order,
                    checked_through_load=target,original_reads=len(first),
                    predicted_full_coset_loads=1+order*(order-1)//2))
    return results
