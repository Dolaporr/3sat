"""Paired six-slot execution with original-cell provenance and cycle checks."""
from collections import Counter
from dataclasses import dataclass, field
import hashlib
import json

from machine import ORDERS


@dataclass
class Tracker:
    original: object
    writes: dict = field(default_factory=dict)
    origins: dict = field(default_factory=dict)
    first_load: dict = field(default_factory=dict)
    first_original: dict = field(default_factory=dict)
    first_store: dict = field(default_factory=dict)
    overwritten_first: set = field(default_factory=set)

    def load(self, address, step, address_deps):
        self.first_load.setdefault(address, step)
        if address in self.writes:
            return self.writes[address], self.origins[address] | address_deps
        self.first_original.setdefault(address,step)
        return self.original(address), frozenset({address}) | address_deps

    def store(self,address,value,step,deps):
        if address not in self.first_original:
            self.overwritten_first.add(address)
        self.first_store.setdefault(address,step)
        self.writes[address] = value
        self.origins[address] = deps


def program(spec, guard):
    """Two nonmutating branches, placed after LOAD and ALU respectively."""
    code = []
    for op in ORDERS[spec.order]:
        code.append(op)
        if op == "L":
            code.append("B")
        if op == "A":
            code.append("C")
    entry_site = ORDERS[spec.order][spec.entry]
    return code, code.index(entry_site), guard


def paired(spec,cfg,left,right,edit,limit,guard=None,stop_at_merge=True):
    """Run a known one-word edit pair, requiring observed lockstep equality.

    A shared overwrite certificate is sufficient for the entire continuation
    under deterministic register-only control, including later termination.
    Explicit branch rules here are executable representatives of that model.
    """
    a,b = Tracker(left),Tracker(right)
    code,pc,guard = program(spec,guard or {})
    q = spec.memory_size
    p = x = 0
    dp = dx = ctrl = frozenset()
    counts = Counter()
    dirty = True
    visited = {}
    first_cover = {}
    prefix = []
    result = {}
    hasher = hashlib.sha256()
    for i in range(1,limit+1):
        op = code[pc]
        if op == "L":
            # Complete state, including the otherwise dead incoming raw register.
            state = (pc,p,x,tuple(sorted(a.writes.items())),dirty)
            if state in visited:
                start,load = visited[state]
                result.update(status="matched_complete_state_cycle",cycle_start_step=start,
                              cycle_instruction_period=i-start,cycle_load_period=counts["L"]-load,
                              cycle_cursor=p,cycle_raw=x,cycle_write_cells=len(a.writes),
                              marker_fixed_law=(cfg.p_payload=="c" and cfg.x_payload=="p" and
                                  p==(cfg.p_marker+(cfg.alu_literal if cfg.rule=="x+c" else -cfg.alu_literal))%q and
                                  x==cfg.p_marker%q and a.writes.get(p)==x and a.writes.get(x)==p))
                break
            visited[state] = i,counts["L"]
        counts[op] += 1
        next_pc = (pc+1)%len(code)
        event = [i,pc,op,p,x]
        if op == "L":
            va,da = a.load(p,i,dp)
            vb,_ = b.load(p,i,dp)
            first_cover.setdefault(p%8,counts["L"])
            event += [p,va,vb]
            if va != vb:
                result.update(status="distinguished",distinguishing_load=i,address=p)
                prefix.append(event)
                break
            x,dx = va,da | ctrl
        elif op in ("P","X"):
            address,ad = (p,dp) if op=="P" else (x,dx)
            payload = cfg.p_payload if op=="P" else cfg.x_payload
            marker = cfg.p_marker if op=="P" else cfg.x_marker
            value,deps = {"p":(p,dp),"x":(x,dx),"c":(marker%q,frozenset())}[payload]
            a.store(address,value,i,deps|ad|ctrl)
            b.store(address,value,i,deps|ad|ctrl)
            event += [address,value]
            if dirty and address == edit:
                dirty = False
                result.update(first_common_overwrite=i,overwritten_value=value)
                if stop_at_merge:
                    result.update(status="coalesced",complete_suffix="equal by identical state")
                    prefix.append(event)
                    break
        elif op == "A":
            k = cfg.alu_literal
            p = (x+k if cfg.rule=="x+c" else x-k)%q
            dp = dx | ctrl
            event += [p]
        else:
            reg,constant,verdict = guard.get(op,("p",q,None))
            value,deps = (p,dp) if reg=="p" else (x,dx)
            taken = value == constant
            event += [taken]
            ctrl |= deps
            if taken and verdict is not None:
                result.update(status="matched_halt",verdict=verdict,halt_step=i)
                prefix.append(event)
                break
        hasher.update(json.dumps(event,separators=(",",":")).encode()+b"\n")
        if i <= 64:
            prefix.append(event)
        pc = next_pc
    else:
        result["status"] = "matched_prefix"
    result.update(counts=dict(counts),edit=edit, edit_original_read=a.first_original.get(edit),
                  edit_first_store=a.first_store.get(edit),edit_first_load=a.first_load.get(edit),
                  working_dependency_count=len(dp|dx|ctrl),
                  original_read_count=len(a.first_original),
                  preempted_count=len(a.overwritten_first),residues=first_cover,
                  event_prefix=prefix,event_stream_sha256=hasher.hexdigest())
    return result


def pc_preemption_bound(initial_palette, marker):
    """Before its first LOAD a p/c cell can be overwritten only here.

    A retained self-stamp was written after a LOAD of that same address,
    except for a prefix at zero. A raw STORE can use an original reply,
    the fixed marker, zero, or a returned address already loaded.
    """
    return set(initial_palette) | {0, marker}
