"""Stream complete LOAD states; confirm hash matches by exact RAM replay."""
import hashlib
import json

from machine import ORDERS


class RAM:
    def __init__(self, original, width, namespace):
        self.original = original
        self.size = width//8
        self.overlay = {}
        self.fingerprint = int.from_bytes(hashlib.sha256(namespace.encode()).digest(),"big")

    def token(self,address,value):
        return int.from_bytes(hashlib.sha256(address.to_bytes(self.size,"little") +
                                             value.to_bytes(self.size,"little")).digest(),"big")

    def read(self,address):
        return self.overlay[address] if address in self.overlay else self.original(address)

    def store(self,address,value):
        if address in self.overlay:
            self.fingerprint ^= self.token(address,self.overlay.pop(address))
        if value != self.original(address):
            self.overlay[address] = value
            self.fingerprint ^= self.token(address,value)

    def digest(self):
        return f"{self.fingerprint:064x}"


def cuts(spec,cfg,original,namespace):
    ram = RAM(original,spec.width,namespace)
    q = spec.memory_size
    order = ORDERS[spec.order]
    pc,p,x = spec.entry,0,0
    while True:
        site=order[pc]
        if site=="L":
            yield pc,p,x,ram
            x=ram.read(p)
        elif site=="A":
            p=(x+(cfg.alu_literal if cfg.rule=="x+c" else -cfg.alu_literal))%q
        else:
            cursor = site=="P"
            address,payload = (p,cfg.p_payload) if cursor else (x,cfg.x_payload)
            marker = cfg.p_marker if cursor else cfg.x_marker
            value={"p":p,"x":x,"c":marker%q}[payload]
            ram.store(address,value)
        pc=(pc+1)%4


def identical_checkpoints(spec,cfg,original,namespace,start,end):
    previous = None
    for i,(pc,p,x,ram) in enumerate(cuts(spec,cfg,original,namespace),1):
        if i==start:
            previous=pc,p,x,ram.overlay.copy()
        if i==end:
            return previous==(pc,p,x,ram.overlay)
    raise AssertionError("unreachable")


def pair(spec,cfg,left,right,limit,emit):
    streams=[cuts(spec,cfg,l,n) for l,n in ((left,"upstream-mod8-base"),(right,"single-word-edit"))]
    seen={}
    for index in range(1,limit+1):
        a,b=(next(stream) for stream in streams)
        aa,bb=a[:3],b[:3]
        ar,br=a[3],b[3]
        pa,pb=aa[1],bb[1]
        ha,hb=ar.digest(),br.digest()
        va,vb=ar.read(pa),br.read(pb)
        # r0 is the cursor p; r1 is the incoming previous LOAD register x.
        row=[index,aa[0],[pa%8,pa,pa,aa[2],ha],
             [pb%8,pb,pb,bb[2],hb],va,vb]
        emit(json.dumps(row,separators=(",",":"))+"\n")
        if aa!=bb or va!=vb:
            return dict(status="distinguished",load=index,before=dict(sat=aa,unsat=bb),
                        next_r1=dict(sat=va,unsat=vb),address=pa,ram_hashes=[ha,hb])
        key=aa,bb,ha,hb
        if key in seen:
            first=seen[key]
            cert=all(identical_checkpoints(spec,cfg,fn,n,first,index)
                     for fn,n in ((left,"upstream-mod8-base"),(right,"single-word-edit")))
            if cert:
                return dict(status="cycle",load=index,entry_load=first,period=index-first,
                            pc=aa[0],state=row[2:4],verification="exact sparse overlays and registers after hash match")
        seen[key]=index
    return dict(status="matched_prefix",load=limit)
