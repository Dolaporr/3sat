# `L1S1A2B2` Mixed `shl`/`shr` $O_P(\log^3 N)$ Canonical Bit-Slice Orbit Closure (`76.88%` Resolved)

**Date:** 30 November 2026  
**Lean proof:** [`lean/MixedShiftSliceOrbitClosure.lean`](../lean/MixedShiftSliceOrbitClosure.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/mixed_shift_slice_orbit_audit.py`](../audits/mixed_shift_slice_orbit_audit.py) (all 2 checks passed)

---

## 1. Summary of Results

Closing the `(shl/shr, shl/shr)` slice left open in [`notes/l1s1a2-adaptive-core-collapse.md`](l1s1a2-adaptive-core-collapse.md):

1. **Canonical Bit-Slice Closure Under BOTH `shl` and `shr` (`inSlice_shl_closed`, `inSlice_shr_closed`):**  
   Defining `canonSlice b lo len off := ((b >>> lo) % 2^len) <<< off` (`lo ≤ w`, `len + off ≤ w`), the set `InSlice w B` of cardinality $\le |B| \cdot (w + 1)^3 = O_P(\log^3 N) \ll N$ is proved **simultaneously closed under both `(v <<< k) % 2^w` and `v >>> k`**.

2. **Omniscient-Oracle `L1S1A2B2` Closure (`l1s1a2_mixed_shl_shr_oracle_inv`):**  
   Under any mixed `(shl, shr)`, `(shr, shl)`, `(shl, shl)`, or `(shr, shr)` pair of ALUs and any omniscient atomic-event schedule `ev ∈ {load, store, aluP, aluY}`, all registers `(p, y, x)` and memory cells remain strictly inside `InSlice w B` forever — closing **`6,664` additional binary-ISA configurations** at every speed ($D \ge 1$) and lifting total `L1S1A2B2` resolution from `73.99%` (`170,472 / 230,400`) to **`76.88%` (`177,136 / 230,400`)**.
