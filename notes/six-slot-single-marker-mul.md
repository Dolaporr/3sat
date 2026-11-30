# Mod-8 Exclusion for 12 Single-Marker Multiplication Entries and Self-Stamp Store Orbits

**External PR #3 integration (contributed by `Dolaporr`, audited under a strict kernel-only / DPRK threat model).**

## 1. New Exclusion Delta on `L1S2A1B2` (`ALSS` / `ASLS`)

In [langtons-ant-arith-opcode-refinement.md](langtons-ant-arith-opcode-refinement.md), the `48` coarse arithmetic residual tuples of `L1S2A1B2` (`C:ALSS` and `C:ASLS`) expanded into `192` concrete fine-opcode tuples (`66` previously closed, `126` remaining open: `60` unary + `66` binary).

**Theorem (standard width `8 ∣ Q`, independent multiplier `k` and fixed marker `v`).** Among those `126` open tuples, **all `12` single-marker multiplication entries** (`op = mul`, `{vp, vx} = {p, c}`, `{u, v} = {x, c}`, i.e. `p ← (k * x) % Q` with one store copying `p` and one store writing an independent fixed marker `v`) fail to decide standard-width DIMACS 3-SAT at any running time.

**Proof.** On the satisfiable [mod-8 compulsory-read base](mod-eight-one-site-trap-and-excluding-pre-store.md), every initial memory word and both initial registers `p, x` vanish modulo `8`. Consider the `4`-element residue palette
$$
P(k, v) = \{0,\; v,\; kv,\; k^2 v\} \pmod 8.
$$
- If $k$ is odd, $k^2 \equiv 1 \pmod 8$, so $|P(k, v)| \le 3$ and $k \cdot P(k, v) \subseteq P(k, v)$.
- If $k$ is even, $k^3 \equiv 0 \pmod 8$, so $|P(k, v)| \le 4$ and $k \cdot P(k, v) \subseteq P(k, v)$.

Every `LOAD`, `p ← (k * x) % Q`, branch, and arbitrary-address `STORE` writing `v` or `p` preserves membership in $P(k, v)$. Thus at least `4` residues modulo `8` are never read on the base run, and a single-word edit in an unread residue flips `SAT → UNSAT` while preserving the entire trace.

**Updated `L1S2A1B2` fine-opcode arithmetic accounting:**
- Previously closed: `66 / 192` (`126` open)
- Newly closed by [SixSlotSingleMarkerMul.lean](../lean/SixSlotSingleMarkerMul.lean): **`+12`** (`78 / 192` closed, **`114` open** = `48` unary + `66` binary)
- Effective `L1S2A1B2` `{C:ALSS, C:ASLS}` fine-opcode closure rises from `69,858 / 69,984` (**`99.82%`**) to **`69,870 / 69,984` (`99.84%`)**.

## 2. Self-Stamp + Fixed-Marker Invariant and Semantic Replay Lemmas

[SixSlotStoreStamp.lean](../lean/SixSlotStoreStamp.lean) additionally formalizes (kernel-only, zero `native_decide`):
1. **Self-stamp + fixed-marker closure (`unread`):** When one `STORE` writes `M[t] ← t` and the other writes `M[c] ← v`, the reachable cursor residues on the mod-8 base stay inside `{0, v, 2v, 4v}` for `p+x`, `{0, -v}` for `p-x`, and `{0, v, -v}` for `x-p` (all strictly missing at least `4` residues).
2. **Sharpness (`fourCovers`):** Four exceptional orbits already suffice to cover all `8` residues via reverse subtraction along the deterministic walk `[0, 7, 1, 6, 2, 5, 3, 4]`.
3. **Full-word projection & semantic replay (`addProject`, `subtractProject`, `editReplay`, `afterOverwrite`):** Machine-level preservation of avoiding executions and overwrite-erasure across edited memory.

## 3. Security & Kernel Hygiene Audit Decisions (PR #3)

The following files from PR #3 were intentionally **excluded** from integration:
- `audits/store_orbit_review/symbolic.py`: Loaded native shared C libraries via `ctypes.CDLL(find_library("z3"))` (unnecessary native FFI attack surface and external binary dependency).
- `upstream-checks/six-slot-store/check.sh`: External shell script with `rm -rf`, `LEAN_PATH` manipulation, and a hardcoded obsolete commit pin; replaced by the self-contained Lean 4 theorem `unread_all_turns` inside [SixSlotSingleMarkerMul.lean](../lean/SixSlotSingleMarkerMul.lean).
- `lean/SixSlotMixedMask.lean`: Relied on `native_decide` (`Lean.ofReduceBool`), violating our kernel-only verification bar.

## Verification

- Lean 4.19.0 kernel proofs: [SixSlotSingleMarkerMul.lean](../lean/SixSlotSingleMarkerMul.lean) · [SixSlotStoreStamp.lean](../lean/SixSlotStoreStamp.lean)
- Pure-Python audit (`432` live native-width `w=288` DIMACS replays + exhaustive `64`-pair closure + `192`-key partition): [six_slot_single_marker_mul_audit.py](../audits/six_slot_single_marker_mul_audit.py)
