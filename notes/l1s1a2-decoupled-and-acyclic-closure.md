# `L1S1A2B2` Omniscient-Oracle Decoupled-Register & 2-Hop Acyclic Closure (`+14,816` Closed -> `83.31%` Binary-ISA / `57.33%` Primary)

**Summary.** Delivers a massive collapse of the remaining `51,344`-config adaptive binary-ISA core of `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}` (`2,160` labeled graphs, `14,400` primary supports, `230,400` binary-ISA configurations) at **every speed ($D \ge 1$)** under an **omniscient atomic-event oracle** (`tr : List Event3`), closing **`+14,816 / 51,344` (`28.86%`)** in one batch! This lifts total `L1S1A2B2` binary-ISA resolution from `76.88%` to **`83.31%` (`191,952 / 230,400`)** and lifts op-independent primary `L1S1A2B2` resolution from `40.39%` to **`57.33%` (`8,256 / 14,400`)** (`1,800` self-load from Batch 25 + `640` new 2-hop acyclic supports = `+2,440` primary closed!).

## Main Machine-Checked Theorems (`lean/L1S1A2DecoupledAndAcyclicClosure.lean`)

1. **Acyclic 1-Hop / 2-Hop Bounded-Palette Closure (`l1s1a2_acyclic_p_vS_xc_palette_inv`, `l1s1a2_acyclic_y_vS_xc_palette_inv` — `640` primary / `4,904` new binary-ISA CLOSED):**
   - Whenever `vS ∈ {x, c}` and the load cursor (`p` or `y`) is an acyclic 1-hop or 2-hop function of `(x, c)`, `(M, x)` remain inside `B ∪ {cS}` and the cursor stays permanently inside a finite `O_P(1)` image palette — **across ALL 16 op pairs!**
2. **Master Decoupled-Register Omniscient-Oracle Theorems (`l1s1a2_decoupled_y_dead_pred_run`, `l1s1a2_decoupled_p_dead_pred_run`):**
   - When `aL ∈ {p, x}`, `vS ≠ y`, and `fnP` does not read `y`, register `y` **never enters `(M, p, x)`** — even when `aS = y` and `fnY` is completely arbitrary! Hence any predicate `P` preserved by `fnP` and `vS` holds on `(M, p, x)` forever, 100% independent of `opY` and `sy` (and symmetrically for `p`-dead).
3. **Four Concrete Decoupled Instantiations (`+9,912` binary-ISA CLOSED across both symmetries):**
   - `l1s1a2_decoupled_y_dead_cmp_palette` (`420 + 420 = 840` CLOSED): `O_P(1)` palette `B ∪ {0, 1, cS}`
   - Decoupled `bitwise` `bitEq j k` lockout (`1,632 + 1,632 = 3,264` CLOSED)
   - `l1s1a2_decoupled_y_dead_shr_orbit` / `shl_orbit` (`1,800 + 1,800 = 3,600` CLOSED): `O_P(\log N)` orbits for all three of `shr`, `shl`, and `rot`
   - `l1s1a2_decoupled_y_dead_arith_mod8` (`1,104 + 1,104 = 2,208` CLOSED): literal-free mod-8 lockout even when the dead register runs an arbitrary odd counter!
4. **Exhaustive Formal Classification (`l1s1a2V3_all_classified`, `l1s1a2V3_exact_counts`):**
   - `0` uncovered out of `230,400` binary-ISA configurations; `181,584` closed + `10,368` superlinear/quadratic = **`191,952 / 230,400` (`83.31%`)**, leaving only `36,528` adaptive + `1,920` non-local open (`38,448` total).

## Artifacts
- Lean proof: `lean/L1S1A2DecoupledAndAcyclicClosure.lean`
- Audit: `audits/l1s1a2_decoupled_and_acyclic_audit.py`
