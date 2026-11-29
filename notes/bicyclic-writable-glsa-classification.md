# Structural classification of bicyclic writable `L1S1A1B3 G{LSA}`: bounded-palette conditional closure and stuttered local-store $\Omega_P(N^{D+1}/\log^2 N)$ bounds

The bicyclic writable class `L1S1A1B3 G{LSA}` (`51,840` labeled graphs) is the **11th and final** remaining `OPEN` class in the six-instruction control map (`1,008/0/11`), completing formal Lean 4 structural coverage of all `11` remaining `OPEN` classes (`111,600` labeled graphs total).

---

## 1. Key reductions and exhaustive `26,244`-configuration map

In [BicyclicWritableGlsaAnalysis.lean](../lean/BicyclicWritableGlsaAnalysis.lean):
1. **Unique internal binary fork (`glsa_at_most_one_internal_fork`):** With `3` binary branches and at least `2` exits to `YES`/`NO`, every genuinely bicyclic `G{LSA}` graph has at most **one** internal binary fork `B_fork` generating two simple cycles $(C_0, C_1)$.
2. **All-speed closure of arbitrary guarded bounded-palette stores (`bounded_palette_store_closure`):** Even when `B_fork` conditionally guards `L` or `S`, whenever `a_S ∈ {x, c}` and `v_S ∈ {x, c}`, induction over arbitrary branch traces proves that every memory value and `x_t` stays inside $B = H \cup \{0, c\}$ ($|B| = O_P(1)$) and **zero** addresses outside $B$ are ever modified. Hence dirty memory has at most $|B|^{|B|} = O_P(1)$ states (and zero hidden registers besides `(p, x)`), excluding all **`4,608`** non-degenerate guarded bounded-palette configurations at **every** speed ($D \ge 1$) via bounded-alphabet table-indexing!
3. **Unconditional $\Omega_{d,P}(N^{D+1}/\log^2 N)$ time lower bound for stuttered local/fixed-scratch bicyclic scans (`stuttered_local_switches_eq_compressed`, `stuttered_local_store_time_lower_bound`):** For every shared or guarded public stride `p ← p + d` ($d$ odd) with local store `M[p] ← v_S` or fixed scratch `M[c] ← v_S`, stuttering creates zero extra ownership switches and zero non-local dirty cells cross the two-party cut, forcing $T(N) = \Omega_{d,P}(N^{D+1}/\log^2 N)$ (quadratic $\Omega_P(N^2/\log^2 N)$ at $D = 1$).

`glsa_all_classified` exhaustively partitions all $27 \times 27 \times 4 \times 9 = 26{,}244$ distinct-register `(mL, mS, mA, aL, aS, vS, op, u, v)` configurations (`0` uncovered):

| Classification rule | Configurations | Status / lower bound |
| --- | ---: | --- |
| `unicyclicCollapse5Slot` + `constLoadAddr` + `constOrCmpAlu` + `boundedPaletteStoreClosed` | 20,484 (`78.05%`) | **Closed at EVERY speed ($D \ge 1$)** |
| `stutteredLocalOrScratchQuad` (shared/guarded `p ← p + d`, `a_S ∈ {p, c}`) | 864 (`3.29%`) | **$\Omega_{d,P}(N^{D+1}/\log^2 N)$ time (quadratic at $D = 1$)** |
| `openConditionalCrossedScan` (public `p ← p + d`, guarded `M[x] ← p`) | 216 (`0.82%`) | **Barrier A:** conditional crossed scan (`if x == w_+: M[x] ← p`) |
| `openAdaptiveBicyclicStore` (adaptive cursor + `p`/odd store) | 4,680 (`17.83%`) | **Barrier B:** adaptive bicyclic writable cursor |

---

## 2. Verification and standard tests

- **Lean 4.19.0:** [BicyclicWritableGlsaAnalysis.lean](../lean/BicyclicWritableGlsaAnalysis.lean) compiles with exit `0`, zero `sorry`s, zero warnings, and zero axioms (`glsa_at_most_one_internal_fork`, `bounded_palette_store_closure`, `countAdvances_le_length`, `stuttered_local_switches_eq_compressed`, `stuttered_local_store_time_lower_bound`, `glsa_all_classified`).
- **Audit:** [bicyclic_writable_glsa_audit.py](../audits/bicyclic_writable_glsa_audit.py) passes all 3 checks.
- **Standard tests:** Explicitly scoped to `L1S1A1B3 G{LSA}`; leaves Barriers A and B explicitly open (six-instruction map remains at `1,008/0/11`).
