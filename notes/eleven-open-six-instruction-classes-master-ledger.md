# Master Ledger: The 11 Remaining `OPEN` Six-Instruction Control Classes & Superlinear Lower-Bound Barriers

**Date:** 30 November 2026  
**Lean proof:** [`lean/ElevenOpenClassesLedger.lean`](../lean/ElevenOpenClassesLedger.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/eleven_open_classes_ledger_audit.py`](../audits/eleven_open_classes_ledger_audit.py) (all 3 checks passed, cross-checked against [`audits/six_slot_control_classes.tsv`](../audits/six_slot_control_classes.tsv) and all 20 Lean/audit/note triplets)

---

## 1. Global Six-Slot Control-Map Status (`1,008 / 0 / 11`)

In [`audits/six_slot_control_classes.tsv`](../audits/six_slot_control_classes.tsv) (`1,069` total rows), the baseline map had **`14` `OPEN` classes (`114,480` labeled graphs)** (`1,005 / 0 / 14` active classes). Three of those `14` classes (`2,880` labeled graphs) are now **formally closed**:

| Closed Class | Labeled | Fine | Scope | Lean Proof | Note |
| :--- | :---: | :---: | :--- | :--- | :--- |
| `L2S0A2B2 C:AALL` | `1,440` | `14` | $1 \le D < 2$ | [`ReadOnlyTwoLoadTwoAluExclusion.lean`](../lean/ReadOnlyTwoLoadTwoAluExclusion.lean) | [`excluding-read-only-two-load-two-alu-classes.md`](excluding-read-only-two-load-two-alu-classes.md) |
| `L2S0A2B2 C:ALAL` | `720` | `8` | $1 \le D < 2$ | [`ReadOnlyTwoLoadTwoAluExclusion.lean`](../lean/ReadOnlyTwoLoadTwoAluExclusion.lean) | [`excluding-read-only-two-load-two-alu-classes.md`](excluding-read-only-two-load-two-alu-classes.md) |
| `L1S2A1B2 C:ASSL` | `720` | `14` | $D \ge 1$ | [`OneLoadTwoStoreAsslExclusion.lean`](../lean/OneLoadTwoStoreAsslExclusion.lean) | [`excluding-one-load-two-store-assl-class.md`](excluding-one-load-two-store-assl-class.md) |
| **Total Newly Closed (3 classes)** | **`2,880`** | **`36`** | — | `ledger_closed_three_labeled_eq` | — |

This advances the active six-instruction control map from `1,005 / 0 / 14` to **`1,008 / 0 / 11`**, leaving **exact `11` remaining `OPEN` classes (`111,600` labeled graphs, `1,160` fine classes)** grouped into **6 structural families** — **every single one** now under formal Lean 4 structural classification and audited lower-bound/barrier analysis.

---

## 2. Master Per-Family Ledger (All 11 Remaining `OPEN` Classes)

| Family & Classes | Labeled (`Fine`) | Audited Config Space | Closed ($D \ge 1$ or $1 \le D < 2$) | Superlinear / Quadratic Bound | Residual Open | Lean Proofs & Key Remaining Barrier |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **1. `L1S0A3B2 C:AAAL`** | `2,160` (`14`) | `1,555` public + `6,174` shapes | `1,555` (`100%`) + `5,682` (`92.0%`) | `36` Shape-2 `orc` (neg-$c$ quad / pos-$c$ zero-return) | `456` (`270` S1 + `180` S3 + `6` neg-$c$ `xorc`) | [`AaalPublicOrbitsAndCore.lean`](../lean/AaalPublicOrbitsAndCore.lean), [`AaalThreeShapesAnalysis.lean`](../lean/AaalThreeShapesAnalysis.lean), [`AaalResidualClosure.lean`](../lean/AaalResidualClosure.lean) — Standard-map Shape 1 (`G = rsub` 2-step cancel proved) & Shape 3 triangular drift |
| **2. `L1S2A1B2 {C:ALSS, C:ASLS}`** | `1,440` (`28`) | `17,496` (`8,748 × 2`) | **`17,448` (`99.73%`)** | `0` | **`48` (`0.27%`)** | [`OneLoadTwoStoreAlssAslsAnalysis.lean`](../lean/OneLoadTwoStoreAlssAslsAnalysis.lean), [`LangtonsAntCoreAnalysis.lean`](../lean/LangtonsAntCoreAnalysis.lean) — `24` unary shift-with-$p$ + `24` Langton's Ant `p ± x` with odd literal `c` |
| **3. `L2S1A1B2 {C:ASLL, C:ALSL, C:ALLS}`** | `2,160` (`42`) | `49,152` (`16,384 × 3`) | **`49,049` (`99.79%`)** | `0` (`\|D_P\| \le E_0 5^P` / `\|dirty\| \le \|H\|`) | **`103` (`0.21%`)** | [`TwoLoadOneStoreAsllReduction.lean`](../lean/TwoLoadOneStoreAsllReduction.lean), [`TwoLoadOneStoreAllsAlslAnalysis.lean`](../lean/TwoLoadOneStoreAllsAlslAnalysis.lean), [`AsllDelayedTwoHopSuperlinear.lean`](../lean/AsllDelayedTwoHopSuperlinear.lean) — `\|d\| \ge 3` delayed two-hop scan (`\Omega(N^D \log N)` machinery) & `revlink_x2` |
| **4. `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}`** | `2,160` (`42`) | `14,400` | `5,168` (`35.89%`; all `1,176` copiers killed) | **`564`** (`384` local + `180` non-local $\Omega_{d,P}(N^{D+1}/\log^2 N)$) | `8,668` (`204` non-local + `8,464` adaptive) | [`OneLoadOneStoreTwoAluAnalysis.lean`](../lean/OneLoadOneStoreTwoAluAnalysis.lean), [`NonLocalAccumStoreLowerBound.lean`](../lean/NonLocalAccumStoreLowerBound.lean) — `M[x] ← y` forward chaining, `y ← y+x; M[y] ← p` linear workspace, adaptive writable cursors |
| **5. `L1S0A2B3 G{LAA}`** | `51,840` (`347`) | `216` coarse / `1,600` fine 3-reg | `172/216` coarse; **`1,218/1,600` (`76.12%`)** omniscient-oracle | `240` quad + `18` branch-steered $\Omega(N^{(D+1)/2}/\log N)$ ($D > 1$) | `124` (`7.75%`) fine adaptive | [`BicyclicReadOnlyGlaaAnalysis.lean`](../lean/BicyclicReadOnlyGlaaAnalysis.lean), [`BicyclicGlaaAdaptiveCore.lean`](../lean/BicyclicGlaaAdaptiveCore.lean), [`BranchSteeredAdaptiveLowerBound.lean`](../lean/BranchSteeredAdaptiveLowerBound.lean) — general 3-register adaptive bicyclic cursors (and $D = 1$ `y = L/2` tightness) |
| **6. `L1S1A1B3 G{LSA}`** | `51,840` (`687`) | `26,244` | `20,484` (`78.05%`) | `864` stuttered local/scratch quad (+ all unshifted cond. crossed scans) | `4,896` (`216` cond. crossed-scan slice + `4,680` adaptive) | [`BicyclicWritableGlsaAnalysis.lean`](../lean/BicyclicWritableGlsaAnalysis.lean), [`ConditionalCrossedScanAnalysis.lean`](../lean/ConditionalCrossedScanAnalysis.lean) — cursor-dependent shifted crossed-scan guards & adaptive bicyclic writable machines |
| **Grand Total (`11` `OPEN` classes)** | **`111,600`** (`1,160`) | **`115,066` primary** (`+ 1,555` public = `116,621`) | **`99,049`** (`86.08%`) | **`1,722`** (`1.50%`) | **`14,295`** (`12.42%`) | `ledger_grand_tuple_totals`: **`87.58%` (`100,771 / 115,066`) formally closed or superlinear-bounded** |

---

## 3. Unrestricted-Program-Size RAM Tradeoffs (Batches 3 & 6)

Beyond the six-instruction map, two Lean-verified theorems apply to **arbitrary-size** deterministic RAMs (unrestricted instruction count $s$ and arbitrary adaptive branching):

1. **Multi-Accumulator Public Scans ([`lean/MultiAccumulatorPublicScan.lean`](../lean/MultiAccumulatorPublicScan.lean), [`notes/multi-accumulator-public-scans-and-eleven-open-barriers.md`](multi-accumulator-public-scans-and-eleven-open-barriers.md)):**  
   Every read-only RAM with $r$ accumulator registers and a public stride-$d$ cursor requires $T(N) = \Omega_{d,P}(N^{D+1}/(r \log^2 N))$ time (strictly quadratic $\Omega_P(N^2/\log^2 N)$ at $D = 1$ for constant $r$).
2. **Unrestricted-Size Crossing-Number, Locality-Gap, and FLMV Workspace Tradeoffs ([`lean/UnrestrictedRamCrossingTradeoff.lean`](../lean/UnrestrictedRamCrossingTradeoff.lean), [`notes/crossing-number-and-bounded-write-tradeoffs-for-unrestricted-ram.md`](crossing-number-and-bounded-write-tradeoffs-for-unrestricted-ram.md)):**  
   - Crossing $\times$ bounded-write lower bound: $k - B_0 \le (C + 1)((r + 2b)w + c_0)$ (`crossing_bounded_write_lower_bound`, `crossing_total_dirty_lower_bound`).
   - Locality-gap time bound: $(k - B_0)\Delta \le (T + \Delta)((r + 2b)w + c_0)$ (`crossing_gap_time_lower_bound`).
   - Exact rational FLMV Corollary 5.8 workspace-blowup curve (`flmv_workspace_blowup_curve`, plastic-constant threshold $c^* \in (1.521, 1.522)$ via `flmv_plastic_constant_bracket`).

---

## 4. Honest Scope Boundary vs. Unrestricted 3-SAT

Across all 20 batches (`20` pure Lean 4.19.0 files with **zero `sorry`**, **zero `admit`**, **zero warnings**, and **zero axioms**, plus `20` passing Python audits), **none** of these results claim an unconditional superlinear deterministic RAM lower bound for unrestricted 3-SAT. The exact obstructions separating the remaining open slices from unrestricted 3-SAT are explicitly documented:
- **Zip-comparison / $O(1)$-gap crossings** ($C = 2k - 1, \Delta = O(1)$) and **linear dirty workspace** ($S = \Theta(N)$, e.g. `y ← y + x; M[y] ← p`) defeat pure crossing-number / bounded-dirty communication bounds.
- **Unrestricted-size adaptive read/write Turing-complete dynamics** remain open in the residual six-instruction slices (`48` `L1S2A1B2` Langton's Ant / unary shift-with-$p$ tuples, `103` `L2S1A1B2` multi-lap delayed two-hop & `revlink_x2` tuples, `456` `C:AAAL` Shape 1/3 nonlinear maps, `8,668` `L1S1A2B2` forward-chaining / adaptive writable tuples, `124` `G{LAA}` adaptive 3-register configs, and `4,896` `G{LSA}` cursor-guarded / adaptive bicyclic writable configs).
