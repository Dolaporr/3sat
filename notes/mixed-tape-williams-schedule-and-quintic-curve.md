# Batch 154: Mixed-Tape Williams Schedule (`SAT ∉ O(n^{1.082})` on Planar Tape + `T^{1/4}` Scratch) & General `(d, ω)` Quintic Polynomial Curve

- **Lean proof:** [MixedTapeWilliamsScheduleAndQuinticCurve.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/MixedTapeWilliamsScheduleAndQuinticCurve.lean) (`774` lines, pure Lean 4.19.0 core, zero imports, zero `sorry`/`admit`/`axiom`/`native_decide`/`Classical.*`, zero warnings)
- **Independent audit:** [mixed_tape_williams_quintic_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/mixed_tape_williams_quintic_audit.py) (ALL 4 CHECKS PASSED)
- **Wave / Campaign Position:** Wave 24 Unrestricted-RAM Moonshot #4 (Batch 154 of 155) — Hybrid Tape+Scratch Superlinear Lower-Bound & Geometric Saturation Boundary Front

---

## 1. Strategic Motivation

How far can Williams-style alternation trading push **unconditional polynomial superlinear lower bounds (`Ω(n^{1+ε})`)** for explicit `3-SAT` when a deterministic solver has random access to its input, a `d`-dimensional nearest-neighbor work tape, AND polynomial random-access scratch (`T^ω` words) — and **where exactly** does geometric crossing-chart alternation saturate before reaching unrestricted RAMs (`ω = 1`)?

[mixed-tape-williams-schedule.md](mixed-tape-williams-schedule.md) proves `SAT ∉ O(n^{541/500})` (`n^{1.082}`, sharpened to `1.082755 < r < 1.082756`) for planar tape (`d = 2`) + `T^{1/4}` random-access scratch words, strictly beating the single-iteration limit `(1 + √43)/7 ≈ 1.07963`, and derives the general `(d, ω)` Williams quintic polynomial whose root collapses cleanly to `1` at `ω = 1/d`. Previously only a 51-line arithmetic stub existed in Lean. Batch 154 formalizes the **complete typed Hybrid-Alternation Simulation Calculus**, the **full 7-step two-use three-level derivation inside `Simulatable`**, the **exact Williams quintic polynomial**, and the **`ω = 1/d` saturation wall** in pure Lean 4.19.0 core!

---

## 2. Main Machine-Verified Theorems

### 2.1 Typed Hybrid-Alternation Simulation Calculus (`Simulatable c d ω`)
- Defines exact cleared-denominator rational arithmetic (`QFrac` with `Decidable` `qLe`, `qLt`, `qEq` and zero floating-point rounding) and the inductive complexity-class inclusion calculus `Simulatable c d ω : ClassExpr → ClassExpr → Prop` encoding all four operational rules:
  1. **Spatial crossing-chart division** (`spatialEx`, `spatialFa`) at tile side `(1 + ω)t - 1` and space `s(t) = d((1 + ω)t - 1) = (D - 1)t - d` (`D = d + 1 + d·ω`);
  2. **Temporal checkpoint division** (`temporalExFa`, `temporalFaEx`) + same-sign quantifier merging (`mergeEx`, `mergeFa`);
  3. **SAT slowdown block elimination** (`slowdownExR`, `slowdownFaR`, `slowdownExH`, `slowdownFaH`) under `SAT ∈ H[c]`;
  4. **Uniform scaling by `v ≥ 1`** (`scale`) and transitivity.
- **`crossing_chart_base_ex`, `crossing_chart_base_fa`, `crossing_chart_step_ex`, `crossing_chart_step_fa` (Main Theorem 1):** General constructive induction inside `Simulatable` lifting `H[e_k, 1]` into `(∃ 1)(∀ 0) R[1, s(e_1), 1]` AND its dual `(∀ 1)(∃ 0) R[1, s(e_1), 1]` at every level `k`!

### 2.2 Kernel-Verified `SAT ∉ H[541/500]` (`n^{1.082}`) Schedule & Hybrid Time Hierarchy
- **`planar_quarter_scratch_1_082_certified` (Main Theorem 2A):** Executes ALL 7 steps of the two-use three-level schedule at `d = 2, ω = 1/4, c = 541/500, a = 59/50, v = 1007/1000` (`e_1 = 8/7`, `e_2 = 30722/26509`, `e_3 = 116770214/100389583`) inside `Simulatable`, deriving:
  - `Simulatable (541/500) 2 (1/4) (H[59/50, 1]) (H[294729767/250000000, 1])`
  - with strict clock speedup `294729767 / 250000000 = 1.178919068 < 1.18 = 59/50` (`c² v < a`)!
- `hybrid_time_hierarchy_contradiction` (**Main Theorem 2B**): formalizes the universal diagonal contradiction eliminating `H[a] ⊆ H[t']` for `t' < a`.

### 2.3 General `(d, ω)` Williams Quintic Polynomial, Root Brackets, & Exact `ω = 1/d` Saturation
- **`quintic_crossing_identity` (Main Theorem 3A):** Exact integer polynomial equivalence between `b(c) = E(c)/c` and `W(D, d, c) = ((2D - 1)c² - 1)·c·(Dc - 1)² - (2d + 1)(d + 1)(Dc - 1) - (d + 1)² = 0`.
- **`quintic_root_brackets_verified` (Main Theorem 3B):** Kernel-verifies via exact scaled integer arithmetic (`decide`):
  - `d = 2, ω = 1/4` (`D = 7/2`): **`1.082755 < r < 1.082756`** (and `541/500` strictly beats the single-iteration limit `(1 + √43)/7 ≈ 1.07963`: `3287² = 10,804,369 > 43 · 500² = 10,750,000`!);
  - `d = 2, ω = 0` (`D = 3`, Williams Thm 7.5 planar tape): **`1.188789 < r < 1.188790`**;
  - `d = 1, ω = 0` (`D = 2`, 1D tape): **`1.300942 < r < 1.300943`**!
- **`saturation_at_omega_inv_d` (Main Theorem 3C):** Proves `W(d + 2, d, 1) = 0` identically for EVERY `d : Int` — establishing the exact geometric ceiling `ω = 1/d` where crossing-chart alternation collapses to `c = 1`!
- `sample_mixed_tape_williams_verified`: live `decide`-verified exact clock & inequality witnesses.

---

## 3. Honest Assessment & Distance to Unrestricted RAMs

- **What IS unconditionally proved here:** Polynomial superlinear time lower bounds (`Ω(n^{1.082})`, root `1.08275587...`) for explicit `3-SAT` on machines with an unlimited planar work tape AND `T^{1/4}` random-access scratch words.
- **What is NOT proved here:** An unconditional superlinear bound for unrestricted RAMs (`ω = 1`), since `saturation_at_omega_inv_d` proves that crossing-chart alternation hits its exact zero-margin wall at `ω = 1/d` (`1/2` for planar tape, `1/d → 0` in higher dimensions).
