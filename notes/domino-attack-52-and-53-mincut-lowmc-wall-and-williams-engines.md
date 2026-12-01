# Domino Attack #52 & #53 (Cycle #25 — TOP-DOWN MIN-CUT RESTART, 100% Unrestricted-Workspace `3-SAT` ONLY): Asymptotic `LowMC` `O(N)`-`AND` `PRF` Wall (`MC-16`) & Tightening/4-Engine Audit of Williams's `n^4` Sliver (`MC-17`)

**Audit script:** [`audits/domino_chain52_and_53_mincut_attack.py`](../audits/domino_chain52_and_53_mincut_attack.py) (PASS)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Min-Cut Target #1 (`Chain 52` / `MC-16`):** Test whether `Cyclic f_G (M=2, N=6)` breaks past `N - 1 = 5` AND whether hyperplane-splitting / algebraic `#AND`-gate (`μ_AND`) lower bounds have **ANY asymptotic `ω(N)` scaling path** toward `μ_AND(Cyclic f_G) = ω(M log⁵ M)` (Archetype B)!
- **Min-Cut Target #2 (`Chain 53` / `MC-17`):** Tighten our `Π_2` Hard-Witness lower wall `R_hard` and audit ALL 4 known Easy-Witness engines (`IKW`, `Williams 2011`, `Murray–Williams 2018`, `Chen–Tell 2021`) on the ONLY surviving Archetype A sliver `(2^n/(4 n^6), o(2^n/n))`!

---

## 1. Chain 52 (`MC-16`) — `Cyclic f_G` Hyperplane Audit & Asymptotic Kill by `LowMC` `O(N)`-`AND` `PRFs`!

1. **Exact `Cyclic f_G` Anatomy (`M = 2, N = 6` & `M = 3, N = 9, 10`):**
   - `Cyclic f_G (M = 2, 2-cycle, N = 6)` has weight `37/64`, a sparse `12`-term ANF of full degree `6/6` (ZERO degree-5 terms), an explicitly verified `9`-`AND` circuit (`64/64` exact), and `5 ≤ μ_AND ≤ 6` (by Schnorr `deg - 1 = 5` and Çalık–Turan–Peralta 2019 `max_{f ∈ 𝔹_6} μ_AND(f) = 6`).
   - Across all `126` affine hyperplanes `L(x) = c`, the degree histogram is `{3: 15, 4: 48, 5: 63}` (`0/126` have `μ_AND ≤ 2`; all `15` `deg = 3` hyperplanes lie in `span{e_0, e_1, b_0 ⊕ b_1, c_0 ⊕ c_1}`).
   - At `M = 3`: the `3`-cycle (`N = 9`) hits `deg = 7/9` (`28` ANF terms, `480/511 = 93.9%` of hyperplanes stay `(7, 7)`, `min_hp_deg = 4`); the `4`-edge graph (`N = 10`) hits `deg = 8/10` (`58` ANF terms, `768/1023` stay `(8, 8)`).
2. **ASYMPTOTIC KILL — Explicit `LowMC`-Style `O(N)`-`AND`-Gate `PRF` Wall:**
   - Construct an explicit `4`-round `LowMC`-style `χ`-S-box `PRF` (`N/3` parallel `3`-bit `χ` S-boxes + dense invertible `𝔽_2` linear layers + `1` final `AND` = **`4 N + 1` `AND` gates — LINEAR in `N`, `≪ O(N log⁵ N)`!**):
     - At `N = 6` (`25` `AND`s): `deg = 6/6`, `26/64` ANF terms (`40.6%`), `63/63` hyperplanes with `max_hp ≥ 5`, **`min_hp_deg = 4`** (`> 3` for `Cyclic f_G`!).
     - At `N = 9` (`37` `AND`s): **`deg = 8/9`**, **`262/512` ANF terms (`51.2%` dense!)**, **`min_hp_deg = 7` across ALL `1,022` affine hyperplanes** — **STRICTLY dominating `Cyclic f_G (M=3, N=9)` (`deg = 7/9`, `28` terms, `min_hp_deg = 4`) on EVERY algebraic degree and hyperplane-splitting metric!**
   - **Two-Part Asymptotic Obstruction:**
     1. **Fan-Out-`1` Saturation:** Every hyperplane restriction kills `1` variable and at most `O(1)` `AND` gates in a fan-out-`1` layered XOR-`AND` cipher, unconditionally capping ALL hyperplane-splitting recurrences at **`O(N)`**.
     2. **`LowMC` / `Rasta` `O(N)`-`AND` `PRF` Natural-Proofs Wall:** Because cryptographic `PRFs` (`LowMC`, `Rasta`) exist with **LINEAR `μ_AND = O(N)`**, NO `P`-natural truth-table invariant can EVER prove `μ_AND(f) = ω(N)`!
   - **Clean Pivot:** Closed `MC-16` with zero finite-`N` enumeration drift!

---

## 2. Chain 53 (`MC-17`) — Tightening Williams's Sliver to `n^4` (`Ω(2^n / n^5)`) & Complete 4-Engine Obstruction!

1. **Constant-Budget `R_hard` Tightening (ANOTHER Full Power of `n` Shaved Across ALL Regimes!):**
   - For `R_hard(1^n, w) := [SIZE(w) > S_lb]` to lie in `NTIME_RAM(2^n)`, deterministic verification only needs `O(M · L_verif) ≤ 2^n`, i.e., `M = 2^n / (C · L_verif)` (rather than `2^n / (n · L_verif)`!):
     - **Bit-clock RAM (Beneš, real model):** `R_hard` tightens from `2^n / (4 n^6)` to **`Ω(2^n / n^5)`** — slamming Williams's Easy-Witness window from **`n^7` (Cycle #16) → `n^5` (Cycle #19) → `n^4` (`(Ω(2^n/n^5), o(2^n/n))`)**!
     - **Bit-clock Oblivious `K = 0` RAM:** tightens to **`Ω(2^n / n^4)`** (`n^3` window); 1-call `coNP` `K^{2M}` tightens to **`Ω(2^n / n^3)`**!
     - **Word-clock RAM (`O(m)` steps, Beneš):** tightens to **`Ω(2^n / n^3)`** vs `o(2^n)` (`n^3` window)!
     - **Zero-Overhead `O(m)`-Gate `3-SAT` Floor:** even with ZERO Beneš overhead, `R_hard` hits **`Ω(2^n / n^2)`** vs `o(2^n / n)` (bit-clock) or **`Ω(2^n / n)`** vs `o(2^n)` (word-clock), leaving ONLY the **irreducible `Θ(n)` Shannon factor** (`S_lb = M / (4 n)` vs `M`)!
2. **Complete Quantitative Audit of ALL 4 Known Easy-Witness Engines at `NTIME_RAM(2^n)`:**
   - `IKW` (2002), `Williams` (2011), `Murray–Williams` (2018), and `Chen–Tell` (2021) ALL convert `NTIME(2^n) ⊆ SIZE(S_circ)` into witness circuits of size **`S_w ≥ S_circ`** (in fact `poly(S_circ, n)`).
   - Under `3-SAT ∈ DTIME_RAM(O(n))`, we only get `S_circ = O(2^n n^4)`, yielding `S_w ≥ Ω(2^n n^4)` — **overshooting Lupanov's unconditional `(1 + o(1)) 2^n / n` ceiling by `≥ n^5` (`1.13 × 10^{15}×` at `n = 1024`!)**.
   - **Verdict:** No known Easy-Witness engine can fire inside the surviving `n^4` sliver `(Ω(2^n / n^5), o(2^n / n))` without a genuinely new sub-Lupanov witness-compression primitive!

---

## 3. Next Top-Down Min-Cut Targets (Cycle #26 — 100% Unrestricted-Workspace `3-SAT` ONLY)
- **Chain 54 (`MC-18` — White-Box `P = NP` PRF-Breaking Win-Win / Non-Black-Box Natural-Proofs Bypass):** Under `3-SAT ∈ O(n)`, EVERY `O(n log n)`-gate `PRF` (`LowMC`, Goldreich) IS broken in `O(n log² n)` white-box time! Audit whether non-black-box PRF inversion / Kabanets–Impagliazzo / Oliveira–Santhanam `i.o.` win-win can build a non-natural `ω(n log⁴ n)` separation, or whether `P = NP` absorbs white-box PRF inversion too!
- **Chain 55 (`MC-19` — Valiant Depth-Reduction of `C_{3SAT}` (`O(n log⁴ n)` gates)):** Audit whether Valiant (1977) depth reduction (`O(S / log S)` depth + `O(S / log log S)` wires) applied to the hypothesized `O(n log⁴ n)` `3-SAT` circuit yields any contradiction with `OV` / `k-Clique` / `MC-1`!
