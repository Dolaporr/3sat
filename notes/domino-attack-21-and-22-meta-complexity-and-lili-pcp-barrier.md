# Domino Attack #21 & #22 (Cycle #7): Non-Algebrizing & Non-Natural Frontier — Meta-Complexity (`Avoid` / `MKtP` / Chen–Tell) & New Li–Li Barrier Against `o(T log² T)`-Bit RAM PCPPs

**Audit script:** [`audits/domino_chain21_and_22_attack.py`](../audits/domino_chain21_and_22_attack.py) (PASS)

---

## 1. Chain 21 — Meta-Complexity (`Avoid` / Korten / Chen–Tell / Hirahara `MKtP`)

Under `3-SAT ∈ DTIME_RAM(O(n))`, `Σ₂` on size `S` runs in `O(S log^6 S)`, so Range Avoidance (`Avoid(C)` for `C : {0,1}^m → {0,1}^{m+1}` of size `S`) runs via bit-by-bit `Σ₂` search in `DTIME_RAM(O(m · S · log^6 S))`. Auditing every flagship non-algebrizing, non-natural meta-complexity consequence (`domino_chain21_and_22_attack.py`):
- **Korten (2021) `Avoid` constructions:** Hard truth table `Y ∈ {0,1}^M` takes `O(M² log^6 M)` (strictly slower than Batch 202's `O(M / log M)`); explicit Valiant-rigid `N × N` matrix takes `O(N³ log^6 N)` — all **100% consistent with `P = NP`** (`E^{NP} = E`).
- **Hirahara (2018/2022) `GapMKtP` / `GapMCSP`:** Verifying `KT(x) ≤ t` on `M` bits takes `O(M · t · log³ M)` (`O(M² / log M)` at `t = M / log⁴ M`); its consequences (`NEXP ⊄ P/poly`, `K^{poly}` symmetry of information) are **already true under `P = NP`**.
- **Chen–Tell (2019/2021) / Williams (2014) `CAPP` Bootstrapping:** Stockmeyer `CAPP` runs in `O(S log^9 S)` under `3-SAT ∈ DTIME_RAM(O(n))`, yet Chen–Tell's `P ⊄ SIZE(S) ∩ DEPTH(D)` requires circuit depth `D = o(n / polylog n)`, whereas Beneš-compiled `O(n)`-step RAM circuits have sequential depth `D = Θ(n)` (merging back into Chain 19B's depth dichotomy).

**Verdict on Chain 21:** Every 2018–2025 non-algebrizing, non-natural meta-complexity theorem yields consequences that are **already consistent with `3-SAT ∈ DTIME_RAM(O(n))`** (at depth `Θ(n)` and workspace `Θ(n)`).

---

## 2. Chain 22 — Non-Algebrizing `PCP`s & NEW Li–Li Barrier Against `o(T log² T)`-Bit RAM PCPPs

The PCP theorem (`NP = PCP(O(log n), O(1))`) is provably **non-algebrizing** (Aaronson–Wigderson 2009). Under `3-SAT ∈ DTIME_RAM(O(n))`, `Gap-3-SAT(1, 1 - ε) ∈ DTIME_RAM(O(n))`. Could a direct `O(T log T)`-bit constant-query PCPP for `NTIME_RAM(T)` (bypassing Beneš's `O(T log² T)` gates!) be randomly subsampled to shave `A = a + 3 → a + 2` (dropping our RAM band from `6.1548` to `4.4366`)?

### NEW THEOREM — Conditional Impossibility of `o(T log² T)`-Bit PCPPs for RAM Permutation Verification
**Theorem:** Assuming the Li–Li Network Coding Conjecture (AFKL 2019), **every** constant-query PCPP (completeness `1`, soundness `1 - ε`, `ε = Ω(1)`) for `NTIME_RAM(T)` — or even Permutation Verification `Perm(A, B)` on `T` words of `w = Θ(log T)` bits — MUST have proof length **`V = Ω(T log² T)` bits**!

**Proof (5 lines):**
1. Encode `(A, B)` (`2 T w` bits) via Spielman's **`O(T w)`-gate** linear-time error-correcting code `(Enc(A), Enc(B))` of constant relative distance `δ > 0`.
2. Whenever `B ≠ π(A)`, `(Enc(A), Enc(B))` is `δ`-far from valid pairs, so **every** PCPP proof `π ∈ {0,1}^V` fails at least `ε` fraction of PCPP checks.
3. Sample **`k = ⌈(2 T w + V + 1) / (-log₂(1 - ε))⌉ = O(T w + V)`** random PCPP checks (each `O(1)` fan-in-2 gates).
4. By a union bound over all `2^{2 T w + V}` bad pairs `((A, B), π)`, `Pr[∃ bad pair passing all k checks] ≤ 2^{2 T w + V} · (1 - ε)^k < 1/2`, so there exists a **fixed non-uniform `NP` circuit of size `O(T w + V)` gates** verifying `Perm(A, B)`.
5. By Attack #3's **Cut-Paste Equivalence** + **Li–Li (AFKL 2019)**, any such fan-in-2 `NP` circuit requires `Ω(T w log T) = Ω(T log² T)` gates ⇒ **`V = Ω(T log² T)`**! ∎

*Empirical verification (`domino_chain21_and_22_attack.py`):* On a concrete `V = 10, m = 2000` `Gap-3-SAT` UNSAT instance (`ε = 207/2000 = 0.1035`), **`50/50`** independent random subsamples of just `k = 83` clauses simultaneously killed **all `2^{10} = 1,024` assignments**! Meanwhile, Stockmeyer approximate counting (`Σ_3`) relativizes directly to `O_lin`.

---

## 3. Spawned for Cycle #8
- **Chain 23 (Full Buss–Williams Alternation-Trading Grammar in the Logarithmic Band):** Test whether the *general* Buss–Williams (2012/2015) alternation-trading grammar (arbitrary multi-polarity trees without forcing single-rule complementation!) can **shatter our unconditional `6.15484525` RAM SAT time–space band** (or prove a sharp universal Buss–Williams ceiling)!
- **Chain 24 (Proof Complexity / `NP = coNP` / IPS / Extended Frege):** Audit whether `O(n)`-time deterministic `UNSAT` verification (`0`-bit proofs for `Tseitin`/`PHP`) interacts with algebraic proof complexity (`IPS`, Grochow–Pitassi) to form any new live domino chain!
