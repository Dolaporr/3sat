# Domino Attack #61 & #62 (Cycle #30 — TOP-DOWN MIN-CUT RESTART, 60-Chain Blind-Spot Attack, 100% Unrestricted-Workspace `3-SAT` ONLY): Candidate Archetype C (`MC-25`) & Non-Easy-Witness Williams Engines (`MC-26`)

**Audit script:** [`audits/domino_chain61_and_62_blindspot_attack.py`](../audits/domino_chain61_and_62_blindspot_attack.py) (PASS)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Blind-Spot Target #1 (`Chain 61` / `MC-25` — Candidate Archetype C):** Test whether ANY **uniform-only** mechanism outside Archetypes A & B (downward/random self-reducibility + `Allender–Koucký`, Descriptive Complexity `Fagin` `ESO` / `CFI`, or Rossman average-case `k`-Clique on Erdős–Rényi `G(n, p)`) separates `3-SAT` from uniform `DTIME_RAM(O(n))` without proving nonuniform `SIZE(O(n log⁴ n))` lower bounds!
- **Blind-Spot Target #2 (`Chain 62` / `MC-26` — Archetype A Blind Spot):** Test whether **Non-Easy-Witness** Williams engines (`Jahanjou–Miles–Viola 2015` `E^{NP}`-`PCP`, `Williams` `CAPP`, `Williams 2014` Probabilistic Polynomials, & `Chen–Williams` `#SAT`) can bypass the Easy-Witness Lemma and fire from `3-SAT ∈ DTIME_RAM(O(n))`!

---

## 1. Chain 61 (`MC-25`) — Candidate Archetype C (Uniform-Only `3-SAT`) Sealed Across All 3 Channels & `O_lin`!

1. **Rossman Average-Case `k`-Clique on Erdős–Rényi `G(n, c_k n^{-2/(k-1)})`:**
   - Empirically verified at the exact Rossman threshold `c_k = (k! \ln 2)^{1/\binom{k}{2}}`: `k = 3, n = 40` (`avg |E| = 31.4`, `Pr[clique] = 0.38`) and `k = 4, n = 32` (`avg |E| = 81.0`, `Pr[clique] = 0.38`).
   - Under `3-SAT ∈ DTIME_RAM(O(n))`, `k`-Clique on `G(n, p)` reduces in `O(k² E log² n)` bits to `3-SAT`, running in `DTIME_RAM(O(k² E log² n))` and non-monotone depth-`Θ(E)` `SIZE(O(k² E log⁵ n))`.
   - Even for `k = 12` where Rossman's `Ω(n^3)` strictly exceeds `E = Θ(n^{1.82})`, Rossman's bound holds ONLY for `AC^0` (depth `O(1)`) and monotone circuits — completely disconnected from depth-`Θ(E)` non-monotone `C_{3SAT}`!
2. **Descriptive Complexity / Finite Model Theory (`Fagin` `ESO`, `Immerman–Vardi` `FO(LFP)`, `CFI`):**
   - `Cai–Fürer–Immerman` (`IFP + C ≠ P`) and ALL Ehrenfeucht–Fraïssé / `k`-pebble game lower bounds hold ONLY on **unordered** structures; RAM memory addresses `0..N-1` supply a built-in linear order `<`, where every vertex is `FO`-definable and `ESO = FO(LFP)` is literally equivalent to `P = NP`!
3. **Downward/Random Self-Reducibility & `Allender–Koucký` (2010):**
   - `Allender–Koucký` requires BOTH a superlinear polynomial seed `Ω(n^{1 + ε})` (not linear `3.1 n`) AND an `O(log n)`-depth balanced self-reduction (`3-SAT`'s downward self-reduction has depth `V = Ω(n)`). Instance checkers (`TQBF`/`Permanent`) only give `EXP ⊆ P/poly ⇒ EXP = MA`.
4. **`O_lin` Seal on Candidate Archetype C:** Relative to `O_lin`, `3-SAT^{O_lin} ∈ DTIME_RAM^{O_lin}(O(n))` holds **UNIFORMLY**, proving Candidate Archetype C **MUST ALSO BE NON-ALGEBRIZING (`O_lin` / `Õ_lin`)**!

---

## 2. Chain 62 (`MC-26`) — Universal Circuit-Compression Equivalence Across ALL Williams Engines!

1. **Quantitative Audit of ALL 4 Non-Easy-Witness Williams Engines at `NTIME_RAM(2^n)`:**
   - **`JMV (2015)` (`E^{NP}`-`PCP` without Easy-Witness):** Under `3-SAT ∈ O(n)`, `E^{NP}` at time `2^n` has circuit size `S_circ = O(2^n n^4)`. Guessing `C_proof` of size `S_circ` and verifying `V^{C_proof}` via `Circuit-SAT(S_circ)` takes `O(S_circ log S_circ) = O(2^n n^5)` — **overshooting `2^n` by the EXACT SAME `Θ(n^5)` (`+50.1` bits at `n = 1024`) as Easy-Witness!**
   - **`CAPP` Engine (Stockmeyer under `3-SAT ∈ O(n)`):** `CAPP(S_circ)` takes `O(S_circ log^9 S_circ) = O(2^n n^{13})` — **overshooting `2^n` by `Θ(n^{13})` (`+130.5` bits at `n = 1024`)!**
   - **Williams Probabilistic Polynomials:** General depth-`Θ(n)` `LowMC`/`C_{3SAT}` requires degree `Ω(n)`, not `polylog(S)`.
   - **`Chen–Williams` `#SAT` Engine:** Exact `#SAT` is NOT collapsed by `3-SAT ∈ O(n)` (`MC-20`), and still overshoots by `n^5` at `S_circ = O(2^n n^4)`.
2. **Universal Circuit-Compression Equivalence Theorem:**
   - **BOTH Easy-Witness (`IKW`/`W11`/`MW18`/`CT21`) AND Non-Easy-Witness (`JMV15`/`CAPP`/`#SAT`) Williams engines** require compressing a `2^n`-bit `E^{NP}` / `DTIME_RAM(2^n)` witness/proof to **`o(2^n / n)`** gates — i.e., **beating Beneš's `O(T log⁴ T)` circuit size of `DTIME_RAM(T)` by `ω(log⁵ T)`** (strictly inside Archetype A)!

---

## 3. Next Top-Down Min-Cut Targets (Cycle #31 — 100% Unrestricted-Workspace `3-SAT` ONLY)
- **Chain 63 (`MC-27` — `VDF` / Time-Lock Puzzle Obstruction to `DTIME_RAM(2^n) ⊆ SIZE(o(2^n / n))`):** Attack the EXACT unified Williams missing domino surfaced by `Chain 62`: can uniform `DTIME_RAM(2^n)` beat Lupanov `(1 + o(1)) 2^n / n`, or do sequential `T`-step Time-Lock Puzzles / `VDFs` (`F^{(T/n)}(x)`) obstruct `ω(log T)` circuit compression?!
- **Chain 64 (`MC-28` — Proof-Complexity Width/Degree/Size Bridges (`Resolution`, `SoS`, `Cutting Planes`, `PC`) on `3-SAT`):** Audit whether ANY algebraic/semialgebraic proof-complexity lower bound (`Ben-Sasson–Wigderson`, `Grigoriev`/`Schoenebeck` `SoS`, `Pudlák` `CP`) has ANY bridge to unrestricted-workspace `3-SAT ∈ DTIME_RAM(O(n))`!
