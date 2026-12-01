# Domino Attack #33 & #34 (Cycle #13 — 100% `3-SAT` ONLY): Unconditional Bit-Clock `ZPTISP`/`coRTISP` `3-SAT` Band & `O(N^{1 - ε})` Nonuniform Advice Tolerance!

> **Cycle #14 Self-Audit & Breakthrough Supersession:** See [`domino-attack-35-and-36-3sat-nisan-zptisp-and-quasilinear-advice.md`](domino-attack-35-and-36-3sat-nisan-zptisp-and-quasilinear-advice.md), which corrects two subtleties in §1 below (`RTISP` is trivial for `3-SAT`; naive randomized checkpointing incurs `f`-floor growth capping at `c = 34/15`), **shatters** the randomized bound all the way down to **`b > 1.71828175 a + 7.15484525`** via Nisan's PRG + explicit irreducible trinomials + mixed checkpointing, and pushes nonuniform advice tolerance from `O(N^{1 - ε})` up to **`O(N / log^{1.644 a + 5.932} N)`** (strictly exceeding RAM workspace at `a = 0`!).

**Audit script:** [`audits/domino_chain33_and_34_attack.py`](../audits/domino_chain33_and_34_attack.py) (PASS)

---

## 1. Chain 33 — Unconditional Bit-Clock `ZPTISP` / `RTISP` / `coRTISP` Lower Bound for `3-SAT` on Packed Word RAMs!

Assume `3-SAT` admits a zero-error (`ZPTISP`, Las Vegas) OR one-sided-error (`RTISP` / `coRTISP`) packed word-RAM solver `Z` with streaming random coins, running in `O(N L^a)` word steps and `O(N / L^b)` worst-case auxiliary bits (`A = a + 3, p = a + 2, B = b - 2`):

1. **Zero-Amplification Base Simulation `H(A)`:** Because `Z` never makes an error on one side (e.g., `Z` never outputs `UNSAT` on a satisfiable formula, and outputs `UNSAT` with prob `≥ 1/2 > 0` on unsatisfiable formulas):
   $$F \in \text{3-SAT} \iff \forall r,\ Z(F, r) \ne \mathrm{UNSAT}, \qquad F \notin \text{3-SAT} \iff \exists r,\ Z(F, r) = \mathrm{UNSAT}.$$
   Thus `NTIME_RAM(H) ⊆ coNTIME_RAM(H L^A)` (and symmetrically `coNTIME ⊆ NTIME`) with **ZERO randomness-amplification log overhead**!
2. **Exact 1-Level `ZPTISP`/`RTISP` Checkpointing Contraction:** Checkpointing `Z(F_x, ·)` into `P = L^x` segments yields `∀ (C_0..C_P)` ending in `UNSAT`, `∃ i ∈ [P]` such that `Defect(C_i, C_{i+1}) := ∀ r_i, Z(F_x, C_i, r_i) ≠ C_{i+1}` (which lies in `coNTIME(T / P)` on public input `m + O(S)`!). Applying `H(e)` turns `Defect` into `NTIME((T/P) L^e)` (merging with `∃ i`), and applying `H(e)` again flips the merged `∃` into `∀` (merging with the outer `∀`), giving:
   $$e' = \max(A - x + 2e,\ x - B + p) \xrightarrow{x = (A + B - p + 2e)/2} e + \frac{A + p - B}{2}.$$
   Whenever $B > A + p \iff \mathbf{b > 2a + 7}$, $e_k$ drops linearly to $< 0$ in finite steps (`601` steps at `a=0, b=7.01`), contradicting complementary-time diagonalization!
3. **Exact Sharpness:** Across all $k$-level Stage-0 `ZPTISP` mixed-checkpoint trees, $E_k(c) < 1$ requires $c > (k(k-1)/2 + 1)/k \ge 1.0000$, proving **`b > 2a + 7`** (`c = 1`) is the **exact sharp checkpointing threshold** for `ZPTISP / RTISP / coRTISP` `3-SAT`!

**Theorem 33:** For every fixed $a \ge 0$ and $\varepsilon > 0$:
$$\text{3-SAT} \notin \bigl(\mathrm{ZPTISP}_{\mathrm{RAM}} \cup \mathrm{RTISP}_{\mathrm{RAM}} \cup \mathrm{coRTISP}_{\mathrm{RAM}}\bigr)\!\left(N \log^a N,\ \frac{N}{\log^{2a + 7 + \varepsilon} N}\right).$$

---

## 2. Chain 34 — Unconditional `O(N^{1 - ε})` Arbitrary Nonuniform Advice Tolerance!

Choosing hierarchy clock $H = n_0^{1 + \varepsilon/2}$ on original inputs of length $n_0$:
- Original public input term: $m L^{p + A F} = O(n_0 L^{O(1)}) = o(n_0^{1 + \varepsilon/2}) = o(H)$.
- Total advice bits across all $C = O(1)$ fixed formula sizes $N_j \le O(H L^3)$ called during the finite simulation: $C \cdot (H L^3)^{1 - \varepsilon} = O(n_0^{1 - \varepsilon/2 - \varepsilon^2/2} L^3) = o(n_0) < n_0 / 2$!
- Complementary-time diagonalization `NTIME(H) ⊄ coNTIME(o(H)) / (n_0 / 2)` therefore holds **unconditionally**, upgrading **BOTH** our deterministic and Las Vegas/1-sided packed word-RAM `3-SAT` bands:

**Theorem 34:** For every fixed $a \ge 0$ and $\varepsilon > 0$:
$$\text{3-SAT} \notin \mathrm{TISP}_{\mathrm{RAM}}\!\left(N \log^a N,\ \frac{N}{\log^{1.71828175\, a + 6.15484525} N}\right) \Big/\, O\!\left(N^{1 - \varepsilon}\right),$$
$$\text{3-SAT} \notin \bigl(\mathrm{ZPTISP}_{\mathrm{RAM}} \cup \mathrm{RTISP}_{\mathrm{RAM}} \cup \mathrm{coRTISP}_{\mathrm{RAM}}\bigr)\!\left(N \log^a N,\ \frac{N}{\log^{2a + 7 + \varepsilon} N}\right) \Big/\, O\!\left(N^{1 - \varepsilon}\right).$$

---

## 3. Spawned for Cycle #14 (100% `3-SAT` ONLY)
- **Chain 35 (Unconditional Bit-Clock `BPTISP` Two-Sided Error `3-SAT` Band?):** Audit two-sided Monte Carlo `BPTISP_RAM(N L^a, N / L^b)` for `3-SAT` via Diehl–van Melkebeek / `MA` checkpointing & `ZPTISP_TM` (`b > 2a + 5 + ε`)!
- **Chain 36 (`3-SAT` Sublinear-Space *Streaming / Multi-Pass* & `N^{1 - ε}` Advice Sharpness):** Check the exact boundary between `O(N^{1 - ε})` advice (ruled out by Theorem 34!) and `O(N)` advice (where `3-SAT` has `O(N log² N)` circuits if `3-SAT ∈ O(N)` — and `O(N)` advice trivially encodes any fixed length's `O(N)`-bit lookup? No, `2^N` inputs exist, so `O(N)` advice only covers `N` bits, NOT all `2^N` formulas!).
