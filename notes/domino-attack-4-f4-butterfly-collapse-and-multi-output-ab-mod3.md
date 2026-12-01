# Domino Attack #4 (Chain 4): The `𝔽_4`-Butterfly `O(N log N)` Collapse of `[⟨x, y⟩ ≡ 0 (mod 3)]` & Multi-Output `[AB = C mod 3]` Rank Inversion

**Target Domino (Chain 4):** Determine whether `M_d(x, y) = [⟨x, y⟩ ≡ 0 (mod 3)]` (`N = 2^d`) has Valiant rigidity in the ultra-sparse `s = N^ε` regime (beyond Batch 201's `N^{1.7925}` Möbius-cutoff non-rigidity), and test multi-output `[A · B ≡ C (mod 3)]` for a genuinely non-subadditive `𝔽_2` invariant beating `O(N log N)`.

**Verdict:** **SINGLE-ENTRY `M_d` (AND EVERY MOD-`m` INNER PRODUCT FOR ODD `m`!) COMPLETELY KILLED BY `𝔽_4`-BUTTERFLY `O(N log N)` `𝔽_2`-XOR CIRCUIT** → **Spawned Chain 7**.

## 1. Kernel-Verified Bombshell: Explicit `O(N log N)` `𝔽_2`-XOR Linear Circuit for `M_d = [⟨x, y⟩ ≡ 0 (mod 3)]`

Work over `𝔽_4 = 𝔽_2[ω] / (ω² + ω + 1)` (a degree-2 extension of `𝔽_2`!). Because `1 + ω + ω² = 0` and `ω³ = 1`, the `𝔽_2`-linear trace `Tr(a_0 + a_1 ω) = a_1` satisfies `1 ⊕ Tr(ω^k) = [k ≡ 0 (mod 3)]` for EVERY `k ∈ ℕ`! Therefore:
$$M_d(x, y) = [\langle x, y \rangle \equiv 0 \pmod 3] = 1 \oplus \mathrm{Tr}_{\mathbb{F}_4 / \mathbb{F}_2}\!\left(H_\omega^{\otimes d}(x, y)\right), \qquad H_\omega = \begin{pmatrix} 1 & 1 \\ 1 & \omega \end{pmatrix}.$$

In [`lean/DominoCycle1LoadBearingBarriers.lean`](../lean/DominoCycle1LoadBearingBarriers.lean) (`mod3_inner_product_computed_by_f4_butterfly` & `f4ButterflyXorGates_exact`), we constructed and kernel-verified the exact `d`-layer `𝔽_4` Fast Butterfly Transform over `𝔽_2`:
- Multiplication by `ω` in `𝔽_4` is `(a_0, a_1) ↦ (a_1, a_0 ⊕ a_1)` (**ONE `𝔽_2`-XOR gate!**).
- Trace `Tr(a_0, a_1) = a_1` (**ZERO gates!**).
- Each butterfly `(x, y) ↦ (x + y, x + ω y)` uses **5 `𝔽_2`-XOR gates** (`d` layers × `2^{d-1}` butterflies = **`5 · d · 2^{d-1} = 2.5 · N log_2 N`** XOR gates, plus `2N - 1` XORs for global parity and final XOR)!

**Immediate Consequences:**
1. **Total Kill of Valiant Rigidity for `M_d` (even at `s = N^ε`!):** Since `M_d` has an explicit depth-`log_2 N`, size-`O(N log N)` `𝔽_2`-XOR circuit, by the contrapositive of Batch 201's `valiant_rigidity_circuit_lower_bound` (and directly by Alman–Williams 2017 applied to `H_ω^{⊗ d}` over `𝔽_4` followed by `Tr`), `M_d` is **NOT** Valiant-rigid over `𝔽_2` at ANY `ε > 0`!
2. **Universal Collapse for ALL Odd Moduli `m ≥ 3`:** For ANY odd `m ≥ 3`, let `r = ord_m(2)` so `m | (2^r - 1)` and `𝔽_{2^r}` contains a primitive `m`-th root of unity `ζ`. Then `[⟨x, y⟩ ≡ 0 (mod m)] = 1 ⊕ ∑_{a=1}^{m-1} H_{ζ^a}^{⊗ d}` collapses to an explicit **`O_m(N log N)`-gate, depth-`O_m(log N)` `𝔽_2`-XOR circuit**!

## 2. Multi-Output `[A · B ≡ C (mod 3)]` Experiments ([`audits/domino_chain4_attack.py`](../audits/domino_chain4_attack.py))

1. **`𝔽_4`-Butterfly `𝔽_2`-XOR Circuit Verification (`d = 1..8`):** Verified **100% EXACT** on all basis vectors (`d ≤ 6`) and random vectors up to `d = 8` (`N = 256`, `rank_{𝔽_2} = 172`, `5,631` XOR gates = `2.75 · N log_2 N`).
2. **Exact Ranks of `P(A, B) = [A · B ≡ C (mod 3)]`:**
   - `n = 3` (`512 × 512`), `C = 0`: `rank_{𝔽_2} = 9 = rank_{𝔽_3}` (factors through `ker_{𝔽_3}(A)`!).
   - `(2 × 5) * (5 × 2)` (`1024 × 1024`), `C = 0`: `rank_{𝔽_2} = 104` vs `rank_{𝔽_3} = 102` (ratio `1.02`).
   - `(2 × 5) * (5 × 2)` (`1024 × 1024`), **`C = I`**: **`rank_{𝔽_2} = 500 < 527 = rank_{𝔽_3}` (ratio `0.95` — RANK INVERSION!!)** Because the `𝔽_3` degree of `∏_{i,j} (1 - ((AB)_{ij} - C_{ij})²)` is `2 r c = 8`, its `𝔽_3`-rank explodes faster than `𝔽_2`-rank!

## Consequence & Bypass (**Chain 7**)

Route A MUST completely abandon Kronecker-trace matrices (`Tr(H^{⊗ d})`, which covers ALL mod-`m` inner products!) and 2-party rank of `[AB = C mod 3]`: **Chain 7** targets **NON-KRONECKER** explicit operators (e.g., `[det(A) ≡ 0 (mod 3)]`, `[Tr(A B C) ≡ 0 (mod 3)]`, Reed–Solomon / Goppa / expander-twisted bilinear maps) that resist `𝔽_{2^r}`-butterfly collapse!
