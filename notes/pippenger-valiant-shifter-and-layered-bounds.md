# Moonshot #3 Landmark: First-Principles Pippenger–Valiant (1976) Shifting-Graph & Layered Network Unconditional Superlinear Lower Bounds (`Ω(N^{3/2})` Depth-2 & `Ω(N log N)` Layered)

**Batch 68 — Unconditional Superlinear Lower Bounds for Depth-2 Unbounded-Fan-In Shifters and Synchronous Bounded-Fan-Out Networks**

- **Lean 4 formalization:** [`lean/PippengerValiantShifterBounds.lean`](../lean/PippengerValiantShifterBounds.lean) (pure Lean 4.19.0 core, zero `sorry`, zero `admit`, zero warnings, zero global axioms)
- **Executable audit:** [`audits/pippenger_valiant_shifter_audit.py`](../audits/pippenger_valiant_shifter_audit.py) (all 2 checks passed, with matching tight $2 N^{3/2}$ depth-2 and $N(\log_2 N + 1)$ layered constructions!)

---

## 1. Main Theorems Formalized (`PippengerValiantShifterBounds.lean`)

1. **Unbounded Fan-In Depth-2 Shifter $\Omega(N^{3/2})$ Lower Bound (`depth2_shifter_heavy_light_bound`, `depth2_shifter_n_pow_3_2`, `depth2_shifter_beats_every_linear_c`):**
   Consider ANY depth-2 network $(I \to M \to O)$ with $|I| = |O| = N$ realizing all $N$ cyclic shifts via vertex-disjoint paths (with **NO fan-in or fan-out restriction whatsoever**!). Splitting middle vertices at threshold $2 D$ into heavy ($\deg > 2 D$) and light ($\deg \le 2 D$) and applying pure-`Nat` AM–GM (`nat_four_mul_le_add_sq`: $4 a b \le (a + b)^2$) proves:
   - Heavy bound: $2 D \cdot |M_{\text{heavy}}| \le |E|$;
   - Light pair bound: $2 \sum_{m \in M_{\text{light}}} a_m b_m \le D \cdot |E|$;
   - Parametric bound: $2 D \cdot N^2 \le (N + D^2) \cdot |E|$ for every $D \ge 1$;
   - Picking $D = \lfloor \sqrt{N} \rfloor$ (`exists_isqrt`) proves unconditionally:
     $$\mathbf{N^3 \le 4 \cdot |E|^2 \qquad \Big(\text{i.e., } |E| \ge \frac{1}{2} N^{3/2}\Big)},$$
     tight up to a constant factor against our audited $\sqrt{N}$-barrel depth-2 shifter ($|E| = 2 N^{3/2}$)!

2. **Bounded-Fan-Out Synchronous / Layered Shifter $\Omega(N \log_F N)$ Lower Bound (`layered_shifter_omega_n_log_n`, `layered_shifter_beats_every_linear_c`):**
   For ANY synchronous/layered network of depth $d$ and max fan-out $F \ge 2$ realizing all $N$ cyclic shifts via vertex-disjoint paths:
   - Every intermediate layer has $|L_r| \ge N$, so total gate count $S \ge (d + 1) N$;
   - Input vertex $0$ reaches at most $F^d$ outputs, forcing $N \le F^d$;
   - Hence $N \le F^{S / N}$, and for **every** constant $c$, setting $N = F^c + 1$ forces $c \cdot N < S$, tightly matched by the binary barrel shifter ($S = N(\log_2 N + 1)$)!

---

## 2. Role in Moonshot #3

Together with Batch 50 (Valiant's Depth-Reduction Lemma), Batch 56 (Oblivious Permutation Routing $\Omega(N \log N)$), and Batch 63 (Crossing-Number Inequality & $\Omega(N^2)$ Planar Circuits), this pins down the exact **asynchronous/non-planar DAG escape**: linear-size ($O(N)$) superconcentrators and shifting graphs exist ONLY once you drop BOTH planarity AND bounded depth/synchrony (Valiant 1975 / Gabber–Galil), leaving unrestricted asynchronous non-planar Boolean circuits as the grand open frontier.
