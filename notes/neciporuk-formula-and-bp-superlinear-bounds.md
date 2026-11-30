# First-Principles Nečiporuk (1966) Unconditional Superlinear Lower Bounds: $\Omega(n^2/\log n)$ Full-Basis $B_2$ Formulas & $\Omega(n^2/\log^2 n)$ Branching Programs (Batch 72, Moonshot #3)

## 1. Objective & Scientific Context

Batch 71 established the exact $O(n)$ ceiling of local gate elimination over full-basis $B_2$ circuits. To break linear size unconditionally on explicit Boolean functions, one must exploit **global information-flow / subfunction bottlenecks**.

In Batch 72, we formalize **Nečiporuk's (1966) Method** 100% from first principles in pure Lean 4.19.0 core (pure `Nat`, zero real numbers, zero logarithms, zero Mathlib, zero `sorry`, zero global axioms), directly from concrete evaluation semantics of **full-basis $B_2$ Boolean formulas** and **acyclic deterministic branching programs**, and instantiate both on concrete **Element Distinctness** $\mathrm{ED}_{2^t, 2t}$ ($m = 2^t$ blocks of $2t$ bits, $n = 2t \cdot 2^t$ total input bits).

## 2. Verified Artifacts

- **Lean 4.19.0 proof:** [`lean/NeciporukFormulaAndBpLowerBound.lean`](../lean/NeciporukFormulaAndBpLowerBound.lean) — compiles cleanly with zero errors, zero warnings, zero `sorry`, zero global axioms.
- **Executable audit:** [`audits/neciporuk_formula_bp_audit.py`](../audits/neciporuk_formula_bp_audit.py) — exits 0 (`89` random full-basis $B_2$ formulas verified exact `4*L - 2` signature & zero collisions; `100/100` random acyclic branching programs verified exact `(S_i+2)^(2S_i+1)` capacity; exhaustive `64/64` subfunctions on every block of $\mathrm{ED}_{4,4}$; randomized `200/200` audit on $\mathrm{ED}_{8,6}$ with $2{,}097{,}152$ subfunctions/block).

## 3. Main Machine-Checked Theorems

1. **Finite Vector Pigeonhole (`nodup_bounded_vecs_le_pow`, `injective_vecs_le_pow`):**
   - Any injection from $\{0, \dots, M-1\}$ into length-$L$ vectors over $\{0, \dots, B-1\}$ forces $M \le B^L$.
2. **Full-Basis $B_2$ Formula Nečiporuk Capacity (`sigTree_length`, `sigTree_eq_implies_eval_eq`, `formula_neciporuk_capacity`):**
   - Given any formula $\varphi$ with $L_i \ge 1$ leaves in block $B$, `sigTree` collapses every 1-child chain of $B$-free gates into a 2-bit unary wrapper `u : Bool → Bool` at zero extra bit cost, encoding the entire residual subfunction induced by outside assignment $y$ into a constant-length bit-vector of length **exactly $4L_i - 2$**.
   - Hence any $M > 2$ pairwise-distinct residual subfunctions on block $B$ force:
     $$M \le 2^{4 L_i - 2} \le 2^{4 L_i}.$$
3. **Deterministic Branching-Program Nečiporuk Capacity (`bpSig_eq_implies_eval_eq`, `bp_neciporuk_capacity`):**
   - For any acyclic branching program `bp` with $S_i$ internal nodes querying block $B$, contracting all outside-$B$ paths via `followOutside` compresses the residual subfunction into a vector `bpSig` of length $2S_i + 1$ over $\{0, \dots, S_i + 1\}$, forcing:
     $$M \le (S_i + 2)^{2 S_i + 1}.$$
4. **Element Distinctness Disjoint-Bucket Subfunction Explosion (`ed_block_subfunctions_ge`):**
   - For $\mathrm{ED}_{2^t, 2t}$ ($m = 2^t$ blocks of $2t$ bits, universe $2^{2t} = m^2$), partitioning $\{0, \dots, m^2 - 1\}$ into $m - 1$ disjoint buckets of size $m$ assigns the $m - 1$ outside blocks $m - 1$ automatically pairwise-distinct values for every code $c < m^{m-1} = 2^{t(2^t - 1)}$, witnessing **$2^{t(2^t - 1)}$ pairwise-distinct residual subfunctions on every block $i < 2^t$** without even needing binomial coefficients!
5. **Unconditional Superlinear Lower Bounds (`ed_formula_n2_over_log_n`, `ed_formula_beats_every_linear_c`, `ed_bp_n2_over_log2_n`, `ed_bp_beats_every_linear_c`):**
   - **Full-basis $B_2$ Formulas:** For every $t \ge 2$ ($n = 2t \cdot 2^t$) and every formula $\varphi$ computing $\mathrm{ED}_{2^t, 2t}$:
     $$2^t (2^t - 1) t \le 4 \cdot \mathrm{leafCount}(\varphi), \qquad n^2 \le 32 t \cdot \mathrm{leafCount}(\varphi) \implies \mathrm{leafCount}(\varphi) = \Omega\!\left(\frac{n^2}{\log n}\right).$$
     For every linear constant $c \in \mathbb{N}$, choosing $t = 8c + 4$ strictly refutes $\mathrm{leafCount}(\varphi) \le c \cdot n$.
   - **Acyclic Branching Programs:** For every $t \ge 2$ and every acyclic branching program `bp` computing $\mathrm{ED}_{2^t, 2t}$:
     $$2^t (2^t - 2) \le 2 \cdot |\mathrm{bp}|, \qquad n^2 \le 16 t^2 \cdot |\mathrm{bp}| \implies |\mathrm{bp}| = \Omega\!\left(\frac{n^2}{\log^2 n}\right).$$
     For every linear constant $c \in \mathbb{N}$, choosing $t = 4c + 5$ strictly refutes $|\mathrm{bp}| \le c \cdot n$.

## 4. Honest Status & Boundary

These are **unconditional, nearly quadratic superlinear lower bounds** for explicit Boolean functions (Element Distinctness $\in \mathrm{P}$, hence also reducible to 3-SAT at logarithmic overhead for formulas/BPs) in two central non-uniform models: **unrestricted full-basis $B_2$ Boolean formulas** and **general acyclic deterministic branching programs** (which model non-uniform log-space / space-bounded computation). Nečiporuk's method itself saturates at $O(n^2 / \log n)$ for formulas and $O(n^2 / \log^2 n)$ for branching programs, and does not extend directly to general fan-out-unbounded $B_2$ DAG circuits (where shared gates invalidate additive block-leaf accounting).
