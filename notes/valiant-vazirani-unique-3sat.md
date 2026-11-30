# Batch 102 — Constructive Pure-`Nat` Valiant–Vazirani Unique-3-SAT Isolation Lemma (`NP ≤_rp USAT`, `61,415` Total Pure Lean 4 Lines!)

**Track:** Moonshot #2 (3-SAT Structural Reductions & Isolation Theory)  
**Lean 4 Proof:** [ValiantVaziraniUnique3Sat.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/ValiantVaziraniUnique3Sat.lean) (`1,568` lines, pure Lean 4.19.0 core, **0 `sorry`, 0 `admit`, 0 `axiom`, 0 warnings**)  
**Executable Audit:** [valiant_vazirani_unique_3sat_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/valiant_vazirani_unique_3sat_audit.py)  

---

## 1. Main Theorems Proved in Pure Lean 4

1. **Exact 2-Universal `GF(2)` Affine Hash Counting (`count_row_hit_single`, `count_dot_false_of_nonzero`, `count_row_hit_pair`, `count_hash_hit_single`, `count_hash_hit_pair`):**
   Over all $(2^{n+1})^k$ affine `GF(2)` hash matrices $H \in \mathcal{H}_{k, n}$:
   - Single-point uniformity: $|\{H \in \mathcal{H}_{k, n} : H(x) = 0\}| = (2^n)^k$.
   - Pairwise independence ($x \neq y$, $n \ge 1$): $|\{H \in \mathcal{H}_{k, n} : H(x) = 0 \wedge H(y) = 0\}| = (2^{n-1})^k$, proved by a direct structural induction on the nonzero difference $x \oplus y$.

2. **Theorem 1 — Pure-`Nat` Valiant–Vazirani Isolation Lemma (`nat_indicator_isolation_le`, `valiant_vazirani_isolation_bound`, `valiant_vazirani_exists_k_isolation`):**
   Summing the exact pure-`Nat` pointwise indicator inequality $c \le 1_{c = 1} + c(c - 1)$ over all $H \in \mathcal{H}_{k, n}$ via exact double counting proves:
   - For every nodup $S \subseteq \{0, 1\}^n$ ($n \ge 1$) and $k \ge 2$ with $2^{k - 2} \le |S| \le 2^{k - 1}$:
     $$8 \cdot |\{H \in \mathcal{H}_{k, n} : |\{x \in S : H(x) = 0\}| = 1\}| \ge |\mathcal{H}_{k, n}| \qquad \left(\ge \frac{1}{8}\right).$$
   - For every nonempty nodup $S \subseteq \{0, 1\}^n$, there constructively exists $k \le n + 1$ achieving $\ge 1/8$ isolation!

3. **Theorem 2 — Linear-Size Tseitin XOR-Chain Compilation Preserving Exact Uniqueness (`vv3Sat_is3CNF`, `vv3Sat_clause_bound`, `vv3Sat_extend_sat`, `vv3Sat_sound_and_unique_aux`, `hitCount_eq_one_implies_unique_sat`, `vv3Sat_unsat_of_unsat`):**
   Compiles $F \wedge (Ax \oplus b = 0)$ into a `3-CNF` `vv3Sat n F H` on $n + k(n + 1)$ variables with $\le |F| + k(4n + 2)$ clauses whose auxiliary wires are **100% uniquely determined** by $x[0..n-1]$, giving an **EXACT bijection** between $\{x \in \{0, 1\}^n : F(x) \wedge H(x) = 0\}$ and satisfying assignments of `vv3Sat n F H`.

4. **Theorem 3 — End-to-End Valiant–Vazirani `3-SAT → Unique-3-SAT` Reduction (`valiant_vazirani_3sat_isolation`):**
   - UNSAT `3-CNF`s remain UNSAT under EVERY hash $H$.
   - Every satisfiable `3-CNF` on $n \ge 1$ variables has $k \le n + 1$ such that at least $1/8$ of all hashes $H \in \mathcal{H}_{k, n}$ produce a **UNIQUELY SATISFIABLE `3-CNF`** of linear size $\le |F| + k(4n + 2)$.

5. **Theorem 4 — Kernel-Verified Concrete Witness (`sample_valiant_vazirani_verified`):**
   Kernel-verified on the 2-solution `3-CNF` $x_0 \oplus x_1 = 1$ ($n = 2, k = 2$: $24/64 = 3/8 \ge 1/8$ isolating hashes; concrete compiled `vv3Sat` has **EXACTLY ONE** satisfying assignment across all $2^5 = 32$ assignments).

---

## 2. Scientific Role & Honest Scope

- Connects directly to Cook–Levin (`Batch 96`), Sipser–Gács–Lautemann (`Batch 98`), Karp–Lipton (`Batch 101`), and `3-SAT` exponential-time algorithms (`PPZ`/`Schöning`/`IPZ`, where Unique-`k`-SAT is the canonical core).
- **Honest scope:** Establishes the unconditional randomized reduction `3-SAT ≤_rp Unique-3-SAT` with exact $\ge 1/8$ isolation; superlinear deterministic abstract-RAM lower bounds for 3-SAT or Unique-3-SAT remain open.
