# Domino Attack #29 & #30 (Cycle #11 — 100% `3-SAT` ONLY): Bit-Clock vs Word-Clock `3-SAT` Bands & `1:1` Zero-Overhead `3-SAT` Embedding `F(A, B)` Shattering Word-Clock `3-SAT` Nonuniformly!

**Audit script:** [`audits/domino_chain29_and_30_attack.py`](../audits/domino_chain29_and_30_attack.py) (PASS)

---

## 1. Chain 29 — Exact Bit-Clock (`a = 0`) vs Word-Clock (`a = -1`) `3-SAT` Bands & Non-Opaque `3-SAT` Audit

1. **Bit-clock vs Word-clock translation:** An explicit binary `3-CNF` of `N` bits occupies `M = N / log₂ N` words (`Θ(M)` clauses).
   - **Bit-clock `O(N)` word steps (`a = 0`, `A = 3, p = 2, p/A = 2/3`):** Replaying `mixed-checkpoint-profiles.md` at `c = 0.71828175` verifies `d_final = -0.005595 < -1/200` (`eligible = True`), certifying **`b_bits ≥ 6.15484525`**.
   - **Word-clock `O(M)` word steps (`a = -1`, `A = 2, p = 1, p/A = 1/2`):** At `p/A = 1/2`, Stage-0 eligibility requires `c ≈ 0.80` (`b_words ≈ 4.60`, vs `4.4366` with adjusted floors) — i.e., uniform mixed-checkpoint excludes `S ≤ O(M / log^{4.44} M)` words.
2. **Non-opaque `3-SAT` properties vs `O_lin`:** IPZ Sparsification trades clause density for `2^{ε n}` blowup (useless for `O(n)` vs `O(n log n)`); black-box search-to-decision takes `O(V · N) = O(N² / log N)` calls (`O_search` still satisfies `O_lin`); `k-SAT → 3-SAT` Tseitin reduction is `O(N)` linear time (`O_lin`-consistent).

---

## 2. Chain 30 — NEW `1:1` Zero-Overhead `3-SAT` Embedding `F(A, B)` + Nonuniform Word-Clock Shattering!

Given two lists $A = (a_0, \dots, a_{M/2 - 1})$ and $B = (b_0, \dots, b_{M/2 - 1})$ of integers in $[0, D)$ ($D = 3M$ compact or $D = M^2$ quadratic), define the explicit binary `3-CNF`:
$$F(A, B) := \bigwedge_{i=0}^{M/2 - 1} (x_{a_i} \vee x_{a_i} \vee x_{a_i}) \;\wedge\; \bigwedge_{j=0}^{M/2 - 1} (\neg x_{b_j} \vee \neg x_{b_j} \vee \neg x_{b_j}).$$
- **Exact `1:1` Zero-Overhead Equivalence:** `F(A, B)` has **exact `M` clauses (`O(M)` words = `O(M log M)` bits)**, and **`F(A, B)` is UNSAT iff `A ∩ B ≠ ∅`** (Bipartite Element Distinctness; verified `600/600` random instances across `[0, 3M)` and `[0, M²)` with `0` mismatches!).
- **Unconditional NONUNIFORM Word-Clock `3-SAT` Lower Bound (BSSV JACM 2003 / Ajtai 2005):**
  Every deterministic (or **nonuniform!**) word RAM solving `M`-clause `3-SAT` in `T` word steps and `S` bits of workspace induces an `R`-way branching program for `A ∩ B = ∅`, hence MUST satisfy:
  $$T = \Omega\!\left(M \cdot \sqrt{\frac{\log(M / S)}{\log\log(M / S)}}\right).$$
  - **Shatters uniform word-clock `3-SAT` band by `> 3.43` full logs — EVEN NONUNIFORMLY:** NO deterministic or nonuniform word RAM solves `M`-clause (`O(M)`-word) `3-SAT` in **`O(M)` word steps and `S ≤ ε M` bits (`O(M / log M)` words; `b_words = 1, b_bits = 0`)**! On compact `[0, 3M)`, this is tight to `O(1)` (a `3M`-bit bitmap solves `F(A, B)` in `O(M)` word steps and `3M` bits).
- **Honest Boundary for Bit-Clock `O(N) = O(M log M)` Word Steps:** Even at `S = 1` bit, BSSV's time factor `√(log M / log log M)` (`3.19` at `M = 2^{60}`) trails bit-clock `log₂ M` (`60`) by `18.8×`, so `F(A, B)` + BSSV does not improve our bit-clock `6.15484525` band.

---

## 3. Spawned for Cycle #12 (100% `3-SAT` ONLY)
- **Chain 31 (`4:1` Zero-Overhead `3-XOR-SAT → 3-SAT` + BSSV Theorem 1.2 `Ω(M log(M/S) / log log(M/S))`!):** Each `3-XOR` equation `x_u ⊕ x_v ⊕ x_w = b` encodes into exactly `4` `3-SAT` clauses (`O(M)` words)! Audit whether BSSV Theorem 1.2 (eliminating the square root — coming within **`log log M`** of bit-clock `O(N) = O(M log M)` even nonuniformly!) + Raz streaming parity-learning pushes `3-SAT` even closer to breaking `6.15484525`!
- **Chain 32 (Randomized / Average-Case / Sparse `3-SAT` vs `DTIME_RAM(O(n))`):** Audit whether `3-SAT ∈ DTIME_RAM(O(n))` on random/planted `3-SAT` or `BPTIME_RAM(O(n))` creates any new `3-SAT`-specific domino chain!
