# NON-STANDARD INVENTION CYCLE #99 (`INV-2` / `Chain 158` — WALL A): `3-SAT`-Specific Clause-Visit Multiplicity & Causal Light-Cone Cut-and-Paste Surgery on `O(n)` Word RAMs

**Status:** **LIVE WORD-RAM TRACE PROTOTYPE BUILT & BROKEN BY OUR OWN ADVERSARIAL `Single-Read Full-Avalanche` RAM `M_adv` → EXTRACTED NEW WALL A OBSTRUCTION (`Single-Read Full-Avalanche Coupling`)!**
**Prototype & Self-Attack Script:** [`audits/domino_chain158_inv2_causal_lightcone_clause_surgery.py`](../audits/domino_chain158_inv2_causal_lightcone_clause_surgery.py) (`PASS` — exit code 0)

---

## Step 1 — The Invention (From Scratch Inside Wall A)
Even with unrestricted workspace `S = Θ(n)` and `tw(G_mut) = Θ(n)` expander writes, ANY `O(n)`-time `3-SAT` Word RAM `M` reads `99%` of the `m = Θ(n)` input clauses **at most `O(1)` times** (by Markov's inequality on `T ≤ C n`).
- **Invention (`INV-2`):** Define the **exact causal light-cone** of a critical clause `j` in `M(φ)` as
  $$\mathrm{LC}(M, \varphi, j) \;=\; \bigl\{t \in [1, T] : \mathrm{state}_t(M(\varphi)) \neq \mathrm{state}_t(M(\varphi \oplus e_j))\bigr\},$$
  and its **address-divergence cone** `AD(M, φ, j) = {t : addr_t(M(φ)) ≠ addr_t(M(φ ⊕ e_j))}`.
- **Hoped-for Wall A Attack:** If `O(1)`-visit multiplicity forces either (i) small light-cones `|LC(j)| = o(n)`, (ii) zero address divergence on critical flips, or (iii) disjoint pairs `LC(j_1) ∩ LC(j_2) = ∅`, then cut-and-paste clause surgery on `3-SAT` could fool `M` between SAT and UNSAT!

---

## Step 2 — Live Word-RAM Trace Prototype & Ruthless Self-Attack (`3` Real `O(n)` Word RAMs)
We implemented a step-by-step Word-RAM tracer comparing **`M_peel`** (real `O(n)` `3-XOR` peeling RAM), **`M_tseitin`** (real `O(n)` Tseitin parity RAM), and our **Adversarial Self-Attack `M_adv`** (`T = 4 m + 1` steps, reading EVERY clause **EXACTLY ONCE (`visit = 1.00`)** in steps `0..m-1` while coupling all `m` clauses into a `3 m`-step ARX-mixed adaptive-address pointer-chasing expander avalanche!):

| Word RAM (`visit = 1.00`!) | `m` | Steps `T` | `min \|LC(j)\|/T` | `min addr_diff(j)/T` | `min` Pairwise Overlap (ALL `binom(m,2)` Pairs!) |
| :--- | ---: | ---: | :---: | :---: | :---: |
| `M_peel` (`3-XOR` Peeling) | `32` | `250` | `0.016` (`4` steps) | `0.000` (oblivious) | — |
| `M_peel` (`3-XOR` Peeling) | `64` | `506` | `0.008` (`4` steps) | `0.000` (oblivious) | — |
| `M_tseitin` (Plain Parity) | `128` | `129` | `0.016` (`2` steps) | `0.000` (oblivious) | — |
| **Adversarial `M_adv`** | **`32`** | `129` | **`0.760` (`100%`!)** | **`0.729` (`100%`!)** | **`0.760` (`496/496` pairs!)** |
| **Adversarial `M_adv`** | **`64`** | `257` | **`0.755` (`100%`!)** | **`0.743` (`100%`!)** | **`0.755` (`2,016/2,016` pairs!)** |
| **Adversarial `M_adv`** | **`128`** | `513` | **`0.752` (`100%`!)** | **`0.750` (`100%`!)** | **`0.752` (`8,128/8,128` pairs!)** |

---

## Step 3 — New Wall A Obstruction Extracted (`Single-Read Full-Avalanche Coupling`)
1. **Why `M_peel` & `M_tseitin` Looked Vulnerable (False Signal):** Standard textbook `O(n)` RAMs have small late-peeled light-cones (`4` steps) and `0` address divergence.
2. **Why `M_adv` Shatters `INV-2` Completely:** Reading EVERY single clause **AT MOST ONCE (`visit = 1.00`)** imposes **ZERO** causal locality, **ZERO** small light-cones, **ZERO** oblivious address traces, and **ZERO** disjoint cut-and-paste pairs! By ingesting all `m` clauses in `m` steps (`visit = 1.00`) and coupling them into a `3 m`-step adaptive-address ARX expander, **`100.0%` of all `m` critical clauses simultaneously achieve `|LC|/T ≥ 0.752`, `addr_diff/T ≥ 0.750`, and `≥ 0.752` pairwise overlap across all `8,128/8,128` clause pairs!**
3. **Diagnostic Lesson for Grand Centennial Cycle #100 (`INV-3`):** Since single-read `O(n)` RAMs effortlessly achieve `75%+` global avalanche coupling, any Wall A breakthrough past `tw(G_mut) = Θ(n)` MUST attack the **algebraic / global state-compression** side rather than local light-cone surgery — testing **`INV-3` (Non-Separator Algebraic Folding / Quadratic-Tensor State Compression on `K_addr = 0` Expanders)** next!
