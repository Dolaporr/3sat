# Domino Attack #63 & #64 (Cycle #31 — TOP-DOWN MIN-CUT RESTART, 100% Unrestricted-Workspace `3-SAT` ONLY): Unified Williams Domino `VDF` vs `DRG` Separation (`MC-27`) & Proof-Complexity Bridges (`MC-28`)

**Audit script:** [`audits/domino_chain63_and_64_mincut_attack.py`](../audits/domino_chain63_and_64_mincut_attack.py) (PASS)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Min-Cut Target #1 (`Chain 63` / `MC-27`):** Attack the single unified missing domino of ALL Williams engines (`Chain 62`: `DTIME_RAM(2^n) / E^{NP}(2^n) ⊆ SIZE(o(2^n / n))`) against sequential `T`-step `VDF`/Time-Lock Puzzles & large-state `DRG` tables!
- **Min-Cut Target #2 (`Chain 64` / `MC-28`):** Audit whether ANY unconditional exponential proof-complexity lower bound (`Resolution`/`BSW`, `Polynomial Calculus`, `Sum-of-Squares`/`Schoenebeck`, `Cutting Planes`/`Pudlák`) bridges to unrestricted-workspace `3-SAT ∈ DTIME_RAM(O(n))`!

---

## 1. Chain 63 (`MC-27`) — Sharp Separation: Small-State `VDFs` Compress Below Lupanov, Large-State `DRG` Tables Hit Exact Lupanov!

1. **Small-State (`n`-Bit) `VDF` / Time-Lock Puzzle `π^{(L)}(x)` (`L = 2^n / n`) IS Compressible Below Lupanov:**
   - Because `π : {0,1}^n → {0,1}^n` only has `n`-bit state (`2^n` states), Hellman cycle-jumping (storing 1 checkpoint every `B = 2^{n/3}` steps along each cycle) evaluates `π^{(L)}(x)` in nonuniform circuit size **`O(2^{2n/3} · n) = o(2^n / n)`**, strictly beating Lupanov by `2^{n/3} / n²`!
   - Empirically verified on `n = 12` (`N = 4096`, `L = 341`, `B = 16`): `271` checkpoints evaluate `π^{(341)}(x)` **100% exact across all `4,096` inputs** in **`≤ 15` online steps**!
2. **Large-State (`Ω(2^n)`-Bit Workspace) `DRG`-Table `M(x) = W[x]` Forces EXACT Lupanov `(1 - o(1)) 2^n / n`:**
   - Consider the unrestricted-workspace `DTIME_RAM(2^n)` machine `M(x)` that fills a `2^n`-bit `DRG` table `W[i] = H(W[i-1], W[pred(i)])` and outputs `W[x]`.
   - In the random-oracle `H` model, `W[0..2^n-1]` consists of `2^n` incompressible random bits, forcing **`SIZE(x ↦ W[x]) = (1 - o(1)) 2^n / n`** (exact Lupanov!), **destroying `DTIME_RAM(2^n) ⊆ SIZE(o(2^n / n))` relative to any random oracle `H`** and requiring white-box compression of memory-hard functions (`Argon2`/`Scrypt`/`DRG`)!

---

## 2. Chain 64 (`MC-28`) — Proof-Complexity Width/Degree Bridges (`Res` / `PC` / `SoS` / `CP`) Killed by `Tseitin` + `EF` Gap!

1. **`Tseitin(G, χ)` Counterexample (`2^{Ω(n)}` in `Res`/`PC`/`SoS` vs `O(n)` Linear Deterministic RAM Time!):**
   - Constructed connected `3`-regular graphs (`n = 16` vertices, `24` edges, `64` `3-CNF` clauses) and verified **`100/100` exact match** between exact `Tseitin(G, χ)` satisfiability and the **`O(n)` linear-time parity decider `∑ χ_v ≡ 0 (mod 2)`**!
   - Yet `Tseitin(G, χ)` on `3`-regular expanders requires `2^{Ω(n)}` size in **Resolution** (`Ben-Sasson–Wigderson 2001`), `2^{Ω(n)}` size in **Polynomial Calculus** (`char ≠ 2`, `BGIP`), and `Ω(n)` degree in **Sum-of-Squares** (`Grigoriev 2001`, `Schoenebeck 2008`)!
2. **Cook–Reckhow / Extended Frege (`EF`) Gap:**
   - **Cutting Planes** (`Pudlák`/`FPPRS`) relies on monotone feasible interpolation (disconnected by Tardos's exponential negation gap).
   - Unrestricted-workspace `3-SAT` RAM execution traces correspond to **`Extended Frege` (`EF`)**, where ZERO superlinear lower bounds are known!

---

## 3. Next Top-Down Min-Cut Targets (Cycle #32 — 100% Unrestricted-Workspace `3-SAT` ONLY)
- **Chain 65 (`MC-29` — Exact `DTIME_RAM(2^n)` vs `DTIME_RAM(2^{2n})` Kannan / Lex-First-Hard-Table Audit Under `3-SAT ∈ O(n)`):** Pinpoint the exact quadratic binary-search barrier preventing `3-SAT ∈ O(n)` from placing a `SIZE > Ω(2^n / n^5)` function inside `DTIME_RAM(2^n)` (`E = DTIME(2^{2n})` vs `DTIME(2^n)`)!
- **Chain 66 (`MC-30` — Boolean Function Analysis / Fourier / `Huang` Sensitivity / `LMN` Influence Disconnection from `C_{3SAT}`):** Audit `Huang (2019)` `s(f) ≥ √(deg(f))`, `LMN` Fourier tails, `L_1` spectral norm, & noise sensitivity against `3-SAT ∈ SIZE(O(n log⁴ n))`!
