# Domino Attack #16, #17, & #18 (Cycle #5): Full-Chain Downstream Audit (`D_1 → D_2 → D_3 → D_4 → 3-SAT`), Explicit `𝔽_{3^d}` `M_sq` Unconditional `1`-Rectangle Bound (Spin-Off), & Multitape TM `4.4366` Band

**Audit scripts:** [`audits/domino_chain17_attack.py`](../audits/domino_chain17_attack.py) & [`audits/domino_chain16_attack.py`](../audits/domino_chain16_attack.py) (both PASS)

---

## 1. Chain 17 (`M_sq` over `𝔽_{3^d}`): Genuine Algebraic Spin-Off — Broken at Downstream Dominoes `D_3` & `D_4`!

Define the 1-line explicit algebraic matrix over $\mathbb{F}_{3^d}$ ($N = 2^d$, $x, y \in \{0,1\}^d \hookrightarrow \mathbb{F}_{3^d}$, shifts $c_1 = c_2 = (1,\dots,1)$ avoiding $0$, $\beta = \alpha$):
$$M_{\mathrm{sq}}(x, y) := \Bigl[\operatorname{Tr}_{\mathbb{F}_{3^d}/\mathbb{F}_3}\!\bigl((X + c_1)(Y + c_2) + \beta (X + c_1)^2(Y + c_2)^2\bigr) = 0\Bigr].$$

### Proved `D_1` — 10-Line Unconditional `1`-Rectangle Area Theorem (`rank_+ ≥ Ω(N^{0.2315})`)
1. By kernel-verified `nonlinear_mod3_f3_rank_factorization`, $\operatorname{rank}_{\mathbb{F}_3}(M_{\mathrm{sq}}) \le 2d^2 + d + 1 = O(\log^2 N)$.
2. For **every** $1$-rectangle $X' \times Y'$ of $M_{\mathrm{sq}}$, the subspaces $U_0 = \operatorname{span}_{\mathbb{F}_3}\{(X, X^2) : X \in X'\}$ and $V_0 = \operatorname{span}_{\mathbb{F}_3}\{(Y, \beta Y^2) : Y \in Y'\}$ are orthogonal in $\mathbb{F}_{3^d}^2$, so $r_1 + r_2 := \dim U_0 + \dim V_0 \le 2d$.
3. Let $W = \pi_1(U_0)$ have dimension $k$, and vertical kernel $K = \{(0, b) \in U_0\}$ have dimension $m = r_1 - k$. Gaussian elimination gives $|X'| \le |W \cap \{1, 2\}^d| \le 2^k$. Simultaneously, pigeonhole over $K$ ($|K| = 3^m$) yields a fiber $X'' \subseteq X'$ of size $|X''| \ge |X'| / 3^m$ satisfying $X^2 = L(X) + c_0$ for an $\mathbb{F}_3$-linear map $L$. For any $x + y = z + w$ in $X''$, linearity of $L$ gives $x^2 + y^2 = z^2 + w^2$, hence $2xy = 2zw \implies xy = zw \implies \{x, y\} = \{z, w\}$ in the field $\mathbb{F}_{3^d}$! Thus $X''$ is a **Sidon set** in $W$ ($|W| = 3^k$), forcing $\binom{|X''|}{2} \le 3^k$, i.e. $|X'| \le 3^{r_1 - k}(1 + \sqrt{2}\cdot 3^{k/2})$.
4. Balancing $2^k = 3^{r_1 - k/2}$ gives $k = \alpha r_1$ with $\alpha = \frac{2\log_2 3}{2 + \log_2 3} \approx 0.884228$, hence for **every** $1$-rectangle (balanced or unbalanced!):
   $$|X'| \cdot |Y'| \le (1 + \sqrt{2})^2 \cdot 2^{\alpha(r_1 + r_2)} \le (1 + \sqrt{2})^2 \cdot N^{1.768456} \implies \operatorname{rank}_+(M_{\mathrm{sq}}) \ge \Omega(N^{0.231544})!$$
5. Empirically (`d = 4..7`): at $d=7$, `rk_{𝔽_2} = 127/128`, `rk_{𝔽_3} = 83 ≤ 106`, `rk_{𝔽_4}(Φ) = 128/128`, `Mob₂ = 49.6%`, `Mob₄ = 74.4%`; with $c_1 = c_2 = (1,\dots,1)$, `affErr(min/avg) = 14 / 20.6` at $d=6$ (zero degenerate columns), and direct `L ⊕ S` attack hits **`21.3%`** (`13.61/row`) — even stronger than `M_NL_det`!

### Full Downstream Audit of Chain 13 / 17 (`D_3` & `D_4` — BROKEN FOR `3-SAT`!)
Walking down the chain immediately exposes **two broken downstream dominoes**:
- **`D_3` BROKEN:** `3-SAT ∈ DTIME_RAM(O(n))` does **NOT** imply $v \mapsto M_{\mathrm{sq}} v \pmod 2$ is in $\mathrm{DTIME}_{\mathrm{RAM}}(O(N))$! Its $O(d^2)$ $\mathbb{F}_3$-rank verifies $M_{\mathrm{sq}} v \pmod 3$, NOT $\pmod 2$; verifying $M_{\mathrm{sq}} v = w \pmod 2$ has no known $O(N)$-size `NP`/`coNP` verifier.
- **`D_4` BROKEN:** Even if $v \mapsto M_{\mathrm{sq}} v \pmod 2$ were in $\mathrm{DTIME}_{\mathrm{RAM}}(O(N))$, an $O(N)$-step RAM produces an **unbounded-depth, nonlinear** Boolean circuit of size $O(N \log^2 N)$, NOT a log-depth linear $\mathbb{F}_2$-XOR circuit!
- **Honest Verdict:** Chains 10, 13, 17 are a genuine **circuit/communication spin-off**, NOT a live chain to `3-SAT ∉ DTIME_RAM(O(n))`.

---

## 2. Chain 18 — Full Downstream Audit of Genuine `O(N)`-Size `3-SAT` / `co-3-SAT` Problems

Auditing problems whose `D_3` (`3-SAT ∈ DTIME_RAM(O(n)) ⇒ P ∈ DTIME_RAM(O(N · polylog N))`) **actually holds**:

| Problem (Input Size `N`) | `D_3` (Link from `3-SAT ∈ DTIME_RAM(O(n))`) | `D_4` (Next Domino to Contradiction) | Full-Chain Verdict |
| :--- | :--- | :--- | :--- |
| `[AB = C mod 3]` (`N = 3d²`) | **VALID:** `O(d² log d)` 3-SAT bits (row/col mux) | **BROKEN by Freivalds:** `O(d²)` randomized RAM & `O(d)` randomized 2-party comm! | **BLOCKED AT `D_4`** |
| **`OV`** (`n` vecs, `d = c log n`) | **VALID:** `O(n log² n)` 3-SAT bits ⇒ `SIZE(O(n log⁴ n))` | **OPEN:** Prove `OV ∉ SIZE(O(n log⁴ n))` (vs world record `3.1 n`, Li–Yang 2022) | **LIVE (CIRCUIT WALL)** |
| **`k-Clique` / `Triangle`** (`m` edges) | **VALID:** `O(m log² m)` 3-SAT bits ⇒ `SIZE(O(m log⁴ m))` | **OPEN:** Prove `k-Clique ∉ SIZE(O(m log⁴ m))` | **LIVE (CIRCUIT WALL)** |
| **`NTIME_RAM(T)` Diag.** (`T` steps) | **VALID:** `O(T log³ T)` 3-SAT bits (Beneš) | **OPEN:** Poly-time space (`Wall 6A+`) OR non-pebbling `Σ_k` speedup! | **LIVE (UNIFORM WALL)** |

---

## 3. Chain 16 — Multitape TM Intermediate Frontier (`D_{16.1} → D_{16.2} → D_{16.3} → D_{16.4}`)

- **`D_{16.1} → D_{16.2}` (VALID):** On multitape Turing machines, Pippenger–Fischer gives $A = a + 2$, $p = a + 1$, $B = b - 2$. Plugging our certified mixed-checkpoint parameter $c = 0.71828175 < e - 2$ yields the **unconditional multitape-TM SAT band**:
  $$b \ge (1 + c) a + 3 + 2c = \mathbf{1.71828175\, a + 4.43656350}$$
  (shaving **`1.7183` full log factors** off our RAM band `6.15484525`, within `6.35 × 10^{-5}` of the `4.43650` rule floor!).
- **`D_{16.3}` (THE MISSING DOMINO FOR `3-SAT ∉ DTIME_TM(O(n))`):** Prove `DTIME_TM(T) ⊆ Σ_k TIME_TM(o(T / (C log² T)^k))`. Exact PPST gap: `Σ_4` PPST saves only $\log^* T$ ($= 5$ even at $T = 2^{65536}$!) vs $\Sigma_4$ SAT elimination cost $(\log T)^8 = 3.4 \times 10^{38}$ (a $6.8 \times 10^{37}\times$ gap!).
- **`D_{16.4}` (TM → RAM Gap):** Blocked by Chain 14A's RAM Edge-Conservation Invariant (`81.4%` dense clique vs `3.2%` sparse TM at $b = \sqrt{T}$).

---

## 4. Exact Summary: The ONLY Two Unblocked End-to-End Archetypes Remaining

After ruthlessly downstream-auditing all 18 chains, **every** genuinely live end-to-end chain to `3-SAT ∉ DTIME_RAM(O(n))` reduces to one of two missing rings (targeted in Cycle #6 via **Chains 19 & 20**):
1. **Live Archetype A (Uniform Speedup — Chain 20):** Beat Wall 6A / RAM Edge-Conservation with **polynomial-time `o(T)`-space** RAM simulation (e.g., height-compressed / non-pebbling simulation) or non-black-box `Σ_k` speedup beating `(log T)^{3k}`.
2. **Live Archetype B (Superlinear `NP` Circuit Lower Bound — Chain 19):** Prove `OV`, `k-Clique`, or `3-SAT` $\notin \mathrm{SIZE}(O(n \log^4 n))$ (attacking the gate-elimination `3.1 n` ceiling & uniform-circuit tradeoffs).
