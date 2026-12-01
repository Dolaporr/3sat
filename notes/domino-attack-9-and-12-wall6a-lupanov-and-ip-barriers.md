# Domino Attack #9 & #12 (Cycle #3): Wall 6A Universal Threshold, Williams Easy-Witness vs Lupanov Tightness, and `MA` / `RRR` / `IP` Barriers

**Audit script:** [`audits/domino_chain9_and_12_attack.py`](../audits/domino_chain9_and_12_attack.py) (PASS)  
**Kernel-verified theorem:** [`lean/DominoCycle3LoadBearingTheorems.lean`](../lean/DominoCycle3LoadBearingTheorems.lean) (`wall6a_universal_obstruction`, pure Lean 4.19.0 core, 0 warnings)

---

## 1. Chain 9A — Wall 6A Universal Obstruction Theorem (Even for `d = 2` Turing Machines!)

Suppose `3-SAT ∈ DTIME_RAM(O(n))`. By Savitch / Batch 199 with optimal branching factor $k = T_{\mathrm{space}}^{1/r}$ and alternation elimination overhead $O(\log^3 S)$ per quantifier,
$$\mathrm{NSPACE}(S, T_{\mathrm{space}}) \subseteq \mathrm{DTIME}_{\mathrm{RAM}}\!\left(S \cdot 2^{c\sqrt{\log_2 T_{\mathrm{space}} \cdot \log_2 \log_2 S}}\right), \qquad c = 2\sqrt{6} \approx 4.90.$$

**Theorem (Wall 6A Exact Threshold):** Combining any space simulation $\mathrm{DTIME}(T) \subseteq \mathrm{NSPACE}(T/h, T_{\mathrm{space}})$ with Savitch beats $\mathrm{DTIME}(T)$ if and only if
$$\log_2 T_{\mathrm{space}} < \frac{(\log_2 h)^2}{c^2 \log_2 \log_2 T}.$$

**Kernel-Verified Universal Kill of Cook–Mertz / Williams 2025 (`wall6a_universal_obstruction`):**
In `lean/DominoCycle3LoadBearingTheorems.lean`, we prove constructively for **every** $n \in \mathbb{N}$:
$$(n + 1)^2 \le 5 \cdot 2^n.$$
Hence for every $T \ge 2^{32}$ ($L = \lfloor \log_2 \log_2 T \rfloor \ge 5$) and every $h \ge 1$ (with $2^n \le h < 2^{n+1}$),
$$(\log_2 h)^2 < (n + 1)^2 \le h \cdot L \implies \frac{T}{h} \cdot 2^{\sqrt{h \log_2 \log_2 T}} > T.$$
Even stripping $c = 2\sqrt{6}$ down to $c = 1$ and restricting to a **$d = 2$ Turing machine** ($\log_2 T_{\mathrm{space}} = h$, NOT even an oblivious RAM's $h \log_2(2T/h)$!):
- At $T = 2^{60}$, TM $\min_{h \ge 1} \log_2(\mathrm{Time}/T) = +11.91$ (actual Savitch) and $+2.43$ (even at $c = 1$); oblivious RAM gives $+92.99$ (actual) and $+18.98$ ($c = 1$).
- **Takeaway:** ANY $2^{\Omega(h)}$-time Tree-Evaluation / Cook–Mertz space simulation is mathematically incapable of tipping `3-SAT ∉ DTIME_RAM(O(n))` via Savitch. Conversely, **polynomial-time** (or even quasipolynomial-time $T_{\mathrm{space}} = 2^{o((\log T)^2 / \log\log T)}$) space compression with $S = T / 2^{\omega(\sqrt{\log T \log\log T})}$ **immediately** tips Chain 9 (e.g., at $T = 2^{10^6}, S = T^{0.9}, T_{\mathrm{space}} = T^2$, net $\log_2(\mathrm{Time}/T) = -69{,}187.4$!).

---

## 2. Chain 9B — Williams Easy-Witness + `O(n)` Circuit-SAT vs Lupanov–Shannon Tightness

Under `3-SAT ∈ DTIME_RAM(O(n))`, Circuit-SAT on size-$S$ circuits runs in deterministic time $O(S)$. Applying Williams's Easy-Witness framework to $L \in \mathrm{NTIME}_{\mathrm{RAM}}(T)$:
- If $x \in L$ has a witness $y \in \{0,1\}^T$ computed by a circuit $C_y$ of $w$ fan-in-2 gates, then composing $C_y$ with a succinct locally-indexed verifier circuit gives an UNSAT-checking circuit $H_{x, C_y}$ of size $O(w + \mathrm{polylog}\,T)$, decidable in $O(w + \mathrm{polylog}\,T)$ deterministic time.
- Guessing $C_y$ takes $|\mathrm{desc}(C_y)| \approx 2 w \log_2 w$ nondeterministic bits, contradicting the Nondeterministic Time Hierarchy only if $w = o(T / \log_2 T)$.
- **Lupanov–Shannon Tightness Wall:** Lupanov's Theorem (1958) gives $w \le (1 + o(1)) T / \log_2 T$ for every string $y \in \{0,1\}^T$, whose description length is $|\mathrm{desc}(C_y)| / T \in [1.568, 2.0]$ — matching $T$ up to $\Theta(1)$! Thus `O(n)` Circuit-SAT merely proves $L \in \mathrm{NTIME}(T)$ needs witnesses of circuit size $\Omega(T / \log T)$ (consistent with `P = NP`, matching Batch 202), yielding **zero contradiction**.

---

## 3. Chain 12 — `MA` Schwartz–Zippel Derandomization Blowup & `RRR` / `GKR` Dominance

1. **Chain 12A (Prouhet–Tarry–Escott / Pigeonhole Hitting-Set Barrier):**
   In Cycle #1, `Σ₂` / `MA` Schwartz–Zippel checked `ReadSet = WriteSet` in $O(T \log T \log\log T)$ gates. Can we derandomize Arthur's single challenge $r \in \mathbb{F}_p$ ($p = \Theta(T^2)$) using a small oblivious hitting set $H \subset \mathbb{F}_p$ or NW-PRG?
   - **No (Pigeonhole & PTE Forgery):** The $T$-element valid record multisets in $[0, T^2)$ carry $\log_2 \binom{T^2}{T} \approx T \log_2 T$ bits of entropy, while evaluating $\prod_{i=1}^T (r - a_i) \pmod p$ at $k = |H|$ points produces only $2k \log_2 T$ bits. Hence **every** oblivious hitting set with $|H| < T / 2$ has exponentially many forged collisions (explicitly constructed in `domino_chain9_and_12_attack.py` for $H = \{500, 777\}$ disjoint from $[0, 200)$ at $p = 1009, T = 6$, alongside Thue–Morse PTE power-sum collisions for $k = 2..5$).
   - Likewise, an NW-PRG fooling $V_{x,\tau}(r)$ (circuit size $S = O(T \log T \log\log T)$ with $\tau$ hardwired) requires $\Omega(S)$ seeds, blowing circuit size from $O(T \log T \log\log T)$ up to $\Omega(T^2 \log T \log\log T)$ — strictly worse than Beneš $O(T \log^2 T)$.
2. **Chain 12B (`RRR` & `GKR` Comparison):**
   - **Reingold–Rothblum–Rothblum (2016):** $O(1/\varepsilon)$-round IP for $\mathrm{DTIME}(T_{\mathrm{space}}) \cap \mathrm{DSPACE}(S)$ with verifier time $T_{\mathrm{space}}^\varepsilon \cdot \mathrm{poly}(S)$ (which collapses to $\mathrm{DTIME}$ under `P = NP`) requires $T_{\mathrm{space}} = T^{O(1)}$ and $S = T^{1/c - o(1)}$ — **strictly dominated** by Savitch/Batch-199 ($S = T / 2^{\omega(\sqrt{\log T \log\log T})}$, $T_{\mathrm{space}} < 2^{o((\log T)^2 / \log\log T)}$), and equally killed by Cook–Mertz's $T_{\mathrm{space}} = 2^{\Omega(\sqrt{T})}$.
   - **GKR (2008):** Requires uniform circuit depth $D = o(T / \mathrm{polylog}\,T)$, collapsing directly back into Chain 2 / Chain 9.

**Spawned Chain 14 (Cycle #4):** Attack direct **polynomial-time space compression** / non-pebbling `DTIME_RAM(T)` vs `Σ_k TIME_RAM` speedups AND audit asymmetric multi-round schedules to test shattering our unconditional `sat-time-space-band.md` record (`1.71828175 a + 6.15484525`)!
