# Explicit shared-bank landmark seed charts and the rigidity obstruction inside barrier (d)

The barrier consolidation [what-any-proof-of-superlinear-sat-time-must-get-past.md](what-any-proof-of-superlinear-sat-time-must-get-past.md) left one open question inside checkpoint barrier (d): whether shared-bank seed charts can be refuted on the linear-time permutation program $P$ of [checking-an-interval-against-a-seed-of-unknown-bits.md](checking-an-interval-against-a-seed-of-unknown-bits.md), where the landmark-decoder escape had been left as an unchecked sketch.

This note settles that escape completely and explains why refuting shared-bank charts for general linear-time programs hits Valiant's matrix-rigidity barrier:

1. **Exact worst-case degree-0 shared-bank chart for every permutation.** For **every** permutation $f\in S_m$ without exception (including all fixed-point, short-cycle, and multi-cycle structures) and any spacing $h\ge1$, a single shared landmark bank of strictly fewer than $2m/h$ pairs `(landmark, prev_landmark)` inverts $f^{-1}(y)$ in **at most $h$ evaluations of $f$** (exact cancellation $t+(d-t)=d\le h$, not $2h$). Setting $h=g=\lceil m^{1/3}\rceil$ yields an explicit degree-0 shared-bank seed chart covering **both** phases of Program $P$—and both the accepting $(2m+7)$-clause family and the rejecting $(4m+7)$-clause dual-Horn family—with total description length $O(m^{2/3}\log m)$ bits ($u=2/3$) and defect replay time $O(m^{2/3}\operatorname{polylog}m)$ ($v=2/3$, at most $g(h+1)$ probes to $f$ per gap).
2. **Linear shared-bank equivalence to Valiant matrix rigidity.** If one replaces permutation inversion by any linear-time computable linear map $B=GX$ ($G\in\mathbb F_2^{m\times m}$, $X\in(\mathbb F_2^w)^m$), a linear shared bank of $r$ words ($rw$ bits) plus $Q$ non-adaptive probes to $X$ per output row decodes $B$ **if and only if** $G=L+S$ with $\operatorname{rank}(L)\le r$ and every row of $S$ having Hamming weight at most $Q$. Thus refuting shared-bank charts at $u<1$, $\delta<1$ even for linear evaluators on linear-time linear transforms requires exhibiting a linear-time computable $(m^{1-\epsilon},m^{1-\epsilon})$-rigid matrix over $\mathbb F_2$.
3. **Contrast with the conditional SAT world.** Under the linear-SAT hypothesis $S\in\mathrm{DTIME}_{\mathrm{RAM}}(O(N))$, shared-bank charts *are* ruled out on the diagonal runs $S(F(x_n))$—non-constructively up to $s+q=\Omega(N/\log^{12}N)$ by [first-moment-snapshot-audits.md](first-moment-snapshot-audits.md) and constructively (with an explicit witness snapshot) up to $\max(e,d)<1/2$ by batched semantic refresh [semantic-refresh-and-explicit-avoidance-from-linear-sat.md](semantic-refresh-and-explicit-avoidance-from-linear-sat.md).

Nothing here proves a running-time lower bound for 3-SAT. It confirms the landmark escape on $P$ with an explicit construction, Lean proof, and executable audit, and locates the exact obstacle to refuting shared-bank charts unconditionally. [Lean proof](../lean/SharedBankCycleLandmarks.lean) · [Executable audit](../audits/shared_bank_landmark_seed_chart.py)

## 1. Worst-case cycle-landmark inversion in at most $h$ probes

Fix $m\ge1$, a permutation $f:\{0,\ldots,m-1\}\to\{0,\ldots,m-1\}$, and a spacing parameter $h\ge1$. Decompose $f$ into disjoint directed cycles.

- **Short cycles ($L\le h$).** Place **zero** landmarks.
- **Long cycles ($L>h$).** Write the cycle starting at its smallest vertex as $v_0,v_1,\ldots,v_{L-1}$ with $v_{j+1}=f(v_j)$ (indices mod $L$). Set $q=\lceil L/h\rceil\ge2$, place landmarks at $\ell_k=v_{kh}$ for $k=0,\ldots,q-1$, and store in a sorted shared table $\mathrm{Lmap}$ the $q$ pairs $(\ell_k,\ell_{(k-1)\bmod q})$.

Every consecutive landmark pair $(\ell_{(k-1)\bmod q},\ell_k)$ has forward cycle distance $d_k\in\{1,\ldots,h\}$ ($h$ for $k\ge1$, and $L-(q-1)h\in\{1,\ldots,h\}$ for $k=0$). For each long cycle $L>h$,
$$
h\cdot q = h\left\lfloor\frac{L+h-1}{h}\right\rfloor \le L+h-1 < 2L.
$$
Summing over all cycles (`totalLandmarks_bound` in [SharedBankCycleLandmarks.lean](../lean/SharedBankCycleLandmarks.lean)) yields $|\mathrm{Lmap}|\cdot h\le 2m$ (strictly $<2m$ whenever any long cycle exists), so $|\mathrm{Lmap}|<2m/h$ for **every** permutation $f\in S_m$.

**Inversion algorithm $\mathrm{invert}(y)$:**

1. If $y\in\mathrm{Lmap}$, set $u=\mathrm{Lmap}[y]$ and walk forward $u,f(u),\ldots$ until $f(\mathrm{cur})=y$; return $\mathrm{cur}$. Since the forward distance from $u$ to $y$ is $d\in\{1,\ldots,h\}$, this uses exactly $d\le h$ evaluations of $f$.
2. Otherwise, walk forward $x_0=y,x_1=f(y),\ldots$ for $t=1,\ldots,h$:
   - If $x_t=y$ (short cycle of length $t\le h$), return $x_{t-1}$ (`short_cycle_inverse`). This uses $t\le h$ evaluations of $f$.
   - If $x_t\in\mathrm{Lmap}$ (first landmark reached after $t$ steps), jump to $u=\mathrm{Lmap}[x_t]$ and walk forward until $f(\mathrm{cur})=y$; return $\mathrm{cur}$. Because no element of $\{y,f(y),\ldots,f^{t-1}(y)\}$ is a landmark, $u$ lies strictly before $y$ on the cycle at distance $d-t$ with $1\le d-t<d\le h$. By injectivity of $f$ (`landmark_jump_inverse`), $f^{d-t}(u)=y$, so the second walk takes $d-t$ evaluations of $f$.

In every branch the total number of evaluations of $f$ is at most $t+(d-t)=d\le h$ (`total_probes_cancel`), with $O(h\log m)$ binary-search steps in the sorted table $\mathrm{Lmap}$.

## 2. Degree-0 shared-bank chart for both phases of Program $P$

Recall Program $P$ of [checking-an-interval-against-a-seed-of-unknown-bits.md](checking-an-interval-against-a-seed-of-unknown-bits.md#3-ordinary-files-on-which-a-table-is-forced-and-a-second-program-whose-forced-memory-is-one-model) on a permutation $f\in S_m$:

- **Phase 1 ($i=0,\ldots,m-1$):** reads $B[f(i)]$ (which is $0$ on a permutation) and writes $B[f(i)]\leftarrow i+1$.
- **Phase 2 ($y=0,\ldots,m-1$):** reads $v=B[y]$ and verifies $1\le v\le m$ and $f(v-1)=y$, then accepts (or signals UNSAT in the dual-Horn $(4m+7)$-clause family).

Place cuts every $g$ loop iterations across both phases: Phase 1 cuts at $(1,0),(1,g),\ldots,(1,m)$ and Phase 2 cuts at $(2,0),(2,g),\ldots,(2,m)$. The single shared bank is $\mathrm{Lmap}$ (with spacing $h$). At **every** cut $(\mathrm{phase},\mathrm{idx})$, the degree-0 row evaluator (zero seed bits, $d=0$) answers cell $B[a]$ by computing $\mathrm{pos}=\mathrm{invert}(a)$ and returning:
$$
B_{\mathrm{phase},\mathrm{idx}}[a] =
\begin{cases}
\mathrm{pos}+1 & \text{if }\mathrm{phase}=1\text{ and }\mathrm{pos}<\mathrm{idx},\\
0 & \text{if }\mathrm{phase}=1\text{ and }\mathrm{pos}\ge\mathrm{idx},\\
\mathrm{pos}+1 & \text{if }\mathrm{phase}=2.
\end{cases}
$$

**Verification of all interval identities:**

- At cut $(1,0)$, $\mathrm{pos}\ge0$ always, so $B_{1,0}[a]=0$ matches the zero-initialized memory.
- Across a Phase-1 gap $[i_0,i_1]$ ($i_1-i_0\le g$), each iteration $i\in[i_0,i_1)$ sets $a=f(i)$, so $\mathrm{invert}(a)=i\ge i_0$, hence the entry cell $B_{1,i_0}[a]$ is $0$ and the gap writes $i+1$. At exit, every cell $a$ with $\mathrm{pos}<i_0$ retains $\mathrm{pos}+1$, every cell with $i_0\le\mathrm{pos}<i_1$ is overwritten with $\mathrm{pos}+1$, and every cell with $\mathrm{pos}\ge i_1$ remains $0$—matching $B_{1,i_1}[a]$ identically.
- At the handoff $(1,m)\to(2,0)$, $\mathrm{pos}<m$ holds for every $a$, so $B_{1,m}[a]=B_{2,0}[a]=\mathrm{pos}+1$.
- Across every Phase-2 gap $[y_0,y_1]$, no cells are written and every checked cell satisfies $f(B_{2,y_0}[y]-1)=f(\mathrm{invert}(y))=y$.

**Exact costs at $h=g=\lceil m^{1/3}\rceil$:**

- Shared bank $\mathrm{Lmap}$: at most $\lfloor 2m/h\rfloor$ pairs, occupying $O(m^{2/3}\log m)$ bits.
- Cut list (at most $2\lceil m/g\rceil+2$ cuts): $O(m^{2/3}\log m)$ bits.
- Defect replay of any gap: at most $g$ reads of $B$ plus $g$ direct lookups of $f$ (and at most $2$ evaluations of $B$ for the challenged endpoint cell), costing at most $g(h+1)+2h=O(m^{2/3})$ probes to $f$ and $O(m^{2/3}\operatorname{polylog}m)$ native RAM steps.

Thus $u=2/3<1$ and $v=2/3<1$ simultaneously on **every** permutation $f\in S_m$ for both the accepting and rejecting families. The audit [shared_bank_landmark_seed_chart.py](../audits/shared_bank_landmark_seed_chart.py) exhaustively verifies every interval identity on all $5!=120$ permutations of $S_5$ across all $h\in\{1,\ldots,5\}$, as well as worst-case cycle structures (fixed points, $2$-cycles, single $m$-cycle) and random permutations through $m=512$.

## 3. Why refuting shared-bank charts for general linear-time programs meets matrix rigidity

Since Program $P$ admits a $(u=2/3,v=2/3)$ shared-bank chart, refuting shared-bank charts unconditionally (in the spirit of barrier (d)) would require replacing $f^{-1}$ by another linear-time computable table $B=F(X)$ that admits **no** shared bank of $s=m^{1-\epsilon}w$ bits with $Q=m^{1-\epsilon}$ probes per lookup.

For linear maps $B=GX$ ($G\in\mathbb F_2^{m\times m}$, $X\in(\mathbb F_2^w)^m$), this connects directly to **Valiant's matrix rigidity**:

**Proposition.** Fix $G\in\mathbb F_2^{m\times m}$ and integers $r,Q\ge0$. There exists a linear shared bank $M_{\mathrm{bank}}\in\mathbb F_2^{r\times m}$ (storing $r$ linear combinations $M_{\mathrm{bank}}X$ of $X$, i.e., $rw$ bits) together with a linear row evaluator that computes each output word $(GX)_y$ by reading $M_{\mathrm{bank}}X$ and probing at most $Q$ words of $X$ **if and only if** $G$ admits a decomposition $G=L+S$ over $\mathbb F_2$ with $\operatorname{rank}(L)\le r$ and every row of $S$ having Hamming weight at most $Q$.

*Proof.* ($\Rightarrow$) For each row $y$, the linear evaluator computes $(GX)_y = a_y^{\mathsf T}(M_{\mathrm{bank}}X) + s_y^{\mathsf T}X$ where $a_y\in\mathbb F_2^r$ and $|\operatorname{supp}(s_y)|\le Q$. Stacking the rows gives $G=AM_{\mathrm{bank}}+S$, with $\operatorname{rank}(AM_{\mathrm{bank}})\le r$ and row weights of $S$ at most $Q$. ($\Leftarrow$) Factor any rank-$\le r$ matrix $L$ as $L=AM_{\mathrm{bank}}$ with $M_{\mathrm{bank}}\in\mathbb F_2^{r\times m}$; storing $M_{\mathrm{bank}}X$ lets row $y$ read $a_y^{\mathsf T}(M_{\mathrm{bank}}X)$ from the bank and add $s_y^{\mathsf T}X$ using at most $Q$ probes to $X$. $\square$

Consequently, any unconditional proof that some explicit $O(m)$-step linear-time linear transform $G$ defeats linear shared-bank charts with $r=m^{1-\epsilon}$ and $Q=m^{1-\epsilon}$ would give an explicit $(m^{1-\epsilon},m^{1-\epsilon})$-rigid matrix over $\mathbb F_2$ computable by an $O(m)$-gate linear circuit—exceeding the classic open rigidity threshold of Valiant (1977) for superlinear log-depth linear circuits. (By contrast, information-theoretic counting on $f^{-1}$ or on expander codes gives only the product bound $(s+2)(Q+1)=\Omega(m)$, which leaves $u=2/3,\delta=1/3$ untouched.)

## 4. Reproducing the checks

From `audits/`:
```sh
python3 shared_bank_landmark_seed_chart.py
```

From `lean/`:
```sh
lean SharedBankCycleLandmarks.lean
```
