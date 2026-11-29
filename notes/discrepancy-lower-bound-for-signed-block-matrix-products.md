# Static signings of block-rank binary matrix products cannot collapse the cross-characteristic network exponent to two

The cross-characteristic exact-network construction [signed-block-products-over-odd-characteristic.md](signed-block-products-over-odd-characteristic.md) evaluates the binary matrix-product indicator $G_d(A,B,C)=[AB=C\text{ over }\mathbb F_2]$ over every field of odd characteristic in volume $d^{11/5+o(1)}$. It applies a $b\times b$ rank-$r$ ($\lambda=\log_b r>2$) decomposition on a $B\times B$ grid ($B=b^j$, $Bm=d$), forming $M=r^jm^3$ Boolean products $(U_a)_{ih}(V_a)_{hk}(Z_a)_{ik}$, and balances two charges:

- the materialized transformed block tables, of size $O(r^jm^2)=O(d^2B^{\lambda-2})$, and
- the worst-case signed discrepancy $L$ of a static signing $s_{a,i,h,k}\in\{-1,+1\}$, bounded above by $O(d\sqrt M)=O(d^{5/2}B^{(\lambda-3)/2})$.

That note proved an $\Omega(d^{5/2})$ lower bound on static signings only for the **raw schoolbook triangles** ($B=1$, $M=d^3$), leaving open whether a tighter discrepancy analysis on the block-rank terms ($B>1$) could reduce the cross-characteristic network upper bound to $d^{2+o(1)}$.

**Theorem (Static-Signing Discrepancy Lower Bound for Block-Rank Products).** Fix any minimal (per-$V$-minimized, non-redundant) $b\times b$ matrix-multiplication rank decomposition over $\mathbb F_2$ of rank $r=b^\lambda$ ($\lambda\ge 2$), tensored $j$ times to grid side $B=b^j$ and inner block side $m=d/B$. Let $\mu=\max_\beta|\{a\in[r^j]:V_a=\beta\}|$ be the maximum $V$-form multiplicity (for Strassen's $2\times 2$ rank-$7$ decomposition, $\mu=1$; for every minimal base decomposition, $\mu\le B^2$). Then for **every** static signing $s_{a,i,h,k}\in\{-1,+1\}$ and **every** three two-bank correction functions $g_1(A,B),g_2(B,Z),g_3(A,Z):\{0,1\}^{2d^2}\to\mathbb R$, there exists an input triple $(A,B,Z)\in\{0,1\}^{3d^2}$ such that
$$
\left|\sum_{a=1}^{r^j}\sum_{i,h,k=1}^m s_{a,i,h,k}(U_a)_{ih}(V_a)_{hk}(Z_a)_{ik} - g_1(A,B) - g_2(B,Z) - g_3(A,Z)\right|
\ \ge\ \frac{m^{5/2}\sqrt{r^j}}{64\sqrt{3+\mu/m}}.
$$

**Corollary (Balancing Floor).** Because $\mu\le B^2$ and $B^2\le m$ at the balancing point $B=d^{1/(\lambda+1)}$ for every $\lambda\ge 2$, the minimum of the materialized-table charge $d^2B^{\lambda-2}$ and any static signing's discrepancy $\Omega(d^{5/2}B^{(\lambda-5)/2})$ is at least
$$
\Omega\!\left(d^{\,2+\frac{\lambda-2}{\lambda+1}}\right).
$$
In particular, no static signing of block-Strassen ($\lambda=\log_2 7$) can drop this trade-off below $d^{2+(\log_2 7-2)/(\log_2 7+1)}\approx d^{2.212}$, and even at $\lambda=9/4$ the floor is $d^{27/13}\approx d^{2.0769}>d^2$. Lowering the cross-characteristic network exponent to $2$ therefore requires either non-static (input-dependent) signings, avoiding materialization of the $r^jm^2$ transformed tables, or a different exact-network method.

Nothing here proves a lower bound on the exact-network volume of $G_d$ or on SAT time; it proves a lower bound on the static-signing discrepancy method used in the $d^{11/5}$ upper bound. [Cross-characteristic $d^{11/5}$ construction](signed-block-products-over-odd-characteristic.md) · [Route A technique ceiling](the-list-distinctness-technique-cannot-certify-more-than-n-log-n.md) · [Lean formalization](../lean/BlockRankSigningDiscrepancy.lean) · [Executable audit](../audits/block_rank_signing_discrepancy_audit.py)

## 1. Three-bank projection onto the Fourier character sum

Write $H(A,B,Z)=\sum_{a=1}^{r^j}\sum_{i,h,k=1}^m s_{a,i,h,k}(U_a)_{ih}(V_a)_{hk}(Z_a)_{ik}$ and $K=H-g_1-g_2-g_3$. Unlike raw schoolbook entries, a linear form $(U_a)_{ih}=\bigoplus_{(p,q)\in S_A(a)}A^{(p,q)}_{ih}$ can have **even** Hamming weight $|S_A(a)|$ (for instance $A_{00}\oplus A_{11}$ in Strassen), so flipping all bits of $A$ does not negate $(-1)^{(U_a)_{ih}}$.

Instead, define for any function $\Phi:\{0,1\}^{3d^2}\to\mathbb R$ its three-bank zero-mean projection:
$$
(\Pi_3\Phi)(A,B,Z) := \mathbb E_{A',B',Z'}\!\left[\mathrm{alt}_3(\Phi;A,A',B,B',Z,Z')\right],
$$
where $A',B',Z'$ are independent uniform matrices in $\{0,1\}^{d^2}$ and $\mathrm{alt}_3$ is the alternating 8-term sum over replacing each bank by its primed copy. As formalized in [BlockRankSigningDiscrepancy.lean](../lean/BlockRankSigningDiscrepancy.lean):

1. $|\Pi_3\Phi(A,B,Z)|\le 8\|\Phi\|_\infty$ (`alt3_bound`).
2. $\Pi_3 g_1=\Pi_3 g_2=\Pi_3 g_3=0$ identically (`alt3_kill_ab`, `alt3_kill_bz`, `alt3_kill_az`).
3. On any product $f(A)g(B)h(Z)$ (`alt3_product`), independence gives
   $$
   \Pi_3(f\cdot g\cdot h)(A,B,Z) = (f(A)-\mathbb E[f])(g(B)-\mathbb E[g])(h(Z)-\mathbb E[h]).
   $$

Each $(U_a)_{ih}$ is a nonzero $\mathbb F_2$-linear form on $A$, so $\mathbb E[(U_a)_{ih}]=1/2$ and $(U_a)_{ih}-1/2=-\tfrac12\chi_{S_A(a)}(X_{ih})$, where $X=(-1)^A\in\{-1,+1\}^{d^2}$ and $\chi_S(x)=\prod_{e\in S}x_e$. The same holds for $V_a$ and $Z_a$ with $Y=(-1)^B$ and $T=(-1)^Z$. Therefore,
$$
(\Pi_3 K)(A,B,Z) = (\Pi_3 H)(A,B,Z) = -\frac{1}{8}\,F(X,Y,T),
$$
where
$$
F(X,Y,T) := \sum_{a=1}^{r^j}\sum_{i,h,k=1}^m s_{a,i,h,k}\,\chi_{S_A(a)}(X_{ih})\,\chi_{S_B(a)}(Y_{hk})\,\chi_{S_Z(a)}(T_{ik}).
$$
Hence $\|K\|_\infty \ge \frac{1}{64}\|F\|_\infty$.

## 2. Independent $Y$-alignment and the fourth-moment bound

Group $F$ by inner coordinates $(h,k)\in[m]^2$ and distinct $V$-masks $\beta\in\mathcal B=\{S_B(a):a\in[r^j]\}$:
$$
F(X,Y,T) = \sum_{h,k=1}^m F_{hk}(X,Y_{hk},T), \qquad F_{hk}(X,Y_{hk},T) = \sum_{\beta\in\mathcal B} C_{\beta,h,k}(X,T)\,\chi_\beta(Y_{hk}),
$$
with $C_{\beta,h,k}(X,T)=\sum_{i=1}^m Z_{\beta,i}$ and $Z_{\beta,i}=\sum_{a:S_B(a)=\beta} s_{a,i,h,k}\chi_{S_A(a)}(X_{ih})\chi_{S_Z(a)}(T_{ik})$.

Because the $m^2$ slices $Y_{hk}\in\{-1,+1\}^{B^2}$ are disjoint across $(h,k)$, for any fixed $(X,T)$ we may choose each $Y_{hk}$ independently to maximize $F_{hk}(X,Y_{hk},T)$. By Parseval on $\{-1,+1\}^{B^2}$,
$$
\max_{Y_{hk}\in\{-1,+1\}^{B^2}} F_{hk}(X,Y_{hk},T) \ \ge\ \sqrt{W_{hk}}, \qquad W_{hk}:=\sum_{\beta\in\mathcal B} C_{\beta,h,k}(X,T)^2.
$$

Let $N_\beta=|\{a\in[r^j]:S_B(a)=\beta\}|$, so $\sum_\beta N_\beta=r^j$ and $\max_\beta N_\beta=\mu$. In a non-redundant rank decomposition over $\mathbb F_2$, all triples $(S_A(a),S_B(a),S_Z(a))$ are pairwise distinct, so for each fixed $\beta$ the $N_\beta$ pairs $(S_A(a),S_Z(a))$ are pairwise distinct. Consequently:

- The $m$ random variables $Z_{\beta,1},\ldots,Z_{\beta,m}$ are independent (they depend on disjoint rows $i=1,\ldots,m$ of $(X_{\cdot,h},T_{\cdot,k})$), mean-zero, and satisfy $\mathbb E[Z_{\beta,i}^2]=N_\beta$ and $|Z_{\beta,i}|\le N_\beta$, hence $\mathbb E[Z_{\beta,i}^4]\le N_\beta^3$.
- Therefore $\mathbb E[C_{\beta,h,k}^2]=mN_\beta$, giving $\mathbb E[W_{hk}]=mr^j$, and
  $$
  \mathbb E[C_{\beta,h,k}^4] = \sum_{i=1}^m\mathbb E[Z_{\beta,i}^4] + 3\sum_{i\ne i'}\mathbb E[Z_{\beta,i}^2]\mathbb E[Z_{\beta,i'}^2] \le mN_\beta^3 + 3m(m-1)N_\beta^2 \le (3m^2+m\mu)N_\beta^2.
  $$
- By Cauchy–Schwarz over pairs $(\beta,\beta')$,
  $$
  \mathbb E[W_{hk}^2] \le \left(\sum_{\beta\in\mathcal B}\sqrt{\mathbb E[C_{\beta,h,k}^4]}\right)^2 \le (3m^2+m\mu)\left(\sum_{\beta\in\mathcal B} N_\beta\right)^2 = (3m^2+m\mu)(r^j)^2.
  $$
- Applying Hölder's inequality $\mathbb E[W_{hk}]=\mathbb E[W_{hk}^{1/3}W_{hk}^{2/3}]\le(\mathbb E[\sqrt{W_{hk}}])^{2/3}(\mathbb E[W_{hk}^2])^{1/3}$ gives
  $$
  \mathbb E[\sqrt{W_{hk}}] \ \ge\ \frac{(\mathbb E[W_{hk}])^{3/2}}{\sqrt{\mathbb E[W_{hk}^2]}} \ \ge\ \frac{\sqrt{r^jm}}{\sqrt{3+\mu/m}}.
  $$

Summing over all $m^2$ pairs $(h,k)$ shows that some $(X,T)$ satisfies $\max_Y F(X,Y,T)\ge m^{5/2}\sqrt{r^j}/\sqrt{3+\mu/m}$, completing the proof.

**Why $\mu\le B^2$ always holds.** For a fixed $V$-form $\beta$ in a $b\times b$ base decomposition, the sum $\sum_{a:V_a=\beta}U_a(A)Z_a(Z)$ is a bilinear form on $\mathbb F_2^{b^2}\times\mathbb F_2^{b^2}$, whose rank is at most $b^2$. Minimizing each $V$-group in the base decomposition therefore enforces $N_\beta^{(1)}\le b^2$; tensoring $j$ times gives $\mu\le (b^2)^j=B^2$. At $B=d^{1/(\lambda+1)}$ with $\lambda\ge 2$, we have $B^2=d^{2/(\lambda+1)}\le d^{\lambda/(\lambda+1)}=d/B=m$ (`multiplicity_fits_block_side`), so $\mu/m\le 1$ and the denominator is at most $128$.

## 3. Proof status and reproduction

The algebraic identities (`alt3_kill_ab`, `alt3_kill_bz`, `alt3_kill_az`, `alt3_product`, `alt3_bound`) and exact rational exponent calculations (`balance_nine_fourths`, `multiplicity_fits_block_side`, `balanced_exponent_gt_two`) are checked in Lean 4 [BlockRankSigningDiscrepancy.lean](../lean/BlockRankSigningDiscrepancy.lean). The audit [block_rank_signing_discrepancy_audit.py](../audits/block_rank_signing_discrepancy_audit.py) verifies Strassen's $2\times 2$ decomposition ($\mu=1$, exact across all $4{,}096$ triples), checks $\Pi_3(H-g_1-g_2-g_3)=-F/8$ across all $4{,}096$ triples, exhausts all $128$ static signings of $2\times 2$ Strassen (every signing attains $\max|F|=7$), verifies the exact moments $E[W]=14$, $E[W^2]\le 3\cdot 14^2$, and $E[\sqrt W]\ge\sqrt{14/3}$ over all $65{,}536$ pairs at $m=2$, and tests $Y$-alignment at $m=2,4$.

From `audits/`:
```sh
python3 block_rank_signing_discrepancy_audit.py
```

From `lean/`:
```sh
lean BlockRankSigningDiscrepancy.lean
```
