# Semantic refresh of patched memory trees and almost-everywhere range avoidance under linear SAT

Assume one fixed deterministic logarithmic-word RAM $S$ decides proper DIMACS 3-SAT in worst-case time $O(N)$ with unrestricted writable memory. Combining Korten's J-tree simulation with Fortnow's single-input complementary-time diagonal yields three sharp conditional theorems and one structural barrier:

1. **Almost-everywhere range avoidance for arbitrary poly-time stretch-2 decompressors.** For every uniform deterministic decompressor $D=\{D_W:\{0,1\}^W\to\{0,1\}^{2W}\}$ computable in time $O(W^d)$ ($d\ge1$, with no space restriction beyond its time) and every fixed integer $K\ge1$, there is a deterministic polynomial-time RAM algorithm $A_K(1^W)$ running in time $O(W^{K+2d+4}\operatorname{polylog}W)$ that outputs $W^K$ **pairwise distinct certified non-images** $e_1,\ldots,e_{W^K}\in\{0,1\}^{2W}\setminus\operatorname{Im}(D_W)$ for **every** sufficiently large $W$ (almost everywhere, not merely infinitely often). In particular, under linear SAT, optimal-size hard truth tables ($\Omega(2^m/m)$ gates), large primes, and distinct non-images of any uniform arithmetic decoder are deterministically constructible in polynomial time at every large length.
2. **Universal alias adversary separating greedy local J-tree updates from semantic refresh.** At every tree depth $d\ge3$, there is an explicit decompressor $D_d$ with $O(2^d)$ public seeds such that every even one-hot array $e_{2m}$ and the all-zero array admit exact unpatched public roots (zero rule repairs and zero leaf repairs), yet **every** stateless (even height-indexed) local pair compressor $C_h:\{0,1\}^{2W}\to\{0,1\}^W$ emits at least $2^{d-1}-1$ distinct extension rules on the $2^d$ single-bit writes $e_{2m}\leftrightarrow 0$.
3. **Batched semantic refresh for patched approximate memory trees.** For any uniform memory decoder $\mathrm{Dec}(\sigma,a)$ with description length $|\sigma|\le N^e$, single-address lookup time $T_{\mathrm{Dec}}\le N^d$, and $\max(e,d)<1/2$—in particular, patched approximate J-trees $(r,P,R)$ with $p$ arbitrary shared sparse rule repairs and $b$ leaf repairs—batched semantic refresh with write buffer $B=\lceil|\sigma|+T_{\mathrm{Dec}}\rceil$ cancels $B$ in total refresh time and runs in time $N^{1+\max(e,d)+o(1)}$ and space $N^{\max(e,d)+o(1)}$. On the single explicit diagonal run $S(F(x_n))$, it must fail at every sufficiently large length and deterministically outputs a compact $N^{\max(e,d)+o(1)}$-bit witness $(t,\sigma_{\mathrm{prev}},\mathrm{Buf})$ of an actual memory snapshot $M_t\notin\operatorname{Im}(\mathrm{Dec})$, immune to aliases.
4. **Self-diagonalization exponent-gap barrier.** Plugging a universal time-$T_D(W)$ decompressor into Korten's J-tree + Fortnow's diagonal can never directly contradict linear SAT: beating Fortnow's $H^2$ ceiling forces $T_D(W)<H$, so running the $H$-step simulator to produce a non-image always takes $T_A(W)\ge H\cdot T_D(W)>T_D(W)$, for every time bound $T_D$ (polynomial or superpolynomial).

None of these results proves an unconditional superlinear lower bound for 3-SAT. They map the exact power and exact ceiling of compressed-memory J-tree simulations under the linear-SAT hypothesis. [Korten, CCC 2022, Sections 4–5](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2022.37) · [Earlier low-space polynomial-stretch avoidance](whole-output-avoidance-from-hard-table-blocks.md) · [Lean formalization](../lean/PatchedMemoryTreeRefresh.lean) · [Audits](../audits/universal_alias_and_batched_refresh_audit.py) · [Original alias and refresh check](../audits/semantic_refresh_of_a_patched_memory_tree.py)

## 1. Almost-everywhere range avoidance from linear SAT

Let $D=\{D_W:\{0,1\}^W\to\{0,1\}^{2W}\}$ be computable by a fixed deterministic RAM in time $T_D(W)=O(W^d)$, $d\ge1$. Using the assumed linear-time SAT solver $S$, build a deterministic compressor $C_W:\{0,1\}^{2W}\to\{0,1\}^W\cup\{\bot\}$: to invert $e\in\{0,1\}^{2W}$, compile the bounded deterministic predicate "$D_W(y)=e$ and $y$ extends prefix $\pi$" into a proper DIMACS 3-SAT formula of bit length $O(T_D(W)\operatorname{polylog}W)$ and run $W+1$ binary-search calls to $S$. This takes time $T_C(W)=O(W\cdot T_D(W)\operatorname{polylog}W)=O(W^{d+1}\operatorname{polylog}W)$ and space $O(T_D(W)\operatorname{polylog}W)$.

Fix a rational $\epsilon>0$ with $(2d+2)\epsilon<1$ (for instance $\epsilon=1/(2d+3)$). Define one fixed deterministic RAM program $\mathrm{Sim}$ that takes any proper 3-SAT formula $\Phi$ of length $N$, sets $W=\lfloor N^\epsilon\rfloor$ and depth $k=\lceil\log_2(CN+2)\rceil$ (where $CN$ bounds the steps and touched addresses of $S$ on $N$-bit files), and simulates $S(\Phi)$ via Korten's deterministic J-tree (Lemmas 23, 25, 26 of Korten CCC 2022) using $(C_W,D_W)$:

- Each memory read traverses $k$ levels of $D_W$ in time $O(k\cdot T_D(W))$.
- Each memory write runs Korten's `Find` in time $O(k\cdot(T_D(W)+T_C(W)))=O(k\cdot W^{d+1}\operatorname{polylog}W)$.
- If `Initialize` or `Find` ever encounters $e\in\{0,1\}^{2W}\setminus\operatorname{Im}(D_W)$, $\mathrm{Sim}$ halts immediately in a distinguished abort state $\mathsf{FAIL}\langle e\rangle$.
- If no call fails, $\mathrm{Sim}$ terminates normally with the exact verdict $S(\Phi)$ in time $T_{\mathrm{Sim}}(N)=N^{1+(d+1)\epsilon+o(1)}$ and space $S_{\mathrm{Sim}}(N)=N^{d\epsilon+o(1)}$.

Now embed $\mathrm{Sim}$ in Fortnow's single-input complementary-time diagonal. Let $L_{\mathrm{diag}}\in\mathrm{NTIME}[H(n)]\setminus\mathrm{coNTIME}[o(H(n))]$ with $H(n)=n^2$ be the universal complementary diagonal: on a self-delimiting input $x=\langle M\rangle 10^{n-|\langle M\rangle|-1}$, $L_{\mathrm{diag}}(x)=1$ iff the co-nondeterministic RAM $M(x)$ has a rejecting branch halting within $H(n)/\log(n+2)$ steps. Let $F(x)$ be the locally explicit proper DIMACS 3-SAT encoding of "$x\in L_{\mathrm{diag}}$" of bit length $N(n)=\Theta(H(n)\log^r H(n))$, whose packed words are computable from $x$ in $\operatorname{polylog}n$ time. [Packed RAM reduction and complementary diagonal](packed-band-transfer.md) · [Physical rendering](alternation-dichotomy-for-dimacs-sat.md)

Construct one fixed co-nondeterministic RAM $\mathrm{CoN}$ on input $x$ of length $n$:

1. Set $c=1+(d+1)\epsilon$, $b=d\epsilon$, $z=(c-b)/2$, and $K_{\mathrm{seg}}=\lceil H^z\rceil$.
2. Universally guess a candidate checkpoint list $\mathcal C=(C_0,C_1,\ldots,C_{K_{\mathrm{seg}}})$ for $\mathrm{Sim}(F(x))$, each serialized checkpoint of size $H^{b+o(1)}$, with $C_0$ the canonical initial state and $C_{K_{\mathrm{seg}}}$ a **normal** rejecting halt (distinct from $\mathsf{FAIL}\langle e\rangle$).
3. Construct the existential defect formula $G(x,\mathcal C)$ asking: "Is $\mathcal C$ malformed, or does there exist a segment $i\in\{1,\ldots,K_{\mathrm{seg}}\}$ whose deterministic replay of $\mathrm{Sim}(F(x))$ from $C_{i-1}$ for $\lceil T_{\mathrm{Sim}}/K_{\mathrm{seg}}\rceil$ steps fails to match $C_i$?" The size of $G(x,\mathcal C)$ is $H^{\max(b+z,c-z)+o(1)}=H^{(c+b)/2+o(1)}$.
4. Run the assumed linear-time SAT solver $S$ deterministically on $G(x,\mathcal C)$, accepting iff $S(G(x,\mathcal C))=\mathsf{SAT}$.

Notice that $S$ (not $\mathrm{Sim}$) evaluates $G(x,\mathcal C)$, so step 4 never aborts and takes deterministic time $H^{(c+b)/2+o(1)}$. Because $(c+b)/2=(1+(2d+1)\epsilon)/2<1$, every branch of $\mathrm{CoN}(x)$ halts in $o(H/\log n)$ steps.

Evaluate $\mathrm{CoN}$ on its own explicit padded prefix $x_n=\langle\mathrm{CoN}\rangle 10^{n-|\langle\mathrm{CoN}\rangle|-1}$. At every sufficiently large $n$, $L_{\mathrm{diag}}(x_n)=1\iff\mathrm{CoN}(x_n)$ rejects. Suppose $\mathrm{Sim}(F(x_n))$ did **not** hit $\mathsf{FAIL}\langle e\rangle$:

- If $L_{\mathrm{diag}}(x_n)=1$, then $F(x_n)$ is satisfiable, so $\mathrm{Sim}(F(x_n))$ ends in a normal accepting state. Hence no valid normal-rejecting checkpoint list exists, $S(G(x_n,\mathcal C))=\mathsf{SAT}$ for every $\mathcal C$, and $\mathrm{CoN}(x_n)$ accepts—contradiction.
- If $L_{\mathrm{diag}}(x_n)=0$, then $F(x_n)$ is unsatisfiable, so $\mathrm{Sim}(F(x_n))$ ends in a normal rejecting state within its time and space bounds. Its true checkpoint list $\mathcal C^*$ has no defect, so $S(G(x_n,\mathcal C^*))=\mathsf{UNSAT}$, and $\mathrm{CoN}(x_n)$ rejects on branch $\mathcal C^*$—contradiction.

Therefore $\mathrm{Sim}(F(x_n))$ **must** halt with $\mathsf{FAIL}\langle e\rangle$ for **every** sufficiently large $n$. Moreover, because $2\epsilon<1$ and $N(n)=\Theta(n^2\log^r n)$ satisfies $N(n+1)^\epsilon-N(n)^\epsilon=O(n^{2\epsilon-1}\log^{r\epsilon}n)\to0$, the integer sequence $W(n)=\lfloor N(n)^\epsilon\rfloor$ increases by at most $1$ per step for all large $n$, so it hits **every** sufficiently large integer $W$. Given $1^W$, compute the least $n$ with $\lfloor N(n)^\epsilon\rfloor=W$ (so $n=O(W^{1/(2\epsilon)})$) and run $\mathrm{Sim}(F(x_n))$ to obtain a certified $e\in\{0,1\}^{2W}\setminus\operatorname{Im}(D_W)$ in deterministic time $O(W^{(1+(d+1)\epsilon)/\epsilon}\operatorname{polylog}W)=\mathrm{poly}(W)$.

### Extracting $W^K$ genuinely distinct non-images without tag-bit artifacts

To produce $p=W^K$ pairwise distinct non-images of $D_W:\{0,1\}^W\to\{0,1\}^{2W}$ (with no artificial tag bit in the codomain), combine the single-non-image avoider with Korten's Lemma 15 stretch amplification:

Given $j<W^K$ already-found distinct non-images $e_1,\ldots,e_j\in\{0,1\}^{2W}\setminus\operatorname{Im}(D_W)$ (where $j<2^W$ for large $W$), define the padded map $G_j:\{0,1\}^{W+1}\to\{0,1\}^{2W}$ by $G_j(0\Vert y)=D_W(y)$ and $G_j(1\Vert\mathrm{idx})=e_{\mathrm{idx}+1}$ (defaulting to $e_1$ for $\mathrm{idx}\ge j$). For $W\ge5$, three iterations of expanding the top $W+1$ bits via $G_j$ turn a $(2W+2)$-bit seed into $5W-1\ge4W+4$ bits; truncating to the top $4W+4$ bits yields a stretch-2 decompressor $H_j:\{0,1\}^{2W+2}\to\{0,1\}^{4W+4}$ computable in time $O(T_D(W)+jW)$. Passing the explicit list $(e_1,\ldots,e_j)$ as a parameter (size $O(W^{K+1})$) and choosing $\epsilon=1/(K+2d+4)$ gives a deterministic non-image $z\in\{0,1\}^{4W+4}\setminus\operatorname{Im}(H_j)$. Padding $z$ with $W-5$ trailing zeros and inverting the three $G_j$-steps backwards via $C_W$ and lookup in $\{e_1,\ldots,e_j\}$ must fail at one of the three steps, exposing a certified $e_{j+1}\in\{0,1\}^{2W}\setminus(\operatorname{Im}(D_W)\cup\{e_1,\ldots,e_j\})$. Repeating $W^K$ times (or maintaining a patched table directly when $D_W$ has codomain $\{0,1\}^{2W+2}$) yields $W^K$ genuinely distinct non-images of $D_W$ in deterministic time $\mathrm{poly}(W)$.

Compared with Korten (CCC 2022, Theorem 31), which obtains infinitely-often avoidance from an unproved exponential-time RAM time–space hypothesis by enumerating all $2^n$ inputs $x$, using Fortnow's single explicit diagonal input $x_n$ under linear SAT gives **almost-everywhere** polynomial-time avoidance without enumerating $\{0,1\}^n$. Compared with the earlier conditional avoider [whole-output-avoidance-from-hard-table-blocks.md](whole-output-avoidance-from-hard-table-blocks.md), which requires polynomial stretch $n^{\epsilon^2}\to n^\epsilon$ and low-space $O(n^{\epsilon^2})$ evaluators, the J-tree construction works at minimal stretch $W\to2W$ (or $W\to W+1$) and for **arbitrary** polynomial-time decompressors (optimal $\Omega(2^m/m)$-gate truth tables, large primes, arithmetic decoders).

## 2. The universal alias adversary

When a J-tree simulation patches missing pairs $(u,v)\notin\operatorname{Im}(D)$ on the fly using a shared extension table $P$, greedy bottom-up updates (`Find`) can fail dramatically because of **aliases**—multiple public preimages of the same child pair, only one of which has a valid parent in $\operatorname{Im}(D)$.

The audit [semantic_refresh_of_a_patched_memory_tree.py](../audits/semantic_refresh_of_a_patched_memory_tree.py) exhibited an adversary against minimum-key tie-breaking where greedy emits $2^{d+1}-4$ extension rules on one-hot arrays even though every snapshot has an exact unpatched public root. Here we strengthen this to beat **every** stateless (even height-indexed) local pair compressor $C_h$ simultaneously.

**Theorem (Universal Alias Adversary).** For every depth $d\ge3$, there is an explicit decompressor $D_d$ on $O(2^d)$ public keys ($W=d+O(1)$ bits) such that:

1. The all-zero array $0^{2^d}$ and every even one-hot array $e_{2m}$ ($0\le m<2^{d-1}$) admit an **exact unpatched public root** ($0$ extension rules, $0$ leaf repairs).
2. For **every** stateless (possibly height-indexed) local pair compressor $C_h$ that maps each pair in $\operatorname{Im}(D_d)$ to some public preimage and assigns any pair outside $\operatorname{Im}(D_d)$ a fresh extension key in a shared dictionary $P$, executing the $2^d$ single-bit writes `write(2m, 1); write(2m, 0)` for $m=0,\ldots,2^{d-1}-1$ emits at least $2^{d-1}-1$ pairwise distinct extension rules (at least $2^{h-2}$ distinct extension rules at every height $h\in\{2,\ldots,d\}$).

*Construction and proof.* Fix public keys $0\mapsto(0,0)$ (all-zero subtree), $1\mapsto(0,0)$ (leaf $1$), two distinct height-1 aliases $a_L=2,a_R=3$ both mapping to $(1,0)$, and two height-2 parents $b_L=4\mapsto(a_L,0)$ (encoding $[1,0,0,0]$) and $b_R=5\mapsto(0,a_R)$ (encoding $[0,0,1,0]$). Crucially, neither $(a_R,0)$ nor $(0,a_L)$ lies in $\operatorname{Im}(D_d)$. For heights $h=3,\ldots,d$, each block $j\in\{0,\ldots,2^{h-2}-1\}$ and parity $t\in\{L,R\}$ receives a unique public key $\mathrm{reg}[h,j,t]$ built recursively from $b_L$ and $b_R$ paired with $0$.

Let $c=C_1(1,0)$. Because no public key has both $(c,0)$ and $(0,c)$ in $\operatorname{Im}(D_d)$ (`universal_height2_conflict` in [PatchedMemoryTreeRefresh.lean](../lean/PatchedMemoryTreeRefresh.lean)), either $(c,0)\notin\operatorname{Im}(D_d)$ or $(0,c)\notin\operatorname{Im}(D_d)$. In the first case, every write at $4m$ ($0\le m<2^{d-2}$) produces an extension key at height $2$. Because public keys only have public children, any ancestor of an extension key must itself be an extension key (`ext_descendant_forces_ext_root`). At each height $h\in\{2,\ldots,d\}$, the $2^{h-2}$ one-hot subarrays of length $2^h$ with their $1$ at a position $\equiv0\pmod4$ are pairwise distinct, so their roots at height $h$ must be pairwise distinct (`distinct_semantics_implies_distinct_roots`). Summing over $h=2,\ldots,d$ gives $\sum_{h=2}^d 2^{h-2}=2^{d-1}-1$ distinct extension keys (`aliasExtensionSum_eq`). The case $(0,c)\notin\operatorname{Im}(D_d)$ is symmetric on positions $4m+2$.

The Python audit [universal_alias_and_batched_refresh_audit.py](../audits/universal_alias_and_batched_refresh_audit.py) verifies this exact count ($3,7,15,31,63,127$ for $d=3,\ldots,8$) under every valid public choice $c\in\{2,3\}$ (and $2^d-1$ if $c$ fails at height $1$).

## 3. Batched semantic refresh for patched approximate memory trees

To eliminate alias failures completely, replace local bottom-up `Find` with **batched semantic refresh**, which applies to any uniform deterministic memory decoder $\mathrm{Dec}(\sigma,a)$ taking a descriptor $\sigma\in\{0,1\}^S$ and an address $a\in\{0,1\}^k$ and returning a $w$-bit word in time $T_{\mathrm{Dec}}$.

In particular, a **patched approximate J-tree** $(r,P,R)$ with root $r\in\{0,1\}^W$, a shared sparse table $P$ of at most $p$ arbitrary binary extension rules (allowing arbitrary DAG sharing across heights, since fixed depth $k$ guarantees termination), and a sparse map $R$ of at most $b$ leaf repairs is a uniform memory decoder with:
$$
S = O\bigl((p+1)W + b\log N\bigr), \qquad T_{\mathrm{Dec}} = O\bigl(k\cdot(T_D(W)+\log(p+2)) + \log(b+2)\bigr).
$$

**Batched refresh algorithm.** Maintain a current descriptor $\sigma\in\{0,1\}^S$ and a sorted write buffer $\mathrm{Buf}$ of at most $B=\lceil S+T_{\mathrm{Dec}}\rceil$ pairs `(address, value)`:

- On a read of $a$, search $\mathrm{Buf}$ in $O(\log B)$ steps; if absent, evaluate $\mathrm{Dec}(\sigma,a)$ in $T_{\mathrm{Dec}}$ steps.
- On a write $(a,v)$, insert/update $(a,v)$ in $\mathrm{Buf}$.
- Whenever $|\mathrm{Buf}|=B$ (at most $T/B$ times across a $T$-step run), perform a **semantic refresh**: ask via $S$ whether there exists $\sigma'\in\{0,1\}^S$ such that
  $$
  \forall a\in\{0,1\}^k,\qquad \mathrm{Dec}(\sigma',a) = (\mathrm{Buf}\oplus\mathrm{Dec}(\sigma))(a).
  $$
  The inner $\forall a$ check compiles to a proper 3-SAT formula of size $O((S+B\log N+T_{\mathrm{Dec}})\operatorname{polylog}N)$ decided deterministically by $S$; wrapping the outer $\exists\sigma'$ (with prefix $\pi$ fixed) into a second proper 3-SAT formula of the same asymptotic size and running $S+1$ binary-search calls to $S$ finds the lexicographically least valid $\sigma'$ in time $O(S\cdot(S+B\log N+T_{\mathrm{Dec}})\operatorname{polylog}N)$ and space $O((S+B\log N+T_{\mathrm{Dec}})\operatorname{polylog}N)$.
- If no such $\sigma'$ exists, halt immediately and output $(t,\sigma,\mathrm{Buf})$. By `failed_refresh_certifies_nonimage` in [PatchedMemoryTreeRefresh.lean](../lean/PatchedMemoryTreeRefresh.lean), $(t,\sigma,\mathrm{Buf})$ is an exact, compact description of the actual memory snapshot $M_t$, certified to lie outside $\operatorname{Im}(\mathrm{Dec})$ (for patched approximate J-trees, at Hamming distance $>b$ from every $p$-rule-patched J-tree $D_P^k[r]$).

**Exact $B$-cancellation and threshold.** Because $B=\lceil S+T_{\mathrm{Dec}}\rceil$, the $T/B$ refreshes cost
$$
\frac{T}{B}\cdot O\bigl(S\cdot B\operatorname{polylog}N\bigr) = O(T\cdot S\operatorname{polylog}N),
$$
with $B$ cancelling identically. Adding the $O(T\cdot(T_{\mathrm{Dec}}+\log B))$ read/write cost gives total time $T_{\mathrm{Sim}}=O(T\cdot(S+T_{\mathrm{Dec}})\operatorname{polylog}N)$ and total space $S_{\mathrm{Sim}}=O((S+T_{\mathrm{Dec}})\operatorname{polylog}N)$.

Setting $S\le N^e$ and $T_{\mathrm{Dec}}\le N^d$ gives $c=1+\max(e,d)$ and $b=\max(e,d)$. Plugging this simulator into the Fortnow single-input diagonal $\mathrm{CoN}(x_n)$ of Section 1 yields $(c+b)/2=1/2+\max(e,d)<1$ whenever $\max(e,d)<1/2$. Therefore:

**Theorem (Explicit Semantic Snapshot Avoidance).** Assume $S$ decides 3-SAT in $O(N)$ RAM time. For every uniform memory decoder $\mathrm{Dec}$ with $|\sigma|\le N^e$, $T_{\mathrm{Dec}}\le N^d$, and $\max(e,d)<1/2$, batched semantic refresh on the explicit diagonal file $F(x_n)$ must fail for every sufficiently large $n$, deterministically outputting in time $N^{1+\max(e,d)+o(1)}$ and space $N^{\max(e,d)+o(1)}$ a compact witness $(t,\sigma_{\mathrm{prev}},\mathrm{Buf})$ of an actual memory snapshot $M_t\notin\operatorname{Im}(\mathrm{Dec})$.

### Contrast with non-constructive snapshot windows

In [first-moment-snapshot-audits.md](first-moment-snapshot-audits.md), committing read replies inside a segment and challenging a single lookup pushes the **non-constructive** existence of a hard snapshot window (of length $\Omega(N/\log^8 N)$) all the way to $S+T_{\mathrm{Dec}}=\Omega(N/\log^{12}N)$ (exponent $1$, which also covers patched approximate J-trees $(r,P,R)$). Batched semantic refresh pays the lower exponent ceiling $\max(e,d)<1/2$ because deterministic binary self-reduction spends $S$ calls per refresh, and in exchange produces a **deterministic explicit witness** $(t,\sigma_{\mathrm{prev}},\mathrm{Buf})$ of an actual unrepresentable snapshot at every sufficiently large diagonal length.

## 4. Why self-diagonalization cannot refute linear SAT here

It is natural to ask whether choosing $D_W:\{0,1\}^W\to\{0,1\}^{2W}$ to be a **universal time-$T_D(W)$ decompressor** (interpreting $y$ as a short program + length and running it for $T_D(W)$ steps to output $2W$ bits) yields a contradiction: if $A(1^W)$ ran in time $\le T_D(W)$, then $A(1^W)\in\operatorname{Im}(D_W)$ would contradict $A(1^W)\notin\operatorname{Im}(D_W)$.

This fails for **every** time bound $T_D(W)$—polynomial, subexponential, or superpolynomial—by a one-line inequality (`self_diag_barrier` in [PatchedMemoryTreeRefresh.lean](../lean/PatchedMemoryTreeRefresh.lean)):

- The Fortnow diagonal contradiction requires the simulator $\mathrm{Sim}$ on $H$-step runs to beat $H^2$ time (even at zero space, $c<2$).
- Because $\mathrm{Sim}$ evaluates $D_W$ across $H$ steps, $H\cdot T_D(W)<H^2$, which forces $T_D(W)<H$.
- Consequently, executing $\mathrm{Sim}$ on $F(x_n)$ to output a non-image always takes time $T_A(W)\ge H\cdot T_D(W)>T_D(W)$, strictly outside $D_W$'s simulation budget.

Likewise, on locally explicit SAT files $F(x_n)$, linear SAT is consistent with hard memory snapshots and hard chronological work-read logs because linear SAT itself implies linear-time generation of hard truth tables from unary input [output-linear-hard-tables.md](output-linear-hard-tables.md) and near-maximal circuit complexity of the indexed work-read log [indexing-a-work-read-on-the-two-diagonal-sat-runs.md](indexing-a-work-read-on-the-two-diagonal-sat-runs.md). To turn compressed-memory trees into an unconditional lower bound for 3-SAT, one would need a memory representation that *every* linear-time SAT solver (or every linear-time RAM) provably admits on locally explicit SAT files—which remains open.

## 5. Three standard tests and scope

- **(a) Fast solver on the hard family?** Not applicable to an unconditional lower bound; all avoidance and snapshot-hardness theorems in Sections 1 and 3 are conditional on $S\in\mathrm{DTIME}_{\mathrm{RAM}}(O(N))$, and the hard file is Fortnow's diagonal $F(x_n)$ for $\mathrm{CoN}$.
- **(b) Same bound for an easy language?** No: Sections 1 and 3 require $S$ to decide the 3-SAT compilations of $D_W$-inversion, semantic refresh, and the defect verifier $G(x,\mathcal C)$; 2-SAT cannot encode these. Section 2 (universal alias adversary) is a pure data-structure theorem independent of SAT.
- **(c) Relativization?** Sections 1 and 3 are non-relativizing: they compile the fixed oracle-free RAM programs $D_W$, $S$, and $\mathrm{Sim}$ into ordinary proper 3-SAT. In the relativized-clock oracle world, plain SAT does not compress oracle-gate runs of $S^A$, so the Fortnow contradiction does not carry over [what-any-proof-of-superlinear-sat-time-must-get-past.md](what-any-proof-of-superlinear-sat-time-must-get-past.md).

**Proof status.** Korten's J-tree update verification soundness, batched semantic refresh soundness and failure certification, the universal alias adversary cascade and geometric sum ($2^{d-1}-1$ for all $d\ge2$), and the exponent/self-diagonalization inequalities are checked in Lean 4 [PatchedMemoryTreeRefresh.lean](../lean/PatchedMemoryTreeRefresh.lean). Finite realizations of the universal alias adversary ($d=3,\ldots,8$), 3-step stretch amplification extracting 16 genuinely distinct non-images, and batched semantic refresh are audited in [universal_alias_and_batched_refresh_audit.py](../audits/universal_alias_and_batched_refresh_audit.py). The asymptotic Fortnow diagonalization, packed 3-SAT compilations, and almost-everywhere $W(n)$-coverage are manuscript arguments.

## Reproducing the checks

From `audits/`:
```sh
python3 universal_alias_and_batched_refresh_audit.py
python3 semantic_refresh_of_a_patched_memory_tree.py
```

From `lean/`:
```sh
lean PatchedMemoryTreeRefresh.lean
```
