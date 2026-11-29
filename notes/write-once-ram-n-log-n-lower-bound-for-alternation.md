# A word-priced alternating RAM time hierarchy and an unconditional $\Omega(N\log N)$ write-once RAM lower bound

Consequence (B) of [ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md](ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md#6-consequences) noted that closing the $\Omega(N\log N)$ time lower bound for Model-W write-once RAMs deciding $A_{\mathrm{RAM}}$ lacked an alternating time hierarchy on the native-band RAM ($A_{\mathrm{RAM}}\notin\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[o(N)]$), together with the Dymond–Tompa recurrence solution and width bookkeeping now proved in [completing-the-ram-alternation-separation-at-log-log-n.md](completing-the-ram-alternation-separation-at-log-log-n.md).

This note establishes the word-priced alternating time hierarchy on the native-band RAM ($w(m)=12\lceil\log_2(m+2)\rceil$) and combines it with the named-writer lemma to close Consequence (B):

1. **Word-priced alternating time hierarchy.** There is an explicit alternating diagonal language $J_{\mathrm{alt}}\in\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[O(n^2)]\setminus\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[o(n^2)]$. Consequently,
   $$
   A_{\mathrm{RAM}}\ \notin\ \mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[o(N)].
   $$
2. **Unconditional $\Omega(N\log N)$ lower bound for write-once RAMs.** No Model-W write-once RAM (each work cell written at most once, never loaded before written) or explicit-history RAM with time bound $f(N)=o(N\log N)$ computable from $N$ in $O(f/\log f)$ word steps decides $A_{\mathrm{RAM}}$.

This is a restricted-model separation (Model W / explicit history) for $A_{\mathrm{RAM}}$, not for SAT; for general unrestricted RAMs, the unconditional bound proved in [completing-the-ram-alternation-separation-at-log-log-n.md](completing-the-ram-alternation-separation-at-log-log-n.md) is $A_{\mathrm{RAM}}\notin\mathrm{DTIME}_{\mathrm{RAM}}[o(N\log\log N)]$. [Lean formalization](../lean/AlternatingRamHierarchy.lean) · [Executable audit](../audits/alternating_ram_hierarchy_audit.py)

## 1. The alternating diagonal $J_{\mathrm{alt}}$ and its $O(n^2)$ universal interpreter

Let $x\in\{0,1\}^n$ start with a self-delimiting binary encoding $\langle\pi\rangle$ of an alternating native-band RAM program $\pi$ (with fixed register count and standard native-band basis plus word guesses for $\exists$ and $\forall$). Define the universal dualizing interpreter $U_{\mathrm{alt}}(x)$ at host width $w(n)=12\lceil\log_2(n+2)\rceil$ with guest step cap $h(n)=\lfloor n^2/c_0\rfloor$ (for a fixed constant $c_0\ge 4$):

1. Parse $\langle\pi\rangle$ into a flat instruction table stored in the reserved low host region $[0,H)$, where $H=2^{w(n)/2}\ge (n+2)^6$ (`half_width_pow_ge_sixth` in [NativeBandWidthSimulation.lean](../lean/NativeBandWidthSimulation.lean)). If $\langle\pi\rangle$ is malformed or exceeds $n/2$ bits, halt and reject. Parsing takes $O(n)$ steps.
2. Simulate $\pi$ on $x$ for at most $h(n)$ guest steps, serving every full $w(n)$-bit guest work address through a **2-level $H$-way radix trie** rooted at offset $H$ (using $0$ as the null/unallocated sentinel in zero-initialized memory). Each guest load or store takes at most $3$ host memory operations ($O(1)$ host steps) and allocates at most one $H$-cell leaf block; across $h(n)\le n^2$ steps, total allocated cells are at most $(2h(n)+2)H < H^2 = 2^{w(n)}$ (`two_level_trie_fits` in [AlternatingRamHierarchy.lean](../lean/AlternatingRamHierarchy.lean)).
3. **Swap players and flip verdicts:** whenever $\pi$ executes an $\exists$-guess, $U_{\mathrm{alt}}$ executes a $\forall$-guess of the same $w(n)$-bit word, and vice versa. When $\pi$ halts with verdict $v\in\{\mathsf{false},\mathsf{true}\}$, $U_{\mathrm{alt}}$ halts with verdict $\neg v$; if a branch reaches the step cap $h(n)$ without halting, $U_{\mathrm{alt}}$ halts and accepts (treating timeout as rejection for $\pi$).

Every branch of $U_{\mathrm{alt}}(x)$ halts in $O(h(n)+n)=O(n^2)$ host word steps (explicitly, at most $c_U h(n)\le n^2/2$ steps after choosing $c_0=2c_U$), so $J_{\mathrm{alt}}:=L(U_{\mathrm{alt}})\in\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[O(n^2)]$.

**Diagonalization (`eval_dual`, `clocked_diagonal_separates`).** Let $\pi$ be any alternating program halting on all branches within $o(n^2)$ steps. For every sufficiently large $n$, every branch of $\pi$ on $x=\langle\pi\rangle 10^{n-|\langle\pi\rangle|-1}$ halts within $h(n)$ steps, defining a finite alternating game tree $T$ of arbitrary finite branching (up to $2^{w(n)}$ children per word-guess node). The execution of $U_{\mathrm{alt}}(x)$ evaluates the exact dual tree $\mathrm{dual}(T)$ obtained by swapping $\exists\leftrightarrow\forall$ and negating all leaves. By structural induction on finite game trees (`eval_dual`),
$$
J_{\mathrm{alt}}(x) = \mathrm{eval}(\mathrm{dual}(T)) = \neg\,\mathrm{eval}(T) = \neg\,\pi(x).
$$
Hence $J_{\mathrm{alt}}\notin\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[o(n^2)]$.

## 2. $A_{\mathrm{RAM}}\notin\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[o(N)]$ and Consequence (B)

Suppose an alternating program $M_A$ decides $A_{\mathrm{RAM}}$ in $g(N)=o(N)$ word steps at width $w(N)$. Let $\pi_{\mathrm{alt}}$ be the fixed alternating program for $U_{\mathrm{alt}}$ (halting on all branches within $s(n)=\lfloor n^2/2\rfloor$ steps). On input $x$ of length $n$, form the virtual instance $Y=(\pi_{\mathrm{alt}},x,1^{s(n)})$ of bit length $N=|\pi_{\mathrm{alt}}|+n+s(n)$. For all sufficiently large $n$, $N+2\le (n+2)^2$ (`virtual_instance_fits_square`), so $w(N)\le 2w(n)$ (`guest_width_le_two_host`).

Using the exact 2-limb arithmetic, 4-digit Knuth Algorithm D division, 4-level $H$-way radix trie (allocating $\le (5g(N)+1)H < H^2$ cells), and $O(1)$ virtual input synthesis from [completing-the-ram-alternation-separation-at-log-log-n.md](completing-the-ram-alternation-separation-at-log-log-n.md#2-complete-width-bookkeeping-for-consequence-a)—with each $w(N)$-bit guest $\exists$/$\forall$ word guess simulated by two $w(n)$-bit host $\exists$/$\forall$ word guesses—a fixed alternating program at width $w(n)$ simulates $M_A(Y)$ in $O(g(N))=o(N)=o(n^2)$ host word steps, contradicting $J_{\mathrm{alt}}\notin\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[o(n^2)]$. Therefore $A_{\mathrm{RAM}}\notin\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[o(N)]$.

**Corollary (Consequence (B), unconditional $\Omega(N\log N)$ write-once RAM lower bound).** Let $D$ be any deterministic Model-W write-once RAM (or explicit-history RAM) deciding $A_{\mathrm{RAM}}$ in time $f(N)=o(N\log N)$ where $f(N)$ is computable from $N$ in $O(f(N)/\log f(N))$ word steps. By the named-writer lemma of [ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md](ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md) together with our self-contained Lean-verified `O(e / log₂ e)` recurrence proof [DymondTompaPebbleRecurrence.lean](../lean/DymondTompaPebbleRecurrence.lean), $D$ yields an alternating decider for $A_{\mathrm{RAM}}$ running in $O(f(N)/\log f(N))=o(N)$ word steps, contradicting $A_{\mathrm{RAM}}\notin\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[o(N)]$. $\square$

## 3. Proof status and reproduction

De Morgan duality on arbitrary-branching finite alternating game trees (`eval_dual`, `clocked_diagonal_separates`) and the 2-level interpreter trie capacity bound (`two_level_trie_fits`) are checked in Lean 4.19.0 [AlternatingRamHierarchy.lean](../lean/AlternatingRamHierarchy.lean). The audit [alternating_ram_hierarchy_audit.py](../audits/alternating_ram_hierarchy_audit.py) tests 1,000 random alternating game trees and 1,000 full-width random operations on the 2-level interpreter radix trie (2,333 host ops, 0 errors).

From `audits/`:
```sh
python3 alternating_ram_hierarchy_audit.py
```

From `lean/`:
```sh
lean AlternatingRamHierarchy.lean
```
