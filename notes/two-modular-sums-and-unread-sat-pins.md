# Two modular sums leave a sharp number of SAT pins to read

Let $q=p^e$, where $p\ge5$ is prime and $e\ge1$. Fix $m\ge1$ public vectors $a_i\in\mathbb Z^2$, each nonzero modulo $q$. The varying input is a bit vector $x$. Write $H(x)=\sum_i x_i a_i$. There is an ordinary proper 3-CNF $F(x)$ satisfiable exactly when both coordinates of $H(x)$ vanish modulo $q^2$. Each selector changes a single physical bit in the file.

Give a deterministic algorithm both coordinates of $H(x)\bmod q$ for free, along with the entire template and the weights. Even with arbitrary computation and adaptive access, it must inspect at least
$$
\max(0,m-4q+4)
$$
distinct selectors on **every satisfiable input**. This is the best lower bound valid for all choices of weights. The sharpness claim concerns the number of probes on a designated satisfiable input. It allows an algorithm to read the entire input on other executions.

## The collision on an accepting execution

The arithmetic input is Luke Michael Ayre's prime-power specialization of a conjecture of Zhi-Wei Sun. Any $4q-3$ integer pairs, each nonzero in $(\mathbb Z/q)^2$, contain a subset whose sum vanishes in both coordinates modulo $q$ and survives in at least one coordinate modulo $q^2$. The sharp length is proved in the linked Lean file. Ayre credits Li, Ling, Sun and Zhu with the prime case and establishes the additional cases $e\ge2$. The deduction here treats this arithmetic theorem as an input. [Ayre's paper and credit](https://github.com/LuminaBench/solved-conjectures/blob/7b767c50338aa96ea4de366c9ad25de4127a2669/solves/rank-two-prime-power/paper.tex) · [Formal theorem](https://github.com/LuminaBench/solved-conjectures/blob/7b767c50338aa96ea4de366c9ad25de4127a2669/solves/rank-two-prime-power/Proof.lean) · [Sun's conjecture](https://arxiv.org/abs/2606.18234v5) · [Li, Ling, Sun and Zhu](https://arxiv.org/abs/2610.19965v1)

Fix a satisfying $x$ and follow its execution, including all adaptive probes. Toggling bit $i$ changes $H$ by $b_i=(1-2x_i)a_i$. These signed weights remain nonzero modulo $q$. If at least $4q-3$ selectors remain unread, apply the theorem to that many of their signed weights. Toggle the returned subset. The resulting $y$ has the same public residues, agrees at every probed bit, and satisfies $H(y)\ne0\pmod{q^2}$. Induction on the transcript gives the same probes, replies and output even if the algorithm has unlimited private memory. This would make the algorithm accept the unsatisfiable $F(y)$. [Adaptive transcript lemma](../lean/UnreadModularPins.lean) · [Complete proof importing the upstream theorem](../upstream-checks/lumina-rank-two/PinCertificates.lean) · [Two additional adaptive parity queries](two-adaptive-parities-on-modular-sat-files.md)

For individual weights, the optimal probe count on a particular satisfying $x$ has a simple exact description. Call a set $U$ safe if every subset of its signed weights summing to zero modulo $q$ also sums to zero modulo $q^2$. The optimum is $m-\max |U|$ over safe sets. Every unread set on a correct accepting run must be safe by the same transcript argument. Conversely, specialize to this $x$ and a maximizing safe set, then probe its complement. If those bits match $x$ and the low sums agree, safety guarantees acceptance. On every other transcript the algorithm can probe all bits and evaluate the two high sums. This construction is specific to the promise family with public template and weights.

For the matching example take $q-1$ copies of each of $e_1,-e_1,e_2,-e_2$, or any sublist if $m<4q-4$. On the all-zero input this set is safe because the coordinates of every subset sum lie in $[-(q-1),q-1]$. When $m>4q-4$, add any admissible weights and probe the added positions. The same $4q-4$ positions remain safe on the reference input. This attains the displayed lower bound for every $m$.

## Ordinary 3-CNF and RAM accounting

Use the two positive variable names $10i+2,10i+3$ for selector $i=0,\ldots,m-1$. Two fixed clauses require opposite truth values. An editable positive unit chooses the first name when the input bit is zero and the second when it is one. The truth of the second variable is consequently $x_i$. Only the low bit of the ASCII digit 2 or 3 varies. Give all auxiliary variables fresh larger names.

For each coordinate, use Boolean wires $u_{i,r}$ for every residue $r\bmod q^2$ after $i$ inputs. Force $u_{0,0}$ true and all other initial wires false. With $a$ the current weight in this coordinate, impose
$$
u_{i+1,r} =
\begin{cases}
u_{i,r-a} & x_i=1,\\
u_{i,r} & x_i=0 .
\end{cases}
$$
Four ternary clauses enforce the two conditioned equivalences. Each right-hand wire belongs to the preceding layer, so the output, selector and right-hand wire in each clause are distinct. Force the two final residue-zero wires true. Induction on the layers shows that each selector setting determines all the residue wires and gives the advertised verdict.

To make every clause have three distinct variables, append one or two shared false variables to each shorter clause. Force each such variable $d$ false with the four clauses $(\neg d\lor \pm h\lor \pm k)$ over all sign choices, using fresh distinct $h,k$. In the editable clause the first literal is still the sole varying token. All DIMACS counts, field widths, clause order and file lengths are fixed across selector settings. This uses $O((m+1)q^2)$ clauses. At fixed $q$, the file has $\Theta(m\log(m+2))$ bits under the stated naming.

For the canonical word width $w=\lceil\log_2 N\rceil$ at encoded bit length $N$, the varying bits can be placed in distinct words. If the unpadded file has $N_0$ bits, place $B=\lceil\log_2(N_0+2)\rceil+2$ ASCII spaces immediately after each editable token. Then $N=N_0+8mB$. Since $m\le N_0$ and $1+8B\le 2^{2B}$ for $B\ge4$, we have $w\le3B<8B$. The new size still has order $m\log(m+2)$ at fixed $q$. Two varying bits are farther apart than one word, also for unaligned reads. For any other fixed constant in the logarithmic word-width bound, the padding constant can be increased for all sufficiently large inputs.

Thus even a RAM given the two low residues needs at least the displayed number of physical input-word reads on every satisfying file. A write that discards an unread input value cannot distinguish the two executions. For an ordinary RAM receiving the formula alone, the simpler single-bit argument already forces **all $m$** reads because every one-bit toggle at a satisfying mask changes the high sum. The residual lower bound after *free* checksums is the additional conclusion from the lifted zero-sum theorem. At fixed $q$ the unaugmented lower bound is $\Omega(N/\log N)$. On the public template the RAM can read the selectors and accumulate the high residues directly in a single pass. The result therefore supplies an exact limit for two additive measurements and no superlinear time bound for unrestricted SAT. [Independent finite checks](../audits/two_modular_sums_and_unread_sat_pins.py)
