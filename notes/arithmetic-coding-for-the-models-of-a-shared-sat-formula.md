# Arithmetic coding for the models of a shared SAT formula

Suppose a sender and a receiver know a Boolean formula $F$ and the same ordering of its $v$ explicitly listed variables. The sender wishes to communicate which satisfying assignment it holds. Write $M$ for the number of models. For $M>0$, the smallest possible common width for all the messages is $h=\lceil\log_2 M\rceil$. Injectivity gives the lower bound and sending an index in the sorted model set attains it with unlimited computation.

If SAT has a deterministic polynomial-time algorithm, a uniform deterministic polynomial-time arithmetic encoder and decoder attain a common width of at most **$h+1$ bits** for every such $F$. A uniform polynomial-time encoder attaining **exactly $h$ bits** on every model of every $F$ exists if and only if exact SAT model counting is in deterministic polynomial time. The one-bit distinction already appears when the encoder receives a known satisfying assignment. Both statements concern the length of the message with $F$ shared. The running times are polynomial in the encoded formula and assignment lengths.

## Getting within one bit

Assume $v\ge1$ and $M>0$. For a prefix $p$, let $C(p)$ count its satisfying completions. Use a deterministic rational estimate $A(p)$ that preserves zeros and approximates each positive count within a multiplicative factor $a=1+1/(16v)$. Such estimates follow under the hypothesis. SAT in P collapses the polynomial hierarchy to P, and Stockmeyer gives a deterministic constant-factor approximation to any #P count in that hierarchy. To achieve the stated precision, count tuples of $64v$ independent completions. A factor-two estimate of $C(p)^{64v}$ gives a root $r$ within a factor $2^{1/(64v)}$ of $C(p)$. Round the root upward to a multiple of $1/(128v)$ by integer binary search and powering. For positive counts, $r\ge1/2$, so rounding costs a further factor at most $1+1/(64v)$. Since $2^{1/(64v)}\le1+1/(64v)$, the combined factor is at most $a$. All integers used have polynomial bit length. Zero can also be tested directly by SAT. [Stockmeyer, *On Approximation Algorithms for #P*](https://doi.org/10.1137/0214060)

Split $[0,1)$ at each prefix in proportion to $A(p0)$ and $A(p1)$, using half-open intervals. For every feasible child $pb$, the share it receives is at least

$$
  \frac{1}{a^2}\frac{C(pb)}{C(p)}.
$$

Along a satisfying assignment the true ratios telescope to $1/M$. Its final interval therefore has width at least $1/(M a^{2v})\ge7/(8M)$. The last bound follows by bounding the binomial sum for $(1+1/(16v))^{2v}$ by the geometric series with ratio $1/8$. This is an approximate arithmetic code in which both parties reproduce the same rational splits. [Trevisan, Vadhan and Zuckerman, *Compression of Samplable Sources*](https://doi.org/10.1007/s00037-005-0198-6)

Both parties select the smallest nonnegative $k$ with $2^k\ge 3A(\varnothing)/2$. Since $a\le17/16$, the grid threshold lies between $24M/17$ and $51M/32$. Its lower bound exceeds $8M/7$ and its upper bound is below $2M$. Consequently every model interval contains a grid point $j/2^k$, and $k\le h+1$. Given the model's interval $[L,U)$, transmit $j=\lceil2^k L\rceil$ in exactly $k$ bits. Its point is strictly below $U$, including when $U=1$. The receiver descends the same splits using that point and recovers the assignment. Intervals from different assignments are disjoint. Along one path the denominator of each endpoint divides the product of the rational split denominators, so endpoint arithmetic also takes polynomial time. For zero variables the sole possible assignment has an empty code. An unsatisfiable formula has no model to send.

## What the last bit computes

Suppose a polynomial-time encoder uses the optimal *common* width on each satisfiable formula. Given an arbitrary $v$-variable $F$ and an integer $0\le t<2^v$, form the following circuit on a flag $b$ and $v$ bits $x$.

$$
 G_t(b,x)=(b\land F(x))\lor
            (\neg b\land [\operatorname{value}(x)<2^v-t]).
$$

Its two branches provide $M$ and $2^v-t$ models. It always has the known dummy model $(0,0^v)$. The width of the message for that model is at most $v$ exactly when $M\le t$. Binary search recovers $M$, including the cases $M=0$ and $M=2^v$. Every gate can be represented by equivalence clauses with a unique extension of the input bits to its gate values. This gives the same count for a CNF and a directly computable dummy assignment to the auxiliary variables. In the other direction, exact counts of prefix completions compute the lexicographic rank of each model and invert any valid rank. Encoding this rank in $h$ bits attains the optimum. [Goldberg and Sipser on compression and ranking](https://doi.org/10.1137/0220034)

Lean checks the finite width criterion, the padded threshold and the integer grid calculation. A Python audit tests every nonempty support on one through three variables under two deterministic perturbations of the exact prefix counts. It reconstructs all 2,120 encoded models in those runs and checks 2,120 padded thresholds including empty original supports. The finite audit supplies its counts by enumeration. The complexity bounds use Stockmeyer's theorem. [Lean proof](../lean/FixedWidthModelCodes.lean) · [Executable interval encoder and decoder](../audits/fixed_width_sat_model_codes.py)

## Charging a formula chosen by the sender

Suppose the sender may choose an entry from a public catalogue of formulas based on the $v$-bit file to compress, and sends a prefix-free selector of length $s_i$ for formula $i$. Let $M_i$ be its number of models. If every selected entry had $s_i+\lceil\log_2 M_i\rceil\le v-1$, the union of their model sets would have size at most

$$
       \sum_i M_i\le 2^{v-1}\sum_i 2^{-s_i}\le 2^{v-1}.
$$

Even with *exactly optimal* assignment encoding, this catalogue could cover at most half the possible files at that budget. A shared formula with a unique model can give an empty assignment message because the choice of formula already fixes that model. A linear SAT solver would change the computation needed to exploit such a choice. A counting contradiction for the RAM project would still require a proof that the short descriptions cover too many different files for one decoder.
