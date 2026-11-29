# Exact expander cut-width, treewidth, and non-bank-local rank bounds for binary matrix-multiplication networks

The cross-characteristic exact bit-network note [signed-block-products-over-odd-characteristic.md](signed-block-products-over-odd-characteristic.md) proves two structural observations in its section "A mod-four determinant attempt":
- Over \(\mathbb Z\), the \(3d \times 3d\) integer matrix \(K = \begin{pmatrix}I & A & 0\\ 0 & I & B\\ 2Z & 0 & I\end{pmatrix}\) satisfies \(\det K = \det(I + 2 Z A B) \equiv 1 + 2 \operatorname{tr}(Z A B) \pmod 4\), so the odd-unit character \(\chi_4(1) = 1, \chi_4(3) = -1\) equals the binary trace sign \(W_d(A, B, Z) = (-1)^{\operatorname{tr}(Z A B)}\).
- Any **bank-local** bilinear decomposition \(W_d(A, B, Z) = \sum_{t \in T} f_t(A) g_t(B) h_t(Z)\) over any field \(F\) with \(\operatorname{char} F \ne 2\) requires \(|T| \ge 2^{d^2}\).

This note removes the bank-locality restriction completely and establishes topology-level and algebraic-lift obstructions for **arbitrary** exact tensor networks over any field \(F\) of characteristic \(\ne 2\) computing \(W_d(A, B, Z) = (-1)^{\operatorname{tr}(Z A B)}\) (or, via the inverse Walsh transform, the binary matrix-multiplication graph \(G_d(A, B, C) = [AB = C]\)):

1. **Exact 3-partite expander-cut inequality (Lean-verified).** On the \(3 d^2\)-vertex, \(2d\)-regular matrix-multiplication incidence graph \(G_{\mathrm{MM}}\) (with vertex set \(A \sqcup B \sqcup Z\)), *every* subset \(S \subseteq A \sqcup B \sqcup Z\) satisfies
   \[
   3 d \cdot E(S, \bar S) \ge |S|\,(3 d^2 - |S|),
   \]
   proved without eigenvalues via a pure-integer centered Pythagoras identity.
2. **Arbitrary non-bank-local cut-width, rank, and treewidth lower bounds.** For *every* partition \((S, \bar S)\) of the \(3 d^2\) input bits (mixing \(A, B, Z\) arbitrarily) and *every* field \(F\) with \(\operatorname{char} F \ne 2\):
   - Any bilinear factorization \(W_d(x_S, x_{\bar S}) = \sum_{t \in T} f_t(x_S) g_t(x_{\bar S})\) requires
     \[
     |T| \ge 2^{\frac{|S|(3 d^2 - |S|)}{9 d^2}}
     \]
     (giving \(|T| \ge 2^{\frac{2}{9} d^2}\) for every \(1/3\)-balanced cut \(d^2 \le |S| \le 2 d^2\), and \(|T| \ge 2^{\frac{1}{4} d^2}\) for every exact half-cut \(|S| = \frac{3}{2} d^2\)).
   - Every exact tensor network (arbitrary topology, arbitrary gate arities) computing \(W_d\) or \(G_d\) over \(F\) has balanced cut bit-width (and hence treewidth) at least \(\frac{2}{9} d^2\). In particular, any planar exact bit network has volume \(\Omega(d^4)\), and any network family with \(O(V^\alpha)\)-balanced separators has volume \(\Omega(d^{2/\alpha})\).
3. **Why computing \(\det(I + 2 Z A B) \in F\) does not yield \(\chi_4(\det(I + 2 Z A B))\).** Although \(\det(I + 2 Z A B) \in F\) itself admits an \(O(d^2 \operatorname{polylog} d)\)-volume exact network (via Mahajan–Vinay clow walks and batched entry lookups), over \(\mathbb Z\) the integer determinant takes \(2^{\Omega(\sqrt{d})}\) distinct odd values on Boolean block-diagonal all-ones triples \(A = B = Z = \bigoplus_r J_{k_r}\) (\(\sum k_r \le d\)), where \(\det(I + 2 Z A B) = \prod_r (1 + 2 k_r^3)\) (already \(215{,}296\) distinct integer values at \(d = 40\)), and no ring homomorphism maps \(\mathbb Z / 4 \mathbb Z\) into a field of characteristic \(\ne 2\). Thus no low-degree univariate polynomial over \(F\) can extract \(\chi_4(\det(I + 2 Z A B))\) from \(\det(I + 2 Z A B)\).

---

## 1. Exact 3-partite expander-cut theorem

Identify the \(3 d^2\) input terminals of \(W_d(A, B, Z) = (-1)^{\sum_{i,h,k} A_{ih} B_{hk} Z_{ki}}\) with the vertex set \(V = A \sqcup B \sqcup Z\) of a \(3\)-partite, \(2d\)-regular graph \(G_{\mathrm{MM}}\) whose edge set consists of:
- \(E_{AB}^{\mathrm{all}} = \{(A_{ih}, B_{hk}) : i, h, k \in [d]\}\) (\(d^3\) edges),
- \(E_{BZ}^{\mathrm{all}} = \{(B_{hk}, Z_{ki}) : i, h, k \in [d]\}\) (\(d^3\) edges),
- \(E_{ZA}^{\mathrm{all}} = \{(Z_{ki}, A_{ih}) : i, h, k \in [d]\}\) (\(d^3\) edges).

For any subset \(S \subseteq V\), let \(A_{ih}, B_{hk}, Z_{ki} \in \{0, 1\}\) denote its indicators, let \(S_A, S_B, S_Z\) be the sizes of \(S \cap A\), \(S \cap B\), \(S \cap Z\), let \(|S| = S_A + S_B + S_Z\), and write \(E(S, \bar S) = E_{AB}(S, \bar S) + E_{BZ}(S, \bar S) + E_{ZA}(S, \bar S)\) for the total number of edges of \(G_{\mathrm{MM}}\) crossing the cut \((S, \bar S)\).

**Lemma 1 (Centered Pythagoras for Boolean matrices).** *For any \(d \times d\) Boolean matrix \(X_{ih} \in \{0, 1\}\) with row sums \(R_i = \sum_h X_{ih}\), column sums \(C_h = \sum_i X_{ih}\), and total sum \(T = \sum_{i,h} X_{ih}\),*
\[
d \sum_{i=1}^d R_i^2 + d \sum_{h=1}^d C_h^2 \le d^2 T + T^2.
\]

*Proof.* Expanding the manifestly nonnegative sum \(\sum_{i,h} (d^2 X_{ih} - d R_i - d C_h + T)^2 \ge 0\) and using \(X_{ih}^2 = X_{ih}\) yields
\[
d^2\Bigl(d^2 T + T^2 - d \sum_i R_i^2 - d \sum_h C_h^2\Bigr) \ge 0.
\]
Dividing by \(d^2\) (for \(d \ge 1\); the \(d = 0\) case is trivial) proves the lemma. \(\square\)

**Theorem 1 (Exact 3-partite expander-cut inequality).** *For every \(d \ge 0\) and every subset \(S \subseteq A \sqcup B \sqcup Z\),*
\[
3 d \cdot E(S, \bar S) \ge |S|\,(3 d^2 - |S|).
\]

*Proof.* Write \(r_A(i) = \sum_h A_{ih}\), \(a_H(h) = \sum_i A_{ih}\), \(b_H(h) = \sum_k B_{hk}\), \(c_K(k) = \sum_h B_{hk}\), \(z_K(k) = \sum_i Z_{ki}\), \(w_I(i) = \sum_k Z_{ki}\). Then
\[
E_{AB}(S, \bar S) = d(S_A + S_B) - 2 \sum_h a_H(h) b_H(h),
\]
and analogously for \(E_{BZ}\) and \(E_{ZA}\), giving
\[
E(S, \bar S) = 2 d |S| - 2\left(\sum_h a_H(h) b_H(h) + \sum_k c_K(k) z_K(k) + \sum_i w_I(i) r_A(i)\right).
\]
For any two length-\(d\) integer sequences \(f, g\) with sums \(F, G\), summing \(2(d f_t - F)(d g_t - G) \le (d f_t - F)^2 + (d g_t - G)^2\) over \(t \in [d]\) and dividing by \(d\) gives
\[
2 d \sum_t f_t g_t - 2 F G \le d \sum_t f_t^2 + d \sum_t g_t^2 - (F^2 + G^2).
\]
Applying this to \((a_H, b_H)\), \((c_K, z_K)\), and \((w_I, r_A)\), summing, and invoking Lemma 1 on \(A, B, Z\) yields
\[
2 d \left(\sum_h a_H b_H + \sum_k c_K z_K + \sum_i w_I r_A\right) - 2(S_A S_B + S_B S_Z + S_Z S_A)
\le d^2 |S| - (S_A^2 + S_B^2 + S_Z^2).
\]
Substituting into \(d \cdot E(S, \bar S)\) gives
\[
d \cdot E(S, \bar S) \ge d^2 |S| + 2(S_A^2 + S_B^2 + S_Z^2) - |S|^2.
\]
Multiplying by \(3\) and applying \(3(S_A^2 + S_B^2 + S_Z^2) \ge (S_A + S_B + S_Z)^2 = |S|^2\) produces \(3 d \cdot E(S, \bar S) \ge |S|(3 d^2 - |S|)\). \(\square\)

*(Remark on spectrum.)* The adjacency operator \(\mathcal A\) of \(G_{\mathrm{MM}}\) has exact eigenvalue spectrum \(\{2 d, +d, 0, -d\}\), so Theorem 1 is the exact sharp spectral Cheeger inequality with \(\lambda_2 = d\).

---

## 2. Non-bank-local bilinear rank, cut-width, and treewidth lower bounds

**Theorem 2 (Arbitrary-cut rank and treewidth of odd-characteristic exact networks for \(W_d\) and \(G_d\)).**
*Let \(F\) be any field with \(\operatorname{char} F \ne 2\).*
1. *For **every** partition \((S, \bar S)\) of the \(3 d^2\) input bits of \(W_d(A, B, Z) = (-1)^{\operatorname{tr}(Z A B)}\), the bipartite matrix \(M_{x_S, x_{\bar S}} = W_d(x_S, x_{\bar S})\) over \(F\) has rank*
   \[
   \operatorname{rank}_F(M) \ge 2^{\left\lceil \frac{|S|(3 d^2 - |S|)}{9 d^2} \right\rceil}.
   \]
   *In particular, any bilinear factorization \(W_d(x_S, x_{\bar S}) = \sum_{t \in T} f_t(x_S) g_t(x_{\bar S})\) across a \(1/3\)-balanced cut (\(d^2 \le |S| \le 2 d^2\)) requires \(|T| \ge 2^{\lceil \frac{2}{9} d^2 \rceil}\), and across an exact half-cut (\(|S| = \frac{3}{2} d^2\)) requires \(|T| \ge 2^{\lceil \frac{1}{4} d^2 \rceil}\).*
2. *Every exact tensor network (arbitrary topology, arbitrary gate arities, finite wire alphabets \(\Sigma_e\)) computing \(W_d\) over \(F\) satisfies*
   \[
   \sum_{e \in \partial(S, \bar S)} \log_2 |\Sigma_e| \ge \frac{|S|(3 d^2 - |S|)}{9 d^2}
   \]
   *across every cut separating \(S\) from \(\bar S\). Consequently, any exact binary-wire network computing \(W_d\) or \(G_d\) over \(F\) has treewidth \(\Omega(d^2)\) (specifically \(\ge \frac{2}{9} d^2\) for \(W_d\)), any planar exact bit network computing \(W_d\) or \(G_d\) has volume \(\Omega(d^4)\), and any network family with \(O(V^\alpha)\)-balanced separators has volume \(\Omega(d^{2/\alpha})\).*

*Proof.* For any permutation \(\pi \in S_d\), let \(m_{AB}(\pi) := \#\{(i, h) \in [d]^2 : A_{ih} \in S \iff B_{h, \pi(i)} \notin S\}\). Averaging over all \(d!\) permutations \(\pi \in S_d\) gives
\[
\mathbb E_\pi[m_{AB}(\pi)] = \frac{1}{d} \sum_{h=1}^d \sum_{i=1}^d \sum_{k=1}^d \mathbf{1}[A_{ih}\in S \ne B_{hk}\in S] = \frac{E_{AB}(S, \bar S)}{d},
\]
and analogously \(\mathbb E_\pi[m_{BZ}(\pi)] = E_{BZ}(S, \bar S)/d\) and \(\mathbb E_\pi[m_{ZA}(\pi)] = E_{ZA}(S, \bar S)/d\). By Theorem 1,
\[
\max\bigl(\mathbb E_\pi[m_{AB}(\pi)],\; \mathbb E_\pi[m_{BZ}(\pi)],\; \mathbb E_\pi[m_{ZA}(\pi)]\bigr)
\ge \frac{E(S, \bar S)}{3 d}
\ge \frac{|S|(3 d^2 - |S|)}{9 d^2}.
\]
Pick a bank pair (say \(A, B\)) and a permutation \(\pi^* \in S_d\) attaining \(m := m_{AB}(\pi^*) \ge \lceil |S|(3 d^2 - |S|)/(9 d^2) \rceil\). Fix the third bank to the permutation matrix \(Z = P_{\pi^*}^T\) (i.e., \(Z_{ki} = [k = \pi^*(i)]\)). Then
\[
W_d(A, B, P_{\pi^*}^T) = \prod_{i, h \in [d]} (-1)^{A_{ih} B_{h, \pi^*(i)}}.
\]
Setting all same-side pairs \((A_{ih}, B_{h, \pi^*(i)})\) to zero restricts \(M\) to a submatrix equal to the \(m\)-fold Kronecker power of the \(2 \times 2\) Walsh matrix \(\begin{pmatrix}1 & 1\\ 1 & -1\end{pmatrix}\). Over any field \(F\) with \(\operatorname{char} F \ne 2\), this matrix is invertible (its square is \(2^m I\)), so \(\operatorname{rank}_F(M) \ge 2^m\).

For part (2), contracting an exact tensor network across a cut \(\partial(S, \bar S)\) expresses \(W_d\) as a sum of at most \(\prod_{e \in \partial(S, \bar S)} |\Sigma_e|\) rank-1 functions across \((S, \bar S)\), so \(\prod_{e \in \partial} |\Sigma_e| \ge 2^m\). Since any graph of treewidth \(w\) admits a \(1/3\)-balanced vertex separator of size \(\le w + 1\) (and a planar graph of \(V\) vertices admits a \(1/3\)-balanced separator of size \(O(\sqrt{V})\)), the treewidth and separator-volume lower bounds follow immediately (transferring from \(W_d\) to \(G_d\) via the \(O(d^2)\)-wire Walsh conversion of [parity-and-forbidden-entries-in-the-binary-product-graph.md](parity-and-forbidden-entries-in-the-binary-product-graph.md)). \(\square\)

---

## 3. Why \(\det(I + 2 Z A B) \in F\) resists polynomial extraction of \(\chi_4\)

Over any field \(F\) of characteristic \(\ne 2\), the \(3d \times 3d\) determinant \(\det(I + 2 Z A B) \in F\) itself can be computed by an exact network of volume \(O(d^2 \operatorname{polylog} d)\) (summing Mahajan–Vinay clow walks of length \(3d\) with batched read-only lookups into the \(O(d^2)\) nonzero entries of \(K\)). However, this does **not** compute \(W_d(A, B, Z) = \chi_4(\det(I + 2 Z A B))\):

- **No ring homomorphism \(\mathbb Z / 4 \mathbb Z \to F\):** Any ring homomorphism \(\phi: \mathbb Z / 4 \mathbb Z \to F\) satisfies \(4 \cdot 1_F = 0\), forcing \(\operatorname{char} F = 2\).
- **Exponential integer image size:** For any integer partition \(k_1 + \dots + k_r \le d\) with \(k_j \ge 1\), taking block-diagonal Boolean matrices \(A = B = Z = \bigoplus_{j=1}^r J_{k_j}\) (where \(J_k\) is the \(k \times k\) all-ones matrix) gives \(Z A B = \bigoplus_j k_j^2 J_{k_j}\), whose only nonzero eigenvalues are \(k_j^3\), so
  \[
  \det(I + 2 Z A B) = \prod_{j=1}^r (1 + 2 k_j^3), \qquad \chi_4(\det(I + 2 Z A B)) = (-1)^{\sum_j k_j^3}.
  \]
  Even over distinct primes/odd integers, these products yield \(2^{\Omega(\sqrt{d})}\) distinct integer values (verified directly: \(139\) at \(d=10\), \(2{,}714\) at \(d=20\), \(28{,}629\) at \(d=30\), \(215{,}296\) at \(d=40\)), so any univariate polynomial \(g \in F[X]\) extracting \(\chi_4\) from \(\det(I + 2 Z A B) \in F\) (over \(\mathbb Q\) or \(\mathbb F_p\) with large \(p\)) has superpolynomial degree \(2^{\Omega(\sqrt{d})}\).

---

## 4. Verification and scope

- **Lean 4 formalization:** [MatrixProductNetworkCutWidth.lean](../lean/MatrixProductNetworkCutWidth.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings, formally proving `matrix_unscaled_pythagoras`, `centered_cross_bound`, `three_bank_expander_cut`, `balanced_cut_quad_bound`, and `half_cut_quad_bound`.
- **Executable audit:** [matrix_product_network_cut_width_audit.py](../audits/matrix_product_network_cut_width_audit.py) verifies the expander-cut inequality across 1,510 structured and random cuts for \(d \in \{2,3,4,6,8\}\), checks exact non-bank-local matrix rank over \(\mathbb F_3\) and \(\mathbb F_5\) on 30 balanced cuts at \(d = 2\), and counts the exact integer image size of \(\det(I + 2 Z A B)\) on Boolean block-diagonal triples up to \(d = 40\).
- **Honest scope:** Theorem 2 gives an unconditional \(\Omega(d^2)\) treewidth / \(\Omega(d^4)\) planar-volume lower bound for exact networks of \(G_d\) over odd characteristic, matching the \(\Theta(d^2)\) treewidth of sorting-network / expander exact networks (like the \(d^{11/5}\) construction of [signed-block-products-over-odd-characteristic.md](signed-block-products-over-odd-characteristic.md)), and strengthens the bank-local rank obstruction to arbitrary cuts. It does **not** prove a super-quadratic volume lower bound for unrestricted (expander-topology) exact networks, nor a superlinear RAM lower bound for unrestricted 3-SAT.
