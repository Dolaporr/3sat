# Unmaterialized query obstruction via Loomis–Whitney and biased basis-alignment discrepancy

The cross-characteristic exact bit-network construction of [signed-block-products-over-odd-characteristic.md](signed-block-products-over-odd-characteristic.md) achieves volume \(d^{11/5+o(1)}\) for the binary matrix-multiplication graph \(G_d(A,B,C)=[AB=C]\) over any field of characteristic \(\ne 2\), and explicitly leaves two potential routes to beat \(d^{11/5}\) open (Section "Rectangular grids in the same cost estimate"):

> *"A smaller discrepancy bound for the actual forms, or a way to query them without materializing those tables, could change the exponent."*

The first route was constrained for block-rank decompositions with \(m\times m\) inner blocks in [discrepancy-lower-bound-for-signed-block-matrix-products.md](discrepancy-lower-bound-for-signed-block-matrix-products.md) (capping table/discrepancy balance at \(d^{27/13}\) at \(\omega=9/4\), though degenerating as \(m\to 1\)). This note resolves the **second** route (unmaterialized and hybrid-tensored direct querying) via the discrete 3D Loomis–Whitney inequality, and simultaneously introduces a **biased basis-alignment** method that gives a strong static-signing discrepancy lower bound even at \(m=1\) with zero block structure:

1. **Unmaterialized direct querying cannot even beat \(d^{5/2}\)** (the schoolbook raw-triangle bound). For *every* exact rectangular bilinear decomposition \(T_{B_1,B_2,B_3}=\sum_{a=1}^R u_a\otimes v_a\otimes w_a\) over *any* field, of *any* rank \(R\), with arbitrary dyadic sparsity bucketing and universal discrepancy charge \(L_k=\Theta(d\sqrt{M_k})\), the total raw-input query volume is \(\Omega(d^{5/2})\) with **zero logarithmic loss**.
2. **Hybrid materialized/unmaterialized tensoring cannot beat \(d^{11/5}\)**. In a two-level tensored decomposition \(T_d = T_{B_1,B_2,B_3}\otimes T_{C_1,C_2,C_3}\otimes T_{m_1,m_2,m_3}\) where the outer \(B\)-tables are materialized and the inner \(C\)-forms are queried on the fly from those tables (with arbitrary dyadic sparsity bucketing), the unmaterialized grid volume \(V_C = C_1 C_2 C_3\) cancels identically, leaving the exact same \(\Omega(d^{2+(\omega-2)/(\omega-1)}) = \Omega(d^{11/5})\) floor (at \(\omega=9/4\)).
3. **Biased basis-alignment discrepancy bound (valid at \(m=1\), zero block structure).** For *every* reduced rank-\(R\) decomposition of \(T_d\) over \(\mathbb F_2\), *every* static signing \(\sigma\in\{\pm 1\}^R\), and *every* choice of two-bank corrections \(g_1(A,B)+g_2(B,Z)+g_3(A,Z)\),
   \[
   \max_{A,B,Z}|F(A,B,Z)| \ge \frac{1}{8}\max\!\left(\sqrt{R},\;\frac{d^4}{4R}\right) \ge \frac{d^{4/3}}{8\cdot 4^{1/3}},
   \]
   giving \(\ge d^{7/4}/32\) at \(R=d^{9/4}\). Moreover, whenever a base decomposition has a \(w\)-basis with zero dependent triples (\(D_{\mathrm{dep}}=0\), verified for \(2\times 2\) Strassen and schoolbook multiplication), every tensor power preserves \(D_{\mathrm{dep}}=0\) and forces \(\max|F|\ge d^2/8\) for all \(d = 2^j m\), including \(m=1\).

---

## 1. Discrete 3D Loomis–Whitney and the unmaterialized query obstruction

Let \(T_{B_1,B_2,B_3} = \sum_{i<B_1, h<B_2, k<B_3} e_{ih}\otimes e_{hk}\otimes e_{ik}\) be the \(B_1\times B_2\times B_3\) matrix-multiplication tensor over an arbitrary field \(\mathbb F\), and let
\[
T_{B_1,B_2,B_3} = \sum_{a=1}^R u_a\otimes v_a\otimes w_a
\]
be any exact bilinear decomposition of arbitrary rank \(R\). For each rank term \(a\in\{1,\dots,R\}\), let \(S_U(a)=\operatorname{supp}(u_a)\subseteq[B_1]\times[B_2]\), \(S_V(a)=\operatorname{supp}(v_a)\subseteq[B_2]\times[B_3]\), and \(S_W(a)=\operatorname{supp}(w_a)\subseteq[B_1]\times[B_3]\), with total sparsity
\[
s(a) := |S_U(a)| + |S_V(a)| + |S_W(a)| \ge 3
\]
(dropping zero terms). Write
\[
E(a) := \bigl\{(i,h,k)\in[B_1]\times[B_2]\times[B_3] : (i,h)\in S_U(a),\; (h,k)\in S_V(a),\; (i,k)\in S_W(a)\bigr\}.
\]

**Lemma 1 (Discrete 3D Loomis–Whitney and sparsity moment).** *For every \(a\),*
\[
|E(a)|^2 \le |S_U(a)|\cdot|S_V(a)|\cdot|S_W(a)| \quad\text{and}\quad 27\,|E(a)|^2 \le s(a)^3.
\]
*Consequently, every exact decomposition of \(T_{B_1,B_2,B_3}\) satisfies*
\[
\sum_{a=1}^R s(a)^{3/2} \ge 3^{3/2}\,B_1 B_2 B_3.
\]

*Proof.* For each fixed \(i\in[B_1]\), let \(e_i\) be the number of \((h,k)\) with \((i,h,k)\in E(a)\), \(a_i = \#\{h : (i,h)\in S_U(a)\}\), and \(c_i = \#\{k : (i,k)\in S_W(a)\}\). Every pair \((h,k)\) counted by \(e_i\) lies in both the product set \(\{h : (i,h)\in S_U(a)\}\times\{k : (i,k)\in S_W(a)\}\) and \(S_V(a)\), so \(e_i \le a_i c_i\) and \(e_i \le |S_V(a)|\), hence \(e_i^2 \le |S_V(a)|\,a_i c_i\). For every pair \((i,j)\),
\[
(2 e_i e_j)^2 = 4 e_i^2 e_j^2 \le |S_V(a)|^2 \cdot 4(a_i c_j)(a_j c_i) \le |S_V(a)|^2 (a_i c_j + a_j c_i)^2,
\]
so \(2 e_i e_j \le |S_V(a)|(a_i c_j + a_j c_i)\). Summing over all \((i,j)\) gives
\[
2 |E(a)|^2 = \sum_{i,j} 2 e_i e_j \le |S_V(a)|\sum_{i,j}(a_i c_j + a_j c_i) = 2 |S_U(a)|\,|S_V(a)|\,|S_W(a)|,
\]
proving \(|E(a)|^2 \le |S_U(a)|\,|S_V(a)|\,|S_W(a)|\). Combining with AM–GM \(27|S_U||S_V||S_W|\le(|S_U|+|S_V|+|S_W|)^3\) gives \(27|E(a)|^2\le s(a)^3\). Since every one of the \(B_1 B_2 B_3\) nonzero entries of \(T_{B_1,B_2,B_3}\) must lie in \(E(a)\) for at least one \(a\), summing \(|E(a)|\le 3^{-3/2} s(a)^{3/2}\) over \(a=1,\dots,R\) yields \(\sum_{a=1}^R s(a)^{3/2}\ge 3^{3/2} B_1 B_2 B_3\). \(\square\)

Now consider querying the linear forms \((U_a)_{ih}, (V_a)_{hk}, (Z_a)_{ik}\) on the fly from raw input bits (without materializing the \(R\) transformed tables). Evaluating a linear form of support size \(s\) over \(\mathbb F_2\) from raw input bits requires reading at least \(s\) bits. To give the unmaterialized algorithm maximum flexibility, allow it to partition \([R]\) into arbitrary dyadic sparsity buckets
\[
S_k = \{a\in[R] : s_k \le s(a) < 2 s_k\} \qquad (s_k = \max(3, 2^k)),
\]
give each bucket \(k\) of size \(R_k = |S_k|\) its own independent signing and multiset sum of length \(2 L_k\), and pay \(s_k\) raw reads per selected term in bucket \(k\).

**Theorem 1 (Unmaterialized and hybrid-tensored query obstruction).**
1. *(Purely unmaterialized block-rank querying):* *For any exact decomposition of \(T_{B_1,B_2,B_3}\) on inner blocks \(m_i = d/B_i\) (\(i=1,2,3\)), with universal signing discrepancy \(L_k = \Theta(d\sqrt{R_k m_1 m_2 m_3})\) per dyadic bucket \(k\), the total raw-input query cost satisfies*
   \[
   \sum_k L_k s_k = \Omega(d^{5/2}),
   \]
   *with zero logarithmic loss, independent of \(R\), \((B_1,B_2,B_3)\), and the base field.*
2. *(Hybrid materialized/unmaterialized tensoring):* *Consider a two-level tensored decomposition \(T_d = T_{B_1,B_2,B_3}\otimes T_{C_1,C_2,C_3}\otimes T_{m_1,m_2,m_3}\) (\(B_i C_i m_i = d\)), where the outer \(B\)-decomposition of rank \(R_{\mathrm{mat}}\) has its tables materialized (volume \(\mathrm{Mat} = R_{\mathrm{mat}}\max(d^2/(B_1 B_2), d^2/(B_2 B_3), d^2/(B_1 B_3))\)) and the inner \(C\)-decomposition is queried on the fly from the materialized outer tables with arbitrary dyadic sparsity bucketing and universal discrepancy \(L_k = \Theta(d\sqrt{R_{\mathrm{mat}} R_k m_1 m_2 m_3})\). Then \(V_C := C_1 C_2 C_3\) cancels identically, and*
   \[
   \mathrm{Mat} + \sum_k L_k s_k = \Omega\!\left(d^2 V_B^{(\omega-2)/3} + d^{5/2} V_B^{(\omega-3)/6}\right) \ge \Omega\!\left(d^{2 + \frac{\omega-2}{\omega-1}}\right) = \Omega\!\left(d^{11/5}\right) \quad (\omega = 9/4),
   \]
   *where \(V_B := B_1 B_2 B_3\).*

*Proof.* Let \(W_k := \sum_{a\in S_k} |E(a)|\) be the number of triples of \(T_{B_1,B_2,B_3}\) (or \(T_{C_1,C_2,C_3}\) in part 2) covered by bucket \(k\). For every \(a\in S_k\), \(s(a)\le 2 s_k\), so Lemma 1 gives \(27 |E(a)|^2 \le 8 s_k^3\), and summing over the \(R_k\) terms of \(S_k\) gives
\[
27 W_k^2 \le 8 R_k^2 s_k^3.
\]
Since \(s_k \ge 3\), we have \(8 s_k^3 \le 3 s_k^4\), so \(27 W_k^2 \le 3 (R_k s_k^2)^2\), i.e., \(3 W_k \le R_k s_k^2\). Writing \(q_k := \lceil \sqrt{R_k}\, s_k \rceil\) (or working directly over \(\mathbb R\) with \(q_k = \sqrt{R_k}\,s_k\)), we obtain \(3 W_k \le q_k^2\). Summing over all buckets \(k\) and using \(\sum_k q_k^2 \le (\sum_k q_k)^2\) yields
\[
3 V \le 3 \sum_k W_k \le \sum_k q_k^2 \le \left(\sum_k q_k\right)^2,
\]
where \(V = B_1 B_2 B_3\) in part 1 and \(V = C_1 C_2 C_3\) in part 2. Hence \(\sum_k \sqrt{R_k}\, s_k \ge \sqrt{3 V}\).

In part 1, \(L_k s_k = \Theta(d\sqrt{R_k d^3 / V}\, s_k) = \Theta(d^{5/2} V^{-1/2} \sqrt{R_k}\, s_k)\), so summing over \(k\) cancels \(V^{1/2}\) identically and gives \(\sum_k L_k s_k = \Omega(d^{5/2})\).

In part 2, \(L_k s_k = \Theta(d\sqrt{R_{\mathrm{mat}} R_k d^3 / (V_B V_C)}\, s_k) = \Theta(d^{5/2}\sqrt{R_{\mathrm{mat}}/V_B}\, V_C^{-1/2}\sqrt{R_k}\, s_k)\). Summing over \(k\) cancels \(V_C^{1/2}\) identically and yields \(\sum_k L_k s_k = \Omega(d^{5/2}\sqrt{R_{\mathrm{mat}}/V_B})\). By cyclic tensoring of \(T_{B_1,B_2,B_3}\), \(R_{\mathrm{mat}} \ge V_B^{\omega/3}\) and \(\max(B_1,B_2,B_3) \ge V_B^{1/3}\), giving \(\mathrm{Mat} \ge d^2 V_B^{(\omega-2)/3}\) and \(\sum_k L_k s_k = \Omega(d^{5/2} V_B^{(\omega-3)/6})\). Optimizing over \(V_B \in [1, d^3]\) balances the two terms at \(V_B = d^{3/(\omega-1)}\) with value \(d^{2+(\omega-2)/(\omega-1)}\) (\(d^{11/5}\) at \(\omega=9/4\)). \(\square\)

---

## 2. Biased basis-alignment static-signing discrepancy bound (valid at \(m=1\))

The block-moment discrepancy bound of [discrepancy-lower-bound-for-signed-block-matrix-products.md](discrepancy-lower-bound-for-signed-block-matrix-products.md) scales as \(\Omega(m^{5/2}\sqrt{R}/\sqrt{3+\mu/m})\), which degrades to \(d^{\omega/2 - 1}\) when \(m=1\) (i.e., a full \(d\times d\) rank-\(R\) decomposition with no inner schoolbook blocks). We now prove a complementary static-signing lower bound that requires **zero block structure** and remains large all the way down to \(m=1\).

Let \(u_a\in\mathbb F_2^{n_1}\setminus\{0\}\), \(v_a\in\mathbb F_2^{n_2}\setminus\{0\}\), \(w_a\in\mathbb F_2^{n_3}\setminus\{0\}\) (\(a=1,\dots,R\)) be pairwise distinct triples of nonzero \(\mathbb F_2\)-linear forms (over \(\mathbb F_2\), any duplicate triple cancels modulo 2 and can be removed), and set
\[
r_{\max} := \max\bigl(\dim\operatorname{span}\{u_a\},\; \dim\operatorname{span}\{v_a\},\; \dim\operatorname{span}\{w_a\}\bigr).
\]
For any static signing \(\sigma\in\{\pm 1\}^R\) and arbitrary two-bank corrections \(g_1(A,B), g_2(B,Z), g_3(A,Z)\), consider
\[
F(A,B,Z) := \sum_{a=1}^R \sigma_a\, u_a(A)\, v_a(B)\, w_a(Z) + g_1(A,B) + g_2(B,Z) + g_3(A,Z),
\]
where \(u_a(A)\in\{0,1\}\) denotes the parity \(\langle u_a, A\rangle \bmod 2\).

**Theorem 2 (Biased basis-alignment discrepancy lower bound).** *For every reduced family of \(R\) pairwise distinct nonzero triples, every static signing \(\sigma\in\{\pm 1\}^R\), and every choice of two-bank corrections \(g_1, g_2, g_3\),*
\[
\max_{A,B,Z} |F(A,B,Z)| \ge \frac{1}{8}\max\!\left(\sqrt{R},\; \frac{r_{\max}^2}{4 R}\right) \ge \frac{r_{\max}^{2/3}}{8\cdot 4^{1/3}}.
\]
*In particular, for every reduced rank-\(R\) bilinear decomposition of the \(d\times d\) binary matrix-multiplication tensor \(T_d\) (where \(r_{\max}=d^2\)),*
\[
\max_{A,B,Z}|F(A,B,Z)| \ge \frac{1}{8}\max\!\left(\sqrt{R},\; \frac{d^4}{4 R}\right) \ge \frac{d^{4/3}}{8\cdot 4^{1/3}},
\]
*and at \(R = d^{9/4}\) this gives \(\max|F| \ge d^{7/4}/32\).*

*Proof.* By symmetry across the three banks, assume \(\dim\operatorname{span}\{w_a\} = r_3 = r_{\max}\). Applying the three-bank zero-mean projection \(\Pi_3\) of [discrepancy-lower-bound-for-signed-block-matrix-products.md](discrepancy-lower-bound-for-signed-block-matrix-products.md) annihilates \(g_1, g_2, g_3\) and leaves
\[
(\Pi_3 F)(A,B,Z) = -\frac{1}{8}\sum_{a=1}^R \sigma_a\,\chi_{u_a}(A)\,\chi_{v_a}(B)\,\chi_{w_a}(Z) =: -\frac{1}{8} H(A,B,Z),
\]
where \(\chi_u(A) = (-1)^{\langle u, A\rangle}\). Since \(\Pi_3 F\) is a signed average of 8 evaluations of \(F\), \(\max|F|\ge \frac{1}{8}\max|H|\).

First, because the \(R\) triples \((u_a, v_a, w_a)\) are pairwise distinct, the characters \(\chi_{u_a}(A)\chi_{v_a}(B)\chi_{w_a}(Z)\) are orthonormal over uniform \((A,B,Z)\), so Parseval's identity gives \(\mathbb E[H^2] = R\) and hence \(\max|H|\ge\sqrt{R}\).

Second, choose an index subset \(I\subseteq\{1,\dots,R\}\) of size \(|I|=r_3\) such that \(\{w_b : b\in I\}\) is linearly independent over \(\mathbb F_2\) and spans \(\operatorname{span}\{w_a : a\in[R]\}\). For every \(a\notin I\), write the unique expansion \(w_a = \bigoplus_{b\in I} c_{a,b} w_b\) with \(c_{a,b}\in\{0,1\}\), and let \(k_a = \sum_{b\in I} c_{a,b}\) be its Hamming weight.

Fix any bias \(p\in(0,1]\). Sample \((A,B)\in\mathbb F_2^{n_1}\times\mathbb F_2^{n_2}\) uniformly at random, and independently sample \(\alpha\in\{\pm 1\}^I\) with \(\mathbb E[\alpha_b] = p\) for each \(b\in I\). Because \(\{w_b : b\in I\}\) is linearly independent over \(\mathbb F_2\), there exists \(Z^* = Z^*(A,B,\alpha)\in\mathbb F_2^{n_3}\) simultaneously satisfying
\[
\chi_{w_b}(Z^*) = \alpha_b\,\sigma_b\,\chi_{u_b}(A)\,\chi_{v_b}(B) \qquad (\forall b\in I).
\]
Now evaluate \(Q(p) := \mathbb E_{A,B,\alpha}[H(A,B,Z^*)]\):
- Each basis term \(b\in I\) contributes \(\mathbb E[\sigma_b^2 \alpha_b] = p\), for a total of \(r_3\, p\).
- Each non-basis term \(a\notin I\) satisfies \(\chi_{w_a}(Z^*) = \prod_{b : c_{a,b}=1}\chi_{w_b}(Z^*)\), so
  \[
  \sigma_a\,\chi_{u_a}(A)\,\chi_{v_a}(B)\,\chi_{w_a}(Z^*)
  = \left(\sigma_a\prod_{b:c_{a,b}=1}\sigma_b\right)\left(\prod_{b:c_{a,b}=1}\alpha_b\right)
    \chi_{u_a\oplus\bigoplus_b c_{a,b} u_b}(A)\,\chi_{v_a\oplus\bigoplus_b c_{a,b} v_b}(B).
  \]
  Taking expectation over uniform \((A,B)\) first: by Walsh orthogonality, any term with \(u_a\ne\bigoplus_b c_{a,b} u_b\) or \(v_a\ne\bigoplus_b c_{a,b} v_b\) vanishes identically. Let \(S_{\mathrm{dep}}\subseteq[R]\setminus I\) be the set of surviving **dependent** triples where both equalities hold, and put \(D := |S_{\mathrm{dep}}| \le R - r_3\).
- For every \(a\in S_{\mathrm{dep}}\), we cannot have \(k_a = 0\) (since \(w_a\ne 0\)) nor \(k_a = 1\) (which would make \((u_a,v_a,w_a)=(u_b,v_b,w_b)\) for some \(b\in I\), contradicting distinctness). Hence \(k_a \ge 2\), and taking expectation over independent \(\alpha_b\) yields magnitude \(p^{k_a} \le p^2\).

Therefore, for every \(p\in(0,1]\),
\[
\max_{A,B,Z}|H(A,B,Z)| \ge Q(p) \ge r_3\, p - D\, p^2.
\]
Setting \(p = 1\) when \(2 D \le r_3\) gives \(\max|H|\ge r_3 - D \ge r_3/2 \ge r_3^2/(4R)\); setting \(p = r_3/(2D)\in(0,1)\) when \(2 D > r_3\) gives \(\max|H|\ge r_3^2/(4D)\ge r_3^2/(4R)\). Thus \(\max|H|\ge r_3^2/(4R)\) unconditionally. Combining with \(\max|H|\ge\sqrt{R}\) and \(\max|F|\ge\frac{1}{8}\max|H|\) completes the proof. \(\square\)

**Corollary 1 (Dependent-free tensor powers and Strassen).** *Suppose a reduced base decomposition of \(T_b\) has all \(u_a,v_a,w_a\ne 0\) and admits a \(w\)-basis \(I\) with \(D_{\mathrm{dep}} = 0\). Then for every \(j\ge 1\) and \(m\ge 1\), the tensored block decomposition \(T_b^{\otimes j}\otimes T_m^{\mathrm{schoolbook}}\) also has \(D_{\mathrm{dep}} = 0\) relative to \(I^{\otimes j}\times I_{\mathrm{sch}}\). Setting \(p=1\) in Theorem 2 yields*
\[
\max_{A,B,Z}|F(A,B,Z)| \ge \frac{d^2}{8} \qquad (d = b^j m)
\]
*for every static signing and arbitrary two-bank corrections. In particular, \(2\times 2\) Strassen satisfies \(D_{\mathrm{dep}}=0\), so every block-Strassen decomposition at any \(m\ge 1\) has worst-case static-signing discrepancy \(\ge d^2/8\); and since every rank term of \(j\)-fold Strassen has sparsity \(s(a)\ge 3\cdot 2^{2j/3} = 3 d^{2/3}\) at \(m=1\), even using actual static-signing discrepancy (rather than the universal \(d\sqrt{M}\) bound) forces \(\Omega(d^{8/3})\) unmaterialized query volume for full Strassen.*

*Proof.* Under Kronecker products over \(\mathbb F_2\), a basis \(I_1\) for \(\{w^{(1)}\}\) and \(I_2\) for \(\{w^{(2)}\}\) tensor to a basis \(I_1\times I_2\) for \(\{w^{(1)}\otimes w^{(2)}\}\), with expansion coefficients \(c_{(a_1,a_2),(b_1,b_2)} = c_{a_1,b_1} c_{a_2,b_2}\). Hence
\[
\bigoplus_{(b_1,b_2)\in I_1\times I_2} c_{a_1,b_1} c_{a_2,b_2}\,(u_{b_1}\otimes u_{b_2})
= \left(\bigoplus_{b_1} c_{a_1,b_1} u_{b_1}\right) \otimes \left(\bigoplus_{b_2} c_{a_2,b_2} u_{b_2}\right).
\]
Since all base vectors are nonzero, a tensor product \(x_1\otimes x_2\) over \(\mathbb F_2\) equals \(u_{a_1}\otimes u_{a_2}\ne 0\) if and only if \(x_1=u_{a_1}\) and \(x_2=u_{a_2}\) (and likewise for \(v\)). Thus a pair \((a_1,a_2)\notin I_1\times I_2\) is dependent only if one of \(a_1\notin I_1\) or \(a_2\notin I_2\) is dependent in its factor. Both \(2\times 2\) Strassen (verified by direct check) and \(T_m^{\mathrm{schoolbook}}\) (taking \(I_{\mathrm{sch}}=\{(i,1,k)\}\), where every \(h\ge 2\) has \(k_a=1\) and different \((u,v)\)) have \(D_{\mathrm{dep}}=0\). \(\square\)

---

## 3. Verification, scope, and what remains open

- **Lean 4 formalization:** [LoomisWhitneyAndBasisDiscrepancy.lean](../lean/LoomisWhitneyAndBasisDiscrepancy.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero external dependencies beyond `Std`, proving:
  - `loomis_whitney_3d`: exact discrete 3D Loomis–Whitney inequality `(#E)^2 ≤ |SU| · |SV| · |SW|` in pure `Nat`;
  - `am_gm_3_nat` and `term_lw_amgm`: `27 * (#E)^2 ≤ (|SU| + |SV| + |SW|)^3`;
  - `bucket_single_bound` and `bucket_query_lower_bound`: zero-log-loss bucketed bound `3 * (∑_k W_k) ≤ (∑_k q_k)^2`;
  - `walsh_sum_zero`: exact orthogonality of nontrivial Walsh characters over `Bool^n`;
  - `basis_alignment_quad_max`: exact integer-cleared quadratic optimization `r3^2 ≤ 4 * R * M`.
- **Executable audit:** [loomis_whitney_and_basis_discrepancy_audit.py](../audits/loomis_whitney_and_basis_discrepancy_audit.py) passes 500 random 3D Loomis–Whitney trials, verifies the Strassen \(2\times 2\) and \(4\times 4\) sparsity moments and bucketed bounds, exhaustively checks all 128 static signings of \(2\times 2\) Strassen (confirming \(D_{\mathrm{dep}}=0\) and \(\min_\sigma\max|H|=7\)), confirms \(D_{\mathrm{dep}}=0\) on \(4\times 4\) Strassen, and verifies the exact biased-expectation polynomial \(Q(p)\) on all 128 signings of a synthetic \(D_{\mathrm{dep}}=4\) family.
- **Honest scope and remaining open routes:**
  - These are obstructions to specific signed-block-product exact bit-network architectures in odd characteristic; they do not establish a superlinear RAM lower bound for unrestricted 3-SAT.
  - **What remains open on the exact-network side:**
    1. *Input-adaptive (non-static) signings* or algebraic identities outside signed rank-1 multiset sums (such as the mod-4 determinant \(\det(I+2ZAB)\) or higher-order tensor contractions).
    2. *Non-tensored arbitrary splitting* \(T_B = T_{\mathrm{mat}} + T_{\mathrm{raw}}\) where a sub-rank subset \(S_{\mathrm{mat}}\) is materialized and \(S_{\mathrm{raw}}\) is queried directly; bounding this without tensor structure connects directly to 3-tensor rigidity of \(T_B\).
    3. For **actual** (non-universal) static-signing discrepancy at \(m=1\), Theorem 2 gives \(d^{7/4}\) at \(R=d^{9/4}\) (and \(d^2\) whenever \(D_{\mathrm{dep}}=0\)), whereas the universal signing bound is \(d\sqrt{R}=d^{17/8}\); closing the remaining \(d^{7/4}\text{ vs. }d^{17/8}\) gap for general decompositions with \(D_{\mathrm{dep}}>0\) remains open.
