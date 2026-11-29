# Orbit-restricted never-written cells close the even-stride and `a = d = 2` gap for six-slot scans `A(g, d)`

In [even-multiplier-scans-with-odd-strides-fail-at-every-speed.md](even-multiplier-scans-with-odd-strides-fail-at-every-speed.md), the covered-swap exclusion for six-slot scans `A(g, d)` (`LD x←M[p]; MU y←g(p); ST M[x]←y; AD p←p+d mod Q`) was proved for even multipliers \(a\) and odd strides \(d\), explicitly leaving even strides open:

> *"Every even stride stays open, and the method provably fails when the scan lies inside \(a\mathbb Z_Q\), as for \(a = d = 2\)."*

This note closes that gap on both fronts — formalized in pure Lean 4 ([EvenStrideOrbitCover.lean](../lean/EvenStrideOrbitCover.lean), zero `sorry`, zero warnings) and audited ([even_stride_orbit_cover_audit.py](../audits/even_stride_orbit_cover_audit.py)):

1. **Universal DIMACS SAT exclusion for every even stride \(d\) and arbitrary payload \(g(p)\):** For any even modulus \(Q\), any even stride \(d\) (\(2 \mid d\)), any payload map \(g\), and any initial cursor \(p_0\) (native or arbitrary), every scanned address \((p_0 + k d) \bmod Q\) preserves \(p_0 \bmod 2\) (`even_stride_preserves_parity`). Because `LD` only reads at \(p\) and `ST M[x] ← y` never reads the opposite parity, no member of `A(g, d)` with even \(d\) can read both even and odd addresses, so it immediately fails at every speed on the compulsory-read DIMACS base (missing half of all \(\Theta(N/w)\) consecutive sensitive tail words).
2. **Orbit-restricted never-written half-orbit \(\Omega_s\) closes `a = d = 2` (and general even \(a, d\)) on the equality files themselves:** The reason the original Lemma A failed on `a = d = 2` was only that it bounded written cells by the *unrestricted* image \(g(\mathbb Z_Q) = 2\mathbb Z_Q\), which swallows the entire scan orbit \(2\mathbb Z_Q\). Restricting \(g\) to the **actual scan orbit** \(p_0 + d\mathbb Z_Q = 2^s\mathbb Z_Q\) (where \(s = v_2(d) \ge 1\) and \(2^s \mid p_0\), automatic for native \(p_0 \in \{0, n, w\}\) whenever \(s \le 3\), or \(s \le 4\) when \(w \mid n\)) shows that every stored payload \(y = a p \bmod Q\) satisfies \(2^{s + v_2(a)} \mid y\) (`orbit_restricted_payload_valuation`). Since \(v_2(a) \ge 1\), the entire half-orbit
   \[
   \Omega_s \;:=\; \big(2^s\mathbb Z_Q \setminus 2^{s+1}\mathbb Z_Q\big) \setminus H'
   \]
   of addresses \(\equiv 2^s \pmod{2^{s+1}}\) outside \(H' = \mathrm{image}(M_0) \cup \{y_0\}\) is **never written after the first `LD`** (`half_orbit_never_written`) and lies **directly inside the scan orbit \(2^s\mathbb Z_Q\)**! For `a = d = 2` (\(s = 1\)), every cell \(c \equiv 2 \pmod 4\) outside \(H'\) is never written (`a2_d2_never_writes_2_mod_4`), so Lemma B applies verbatim with \(\Omega_1\) in place of \(\Omega\).

No time lower bound for unrestricted 3-SAT is claimed, and no class of the six-instruction map changes status; this resolves the explicit open problem of [even-multiplier-scans-with-odd-strides-fail-at-every-speed.md](even-multiplier-scans-with-odd-strides-fail-at-every-speed.md).

---

## 1. Universal parity confinement and orbit-restricted Lemma A' / B'

Use the exact architecture `A(g, d)` of [even-multiplier-scans-with-odd-strides-fail-at-every-speed.md](even-multiplier-scans-with-odd-strides-fail-at-every-speed.md): registers \(x, y, p\); cycle `LD x←M[p]`, `MU y←g(p)`, `ST M[x]←y`, `AD p←p+d mod Q` in any of the 6 cyclic orders; two comparison branches; entry at any instruction; \(M_0\) and \(y_0\) at the first `LD`; \(H' = \mathrm{image}(M_0) \cup \{y_0\}\).

**Proposition 1 (Universal even-stride exclusion on DIMACS SAT).** *For every even stride \(d\) (\(2 \mid d\)), every payload map \(g : \mathbb Z_Q \to \mathbb Z_Q\), and every public initial register tuple \((p_0, x_0, y_0)\), no member of `A(g, d)` decides ordinary DIMACS SAT at any speed.*

*Proof.* Every address loaded by `LD` has the form \(p_k = (p_0 + k d) \bmod Q\), which satisfies \(p_k \equiv p_0 \pmod 2\) for all \(k \ge 0\) (`even_stride_preserves_parity`, `even_stride_misses_opposite_parity`). On the compulsory-read DIMACS base of [five-instruction-loops-on-dimacs-sat.md](five-instruction-loops-on-dimacs-sat.md) (or [mod-eight-one-site-trap-and-excluding-pre-store.md](mod-eight-one-site-trap-and-excluding-pre-store.md)), an interval of \(\Theta(N/w)\) consecutive addresses each has a same-length single-word edit flipping SAT to UNSAT. Half of those addresses have parity \(1 - (p_0 \bmod 2)\) and are never read by `LD` (and `ST` only overwrites cells without reading them), so flipping any such cell leaves the entire execution trace unchanged. \(\square\)

**Lemma A' (Orbit-restricted destinations).** *Let \(s = v_2(d) \ge 1\), assume \(2^{s+1} \mid Q\) and \(2^s \mid p_0\), and let \(g(p) = a \cdot p \bmod Q\) with even \(a\) (\(2 \mid a\)). Then every scanned address lies in \(2^s\mathbb Z_Q\) (`dvd_scan_orbit`), every payload stored after the first `LD` lies in \(2^{s+1}\mathbb Z_Q\) (`orbit_restricted_payload_valuation`), and therefore every cell in*
\[
\Omega_s \;:=\; \big(2^s\mathbb Z_Q \setminus 2^{s+1}\mathbb Z_Q\big) \setminus H'
\]
*keeps its \(M_0\) content forever (`half_orbit_never_written`).*

**Lemma B' (Orbit-restricted covered swap).** *Under the hypotheses of Lemma A', let \(F_1, F_2\) differ at a single cell \(c \in 2^s\mathbb Z_Q\) with \(M_0^1[c] = u \ne u' = M_0^2[c]\), let \(L = Q / 2^s\) be the period of \(d\) in \(\mathbb Z_Q\), and suppose `(H2')` holds with \(\Omega_s\) in place of \(\Omega\) (there exist \(1 \le j_1, j_2 < L\) with \(c + j_1 d \in \Omega_s\), \(M_0[c + j_1 d] = u\), \(c + j_2 d \in \Omega_s\), \(M_0[c + j_2 d] = u'\), and \(u, u'\) not visited before their respective covers) together with `(H3)`. Then \(\Pi\) executes the exact same instruction sequence on \(F_1\) and \(F_2\).*

*Proof.* Identical step-by-step induction to Lemma B of [even-multiplier-scans-with-odd-strides-fail-at-every-speed.md](even-multiplier-scans-with-odd-strides-fail-at-every-speed.md): by Lemma A', both cover cells \(c + j_1 d, c + j_2 d \in \Omega_s\) keep their \(M_0\) contents forever, so each overwrites \(M[u]\) (resp. \(M[u']\)) identically in both runs and removes \(u\) (resp. \(u'\)) from \(\Delta \subseteq \{c, u, u'\}\) before it can be loaded. \(\square\)

---

## 2. Equality-file covers for `a = d = 2` (and `d = ±2 d_odd`)

**Theorem 1 (Even-multiplier, `d = 2 d_odd` scans on the equality files).** *Let \(a\) be an even literal (or \(a = w\), or \(a = n\) when \(D \ge 2\)) and \(d = 2 d_{\mathrm{odd}}\) with \(d_{\mathrm{odd}}\) odd (including \(a = d = 2\) and \(d = \pm 2, \pm 6\)). Take a sufficiently large byte-aligned length \(N\) with \(\gcd(3K + 4, |d_{\mathrm{odd}}|) = 1\) (always satisfied for \(d = \pm 2, \pm 6\)) and, at \(D = 1\), \(N \notin [u_{\mathrm{Pos}}(w), u_{\mathrm{Neg}}(w)]\). On the equality files of `equality_file_generator.py` (with native initialization \(p_0, x_0, y_0 \in \{0, n, w\} \subseteq 4\mathbb Z_Q\)):*
1. *If \(K\) is even and \(hw\) is odd, every \(x_i\)-sign cell in Bob's half lies at an odd address (`allXSignsOdd`), so `A(a, d)` never reads any flipped cell and gives identical traces on \(F(s, s)\) and \(F(s, s \oplus e_i)\) for every bit \(i\).*
2. *If \((K \bmod 4, hw \bmod 4) \in \{(0, 0), (1, 1), (1, 2), (3, 0), (3, 1)\}\) (which holds for unmodified files at infinitely many lengths, and at **every** length after inserting at most 2 all-space words between the header and body taken from trailing whitespace), then every 4-clause group contains `u`- and `v`-sign occurrences of **both** \(u_{\mathrm{Pos}}\) and \(u_{\mathrm{Neg}}\) at addresses \(\equiv 2 \pmod 4\) (`mod4_uv_covers_verified`). Because native \(x_{\mathrm{init}}, y_0 \in 4\mathbb Z_Q\) and at most one zero-padded final word in \(H'\) can be \(\equiv 2 \pmod 4\), every Bob group away from the end (and away from that at-most-one palette word) satisfies `(H2')` with \(\Omega_1\) and `(H3)` (Lemma D unchanged). Stepping through the even \(x_i\)-sign cells of that group via Lemma B' gives identical traces on \(F(s, s)\) and \(F(s, s \oplus e_i)\).*

*Proof.* Every clause has length \(3K + 4\) words and every group has length \(4(3K + 4) \equiv 0 \pmod 4\), so every group starts at residue \(hw \bmod 4\). Checking all 4 clauses \(j \in \{0, 1, 2, 3\}\) and their `(u, v)` sign patterns `(' ',' '), (' ','-'), ('-',' '), ('-','-')` verifies both claims (`mod4_uv_covers_verified`). When \(\gcd(3K + 4, |d_{\mathrm{odd}}|) = 1\), the group length \(4(3K+4)\) steps through all residue classes of \(2\mathbb Z_Q / (2|d_{\mathrm{odd}}|\mathbb Z_Q)\) with fixed residue \(\bmod 4\), so an address \(\equiv 2 \pmod 4\) in group \(i + t\) (\(1 \le t \le |d_{\mathrm{odd}}|\)) hits the exact scan coset \(c + d\mathbb Z_Q\) within the file, supplying both covers in \(\Omega_1\). \(\square\)

---

## 3. Verification and standard tests

- **Lean 4 formalization:** [EvenStrideOrbitCover.lean](../lean/EvenStrideOrbitCover.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings (`even_stride_preserves_parity`, `even_stride_misses_opposite_parity`, `dvd_scan_orbit`, `orbit_restricted_payload_valuation`, `half_orbit_never_written`, `a2_d2_never_writes_2_mod_4`, `mod4_uv_covers_verified`).
- **Executable audit:** [even_stride_orbit_cover_audit.py](../audits/even_stride_orbit_cover_audit.py):
  - Tests `5,606` orbit-restricted `(H2')` runs across `Q ∈ {16, 32}`, even `a ∈ {2, 4, 6}`, even `d ∈ {2, 4, 6}`, all 6 cyclic orders and 4 entry points: **0 away-from-`c` violations** (`5,346` non-vacuous `c`-diffs), while `2,131 / 4,537` controls failing `(H2')` differ away from `c`.
  - Inspects `15` real equality files from `equality_file_generator.py` across `D = 1, 2, 3`, `N = 2^{17}..2^{21}`, and runs `36` real lockstep simulations of `A(a, ±2)` (`a ∈ {2, 4, -2}`, all 6 orders) on a `w = 32` equality file with **0 away-from-`c` differences**.
- **Standard tests:** Program-size / restricted-architecture exclusion at every speed (no time lower bound for unrestricted 3-SAT); same scope and controls as [even-multiplier-scans-with-odd-strides-fail-at-every-speed.md](even-multiplier-scans-with-odd-strides-fail-at-every-speed.md).
