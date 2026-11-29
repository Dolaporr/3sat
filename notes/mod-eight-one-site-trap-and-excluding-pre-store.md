# Mod-8 one-site traps exclude `L1S1A1B3 G{LA} pre:S` and close the parity row with odd entry words

In [one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md](one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md) (Section 9), the 10 remaining one-site classes of the six-instruction map (23,832 PRE labeled graphs) were blocked at two rows of the [one-site theorem](read-only-ram-with-one-arithmetic-site.md):
- the **parity row** (multiplication involving \(y\), and additive/subtractive forms with two mutable sources or a fixed even operand), once a prologue numerical instruction (`pre:A`, `C:A`) produces an odd entry word \(z\) or a one-time `pre:S` plants an odd literal \(c_{\mathrm{lit}}\);
- the **cursor row** \(y \gets y \pm z\) with a length-dependent stride \(z\) held in a register.

Replacing the even-word base of property 1 by a **mod-8 property-1 base** (every original word, \(N\), and \(w\) divisible by 8) yields three elementary modular invariants that:

1. **Completely exclude `L1S1A1B3 G{LA} pre:S`** (all 6,840 labeled graphs: 4,824 PRE graphs + 2,016 1V graphs already covered by Lemma V), at every speed. This reduces the six-instruction map's open one-site classes from 10 to 9 (removing over 20% of the remaining 23,832 one-site PRE graphs, moving the map from 969/36/14 to 970/35/14).
2. **Close the entire multiplicative row and all non-stride additive/subtractive rows across all 10 remaining one-site classes**, even with arbitrary odd entry registers computed by `pre:A`, `pre:A,pre:A`, `C:A`, or `pre:A,pre:L`. In the 9 remaining `S0` one-site classes, the *only* surviving operation is a length-dependent stride \(y \gets y \pm z\) held unchanged in a register \(r \ne y\).

Nothing here is a time lower bound for unrestricted 3-SAT; these are unconditional program-size exclusions in the five-slot machine at every speed.

---

## 1. The mod-8 property-1 DIMACS base

In the little-endian five-slot machine (\(w = 16\lceil\log_2(N+2)/16\rceil\)), \(w/8\) is always even, so every word boundary falls on an **even byte offset**. Moreover, the ASCII codes of `'p'` (`0x70 = 112`), `' '` (`0x20 = 32`), `'0'` (`0x30 = 48`), and `'8'` (`0x38 = 56`) are all divisible by 8.

**Lemma 1 (Mod-8 property-1 base).** *For every \(j \ge 27\) (so \(w \ge 96\), \(w/8 \ge 12\)), there is a satisfiable comment-free proper ASCII DIMACS 3-CNF base with \(10^j\) clauses and byte-aligned bit length \(N\) such that:*
1. *Every little-endian \(w\)-bit word of the base — and of every single-word sign edit below — is divisible by 8, and \(0, N, w\) are all divisible by 8.*
2. *The distinct word palette \(H\) (including zero) has bounded size \(|H| = O(1)\) independent of \(j\).*
3. *For every sufficiently large \(j\) (\(w \ge 256\), i.e., \(w/8 \ge 32\)), every full interior tail word (a contiguous interval of \(k = \Theta(N/w)\) word addresses) contains a complete 16-byte tail clause whose three sign bytes sit at odd offsets inside that single word; flipping those three bytes from `' '` to `'-'` produces a same-length unsatisfiable proper 3-CNF.*

*Construction.* Use five variables named solely with digits `'8'` and `'0'`: payload variables `8`, `80`, `88` and forcing dummies `800`, `808`.
- **Header:** `p cnf 808 1` (11 bytes, strictly inside word 0 once \(w/8 \ge 12\), with byte 0 = `'p'` \(\equiv 0\pmod 8\)) followed by \(j\) copies of `'0'`, an optional `' '` to make the pre-newline length odd, and `'\n'` at an odd offset (even total length). Every even byte offset in the header past word 0 is `'0'` or `' '`.
- **Forcing prefix:** 12 proper 3-clauses `(v ∨ ±800 ∨ ±808)` for `v ∈ {8, 80, 88}`, formatted with spaces so that every `'-'` and `'\n'` lies at an odd byte offset and every line has even byte length. Every even offset holds `' '`, `'0'`, or `'8'`. These force `8 = 80 = 88 = true`.
- **Tail:** \(10^j - 12\) copies of the 16-byte line:
  ```text
  Base:  "  8   80  88 0 \n"   (even offsets: ' ','8',' ','8',' ','8',' ',' ')
  Edit:  " -8  -80 -88 0 \n"   (diffs at odd offsets 1, 5, 9 only)
  ```
  Since the tail has byte period 16 and \(w/8 \ge 32\) is even, every full interior tail word contains at least one complete 16-byte tail clause, and the tail contributes at most \(16/\gcd(w/8, 16) \le 8\) distinct word values to \(H\). Together with the header and 12 forcing clauses, \(|H| \le 32\) uniformly in \(j\). \(\square\)

---

## 2. Three mod-8 invariants for one-site loops

Let \(Q = 2^w\) (\(8 \mid Q\)). Inside the unique LOAD-bearing recurrent part \(R\) of a one-site class, memory is static (no STORE lies in \(R\)), and the only numerical instruction is \(\iota\) with destination register \(y\).

**Lemma 2 (Mod-8 multiplicative coset invariant).** *Suppose every memory cell holds an even word except possibly a single odd value \(y_0\), and every multiplier operand supplied to \(\iota\) is either even or a single fixed odd value \(u_1\). Then:*
- *For \(y \gets y \cdot u\) (with \(u\) a literal or mutable register \(r \ne y\)), every odd value ever held by \(y\) across an arbitrary execution trace with arbitrary resets lies in \(\{y_0 \bmod 8,\; (y_0 u_1) \bmod 8\}\).*
- *For \(y \gets y \cdot y\), every odd value ever held by \(y\) lies in \(\{y_0 \bmod 8,\; 1\}\).*

*In both cases, \(y\) misses at least two of the four odd residue classes modulo 8 (at least \(\frac{1}{2}\) of all odd sensitive tail addresses).*

*Proof.* Every odd integer satisfies \(u^2 \equiv 1 \pmod 8\). Multiplying an even value by any integer stays even; resetting \(y\) to an even memory word makes \(y\) even; resetting \(y\) to the unique odd value \(y_0\) gives \(y \equiv y_0 \pmod 8\); multiplying \(y_0\) by \(u_1\) gives \(y_0 u_1 \pmod 8\); multiplying again by \(u_1\) returns to \(y_0 u_1^2 \equiv y_0 \pmod 8\). For squaring, every odd square is \(\equiv 1 \pmod 8\). The four odd residues \(\{1,3,5,7\}\) always contain at least two residues outside any two-element set. \(\square\)

**Lemma 3 (Mod-8 single-planted-cell trap for `G{LA} pre:S`).** *Suppose memory satisfies \(M[a] \equiv 0 \pmod 8\) for every \(a \ne a^*\) (with arbitrary planted value \(M[a^*] = v^*\)). Consider any execution trace of a loop whose only data instructions are `LOAD r ← M[y]` and one site \(\iota \in \{y \gets y+r,\; y \gets y-r,\; y \gets r-y\}\), started from arbitrary \((y_0, r_0)\). Let \(y_1\) be the address of the first `LOAD` whose residue modulo 8 lies outside \(C_0 := \{0, a^*, -a^*\} \pmod 8\) (or \(y_1 := 0\) if none occurs). Then **every** address ever loaded during the entire execution belongs to the at-most-5-residue set*
\[
\{0,\; a^*,\; -a^*,\; y_1,\; -y_1\} \pmod 8,
\]
*missing at least 3 of the 8 residue classes modulo 8.*

*Proof.* Until a `LOAD` occurs at an address outside \(C_0 \pmod 8\), every loaded address lies in \(C_0 \pmod 8\). On the first `LOAD` at an address \(y_1\) with \(y_1 \bmod 8 \notin C_0\), we necessarily have \(y_1 \ne a^*\), so `r ← M[y_1]` sets \(r \equiv 0 \pmod 8\). We claim that from this step onward the invariant
\[
r \equiv 0 \pmod 8 \quad\text{and}\quad y \bmod 8 \in \{y_1 \bmod 8,\; (-y_1) \bmod 8\}
\]
is preserved:
- Executing \(y \gets y \pm r\) preserves \(y \bmod 8\), and executing \(y \gets r - y\) negates \(y \bmod 8\), keeping \(y \bmod 8 \in \{y_1, -y_1\} \pmod 8\).
- Executing `LOAD r ← M[y]`: since \(y_1 \bmod 8 \notin \{a^*, -a^*\} \pmod 8\), neither \(y_1\) nor \(-y_1\) is congruent to \(a^* \pmod 8\), so \(y \ne a^*\) and \(M[y] \equiv 0 \pmod 8\), preserving \(r \equiv 0 \pmod 8\).

Thus every load after trapping also lies in \(\{y_1, -y_1\} \pmod 8\). Since \(|\{0, a^*, -a^*, y_1, -y_1\} \bmod 8| \le 5 < 8\), at least 3 of the 8 residue classes modulo 8 are never loaded. \(\square\)

**Lemma 4 (Mod-8 reverse-subtraction invariant with arbitrary entry registers).** *Suppose static memory satisfies \(M[a] \equiv 0 \pmod 8\) for all \(a\). Consider a read-only one-site machine with site \(y \gets r - y\) (\(r \ne y\)) and arbitrary `LOAD`s into \(y\) or \(r\), started from arbitrary entry values \((y_0, r_0)\) (possibly both odd). Let \(y_{\mathrm{snap}}\) be the value of \(y\) at the first `LOAD` into \(r\) (or \(0\) if never). Then every value ever held by \(y\) lies in the at-most-5-residue set*
\[
\{0,\; y_0,\; r_0,\; r_0 - y_0,\; -y_{\mathrm{snap}}\} \pmod 8,
\]
*missing at least 3 of the 8 residue classes modulo 8.*

*Proof.* Before \(r\) is first overwritten by a `LOAD`, \(r \equiv r_0 \pmod 8\) is fixed; starting from \(y_0\) or resetting \(y\) to \(0 \pmod 8\) via a `LOAD`, the involution \(y \mapsto r_0 - y\) keeps \(y \bmod 8 \in \{0, y_0, r_0, r_0 - y_0\} \pmod 8\). At the first `LOAD` into \(r\), \(y_{\mathrm{snap}} \bmod 8\) lies in that 4-element set and \(r\) becomes \(0 \pmod 8\) forever; thereafter \(y \mapsto r - y \equiv -y \pmod 8\) and resets \(y \gets 0 \pmod 8\) keep \(y \bmod 8 \in \{0, y_{\mathrm{snap}}, -y_{\mathrm{snap}}\} \pmod 8\). The union of both phases has at most 5 distinct residues modulo 8. \(\square\)

---

## 3. Complete exclusion of `L1S1A1B3 G{LA} pre:S` and status of the other 9 classes

**Theorem 1.** *Every program in `L1S1A1B3 G{LA} pre:S` (all 6,840 labeled graphs) fails to decide DIMACS SAT at every speed.*

*Proof.* The 2,016 single-verdict graphs are excluded by Lemma V of [one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md](one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md). For any of the 4,824 PRE graphs, the single `STORE` (`pre:S`) is strictly before \(R\) and executes at most once before any `LOAD` or `NUM` runs. Hence at entry to \(R\), every register holds a value in \(\{0, N, w\} \subseteq 8\mathbb Z\), and memory agrees with the input image except at most one public cell \(a^*\) holding a public payload \(v^* \in \{0, N, w\} \cup \Lambda\). Let \(\iota\) (destination \(y\)) be the single numerical site in \(R\) and `dst_L ← M[addr]` be the single `LOAD` in \(R\).

- **Site ignoring old \(y\); move, constant, comparison, bitwise, shift, rotation; \(y \gets c - y\) (literal \(c\)):** Excluded on the mod-8 base by the existing one-site bounds with \(B' = B \cup \{v^*\}\) (\(o(N/w)\) addresses read).
- **Multiplication involving \(y\) (\(y \cdot y\), \(y \cdot c\), \(y \cdot r\)):** At entry \(y \in 8\mathbb Z\) is even, so \(y\) has at most one odd reset value \(y_0 = v^*\), and any multiplier has at most one odd value \(u_1\) (literal \(c\) or \(v^*\)). Lemma 2 shows \(y\) misses at least 2 of the 4 odd residue classes mod 8; other registers hold at most \(O_P(1)\) odd values, and immediate loads add at most \(|\Lambda|\) addresses. Thus \(\Theta(N/w)\) sensitive tail words are never loaded.
- **\(y \gets y + y\) or \(y \gets y - y\):** Every output of \(\iota\) is even; at most \(O_P(1)\) odd addresses are ever loaded.
- **\(y \gets y \pm c\) (fixed program literal \(c\)):** Excluded on the word-aligned two-party equality family of [read-only-ram-with-one-arithmetic-site.md](read-only-ram-with-one-arithmetic-site.md): Alice and Bob add the public planted pair \((a^*, v^*)\) to \(B_0\) (at \(O(w)\) extra cost) and run the exact cursor protocol (which uses only that \(|c| = O_P(1)\), whether \(c\) is even or odd), yielding \(O_P(w) = o(k)\) total communication.
- **\(y \gets y \pm r\) or \(y \gets r - y\) (\(r \ne y\)):**
  - *If `dst_L ≠ r`:* \(r\) is never written after entry, so \(r \equiv r_0 \in \{0, N, w\} \subseteq 8\mathbb Z\) forever. Every load into \(y\) puts \(y \in H \cup \{v^*\}\), so \(y \bmod 8 \in \{0, v^*, -v^*\} \pmod 8\) forever (misses at least 5 of 8 residue classes mod 8).
  - *If `dst_L = r`:* then `dst_L ≠ y`, so \(y\) is never overwritten by `LOAD`. Check `addr` of `r ← M[addr]`:
    - `addr` a literal or register \(t \notin \{y, r\}\): constant address, reads at most 1 cell overall.
    - `addr = r`: pointer chase in static memory \(H \cup \{v^*\}\) from \(r_0 \in \{0, N, w\}\), reads at most \(|H| + 4 = O_P(1)\) cells overall.
    - `addr = y`: Lemma 3 applies directly, so every address ever loaded lies in at most 5 of the 8 residue classes mod 8, missing at least \(3/8\) of all sensitive tail words.

In every case, at all sufficiently large \(j\) (or byte-aligned equality lengths), the program errs or diverges. \(\square\)

**Theorem 2 (Closure of the parity row for the 9 remaining `S0` one-site classes).** *In every one of the 9 remaining `S0` one-site classes (where memory is 100% static and in \(8\mathbb Z\) on the mod-8 base, with arbitrary prologue-computed entry registers \(Z_{\mathrm{entry}}\) and at most one `pre:L` or `post:L`), no program decides DIMACS SAT unless its recurrent site \(\iota\) is \(y \gets y \pm r\) (\(r \ne y\)) with a prologue-computed odd/non-mod-8 stride \(z = r_0\) that stays unchanged in \(r\) while visiting sensitive words.*

*Proof.* Every non-parity, non-cursor row already survives arbitrary \(Z_{\mathrm{entry}}\) (bounded \(|B \cup Z_{\mathrm{entry}}|\)). For multiplication involving \(y\), memory is entirely even, so \(y\) has at most one odd value \(y_0 \in Z_{\mathrm{entry}}\) (any load into \(y\) makes \(y\) even forever) and the multiplier has at most one odd value \(u_1\) (a literal or \(r_0 \in Z_{\mathrm{entry}}\), since any load into \(r\) makes \(r\) even forever); Lemma 2 excludes it completely. For \(y \gets y + y\) and \(y \gets y - y\), outputs are always even. For \(y \gets y \pm c\) (fixed literal \(c\)), on the two-party equality family Alice and Bob first send the at-most-one `pre:L` word (\(O(w)\) bits), compute all entry registers \(Z_{\mathrm{entry}}\) publicly, add \(Z_{\mathrm{entry}}\) to \(B_0\), and run the \(O_P(w)\)-bit cursor protocol (with at most one `post:L` costing \(O(w)\) bits as in Lemma E). For \(y \gets r - y\), Lemma 4 forces \(y\) into at most 5 of 8 residue classes mod 8. Finally, for \(y \gets y \pm r\): if \(r_0 \equiv 0 \pmod 8\), then \(r \equiv 0 \pmod 8\) forever and \(y \bmod 8 \in \{0, y_0\} \pmod 8\); and if \(r_0 \not\equiv 0 \pmod 8\), then once \(r\) is ever overwritten by a `LOAD`, \(r \equiv 0 \pmod 8\) forever and \(y\) freezes at one residue class mod 8. Thus only an un-overwritten length-dependent stride \(y \gets y \pm z\) remains. \(\square\)

---

## 4. Verification and standard tests

- **Lean 4 formalization:** [ModEightOneSiteTrap.lean](../lean/ModEightOneSiteTrap.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings, formally proving `mul_trace_mod8_coset`, `sq_step_preserves`, `mul_misses_two_odd_classes`, `preS_trap_invariant`, `five_residues_miss_three`, and `revSub_trace_mod8`.
- **Executable audit:** [mod_eight_one_site_trap_audit.py](../audits/mod_eight_one_site_trap_audit.py) constructs the explicit mod-8 DIMACS base, verifies exact SAT/UNSAT on 25 edits at \(j=3\) with \(|H| = 18\) and all words divisible by 8 at \(w = 128, 256\), verifies single-word edit confinement and tail palette size 4 at \(j=80\) (\(w=288\)), and passes 30,000 adversarial execution traces (10,000 each for `G{LA} pre:S`, multiplication, and `revSub`).
- **Standard tests:** Program-size result at every speed (not a time lower bound). Passes the same three standard checks as [one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md](one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md): (a) the mod-8 base has an \(O(N/w)\)-step linear-time solver; (b) a 2-SAT analogue would behave identically (no SAT-specific hardness claimed); (c) fails relative to packed/multilinear oracles because one `LOAD` returns only one \(w\)-bit word.
- **Note on map tables:** Moving `L1S1A1B3 G{LA} pre:S` updates the six-instruction map conceptually from `969/36/14` (`61,872` REDUCES labeled graphs) to `970/35/14` (`55,032` REDUCES labeled graphs, of which `19,008` are one-site PRE graphs reduced to the single open case of length-dependent stride \(y \gets y \pm z\)). Existing byte-for-byte fixtures in `audits/six_slot_control_classes.tsv` are left untouched to preserve backward compatibility of existing audit scripts.
