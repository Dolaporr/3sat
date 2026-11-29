# Closing the entire one-site slice (`L1S0A3B2 C:AL pre:A,pre:A` and `L1S0A2B3 C:A C:AL |seq`) moves the six-instruction map to `1,001/4/14`

In [excluding-pre-arith-pre-store-class.md](excluding-pre-arith-pre-store-class.md), the six-instruction map reached `999/6/14`, with only **two** one-site classes still remaining out of the original 22 classes (23,832 `PRE` graphs) in `audits/six_slot_one_site_class_split.tsv`:

| Class | Labeled | `PRE` graphs | Width scope |
| --- | ---: | ---: | --- |
| `L1S0A3B2 C:AL pre:A,pre:A` | 792 | 360 | every \(D \ge 1\) |
| `L1S0A2B3 C:A C:AL |seq` | 4,464 | 720 | every \(D \ge 1\) |
| **Total (2 classes)** | **5,256** | **1,080** | **every \(D \ge 1\)** |

Both classes stayed open under fixed-partition stride ownership because a two-instruction prologue (`pre:A,pre:A`) or iterated prologue loop (`C:A`) can compute an arbitrary length-dependent stride \(z\) (such as `u ← w >> 1; z ← n >> u = √Q - 1` or `Q^{3/4} - 1`) that fails small-\(q\) rational approximation.

This note completely excludes **both** classes at **every** admissible width \(D \ge 1\) — completing **100% of the 22-class one-site slice** and advancing the six-instruction map conceptually from `999/6/14` to **`1,001/4/14`** (**98.2% of all 1,019 classes excluded**, with only **4** single-load five-slot-schedule `REDUCES` classes left across the entire map!).

The proof combines Theorem 2 of [mod-eight-one-site-trap-and-excluding-pre-store.md](mod-eight-one-site-trap-and-excluding-pre-store.md) with the **orbit-sorted two-party equality partition** of [one-accumulator-scan-without-a-clock.md](one-accumulator-scan-without-a-clock.md#any-unary-orbit-of-public-read-addresses), formalized in pure Lean 4 ([LastTwoOneSiteClasses.lean](../lean/LastTwoOneSiteClasses.lean), zero `sorry`, zero warnings) and audited ([last_two_one_site_classes_audit.py](../audits/last_two_one_site_classes_audit.py)):

1. **Public prologue:** Neither class has any `STORE` or `pre:L`. Hence the prologue (`pre:A,pre:A` or `C:A`) reads zero input words and depends purely on public \((N, w)\), outputting a single public entry tuple \((y_0, z, Z_{\mathrm{entry}})\) (or halting/diverging uniformly).
2. **Simple-cycle `d_L = y` collapse (`simple_cycle_load_y_in_image`):** Because the recurrent part `C:AL` is a **simple cycle**, if its sole `LOAD` targets `y`, then `y` is overwritten from `H` on every turn, confining all values of `y` to \(H \cup \{(h \pm z) \bmod Q : h \in H\}\) (`O_P(1)` addresses).
3. **One-lap determinism & orbit-sorted 1-handoff protocol (`exact_orbit_period`, `one_lap_state_repeats`, `orbit_sorted_at_most_one_handoff`):** When `d_L ≠ y` and `p_L = y`, `y` follows the exact **100% public unary orbit** \(y_t = (y_0 \pm t z) \bmod Q\) of period \(L = Q / \gcd(Q, z)\). Because `d_L` is overwritten by `M[y]` on every turn and all other registers stay fixed at \(Z_{\mathrm{entry}}\), after one complete lap (`t = L`) the live state just before `LOAD` repeats identically, so any halting run exits strictly within Lap 0 (`t < L`). Sorting the \(2k\) editable sign addresses of the [one-accumulator-scan-without-a-clock.md](one-accumulator-scan-without-a-clock.md) equality family by their first visit time along \(y_t\) gives Alice the first \(k\) visited signs and Bob the last \(k\), incurring **at most 1 Alice→Bob handoff** (\(O_P(w) = o(k)\) bits) regardless of \(z\) or \(D \ge 1\).

No time lower bound for unrestricted 3-SAT is claimed; this is a program-size exclusion at every speed.

---

## 1. Theorem and proof

**Theorem 1.** *At every admissible width \(D \ge 1\), no program in `L1S0A3B2 C:AL pre:A,pre:A` (792 labeled, 360 `PRE`) or `L1S0A2B3 C:A C:AL |seq` (4,464 labeled, 720 `PRE`) decides ordinary DIMACS SAT, at any speed.*

*Proof.* Single-verdict (`1V`) and post-exit (`E`) graphs are already excluded by Lemmas V and E of [one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md](one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md). Fix any `PRE` graph of either class. There is no `STORE` anywhere and no `LOAD` outside the simple cycle `C:AL`, so the prologue (`pre:A,pre:A` or `C:A`) reads no memory and depends solely on public \((N, w)\). At any sufficiently large length \(N\), if the prologue diverges or halts with a constant verdict it fails immediately; otherwise it enters `C:AL` with a fixed public register tuple \(Z_{\mathrm{entry}}\).

By Theorem 2 of [mod-eight-one-site-trap-and-excluding-pre-store.md](mod-eight-one-site-trap-and-excluding-pre-store.md), every recurrent numerical site \(\iota\) (destination \(y\)) other than \(y \gets y \pm r\) (\(r \ne y\)) with an un-overwritten prologue-computed stride \(z = r_0 \in Z_{\mathrm{entry}}\) is already excluded on the mod-8 base or the two-party equality family.

Assume \(\iota\) is \(y \gets y \pm r\) with \(r\) unwritten inside `C:AL` (holding constant public \(z\)), and let `d_L ← M[p_L]` be the sole `LOAD` in the simple cycle `C:AL`:
- **Case 1 (`d_L = y`):** Because `C:AL` is a simple cycle, `LOAD` overwrites \(y\) from \(H\) on every turn while all other registers stay fixed at \(Z_{\mathrm{entry}}\), confining \(y\) to \(H \cup \{(h \pm z) \bmod Q : h \in H\}\) (`simple_cycle_load_y_in_image`, at most \(2|H| = O_P(1)\) addresses).
- **Case 2 (`d_L ≠ y` and `p_L ≠ y`):** `p_L` is a literal or register \(\ne y\) whose values stay in \(Z_{\mathrm{entry}} \cup H\), reading \(O_P(1)\) addresses.
- **Case 3 (`d_L ≠ y` and `p_L = y`):** Replacing \(z\) by \((-z) \bmod Q\) if \(\iota\) is \(y \gets y - r\), the loaded addresses follow the public unary orbit \(y_t = (y_0 + t z) \bmod Q\) of period \(L = Q / \gcd(Q, z)\) (`exact_orbit_period`). Choose a sufficiently large \(k\) and construct the \(2k\)-sign equality template of [one-accumulator-scan-without-a-clock.md](one-accumulator-scan-without-a-clock.md#any-unary-orbit-of-public-read-addresses) at fixed length \(N = \Theta(k \log^2 k)\) (so every private sign lies in its own word, and the header and length \(N\) are independent of the pairing). Compute the public prologue output \((y_0, z, Z_{\mathrm{entry}})\), sort the \(2k\) sign positions by their first visit time \(t < L\) along \(y_t\) (appending unvisited signs in any order), and pair sign \(i\) with sign \(i + k\) for \(1 \le i \le k\), assigning Alice's string to the first \(k\) signs and Bob's string to the last \(k\).

  Cut the simple cycle `C:AL` immediately before `LOAD` (simulating at most the partial first turn publicly if entry is at \(\iota\)). Since `d_L` is overwritten by `LOAD` on every turn and every other register stays at \(Z_{\mathrm{entry}}\), by `one_lap_state_repeats` any run reaching turn \(t = L\) without exiting repeats the exact same state \((y_0 \bmod Q, Z_{\mathrm{entry}})\) forever and fails to halt. Thus every halting run exits strictly within the first lap \(0 \le t < L\). By `orbit_sorted_at_most_one_handoff`, the sequence of owners along the visited signs of the first lap is monotone (`Alice` then `Bob`), so Alice simulates her entire prefix locally, hands off `(PC, y, d_L, Z_entry)` **at most once** in \(O_P(w)\) bits, and Bob simulates the remainder (including any post-exit comparison branch) to the verdict. Total communication is \(O_P(w) = O_P(\log k) = o(k)\), contradicting the \(k\)-bit deterministic equality rectangle bound. \(\square\)

---

## 2. Verification, milestone `1,001/4/14`, and standard tests

- **Lean 4 formalization:** [LastTwoOneSiteClasses.lean](../lean/LastTwoOneSiteClasses.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings (`countTransitions_all_true`, `monotone_bool_transitions_le_one`, `threshold_map_monotone`, `orbit_sorted_at_most_one_handoff`, `orbitPos_succ`, `one_lap_state_repeats`, `exact_orbit_period`, `simple_cycle_load_y_in_image`).
- **Executable audit:** [last_two_one_site_classes_audit.py](../audits/last_two_one_site_classes_audit.py) cross-checks **all 22 rows** of `audits/six_slot_one_site_class_split.tsv` (`23,832` total `PRE` graphs, confirming **0** open one-site classes remain) and simulates 54 arbitrary/pathological strides (including \(\lfloor\sqrt Q\rfloor - 1\) and \(Q^{3/4} - 1\)) at \(Q = 2^{12}, 2^{14}\) on orbit-sorted equality (`max handoffs = 1`).
- **Map milestone (`1,001/4/14`, 98.2% excluded):**
  - **100% of the one-site slice closed** (22 of 22 classes, 23,832 of 23,832 `PRE` graphs).
  - **100% of all two-load `REDUCES` classes closed** (0 `L2` left).
  - **100% of all `post:*` `REDUCES` classes closed** (0 `post:*` left).
  - **Only 4 single-load (`L1`) five-slot-schedule `REDUCES` classes remain** (`2,880` labeled / `1,728` `2V` graphs total, out of 1,019 classes; existing fixtures in `audits/six_slot_control_classes.tsv` remain untouched):
    1. `L1S1A2B2 C:AAL pre:S` (`480` labeled, `288` `2V`)
    2. `L1S0A3B2 C:AAL pre:A` (`1,440` labeled, `864` `2V`)
    3. `L1S1A2B2 C:ALS pre:A` (`480` labeled, `288` `2V`)
    4. `L1S1A2B2 C:ASL pre:A` (`480` labeled, `288` `2V`)
- **Standard tests:** Program-size exclusion at every speed across all \(D \ge 1\) (makes no claim on deterministic running time of unrestricted 3-SAT); passes the same three standard checks as [one-accumulator-scan-without-a-clock.md](one-accumulator-scan-without-a-clock.md).
