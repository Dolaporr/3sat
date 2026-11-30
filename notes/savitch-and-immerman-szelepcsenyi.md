# Batch 91: First-Principles Constructive Proofs of Savitch's Theorem & the Immerman–Szelepcsényi Inductive Counting Theorem

## Executive Summary

Batch 91 formalizes **both foundational space-complexity theorems** directly on concrete finite directed configuration graphs `FinDigraph` in 100% constructive pure Lean 4.19.0 core (ZERO Mathlib, ZERO `Classical` axioms, ZERO `sorry`, ZERO `admit`, ZERO warnings):

- **Theorem A — Savitch's Theorem (1970):** $\mathrm{NSPACE}(s) \subseteq \mathrm{DSPACE}(s^2)$ via an explicit deterministic iterative stack machine whose peak stack depth NEVER exceeds $k + 1$ frames at any transition step.
- **Theorem B — Immerman–Szelepcsényi Theorem (1987/1988):** $\mathrm{NSPACE}(s) = \mathrm{co\text{-}NSPACE}(s)$ via inductive counting certificates (`verifyCoReachCert`) with exact soundness (zero cheating — neither overcounting nor undercounting is possible) and constructive completeness (`buildCoReachCert`).

- **Lean formalization:** [SavitchAndImmermanSzelepcsenyi.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/SavitchAndImmermanSzelepcsenyi.lean)
- **Independent Python audit:** [savitch_and_immerman_szelepcsenyi_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/savitch_and_immerman_szelepcsenyi_audit.py)

## Main Machine-Checked Theorems

1. **Directed Configuration Graph & Pigeonhole Walk Shortening (`reachIn_add_iff`, `validWalk_shorten_to_n`, `reach_iff_reachIn_n_sub_one`):**
   - Exact midpoint splitting: `ReachIn G (a + b) u v ↔ ∃ m < G.n, ReachIn G a u m ∧ ReachIn G b m v`.
   - Constructive duplicate extraction `not_nodup_exists_dup` shortens any walk of length `> G.n` until `w.length ≤ G.n`, proving `Reach G u v ↔ ReachIn G (G.n - 1) u v`.
2. **Theorem A — Savitch's Theorem (`savitchReach_eq_true_iff`, `savitch_solves_stconn`, `savitch_stack_machine_correct_and_space_bounded`, `savitch_quadratic_bit_space`):**
   - Recursive midpoint reachability satisfies `savitchReach G k u v = true ↔ ReachIn G (2 ^ k) u v`, solving full `STCONN` whenever `G.n ≤ 2 ^ k + 1`.
   - Explicit deterministic iterative stack machine (`SavitchFrame`, `savitchStep`, `savitchRunMax`) terminates at `⟨stk, some (savitchReach G k u v)⟩` while maintaining peak stack height **`≤ stk.length + k + 1`** at EVERY intermediate step — yielding deterministic bit-space **`≤ (s + 1) * (4 * s + 5) = O(s^2)`** for `|V| ≤ 2^s`.
3. **Theorem B — Immerman–Szelepcsényi Inductive Counting (`immerman_nonreach_witness_sound`, `immerman_round_exact`, `immerman_full_cert_sound`, `immerman_full_cert_complete`, `immerman_szelepcsenyi_co_stconn_iff`):**
   - Streaming `O(\log |V|)`-space non-reachability verifier `verifyNonReachStream` checks a strictly increasing vertex stream `u_1 < u_2 < ... < u_{c_d}` with valid `≤ d`-step walks and `stepRel G u_i v = false`, proving `¬ ReachIn G (d + 1) s v` by exact `Nodup` subset exhaustion (`nodup_subset_eq_length_exhaustive`).
   - Inductive counting round exactness (`immerman_round_exact`): given TRUE count `c_d = exactCount G s d`, ANY accepted round certificate FORCES **`c_next = exactCount G s (d + 1)`**.
   - End-to-end equivalence (`immerman_szelepcsenyi_co_stconn_iff`): `(¬ Reach G s t) ↔ ∃ cert, verifyCoReachCert G s t cert = true` with streaming workspace `8 * (s + 1)` bits (`O(s)`).
4. **Kernel-Verified Witness (`sampleGraph_savitch_and_immerman_verified`):**
   - Both `savitchReach` and `buildCoReachCert`/`verifyCoReachCert` verified on a concrete 6-vertex disconnected digraph inside Lean's kernel via `decide`.

## Role in Moonshot #1

Savitch and Immerman–Szelepcsényi establish the core nondeterministic/deterministic space architecture underlying Moonshot #1 (time-space tradeoffs, alternation, and catalytic/space-hierarchy bridges for 3-SAT): $\mathrm{NL} = \mathrm{co\text{-}NL}$ and $\mathrm{NSPACE}(s) \subseteq \mathrm{DSPACE}(s^2)$. As always, these theorems do not resolve $\mathrm{L}$ vs $\mathrm{NL}$, $\mathrm{P}$ vs $\mathrm{NP}$, or unrestricted deterministic RAM time lower bounds for 3-SAT.
