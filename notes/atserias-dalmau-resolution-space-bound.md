# Batch 133 — Atserias–Dalmau Resolution Clause-Space Lower Bound (`Space ≥ Width - w₀`) & Unconditional `Ω(n)` `PHP_n^{n+1}` Space Bound

**Track:** Moonshot #3 (Proof Complexity / Resolution Clause Space / Combinatorial Games)  
**Lean 4 artifact:** [AtseriasDalmauResolutionSpaceBound.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/AtseriasDalmauResolutionSpaceBound.lean) (`1,155` lines, pure Lean 4.19.0 core, ZERO imports, ZERO `sorry`/`admit`/`axiom`, ZERO warnings)  
**Executable audit:** [atserias_dalmau_resolution_space_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/atserias_dalmau_resolution_space_audit.py)

---

## 1. Main Theorems Proved (100% Constructive, Kernel-Verified)

1. **`atserias_dalmau_game_space_lb` (Atserias–Dalmau JCSS 2008, Duplicator Game Lower Bound):**
   For any `w₀`-CNF `F` (`∀ C ∈ F, C.length ≤ w₀`) admitting a `(s + w₀)`-winning Duplicator family `WinningFamily F (s + w₀)` (closed under sub-assignments, supporting 1-variable extension whenever `|α| < s + w₀`, never falsifying any axiom `C ∈ F`), EVERY valid Resolution clause-space refutation `tr` of `F` satisfies:
   $$\mathrm{ClauseSpace}(\text{tr}) \ge s + 1.$$
   *Proof mechanism:* Maintains the invariant `∃ α ∈ H, |α| ≤ |M| ∧ α ⊨ M` across all three `SpaceStep` transitions (`download` extends `α` over all `≤ w₀` literals of `C` via `extendClause_exists`, picks a satisfied literal `l ∈ C`, and restricts to `extendAssign α l.var l.pos`; `infer` preserves satisfaction via `satClause_of_isResOrWeak` with zero growth in `|α|`; `erase` compresses `α` down to `|β| ≤ |M'|` via `shrink_assign_to_config`).

2. **`widthClosedToWinning` & `atserias_dalmau_width_to_space` (Exact Width-to-Space Inequality):**
   Given ANY finite width-`< K` Resolution-closed set `W : WidthResClosed F K` containing `F` with `[] ∉ W.clauses`, `widthClosedToWinning W` constructs an explicit `K`-winning Duplicator family (100% constructively via decidable `falsifiesBool`, ZERO Classical axioms). Combining with Theorem 1 yields:
   $$K \le \mathrm{ClauseSpace}(\text{tr}) + w_0 \quad\Longleftrightarrow\quad \mathrm{ClauseSpace}(\text{tr}) \ge \mathrm{Width}(F) - w_0.$$
   *Consequence:* Immediately upgrades EVERY Resolution width lower bound (including Ben-Sasson–Wigderson `Ω(n)` expander-Tseitin and `3-XOR` width bounds!) into an unconditional `Ω(n)` Resolution clause-space lower bound!

3. **`php_clause_space_ge_n_plus_one` (Unconditional `Ω(n)` Clause-Space Lower Bound for `PHP_n^{n+1}`):**
   Directly proves for EVERY `n : Nat` (with zero `w₀` loss!) that EVERY Resolution space refutation of `phpCNF n` requires:
   $$\mathrm{ClauseSpace}(\text{tr}) \ge n + 1.$$
   *Proof mechanism:* Maintains a signed partial assignment `α` with `|α| ≤ |M| ≤ n` whose positive bindings are hole-injective. On pigeon-axiom download (`|α| < n`), `php_exists_free_hole` constructively finds a completely untouched hole `j < n` and binds `(x_{i,j}, true)`. On hole-axiom download `¬x_{i₁,j} ∨ ¬x_{i₂,j}`, hole-injectivity guarantees at least one of `x_{i₁,j}, x_{i₂,j}` is not bound to `true`, so either `α` already satisfies the axiom or binds that variable to `false`.

4. **`checkSpaceRefutation_sound` & `php2Space4Refutation_valid` (Executable Refutation Verifier + Live Witness):**
   Proves a sound executable Boolean verifier `checkSpaceRefutation` for `IsSpaceRefutation`, and kernel-verifies a concrete 33-configuration non-destructive Resolution refutation `php2Space4Refutation` of `PHP_2^3` (`9` axioms, peak space `4 ≥ 3`).

---

## 2. Independent Audit Results

- **Static Lean check:** `1,155` pure Lean 4 lines, zero imports, zero forbidden tokens, all 7 core declarations verified.
- **`PHP_2^3` refutation check:** `33` configurations verified step-by-step, peak space `4 ≥ 3`.
- **Live Duplicator simulation on `PHP_n^{n+1}` (`n = 2..5`):** `60 / 60` randomized space-`≤ n` Resolution traces defeated with `0` invariant violations.
- **Live `widthClosedToWinning` check on `PHP_3^4`:** width-`< 3` closure contains no `[]`, `600 / 600` random 1-variable extensions succeeded.
