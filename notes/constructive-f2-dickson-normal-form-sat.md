# Moonshot #2: Constructive $\mathbb{F}_2$ Symplectic / Dickson Normal Form Algorithm & Dense Quadratic `Circuit-SAT`

**Summary.** Closes the constructive bridge into Batch 30's Dickson rank-2 quadratic branching by formalizing **Constructive Dickson's Theorem over $\mathbb{F}_2$** directly in pure Lean 4: **any** dense quadratic Boolean polynomial $Q(x)$ on $n$ variables (containing up to $\binom{n}{2} = \Theta(n^2)$ quadratic monomials!) transforms constructively via self-inverse triangular symplectic shears into exact Dickson Normal Form $\bigoplus_{t=1}^r (L_t(x) \land R_t(x)) \oplus L_0(x)$ with guaranteed symplectic rank $2r \le n$ (hence multiplicative complexity $\mathrm{MC}(Q) \le \lfloor n/2 \rfloor$).

## Main Machine-Checked Theorems (`lean/ConstructiveDicksonNormalFormSat.lean`)

1. **Symplectic Peeling & Bijective Shear (`symplectic_peel_identity`, `symplectic_shear_involutive`):**
   - Exact $\mathbb{F}_2$ identity:
     $$(x_p \land x_q) \oplus (x_p \land A) \oplus (x_q \land B) = \big((x_p \oplus B) \land (x_q \oplus A)\big) \oplus (A \land B).$$
   - The change of variables $(x_p, x_q) \mapsto (x_p \oplus B, x_q \oplus A)$ is a self-inverse involution, eliminating both pivot variables $(x_p, x_q)$ completely from the residual quadratic form.
2. **Exact Pivot Extraction & Linear-Product Expansion (`evalPairs_extract`, `xorLin_and_xorLin`):**
   - Proves exact extraction of any pivot $q$ from a symmetric quadratic form and exact $\mathbb{F}_2$ quadratic+linear expansion of $A(x) \land B(x)$ using $x_u \land x_u = x_u$.
3. **Constructive Dickson's Theorem (`evalQuad_eq_evalDickson`, `dicksonExact_rank_le_half`):**
   - Executable algorithm `dicksonExact vs Q` satisfies `evalQuad vs Q x = evalDicksonExact (dicksonExact vs Q) x` identically on every Boolean assignment $x$ for every symmetric quadratic polynomial $Q$ on any distinct variable list `vs`, with guaranteed rank bound `2 * (dicksonExact vs Q).pairs.length ≤ vs.length`.
4. **Exact Model-Counting Theorem for Rank-$r$ Dickson Forms (`dicksonCount_exact`, `dicksonCount_true_closed_form`):**
   - Proves exact counts over $\{0,1\}^{2r}$ for every $r \ge 1$:
     $$\#\{D_r = 1\} = 2^{r-1}(2^r - 1) < 2^{2r - 1}, \qquad \#\{D_r = 0\} = 2^{r-1}(2^r + 1).$$

## Executable Solver Audit
- `audits/constructive_dickson_normal_form_audit.py` verifies pointwise agreement on 100% of $2^n$ assignments across 60 random dense quadratic forms ($n = 4..10$), verifies rank-$r$ solution counts exhaustively ($r = 1..5$), and audits a working **Dickson-Normal-Form + $\mathbb{F}_2$ Gaussian Elimination** solver for dense quadratic systems ($n = 12, m = 10$) 30/30 exact against brute force.

## Honest Scope
- Every single dense quadratic Boolean function has $\mathrm{MC}(Q) \le \lfloor n/2 \rfloor$ and reduces constructively to Dickson normal form; however, systems of $m \gg n$ dense unstructured quadratic equations over $\mathbb{F}_2$ (`MQ`) remain hard in the worst case (and breaking general `SIZE(c·n)` circuits of depth $\ge 3$ and algebraic degree $\ge 3$ remains open).

## Artifacts
- Lean proof: `lean/ConstructiveDicksonNormalFormSat.lean`
- Audit: `audits/constructive_dickson_normal_form_audit.py`
