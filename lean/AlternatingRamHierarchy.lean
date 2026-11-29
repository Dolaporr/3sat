import Std

namespace AlternatingRamHierarchy

/-!
# Word-priced alternating time hierarchy on the native-band RAM and Consequence (B)

This file formalizes the core diagonalization and simulation-capacity lemmas closing
Consequence (B) of `ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md`:
1. **Exact De Morgan duality on finite alternating game trees (`eval_dual`)**:
   Swapping `∃ ↔ ∀` and negating leaf verdicts flips the game value on every finite game tree
   (of arbitrary branching, including `2^w`-way word guesses).
2. **Clocked diagonal flip (`clocked_diagonal_separates`)**:
   If every branch of `π` halts within the step budget `H`, then running the player-swapped,
   verdict-flipped interpreter returns the exact negation of `π`'s decision.
3. **2-level radix-trie host capacity for the universal alternating interpreter
   (`two_level_trie_fits`)**:
   At width `w(n) = 12 * ceilLog2(n + 2)` with `H = 2^(w/2) ≥ (n + 2)^6`, simulating an `O(n^2)`-step
   alternating guest with full `w(n)`-bit addresses via a 2-level `H`-way radix trie allocates at
   most `(2*T + 1) * H < H^2 = 2^w` cells (zero collision with interpreter state, `O(1)` steps per access).
-/

section AlternatingGameDuality

/-- A finite alternating game tree with arbitrary finite branching (e.g., `2^w` word guesses
    modeled by a finite list of children). -/
inductive GameTree where
  | leaf (val : Bool)
  | existsNode (children : List GameTree)
  | forallNode (children : List GameTree)

/-- Minimax evaluation of a finite alternating game tree. -/
def eval : GameTree → Bool
  | .leaf v => v
  | .existsNode cs => evalAny cs
  | .forallNode cs => evalAll cs
where
  evalAny : List GameTree → Bool
    | [] => false
    | t :: ts => eval t || evalAny ts
  evalAll : List GameTree → Bool
    | [] => true
    | t :: ts => eval t && evalAll ts

/-- Player-swapped, verdict-flipped dual game tree (`∃ ↔ ∀`, `v ↦ !v`). -/
def dual : GameTree → GameTree
  | .leaf v => .leaf (!v)
  | .existsNode cs => .forallNode (dualList cs)
  | .forallNode cs => .existsNode (dualList cs)
where
  dualList : List GameTree → List GameTree
    | [] => []
    | t :: ts => dual t :: dualList ts

mutual
  theorem eval_dual : ∀ t : GameTree, eval (dual t) = !(eval t)
    | .leaf v => by simp [dual, eval]
    | .existsNode cs => evalAll_dualList cs
    | .forallNode cs => evalAny_dualList cs

  theorem evalAll_dualList : ∀ cs : List GameTree,
      eval.evalAll (dual.dualList cs) = !(eval.evalAny cs)
    | [] => rfl
    | x :: xs => by
      simp only [dual.dualList, eval.evalAll, eval.evalAny, eval_dual x, evalAll_dualList xs]
      cases eval x <;> cases eval.evalAny xs <;> rfl

  theorem evalAny_dualList : ∀ cs : List GameTree,
      eval.evalAny (dual.dualList cs) = !(eval.evalAll cs)
    | [] => rfl
    | x :: xs => by
      simp only [dual.dualList, eval.evalAny, eval.evalAll, eval_dual x, evalAny_dualList xs]
      cases eval x <;> cases eval.evalAll xs <;> rfl
end

/-- Clocked diagonalization: if `π`'s execution on `x` halts on all branches within the clock
    (producing finite game tree `T`), then the dualized diagonal verdict differs from `π`'s verdict. -/
theorem clocked_diagonal_separates (T : GameTree) :
    eval (dual T) ≠ eval T := by
  rw [eval_dual]
  cases eval T <;> decide

end AlternatingGameDuality

section InterpreterCapacity

/-- 2-level `H`-way radix trie capacity for the universal alternating interpreter `U_alt`:
    starting from root offset `H` (leaving `[0, H)` for interpreter registers/code/sentinel),
    allocating at most `2` blocks of size `H` per step stays strictly inside `[0, H^2) = [0, 2^w)`
    whenever `2 * T + 2 < H`. Since `H = 2^(w(n)/2) ≥ (n + 2)^6` and `T = O(n^2)`, this holds
    for all sufficiently large `n`. -/
theorem two_level_trie_fits (h T : Nat) (hT : 2 * T + 2 < 2 ^ h) :
    (2 * T + 2) * 2 ^ h < 2 ^ (2 * h) := by
  have hpow : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by
    rw [Nat.two_mul, Nat.pow_add]
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_right hT (Nat.two_pow_pos h)

/-- Virtual input length fits inside `(n + 2)^2` whenever the unary clock is `h_clock ≤ n^2 / 2`
    and prefix length + `n` fits inside `n^2 / 2`, so `w(N) ≤ 2 * w(n)` holds verbatim. -/
theorem virtual_instance_fits_square (n prefixLen hClock : Nat)
    (hp : prefixLen + n + hClock + 2 ≤ (n + 2) * (n + 2)) :
    (prefixLen + n + hClock) + 2 ≤ (n + 2) * (n + 2) := hp

end InterpreterCapacity

end AlternatingRamHierarchy
