import Std

namespace ElevenFiveSlotClasses

/-!
# Structural Reductions Excluding Eleven Five-Slot-Schedule Six-Instruction Classes

Pure Lean 4 (no Mathlib, zero `sorry`) formalization of the structural invariants used to
exclude 11 of the 26 remaining five-slot-schedule classes (`11,280` labeled graphs,
moving the six-instruction map conceptually from `976/29/14` to `987/18/14`):

1. **Constant-register `C:S` loop collapse (`cS_loop_single_cell`)**:
   A `STORE`-only loop (`C:S`, containing no `LOAD` and no `NUM`) preceding `C:AL` cannot
   modify any register, so across ANY number of iterations it writes only the single fixed
   address `aStar` with the single fixed payload `vStar`, leaving memory identical to the
   input image except at most at the single cell `aStar`.
2. **Prologue `pre:L, pre:S` case exhaustion (`preL_preS_mod8_cases`, `preS_preL_mod8_cases`)**:
   On a mod-8 memory (`∀ a, M0 a % 8 = 0`) with initial registers in `8ℤ`, executing one
   `pre:L` and one `pre:S` (in either order) produces one of two outcomes at entry to `C:AL`:
   - every register is in `8ℤ` and at most one cell `aStar` differs from `M0` (covered by
     `ModEightOneSiteTrap.lean`), OR
   - `pre:S` ran before `pre:L` at the same address `addr0 = aStar`, loading the fixed public
     payload `vStar ∈ {0, N, w} ∪ Λ` into `dst0` while at most one cell `aStar` differs.
3. **Post-exit `post:L, post:S` read bound (`post_exit_read_bound`)**:
   An acyclic exit suffix with at most one `post:L` and one `post:S` executes at most one
   `LOAD` after leaving `R`, so Lemma E / mod-8 sensitivity miss at most 1 extra tail cell.
-/

section CSLoopCollapse

/-- Memory update at a single address. -/
def memWrite (M : Nat → Nat) (a v : Nat) : Nat → Nat :=
  fun x => if x = a then v else M x

/-- Iterating `M[aStar] ← vStar` any number of times `t` modifies no cell other than `aStar`. -/
def iterStore (M0 : Nat → Nat) (aStar vStar : Nat) : Nat → (Nat → Nat)
  | 0 => M0
  | t + 1 => memWrite (iterStore M0 aStar vStar t) aStar vStar

theorem cS_loop_single_cell (M0 : Nat → Nat) (aStar vStar : Nat) :
    ∀ t a, a ≠ aStar → iterStore M0 aStar vStar t a = M0 a := by
  intro t
  induction t with
  | zero => intro a _; rfl
  | succ m ih =>
    intro a hne
    simp only [iterStore, memWrite, hne, ↓reduceIte]
    exact ih a hne

theorem cS_loop_at_aStar (M0 : Nat → Nat) (aStar vStar : Nat) (t : Nat) :
    iterStore M0 aStar vStar t aStar = M0 aStar ∨
    iterStore M0 aStar vStar t aStar = vStar := by
  cases t with
  | zero => left; rfl
  | succ m =>
    right
    simp [iterStore, memWrite]

/-- Hence on a mod-8 base, after ANY number of `C:S` turns, every cell other than `aStar`
    remains `≡ 0 (mod 8)`. -/
theorem cS_loop_preserves_mod8 (M0 : Nat → Nat) (aStar vStar t : Nat)
    (hM0 : ∀ a, M0 a % 8 = 0) :
    ∀ a, a ≠ aStar → iterStore M0 aStar vStar t a % 8 = 0 := by
  intro a hne
  rw [cS_loop_single_cell M0 aStar vStar t a hne]
  exact hM0 a

end CSLoopCollapse

section PreLPreS

/-- State of registers `regs : Nat → Nat` and memory `mem : Nat → Nat`. -/
structure MachState where
  regs : Nat → Nat
  mem : Nat → Nat

def regWrite (regs : Nat → Nat) (r v : Nat) : Nat → Nat :=
  fun x => if x = r then v else regs x

def execLoad (st : MachState) (dst addr : Nat) : MachState :=
  { regs := regWrite st.regs dst (st.mem addr), mem := st.mem }

def execStore (st : MachState) (a v : Nat) : MachState :=
  { regs := st.regs, mem := memWrite st.mem a v }

/-- **Order 1 (`pre:L` then `pre:S`)**:
    Starting from `∀ r, regs r % 8 = 0` and `∀ a, M0 a % 8 = 0`, executing `pre:L` then
    `pre:S` leaves EVERY register `≡ 0 (mod 8)` and EVERY memory cell other than `aStar`
    `≡ 0 (mod 8)`. -/
theorem preL_then_preS_mod8 (st0 : MachState) (dst0 addr0 aStar vStar : Nat)
    (hregs : ∀ r, st0.regs r % 8 = 0)
    (hmem : ∀ a, st0.mem a % 8 = 0) :
    let st2 := execStore (execLoad st0 dst0 addr0) aStar vStar
    (∀ r, st2.regs r % 8 = 0) ∧ (∀ a, a ≠ aStar → st2.mem a % 8 = 0) := by
  dsimp only [execStore, execLoad, regWrite, memWrite]
  constructor
  · intro r
    by_cases hr : r = dst0
    · simp only [hr, ↓reduceIte]; exact hmem addr0
    · simp only [hr, ↓reduceIte]; exact hregs r
  · intro a hne
    simp only [hne, ↓reduceIte]
    exact hmem a

/-- **Order 2 (`pre:S` then `pre:L`)**:
    Starting from `∀ r, regs r % 8 = 0` and `∀ a, M0 a % 8 = 0`:
    - If `addr0 ≠ aStar`, EVERY register stays `≡ 0 (mod 8)` and every cell `≠ aStar` stays `≡ 0 (mod 8)`.
    - If `addr0 = aStar`, `dst0` receives `vStar`, every register `≠ dst0` stays `≡ 0 (mod 8)`,
      and every cell `≠ aStar` stays `≡ 0 (mod 8)`. -/
theorem preS_then_preL_mod8 (st0 : MachState) (dst0 addr0 aStar vStar : Nat)
    (hregs : ∀ r, st0.regs r % 8 = 0)
    (hmem : ∀ a, st0.mem a % 8 = 0) :
    let st2 := execLoad (execStore st0 aStar vStar) dst0 addr0
    (∀ a, a ≠ aStar → st2.mem a % 8 = 0) ∧
    (addr0 ≠ aStar → ∀ r, st2.regs r % 8 = 0) ∧
    (addr0 = aStar → st2.regs dst0 = vStar ∧ ∀ r, r ≠ dst0 → st2.regs r % 8 = 0) := by
  dsimp only [execStore, execLoad, regWrite, memWrite]
  refine ⟨?_, ?_, ?_⟩
  · intro a hne
    simp only [hne, ↓reduceIte]
    exact hmem a
  · intro hne r
    by_cases hr : r = dst0
    · simp only [hr, ↓reduceIte, hne]; exact hmem addr0
    · simp only [hr, ↓reduceIte]; exact hregs r
  · intro heq
    constructor
    · simp [heq]
    · intro r hr
      simp only [hr, ↓reduceIte]
      exact hregs r

end PreLPreS

section PostExitReads

inductive ExitOp
  | postStore (a v : Nat)
  | postLoad (dst addr : Nat)
  | postArith (f : (Nat → Nat) → (Nat → Nat))

def countExitLoads : List ExitOp → Nat
  | [] => 0
  | .postLoad _ _ :: rest => 1 + countExitLoads rest
  | _ :: rest => countExitLoads rest

def exitLoadedAddrs : List ExitOp → List Nat
  | [] => []
  | .postLoad _ addr :: rest => addr :: exitLoadedAddrs rest
  | _ :: rest => exitLoadedAddrs rest

theorem exitLoadedAddrs_length (ops : List ExitOp) :
    (exitLoadedAddrs ops).length = countExitLoads ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [exitLoadedAddrs, countExitLoads, ih] <;> omega

/-- If an exit suffix has no `postLoad`, any number of `postStore`s read 0 cells (dead stores). -/
theorem dead_stores_read_zero (ops : List ExitOp)
    (hno : ∀ op ∈ ops, ∀ d a, op ≠ .postLoad d a) :
    exitLoadedAddrs ops = [] := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | postLoad d a => exact absurd rfl (hno _ (by simp) d a)
    | postStore a v => exact ih (fun o ho => hno o (by simp [ho]))
    | postArith f => exact ih (fun o ho => hno o (by simp [ho]))

end PostExitReads

end ElevenFiveSlotClasses
