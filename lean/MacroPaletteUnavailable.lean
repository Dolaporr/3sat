import Std

namespace MacroPaletteUnavailable

inductive Event where
  | read (v : Nat)
  | write (v : Nat)

def value : Event → Nat
  | .read v | .write v => v

/-- A literal one-cell run. -/
inductive Native : Nat → List Event → Nat → Prop where
  | done : Native x [] x
  | read : Native v es out → Native v (.read v :: es) out
  | write : Native v es out → Native x (.write v :: es) out

/-- A missing index represents an incoming word outside the dictionary. -/
inductive Small : Option Nat → List Event → Option Nat → Prop where
  | done : Small x [] x
  | read : Small (some v) es out → Small (some v) (.read v :: es) out
  | write : Small (some v) es out → Small x (.write v :: es) out

def agrees : Option Nat → Nat → Prop
  | none, _ => True
  | some a, b => a = b

theorem sound {x es out}
    (small : Small x es out) (real : Nat) (start : agrees x real) :
    ∃ finish, Native real es finish ∧ agrees out finish := by
  induction small generalizing real with
  | done => exact ⟨real, .done, start⟩
  | @read v es out prior ih =>
    change v = real at start
    subst real
    obtain ⟨finish, h, hout⟩ := ih v rfl
    exact ⟨finish, .read h, hout⟩
  | @write v es out x prior ih =>
    obtain ⟨finish, h, hout⟩ := ih v rfl
    exact ⟨finish, .write h, hout⟩

def keep (allowed : Nat → Bool) (v : Nat) : Option Nat :=
  if allowed v then some v else none

theorem complete {x es out} (run : Native x es out) (allowed : Nat → Bool)
    (allUsed : ∀ e ∈ es, allowed (value e) = true) :
    Small (keep allowed x) es (keep allowed out) := by
  induction run with
  | done => exact .done
  | @read v es out prior ih =>
    have hv : allowed v = true := allUsed (.read v) (by simp)
    have tail := ih (fun e he => allUsed e (by simp [he]))
    have known : keep allowed v = some v := by simp [keep, hv]
    rw [known] at tail ⊢
    exact .read tail
  | @write v es out x prior ih =>
    have hv : allowed v = true := allUsed (.write v) (by simp)
    have tail := ih (fun e he => allUsed e (by simp [he]))
    have known : keep allowed v = some v := by simp [keep, hv]
    rw [known] at tail
    exact .write tail

end MacroPaletteUnavailable
