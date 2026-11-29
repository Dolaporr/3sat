import Std

namespace WhenDiagonalSatShortcutsAreSafe

/-- A finished positive driver test is inverted. A timeout receives the safe default. -/
def fileVerdict (b finished hit : Bool) : Bool :=
  if finished && hit then b else !b

theorem cheapRunIsFlipped (b answer : Bool) :
    fileVerdict b true (answer == !b) = !answer := by
  cases b <;> cases answer <;> decide

/-- Only the monitored run on this file has to be correct. -/
theorem localCorrectnessSuffices (b answer finished hit : Bool)
    (certified : hit = true → answer = !b)
    (correct : answer = fileVerdict b finished hit) :
    fileVerdict b finished hit = !b := by
  cases b <;> cases answer <;> cases finished <;> cases hit <;>
    simp [fileVerdict] at certified correct ⊢

theorem noCorrectCheapSelfLoop (b answer : Bool) :
    answer ≠ fileVerdict b true (answer == !b) := by
  rw [cheapRunIsFlipped]
  cases answer <;> decide

def selectedLog {ι α : Type} (edge : ι → ι → Bool)
    (onMatch : ι → ι → α) (fallback : ι → α) (solver row : ι) : α :=
  if edge solver row then onMatch solver row else fallback row

theorem equalDiagonalLogOnEveryNonedge {ι α : Type} (edge : ι → ι → Bool)
    (onMatch : ι → ι → α) (fallback : ι → α)
    (loopFree : ∀ i, edge i i = false) (solver row : ι)
    (nonedge : edge solver row = false) :
    selectedLog edge onMatch fallback solver row =
      selectedLog edge onMatch fallback row row := by
  simp [selectedLog, nonedge, loopFree]

end WhenDiagonalSatShortcutsAreSafe
