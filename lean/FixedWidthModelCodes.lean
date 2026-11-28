import Std

namespace FixedWidthModelCodes

/-- Assignments are indexed from zero to `2^v - 1`. The Boolean predicate
    evaluates the given formula on that assignment. -/
def models (v : Nat) (satisfies : Nat → Bool) : List Nat :=
  (List.range (2^v)).filter satisfies

/-- The leading bit distinguishes the dummy block from the model block. -/
def support (v t : Nat) (satisfies : Nat → Bool) : List (Bool × Nat) :=
  (List.range (2^v - t)).map (fun u => (false, u)) ++
    (models v satisfies).map (fun u => (true, u))

theorem support_length (v t : Nat) (satisfies : Nat → Bool) :
    (support v t satisfies).length = 2^v - t + (models v satisfies).length := by
  simp [support]

theorem support_nodup (v t : Nat) (satisfies : Nat → Bool) :
    (support v t satisfies).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · exact List.pairwise_map.mpr (List.nodup_range.imp (by simp))
  · exact List.pairwise_map.mpr ((List.nodup_range.filter satisfies).imp (by simp))
  · intro x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    simp

/-- This particular message can be given to any encoder that announces its
    fixed width by using the same number of bits for every valid message. -/
theorem known_message (v t : Nat) (satisfies : Nat → Bool) (ht : t < 2^v) :
    (false, 0) ∈ support v t satisfies := by
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩

/-- An ordered, lossless fixed-width code assigns distinct labels below
    `2^bits` to the messages in their listed order. Leading zero bits are allowed. -/
def HasFixedWidthCode {α : Type} (xs : List α) (bits : Nat) : Prop :=
  ∃ codes : List Nat, codes.length = xs.length ∧ codes.Nodup ∧ ∀ c ∈ codes, c < 2^bits

private theorem countDistinct (used pool : List Nat) (nd : used.Nodup)
    (included : ∀ x ∈ used, x ∈ pool) : used.length ≤ pool.length := by
  induction used generalizing pool with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have present := included x (by simp)
    have bound := ih (pool.erase x) tail (fun y hy => by
      have ne : y ≠ x := by rintro rfl; exact fresh hy
      exact (List.mem_erase_of_ne ne).mpr (included y (by simp [hy])))
    have nonempty := List.length_pos_of_mem present
    rw [List.length_erase_of_mem present] at bound
    simp only [List.length_cons]
    omega

theorem fixed_width_iff {α : Type} (xs : List α) (bits : Nat) :
    HasFixedWidthCode xs bits ↔ xs.length ≤ 2^bits := by
  constructor
  · rintro ⟨codes, same, nd, fits⟩
    have bound := countDistinct codes (List.range (2^bits)) nd
      (fun x hx => List.mem_range.mpr (fits x hx))
    simpa [same] using bound
  · intro fits
    exact ⟨List.range xs.length, List.length_range, List.nodup_range,
      fun _ hx => Nat.lt_of_lt_of_le (List.mem_range.mp hx) fits⟩

/-- A fixed-width encoder can fit the spliced support in `v` bits exactly
    when the model count meets the threshold. -/
theorem threshold (v t : Nat) (satisfies : Nat → Bool) (ht : t < 2^v) :
    HasFixedWidthCode (support v t satisfies) v ↔ (models v satisfies).length ≤ t := by
  rw [fixed_width_iff, support_length]
  omega

/-- A half-open interval of width at least one grid spacing contains a
    point `k/2^bits`. With a common denominator `den` the strict upper
    endpoint comparison can be checked using integer arithmetic alone. -/
theorem dyadic_point (left right den bits : Nat) (hd : 0 < den) (hr : right ≤ den)
    (room : left * 2^bits + den ≤ right * 2^bits) :
    ∃ k < 2^bits, left * 2^bits ≤ k * den ∧ k * den < right * 2^bits := by
  let a := left * 2^bits
  have div := Nat.mod_add_div a den
  rw [Nat.mul_comm den (a / den)] at div
  have rem := Nat.mod_lt a hd
  let k := if a % den = 0 then a / den else a / den + 1
  have point : a ≤ k * den ∧ k * den < a + den := by
    by_cases aligned : a % den = 0 <;> simp [k, aligned, Nat.add_mul] <;> omega
  have rbound : right * 2^bits ≤ 2^bits * den := by
    rw [Nat.mul_comm (2^bits) den]
    exact Nat.mul_le_mul_right _ hr
  have upper : k * den < right * 2^bits := Nat.lt_of_lt_of_le point.2 room
  have index := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le upper rbound)
  exact ⟨k, index, point.1, upper⟩

end FixedWidthModelCodes
