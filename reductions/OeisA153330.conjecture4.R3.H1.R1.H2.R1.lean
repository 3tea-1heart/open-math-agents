import OMAReductions.R_OeisA153330_conjecture4_R3_H1_R1

/-!
Split H2 at value = 0.
-/

namespace OMA.R_OeisA153330_conjecture4_R3_H1_R1_H2_R1

open OeisA153330 Finset

def H1 : Prop :=
  ∀ (value : ℤ), value ≤ 0 → value < 0 → value.natAbs ∉ ({1, 3, 6, 16} : Finset ℕ) →
    (∃ index, 0 < index ∧ a index = some value) → ∀ cutoff : ℕ,
    (∀ index > cutoff, a index ≠ some value ∧ a index ≠ some (-value)) →
    ((Icc 1 cutoff).filter fun index => a index = some value).card =
      ((Icc 1 cutoff).filter fun index => a index = some (-value)).card

def H2 : Prop :=
  ∀ (value : ℤ), 0 < value → value < 0 → value.natAbs ∉ ({1, 3, 6, 16} : Finset ℕ) →
    (∃ index, 0 < index ∧ a index = some value) → ∀ cutoff : ℕ,
    (∀ index > cutoff, a index ≠ some value ∧ a index ≠ some (-value)) →
    ((Icc 1 cutoff).filter fun index => a index = some value).card =
      ((Icc 1 cutoff).filter fun index => a index = some (-value)).card

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture4_R3_H1_R1.H2 := by
  intro h1 h2 value
  rcases le_or_gt value 0 with hle | hgt
  · exact h1 value hle
  · exact h2 value hgt

end OMA.R_OeisA153330_conjecture4_R3_H1_R1_H2_R1
