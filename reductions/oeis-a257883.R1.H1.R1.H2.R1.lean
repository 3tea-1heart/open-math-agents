import OMAReductions.R_oeis_a257883_R1_H1_R1

/-!
Split H2 at a = 0.
-/

namespace OMA.R_oeis_a257883_R1_H1_R1_H2_R1

open OMA.S_oeis_a257883 Finset

def H1 : Prop :=
  ∀ a d : ℤ, a ≤ 0 → 0 ≤ a → 0 ≤ d → ∀ B : ℤ, ∃ X : ℤ, 0 ≤ X ∧
    ∃ R : Finset ℤ, (∀ v ∈ R, 0 < v ∧ v ≤ X ∧ ∃ i : ℕ, x a d i = v ∧
      ∀ u : ℤ, 0 < u → u < v → ∃ j < i, x a d j = u) ∧ 7 * X + B < 18 * (R.card : ℤ)

def H2 : Prop :=
  ∀ a d : ℤ, 0 < a → 0 ≤ a → 0 ≤ d → ∀ B : ℤ, ∃ X : ℤ, 0 ≤ X ∧
    ∃ R : Finset ℤ, (∀ v ∈ R, 0 < v ∧ v ≤ X ∧ ∃ i : ℕ, x a d i = v ∧
      ∀ u : ℤ, 0 < u → u < v → ∃ j < i, x a d j = u) ∧ 7 * X + B < 18 * (R.card : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a257883_R1_H1_R1.H2 := by
  intro h1 h2 a d
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a d hle
  · exact h2 a d hgt

end OMA.R_oeis_a257883_R1_H1_R1_H2_R1
