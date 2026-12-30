import OMAReductions.R_oeis_a257883_R1_H1_R1

/-!
Split H1 at a = 0.
-/

namespace OMA.R_oeis_a257883_R1_H1_R1_H1_R1

open OMA.S_oeis_a257883 Finset

def H1 : Prop :=
  ∀ a d : ℤ, a ≤ 0 → 0 ≤ a → 0 ≤ d → ∃ C : ℤ, ∀ X : ℤ, 0 ≤ X →
    ∀ D : Finset ℤ, (∀ v ∈ D, 0 < v ∧ v ≤ X ∧
      ∃ j : ℕ, x a d j = v ∧ y a d (j+1) < 0) → 18 * (D.card : ℤ) ≤ 7 * X + C

def H2 : Prop :=
  ∀ a d : ℤ, 0 < a → 0 ≤ a → 0 ≤ d → ∃ C : ℤ, ∀ X : ℤ, 0 ≤ X →
    ∀ D : Finset ℤ, (∀ v ∈ D, 0 < v ∧ v ≤ X ∧
      ∃ j : ℕ, x a d j = v ∧ y a d (j+1) < 0) → 18 * (D.card : ℤ) ≤ 7 * X + C

theorem main : H1 → H2 → OMA.R_oeis_a257883_R1_H1_R1.H1 := by
  intro h1 h2 a d
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a d hle
  · exact h2 a d hgt

end OMA.R_oeis_a257883_R1_H1_R1_H1_R1
