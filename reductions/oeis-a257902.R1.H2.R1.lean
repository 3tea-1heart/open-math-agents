import OMAReductions.R_oeis_a257902_R1

/-!
Split H2 at a₁ = 0.
-/

namespace OMA.R_oeis_a257902_R1_H2_R1

open OMA.S_oeis_a257902

def H1 : Prop :=
  ∀ a₁ d₁ : ℤ, a₁ ≤ 0 → 0 ≤ a₁ → 0 ≤ d₁ → ∀ z : ℤ, z < 0 → ∃ k, y a₁ d₁ k = z

def H2 : Prop :=
  ∀ a₁ d₁ : ℤ, 0 < a₁ → 0 ≤ a₁ → 0 ≤ d₁ → ∀ z : ℤ, z < 0 → ∃ k, y a₁ d₁ k = z

theorem main : H1 → H2 → OMA.R_oeis_a257902_R1.H2 := by
  intro h1 h2 a₁ d₁
  rcases le_or_gt a₁ 0 with hle | hgt
  · exact h1 a₁ d₁ hle
  · exact h2 a₁ d₁ hgt

end OMA.R_oeis_a257902_R1_H2_R1
