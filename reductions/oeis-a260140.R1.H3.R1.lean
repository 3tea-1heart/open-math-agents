import OMAReductions.R_oeis_a260140_R1

/-!
Split H3 at b = 0.
-/

namespace OMA.R_oeis_a260140_R1_H3_R1

open OMA.S_oeis_a260140

def H1 : Prop :=
  ∀ b c : ℤ, b ≤ 0 → 0 < b → ∀ n : ℕ, 1 ≤ n → ∃ x ∈ T n, ∃ y ∈ T n, b * x + c = y

def H2 : Prop :=
  ∀ b c : ℤ, 0 < b → 0 < b → ∀ n : ℕ, 1 ≤ n → ∃ x ∈ T n, ∃ y ∈ T n, b * x + c = y

theorem main : H1 → H2 → OMA.R_oeis_a260140_R1.H3 := by
  intro h1 h2 b c
  rcases le_or_gt b 0 with hle | hgt
  · exact h1 b c hle
  · exact h2 b c hgt

end OMA.R_oeis_a260140_R1_H3_R1
