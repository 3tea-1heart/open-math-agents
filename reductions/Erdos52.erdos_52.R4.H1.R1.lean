import OMAReductions.R_Erdos52_erdos_52_R4

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Erdos52_erdos_52_R4_H1_R1

open scoped Pointwise

def H1 : Prop :=
  ∀ (ε : ℝ), ε ≤ 0 → 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (B : Finset ℤ),
    (∀ b ∈ B, 0 < b) →
    (max (B + B).card (B * B).card : ℝ) ≥ C * (B.card : ℝ) ^ (2 - ε)

def H2 : Prop :=
  ∀ (ε : ℝ), 0 < ε → 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (B : Finset ℤ),
    (∀ b ∈ B, 0 < b) →
    (max (B + B).card (B * B).card : ℝ) ≥ C * (B.card : ℝ) ^ (2 - ε)

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R4.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos52_erdos_52_R4_H1_R1
