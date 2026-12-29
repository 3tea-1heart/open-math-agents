import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1

/-!
Split H2 at η = 0.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ η : ℝ, η ≤ 0 → 0 < η → η < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.theta (n : ℝ)

def H2 : Prop :=
  ∀ η : ℝ, 0 < η → 0 < η → η < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.theta (n : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 η
  rcases le_or_gt η 0 with hle | hgt
  · exact h1 η hle
  · exact h2 η hgt

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1
