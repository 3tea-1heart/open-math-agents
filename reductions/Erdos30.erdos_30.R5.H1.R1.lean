import OMAReductions.R_Erdos30_erdos_30_R5

/-!
Split H1 at ε = 1.
-/

namespace OMA.R_Erdos30_erdos_30_R5_H1_R1

open Filter Erdos30
open scoped Asymptotics

def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε ≤ 1 → ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (h N : ℝ) - (N : ℝ).sqrt ≤ C * (N : ℝ) ^ ε

def H2 : Prop :=
  ∀ ε > (0 : ℝ), 1 < ε → ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (h N : ℝ) - (N : ℝ).sqrt ≤ C * (N : ℝ) ^ ε

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R5.H1 := by
  intro h1 h2 ε hpos
  rcases le_or_gt ε 1 with hle | hgt
  · exact h1 ε hpos hle
  · exact h2 ε hpos hgt

end OMA.R_Erdos30_erdos_30_R5_H1_R1
