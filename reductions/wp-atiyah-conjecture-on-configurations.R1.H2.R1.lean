import OMAReductions.R_wp_atiyah_conjecture_on_configurations_R1

namespace OMA.R_wp_atiyah_conjecture_on_configurations_R1_H2_R1

open OMA.S_wp_atiyah_conjecture_on_configurations

/-- Point counts `n ≤ 2`: vacuously discharged because every configuration of at most two points in `ℝ^3` is collinear. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 2 → ∀ (p : Fin n → Fin 3 → ℝ), Function.Injective p →
    ¬ (∃ (c u : Fin 3 → ℝ) (t : Fin n → ℝ), u ≠ 0 ∧ ∀ j, p j = c + t j • u) →
      (configurationMatrix p).det ≠ 0

/-- Non-collinear configurations of `3 ≤ n` points. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n → Fin 3 → ℝ), Function.Injective p →
    ¬ (∃ (c u : Fin 3 → ℝ) (t : Fin n → ℝ), u ≠ 0 ∧ ∀ j, p j = c + t j • u) →
      (configurationMatrix p).det ≠ 0

theorem main : H1 → H2 → OMA.R_wp_atiyah_conjecture_on_configurations_R1.H2 := by
  intro h1 h2 n p hinj hncol
  by_cases hle : n ≤ 2
  · exact h1 n hle p hinj hncol
  · exact h2 n (by omega) p hinj hncol

end OMA.R_wp_atiyah_conjecture_on_configurations_R1_H2_R1
