import OMAReductions.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R1

/-!
Split H2 by (0 : ℂ) ∈ K vs (0 : ℂ) ∉ K.
-/

namespace OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R1_H2_R1

open Filter MeasureTheory Set OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0
open scoped ENNReal Topology

def H1 : Prop :=
  ∀ (K : Set ℂ), (0 : ℂ) ∈ K → IsCompact K → ZeroAnalyticCapacity K → μH[1] K = ⊤ →
    (∀ z₀ e : ℂ, ‖e‖ = 1 → μH[1] (K ∩ Set.range (fun t : ℝ => z₀ + t * e)) = 0) →
    (¬ ∃ S : ℕ → Set ℂ, (K ⊆ ⋃ n, S n) ∧ ∀ n, μH[1] (S n) < ⊤) →
    favardLength K = 0

def H2 : Prop :=
  ∀ (K : Set ℂ), (0 : ℂ) ∉ K → IsCompact K → ZeroAnalyticCapacity K → μH[1] K = ⊤ →
    (∀ z₀ e : ℂ, ‖e‖ = 1 → μH[1] (K ∩ Set.range (fun t : ℝ => z₀ + t * e)) = 0) →
    (¬ ∃ S : ℕ → Set ℂ, (K ⊆ ⋃ n, S n) ∧ ∀ n, μH[1] (S n) < ⊤) →
    favardLength K = 0

theorem main : H1 → H2 → OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R1.H2 := by
  intro h1 h2 K
  by_cases h : (0 : ℂ) ∈ K
  · exact h1 K h
  · exact h2 K (h)

end OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R1_H2_R1
