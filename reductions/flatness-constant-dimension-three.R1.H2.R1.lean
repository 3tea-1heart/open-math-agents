import OMAReductions.R_flatness_constant_dimension_three_R1

/-!
Split H2 by 0 ∈ K vs 0 ∉ K.
-/

namespace OMA.R_flatness_constant_dimension_three_R1_H2_R1

def H1 : Prop :=
  ∀ (K : Set (Fin 3 → ℝ)), 0 ∈ K → IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior K) →
      ¬ (∃ a b : Fin 3 → ℝ, K = {x : Fin 3 → ℝ | ∀ i, a i ≤ x i ∧ x i ≤ b i}) →
        ∃ u : Fin 3 → ℤ, u ≠ 0 ∧ OMA.S_flatness_constant_dimension_three.width K u ≤ 2 + Real.sqrt 2

def H2 : Prop :=
  ∀ (K : Set (Fin 3 → ℝ)), 0 ∉ K → IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior K) →
      ¬ (∃ a b : Fin 3 → ℝ, K = {x : Fin 3 → ℝ | ∀ i, a i ≤ x i ∧ x i ≤ b i}) →
        ∃ u : Fin 3 → ℤ, u ≠ 0 ∧ OMA.S_flatness_constant_dimension_three.width K u ≤ 2 + Real.sqrt 2

theorem main : H1 → H2 → OMA.R_flatness_constant_dimension_three_R1.H2 := by
  intro h1 h2 K
  by_cases h : 0 ∈ K
  · exact h1 K h
  · exact h2 K (h)

end OMA.R_flatness_constant_dimension_three_R1_H2_R1
