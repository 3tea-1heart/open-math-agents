import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 by 0 ∈ K vs 0 ∉ K.
-/

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wp_hadwiger_conjecture

def H1 : Prop :=
  ∀ (K : Set (Fin 3 → ℝ)), 0 ∈ K → IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (¬ ∃ c : Fin 3 → ℝ, ∀ x, c + x ∈ K ↔ c - x ∈ K) →
    ¬ ((∃ p : Fin 4 → (Fin 3 → ℝ), K = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        K = f '' {x : Fin 3 → ℝ | 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
          0 ≤ x 0 ∧ x 0 ≤ 1 - x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 2}) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        K = f '' {x : Fin 3 → ℝ |
          0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1})) →
    (∀ P : Finset (Fin 3 → ℝ), K ≠ convexHull ℝ (P : Set (Fin 3 → ℝ))) →
    CoveredBy K 7

def H2 : Prop :=
  ∀ (K : Set (Fin 3 → ℝ)), 0 ∉ K → IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (¬ ∃ c : Fin 3 → ℝ, ∀ x, c + x ∈ K ↔ c - x ∈ K) →
    ¬ ((∃ p : Fin 4 → (Fin 3 → ℝ), K = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        K = f '' {x : Fin 3 → ℝ | 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
          0 ≤ x 0 ∧ x 0 ≤ 1 - x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 2}) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        K = f '' {x : Fin 3 → ℝ |
          0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1})) →
    (∀ P : Finset (Fin 3 → ℝ), K ≠ convexHull ℝ (P : Set (Fin 3 → ℝ))) →
    CoveredBy K 7

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K
  by_cases h : 0 ∈ K
  · exact h1 K h
  · exact h2 K (h)

end OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
