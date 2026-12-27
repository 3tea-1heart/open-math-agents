import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Split H1 by 0 ∈ F vs 0 ∉ F.
-/

namespace OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

open MeasureTheory AffineMap Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ (F : Set (EuclideanSpace ℝ (Fin 3))), 0 ∈ F → Kakeya.IsKakeya F →
    ∀ s : ℝ, 1 < s → s < 3 → ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin 3)) (k : ℕ → ℕ),
        F ⊆ ⋃ j, Metric.ball (x j) ((1 / 2 : ℝ) ^ k j) →
        ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s

def H2 : Prop :=
  ∀ (F : Set (EuclideanSpace ℝ (Fin 3))), 0 ∉ F → Kakeya.IsKakeya F →
    ∀ s : ℝ, 1 < s → s < 3 → ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin 3)) (k : ℕ → ℕ),
        F ⊆ ⋃ j, Metric.ball (x j) ((1 / 2 : ℝ) ^ k j) →
        ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 F
  by_cases h : 0 ∈ F
  · exact h1 F h
  · exact h2 F (h)

end OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
