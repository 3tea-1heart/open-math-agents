import OMAReductions.R_mo_3307_R1_H2_R1

/-!
Split H2 by 0 ∈ S vs 0 ∉ S.
-/

namespace OMA.R_mo_3307_R1_H2_R1_H2_R1

open Metric MeasureTheory

def H1 : Prop :=
  ∀ (S : Set (EuclideanSpace ℝ (Fin 2))), 0 ∈ S → (∀ ε > 0, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ r ≥ R,
        (S ∩ ball x r).Finite ∧
        |((S ∩ ball x r).ncard : ℝ) - Real.pi * r ^ 2| ≤ ε * (Real.pi * r ^ 2)) →
    (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ¬ ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ S ↔ x + v ∈ S) →
    (∀ δ : ℝ, 0 < δ → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y < δ) →
    ∀ A : ℝ, 0 < A → ∃ a b c : EuclideanSpace ℝ (Fin 2),
      Disjoint (convexHull ℝ {a, b, c}) S ∧
      ENNReal.ofReal A ≤ volume (convexHull ℝ {a, b, c})

def H2 : Prop :=
  ∀ (S : Set (EuclideanSpace ℝ (Fin 2))), 0 ∉ S → (∀ ε > 0, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ r ≥ R,
        (S ∩ ball x r).Finite ∧
        |((S ∩ ball x r).ncard : ℝ) - Real.pi * r ^ 2| ≤ ε * (Real.pi * r ^ 2)) →
    (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ¬ ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ S ↔ x + v ∈ S) →
    (∀ δ : ℝ, 0 < δ → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y < δ) →
    ∀ A : ℝ, 0 < A → ∃ a b c : EuclideanSpace ℝ (Fin 2),
      Disjoint (convexHull ℝ {a, b, c}) S ∧
      ENNReal.ofReal A ≤ volume (convexHull ℝ {a, b, c})

theorem main : H1 → H2 → OMA.R_mo_3307_R1_H2_R1.H2 := by
  intro h1 h2 S
  by_cases h : 0 ∈ S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_mo_3307_R1_H2_R1_H2_R1
