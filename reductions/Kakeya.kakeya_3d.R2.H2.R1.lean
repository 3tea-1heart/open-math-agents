import OMAReductions.R_Kakeya_kakeya_3d_R2

/-!
Split H2 by 0 ∈ S vs 0 ∉ S.
-/

namespace OMA.R_Kakeya_kakeya_3d_R2_H2_R1

open MeasureTheory Metric

def H1 : Prop :=
  ∀ (S : Set (EuclideanSpace ℝ (Fin 3))), 0 ∈ S → Kakeya.IsKakeya S → ∀ s : ENNReal, 2 < s → s < 3 → s ≤ dimH S

def H2 : Prop :=
  ∀ (S : Set (EuclideanSpace ℝ (Fin 3))), 0 ∉ S → Kakeya.IsKakeya S → ∀ s : ENNReal, 2 < s → s < 3 → s ≤ dimH S

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_3d_R2.H2 := by
  intro h1 h2 S
  by_cases h : 0 ∈ S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_Kakeya_kakeya_3d_R2_H2_R1
