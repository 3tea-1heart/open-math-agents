import OMAReductions.R_mo_338437_R1

/-!
Split H2 by 0 ∈ S vs 0 ∉ S.
-/

namespace OMA.R_mo_338437_R1_H2_R1

open OMA.S_mo_338437
open Set MeasureTheory
open scoped ENNReal symmDiff

def H1 : Prop :=
  ∀ (S : Set Plane), 0 ∈ S → S.Finite → ∀ s ∈ S, ∀ (A : Set Plane),
    A.Nonempty → Aᶜ.Nonempty → ¬ NullMeasurableSet A volume → ¬ BaireMeasurableSet A →
    (∃ (c : ℝ≥0∞) (r : ℝ), 0 < c ∧ 0 < r ∧
      ∀ (g : Plane ≃ᵢ Plane) (x : Plane), x ∈ A ∆ (g ⁻¹' A) →
        c ≤ volume ((A ∆ (g ⁻¹' A)) ∩ Metric.ball x r)) →
    ¬ ∃ F : Set ↥(S \ {s}) → Prop,
      ∀ e : Plane ≃ᵢ Plane, e s ∈ A ↔ F {z | e z.val ∈ A}

def H2 : Prop :=
  ∀ (S : Set Plane), 0 ∉ S → S.Finite → ∀ s ∈ S, ∀ (A : Set Plane),
    A.Nonempty → Aᶜ.Nonempty → ¬ NullMeasurableSet A volume → ¬ BaireMeasurableSet A →
    (∃ (c : ℝ≥0∞) (r : ℝ), 0 < c ∧ 0 < r ∧
      ∀ (g : Plane ≃ᵢ Plane) (x : Plane), x ∈ A ∆ (g ⁻¹' A) →
        c ≤ volume ((A ∆ (g ⁻¹' A)) ∩ Metric.ball x r)) →
    ¬ ∃ F : Set ↥(S \ {s}) → Prop,
      ∀ e : Plane ≃ᵢ Plane, e s ∈ A ↔ F {z | e z.val ∈ A}

theorem main : H1 → H2 → OMA.R_mo_338437_R1.H2 := by
  intro h1 h2 S
  by_cases h : 0 ∈ S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_mo_338437_R1_H2_R1
