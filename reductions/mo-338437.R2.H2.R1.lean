import OMAReductions.R_mo_338437_R2

/-!
Split H2 by 0 ∈ S vs 0 ∉ S.
-/

namespace OMA.R_mo_338437_R2_H2_R1

open OMA.S_mo_338437 (Plane)
open MeasureTheory
open scoped symmDiff

def H1 : Prop :=
  ∀ (S : Set Plane), 0 ∈ S → S.Finite → ∀ s₀ ∈ S,
    ∀ (A : Set Plane), volume A ≠ 0 → volume Aᶜ ≠ 0 →
      ((¬ ∃ c : ℝ, A = {x | x 0 < c} ∨ A = {x | c < x 0}) ∨
        (∃ x ∈ S, x ≠ s₀ ∧ x 0 = s₀ 0)) →
      ∃ e₁ e₂ : Plane ≃ᵢ Plane,
        (S ∩ e₁ ⁻¹' A) ∆ (S ∩ e₂ ⁻¹' A) = {s₀}

def H2 : Prop :=
  ∀ (S : Set Plane), 0 ∉ S → S.Finite → ∀ s₀ ∈ S,
    ∀ (A : Set Plane), volume A ≠ 0 → volume Aᶜ ≠ 0 →
      ((¬ ∃ c : ℝ, A = {x | x 0 < c} ∨ A = {x | c < x 0}) ∨
        (∃ x ∈ S, x ≠ s₀ ∧ x 0 = s₀ 0)) →
      ∃ e₁ e₂ : Plane ≃ᵢ Plane,
        (S ∩ e₁ ⁻¹' A) ∆ (S ∩ e₂ ⁻¹' A) = {s₀}

theorem main : H1 → H2 → OMA.R_mo_338437_R2.H2 := by
  intro h1 h2 S
  by_cases h : 0 ∈ S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_mo_338437_R2_H2_R1
