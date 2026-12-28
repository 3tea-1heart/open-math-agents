import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4_H2_R1

/-!
Split H3 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4_H2_R1_H3_R1

open Filter
open scoped Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → HasseWeil.HasMeromorphicContinuation E L →
    ∃ᶠ n : ℕ in atTop, ∀ (k : ℕ) (P : Fin k → E.Point),
      (∀ i j, ∀ Q : E.Point, P i - P j = (2 ^ n : ℕ) • Q → i = j) →
      (k : ℝ) * ‖L (1 + (2 : ℂ)⁻¹ ^ n)‖ ≤ (3 / 2 : ℝ) ^ n

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), 2 < Module.finrank ℚ K → HasseWeil.HasMeromorphicContinuation E L →
    ∃ᶠ n : ℕ in atTop, ∀ (k : ℕ) (P : Fin k → E.Point),
      (∀ i j, ∀ Q : E.Point, P i - P j = (2 ^ n : ℕ) • Q → i = j) →
      (k : ℝ) * ‖L (1 + (2 : ℂ)⁻¹ ^ n)‖ ≤ (3 / 2 : ℝ) ^ n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4_H2_R1.H3 := by
  intro h1 h2 K _ _ _ E _ L
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E L h
  · exact h2 K E L (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4_H2_R1_H3_R1
