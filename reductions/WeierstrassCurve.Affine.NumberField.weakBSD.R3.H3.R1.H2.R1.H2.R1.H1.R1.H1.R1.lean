import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1_H1_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → Module.finrank ℚ K = 1 →
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ n : ℕ, 0 < n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
    n ≤ Module.finrank ℤ E.Point + Nat.log 2
      (Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, ((2 : ℕ) ^ j) • y = x})

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), 2 < Module.finrank ℚ K → Module.finrank ℚ K = 1 →
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ n : ℕ, 0 < n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
    n ≤ Module.finrank ℤ E.Point + Nat.log 2
      (Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, ((2 : ℕ) ^ j) • y = x})

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 K _ _ _ E _ L
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E L h
  · exact h2 K E L (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
