import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → HasseWeil.HasMeromorphicContinuation E L →
    ∀ n : ℕ, 2 ≤ n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
      n ≤ Module.finrank ℤ E.Point

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), 2 < Module.finrank ℚ K → HasseWeil.HasMeromorphicContinuation E L →
    ∀ n : ℕ, 2 ≤ n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
      n ≤ Module.finrank ℤ E.Point

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2.H2 := by
  intro h1 h2 K _ _ _ E _ L
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E L h
  · exact h2 K E L (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2_H2_R1
