import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H3_R1

/-!
Split H4 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H3_R1_H4_R1

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
open scoped Classical

def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ), 0 < E.Δ → HasseWeil.HasMeromorphicContinuation E L →
    r ≤ 1 → meromorphicOrderAt L 1 = (r : WithTop ℤ) →
      Finite E.tateShafarevich → Module.finrank ℤ E.Point % 2 = r % 2

def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ), E.Δ ≤ 0 → HasseWeil.HasMeromorphicContinuation E L →
    r ≤ 1 → meromorphicOrderAt L 1 = (r : WithTop ℤ) →
      Finite E.tateShafarevich → Module.finrank ℤ E.Point % 2 = r % 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 E _ L r
  by_cases h : 0 < E.Δ
  · exact h1 E L r h
  · exact h2 E L r (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H3_R1_H4_R1
