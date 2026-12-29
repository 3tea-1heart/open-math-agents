import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H1_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (K : Type) [Field K] [NumberField K], 0 < E.Δ → Module.finrank ℚ K = 2 →
    Finite (E.baseChange K).toAffine.tateShafarevich → Finite E.tateShafarevich

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (K : Type) [Field K] [NumberField K], E.Δ ≤ 0 → Module.finrank ℚ K = 2 →
    Finite (E.baseChange K).toAffine.tateShafarevich → Finite E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 E _ K _ _
  by_cases h : 0 < E.Δ
  · exact h1 E K h
  · exact h2 E K (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H1_R1_H2_R1
