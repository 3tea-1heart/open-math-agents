import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1_H2_R1

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (K : Type) [Field K] [NumberField K], 0 < E.Δ → Module.finrank ℚ K = 2 →
    ∃ r : E.tateShafarevich →+ (E.baseChange K).toAffine.tateShafarevich,
      ∀ x, r x = 0 → (2 : ℕ) • x = 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (K : Type) [Field K] [NumberField K], E.Δ ≤ 0 → Module.finrank ℚ K = 2 →
    ∃ r : E.tateShafarevich →+ (E.baseChange K).toAffine.tateShafarevich,
      ∀ x, r x = 0 → (2 : ℕ) • x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 E _ K _ _
  by_cases h : 0 < E.Δ
  · exact h1 E K h
  · exact h2 E K (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1
