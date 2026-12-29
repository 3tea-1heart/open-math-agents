import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1_H2_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1
