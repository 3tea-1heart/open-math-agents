import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3

/-!
Split H3 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H3_R1

open WeierstrassCurve WeierstrassCurve.Affine

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), 0 < E.Δ → HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∀ P : E.Point, ∃ n : ℕ, n ≠ 0 ∧ n • P = 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), E.Δ ≤ 0 → HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∀ P : E.Point, ∃ n : ℕ, n ≠ 0 ∧ n • P = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3.H3 := by
  intro h1 h2 E _ L
  by_cases h : 0 < E.Δ
  · exact h1 E L h
  · exact h2 E L (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H3_R1
