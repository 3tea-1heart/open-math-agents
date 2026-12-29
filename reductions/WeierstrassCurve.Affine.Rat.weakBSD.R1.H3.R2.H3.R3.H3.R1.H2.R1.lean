import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H3_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → ¬ ∃ x : E.tateShafarevich, x ≠ 0 ∧ (2 : ℕ) • x = 0 ∧
      ∀ k : ℕ, ∃ y : E.tateShafarevich, (2 ^ k : ℕ) • y = x

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → ¬ ∃ x : E.tateShafarevich, x ≠ 0 ∧ (2 : ℕ) • x = 0 ∧
      ∀ k : ℕ, ∃ y : E.tateShafarevich, (2 ^ k : ℕ) • y = x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H3_R1.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H3_R1_H2_R1
