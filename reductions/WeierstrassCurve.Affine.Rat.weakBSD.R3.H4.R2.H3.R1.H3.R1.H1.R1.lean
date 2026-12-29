import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H3_R1

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ), 0 < E.Δ → (E.j = 0 ∨ E.j = 1728) →
    HasseWeil.HasAnalyticContinuation E F → F 1 = 0 → deriv F 1 = 0 →
    ∃ (m : ℕ) (P : Fin m → E.Point) (R M : ℝ) (w : ℂ),
      LinearIndependent ℤ P ∧ 0 < R ∧ ‖w - 1‖ ≤ R ∧
      (∀ z ∈ Metric.sphere 1 R, ‖F z‖ ≤ M) ∧
      M * (‖w - 1‖ / R) ^ (m + 1) < ‖F w‖

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ), E.Δ ≤ 0 → (E.j = 0 ∨ E.j = 1728) →
    HasseWeil.HasAnalyticContinuation E F → F 1 = 0 → deriv F 1 = 0 →
    ∃ (m : ℕ) (P : Fin m → E.Point) (R M : ℝ) (w : ℂ),
      LinearIndependent ℤ P ∧ 0 < R ∧ ‖w - 1‖ ≤ R ∧
      (∀ z ∈ Metric.sphere 1 R, ‖F z‖ ≤ M) ∧
      M * (‖w - 1‖ / R) ^ (m + 1) < ‖F w‖

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H3_R1.H1 := by
  intro h1 h2 E _ F
  by_cases h : 0 < E.Δ
  · exact h1 E F h
  · exact h2 E F (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H3_R1_H1_R1
