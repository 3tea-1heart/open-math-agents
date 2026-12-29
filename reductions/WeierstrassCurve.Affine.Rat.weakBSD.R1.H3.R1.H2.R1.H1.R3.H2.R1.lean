import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R3

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R3_H2_R1

open Complex Filter Set MeasureTheory UpperHalfPlane
open scoped Topology Real

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → ∀ r : ℚ, 0 ≤ r → r < 1 →
      ∃ (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) (_ : Γ.IsArithmetic)
        (g : CuspForm Γ 2),
        Subgroup.strictWidthInfty Γ = 1 ∧
        ∀ n : ℕ, 1 ≤ n →
          (UpperHalfPlane.qExpansion (Subgroup.strictWidthInfty Γ) g).coeff n =
            (E.LFunction n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → ∀ r : ℚ, 0 ≤ r → r < 1 →
      ∃ (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) (_ : Γ.IsArithmetic)
        (g : CuspForm Γ 2),
        Subgroup.strictWidthInfty Γ = 1 ∧
        ∀ n : ℕ, 1 ≤ n →
          (UpperHalfPlane.qExpansion (Subgroup.strictWidthInfty Γ) g).coeff n =
            (E.LFunction n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R3_H2_R1
