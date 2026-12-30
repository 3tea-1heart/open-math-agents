import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H3_R1_H1_R1

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H3_R1_H1_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), 0 < E.Δ → (E.j = 0 ∨ E.j = 1728) →
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 ≠ 0 →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : DecidableEq K), Module.finrank ℚ K = 2 ∧
      IsEmpty (K →+* ℝ) ∧ (∀ (p : ℕ) [Fact p.Prime],
      p ∣ E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den * E.Δ.num.natAbs →
      Nonempty (K →ₐ[ℚ] ℚ_[p])) ∧ ∃ (F : ℂ → ℂ), HasseWeil.HasAnalyticContinuation (E.baseChange K) F ∧
      F 1 = 0 ∧ deriv F 1 ≠ 0 ∧
      ∃ (res : E.Point →+ (E.baseChange K).toAffine.Point)
        (tr : (E.baseChange K).toAffine.Point →+ E.Point) (y : (E.baseChange K).toAffine.Point),
        (∀ a, tr (res a) = 2 • a) ∧ Function.Injective (zmultiplesHom E.Point (tr y))

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), E.Δ ≤ 0 → (E.j = 0 ∨ E.j = 1728) →
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 ≠ 0 →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : DecidableEq K), Module.finrank ℚ K = 2 ∧
      IsEmpty (K →+* ℝ) ∧ (∀ (p : ℕ) [Fact p.Prime],
      p ∣ E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den * E.Δ.num.natAbs →
      Nonempty (K →ₐ[ℚ] ℚ_[p])) ∧ ∃ (F : ℂ → ℂ), HasseWeil.HasAnalyticContinuation (E.baseChange K) F ∧
      F 1 = 0 ∧ deriv F 1 ≠ 0 ∧
      ∃ (res : E.Point →+ (E.baseChange K).toAffine.Point)
        (tr : (E.baseChange K).toAffine.Point →+ E.Point) (y : (E.baseChange K).toAffine.Point),
        (∀ a, tr (res a) = 2 • a) ∧ Function.Injective (zmultiplesHom E.Point (tr y))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 E _ L
  by_cases h : 0 < E.Δ
  · exact h1 E L h
  · exact h2 E L (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H3_R1_H1_R1_H1_R1
