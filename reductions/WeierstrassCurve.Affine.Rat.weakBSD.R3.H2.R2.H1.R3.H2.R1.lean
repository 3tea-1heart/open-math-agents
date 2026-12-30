import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3_H2_R1

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (U : ℂ → ℂ), 0 < E.Δ → HasseWeil.HasAnalyticContinuation E U → U 1 ≠ 0 →
    ∃ (p : ℕ) (_ : Fact p.Prime) (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
      (z : ℕ → Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ))),
      Odd p ∧
      (∀ n P, IsOpen {σ | z n σ = P}) ∧
      (∀ n σ τ, z n (σ * τ) = z n σ + Point.map (W' := E) σ.toAlgHom (z n τ)) ∧
      (∀ n, (p ^ n : ℕ) • z n = 0) ∧ (∀ n, p • z (n + 1) = z n) ∧
      ∃ n, ¬ ∃ P : Affine.Point (E⁄(AlgebraicClosure ℚ_[p])),
        ∀ (τ : Field.absoluteGaloisGroup ℚ_[p]) (σ : Field.absoluteGaloisGroup ℚ),
          (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Point.map (W' := E) j (z n σ) =
            Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (U : ℂ → ℂ), E.Δ ≤ 0 → HasseWeil.HasAnalyticContinuation E U → U 1 ≠ 0 →
    ∃ (p : ℕ) (_ : Fact p.Prime) (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
      (z : ℕ → Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ))),
      Odd p ∧
      (∀ n P, IsOpen {σ | z n σ = P}) ∧
      (∀ n σ τ, z n (σ * τ) = z n σ + Point.map (W' := E) σ.toAlgHom (z n τ)) ∧
      (∀ n, (p ^ n : ℕ) • z n = 0) ∧ (∀ n, p • z (n + 1) = z n) ∧
      ∃ n, ¬ ∃ P : Affine.Point (E⁄(AlgebraicClosure ℚ_[p])),
        ∀ (τ : Field.absoluteGaloisGroup ℚ_[p]) (σ : Field.absoluteGaloisGroup ℚ),
          (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Point.map (W' := E) j (z n σ) =
            Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3.H2 := by
  intro h1 h2 E _ U
  by_cases h : 0 < E.Δ
  · exact h1 E U h
  · exact h2 E U (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3_H2_R1
