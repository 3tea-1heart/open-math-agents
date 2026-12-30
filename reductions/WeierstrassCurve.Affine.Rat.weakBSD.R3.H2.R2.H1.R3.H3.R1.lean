import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3

/-!
Split H3 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3_H3_R1

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → ∃ T : ∀ (q : ℕ) [Fact q.Prime],
        (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ))) →
          (Affine.Point (E⁄ℚ_[q]) →+ AddCircle (1 : ℝ)),
      (∀ (q : ℕ) [Fact q.Prime], T q 0 = 0) ∧
      ∀ c : Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)),
        (∀ P, IsOpen {σ | c σ = P}) →
        (∀ σ τ, c (σ * τ) = c σ + Point.map (W' := E) σ.toAlgHom (c τ)) →
        (∀ (q : ℕ) [Fact q.Prime] (m : ℕ), T q (m • c) = m • T q c) ∧
        (∀ (q : ℕ) [Fact q.Prime] (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q]),
          T q c = 0 → ∃ P : Affine.Point (E⁄(AlgebraicClosure ℚ_[q])),
          ∀ (τ : Field.absoluteGaloisGroup ℚ_[q]) (σ : Field.absoluteGaloisGroup ℚ),
            (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
            Point.map (W' := E) j (c σ) =
              Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P) ∧
        (∀ (m : ℕ), Odd m → m • c = 0 → ∀ P : E.Point,
          (∑ᶠ q : Nat.Primes, letI : Fact q.val.Prime := ⟨q.property⟩
            T q.val c (Point.baseChange (W' := E) ℚ ℚ_[q.val] P)) = 0)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → ∃ T : ∀ (q : ℕ) [Fact q.Prime],
        (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ))) →
          (Affine.Point (E⁄ℚ_[q]) →+ AddCircle (1 : ℝ)),
      (∀ (q : ℕ) [Fact q.Prime], T q 0 = 0) ∧
      ∀ c : Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)),
        (∀ P, IsOpen {σ | c σ = P}) →
        (∀ σ τ, c (σ * τ) = c σ + Point.map (W' := E) σ.toAlgHom (c τ)) →
        (∀ (q : ℕ) [Fact q.Prime] (m : ℕ), T q (m • c) = m • T q c) ∧
        (∀ (q : ℕ) [Fact q.Prime] (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q]),
          T q c = 0 → ∃ P : Affine.Point (E⁄(AlgebraicClosure ℚ_[q])),
          ∀ (τ : Field.absoluteGaloisGroup ℚ_[q]) (σ : Field.absoluteGaloisGroup ℚ),
            (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
            Point.map (W' := E) j (c σ) =
              Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P) ∧
        (∀ (m : ℕ), Odd m → m • c = 0 → ∀ P : E.Point,
          (∑ᶠ q : Nat.Primes, letI : Fact q.val.Prime := ⟨q.property⟩
            T q.val c (Point.baseChange (W' := E) ℚ ℚ_[q.val] P)) = 0)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3.H3 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3_H3_R1
