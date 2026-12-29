import OMAReductions.R_SerreUniformity_serre_uniformity_R1_H3_R1

/-!
Split H3 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_SerreUniformity_serre_uniformity_R1_H3_R1_H3_R1

open scoped Classical

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], 0 < E.Δ → E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      ¬ ∃ L₁ L₂ : AddSubgroup (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        L₁ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        L₂ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        Nat.card L₁ = p ∧ Nat.card L₂ = p ∧ L₁ ⊓ L₂ = ⊥ ∧
        (∃ σ₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ₀.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ₀.toAlgHom) = L₁) ∧
        (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂) ∨
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁)) ∧
        (∀ σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁) →
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) = L₁) →
          L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom) = L₂)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.Δ ≤ 0 → E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      ¬ ∃ L₁ L₂ : AddSubgroup (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        L₁ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        L₂ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        Nat.card L₁ = p ∧ Nat.card L₂ = p ∧ L₁ ⊓ L₂ = ⊥ ∧
        (∃ σ₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ₀.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ₀.toAlgHom) = L₁) ∧
        (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂) ∨
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁)) ∧
        (∀ σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁) →
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) = L₁) →
          L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom) = L₂)

theorem main : H1 → H2 → OMA.R_SerreUniformity_serre_uniformity_R1_H3_R1.H3 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_SerreUniformity_serre_uniformity_R1_H3_R1_H3_R1
