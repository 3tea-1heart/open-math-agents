import Mathlib

namespace OMA.S_mo_33787

open scoped Matrix UpperHalfPlane

/-- The rational span of the two periods 1 and z. -/
noncomputable def periodSpace (z : ℂ) : Submodule ℚ ℂ :=
  Submodule.span ℚ ({1, z} : Set ℂ)

/-- Analytic rational endomorphisms on the diagonal modular curve τ ↦ E_τ³,
where E_τ = ℂ / (ℤ + ℤτ). A matrix must preserve the rationalized product lattice. -/
def IsQuasiEnd (τ : ℍ) (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ v : Fin 3 → ℂ, (∀ i, v i ∈ periodSpace τ) →
    ∀ i, (M *ᵥ v) i ∈ periodSpace τ

/-- For the elliptic cube, an action of ℚ(√(-d)) by rational endomorphisms
exists exactly at periods in that field. At those points the full rational
endomorphism algebra consists of all 3 × 3 matrices over the same field. -/
theorem main : ∀ (τ : ℍ) (d : ℕ), 0 < d →
    let K := periodSpace ((Real.sqrt d : ℂ) * Complex.I)
    ((∃ M : Matrix (Fin 3) (Fin 3) ℂ, IsQuasiEnd τ M ∧ M ^ 2 = (-(d : ℂ)) • 1) ↔
      (τ : ℂ) ∈ K) ∧
    ((τ : ℂ) ∈ K → ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
      IsQuasiEnd τ M ↔ ∀ i j, M i j ∈ K) := by sorry

end OMA.S_mo_33787
