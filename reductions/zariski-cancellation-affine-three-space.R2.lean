import OMAStatements.S_zariski_cancellation_affine_three_space

-- Reduction zariski-cancellation-affine-three-space.R2 of Zariski cancellation problem for affine 3-space over ℂ
-- Credit: @adavidzh

namespace OMA.R_zariski_cancellation_affine_three_space_R2
open OMA.S_zariski_cancellation_affine_three_space

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A], Nonempty A → Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
        Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A], ¬ Nonempty A → Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
        Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ)

theorem main : H1 → H2 →
    type_of% @OMA.S_zariski_cancellation_affine_three_space.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A _inst1 _inst2
  by_cases hc : Nonempty A
  · exact @h1 A _inst1 _inst2 hc
  · exact @h2 A _inst1 _inst2 hc

end OMA.R_zariski_cancellation_affine_three_space_R2
