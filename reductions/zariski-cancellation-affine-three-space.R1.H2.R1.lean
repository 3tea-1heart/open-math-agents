import OMAReductions.R_zariski_cancellation_affine_three_space_R1

/-!
Split H2 by Finite A vs ¬ Finite A.
-/

namespace OMA.R_zariski_cancellation_affine_three_space_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A], Finite A → Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
    (¬ ∃ (D : Derivation ℂ A A) (s : A), (∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) ∧ D s = 1) →
    (∃ (D : Derivation ℂ A A) (a₀ : A), (∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) ∧ D a₀ ≠ 0) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ)

def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A], ¬ Finite A → Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
    (¬ ∃ (D : Derivation ℂ A A) (s : A), (∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) ∧ D s = 1) →
    (∃ (D : Derivation ℂ A A) (a₀ : A), (∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) ∧ D a₀ ≠ 0) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ)

theorem main : H1 → H2 → OMA.R_zariski_cancellation_affine_three_space_R1.H2 := by
  intro h1 h2 A _ _
  by_cases h : Finite A
  · exact h1 A h
  · exact h2 A (h)

end OMA.R_zariski_cancellation_affine_three_space_R1_H2_R1
