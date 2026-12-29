import OMAStatements.S_wp_bass_quillen_conjecture

-- Reduction wp-bass-quillen-conjecture.R2 of Bass–Quillen conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_bass_quillen_conjecture_R2
open OMA.S_wp_bass_quillen_conjecture
open TensorProduct

/-- Even residues. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [IsRegularRing A] (n r : ℕ), n % 2 = 0 → (∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) A) P],
        IsVectorBundle (MvPolynomial (Fin n) A) P r →
          ∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M), IsVectorBundle A M r ∧
            Nonempty (P ≃ₗ[MvPolynomial (Fin n) A] (MvPolynomial (Fin n) A ⊗[A] M))) ∧
      (∀ (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N],
        IsVectorBundle A M r → IsVectorBundle A N r →
          Nonempty ((MvPolynomial (Fin n) A ⊗[A] M) ≃ₗ[MvPolynomial (Fin n) A]
            (MvPolynomial (Fin n) A ⊗[A] N)) →
          Nonempty (M ≃ₗ[A] N))

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsRegularRing A] (n r : ℕ), n % 2 ≠ 0 → (∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) A) P],
        IsVectorBundle (MvPolynomial (Fin n) A) P r →
          ∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M), IsVectorBundle A M r ∧
            Nonempty (P ≃ₗ[MvPolynomial (Fin n) A] (MvPolynomial (Fin n) A ⊗[A] M))) ∧
      (∀ (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N],
        IsVectorBundle A M r → IsVectorBundle A N r →
          Nonempty ((MvPolynomial (Fin n) A ⊗[A] M) ≃ₗ[MvPolynomial (Fin n) A]
            (MvPolynomial (Fin n) A ⊗[A] N)) →
          Nonempty (M ≃ₗ[A] N))

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_bass_quillen_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A _inst1 _inst2 n r
  by_cases hc : n % 2 = 0
  · exact @h1 A _inst1 _inst2 n r hc
  · exact @h2 A _inst1 _inst2 n r hc

end OMA.R_wp_bass_quillen_conjecture_R2
