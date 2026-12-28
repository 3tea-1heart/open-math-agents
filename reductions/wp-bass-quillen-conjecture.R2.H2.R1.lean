import OMAReductions.R_wp_bass_quillen_conjecture_R2

/-! Split injectivity of extension of scalars by specializing at the origin. -/
-- Credit: @qixingyiguan
namespace OMA.R_wp_bass_quillen_conjecture_R2_H2_R1

open OMA.S_wp_bass_quillen_conjecture TensorProduct

/-- Extension along any split algebra map reflects isomorphism of modules. -/
private theorem reflectIso {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (ev : B →ₐ[A] A) {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : (B ⊗[A] M) ≃ₗ[B] (B ⊗[A] N)) :
    Nonempty (M ≃ₗ[A] N) := by
  letI : Algebra B A := ev.toRingHom.toAlgebra
  letI : IsScalarTower A B A :=
    IsScalarTower.of_algebraMap_eq fun x => (ev.commutes x).symm
  have collapse (V : Type) [AddCommGroup V] [Module A V] :
      (A ⊗[B] (B ⊗[A] V)) ≃ₗ[A] V :=
    (AlgebraTensorModule.cancelBaseChange A B A A V).trans (TensorProduct.lid A V)
  exact ⟨(collapse M).symm.trans ((e.baseChange B A _ _).trans (collapse N))⟩

/-- Find a finite projective model, without imposing any rank on the model. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [IsRegularRing A] (n r : ℕ), n % 2 ≠ 0 →
    ∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) A) P],
      IsVectorBundle (MvPolynomial (Fin n) A) P r →
        ∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M),
          Module.Finite A M ∧ Module.Projective A M ∧
          Nonempty (P ≃ₗ[MvPolynomial (Fin n) A] (MvPolynomial (Fin n) A ⊗[A] M))

/-- Reflect the stalk rank of an extended module along the zero section. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsRegularRing A] (n r : ℕ), n % 2 ≠ 0 →
    ∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) A) P],
      IsVectorBundle (MvPolynomial (Fin n) A) P r →
      ∀ (M : Type) [AddCommGroup M] [Module A M],
        Module.Finite A M → Module.Projective A M →
        Nonempty (P ≃ₗ[MvPolynomial (Fin n) A] (MvPolynomial (Fin n) A ⊗[A] M)) →
        ∀ p : PrimeSpectrum A, Module.rankAtStalk M p = r

theorem main : H1 → H2 → OMA.R_wp_bass_quillen_conjecture_R2.H2 := by
  intro h1 h2 A _ _ n r hn
  constructor
  · intro P _ _ hP
    obtain ⟨M, g, m, hf, hp, e⟩ := h1 A n r hn P hP
    exact ⟨M, g, m, ⟨hf, hp, h2 A n r hn P hP M hf hp e⟩, e⟩
  · rintro M N _ _ _ _ _ _ ⟨e⟩
    exact reflectIso (MvPolynomial.aeval (fun _ : Fin n => (0 : A))) e

end OMA.R_wp_bass_quillen_conjecture_R2_H2_R1
