import OMAReductions.R_wp_bass_quillen_conjecture_R2

-- Credit: @qixingyiguan
/-!
The zero section reflects isomorphisms without rank or regularity assumptions.
For essential surjectivity, reduce to local freeness over polynomial rings on
regular local bases and the patching criterion over the base spectrum.
-/
open TensorProduct OMA.S_wp_bass_quillen_conjecture
namespace OMA.R_wp_bass_quillen_conjecture_R2_H1_R1

/-- Only the regular local case of freeness. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] (n r : ℕ), n % 2 = 0 →
    ∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) R) P],
      IsVectorBundle (MvPolynomial (Fin n) R) P r →
      Module.Free (MvPolynomial (Fin n) R) P

/-- Patching along the spectrum of the coefficient ring. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsRegularRing A] (n r : ℕ), n % 2 = 0 →
    ∀ (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) A) P],
      IsVectorBundle (MvPolynomial (Fin n) A) P r →
      (∀ p : PrimeSpectrum A,
        let T := MvPolynomial (Fin n) (Localization.AtPrime p.asIdeal)
        let _ : Algebra (MvPolynomial (Fin n) A) T :=
          (MvPolynomial.map (algebraMap A (Localization.AtPrime p.asIdeal))).toAlgebra
        Module.Free T (T ⊗[MvPolynomial (Fin n) A] P)) →
      ∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M), IsVectorBundle A M r ∧
        Nonempty (P ≃ₗ[MvPolynomial (Fin n) A] (MvPolynomial (Fin n) A ⊗[A] M))

lemma specialize (A : Type) [CommRing A] (n : ℕ)
    (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : (MvPolynomial (Fin n) A ⊗[A] M) ≃ₗ[MvPolynomial (Fin n) A]
      (MvPolynomial (Fin n) A ⊗[A] N)) : Nonempty (M ≃ₗ[A] N) := by
  let B := MvPolynomial (Fin n) A
  let _ : Algebra B A := (MvPolynomial.constantCoeff : B →+* A).toAlgebra
  have _ : IsScalarTower A B A := IsScalarTower.of_algebraMap_eq fun x =>
    (MvPolynomial.constantCoeff_C (Fin n) x).symm
  let left := (AlgebraTensorModule.cancelBaseChange A B A A M).trans (TensorProduct.lid A M)
  let right := (AlgebraTensorModule.cancelBaseChange A B A A N).trans (TensorProduct.lid A N)
  exact ⟨left.symm.trans ((LinearEquiv.baseChange B A _ _ e).trans right)⟩

lemma changeBundle {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M : Type} [AddCommGroup M] [Module R M] {r : ℕ} (h : IsVectorBundle R M r) :
    IsVectorBundle S (S ⊗[R] M) r := by
  obtain ⟨hf,hp,hr⟩ := h
  refine ⟨inferInstance,inferInstance,fun p => ?_⟩
  rw [Module.rankAtStalk_baseChange]
  exact hr _

theorem main : H1 → H2 → OMA.R_wp_bass_quillen_conjecture_R2.H1 := by
  intro localFree patch A _ _ n r hn
  constructor
  · intro P _ _ bundle
    apply patch A n r hn P bundle
    intro p
    let T := MvPolynomial (Fin n) (Localization.AtPrime p.asIdeal)
    let _ : Algebra (MvPolynomial (Fin n) A) T :=
      (MvPolynomial.map (algebraMap A (Localization.AtPrime p.asIdeal))).toAlgebra
    exact localFree (Localization.AtPrime p.asIdeal) n r hn
      (T ⊗[MvPolynomial (Fin n) A] P) (changeBundle bundle)
  · rintro M N _ _ _ _ _ _ ⟨e⟩
    exact specialize A n M N e

end OMA.R_wp_bass_quillen_conjecture_R2_H1_R1
