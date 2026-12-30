import OMAReductions.R_zariski_cancellation_affine_three_space_R1

-- Reduction zariski-cancellation-affine-three-space.R1.H1.R2 of step zariski-cancellation-affine-three-space.R1.H1
-- Credit: @Inous2018

namespace OMA.R_zariski_cancellation_affine_three_space_R1_H1_R2

private lemma mv2_equiv_fin4_of_slice {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B]
    (eAB : A ≃ₐ[ℂ] Polynomial B)
    (eA4 : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :
    Nonempty (MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) := by
  let e1 : MvPolynomial (Fin 2) B ≃ₐ[B] Polynomial (MvPolynomial (Fin 1) B) :=
    MvPolynomial.finSuccEquiv B 1
  let e2 : MvPolynomial (Fin 1) B ≃ₐ[B] Polynomial B :=
    (MvPolynomial.finSuccEquiv B 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv B (Fin 0)))
  let e3 : Polynomial (MvPolynomial (Fin 1) B) ≃ₐ[B] Polynomial (Polynomial B) :=
    Polynomial.mapAlgEquiv e2
  let eMvPoly2 : MvPolynomial (Fin 2) B ≃ₐ[ℂ] Polynomial (Polynomial B) :=
    (e1.trans e3).restrictScalars ℂ
  exact ⟨(eMvPoly2.trans (Polynomial.mapAlgEquiv eAB.symm)).trans eA4⟩

private lemma isDomain_of_mv2_equiv {B : Type} [CommRing B] [Algebra ℂ B]
    (eMv : MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :
    IsDomain B :=
  Function.Injective.isDomain (eMv.toRingHom.comp MvPolynomial.C)
    (eMv.injective.comp (MvPolynomial.C_injective (Fin 2) B))

private lemma constant_units_of_mv2_equiv {B : Type} [CommRing B] [Algebra ℂ B]
    (eMv : MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ)
    (u : B) (hu : IsUnit u) : ∃ c : ℂ, algebraMap ℂ B c = u := by
  have huMv : IsUnit (eMv (MvPolynomial.C u)) := (hu.map MvPolynomial.C).map eMv.toRingHom
  obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp huMv
  refine ⟨c, ?_⟩
  have hEq : eMv (MvPolynomial.C u) = eMv (MvPolynomial.C (algebraMap ℂ B c)) := by
    have hAlg : MvPolynomial.C (algebraMap ℂ B c) =
        algebraMap ℂ (MvPolynomial (Fin 2) B) c := rfl
    rw [hAlg, eMv.commutes]
    simpa [MvPolynomial.algebraMap_eq] using hc
  exact MvPolynomial.C_injective (Fin 2) B (eMv.injective hEq.symm)

private lemma a_equiv_fin3_of_b_equiv_fin2 {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B]
    (eAB : A ≃ₐ[ℂ] Polynomial B)
    (eB2 : B ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) :=
  ⟨eAB.trans ((Polynomial.mapAlgEquiv eB2).trans (MvPolynomial.finSuccEquiv ℂ 2).symm)⟩

def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (s : A),
    (∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) →
    D s = 1 →
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B),
      Nonempty (A ≃ₐ[ℂ] Polynomial B)

def H2 : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsDomain B],
    Nonempty (MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
    Algebra.Smooth ℂ B ∧ UniqueFactorizationMonoid B ∧ Algebra.trdeg ℂ B = 2

def H3 : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsDomain B] [Algebra.Smooth ℂ B]
    [UniqueFactorizationMonoid B],
    (∀ u : B, IsUnit u → ∃ c : ℂ, algebraMap ℂ B c = u) →
    Algebra.trdeg ℂ B = 2 →
    Nonempty (MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
    Nonempty (B ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)

theorem main : H1 → H2 → H3 → OMA.R_zariski_cancellation_affine_three_space_R1.H1 := by
  intro h1 h2 h3 A _ _ ⟨eA4⟩ ⟨D, s, hnil, hs⟩
  obtain ⟨B, hCR, hAlg, ⟨eAB⟩⟩ := h1 A D s hnil hs
  let : CommRing B := hCR
  let : Algebra ℂ B := hAlg
  obtain ⟨eMv⟩ := mv2_equiv_fin4_of_slice eAB eA4
  have hDom : IsDomain B := isDomain_of_mv2_equiv eMv
  obtain ⟨hSmooth, hUFD, hTrdeg⟩ := @h2 B hCR hAlg hDom ⟨eMv⟩
  have hUnits : ∀ u : B, IsUnit u → ∃ c : ℂ, algebraMap ℂ B c = u :=
    constant_units_of_mv2_equiv eMv
  obtain ⟨eB2⟩ := @h3 B hCR hAlg hDom hSmooth hUFD hUnits hTrdeg ⟨eMv⟩
  exact a_equiv_fin3_of_b_equiv_fin2 eAB eB2

end OMA.R_zariski_cancellation_affine_three_space_R1_H1_R2
