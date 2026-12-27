import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1

-- Step mo-500472.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @chrisneeley

open Polynomial

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro F E _ _ _ hGal hSolv a v d hv hd
  have : IsGalois F E := hGal
  have : Group.IsSolvable (E ≃ₐ[F] E) := hSolv
  have hint : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  refine ⟨minpoly F a, minpoly.natDegree_pos hint, Algebra.IsSeparable.isSeparable F a, ?_,
    minpoly.dvd F a hv, ?_⟩
  · have hsplits : ((minpoly F a).map (algebraMap F E)).Splits := hGal.to_normal.splits a
    let φ : (minpoly F a).SplittingField →ₐ[F] E :=
      Polynomial.SplittingField.lift (minpoly F a) hsplits
    let e : (minpoly F a).SplittingField ≃ₐ[F] φ.fieldRange :=
      AlgEquiv.ofInjectiveField φ
    have : Normal F φ.fieldRange := Normal.of_algEquiv e
    let ψ : (E ≃ₐ[F] E) →* (minpoly F a).Gal :=
      (AlgEquiv.autCongr e.symm).toMonoidHom.comp (AlgEquiv.restrictNormalHom φ.fieldRange)
    have hsurj : Function.Surjective ψ :=
      (AlgEquiv.autCongr e.symm).surjective.comp
        (AlgEquiv.restrictNormalHom_surjective (K₁ := φ.fieldRange) E)
    exact Group.isSolvable_of_surjective hsurj
  · exact (minpoly.irreducible hint).coprime_iff_not_dvd.mpr fun hdvd => by
      obtain ⟨q, rfl⟩ := hdvd
      exact hd (by simp [minpoly.aeval F a])
