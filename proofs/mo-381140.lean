import OMAStatements.S_mo_381140

open CategoryTheory Limits OMA.S_mo_381140 in
theorem OMA.solution : type_of% @OMA.S_mo_381140.main :=
by
  intro G _ _ V _ _ _ _ _ _ _ ρ
  suffices H : _ by
    refine ⟨⟨fun _ => rfl, fun x => ?_, fun g h x => ?_⟩, H,
      fun hd => (H (cellComplex1D ρ) (fun i hi => ?_) ?_).1⟩
    · cases x <;> simp [repSphereHomeo]
    · cases x <;> simp [repSphereHomeo]
    · rw [← HomologicalComplex.exactAt_iff_isZero_homology]
      by_cases h0 : i = 0
      · subst h0
        rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp),
          ShortComplex.exact_iff_epi _ rfl]
        exact (Rep.epi_iff_surjective _).2 fun n : ℤ => ⟨(n, (0 : ℤ)), add_zero n⟩
      · have : i ≠ -1 := by simpa [hd] using hi
        exact ShortComplex.exact_of_isZero_X₂ _ (by simp [cellComplex1D, this, h0, isZero_zero])
    · rw [hd]
      let f : orientationRep ρ ⟶ cell1Rep ρ := Rep.ofHom ⟨LinearMap.prod .id (-.id), fun g =>
        LinearMap.ext fun n : ℤ => by
          rcases Int.units_eq_one_or (orientationChar ρ g) with h | h <;>
            simp [h]⟩
      have : Mono f := (Rep.mono_iff_injective _).2 fun a b h => congr_arg Prod.fst h
      have w : f ≫ cellDiff1D ρ = 0 := by ext; rfl
      have : Epi (kernel.lift _ f w) := (Rep.epi_iff_surjective _).2 fun x =>
        ⟨((kernel.ι (cellDiff1D ρ)).hom x).1, (Rep.mono_iff_injective (kernel.ι _)).1 inferInstance
          (congr($(kernel.lift_ι _ f w).hom _).trans (Prod.ext rfl (neg_eq_of_add_eq_zero_right
            congr($(kernel.condition (cellDiff1D ρ)).hom x))))⟩
      have := isIso_of_mono_of_epi (kernel.lift _ f w)
      exact ⟨(cellComplex1D ρ).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
        (ShortComplex.LeftHomologyData.ofHasKernel
          ((cellComplex1D ρ).sc' (-2) (-1) 0) rfl).homologyIso ≪≫
        (asIso (kernel.lift _ f w)).symm⟩
  intro C hzero ⟨eH⟩
  set n : ℤ := -(Module.finrank ℝ V : ℤ)
  have : C.IsGE n := (C.isGE_iff n).2 fun i hi => (C.exactAt_iff_isZero_homology i).2 (hzero i hi.ne)
  have : C.IsLE n := (C.isLE_iff n).2 fun i hi => (C.exactAt_iff_isZero_homology i).2 (hzero i hi.ne')
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Q.obj C) n
  have e' := e ≪≫ (DerivedCategory.singleFunctor (Rep.{0} ℤ G) n).mapIso
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso (Rep.{0} ℤ G) n).app Y).symm ≪≫
    (DerivedCategory.homologyFunctor (Rep.{0} ℤ G) n).mapIso e.symm ≪≫
    (DerivedCategory.homologyFunctorFactors (Rep.{0} ℤ G) n).app C ≪≫ eH)
  exact ⟨⟨e'⟩, fun M ⟨eM⟩ =>
    ⟨(DerivedCategory.singleFunctor (Rep.{0} ℤ G) n).preimageIso (eM ≪≫ e')⟩⟩
