import OMAStatements.S_mo_324760

open MeasureTheory Set OMA.S_mo_324760 in
theorem OMA.solution : type_of% @OMA.S_mo_324760.main := by
  intro M ι κ _ _ _ _ _ _ φ ψ ρ η V hφ hcov hψ hρ hVs hVm hVd hVc
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  let K := hfin.toFinset
  have h0 : ∀ k ∉ K, ∀ p, ρ k p = 0 := fun k hk p => by_contra fun h =>
    hk (hfin.mem_toFinset.2 ⟨p, h⟩)
  have h1 : ∀ p, ∑ k ∈ K, ρ k p = 1 := fun p => by
    rw [← ρ.sum_eq_one (mem_univ p), finsum_eq_sum_of_support_subset]
    exact fun k hk => by_contra fun h => hk (h0 k h p)
  rw [partitionIntegral, finsum_eq_sum_of_support_subset _ (s := K) fun k hk =>
    by_contra fun h => hk (by simp [weightedChartIntegral, h0 k h])]
  simp only [chartIntegral, weightedChartIntegral, ← Finset.mul_sum]
  choose T hT hTm hTV using fun m => (hVm m).exists_measurable_subset_ae_eq
  let F := fun (c : OpenPartialHomeomorph M ℂ) k z => (ρ k (c.symm z) : ℂ) * η.coeff c z
  have key : ∀ k, (∀ m, IntegrableOn (F (φ m) k) (φ m '' V m)) ∧
      HasSum (fun m => ∫ z in φ m '' V m, F (φ m) k z) (∫ w in (ψ k).target, F (ψ k) k w) := by
    intro k
    let t m := (φ m).symm.trans (ψ k)
    have hd : ∀ m, ∀ z ∈ (t m).source, DifferentiableAt ℂ (t m) z := fun m z hz =>
      (((contMDiffAt_of_mem_maximalAtlas (hψ k) hz.2).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas (hφ m) hz.1)).mdifferentiableAt
          (by simp)).differentiableAt
    have hn : ∀ m N, volume N = 0 → volume (t m '' (N ∩ (t m).source)) = 0 := fun m N hN =>
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun z hz => ((hd m z hz.2).restrictScalars ℝ).differentiableWithinAt)
        (measure_mono_null inter_subset_left hN)
    have hs m := (hTm m).inter (t m).open_source.measurableSet
    have hf m z (hz : z ∈ T m ∩ (t m).source) :=
      ((hd m z hz.2).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
        (s := T m ∩ (t m).source)
    have hi m := (t m).injOn.mono (inter_subset_right (s := T m))
    have hsub : ∀ m, t m '' (T m ∩ (t m).source) ⊆ (ψ k).target := fun m =>
      image_subset_iff.2 fun z hz => (ψ k).map_source hz.2.2
    have hG : IntegrableOn (F (ψ k) k) (ψ k).target := by
      have hC : IsCompact (ψ k '' tsupport (ρ k)) :=
        (isClosed_tsupport _).isCompact.image_of_continuousOn ((ψ k).continuousOn.mono (hρ k))
      have hc : ContinuousOn (F (ψ k) k) (ψ k).target :=
        (Complex.continuous_ofReal.comp_continuousOn
          ((ρ k).2.continuous.comp_continuousOn (ψ k).continuousOn_symm)).mul
          (η.contDiffOn _ (hψ k)).continuousOn
      refine ((hc.mono (image_subset_iff.2 fun p hp => (ψ k).map_source
        (hρ k hp))).integrableOn_compact hC).of_forall_sdiff_eq_zero
          (ψ k).open_target.measurableSet fun w hw => ?_
      have : ρ k ((ψ k).symm w) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hw.2 ⟨_, h, (ψ k).right_inv hw.1⟩
      simp [F, this]
    have hz : ∀ m, ∀ z ∈ T m ∩ (t m).source,
        |((ContinuousLinearMap.toSpanSingleton ℂ (deriv (t m) z)).restrictScalars ℝ).det| •
          F (ψ k) k (t m z) = F (φ m) k z := fun m z hz => by
      have htr := η.transform _ (hφ m) _ (hψ k) z hz.2
      simp [F, t, htr, (ψ k).left_inv (x := (φ m).symm z) hz.2.2, ContinuousLinearMap.det,
        LinearMap.det_restrictScalars, Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]
      ring
    have h0' : ∀ m, ∀ z ∈ T m \ (T m ∩ (t m).source), F (φ m) k z = 0 := fun m z hz => by
      obtain ⟨p, hp, rfl⟩ := hT m hz.1
      have hp' := hVs m hp
      have : ρ k ((φ m).symm (φ m p)) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hz.2 ⟨hz.1, (φ m).map_source hp', hρ k h⟩
      simp [F, this]
    refine ⟨fun m => ((((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hs m)
      (hf m) (hi m) _).1 (hG.mono_set (hsub m))).congr_fun (hz m) (hs m)).of_forall_sdiff_eq_zero
      (hTm m) (h0' m)).congr_set_ae (hTV m).symm, ?_⟩
    have hc : (⋃ m, t m '' (T m ∩ (t m).source)) =ᵐ[volume] (ψ k).target := by
      refine (iUnion_subset hsub).eventuallyLE.antisymm (ae_le_set.2 <| measure_mono_null ?_ <|
        measure_iUnion_null fun r => hn r _ <| measure_union_null (hVc r) (ae_eq_set.1 (hTV r)).2)
      rw [← (ψ k).image_source_eq_target]
      rintro _ ⟨⟨p, hp, rfl⟩, hw⟩
      have key : ∀ r, p ∈ (φ r).source → ∀ S, φ r p ∈ S → ψ k p ∈ t r '' (S ∩ (t r).source) :=
        fun r hr S h => ⟨φ r p, ⟨h, (φ r).map_source hr, by simpa [hr] using hp⟩, by simp [t, hr]⟩
      by_cases h : p ∈ ⋃ n, V n
      · obtain ⟨r, hr⟩ := mem_iUnion.1 h
        have hr' := hVs r hr
        exact mem_iUnion.2 ⟨r, key r hr' _ <| .inr ⟨mem_image_of_mem _ hr, fun h =>
          hw <| mem_iUnion.2 ⟨r, key r hr' _ h⟩⟩⟩
      · obtain ⟨r, hr⟩ := mem_iUnion.1 (hcov.ge (mem_univ p))
        exact mem_iUnion.2 ⟨r, key r hr _ <| .inl <| mem_image_of_mem _ ⟨hr, h⟩⟩
    have := hasSum_integral_iUnion_ae
      (fun m => (measurable_image_of_fderivWithin (hs m) (hf m) (hi m)).nullMeasurableSet)
      (fun m n hmn => measure_mono_null ?_ (hn m _ (hVd hmn))) (hG.mono_set (iUnion_subset hsub))
    · rw [setIntegral_congr_set hc] at this
      refine this.congr_fun fun m => ?_
      rw [integral_image_eq_integral_abs_det_fderiv_smul volume (hs m) (hf m) (hi m),
        setIntegral_congr_fun (hs m) (hz m),
        ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hTm m) inter_subset_left (h0' m),
        setIntegral_congr_set (hTV m)]
    · rintro _ ⟨⟨z, hz, rfl⟩, w, hw, h⟩
      obtain ⟨p, hp, rfl⟩ := hT m hz.1
      obtain ⟨q, hq, rfl⟩ := hT n hw.1
      have := (ψ k).injOn hw.2.2 hz.2.2 h
      simp [hVs n hq, hVs m hp] at this
      exact ⟨_, ⟨⟨p, ⟨hp, this ▸ hq⟩, rfl⟩, hz.2⟩, rfl⟩
  refine HasSum.mul_left _ ((hasSum_sum fun k _ => (key k).2).congr_fun fun m => ?_)
  rw [← integral_finsetSum _ fun k _ => (key k).1 m]
  simp [F, ← Finset.sum_mul, ← Complex.ofReal_sum, h1]
