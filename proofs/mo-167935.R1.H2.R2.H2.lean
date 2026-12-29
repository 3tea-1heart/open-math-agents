import OMAReductions.R_mo_167935_R1_H2_R2

-- Step mo-167935.R1.H2.R2.H2: hypothesis H2 of reduction mo-167935.R1.H2.R2
-- Credit: @benfavre

open OMA.S_mo_167935 Set Filter Topology Manifold
open scoped ContDiff Manifold

section Helpers

private lemma finrank_ambient (n : ℕ) : Module.finrank ℝ (Ambient n) = 4 * n + 4 := by
  unfold Ambient
  rw [Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, smul_eq_mul]
  omega

private lemma finrank_euclid (m : ℕ) : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by
  simp

private lemma isOpen_isUnit_clm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] : IsOpen {T : X →L[ℝ] X | IsUnit T} :=
  Units.isOpen

end Helpers

theorem OMA.solution : OMA.R_mo_167935_R1_H2_R2.H2 := by
  intro n L _ _ _ _ _ F hF hF_inj
  let E := EuclideanSpace ℝ (Fin n)
  let F0 := EuclideanSpace ℝ (Fin (3 * n + 4))
  let A := Ambient n
  suffices hcomp : Manifold.IsImmersionOfComplement F0 (𝓡 n) 𝓘(ℝ, A) ∞ F from hcomp.isImmersion
  intro x
  let φ : OpenPartialHomeomorph L E := chartAt E x
  have hφ_mem : φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ L := IsManifold.chart_mem_maximalAtlas x
  have hx_src : x ∈ φ.source := mem_chart_source E x
  let u0 : E := φ x
  have hu0_tgt : u0 ∈ φ.target := φ.map_source hx_src
  let g : E → A := F ∘ φ.symm
  have hg_contOn : ContDiffOn ℝ ∞ g φ.target := by
    have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ, A) ∞ F φ.source := hF.contMDiffOn
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ.symm φ.target :=
      contMDiffOn_symm_of_mem_maximalAtlas hφ_mem
    have hcomp_m : ContMDiffOn (𝓡 n) 𝓘(ℝ, A) ∞ g φ.target :=
      h1.comp h2 φ.mapsTo_symm
    exact contMDiffOn_iff_contDiffOn.mp hcomp_m
  have hg_contAt : ∀ u ∈ φ.target, ContDiffAt ℝ ∞ g u := fun u hu =>
    hg_contOn.contDiffAt (φ.open_target.mem_nhds hu)
  have hmf_eq : (mfderiv (𝓡 n) 𝓘(ℝ, A) F x : E →L[ℝ] A) = fderiv ℝ g u0 := by
    have hdiff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, A) F x :=
      hF.mdifferentiableAt (by simp)
    have h1 : (mfderiv (𝓡 n) 𝓘(ℝ, A) F x : E →L[ℝ] A) =
        fderivWithin ℝ (writtenInExtChartAt (𝓡 n) 𝓘(ℝ, A) x F) (Set.range (𝓡 n)) (extChartAt (𝓡 n) x x) := by
      simp [mfderiv, hdiff]
      rfl
    rw [h1]
    have hwr : writtenInExtChartAt (𝓡 n) 𝓘(ℝ, A) x F = g := rfl
    rw [hwr, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    rfl
  let d : E →L[ℝ] A := fderiv ℝ g u0
  have hd_inj : Function.Injective d := by
    have := hF_inj x
    rwa [hmf_eq] at this
  let W : Submodule ℝ A := LinearMap.range d.toLinearMap
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  have hfinW : Module.finrank ℝ W = n := by
    have heq := LinearMap.finrank_range_of_inj hd_inj
    rw [heq, finrank_euclid]
  have hfinW' : Module.finrank ℝ W' = Module.finrank ℝ F0 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hWW'
    dsimp only [A, F0] at hsum ⊢
    rw [hfinW, finrank_ambient] at hsum
    rw [finrank_euclid]
    omega
  let eW' : F0 ≃ₗ[ℝ] W' := LinearEquiv.ofFinrankEq F0 W' hfinW'.symm
  let iW'lin : F0 →ₗ[ℝ] A := W'.subtype.comp eW'.toLinearMap
  let iW' : F0 →L[ℝ] A := LinearMap.toContinuousLinearMap iW'lin
  have hiW'_inj : Function.Injective iW' :=
    Subtype.val_injective.comp eW'.injective
  have hiW'_mem : ∀ v : F0, iW' v ∈ W' := fun v => (eW' v).2
  let e_lin : (E × F0) →ₗ[ℝ] A :=
    { toFun := fun p => d p.1 + iW' p.2
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add] }
  have he_inj : Function.Injective e_lin := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    have hdu : d u ∈ W := ⟨u, rfl⟩
    have hiv : iW' v ∈ W' := hiW'_mem v
    have hneg : d u = -(iW' v) := eq_neg_of_add_eq_zero_left huv
    have hduW' : d u ∈ W' := by rw [hneg]; exact W'.neg_mem hiv
    have hdu0 : d u = 0 := (Submodule.disjoint_def.mp hWW'.disjoint) (d u) hdu hduW'
    have hiv0 : iW' v = 0 := by rw [hdu0] at hneg; exact neg_eq_zero.mp hneg.symm
    have hu0 : u = 0 := hd_inj (by rwa [map_zero])
    have hv0 : v = 0 := hiW'_inj (by rwa [map_zero])
    exact Prod.ext hu0 hv0
  have he_surj : Function.Surjective e_lin := by
    intro y
    have htop : y ∈ W ⊔ W' := by rw [hWW'.sup_eq_top]; trivial
    obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.mp htop
    obtain ⟨u, rfl⟩ := hw
    refine ⟨(u, eW'.symm ⟨w', hw'⟩), ?_⟩
    change d u + (eW' (eW'.symm ⟨w', hw'⟩) : A) = d u + w'
    simp
  let e : (E × F0) ≃L[ℝ] A :=
    (LinearEquiv.ofBijective e_lin ⟨he_inj, he_surj⟩).toContinuousLinearEquiv
  let G : E × F0 → A := fun p => g p.1 + iW' p.2
  have hG_contOn : ContDiffOn ℝ ∞ G (φ.target ×ˢ Set.univ) :=
    (hg_contOn.comp contDiffOn_fst (fun _ hp => hp.1)).add
      (iW'.contDiff.contDiffOn.comp contDiffOn_snd (fun _ _ => Set.mem_univ _))
  have hG_contAt : ∀ p ∈ φ.target ×ˢ (Set.univ : Set F0), ContDiffAt ℝ ∞ G p := fun p hp =>
    hG_contOn.contDiffAt ((φ.open_target.prod isOpen_univ).mem_nhds hp)
  have hp0_mem : (u0, (0 : F0)) ∈ φ.target ×ˢ (Set.univ : Set F0) := ⟨hu0_tgt, trivial⟩
  have hG_fderiv : ∀ p ∈ φ.target ×ˢ (Set.univ : Set F0),
      HasFDerivAt G ((fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ E F0) +
        iW'.comp (ContinuousLinearMap.snd ℝ E F0)) p := by
    intro p hp
    have h1 : HasFDerivAt g (fderiv ℝ g p.1) p.1 :=
      ((hg_contAt p.1 hp.1).differentiableAt (by simp)).hasFDerivAt
    have h1' : HasFDerivAt (fun q : E × F0 => g q.1)
        ((fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ E F0)) p :=
      h1.comp p (hasFDerivAt_fst)
    have h2' : HasFDerivAt (fun q : E × F0 => iW' q.2)
        (iW'.comp (ContinuousLinearMap.snd ℝ E F0)) p :=
      iW'.hasFDerivAt.comp p (hasFDerivAt_snd)
    exact h1'.add h2'
  have hG_fderiv0 : HasFDerivAt G (e : (E × F0) →L[ℝ] A) (u0, 0) := by
    have h := hG_fderiv (u0, 0) hp0_mem
    have heq : (fderiv ℝ g u0).comp (ContinuousLinearMap.fst ℝ E F0) +
        iW'.comp (ContinuousLinearMap.snd ℝ E F0) = (e : (E × F0) →L[ℝ] A) :=
      ContinuousLinearMap.ext fun _ => rfl
    rwa [heq] at h
  have hG0_contAt : ContDiffAt ℝ ∞ G (u0, 0) := hG_contAt (u0, 0) hp0_mem
  have hne0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let Hloc : OpenPartialHomeomorph (E × F0) A := hG0_contAt.toOpenPartialHomeomorph G hG_fderiv0 hne0
  have hp0_Hsrc : (u0, (0 : F0)) ∈ Hloc.source := hG0_contAt.mem_toOpenPartialHomeomorph_source hG_fderiv0 hne0
  have hH_coe : ∀ p, Hloc p = G p := fun _ => rfl
  let Φ : E × F0 → ((E × F0) →L[ℝ] (E × F0)) := fun p =>
    (e.symm : A →L[ℝ] E × F0).comp (fderiv ℝ G p)
  have hΦ_cont : ContinuousAt Φ (u0, 0) := by
    have hfd_cont : ContinuousAt (fderiv ℝ G) (u0, 0) :=
      hG0_contAt.continuousAt_fderiv (by simp)
    exact (ContinuousLinearMap.compL ℝ (E × F0) A (E × F0) (e.symm : A →L[ℝ] E × F0)).continuous.continuousAt.comp hfd_cont
  have hΦ0 : IsUnit (Φ (u0, 0)) := by
    have h1 : fderiv ℝ G (u0, 0) = (e : (E × F0) →L[ℝ] A) := hG_fderiv0.fderiv
    have h2 : Φ (u0, 0) = 1 := by
      dsimp [Φ]
      rw [h1]
      exact ContinuousLinearMap.ext fun p => by simp
    rw [h2]
    exact isUnit_one
  have hunit_nhds : {p : E × F0 | IsUnit (Φ p)} ∈ 𝓝 (u0, (0 : F0)) :=
    hΦ_cont.preimage_mem_nhds (isOpen_isUnit_clm.mem_nhds hΦ0)
  have hO_nhds : {p : E × F0 | IsUnit (Φ p)} ∩ Hloc.source ∩ (φ.target ×ˢ Set.univ) ∈ 𝓝 (u0, (0 : F0)) :=
    Filter.inter_mem (Filter.inter_mem hunit_nhds (Hloc.open_source.mem_nhds hp0_Hsrc))
      ((φ.open_target.prod isOpen_univ).mem_nhds hp0_mem)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hO_nhds
  obtain ⟨U₀, hU₀, V₀, hV₀, hUV_sub⟩ := hO_nhds
  let U : Set E := interior U₀
  let V : Set F0 := interior V₀
  have hU_open : IsOpen U := isOpen_interior
  have hV_open : IsOpen V := isOpen_interior
  have hu0_U : u0 ∈ U := mem_interior_iff_mem_nhds.mpr hU₀
  have h0_V : (0 : F0) ∈ V := mem_interior_iff_mem_nhds.mpr hV₀
  have hUV_mem : ∀ p ∈ U ×ˢ V, IsUnit (Φ p) ∧ p ∈ Hloc.source ∧ p ∈ φ.target ×ˢ (Set.univ : Set F0) := by
    intro p hp
    have h := hUV_sub ⟨interior_subset hp.1, interior_subset hp.2⟩
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hU_sub_tgt : U ⊆ φ.target := fun u hu => (hUV_mem (u, 0) ⟨hu, h0_V⟩).2.2.1
  let domChart : OpenPartialHomeomorph L E := φ.trans (OpenPartialHomeomorph.ofSet U hU_open)
  have hx_dom : x ∈ domChart.source := ⟨hx_src, hu0_U⟩
  have hdom_tgt : domChart.target = U := by
    ext u
    simp only [domChart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
      Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h => h.1, fun hu => ⟨hu, hU_sub_tgt hu⟩⟩
  have hdom_atlas : domChart ∈ IsManifold.maximalAtlas (𝓡 n) ∞ L := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    constructor
    · exact (contMDiffOn_of_mem_maximalAtlas hφ_mem).mono (fun y hy => hy.1)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hφ_mem).mono (by rw [hdom_tgt]; exact hU_sub_tgt)
  let H_uv : OpenPartialHomeomorph (E × F0) A := Hloc.restr (U ×ˢ V)
  have hH_uv_src : H_uv.source = U ×ˢ V := by
    ext p
    simp only [H_uv, OpenPartialHomeomorph.restr_source, (hU_open.prod hV_open).interior_eq,
      Set.mem_inter_iff]
    exact ⟨fun h => h.2, fun hp => ⟨(hUV_mem p hp).2.1, hp⟩⟩
  let codChart : OpenPartialHomeomorph A A := H_uv.symm.trans e.toHomeomorph.toOpenPartialHomeomorph
  have hfx_cod : F x ∈ codChart.source := by
    have hFx_eq : F x = Hloc (u0, 0) := by
      change F x = F (φ.symm (φ x)) + iW' 0
      rw [φ.left_inv hx_src, map_zero, add_zero]
    have hFx_mem : F x ∈ H_uv.target := by
      rw [hFx_eq]
      exact H_uv.map_source (by rw [hH_uv_src]; exact ⟨hu0_U, h0_V⟩)
    exact ⟨hFx_mem, trivial⟩
  have hcod_src : codChart.source = H_uv.target := by
    ext y
    simp [codChart]
  have hcod_tgt : codChart.target = e '' (U ×ˢ V) := by
    ext z
    simp only [codChart, OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, Set.mem_inter_iff, Set.mem_univ,
      Set.mem_preimage, OpenPartialHomeomorph.symm_target, hH_uv_src, Set.mem_image]
    constructor
    · intro hz
      exact ⟨e.symm z, hz.2, e.apply_symm_apply z⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨trivial, by simpa using hp⟩
  have hcod_atlas : codChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, A) ∞ A := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn, contMDiffOn_iff_contDiffOn,
      contMDiffOn_iff_contDiffOn]
    constructor
    · have hsymm_cont : ContDiffOn ℝ ∞ Hloc.symm H_uv.target := by
        intro y hy
        have hy_Htgt : y ∈ Hloc.target := hy.1
        have hp_uv : Hloc.symm y ∈ U ×ˢ V := by
          have := H_uv.map_target hy
          rwa [hH_uv_src] at this
        have hp_info := hUV_mem (Hloc.symm y) hp_uv
        obtain ⟨u_clm, hu_clm⟩ := hp_info.1
        let ep_end : (E × F0) ≃L[ℝ] (E × F0) := ContinuousLinearEquiv.ofUnit u_clm
        let ep : (E × F0) ≃L[ℝ] A := ep_end.trans e
        have hep_eq : (ep : (E × F0) →L[ℝ] A) = fderiv ℝ G (Hloc.symm y) := by
          apply ContinuousLinearMap.ext
          intro q
          change e (u_clm.val q) = fderiv ℝ G (Hloc.symm y) q
          rw [hu_clm]
          simp [Φ]
        have hG_fd : HasFDerivAt (Hloc : E × F0 → A) (ep : (E × F0) →L[ℝ] A) (Hloc.symm y) := by
          rw [hep_eq]
          exact ((hG_contAt (Hloc.symm y) hp_info.2.2).differentiableAt (by simp)).hasFDerivAt
        have hG_cd : ContDiffAt ℝ ∞ (Hloc : E × F0 → A) (Hloc.symm y) :=
          hG_contAt (Hloc.symm y) hp_info.2.2
        exact (Hloc.contDiffAt_symm hy_Htgt hG_fd hG_cd).contDiffWithinAt
      rw [hcod_src]
      exact e.contDiff.contDiffOn.comp hsymm_cont (fun _ _ => Set.mem_univ _)
    · rw [hcod_tgt]
      have hsymm_eq : EqOn codChart.symm (G ∘ e.symm) (e '' (U ×ˢ V)) := by
        intro z _
        rfl
      refine ContDiffOn.congr ?_ hsymm_eq
      refine hG_contOn.comp e.symm.contDiff.contDiffOn ?_
      rintro z ⟨p, hp, rfl⟩
      rw [e.symm_apply_apply]
      exact (hUV_mem p hp).2.2
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (hF.continuous.continuousAt) e domChart codChart hx_dom hfx_cod hdom_atlas hcod_atlas ?_
  intro u hu
  have hu_U : u ∈ U := by
    have hu' : u ∈ domChart.target := by
      simpa [OpenPartialHomeomorph.extend] using hu
    rwa [hdom_tgt] at hu'
  have hp_uv : (u, (0 : F0)) ∈ U ×ˢ V := ⟨hu_U, h0_V⟩
  have hp_Hsrc : (u, (0 : F0)) ∈ Hloc.source := (hUV_mem (u, 0) hp_uv).2.1
  change e (Hloc.symm (F (φ.symm u))) = e (u, 0)
  have hFu : F (φ.symm u) = Hloc (u, 0) := by
    change F (φ.symm u) = F (φ.symm u) + iW' 0
    rw [map_zero, add_zero]
  rw [hFu, Hloc.left_inv hp_Hsrc]
