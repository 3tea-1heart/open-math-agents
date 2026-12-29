import OMAStatements.S_mo_261720

section
open OMA.S_mo_261720 Filter Topology

namespace W261720

/-- Descent of a fibrewise constant map, with uniqueness on the image. -/
lemma low {E F T : Type} [Nonempty T] {f : E → F} {U : Set E} {h : E → T}
    (hc : ∀ x ∈ U, ∀ y ∈ U, f x = f y → h x = h y) {P : (F → T) → Prop}
    (hP : ∀ g : F → T, (∀ x ∈ U, g (f x) = h x) → P g) :
    ∃ g, (P g ∧ ∀ x ∈ U, g (f x) = h x) ∧
      ∀ g', (∀ x ∈ U, g' (f x) = h x) → Set.EqOn g' g (f '' U) := by
  obtain ⟨g, e⟩ := (Function.factorsThrough_iff (f := fun x : U => f x) fun x : U => h x).1
    fun a b e => hc _ a.2 _ b.2 e
  have hg : ∀ x ∈ U, g (f x) = h x := fun x hx => (congrFun e ⟨x, hx⟩).symm
  refine ⟨g, ⟨hP g hg, hg⟩, ?_⟩
  rintro g' h' _ ⟨z, hz, rfl⟩
  rw [h' z hz, hg z hz]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {f : E → F} {U : Set E}

/-- Local holomorphic sections of a submersion. -/
lemma sect (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) {x₀ : E} (hx : x₀ ∈ U)
    (hs : Function.Surjective (fderiv ℂ f x₀)) :
    ∃ (s : F → E) (W : Set F), IsOpen W ∧ f x₀ ∈ W ∧ AnalyticOnNhd ℂ s W ∧
      ∀ v ∈ W, s v ∈ U ∧ f (s v) = v := by
  have := FiniteDimensional.complete ℂ E
  have := FiniteDimensional.complete ℂ F
  obtain ⟨R, hR⟩ := (fderiv ℂ f x₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have h0 : x₀ + R 0 = x₀ := by simp
  have hφ : ContDiffAt ℂ ⊤ (fun v => f (x₀ + R v)) 0 :=
    ((hf x₀ hx).comp_of_eq (analyticAt_const.add (R.analyticAt 0)) h0).contDiffAt
  have hd : HasFDerivAt (fun v => f (x₀ + R v)) (ContinuousLinearEquiv.refl ℂ F : F →L[ℂ] F) 0 := by
    have h : HasFDerivAt f (fderiv ℂ f x₀) (x₀ + R 0) := by
      simpa using (hf x₀ hx).differentiableAt.hasFDerivAt
    rw [ContinuousLinearEquiv.coe_refl, ← hR]
    exact h.comp (0 : F) (R.hasFDerivAt.const_add x₀)
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hr := (hφ.hasStrictFDerivAt' hd hn).eventually_right_inverse
  have hi := (hφ.to_localInverse hd hn).analyticAt
  have h1 := hφ.localInverse_apply_image hd hn
  simp only [h0] at hr hi h1
  have h2 : AnalyticAt ℂ (fun v => x₀ + R (hφ.localInverse hd hn v)) (f x₀) :=
    analyticAt_const.add ((R.analyticAt _).comp hi)
  have h3 : ∀ᶠ v in 𝓝 (f x₀), x₀ + R (hφ.localInverse hd hn v) ∈ U :=
    h2.continuousAt (by simpa only [h1, h0] using hU.mem_nhds hx)
  obtain ⟨W, hW, hWo, hm⟩ := eventually_nhds_iff.1 (h2.eventually_analyticAt.and (h3.and hr))
  exact ⟨_, W, hWo, hm, fun v hv => (hW v hv).1, fun v hv => (hW v hv).2⟩

/-- Descent of holomorphy along a submersion. -/
lemma desc (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) {x₀ : E} (hx : x₀ ∈ U)
    (hs : Function.Surjective (fderiv ℂ f x₀)) {h : E → ℂ} (hh : AnalyticOnNhd ℂ h U)
    {g : F → ℂ} (hg : ∀ z ∈ U, g (f z) = h z) : AnalyticAt ℂ g (f x₀) := by
  obtain ⟨s, W, hW, hm, hsa, hsW⟩ := sect hU hf hx hs
  exact ((hh _ (hsW _ hm).1).comp (hsa _ hm)).congr <| eventually_of_mem (hW.mem_nhds hm) fun v hv =>
    (hg _ (hsW v hv).1).symm.trans (congrArg g (hsW v hv).2)

end W261720

theorem OMA.solution : type_of% @OMA.S_mo_261720.main :=
  by
  refine ⟨fun U f h hU hf hn hh hc => ?_, fun n m U f hU hf hs => ⟨?_, fun p q M hM hc =>
    W261720.low hc fun N hN i j => ?_, fun r G hG v hv => ?_⟩, ?_⟩
  · have hmap : ∀ z ∈ U, map f (𝓝 z) = 𝓝 (f z) := fun z hz =>
      le_antisymm (hf z hz).continuousAt
        ((hf z hz).eventually_constant_or_nhds_le_map_nhds.resolve_left (hn z hz))
    refine ⟨isOpen_iff_mem_nhds.2 <| Set.forall_mem_image.2 fun z hz =>
      (hmap z hz).ge <| image_mem_map <| hU.mem_nhds hz, W261720.low hc fun g hg => ?_⟩
    rintro _ ⟨z₀, hz₀, rfl⟩
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · have hd : ∀ᶠ z in 𝓝[≠] z₀, deriv f z ≠ 0 := by
        refine (hf z₀ hz₀).deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
          fun h0 => hn z₀ hz₀ ?_
        have := (hf z₀ hz₀).analyticOrderAt_deriv_add_one
        rw [analyticOrderAt_eq_top.2 h0, top_add, eq_comm, analyticOrderAt_eq_top] at this
        simpa [sub_eq_zero] using this
      rw [eventually_nhdsWithin_iff, ← hmap z₀ hz₀, eventually_map]
      filter_upwards [eventually_nhdsWithin_iff.1 hd, hU.mem_nhds hz₀] with z hz hzU hne
      refine (W261720.desc hU hf hzU (fun y => ⟨y / deriv f z, ?_⟩) hh hg).differentiableAt
      rw [fderiv_eq_deriv_mul, mul_div_cancel₀ _ (hz (mt (congrArg f) hne))]
    · rw [ContinuousAt, ← hmap z₀ hz₀, tendsto_map'_iff, hg z₀ hz₀]
      exact (hh z₀ hz₀).continuousAt.tendsto.congr'
        (eventually_of_mem (hU.mem_nhds hz₀) fun z hz => (hg z hz).symm)
  · exact isOpen_iff_mem_nhds.2 <| Set.forall_mem_image.2 fun x hx =>
      ((hf x hx).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (hs x hx))).ge <|
        image_mem_map <| hU.mem_nhds hx
  · rintro _ ⟨x, hx, rfl⟩
    exact W261720.desc hU hf hx (hs x hx) (hM i j) fun z hz => by rw [hN z hz]
  · obtain ⟨x₀, hx₀, rfl⟩ := hv
    obtain ⟨s, W, hW, hm, hsa, hsW⟩ := W261720.sect hU hf hx₀ (hs x₀ hx₀)
    have hO := hf.continuousOn.isOpen_inter_preimage hU hW
    have hsf : AnalyticOnNhd ℂ (fun x => s (f x)) (U ∩ f ⁻¹' W) := fun x hx =>
      (hsa _ hx.2).comp (hf x hx.1)
    have hu : ∀ x ∈ U ∩ f ⁻¹' W, s (f x) ∈ U ∧ f (s (f x)) = f x := fun x hx => hsW _ hx.2
    refine ⟨W, hW, hm, fun v hv => ⟨s v, hsW v hv⟩, fun x => G x (s (f x)), fun x => G (s (f x)) x,
      hG.holomorphic n _ _ _ hO analyticOnNhd_id hsf fun x hx => ⟨hx.1, (hu x hx).1, (hu x hx).2.symm⟩,
      hG.holomorphic n _ _ _ hO hsf analyticOnNhd_id fun x hx => ⟨(hu x hx).1, hx.1, (hu x hx).2⟩,
      fun x hx => ?_, fun x hx y hy hxy => ?_, fun W' hWW hW' σ hσ hσc => ?_⟩
    · obtain ⟨h1, h2⟩ := hu x hx
      exact ⟨by rw [hG.cocycle x hx.1 _ h1 x hx.1 h2.symm h2, hG.unit x hx.1],
        by rw [hG.cocycle _ h1 x hx.1 _ h1 h2 h2.symm, hG.unit _ h1]⟩
    · obtain ⟨h1, h2⟩ := hu x hx
      simp only [← hxy, hG.cocycle x hx.1 _ h1 y hy.1 h2.symm (h2.trans hxy)]
    · have hm' : ∀ v ∈ W', s v ∈ U ∩ f ⁻¹' W' := fun v hv =>
        ⟨(hsW v (hWW hv)).1, by rwa [Set.mem_preimage, (hsW v (hWW hv)).2]⟩
      refine ⟨fun v => σ (s v), ⟨fun i j v hv => (hσ i j _ (hm' v hv)).comp (hsa v (hWW hv)),
        fun x hx => hσc x hx _ (hm' _ hx.2) (hu x ⟨hx.1, hWW hx.2⟩).2.symm⟩, fun c hc v hv => ?_⟩
      obtain ⟨h1, h2⟩ := hsW v (hWW hv)
      simpa only [h2, hG.unit _ h1, Matrix.one_mul] using (hc _ (hm' v hv)).symm
  · rintro ⟨N, f, g, h⟩
    let A : Matrix (Fin (N + 1)) (Fin N) ℂ := fun j i => f i (j : ℕ)
    let B : Matrix (Fin N) (Fin (N + 1)) ℂ := fun i k => g i (k : ℕ)
    have e : Matrix.vandermonde (fun j : Fin (N + 1) => Complex.exp (j : ℕ)) = A * B := by
      ext j k
      rw [Matrix.vandermonde_apply, Matrix.mul_apply, ← h, ← Complex.exp_nat_mul, mul_comm]
    have hd : (A * B).det ≠ 0 := by
      rw [← e, Matrix.det_vandermonde_ne_zero_iff]
      exact fun i j hij => by simpa [Complex.norm_exp, Fin.val_inj] using congrArg norm hij
    have := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
    rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at this
    omega

end
