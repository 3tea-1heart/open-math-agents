import OMAStatements.S_mo_450033_c2

open scoped Manifold ContDiff Topology NNReal
open OMA.S_mo_450033_c2

namespace OMA.P_mo_450033_c2

universe u v

/-- A smooth diffeomorphism of a normed space, close to the identity, supported in a compact subset
of `U`, equal to the identity on an open half space with `c` in its boundary, but not near `c`. -/
lemma exists_flat (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (c : E) (U : Set E) (hU : U ∈ 𝓝 c) :
    ∃ (ψ : E ≃ₜ E) (K : Set E), ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ x, x ∉ K → ψ x = x) ∧
      (∀ n : ℕ, iteratedFDeriv ℝ n ψ c = iteratedFDeriv ℝ n id c) ∧
      ¬ ∀ᶠ x in 𝓝 c, ψ x = x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  obtain ⟨l, hl⟩ : ∃ l : StrongDual ℝ E, l w = 1 := SeparatingDual.exists_eq_one hw
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  let b : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  let h0 : E → E := fun x => (b x * expNegInvGlue (l (x - c))) • w
  have hh0 : ContDiff ℝ ∞ h0 := by
    have h1 : ContDiff ℝ ∞ (fun x => expNegInvGlue (l (x - c))) :=
      (expNegInvGlue.contDiff (n := ⊤)).comp (l.contDiff.comp (contDiff_id.sub contDiff_const))
    exact (b.contDiff.mul h1).smul contDiff_const
  have hoff : ∀ x, x ∉ Metric.closedBall c r → h0 x = 0 := by
    intro x hx
    have : b x = 0 := b.zero_of_le_dist (by
      have := not_le.1 (fun h => hx (Metric.mem_closedBall.2 h)); exact this.le)
    simp [h0, this]
  have hsupp : HasCompactSupport h0 :=
    HasCompactSupport.intro (isCompact_closedBall c r) hoff
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hh0 (by simp)
  let ε : ℝ := 1 / (2 * (C + 1))
  have hε : 0 < ε := by positivity
  let h : E → E := fun x => ε • h0 x
  have hh : ContDiff ℝ ∞ h := contDiff_const.smul hh0
  have hεC : ε * C ≤ 1 / 2 := by
    have : (0 : ℝ) ≤ C := C.2
    simp only [ε]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hhL : ∀ x y, ‖h x - h y‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x y
    have h1 := hC.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at h1
    calc ‖h x - h y‖ = ε * ‖h0 x - h0 y‖ := by
          simp only [h]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hε.le]
      _ ≤ ε * (C * ‖x - y‖) := by gcongr
      _ = (ε * C) * ‖x - y‖ := by ring
      _ ≤ _ := by gcongr
  have hhL' : LipschitzWith (1 / 2 : ℝ≥0) h := LipschitzWith.of_dist_le_mul (by
    intro x y; rw [dist_eq_norm, dist_eq_norm]; simpa using hhL x y)
  let f : E → E := fun x => x + h x
  have hf : ContDiff ℝ ∞ f := contDiff_id.add hh
  have happ : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      Set.univ (1 / 2 : ℝ≥0) := by
    intro x _ y _
    have : f x - f y - ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y)
        = h x - h y := by simp [f]; abel
    rw [this]; simpa using hhL x y
  have hc : (1 / 2 : ℝ≥0) <
      ‖(((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹ := by
    have : ‖(((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊ = 1 := by
      ext; simpa using ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E)
    rw [this, inv_one]; exact NNReal.half_lt_self one_ne_zero
  let ψ : E ≃ₜ E := happ.toHomeomorph f (Or.inr hc)
  have hψ : ∀ x, ψ x = x + h x := fun x => rfl
  have hψf : (ψ : E → E) = f := rfl
  have hψs : ContDiff ℝ ∞ ψ := hf
  have hn : ∀ a, ‖-(fderiv ℝ h a)‖ < 1 := by
    intro a
    have h1 := ((hh.differentiable (by simp)) a).hasFDerivAt.le_of_lipschitz hhL'
    rw [norm_neg]
    refine lt_of_le_of_lt h1 ?_
    norm_num
  have hψi : ContDiff ℝ ∞ ψ.symm := by
    refine ψ.contDiff_symm (f₀' := fun a =>
      ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub (-(fderiv ℝ h a)) (hn a))) ?_ hψs
    intro a
    have h1 := (hasFDerivAt_id a).add ((hh.differentiable (by simp)) a).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext v
    change v + fderiv ℝ h a v = ((1 : E →L[ℝ] E) - -(fderiv ℝ h a)) v
    simp
  have hhalf : ∀ x, l (x - c) ≤ 0 → ψ x = x := by
    intro x hx
    rw [hψ]
    simp only [h, h0]
    rw [expNegInvGlue.zero_of_nonpos hx]
    simp
  refine ⟨ψ, Metric.closedBall c r, hψs, hψi, isCompact_closedBall c r, hrU, ?_, ?_, ?_⟩
  · intro x hx
    rw [hψ]; simp [h, hoff x hx]
  · intro n
    let V : Set E := {x | l (x - c) < 0}
    have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
    have hcV : c ∈ closure V := by
      have ht : Filter.Tendsto (fun t : ℝ => c - t • w) (𝓝[>] 0) (𝓝 c) := by
        have : ContinuousAt (fun t : ℝ => c - t • w) 0 := by fun_prop
        have h2 := this.tendsto
        simp only [zero_smul, sub_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : (0 : ℝ) < t := ht
      simp only [V, Set.mem_ofPred_eq]
      simp [hl, this]
    have hle : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have h1 : Set.EqOn (iteratedFDeriv ℝ n ψ) (iteratedFDeriv ℝ n id) (closure V) := by
      refine Set.EqOn.closure ?_ (hψs.continuous_iteratedFDeriv hle)
        ((contDiff_id (n := ∞)).continuous_iteratedFDeriv hle)
      intro x hx
      have : (ψ : E → E) =ᶠ[𝓝 x] id := by
        filter_upwards [hV.mem_nhds hx] with y hy
        exact hhalf y (le_of_lt hy)
      exact (this.iteratedFDeriv ℝ n).eq_of_nhds
    exact h1 hcV
  · intro hev
    have ht : Filter.Tendsto (fun t : ℝ => c + t • w) (𝓝[>] 0) (𝓝 c) := by
      have : ContinuousAt (fun t : ℝ => c + t • w) 0 := by fun_prop
      have h2 := this.tendsto
      simp only [zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hball : ∀ᶠ x in 𝓝 c, x ∈ Metric.ball c r := Metric.ball_mem_nhds c hr
    obtain ⟨t, ⟨h1, h2⟩, ht0⟩ :=
      ((ht.eventually (hev.and hball)).and self_mem_nhdsWithin).exists
    have ht0' : (0 : ℝ) < t := ht0
    rw [hψ] at h1
    have h3 : h (c + t • w) = 0 := by simpa using h1
    have h4 : 0 < b (c + t • w) := b.pos_of_mem_ball h2
    have h5 : 0 < expNegInvGlue (l (c + t • w - c)) :=
      expNegInvGlue.pos_of_pos (by simp [hl, ht0'])
    simp only [h, h0, smul_eq_zero, mul_eq_zero, hw, or_false] at h3
    rcases h3 with h3 | h3 | h3
    · exact hε.ne' h3
    · exact h4.ne' h3
    · exact h5.ne' h3

section glue

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

open Classical in
/-- Transport of a map of the model space to `M` through the chart at `p`. -/
noncomputable def glue (p : M) (ψ : E → E) (x : M) : M :=
  if x ∈ (extChartAt 𝓘(ℝ, E) p).source then
    (extChartAt 𝓘(ℝ, E) p).symm (ψ (extChartAt 𝓘(ℝ, E) p x)) else x

lemma glue_of_mem (p : M) (ψ : E → E) {x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    glue p ψ x = (extChartAt 𝓘(ℝ, E) p).symm (ψ (extChartAt 𝓘(ℝ, E) p x)) := if_pos hx

lemma glue_of_not_mem (p : M) (ψ : E → E) {x : M} (hx : x ∉ (extChartAt 𝓘(ℝ, E) p).source) :
    glue p ψ x = x := if_neg hx

lemma glue_leftInv (p : M) (ψ χ : E → E) (h : ∀ x, χ (ψ x) = x)
    (hm : ∀ x ∈ (extChartAt 𝓘(ℝ, E) p).target, ψ x ∈ (extChartAt 𝓘(ℝ, E) p).target) (x : M) :
    glue p χ (glue p ψ x) = x := by
  by_cases hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source
  · have h1 := hm _ ((extChartAt 𝓘(ℝ, E) p).map_source hx)
    rw [glue_of_mem p ψ hx, glue_of_mem p χ ((extChartAt 𝓘(ℝ, E) p).map_target h1),
      (extChartAt 𝓘(ℝ, E) p).right_inv h1, h, (extChartAt 𝓘(ℝ, E) p).left_inv hx]
  · rw [glue_of_not_mem p ψ hx, glue_of_not_mem p χ hx]

lemma glue_contMDiff [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] (p : M) (ψ : E → E)
    (hψ : ContDiff ℝ ∞ ψ) (K : Set E) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) (hoff : ∀ x, x ∉ K → ψ x = x)
    (hm : ∀ x ∈ (extChartAt 𝓘(ℝ, E) p).target, ψ x ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (glue p ψ) := by
  intro x
  by_cases hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source
  · have hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p) x :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hx)
    have h1 := hm _ ((extChartAt 𝓘(ℝ, E) p).map_source hx)
    have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p).symm
        (ψ (extChartAt 𝓘(ℝ, E) p x)) :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds h1)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ (extChartAt 𝓘(ℝ, E) p x) :=
      hψ.contMDiff.contMDiffAt
    have h3 := ContMDiffAt.comp x hs (ContMDiffAt.comp x h2 hφ)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p).mem_nhds hx] with y hy
    exact glue_of_mem p ψ hy
  · have hcl : IsClosed ((extChartAt 𝓘(ℝ, E) p).symm '' K) :=
      (hK.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKt)).isClosed
    have hxK : x ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K := by
      rintro ⟨y, hy, rfl⟩
      exact hx ((extChartAt 𝓘(ℝ, E) p).map_target (hKt hy))
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hxK] with y hy
    by_cases hys : y ∈ (extChartAt 𝓘(ℝ, E) p).source
    · have : extChartAt 𝓘(ℝ, E) p y ∉ K := fun h =>
        hy ⟨_, h, (extChartAt 𝓘(ℝ, E) p).left_inv hys⟩
      rw [glue_of_mem p ψ hys, hoff _ this, (extChartAt 𝓘(ℝ, E) p).left_inv hys]; rfl
    · rw [glue_of_not_mem p ψ hys]; rfl

end glue

lemma exists_diffeo (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (M : Type v) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (p : M) :
    ∃ f : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, f p = p ∧
      (∀ k, jetCoeff p f k = jetCoeff p (Diffeomorph.refl 𝓘(ℝ, E) M ∞) k) ∧
      ¬ ∀ᶠ x in 𝓝 p, f x = x := by
  have hT := extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) p
  obtain ⟨ψ, K, h1, h2, hK, hKU, hoff, hflat, hne⟩ :=
    exists_flat E (extChartAt 𝓘(ℝ, E) p p) _ hT
  have hoff' : ∀ x, x ∉ K → ψ.symm x = x := fun x hx => by
    rw [ψ.symm_apply_eq]; exact (hoff x hx).symm
  have hKK : ∀ x ∈ K, ψ x ∈ K := fun x hx => by
    by_contra h
    exact h (by rw [ψ.injective (hoff _ h)]; exact hx)
  have hKK' : ∀ x ∈ K, ψ.symm x ∈ K := fun x hx => by
    by_contra h
    exact h (by rw [ψ.symm.injective (hoff' _ h)]; exact hx)
  have hm : ∀ x ∈ (extChartAt 𝓘(ℝ, E) p).target, ψ x ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    intro x hx
    by_cases h : x ∈ K
    · exact hKU (hKK x h)
    · rwa [hoff x h]
  have hm' : ∀ x ∈ (extChartAt 𝓘(ℝ, E) p).target,
      ψ.symm x ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    intro x hx
    by_cases h : x ∈ K
    · exact hKU (hKK' x h)
    · rwa [hoff' x h]
  have hc : ψ (extChartAt 𝓘(ℝ, E) p p) = extChartAt 𝓘(ℝ, E) p p := by
    have := congrArg (fun m => m 0) (hflat 0)
    simpa using this
  let f : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M :=
    { toFun := glue p ψ
      invFun := glue p ψ.symm
      left_inv := glue_leftInv p ψ ψ.symm ψ.symm_apply_apply hm
      right_inv := glue_leftInv p ψ.symm ψ ψ.apply_symm_apply hm'
      contMDiff_toFun := glue_contMDiff p ψ h1 K hK hKU hoff hm
      contMDiff_invFun := glue_contMDiff p ψ.symm h2 K hK hKU hoff' hm' }
  have hf : ∀ x, f x = glue p ψ x := fun x => rfl
  have hfs : ∀ y ∈ (extChartAt 𝓘(ℝ, E) p).target,
      f ((extChartAt 𝓘(ℝ, E) p).symm y) = (extChartAt 𝓘(ℝ, E) p).symm (ψ y) := by
    intro y hy
    rw [hf, glue_of_mem p ψ ((extChartAt 𝓘(ℝ, E) p).map_target hy),
      (extChartAt 𝓘(ℝ, E) p).right_inv hy]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [hf, glue_of_mem p ψ (mem_extChartAt_source p), hc, extChartAt_to_inv]
  · intro k
    have e1 : (extChartAt 𝓘(ℝ, E) p ∘ f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) p p)] ψ := by
      filter_upwards [hT] with y hy
      simp only [Function.comp_apply]
      rw [hfs y hy, (extChartAt 𝓘(ℝ, E) p).right_inv (hm y hy)]
    have e2 : (extChartAt 𝓘(ℝ, E) p ∘ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) ∘
        (extChartAt 𝓘(ℝ, E) p).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) p p)] id := by
      filter_upwards [hT] with y hy
      simp only [Function.comp_apply, Diffeomorph.coe_refl, id]
      rw [(extChartAt 𝓘(ℝ, E) p).right_inv hy]
    unfold jetCoeff
    rw [(e1.iteratedFDeriv ℝ k).eq_of_nhds, (e2.iteratedFDeriv ℝ k).eq_of_nhds, hflat k]
  · intro hev
    apply hne
    have hcs := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) p).tendsto
    rw [extChartAt_to_inv] at hcs
    filter_upwards [hT, hcs.eventually hev] with y hy h
    rw [hfs y hy] at h
    exact (extChartAt 𝓘(ℝ, E) p).symm.injOn (hm y hy) hy h

end OMA.P_mo_450033_c2

theorem OMA.solution : type_of% @OMA.S_mo_450033_c2.main := by
  intro E _ _ _ _ M _ _ _ _ p
  obtain ⟨f, hf, hj, hne⟩ := OMA.P_mo_450033_c2.exists_diffeo E M p
  refine ⟨fun hinj => hne ?_, f, ?_, hne⟩
  · have : f = Diffeomorph.refl 𝓘(ℝ, E) M ∞ := hinj hf rfl (funext hj)
    rw [this]
    exact Filter.Eventually.of_forall fun x => rfl
  · exact Set.mem_iInter.2 fun n => ⟨hf, fun k _ => hj k⟩
