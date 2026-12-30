import OMAStatements.S_mo_102487_c2

namespace OMA.P_mo_102487_c2

open OMA.S_mo_102487_c2
open MeasureTheory ComplexConjugate
open scoped InnerProductSpace

lemma dual_of_basis {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) (f : ι → H) (hf : ∀ n, f n = e n) : IsDualFramePair f f := by
  obtain rfl : f = e := funext hf
  have key : ∀ h : H, HasSum (fun n => ‖⟪e n, h⟫_ℂ‖ ^ 2) (‖h‖ ^ 2) := by
    intro h
    have h1 := e.hasSum_inner_mul_inner h h
    have h2 := Complex.hasSum_re h1
    convert h2 using 1
    · ext n
      rw [← inner_conj_symm h (e n), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_re]
    · rw [inner_self_eq_norm_sq_to_K]
      norm_cast
  have hfr : IsFrame (fun n => e n) := by
    refine ⟨1, 1, one_pos, fun h => ⟨(key h).summable, ?_, ?_⟩⟩ <;> rw [(key h).tsum_eq, one_mul]
  refine ⟨hfr, hfr, fun h => ?_⟩
  simpa [HilbertBasis.repr_apply_apply] using e.hasSum_repr h

section A
variable {G H ι : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsAddHaarMeasure]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H G ℂ]

/-- representer -/
noncomputable def rep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H G ℂ] (x : G) : H := RKHS.kerFun H x (1 : ℂ)

omit [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [MeasurableSpace G] [BorelSpace G] in
lemma rep_inner (x : G) (h : H) : ⟪rep H x, h⟫_ℂ = h x := by
  simp [rep]

omit [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [MeasurableSpace G] [BorelSpace G] in
lemma rep_symm (x y : G) : rep H y x = conj (rep H x y) := by
  rw [← rep_inner x (rep H y), ← rep_inner y (rep H x), inner_conj_symm]

omit [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [MeasurableSpace G] [BorelSpace G] in
lemma ker_hasSum {f g : ι → H} (hd : IsDualFramePair f g) (x y : G) :
    HasSum (fun n => f n x * conj (g n y)) (rep H y x) := by
  have h1 := hd.2.2 (rep H y)
  have h2 := h1.mapL (innerSL ℂ (rep H x))
  simp only [innerSL_apply_apply, inner_smul_right, rep_inner] at h2
  refine h2.congr_fun ?_
  intro n
  rw [← inner_conj_symm (g n), rep_inner, mul_comm]

lemma inv_iff (hL : HasL2Inner μ H) :
    IsConvolutionKernel (fun x y : G => rep H y x) ↔ TranslationInvariant G H := by
  constructor
  · rintro ⟨k, hk⟩ a h
    have hk : ∀ x y : G, rep H y x = k (x - y) := hk
    have hm : MemLp (fun y => h (y + a)) 2 μ :=
      (hL.1 h).comp_measurePreserving (measurePreserving_add_right μ a)
    let L : H →ₗ[ℂ] ℂ :=
      { toFun := fun w => ⟪hm.toLp, (hL.1 w).toLp⟫_ℂ
        map_add' := by
          intro u v
          rw [← inner_add_right, ← MemLp.toLp_add]
          congr 2
          ext y
          simp
        map_smul' := by
          intro c v
          rw [RingHom.id_apply, smul_eq_mul, ← inner_smul_right, ← MemLp.toLp_const_smul]
          congr 2
          ext y
          simp }
    have hnorm : ∀ w : H, ‖(hL.1 w).toLp‖ = ‖w‖ := by
      intro w
      have : ⟪(hL.1 w).toLp, (hL.1 w).toLp⟫_ℂ = ⟪w, w⟫_ℂ := by
        rw [L2.inner_def, hL.2]
        apply integral_congr_ae
        filter_upwards [(hL.1 w).coeFn_toLp] with y hy
        rw [hy, RCLike.inner_apply, mul_comm]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
      have h3 : ‖(hL.1 w).toLp‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
    let L' : H →L[ℂ] ℂ := L.mkContinuous ‖hm.toLp‖ (by
      intro w
      rw [← hnorm w]
      exact norm_inner_le_norm (𝕜 := ℂ) hm.toLp (hL.1 w).toLp)
    refine ⟨(InnerProductSpace.toDual ℂ H).symm L', fun x => ?_⟩
    rw [← rep_inner, ← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
    change conj ⟪hm.toLp, (hL.1 (rep H x)).toLp⟫_ℂ = _
    rw [inner_conj_symm, L2.inner_def, ← rep_inner, hL.2]
    rw [← integral_add_right_eq_self (μ := μ) (fun y => conj (rep H (x + a) y) * h y) a]
    apply integral_congr_ae
    filter_upwards [(hL.1 (rep H x)).coeFn_toLp, hm.coeFn_toLp] with y hy hy2
    rw [hy, hy2]
    have : rep H (x + a) (y + a) = rep H x y := by rw [hk, hk]; congr 1; abel
    rw [this]
    simp [mul_comm]
  · intro hT
    have key : ∀ a x y : G, rep H (y + a) (x + a) = rep H y x := by
      intro a x y
      obtain ⟨v, hv⟩ := hT (-a) (rep H y)
      have : v = rep H (y + a) := by
        refine ext_inner_right ℂ fun h => ?_
        obtain ⟨w, hw⟩ := hT a h
        rw [rep_inner, ← hw, ← rep_inner y w, hL.2, hL.2,
          ← integral_add_right_eq_self (μ := μ) _ a]
        congr 1
        ext z
        rw [hv, hw]
        simp
      rw [← this, hv]
      simp
    refine ⟨fun z => rep H 0 z, fun x y => ?_⟩
    have := key y (x - y) 0
    simpa using this

end A

theorem partA {G H ι : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsAddHaarMeasure]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H G ℂ]
      (f g : ι → H) (hL : HasL2Inner μ H) (hd : IsDualFramePair f g) :
        (∀ x y, Summable fun n => f n x * conj (g n y)) ∧
        (∀ (h : H) (x : G), h x = ∫ y, h y * (∑' n, f n x * conj (g n y)) ∂μ) ∧
        (IsConvolutionKernel (fun x y : G => ∑' n, f n x * conj (g n y)) ↔
          TranslationInvariant G H) := by
  refine ⟨fun x y => (ker_hasSum hd x y).summable, fun h x => ?_, ?_⟩
  · rw [← rep_inner, hL.2]
    congr 1
    ext y
    rw [(ker_hasSum hd x y).tsum_eq, rep_symm x y, mul_comm]
  · rw [← inv_iff μ hL]
    simp only [(ker_hasSum hd _ _).tsum_eq]

/-! part C -/
section C
variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
lemma fourier_ker (n : ℤ) (x y : AddCircle T) :
    fourier n x * conj (fourier n y) = fourier n (x - y) := by
  rw [← fourier_neg]
  simp [fourier_apply, smul_sub, sub_eq_add_neg, AddCircle.toCircle_add, smul_add]

noncomputable def u : C(AddCircle T, ℂ) :=
  ⟨fun x => Complex.exp (((fourier 1 x : ℂ).re : ℂ) * Complex.I), by fun_prop⟩

omit hT in
lemma u_conj (x : AddCircle T) : conj (u x) * u x = 1 := by
  simp only [u, ContinuousMap.coe_mk]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp

noncomputable def phi (n : ℤ) : C(AddCircle T, ℂ) := u * fourier n

lemma phi_on : Orthonormal ℂ
    (fun n => ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := T)) ℂ (phi n)) := by
  have h := orthonormal_fourier (T := T)
  rw [orthonormal_iff_ite] at h ⊢
  intro i j
  rw [← h i j]
  unfold fourierLp
  rw [ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
  congr 1
  ext x
  simp only [phi, ContinuousMap.mul_apply, map_mul]
  linear_combination (fourier j x * conj (fourier i x)) * u_conj x

lemma phi_perp : (Submodule.span ℂ (Set.range
    (fun n => ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := T)) ℂ (phi n))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hm : MemLp (fun x => conj (u x) * g x) 2 (AddCircle.haarAddCircle (T := T)) := by
    refine (Lp.memLp g).of_le (by
      exact (Complex.continuous_conj.comp u.continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g)) ?_
    filter_upwards with x
    have : ‖u x‖ = 1 := by simp [u, Complex.norm_exp_ofReal_mul_I]
    simp [this]
  have h0 : hm.toLp = 0 := by
    apply (fourierBasis (T := T)).repr.injective
    rw [map_zero]
    ext n
    rw [HilbertBasis.repr_apply_apply, coe_fourierBasis]
    have h1 := (Submodule.mem_orthogonal _ _).1 hg _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [L2.inner_def] at h1 ⊢
    simp only [lp.coeFn_zero, Pi.zero_apply]
    rw [← h1]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp, coeFn_fourierLp (T := T) 2 n,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := T)) (phi n)]
      with x h2 h3 h4
    rw [h2, h3, h4]
    simp only [phi, ContinuousMap.mul_apply, RCLike.inner_apply, map_mul]
    ring
  have h5 : (fun x => conj (u x) * g x) =ᵐ[AddCircle.haarAddCircle (T := T)] 0 := by
    have := hm.coeFn_toLp
    rw [h0] at this
    exact this.symm.trans (Lp.coeFn_zero _ _ _)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [h5] with x hx
  have := congrArg (fun z => u x * z) hx
  simp only [Pi.zero_apply, mul_zero] at this ⊢
  linear_combination this - g x * u_conj x

lemma phi_dual : IsDualFramePair
    (fun n => ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := T)) ℂ (phi n))
    (fun n => ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := T)) ℂ (phi n)) := by
  apply dual_of_basis (HilbertBasis.mkOfOrthogonalEqBot phi_on phi_perp)
  intro n
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

lemma phi_not (F : Finset ℤ) (hF : F.Nonempty) : ¬ IsConvolutionKernel
          (fun x y : AddCircle T => ∑ n ∈ F, phi n x * conj (phi n y)) := by
  rintro ⟨k, hk⟩
  have hT0 : 0 < T := hT.out
  have hK : ∀ x y : AddCircle T, u x * conj (u y) * (∑ n ∈ F, fourier n (x - y) : ℂ) = k (x - y) := by
    intro x y
    rw [← hk x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← fourier_ker]
    simp only [phi, ContinuousMap.mul_apply, map_mul]
    ring
  have hcont : Continuous (fun t : ℝ => (∑ n ∈ F, fourier n (t : AddCircle T) : ℂ)) := by
    refine continuous_finsetSum _ fun n _ => (fourier n).continuous.comp ?_
    exact AddCircle.continuous_mk' T
  have h0 : (∑ n ∈ F, fourier n ((0 : ℝ) : AddCircle T) : ℂ) ≠ 0 := by
    simp [hF.ne_empty]
  have hev := hcont.continuousAt.eventually_ne h0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ : ℝ := min (ε / 2) (T / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδT : δ < T := (min_le_right _ _).trans_lt (by linarith)
  have hD := hball (y := δ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδε)
  have hu : ∀ t : ℝ, u (t : AddCircle T) = Complex.exp ((Real.cos (2 * Real.pi * t / T) : ℂ) * Complex.I) := by
    intro t
    simp only [u, ContinuousMap.coe_mk]
    congr 3
    rw [fourier_coe_apply]
    have : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * t / T : ℂ)
        = ((2 * Real.pi * t / T : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  have e1 := hK (δ : ℝ) ((0 : ℝ) : AddCircle T)
  have e2 := hK ((T / 2 + δ : ℝ) : AddCircle T) ((T / 2 : ℝ) : AddCircle T)
  rw [← AddCircle.coe_sub] at e1 e2
  rw [sub_zero] at e1
  rw [add_sub_cancel_left, ← e1] at e2
  have e3 := mul_right_cancel₀ hD e2
  set θ := 2 * Real.pi * δ / T with hθ
  have a1 : 2 * Real.pi * (T / 2 + δ) / T = θ + Real.pi := by
    rw [hθ]; field_simp; ring
  have a2 : 2 * Real.pi * (T / 2) / T = Real.pi := by field_simp
  have a3 : 2 * Real.pi * 0 / T = 0 := by simp
  rw [hu, hu, hu, hu, a1, a2, ← hθ, a3, Real.cos_add_pi, Real.cos_pi, Real.cos_zero,
    ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int] at e3
  obtain ⟨m, hm⟩ := e3
  have h4 := congrArg Complex.im hm
  simp [-Complex.ofReal_cos] at h4
  have h5 : 2 - 2 * Real.cos θ = m * (2 * Real.pi) := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ2 : θ < 2 * Real.pi := by
    rw [hθ, div_lt_iff₀ hT0]
    exact mul_lt_mul_of_pos_left hδT (by positivity)
  have hc1 : Real.cos θ < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hθ2).1 h
    linarith
  have hc2 := Real.neg_one_le_cos θ
  have hpi := Real.pi_gt_three
  have m1 : (0 : ℝ) < m := by
    by_contra hcon
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  have m2 : (1 : ℝ) ≤ m := by exact_mod_cast (show 0 < m by exact_mod_cast m1)
  nlinarith
end C

section B

noncomputable instance rk : RKHS ℂ (lp (fun _ : ℤ => ℂ) 2) ℝ ℂ where
  coeCLM := ContinuousLinearMap.pi fun x => lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 ⌊x⌋
  coeCLM_injective := by
    intro c d h
    ext n
    have := congrFun h (n : ℝ)
    simp only [ContinuousLinearMap.coe_pi', Int.floor_intCast] at this
    exact this

lemma rk_apply (c : lp (fun _ : ℤ => ℂ) 2) (x : ℝ) : (RKHS.instFunLike.coe c : ℝ → ℂ) x = c ⌊x⌋ := rfl

lemma mp_floor : MeasurePreserving (fun x : ℝ => ⌊x⌋) volume Measure.count := by
  refine ⟨Int.measurable_floor, ?_⟩
  rw [Measure.ext_iff_singleton]
  intro n
  rw [Measure.map_apply Int.measurable_floor (measurableSet_singleton n)]
  change volume (Int.floor ⁻¹' {n}) = _
  rw [Int.preimage_floor_singleton]
  simp

lemma l2 : HasL2Inner volume (lp (fun _ : ℤ => ℂ) 2) := by
  constructor
  · intro c
    have : MemLp (fun n => c n) 2 (Measure.count : Measure ℤ) := by
      rw [memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable,
        integrable_count_iff]
      have := (lp.memℓp c).summable (by simp)
      simpa using this
    exact this.comp_measurePreserving mp_floor
  · intro c d
    simp only [rk_apply]
    have hi : Integrable (fun n => conj (c n) * d n) (Measure.count : Measure ℤ) := by
      rw [integrable_count_iff]
      have := (lp.summable_inner (𝕜 := ℂ) c d).norm
      simpa [mul_comm] using this
    have h1 := integral_map (μ := volume) (φ := fun x : ℝ => ⌊x⌋) Int.measurable_floor.aemeasurable
      (f := fun n => conj (c n) * d n) (measurable_of_countable _).aestronglyMeasurable
    rw [← h1, mp_floor.map_eq, integral_countable hi, lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    simp [mul_comm, Measure.real]

noncomputable def bas : HilbertBasis ℤ ℂ (lp (fun _ : ℤ => ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

lemma bas_coe (n : ℤ) (m : ℤ) : (bas n : ∀ _ : ℤ, ℂ) m = if m = n then 1 else 0 := by
  classical
  rw [← bas.repr_symm_single]
  change (lp.single 2 n (1 : ℂ) : ∀ _ : ℤ, ℂ) m = _
  rw [lp.single_apply]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

lemma bas_apply (n : ℤ) (x : ℝ) : (RKHS.instFunLike.coe (bas n) : ℝ → ℂ) x = if ⌊x⌋ = n then 1 else 0 := by
  rw [rk_apply, bas_coe]

lemma bas_ker (x y : ℝ) : ∑' n, (RKHS.instFunLike.coe (bas n) : ℝ → ℂ) x *
    conj ((RKHS.instFunLike.coe (bas n) : ℝ → ℂ) y) = if ⌊y⌋ = ⌊x⌋ then 1 else 0 := by
  simp only [bas_apply]
  rw [tsum_eq_single ⌊x⌋ (fun n hn => by simp [hn.symm])]
  simp

theorem partB : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : RKHS ℂ H ℝ ℂ) (f : ℤ → H), HasL2Inner volume H ∧
        (∀ n x, f n x = Set.indicator (Set.Ico (n : ℝ) (n + 1)) 1 x) ∧
        Orthonormal ℂ f ∧ IsDualFramePair f f ∧
        ¬ IsConvolutionKernel (fun x y : ℝ => ∑' n, f n x * conj (f n y)) := by
  refine ⟨lp (fun _ : ℤ => ℂ) 2, inferInstance, inferInstance, inferInstance, rk, bas, l2, ?_,
    bas.orthonormal, dual_of_basis bas _ (fun _ => rfl), ?_⟩
  · intro n x
    rw [bas_apply]
    simp [Set.indicator_apply, Int.floor_eq_iff]
  · rintro ⟨k, hk⟩
    have h1 := hk (1 / 4) (3 / 4)
    have h2 := hk (3 / 4) (5 / 4)
    beta_reduce at h1 h2
    rw [bas_ker] at h1 h2
    have f1 : ⌊(1 / 4 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
    have f2 : ⌊(3 / 4 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
    have f3 : ⌊(5 / 4 : ℝ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
    rw [f1, f2] at h1
    rw [f2, f3] at h2
    norm_num at h1 h2
    rw [← h2] at h1
    exact one_ne_zero h1

end B

end OMA.P_mo_102487_c2

theorem OMA.solution : type_of% @OMA.S_mo_102487_c2.main := by
  refine ⟨?_, OMA.P_mo_102487_c2.partB, ?_⟩
  · intro G H ι _ _ _ _ _ _ μ _ _ _ _ _ f g hL hd
    exact OMA.P_mo_102487_c2.partA μ f g hL hd
  · intro T _
    refine ⟨fun F => ⟨fun z => ∑ n ∈ F, fourier n z, fun x y => ?_⟩, OMA.P_mo_102487_c2.phi,
      OMA.P_mo_102487_c2.phi_on, OMA.P_mo_102487_c2.phi_dual, OMA.P_mo_102487_c2.phi_not⟩
    exact Finset.sum_congr rfl fun n _ => OMA.P_mo_102487_c2.fourier_ker n x y
