import OMAStatements.S_mo_275942

/-!
Integration by parts on compact subintervals converts every change of
exponent into an identity for a single normalized primitive. The two
improper endpoint limits remove the boundary terms. On the vertical
sampling line this identifies the divided transform with the Fourier
transform of an integrable continuous function. Gaussian Fourier inversion
at each point recovers that function; the fundamental theorem for absolutely
continuous real and imaginary parts gives the inverse density.

The Gaussian inversion step uses Mathlib.Analysis.Fourier.Inversion and
Mathlib's formula for the Fourier transform of a Gaussian.
-/
noncomputable section
open Filter Set Complex MeasureTheory Real
open scoped Topology FourierTransform
namespace OMA.S_mo_275942

lemma packet_int {c : ℝ} (hc : 0 < c) (t : ℝ) : Integrable (packet c t) :=
  GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _

/-- Gaussian regularization recovers a continuous value even when the Fourier
transform of the input is bounded but fails to be integrable. -/
theorem abel_recovers {f : ℝ → ℂ} (hf : Integrable f) {t : ℝ} (ht : ContinuousAt f t) :
    Tendsto (fun c => abel (𝓕 f) c t) atTop (𝓝 (f t)) := by
  apply (tendsto_integral_gaussian_smul' hf ht).congr'
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  have swap := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    continuous_fourierChar continuous_inner (packet_int hc t) hf
  refine .trans ?_ (show ∫ u, 𝓕 (packet c t) u • f u = _ by simpa [abel] using! swap)
  congr with u
  delta packet
  rw [fourier_gaussian_innerProductSpace' (by simpa)]
  congr 2 <;> simp <;> ring

lemma ac_mul {F G : ℝ → ℂ} {a b : ℝ} (hf : ac F a b) (hg : ac G a b) :
    ac (fun t => F t * G t) a b :=
  ⟨(hf.1.fun_mul hg.1).sub (hf.2.fun_mul hg.2),
    (hf.1.fun_mul hg.2).add (hf.2.fun_mul hg.1)⟩

lemma slope_int {F : ℝ → ℂ} {a b : ℝ} (hf : ac F a b) :
    IntervalIntegrable (slope F) volume a b := by
  have r := hf.1.intervalIntegrable_deriv
  have i := hf.2.intervalIntegrable_deriv
  exact ⟨r.1.ofReal.add (i.1.ofReal.mul_const I), r.2.ofReal.add (i.2.ofReal.mul_const I)⟩

lemma slope_integral {F : ℝ → ℂ} {a b : ℝ} (hf : ac F a b) :
    (∫ t in a..b, slope F t) = F b - F a := by
  have h (L : ℂ →L[ℝ] ℝ) := (L.intervalIntegral_comp_comm (slope_int hf)).symm
  exact Complex.ext ((h reCLM).trans (by simpa [slope] using hf.1.integral_deriv_eq_sub))
    ((h imCLM).trans (by simpa [slope] using hf.2.integral_deriv_eq_sub))

lemma slope_of_hasDerivAt {H : ℝ → ℂ} {z : ℂ} {x : ℝ} (hx : HasDerivAt H z x) : slope H x = z := by
  have h (L : ℂ →L[ℝ] ℝ) := (L.hasFDerivAt.comp_hasDerivAt x hx).deriv
  exact (congr_arg₂ (fun a b : ℝ => (a : ℂ) + b * I) (h reCLM) (h imCLM)).trans (re_add_im z)

lemma smoothK (z : ℂ) : ContDiff ℝ 1 (K z) := (contDiff_const.mul ofRealCLM.contDiff).cexp

lemma derivK (z : ℂ) (t : ℝ) : HasDerivAt (K z) (-z * K z t) t :=
  (ofRealCLM.hasDerivAt.const_mul (-z)).cexp.congr_deriv (by simp [K, mul_comm])

lemma tilt_int (w : ℂ) {g : ℝ → ℂ} {a b : ℝ} (h : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => K w t * g t) volume a b :=
  h.continuousOn_mul (smoothK w).continuous.continuousOn

lemma tilt_interval {H : ℝ → ℂ} {a b : ℝ} (h : ac H a b) (w : ℂ) :
    (∫ x in a..b, K w x * slope H x) = K w b * H b - K w a * H a +
      w * ∫ x in a..b, K w x * H x := by
  have hk : ac (K w) a b :=
    ⟨(reCLM.contDiff.comp (smoothK w)).contDiffOn.absolutelyContinuousOnInterval,
      (imCLM.contDiff.comp (smoothK w)).contDiffOn.absolutelyContinuousOnInterval⟩
  have hc : ContinuousOn H (uIcc a b) :=
    equivRealProdCLM.symm.continuous.comp_continuousOn (h.1.continuousOn.prodMk h.2.continuousOn)
  have hid := slope_integral (ac_mul hk h)
  rw [intervalIntegral.integral_congr_ae (g := fun x => -w * (K w x * H x) + K w x * slope H x),
    intervalIntegral.integral_add ((tilt_int w hc.intervalIntegrable).const_mul _)
      (tilt_int w (slope_int h)), intervalIntegral.integral_const_mul] at hid
  · linear_combination hid
  · filter_upwards [h.1.ae_differentiableAt, h.2.ae_differentiableAt] with x hr hi mem
    replace mem := uIoc_subset_uIcc mem
    have hH : HasDerivAt H (slope H x) x :=
      ((hr mem).hasDerivAt.ofReal_comp.add ((hi mem).hasDerivAt.ofReal_comp.mul_const I)).congr_of_eventuallyEq
        (.of_forall fun y => (re_add_im _).symm)
    exact (slope_of_hasDerivAt ((derivK w x).mul hH)).trans (by ring)

lemma damp_int {H : ℝ → ℂ} (hc : Continuous H) {C : ℝ} (hC : ∀ t, ‖H t‖ ≤ C)
    (hz : ∀ t ≤ 0, H t = 0) {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun t => K w t * H t) := by
  have h : IntegrableOn (K w) (Ioi 0) := integrableOn_exp_mul_complex_Ioi (a := -w) (by simpa) 0
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero
    (h.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hC)) fun t ht => by simp [hz t (le_of_not_gt ht)]

lemma vertical_recovers {H : ℝ → ℂ} (hc : Continuous H) {v : ℂ} (hv : Tendsto H atTop (𝓝 v))
    {C : ℝ} (hC : ∀ t, ‖H t‖ ≤ C) (hz : ∀ t ≤ 0, H t = 0) {F : ℂ → ℂ} (s : ℂ)
    (hlim : ∀ ξ, Tendsto (boundary (shift ξ) H) atTop (𝓝 (F (s + shift ξ)))) :
    (∀ t, Tendsto (fun c => abel (fun ξ => F (s + shift ξ) / shift ξ) c t)
      atTop (𝓝 (damp H t))) ∧
    ∀ c : ℝ, 0 < c → ∀ t : ℝ, Integrable (fun ξ => packet c t ξ * (F (s+shift ξ)/shift ξ)) := by
  have hft (ξ) : F (s + shift ξ) / shift ξ = 𝓕 (damp H) ξ := by
    have hsmall : Tendsto (K (shift ξ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [K, Complex.norm_exp, shift] using tendsto_exp_neg_atTop_nhds_zero
    have hi := intervalIntegral_tendsto_integral_Ioi 0
      (damp_int hc hC hz (w := shift ξ) (by simp [shift])).integrableOn tendsto_id
    rw [div_eq_iff (fun h => by simpa [shift] using congr_arg re h),
      tendsto_nhds_unique (hlim ξ) ((hsmall.mul hv).add (hi.const_mul (shift ξ))),
      zero_mul, zero_add, mul_comm (shift ξ)]
    congr 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      simp [hz t (le_of_not_gt ht)]), fourier_real_eq_integral_exp_smul]
    congr with t
    simp only [damp, K, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, shift]
    push_cast; ring_nf
  have hD := damp_int hc hC hz (w := 1) (by simp)
  refine ⟨fun t => ?_, fun c hcp t => ?_⟩
  · rw [funext hft]
    exact abel_recovers hD ((smoothK 1).continuous.mul hc).continuousAt
  · simp only [hft]
    exact (packet_int hcp t).mul_bdd (VectorFourier.fourierIntegral_continuous continuous_fourierChar
      continuous_inner hD).aestronglyMeasurable (ae_of_all _ fun ξ =>
      VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ) (damp H) ξ)

lemma K_mul (a b : ℂ) (x : ℝ) : K a x * K b x = K (a+b) x := by
  simp only [K, ← Complex.exp_add]; ring_nf

lemma K_inv (w g : ℂ) (x : ℝ) : K (-w) x * (K w x * g) = g := by
  rw [← mul_assoc, K_mul, neg_add_cancel]; simp [K]

lemma continuous_boundary {H : ℝ → ℂ} (hc : Continuous H) (w : ℂ) : Continuous (boundary w H) := by
  have h := (smoothK w).continuous.mul hc
  exact h.add (continuous_const.mul (intervalIntegral.continuous_primitive h.intervalIntegrable 0))

lemma cut_candidate {H : ℝ → ℂ} {s z : ℂ} {t : ℝ} (hc : Continuous H)
    (h : ac H 1 t) : cut z (inverseCandidate s H) t =
    boundary (z-s) H t - boundary (z-s) H 1 := by
  have eq (x) : K z x * inverseCandidate s H x = K (z-s) x * slope H x := by
    rw [inverseCandidate, ← mul_assoc, K_mul, sub_eq_add_neg]
  have hcont := (smoothK (z-s)).continuous.mul hc
  have adj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 1) (hcont.intervalIntegrable 1 t)
  simp only [cut, eq, tilt_interval h, boundary]
  linear_combination (z-s) * adj

lemma recognized {a : ℝ} {F : ℂ → ℂ} (hF : test a F) :
    represents a (inverseCandidate (anchor a) (recovered a F)) F := by
  obtain ⟨-, hc, hz, ha, hlim, -⟩ := hF
  refine ⟨fun u v hu hv => tilt_int _ (slope_int (ha u v hu hv)), fun z hzr => ?_⟩
  let B := boundary (z - anchor a) (recovered a F)
  have eq (t : ℝ) (ht : 0 < t) : B t - B 1 = cut z (inverseCandidate (anchor a) (recovered a F)) t :=
    (cut_candidate hc (ha 1 t zero_lt_one ht)).symm
  refine ⟨-B 1, ?_, ?_⟩
  · rw [← zero_sub]
    exact tendsto_nhdsWithin_congr eq ((((continuous_boundary hc _).tendsto' 0 0
      (by simp [boundary, hz])).sub_const _).mono_left nhdsWithin_le_nhds)
  · rw [← sub_eq_add_neg]
    exact ((hlim z hzr).sub_const _).congr' ((eventually_gt_atTop 0).mono eq)

def normalized (s : ℂ) (f : ℝ → ℂ) (l : ℂ) (t : ℝ) : ℂ :=
  if 0 < t then cut s f t - l else 0

lemma normalized_ac {f : ℝ → ℂ} (hf : localPos f) (s l : ℂ) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) : ac (normalized s f l) u v := by
  have h := tilt_int s (hf u v hu hv)
  have key (L : ℂ →L[ℝ] ℝ) : AbsolutelyContinuousOnInterval (fun t => L (normalized s f l t)) u v := by
    have eq : ∀ t ∈ uIcc u v, (∫ x in u..t, L (K s x * f x)) + L (cut s f u - l) =
        L (normalized s f l t) := by
      intro t ht
      have htp : 0 < t := (lt_min hu hv).trans_le ht.1
      have h' := tilt_int s (hf u t hu htp)
      rw [normalized, if_pos htp, L.intervalIntegral_comp_comm h', ← map_add]
      unfold cut
      rw [← intervalIntegral.integral_add_adjacent_intervals (tilt_int s (hf 1 u zero_lt_one hu)) h']
      ring_nf
    refine Tendsto.congr' ?_ (((IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      (f := fun x => L (K s x * f x)) ⟨L.integrable_comp h.1, L.integrable_comp h.2⟩
      left_mem_uIcc).fun_add (contDiffOn_const (c := L (cut s f u - l))).absolutelyContinuousOnInterval))
    exact eventually_inf_principal.2 (.of_forall fun E hE => Finset.sum_congr rfl fun i hi => by
      simp only [eq _ (hE.1 i hi).1, eq _ (hE.1 i hi).2])
  exact ⟨key reCLM, key imCLM⟩

lemma continuous_normalized {f : ℝ → ℂ} (hf : localPos f) {s l : ℂ}
    (hl : Tendsto (cut s f) (𝓝[>] 0) (𝓝 l)) : Continuous (normalized s f l) := by
  refine continuous_if' (fun x hx => ?_) (fun x hx => ?_) (fun t (ht : 0 < t) => ?_) continuousOn_const
  · obtain rfl : x = 0 := frontier_Ioi.subset hx
    simpa using! hl.sub_const l
  · obtain rfl : x = 0 := frontier_Ioi.subset hx
    rw [if_neg (lt_irrefl _)]; exact tendsto_const_nhds
  · exact (((intervalIntegral.continuousWithinAt_primitive (a := 1) (b₁ := t/2) (b₂ := 2*t)
      (measure_singleton t) (tilt_int s (hf _ _ (lt_min one_pos (half_pos ht))
      (lt_max_of_lt_left one_pos)))).continuousAt (Icc_mem_nhds (half_lt_self ht) (by linarith))).sub
      continuousAt_const).continuousWithinAt

lemma inverse_ae {f : ℝ → ℂ} (hf : localPos f) (s l : ℂ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x, x ∈ uIcc 1 t → inverseCandidate s (normalized s f l) x = f x := by
  filter_upwards [(tilt_int s (hf 1 t zero_lt_one ht)).ae_hasDerivAt_integral] with x hx hmem
  have h : HasDerivAt (normalized s f l) (K s x * f x) x :=
    ((hx hmem 1 left_mem_uIcc).sub_const l).congr_of_eventuallyEq
      ((lt_mem_nhds ((lt_min zero_lt_one ht).trans_le hmem.1)).mono fun _ hy => if_pos hy)
  rw [inverseCandidate, slope_of_hasDerivAt h, K_inv]

lemma boundary_limits {a : ℝ} {f : ℝ → ℂ} {F : ℂ → ℂ} (hf : represents a f F)
    {s l : ℂ} (hl : Tendsto (cut s f) (𝓝[>] 0) (𝓝 l)) :
    ∀ z : ℂ, a < z.re → Tendsto (boundary (z-s) (normalized s f l)) atTop (𝓝 (F z)) := by
  intro z hz
  let B := boundary (z-s) (normalized s f l)
  have hc := continuous_normalized hf.1 hl
  have eq (t : ℝ) (ht : 0 < t) : cut z f t + B 1 = B t := by
    have h : cut z f t = cut z (inverseCandidate s (normalized s f l)) t :=
      intervalIntegral.integral_congr_ae ((inverse_ae hf.1 s l ht).mono fun x hx hm => by
        rw [hx (uIoc_subset_uIcc hm)])
    rw [h, cut_candidate hc (normalized_ac hf.1 s l zero_lt_one ht)]
    exact sub_add_cancel _ _
  obtain ⟨u, hu, htop⟩ := hf.2 z hz
  have plus : u + B 1 = 0 :=
    (tendsto_nhds_unique (tendsto_nhdsWithin_congr (s := Ioi 0) eq (hu.add_const _))
      (continuous_boundary hc _).continuousWithinAt).trans (by simp [boundary, normalized])
  have htop' := (htop.add_const (B 1)).congr' ((eventually_gt_atTop 0).mono eq)
  rwa [add_assoc, plus, add_zero] at htop'

lemma recovery_of_rep {a : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ} (hf : represents a f F) :
    test a F ∧ ∀ t : ℝ, 0 < t → ∀ᵐ x, x ∈ uIcc 1 t →
      inverseCandidate (anchor a) (recovered a F) x = f x := by
  let s := anchor a
  have hs : a < s.re := by simp [s,anchor]
  obtain ⟨l, hl, hu⟩ := hf.2 s hs
  let H := normalized s f l
  have hc : Continuous H := continuous_normalized hf.1 hl
  have hz : ∀ t ≤ 0, H t = 0 := fun t ht => if_neg ht.not_gt
  have hv : Tendsto H atTop (𝓝 (F s)) := by
    rw [← add_sub_cancel_right (F s) l]
    exact (hu.sub_const l).congr' ((eventually_gt_atTop 0).mono fun _ hx => (if_pos hx).symm)
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, ‖H t‖ ≤ C := by
    have h0 : Tendsto H atBot (𝓝 0) := tendsto_const_nhds.congr'
      ((eventually_le_atBot 0).mono fun t ht => (hz t ht).symm)
    obtain ⟨C, hC⟩ := (hc.isBounded_range_iff_isBigO_atTop_atBot.2
      ⟨hv.isBigO_one ℝ, h0.isBigO_one ℝ⟩).exists_norm_le
    exact ⟨C, fun t => hC _ (mem_range_self t)⟩
  have hlim := boundary_limits hf hl
  have hAbel := vertical_recovers (F := F) hc hv hC hz s fun ξ => by
    simpa using hlim (s+shift ξ) (by simp [shift]; linarith)
  have eq : recovered a F = H := funext fun t =>
    (congr_arg (K (-1) t * ·) (hAbel.1 t).limUnder_eq).trans (K_inv 1 (H t) t)
  refine ⟨?_, fun t ht => eq ▸ inverse_ae hf.1 s l ht⟩
  unfold test
  rw [eq]
  exact ⟨hAbel.1,hc,hz,fun _ _ hu hv => normalized_ac hf.1 _ _ hu hv,hlim,hAbel.2⟩

theorem complete : type_of% @main := fun _ _ =>
  ⟨⟨fun ⟨_,hf⟩ => (recovery_of_rep hf).1, fun hF => ⟨_,recognized hF⟩⟩, recognized,
    fun _ hf => (recovery_of_rep hf).2⟩

end OMA.S_mo_275942
end

theorem OMA.solution : type_of% @OMA.S_mo_275942.main := OMA.S_mo_275942.complete
