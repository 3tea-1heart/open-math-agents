import OMAStatements.S_mo_154666_c2
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
namespace OMA.P_mo_154666_c2

noncomputable def ph (x : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
noncomputable def ph1 (x : ℝ) : ℝ := -x * ph x
noncomputable def ph2 (x : ℝ) : ℝ := (x ^ 2 - 1) * ph x
noncomputable def ph3 (x : ℝ) : ℝ := (3 * x - x ^ 3) * ph x
noncomputable def Ph (x : ℝ) : ℝ := (gaussianReal 0 1).real (Iic x)

lemma ph_eq (x : ℝ) : ph x = gaussianPDFReal 0 1 x := by
  simp [ph, gaussianPDFReal]

lemma ph_nonneg (x : ℝ) : 0 ≤ ph x := by unfold ph; positivity

lemma ph_le_exp (x : ℝ) : ph x ≤ Real.exp (-x ^ 2 / 2) := by
  unfold ph
  have h : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]
    nlinarith [Real.pi_gt_three]
  nlinarith [Real.exp_pos (-x ^ 2 / 2)]

lemma ph_mul_le (x : ℝ) : (1 + x ^ 2 / 2) * ph x ≤ 1 := by
  have h1 := ph_le_exp x
  have h2 : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by linarith [Real.add_one_le_exp (x ^ 2 / 2)]
  have h3 : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; simp; ring
  calc _ ≤ Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) := by
        gcongr
        · exact ph_nonneg x
      _ = 1 := h3

lemma ph_abs_le (x : ℝ) : |ph x| ≤ 1 := by
  rw [abs_of_nonneg (ph_nonneg x)]
  nlinarith [ph_mul_le x, ph_nonneg x, mul_nonneg (sq_nonneg x) (ph_nonneg x)]

lemma ph1_abs_le (x : ℝ) : |ph1 x| ≤ 1 := by
  unfold ph1
  rw [abs_mul, abs_neg, abs_of_nonneg (ph_nonneg x)]
  have : |x| ≤ 1 + x ^ 2 / 2 := by
    rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1)]
  nlinarith [ph_mul_le x, ph_nonneg x]

lemma ph2_abs_le (x : ℝ) : |ph2 x| ≤ 2 := by
  unfold ph2
  rw [abs_mul, abs_of_nonneg (ph_nonneg x)]
  have : |x ^ 2 - 1| ≤ 2 * (1 + x ^ 2 / 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  nlinarith [ph_mul_le x, ph_nonneg x]

lemma ph_deriv (x : ℝ) : HasDerivAt ph (ph1 x) x := by
  have h : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg.div_const 2)
    exact this.congr_deriv (by norm_num; ring)
  have := (h.exp.const_mul (√(2 * Real.pi))⁻¹)
  exact this.congr_deriv (by unfold ph1 ph; ring)

lemma ph1_deriv (x : ℝ) : HasDerivAt ph1 (ph2 x) x := by
  have := (hasDerivAt_id x).neg.mul (ph_deriv x)
  exact this.congr_deriv (by unfold ph2 ph1; simp; ring)

lemma ph2_deriv (x : ℝ) : HasDerivAt ph2 (ph3 x) x := by
  have := ((hasDerivAt_pow 2 x).sub_const 1).mul (ph_deriv x)
  exact this.congr_deriv (by unfold ph3 ph1; simp; ring)

lemma ph_cont : Continuous ph := continuous_iff_continuousAt.2 fun x => (ph_deriv x).continuousAt
lemma ph1_cont : Continuous ph1 := continuous_iff_continuousAt.2 fun x => (ph1_deriv x).continuousAt
lemma ph2_cont : Continuous ph2 := continuous_iff_continuousAt.2 fun x => (ph2_deriv x).continuousAt
lemma ph3_cont : Continuous ph3 := by unfold ph3; have := ph_cont; fun_prop

lemma ph_int : Integrable ph := by
  have := integrable_gaussianPDFReal 0 1
  exact this.congr (Eventually.of_forall fun x => (ph_eq x).symm)

lemma ph3_int : Integrable ph3 := by
  have h1 : Integrable (fun x : ℝ => x ^ (1:ℕ) * Real.exp (-(1/2) * x ^ 2)) := by
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) (s := 1) (by norm_num)
    simpa using this
  have h3 : Integrable (fun x : ℝ => x ^ (3:ℕ) * Real.exp (-(1/2) * x ^ 2)) := by
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) (s := 3) (by norm_num)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    norm_cast
  have := ((h1.const_mul 3).sub h3).const_mul (√(2 * Real.pi))⁻¹
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, ph3, ph]
  have : -(1/2) * x^2 = -x^2/2 := by ring
  rw [this]; ring

lemma Ph_eq (x : ℝ) : Ph x = ∫ y in Iic x, ph y := by
  unfold Ph
  rw [measureReal_def, gaussianReal_apply_eq_integral _ (by norm_num), ENNReal.toReal_ofReal]
  · exact integral_congr_ae (Eventually.of_forall fun y => (ph_eq y).symm)
  · exact integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _

lemma Ph_deriv (x : ℝ) : HasDerivAt Ph (ph x) x := by
  have h : Ph = fun y => Ph 0 + ∫ t in (0:ℝ)..y, ph t := by
    funext y
    rw [Ph_eq, Ph_eq, ← intervalIntegral.integral_Iic_sub_Iic ph_int.integrableOn ph_int.integrableOn]
    ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (ph_cont.intervalIntegrable _ _)
    ph_cont.stronglyMeasurable.stronglyMeasurableAtFilter ph_cont.continuousAt).const_add _

lemma Ph_abs_le (x : ℝ) : |Ph x| ≤ 1 := by
  unfold Ph; rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one

lemma Ph_cont : Continuous Ph := continuous_iff_continuousAt.2 fun x => (Ph_deriv x).continuousAt

lemma ph2_tendsto : Tendsto ph2 atBot (𝓝 0) := by
  have h : ∀ x : ℝ, |ph2 x| ≤ 10 / (1 + x ^ 2 / 2) := by
    intro x
    rw [le_div_iff₀ (by positivity)]
    unfold ph2
    rw [abs_mul, abs_of_nonneg (ph_nonneg x)]
    have h1 := ph_le_exp x
    have h2 : (1 + x ^ 2 / 4) ^ 2 ≤ Real.exp (x ^ 2 / 2) := by
      have h4 : 1 + x ^ 2 / 4 ≤ Real.exp (x ^ 2 / 4) := by linarith [Real.add_one_le_exp (x ^ 2 / 4)]
      calc _ ≤ Real.exp (x ^ 2 / 4) ^ 2 := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]; simp; ring
    have h5 : (1 + x ^ 2 / 4) ^ 2 * ph x ≤ 1 := by
      refine le_trans ?_ h3.le
      exact mul_le_mul h2 h1 (ph_nonneg x) (Real.exp_pos _).le
    have h6 : |x ^ 2 - 1| * (1 + x ^ 2 / 2) ≤ 10 * (1 + x ^ 2 / 4) ^ 2 := by
      have : |x ^ 2 - 1| ≤ 1 + x ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
      calc _ ≤ (1 + x ^ 2) * (1 + x ^ 2 / 2) := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    nlinarith [ph_nonneg x]
  refine squeeze_zero_norm h ?_
  apply Tendsto.div_atTop tendsto_const_nhds
  apply tendsto_atTop_add_const_left
  apply Tendsto.atTop_div_const (by norm_num)
  exact (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_abs_atBot_atTop |>.congr fun x => by simp

/-- derivative of a smoothed function -/
lemma smooth_deriv (ν : Measure ℝ) [IsProbabilityMeasure ν] (f f' : ℝ → ℝ) (s B B' : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (hB : ∀ x, |f x| ≤ B) (hB' : ∀ x, |f' x| ≤ B')
    (x : ℝ) : HasDerivAt (fun x => ∫ u, f ((x - u) / s) ∂ν) (s⁻¹ * ∫ u, f' ((x - u) / s) ∂ν) x := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := fun x u => f ((x - u) / s))
    (F' := fun x u => s⁻¹ * f' ((x - u) / s)) (bound := fun _ => |s⁻¹| * B') (s := univ) (x₀ := x)
    univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (by fun_prop : Continuous _).aestronglyMeasurable
  · exact Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable B
      (Eventually.of_forall fun u => hB _)
  · exact (by fun_prop : Continuous _).aestronglyMeasurable
  · refine Eventually.of_forall fun u y _ => ?_
    rw [Real.norm_eq_abs, abs_mul]; gcongr; exact hB' _
  · exact integrable_const _
  · refine Eventually.of_forall fun u y _ => ?_
    have := (hf ((y - u) / s)).comp y (((hasDerivAt_id y).sub_const u).div_const s)
    exact this.congr_deriv (by simp; ring)

/-- Taylor bound -/
lemma taylor3 (G G1 G2 G3 : ℝ → ℝ) (B : ℝ) (h0 : ∀ x, HasDerivAt G (G1 x) x)
    (h1 : ∀ x, HasDerivAt G1 (G2 x) x) (h2 : ∀ x, HasDerivAt G2 (G3 x) x) (hB : ∀ x, |G3 x| ≤ B) (z h : ℝ) :
    |G (z + h) - G z - h * G1 z - h ^ 2 / 2 * G2 z| ≤ B * |h| ^ 3 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have key : ∀ (f f' : ℝ → ℝ) (C : ℝ), (∀ x, HasDerivAt f (f' x) x) → ∀ h, (∀ t, |t| ≤ |h| → |f' t| ≤ C) →
      |f h - f 0| ≤ C * |h| := by
    intro f f' C hf h hC
    have := (convex_Icc (-|h|) |h|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (C := C) (x := 0) (y := h) (fun t _ => (hf t).hasDerivWithinAt)
      (fun t ht => hC t (abs_le.2 ht)) ⟨by simp, by simp⟩ ⟨neg_abs_le h, le_abs_self h⟩
    simpa using this
  have sh : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → ∀ t, HasDerivAt (fun t => f (z + t)) (f' (z + t)) t := by
    intro f f' hf t
    have := (hf (z + t)).comp t ((hasDerivAt_id t).const_add z)
    exact this.congr_deriv (by simp)
  have e2 : ∀ t, |G2 (z + t) - G2 z| ≤ B * |t| := by
    intro t
    simpa using key (fun t => G2 (z + t)) (fun t => G3 (z + t)) B (sh _ _ h2) t (fun _ _ => hB _)
  have e1 : ∀ t, |G1 (z + t) - G1 z - t * G2 z| ≤ B * |t| * |t| := by
    intro t
    have := key (fun t => G1 (z + t) - t * G2 z) (fun t => G2 (z + t) - G2 z) (B * |t|)
      (fun t => ((sh _ _ h1 t).sub ((hasDerivAt_id t).mul_const (G2 z))).congr_deriv (by simp)) t
      (fun r hr => (e2 r).trans (by gcongr))
    simp only [add_zero, zero_mul, sub_zero] at this
    convert this using 2; ring
  have := key (fun t => G (z + t) - t * G1 z - t ^ 2 / 2 * G2 z) (fun t => G1 (z + t) - G1 z - t * G2 z) (B * |h| * |h|)
      (fun t => by
        have := ((sh _ _ h0 t).sub ((hasDerivAt_id t).mul_const (G1 z))).sub
          (((hasDerivAt_pow 2 t).div_const 2).mul_const (G2 z))
        exact this.congr_deriv (by simp)) h
      (fun r hr => (e1 r).trans (by gcongr))
  simp only [add_zero, zero_mul, sub_zero] at this
  calc _ = |G (z + h) - h * G1 z - h ^ 2 / 2 * G2 z - (G z - 0 ^ 2 / 2 * G2 z)| := by congr 1; ring
    _ ≤ _ := this
    _ = _ := by ring

lemma conv_cdf (κ θ : Measure ℝ) [IsProbabilityMeasure κ] [IsProbabilityMeasure θ] (x : ℝ) :
    (κ ∗ θ).real (Iic x) = ∫ y, θ.real (Iic (x - y)) ∂κ := by
  have h : (κ ∗ θ) (Iic x) = ∫⁻ y, θ (Iic (x - y)) ∂κ := by
    rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iic,
      Measure.prod_apply (measurableSet_Iic.preimage (by fun_prop))]
    refine lintegral_congr fun y => ?_
    congr 1
    ext z
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [measureReal_def, h, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => measureReal_nonneg)]
  · congr 1
    exact lintegral_congr fun y => by simp [measureReal_def]
  · have : Antitone fun y => θ.real (Iic (x - y)) := fun a b hab =>
      measureReal_mono (Iic_subset_Iic.2 (by linarith))
    exact this.measurable.aestronglyMeasurable

lemma gauss_cdf (v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    (gaussianReal 0 v).real (Iic x) = Ph (x / √v) := by
  have hs : 0 < √(v:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v:ℝ))
  have e : NNReal.mk (√(v:ℝ) ^ 2) (sq_nonneg _) * 1 = v := by
    ext; simp [Real.sq_sqrt]
  rw [mul_zero, e] at h
  rw [← h, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, Ph, measureReal_def]
  congr 2
  ext y
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hs, mul_comm]

noncomputable def G (ν : Measure ℝ) (v : ℝ≥0) (x : ℝ) : ℝ := (ν ∗ gaussianReal 0 v).real (Iic x)
noncomputable def G1 (ν : Measure ℝ) (v : ℝ≥0) (x : ℝ) : ℝ := (√v)⁻¹ * ∫ u, ph ((x - u) / √v) ∂ν
noncomputable def G2 (ν : Measure ℝ) (v : ℝ≥0) (x : ℝ) : ℝ := (√v)⁻¹ * ((√v)⁻¹ * ∫ u, ph1 ((x - u) / √v) ∂ν)
noncomputable def T (ν : Measure ℝ) (v : ℝ≥0) (x : ℝ) : ℝ := ∫ u, ph2 ((x - u) / √v) ∂ν
noncomputable def G3 (ν : Measure ℝ) (v : ℝ≥0) (x : ℝ) : ℝ := (√v)⁻¹ * ((√v)⁻¹ * ((√v)⁻¹ * T ν v x))

section
variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (v : ℝ≥0)

lemma G_eq (hv : 0 < v) : G ν v = fun x => ∫ u, Ph ((x - u) / √v) ∂ν := by
  funext x
  rw [G, conv_cdf]
  simp_rw [gauss_cdf v hv]

lemma G_deriv (hv : 0 < v) (x : ℝ) : HasDerivAt (G ν v) (G1 ν v x) x := by
  rw [G_eq ν v hv]
  exact smooth_deriv ν Ph ph _ 1 1 Ph_deriv ph_cont Ph_abs_le ph_abs_le x

lemma G1_deriv (x : ℝ) : HasDerivAt (G1 ν v) (G2 ν v x) x :=
  (smooth_deriv ν ph ph1 _ 1 1 ph_deriv ph1_cont ph_abs_le ph1_abs_le x).const_mul _

lemma G2_deriv (x : ℝ) : HasDerivAt (G2 ν v) (G3 ν v x) x :=
  ((smooth_deriv ν ph1 ph2 _ 1 2 ph1_deriv ph2_cont ph1_abs_le ph2_abs_le x).const_mul _).const_mul _

omit [IsProbabilityMeasure ν] in
lemma G_nonneg (x : ℝ) : 0 ≤ G ν v x := measureReal_nonneg
lemma G_le_one (x : ℝ) : G ν v x ≤ 1 := measureReal_le_one

lemma G_cont (hv : 0 < v) : Continuous (G ν v) :=
  continuous_iff_continuousAt.2 fun x => (G_deriv ν v hv x).continuousAt
end

lemma G3_gauss (k v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    |G3 (gaussianReal 0 k) v x| ≤ 2 * ((√((k + v : ℝ≥0) : ℝ))⁻¹) ^ 3 := by
  have hw : 0 < k + v := by positivity
  have e0 : G (gaussianReal 0 k) v = G (Measure.dirac 0) (k + v) := by
    funext x
    unfold G
    rw [gaussianReal_conv_gaussianReal, Measure.dirac_zero_conv, add_zero]
  have e1 : G1 (gaussianReal 0 k) v = G1 (Measure.dirac 0) (k + v) := by
    funext x
    have h := G_deriv (gaussianReal 0 k) v hv x
    rw [e0] at h
    exact h.unique (G_deriv _ _ hw x)
  have e2 : G2 (gaussianReal 0 k) v = G2 (Measure.dirac 0) (k + v) := by
    funext x
    have h := G1_deriv (gaussianReal 0 k) v x
    rw [e1] at h
    exact h.unique (G1_deriv _ _ x)
  have e3 : G3 (gaussianReal 0 k) v x = G3 (Measure.dirac 0) (k + v) x := by
    have h := G2_deriv (gaussianReal 0 k) v x
    rw [e2] at h
    exact h.unique (G2_deriv _ _ x)
  rw [e3]
  unfold G3 T
  rw [integral_dirac]
  have := ph2_abs_le ((x - 0) / √((k + v : ℝ≥0) : ℝ))
  have h0 : 0 ≤ (√((k + v : ℝ≥0) : ℝ))⁻¹ := by positivity
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0]
  calc _ ≤ (√((k + v : ℝ≥0) : ℝ))⁻¹ * ((√((k + v : ℝ≥0) : ℝ))⁻¹ * ((√((k + v : ℝ≥0) : ℝ))⁻¹ * 2)) := by gcongr
    _ = _ := by ring

noncomputable def A : ℝ := ∫ x, |ph3 x|

lemma A_nonneg : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _

lemma T_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℝ) (hs : 0 < s) (x : ℝ) :
    ∫ u, ph2 ((x - u) / s) ∂ν = ∫ w, (s⁻¹ * ph3 ((x - w) / s)) * ν.real (Iic w) := by
  have hint : Integrable (fun w : ℝ => s⁻¹ * ph3 ((x - w) / s)) :=
    ((ph3_int.comp_div hs.ne').comp_sub_left x).const_mul _
  have h1 : ∀ u, ph2 ((x - u) / s) = ∫ w in Ioi u, s⁻¹ * ph3 ((x - w) / s) := by
    intro u
    have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := u) (m := 0) (f := fun w => -ph2 ((x - w) / s))
      (f' := fun w => s⁻¹ * ph3 ((x - w) / s)) (fun w _ => by
        have := ((ph2_deriv ((x - w) / s)).comp w (((hasDerivAt_id w).const_sub x).div_const s)).neg
        exact this.congr_deriv (by ring)) hint.integrableOn (by
        rw [← neg_zero]
        apply Tendsto.neg
        refine ph2_tendsto.comp ?_
        apply Tendsto.atBot_div_const hs
        exact tendsto_atBot_add_const_left _ x tendsto_neg_atTop_atBot)
    rw [this]; ring
  have h2 : ∀ u, ph2 ((x - u) / s) = ∫ w, (Ici u).indicator (fun w => s⁻¹ * ph3 ((x - w) / s)) w := by
    intro u
    rw [h1, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  simp_rw [h2]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    have : ∀ u : ℝ, (Ici u).indicator (fun w => s⁻¹ * ph3 ((x - w) / s)) w =
        (Iic w).indicator (fun _ => s⁻¹ * ph3 ((x - w) / s)) u := by
      intro u; simp [indicator]
    simp_rw [this]
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]
  · have hi : Integrable (fun p : ℝ × ℝ => s⁻¹ * ph3 ((x - p.2) / s)) (ν.prod volume) := hint.comp_snd ν
    have : (Function.uncurry fun u w : ℝ => (Ici u).indicator (fun w => s⁻¹ * ph3 ((x - w) / s)) w) =
        {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => s⁻¹ * ph3 ((x - p.2) / s)) := by
      funext p; simp [indicator, Function.uncurry]
    rw [this]
    exact hi.indicator (measurableSet_le measurable_fst measurable_snd)

lemma T_diff (ν ν' : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (v : ℝ≥0) (hv : 0 < v)
    (D : ℝ) (hD : ∀ x, |ν.real (Iic x) - ν'.real (Iic x)| ≤ D) (x : ℝ) :
    |T ν v x - T ν' v x| ≤ D * A := by
  have hs : 0 < √(v:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have hint : Integrable (fun w : ℝ => (√(v:ℝ))⁻¹ * ph3 ((x - w) / √v)) :=
    ((ph3_int.comp_div hs.ne').comp_sub_left x).const_mul _
  have hm : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun w : ℝ => ((√(v:ℝ))⁻¹ * ph3 ((x - w) / √v)) * ν.real (Iic w)) := by
    intro ν _
    have hmono : Monotone fun w => ν.real (Iic w) := fun a b hab => measureReal_mono (Iic_subset_Iic.2 hab)
    refine hint.mul_bdd (c := 1) hmono.measurable.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  unfold T
  rw [T_eq ν _ hs, T_eq ν' _ hs, ← integral_sub (hm ν) (hm ν')]
  have hA : ∫ w, |(√(v:ℝ))⁻¹ * ph3 ((x - w) / √v)| = A := by
    have e : ∀ w, |(√(v:ℝ))⁻¹ * ph3 ((x - w) / √v)| = (√(v:ℝ))⁻¹ * |ph3 ((x - w) / √v)| := by
      intro w; rw [abs_mul, abs_of_pos (inv_pos.2 hs)]
    simp_rw [e]
    rw [integral_const_mul, integral_sub_left_eq_self (fun w => |ph3 (w / √v)|),
      Measure.integral_comp_div (fun w => |ph3 w|), smul_eq_mul, abs_of_pos hs, A]
    field_simp
  rw [← hA, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hint.abs.const_mul D) (Eventually.of_forall fun w => ?_)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, mul_comm]
  gcongr
  exact hD w

lemma G3_bound (ν : Measure ℝ) [IsProbabilityMeasure ν] (k v : ℝ≥0) (hv : 0 < v)
    (D : ℝ) (hD : ∀ x, |ν.real (Iic x) - (gaussianReal 0 k).real (Iic x)| ≤ D) (x : ℝ) :
    |G3 ν v x| ≤ 2 * ((√((k + v : ℝ≥0) : ℝ))⁻¹) ^ 3 + D * A * ((√(v : ℝ))⁻¹) ^ 3 := by
  have h1 := G3_gauss k v hv x
  have h2 := T_diff ν (gaussianReal 0 k) v hv D hD x
  have h3 : G3 ν v x - G3 (gaussianReal 0 k) v x = (T ν v x - T (gaussianReal 0 k) v x) * ((√(v : ℝ))⁻¹) ^ 3 := by
    unfold G3; ring
  have h4 : |G3 ν v x - G3 (gaussianReal 0 k) v x| ≤ D * A * ((√(v : ℝ))⁻¹) ^ 3 := by
    rw [h3, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((√(v : ℝ))⁻¹) ^ 3)]
    gcongr
  calc |G3 ν v x| = |G3 (gaussianReal 0 k) v x + (G3 ν v x - G3 (gaussianReal 0 k) v x)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by gcongr

/-- one step of the Lindeberg exchange -/
lemma step1 (μ : Measure ℝ) [IsProbabilityMeasure μ] (h3 : Integrable (fun y => |y| ^ 3) μ)
    (h2 : Integrable (fun y => y ^ 2) μ) (h1 : Integrable (fun y => y) μ)
    (m1 : ∫ y, y ∂μ = 0) (m2 : ∫ y, y ^ 2 ∂μ = 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (v : ℝ≥0) (hv : 0 < v) (B : ℝ) (hB : ∀ x, |G3 ν v x| ≤ B) (z : ℝ) :
    |∫ y, G ν v (z - y) ∂μ - (G ν v z + G2 ν v z / 2)| ≤ B * ∫ y, |y| ^ 3 ∂μ := by
  have hc := G_cont ν v hv
  have i0 : Integrable (fun y => G ν v (z - y)) μ :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (G_nonneg _ _ _)]; exact G_le_one _ _ _)
  have i1 : Integrable (fun y => G ν v z + -y * G1 ν v z + y ^ 2 / 2 * G2 ν v z) μ :=
    ((integrable_const _).add (h1.neg.mul_const _)).add ((h2.div_const 2).mul_const _)
  have e : ∫ y, (G ν v z + -y * G1 ν v z + y ^ 2 / 2 * G2 ν v z) ∂μ = G ν v z + G2 ν v z / 2 := by
    rw [integral_add, integral_add, integral_mul_const, integral_mul_const, integral_neg, integral_div, m1, m2]
    · simp; ring
    · exact integrable_const _
    · exact h1.neg.mul_const _
    · exact (integrable_const _).add (h1.neg.mul_const _)
    · exact (h2.div_const 2).mul_const _
  rw [← e, ← integral_sub i0 i1, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h3.const_mul B) (Eventually.of_forall fun y => ?_)
  have := taylor3 _ _ _ _ B (G_deriv ν v hv) (G1_deriv ν v) (G2_deriv ν v) hB z (-y)
  rw [abs_neg] at this
  refine le_trans (le_of_eq ?_) this
  rw [Real.norm_eq_abs]; congr 1; simp only [sub_eq_add_neg]; ring
lemma ph_lip (a b : ℝ) : |Ph a - Ph b| ≤ |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Ph) (f' := ph) (C := 1) (s := univ)
    (fun x _ => (Ph_deriv x).hasDerivWithinAt) (fun x _ => by simpa using ph_abs_le x) convex_univ
    (mem_univ b) (mem_univ a)
  simpa using this

lemma gauss_sq (v : ℝ≥0) : Integrable (fun y => y ^ 2) (gaussianReal 0 v) ∧ ∫ y, y ^ 2 ∂gaussianReal 0 v = v := by
  have h := memLp_id_gaussianReal (μ := 0) (v := v) 2
  have h' : MemLp id 2 (gaussianReal 0 v) := by exact_mod_cast h
  refine ⟨by simpa using h'.integrable_sq, ?_⟩
  have := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simpa using integral_id_gaussianReal (μ := 0) (v := v))] at this
  simpa using this

lemma smooth_aux (f : ℝ → ℝ) (l : ℝ≥0) (hl : 0 < l) (D E a d e : ℝ) (hf : Measurable f)
    (hD : ∀ x, |f x| ≤ D) (hE : ∫ y, f (a - y) ∂(gaussianReal 0 (l ^ 2)) ≤ E)
    (hd : ∀ y : ℝ, |y| ≤ 2 * (l:ℝ) → d - e ≤ f (a - y)) (he : 0 ≤ e) (hE0 : 0 ≤ E) : d ≤ 4 / 3 * (E + e) + D / 3 := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  by_cases hde : d - e + D ≤ 0
  · nlinarith
  push Not at hde
  obtain ⟨hi, hq⟩ := gauss_sq (l ^ 2)
  have i1 : Integrable (fun y => f (a - y)) (gaussianReal 0 (l ^ 2)) :=
    Integrable.of_bound (hf.comp (by fun_prop)).aestronglyMeasurable D (Eventually.of_forall fun y => hD _)
  have i2 : Integrable (fun y => (d - e) - (d - e + D) / (4 * l ^ 2) * y ^ 2) (gaussianReal 0 (l ^ 2)) :=
    (integrable_const _).sub (hi.const_mul _)
  have hle : ∫ y, ((d - e) - (d - e + D) / (4 * l ^ 2) * y ^ 2) ∂(gaussianReal 0 (l ^ 2)) ≤
      ∫ y, f (a - y) ∂(gaussianReal 0 (l ^ 2)) := by
    refine integral_mono i2 i1 fun y => ?_
    simp only
    by_cases hy : |y| ≤ 2 * l
    · have := hd y hy
      have : 0 ≤ (d - e + D) / (4 * l ^ 2) * y ^ 2 := by positivity
      linarith
    · push Not at hy
      have h1 : 4 * (l:ℝ) ^ 2 ≤ y ^ 2 := by rw [← sq_abs y]; nlinarith
      have h2 : (d - e + D) ≤ (d - e + D) / (4 * l ^ 2) * y ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        gcongr
      have := (abs_le.1 (hD (a - y))).1
      linarith
  rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, hq] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, NNReal.coe_pow] at hle
  have : (d - e + D) / (4 * (l:ℝ) ^ 2) * l ^ 2 = (d - e + D) / 4 := by field_simp
  rw [this] at hle
  linarith

lemma smoothing (ν : Measure ℝ) [IsProbabilityMeasure ν] (n l : ℝ≥0) (hn : 0 < n) (hl : 0 < l) (E : ℝ)
    (hE : ∀ x, |G ν (l ^ 2) x - G (gaussianReal 0 n) (l ^ 2) x| ≤ E) (x : ℝ) :
    |ν.real (Iic x) - (gaussianReal 0 n).real (Iic x)| ≤ 2 * E + 8 * ((l:ℝ) / √(n:ℝ)) := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0)
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have mono : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], Monotone fun w => ν.real (Iic w) :=
    fun ν _ a b hab => measureReal_mono (Iic_subset_Iic.2 hab)
  set F := fun w => ν.real (Iic w) with hF
  set H := fun w => (gaussianReal 0 n).real (Iic w) with hH
  have mF : Monotone F := mono ν
  have mH : Monotone H := mono _
  have b1 : ∀ x, |F x - H x| ≤ 1 := by
    intro x
    have h1 : 0 ≤ F x := measureReal_nonneg
    have h2 : F x ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ H x := measureReal_nonneg
    have h4 : H x ≤ 1 := measureReal_le_one
    rw [abs_le]; constructor <;> linarith
  have bdd : BddAbove (range fun x => |F x - H x|) := ⟨1, by rintro _ ⟨x, rfl⟩; exact b1 x⟩
  set D := ⨆ x, |F x - H x| with hDdef
  have hD : ∀ x, |F x - H x| ≤ D := fun x => le_ciSup bdd x
  have lip : ∀ a b : ℝ, |a - b| ≤ 4 * (l:ℝ) → |H a - H b| ≤ 4 * ((l:ℝ) / √(n:ℝ)) := by
    intro a b hab
    simp only [hH]
    rw [gauss_cdf n hn, gauss_cdf n hn]
    refine (ph_lip _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hs, ← mul_div_assoc]
    gcongr
  have conv : ∀ a, ∫ y, (F (a - y) - H (a - y)) ∂(gaussianReal 0 (l ^ 2)) =
      G ν (l ^ 2) a - G (gaussianReal 0 n) (l ^ 2) a := by
    intro a
    have ii : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        Integrable (fun y => ν.real (Iic (a - y))) (gaussianReal 0 (l ^ 2)) := fun ν _ =>
      Integrable.of_bound ((mono ν).measurable.comp (by fun_prop)).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [integral_sub (ii ν) (ii _)]
    unfold G
    rw [Measure.conv_comm ν, Measure.conv_comm (gaussianReal 0 n), conv_cdf, conv_cdf]
  have he : 0 ≤ 4 * (l / √(n:ℝ)) := by positivity
  have main : ∀ x, |F x - H x| ≤ 4 / 3 * (E + 4 * ((l:ℝ) / √(n:ℝ))) + D / 3 := by
    intro x
    rw [abs_le']
    constructor
    · refine smooth_aux (fun w => F w - H w) l hl D E (x + 2 * l) _ _ (mF.measurable.sub mH.measurable) hD
        ?_ ?_ he hE0
      · rw [conv]; exact (abs_le.1 (hE _)).2
      · intro y hy
        have hy' := abs_le.1 hy
        have h1 : F x ≤ F (x + 2 * l - y) := mF (by linarith)
        have h2 := lip (x + 2 * l - y) x (by rw [abs_le]; constructor <;> linarith)
        have := (abs_le.1 h2).2
        linarith
    · refine smooth_aux (fun w => -(F w - H w)) l hl D E (x - 2 * l) _ _ (mF.measurable.sub mH.measurable).neg
        (fun w => by rw [abs_neg]; exact hD w) ?_ ?_ he hE0
      · rw [integral_neg, conv]; linarith [(abs_le.1 (hE (x - 2 * l))).1]
      · intro y hy
        have hy' := abs_le.1 hy
        have h1 : F (x - 2 * l - y) ≤ F x := mF (by linarith)
        have h2 := lip (x - 2 * l - y) x (by rw [abs_le]; constructor <;> linarith)
        have := (abs_le.1 h2).1
        linarith
  have hDle : D ≤ 4 / 3 * (E + 4 * ((l:ℝ) / √(n:ℝ))) + D / 3 := ciSup_le main
  have := hD x
  linarith

/-- convolution powers -/
noncomputable def cp (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => cp μ n ∗ μ

instance cp_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (cp μ n) := by
  induction n with
  | zero => unfold cp; infer_instance
  | succ n ih => unfold cp; infer_instance

lemma G_conv (ν μ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (v : ℝ≥0) (x : ℝ) :
    G (ν ∗ μ) v x = ∫ y, G ν v (x - y) ∂μ := by
  unfold G
  rw [Measure.conv_comm ν μ, Measure.conv_assoc, conv_cdf]

lemma G_gauss_shift (ν : Measure ℝ) [IsProbabilityMeasure ν] (v w : ℝ≥0) :
    G ν (w + v) = G (ν ∗ gaussianReal 0 w) v := by
  funext x
  unfold G
  rw [Measure.conv_assoc, gaussianReal_conv_gaussianReal, add_zero]

noncomputable def R : ℝ := ∫ y, |y| ^ 3 ∂(gaussianReal 0 1)

lemma gauss_abs3 : Integrable (fun y => |y| ^ 3) (gaussianReal 0 1) := by
  have h := memLp_id_gaussianReal (μ := 0) (v := 1) 3
  have h' : MemLp id 3 (gaussianReal 0 1) := by exact_mod_cast h
  simpa using h'.integrable_norm_pow (p := 3) (by norm_num)

lemma R_nonneg : 0 ≤ R := integral_nonneg fun _ => by positivity

/-- exchange of one summand for a Gaussian one -/
lemma step2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (h3 : Integrable (fun y => |y| ^ 3) μ)
    (h2 : Integrable (fun y => y ^ 2) μ) (h1 : Integrable (fun y => y) μ)
    (m1 : ∫ y, y ∂μ = 0) (m2 : ∫ y, y ^ 2 ∂μ = 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (k v : ℝ≥0) (hv : 0 < v)
    (D : ℝ) (hD : ∀ x, |ν.real (Iic x) - (gaussianReal 0 k).real (Iic x)| ≤ D) (z : ℝ) :
    |G (ν ∗ μ) v z - G ν (1 + v) z| ≤
      (2 * ((√((k + v : ℝ≥0) : ℝ))⁻¹) ^ 3 + D * A * ((√(v : ℝ))⁻¹) ^ 3) * (∫ y, |y| ^ 3 ∂μ + R) := by
  have hB := G3_bound ν k v hv D hD
  have a1 := step1 μ h3 h2 h1 m1 m2 ν v hv _ hB z
  have a2 := step1 (gaussianReal 0 1) gauss_abs3 (gauss_sq 1).1
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num))
    integral_id_gaussianReal (by simpa using (gauss_sq 1).2) ν v hv _ hB z
  rw [G_gauss_shift, G_conv, G_conv, mul_add]
  have := abs_sub_le (∫ y, G ν v (z - y) ∂μ) (G ν v z + G2 ν v z / 2) (∫ y, G ν v (z - y) ∂(gaussianReal 0 1))
  rw [abs_sub_comm (G ν v z + G2 ν v z / 2)] at this
  exact this.trans (add_le_add a1 a2)
lemma tele (t : ℝ) (ht : 1 ≤ t) : ((√t)⁻¹) ^ 3 ≤ 4 * ((√t)⁻¹ - (√(t + 1))⁻¹) := by
  have ha : 1 ≤ √t := Real.one_le_sqrt.2 ht
  have hb : √t ≤ √(t + 1) := Real.sqrt_le_sqrt (by linarith)
  have ha2 : √t ^ 2 = t := Real.sq_sqrt (by linarith)
  have hb2 : √(t + 1) ^ 2 = t + 1 := Real.sq_sqrt (by linarith)
  set a := √t
  set b := √(t + 1)
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hb3 : b ≤ 3 / 2 * a := by nlinarith
  have hd : (b - a) * (a + b) = 1 := by linear_combination hb2 - ha2
  have h1 : b * (a + b) ≤ 4 * a ^ 2 := by
    have q1 : b * a ≤ 3 / 2 * a * a := mul_le_mul_of_nonneg_right hb3 ha0.le
    have q2 : b * (a + b) = b * a + b ^ 2 := by ring
    have q3 : 3 / 2 * a * a = 3 / 2 * a ^ 2 := by ring
    rw [q2]; linarith
  have h2 : b ≤ 4 * a ^ 2 * (b - a) := by
    have : b = b * (a + b) * (b - a) := by rw [mul_assoc, mul_comm (a + b), hd, mul_one]
    calc b = b * (a + b) * (b - a) := this
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right h1; linarith
  have e : 4 * (a⁻¹ - b⁻¹) = (4 * a ^ 2 * (b - a)) / (a ^ 3 * b) := by field_simp
  have e' : (a⁻¹) ^ 3 = b / (a ^ 3 * b) := by field_simp
  rw [e, e']
  gcongr

lemma tele_sum (L : ℝ) (hL : 1 ≤ L) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((√((j:ℝ) + L ^ 2))⁻¹) ^ 3 ≤ 4 / L := by
  have h1 : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((√((j:ℝ) + L ^ 2))⁻¹) ^ 3 ≤
      4 * (L⁻¹ - (√((m:ℝ) + L ^ 2))⁻¹) := by
    intro m
    induction m with
    | zero => simp [Real.sqrt_sq (by linarith : 0 ≤ L)]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := tele ((m:ℝ) + L ^ 2) (by nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
      push_cast
      rw [show (m:ℝ) + 1 + L ^ 2 = m + L ^ 2 + 1 by ring]
      linarith
  refine (h1 n).trans ?_
  have : 0 ≤ (√((n:ℝ) + L ^ 2))⁻¹ := by positivity
  rw [div_eq_mul_inv]; linarith

noncomputable def C1 : ℝ := (2 + A) * (1 + R)
noncomputable def M0 : ℝ := 32 * C1
noncomputable def K0 : ℝ := 20 * C1 + 16 * M0

lemma C1_ge : 2 ≤ C1 := by unfold C1; nlinarith [A_nonneg, R_nonneg, mul_nonneg A_nonneg R_nonneg]

lemma cdf_diff_le_one (ν ν' : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (x : ℝ) :
    |ν.real (Iic x) - ν'.real (Iic x)| ≤ 1 := by
  have h1 : 0 ≤ ν.real (Iic x) := measureReal_nonneg
  have h2 : ν.real (Iic x) ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ ν'.real (Iic x) := measureReal_nonneg
  have h4 : ν'.real (Iic x) ≤ 1 := measureReal_le_one
  rw [abs_le]; constructor <;> linarith

lemma inv_sqrt_le (a b c : ℝ) (hb : 0 < b) (ha : 0 < a) (hc : 0 ≤ c) (h : a ≤ c ^ 2 * b) :
    (√b)⁻¹ ≤ c * (√a)⁻¹ := by
  have h1 : √a ≤ c * √b := by
    rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h
  have hb' := Real.sqrt_pos.2 hb
  have ha' := Real.sqrt_pos.2 ha
  rw [← div_eq_mul_inv, le_div_iff₀ ha', inv_mul_le_iff₀ hb']
  linarith

lemma keystep (μ : Measure ℝ) [IsProbabilityMeasure μ] (h3 : Integrable (fun y => |y| ^ 3) μ)
    (h2 : Integrable (fun y => y ^ 2) μ) (h1 : Integrable (fun y => y) μ)
    (m1 : ∫ y, y ∂μ = 0) (m2 : ∫ y, y ^ 2 ∂μ = 1) (ρ : ℝ) (hρ : ∫ y, |y| ^ 3 ∂μ = ρ) (hρ1 : 1 ≤ ρ)
    (K L : ℝ) (hK : 1 ≤ K) (hL1 : 1 ≤ L) (l : ℝ≥0) (hl : (l:ℝ) = L) (hl0 : 0 < l)
    (n : ℕ) (hn2 : 2 ≤ n) (k : ℕ) (hk : k < n)
    (ih : 1 ≤ k → ∀ x, |(cp μ k).real (Iic x) - (gaussianReal 0 (k:ℝ≥0)).real (Iic x)| ≤ K * ρ * (√(k:ℝ))⁻¹)
    (r : ℝ) (hr : r = (√(n:ℝ))⁻¹) (z : ℝ) :
    |G (cp μ (k + 1)) (((n - (k + 1) : ℕ) : ℝ≥0) + l ^ 2) z
      - G (cp μ k) (((n - k : ℕ) : ℝ≥0) + l ^ 2) z| ≤
      C1 * ρ * (5 * r ^ 3 + 2 * K * ρ * r * ((√(((n - 1 - k : ℕ):ℝ) + L ^ 2))⁻¹) ^ 3) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr0 : 0 < r := by rw [hr]; positivity
  obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - (k + 1), by omega⟩
  have e1 : k + 1 + j - (k + 1) = j := by omega
  have e2 : k + 1 + j - k = j + 1 := by omega
  have e3 : k + 1 + j - 1 - k = j := by omega
  rw [e1, e2, e3]
  have hv : 0 < (j:ℝ≥0) + l ^ 2 := by positivity
  have ev : (((j + 1 : ℕ) : ℝ≥0) + l ^ 2) = 1 + (j + l ^ 2) := by push_cast; ring
  rw [ev]
  have cv : (((j:ℝ≥0) + l ^ 2 : ℝ≥0) : ℝ) = (j:ℝ) + L ^ 2 := by push_cast; rw [hl]
  have ckv : (((k:ℝ≥0) + (j + l ^ 2) : ℝ≥0) : ℝ) = (k:ℝ) + j + L ^ 2 := by push_cast; rw [hl]; ring
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  set q := (√((j:ℝ) + L ^ 2))⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hp : (√((k:ℝ) + j + L ^ 2))⁻¹ ≤ r := by
    have := inv_sqrt_le (((k + 1 + j : ℕ)):ℝ) ((k:ℝ) + j + L ^ 2) 1 (by linarith) hn0 zero_le_one
      (by push_cast; linarith)
    rw [one_mul, ← hr] at this; exact this
  -- the bound on the distance for index k
  obtain ⟨D, hD, hDq⟩ : ∃ D : ℝ, (∀ x, |(cp μ k).real (Iic x) - (gaussianReal 0 (k:ℝ≥0)).real (Iic x)| ≤ D) ∧
      D * q ^ 3 ≤ 4 * r ^ 3 + 2 * K * ρ * r * q ^ 3 ∧ 0 ≤ D := by
    by_cases hc : k + 1 + j ≤ 2 * j
    · refine ⟨1, cdf_diff_le_one _ _, ?_, zero_le_one⟩
      have hc' : ((k + 1 + j : ℕ):ℝ) ≤ 2 * j := by exact_mod_cast hc
      have := inv_sqrt_le ((k + 1 + j : ℕ):ℝ) ((j:ℝ) + L ^ 2) (3 / 2) (by linarith) hn0 (by norm_num)
        (by linarith)
      rw [← hr, ← hq] at this
      have h5 : q ^ 3 ≤ (3 / 2 * r) ^ 3 := by gcongr
      have h6 : 0 ≤ 2 * K * ρ * r * q ^ 3 := by positivity
      have h7 : (3 / 2 * r) ^ 3 = 27 / 8 * r ^ 3 := by ring
      have h8 := pow_pos hr0 3
      linarith
    · have hk1 : 1 ≤ k := by omega
      have hc' : ((k + 1 + j : ℕ):ℝ) ≤ 4 * k := by
        have : k + 1 + j ≤ 4 * k := by omega
        exact_mod_cast this
      refine ⟨K * ρ * (√(k:ℝ))⁻¹, ih hk1, ?_, by positivity⟩
      have := inv_sqrt_le ((k + 1 + j : ℕ):ℝ) (k:ℝ) 2 (by exact_mod_cast hk1) hn0 (by norm_num)
        (by linarith)
      rw [← hr] at this
      have h5 : K * ρ * (√(k:ℝ))⁻¹ * q ^ 3 ≤ K * ρ * (2 * r) * q ^ 3 := by gcongr
      have h6 : 0 < r ^ 3 := by positivity
      have h7 : K * ρ * (2 * r) * q ^ 3 = 2 * K * ρ * r * q ^ 3 := by ring
      linarith
  have h := step2 μ h3 h2 h1 m1 m2 (cp μ k) k (j + l ^ 2) hv D hD z
  rw [ckv, cv, hρ, ← hq] at h
  refine h.trans ?_
  have hA := A_nonneg
  have hR := R_nonneg
  have g1 : ρ + R ≤ (1 + R) * ρ := by nlinarith
  have g2 : 2 * ((√((k:ℝ) + j + L ^ 2))⁻¹) ^ 3 + D * A * q ^ 3 ≤
      (2 + A) * (5 * r ^ 3 + 2 * K * ρ * r * q ^ 3) := by
    have g3 : ((√((k:ℝ) + j + L ^ 2))⁻¹) ^ 3 ≤ r ^ 3 := by gcongr
    have g4 : D * A * q ^ 3 ≤ A * (4 * r ^ 3 + 2 * K * ρ * r * q ^ 3) := by
      rw [mul_comm D A, mul_assoc]; exact mul_le_mul_of_nonneg_left hDq.1 hA
    have g5 : 0 ≤ 2 * K * ρ * r * q ^ 3 := by positivity
    have g6 : 0 < r ^ 3 := by positivity
    have g8 := mul_nonneg hA g6.le
    generalize 2 * K * ρ * r * q ^ 3 = Q at *
    generalize r ^ 3 = P' at *
    have g9 : (2 + A) * (5 * P' + Q) = 10 * P' + 2 * Q + 5 * (A * P') + A * Q := by ring
    have g10 : A * (4 * P' + Q) = 4 * (A * P') + A * Q := by ring
    rw [g9]; rw [g10] at g4
    linarith
  have g7 : 0 ≤ (2 + A) * (5 * r ^ 3 + 2 * K * ρ * r * q ^ 3) := by positivity
  calc _ ≤ ((2 + A) * (5 * r ^ 3 + 2 * K * ρ * r * q ^ 3)) * ((1 + R) * ρ) := by
        apply mul_le_mul g2 g1 (by linarith) g7
    _ = _ := by unfold C1; ring

theorem BE1 (μ : Measure ℝ) [IsProbabilityMeasure μ] (h3 : Integrable (fun y => |y| ^ 3) μ)
    (h2 : Integrable (fun y => y ^ 2) μ) (h1 : Integrable (fun y => y) μ)
    (m1 : ∫ y, y ∂μ = 0) (m2 : ∫ y, y ^ 2 ∂μ = 1) (ρ : ℝ) (hρ : ∫ y, |y| ^ 3 ∂μ = ρ) (hρ1 : 1 ≤ ρ) :
    ∀ n : ℕ, 1 ≤ n → ∀ x, |(cp μ n).real (Iic x) - (gaussianReal 0 (n:ℝ≥0)).real (Iic x)| ≤ K0 * ρ * (√(n:ℝ))⁻¹ := by
  have hC := C1_ge
  have hM : 1 ≤ M0 := by unfold M0; linarith
  have hK : 1 ≤ K0 := by unfold K0; linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn1 x
  rcases hn1.eq_or_lt with rfl | hn2
  · refine (cdf_diff_le_one _ _ x).trans ?_
    have := one_le_mul_of_one_le_of_one_le hK hρ1
    simpa using this
  have hn2' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0:ℝ) < n := by linarith
  have hL1 : 1 ≤ M0 * ρ := one_le_mul_of_one_le_of_one_le hM hρ1
  obtain ⟨l, hl⟩ : ∃ l : ℝ≥0, (l:ℝ) = M0 * ρ := ⟨⟨M0 * ρ, by linarith⟩, rfl⟩
  have hl0 : 0 < l := by rw [← NNReal.coe_pos, hl]; linarith
  set r := (√(n:ℝ))⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr2 : n * r ^ 2 = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt hn0.le]; field_simp
  have key : ∀ k ∈ Finset.range n, ∀ z, |G (cp μ (k + 1)) (((n - (k + 1) : ℕ) : ℝ≥0) + l ^ 2) z
      - G (cp μ k) (((n - k : ℕ) : ℝ≥0) + l ^ 2) z| ≤
      C1 * ρ * (5 * r ^ 3 + 2 * K0 * ρ * r * ((√(((n - 1 - k : ℕ):ℝ) + (M0 * ρ) ^ 2))⁻¹) ^ 3) := by
    intro k hk z
    have hk' := Finset.mem_range.1 hk
    exact keystep μ h3 h2 h1 m1 m2 ρ hρ hρ1 K0 (M0 * ρ) hK hL1 l hl hl0 n hn2 k hk' (ih k hk') r hr z
  -- telescoping
  have tot : ∀ z, |G (cp μ n) (l ^ 2) z - G (gaussianReal 0 (n:ℝ≥0)) (l ^ 2) z| ≤
      C1 * ρ * (5 * r + 2 * K0 * ρ * r * (4 / (M0 * ρ))) := by
    intro z
    have e0 : G (gaussianReal 0 (n:ℝ≥0)) (l ^ 2) = G (cp μ 0) (((n - 0 : ℕ) : ℝ≥0) + l ^ 2) := by
      rw [G_gauss_shift]; simp [cp]
    have en : G (cp μ n) (l ^ 2) = G (cp μ n) (((n - n : ℕ) : ℝ≥0) + l ^ 2) := by simp
    rw [e0, en, ← Finset.sum_range_sub (fun k => G (cp μ k) (((n - k : ℕ) : ℝ≥0) + l ^ 2) z)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk => key k hk z).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum (f := fun k => ((√(((n - 1 - k : ℕ):ℝ) + (M0 * ρ) ^ 2))⁻¹) ^ 3),
      Finset.sum_range_reflect (fun j => ((√((j:ℝ) + (M0 * ρ) ^ 2))⁻¹) ^ 3) n]
    have := tele_sum (M0 * ρ) hL1 n
    have hs : ∑ _k ∈ Finset.range n, 5 * r ^ 3 = 5 * r := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linear_combination 5 * r * hr2
    rw [hs]
    gcongr
  have fin := smoothing (cp μ n) (n:ℝ≥0) l (by exact_mod_cast hn1) hl0 _ tot x
  refine fin.trans (le_of_eq ?_)
  rw [hl]
  have hM0 : M0 ≠ 0 := by linarith
  have e : ((n:ℝ≥0):ℝ) = n := by simp
  rw [e, div_eq_mul_inv (M0 * ρ) (√(n:ℝ)), ← hr]
  have e2 : C1 * ρ * (5 * r + 2 * K0 * ρ * r * (4 / (M0 * ρ))) = ρ * r * (5 * C1 + 8 * K0 * (C1 / M0)) := by
    field_simp
    ring
  have e3 : C1 / M0 = 1 / 32 := by unfold M0; field_simp
  rw [e2, e3]
  unfold K0; ring

lemma sum_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ) :
    ∀ (n : ℕ) (Y : Fin n → Ω → ℝ), iIndepFun Y P → (∀ i, AEMeasurable (Y i) P) → (∀ i, P.map (Y i) = μ) →
      P.map (fun ω => ∑ i, Y i ω) = cp μ n := by
  intro n
  induction n with
  | zero => intro Y _ _ _; simp [cp]
  | succ n ih =>
    intro Y hY hm hl
    have h1 := ih (fun i => Y i.castSucc) (hY.precomp (Fin.castSucc_injective n)) (fun i => hm _) (fun i => hl _)
    have h2 : IndepFun (fun ω => ∑ i : Fin n, Y i.castSucc ω) (Y (Fin.last n)) P := by
      have := hY.indepFun_finsetSum_of_notMem₀ hm (s := Finset.univ.map Fin.castSuccEmb) (i := Fin.last n)
        (by simp [Fin.ext_iff, Fin.val_last]; intro x; exact x.2.ne)
      convert this using 1
      funext ω; simp
    have h3 := h2.map_add_eq_map_conv_map₀' (Finset.aemeasurable_fun_sum _ fun i _ => hm _) (hm _)
      (@IsFiniteMeasure.toSigmaFinite _ _ _ (Measure.isFiniteMeasure_map P _)) (@IsFiniteMeasure.toSigmaFinite _ _ _ (Measure.isFiniteMeasure_map P _))
    simp_rw [Fin.sum_univ_castSucc]
    rw [cp, ← h1, ← hl (Fin.last n)]
    exact h3

end OMA.P_mo_154666_c2

open OMA.P_mo_154666_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_154666_c2.main := by
  refine ⟨K0, by have := C1_ge; unfold K0 M0; linarith, ?_⟩
  intro Ω _ P _ X m σ ρ hind hid hX hm hσ hρ hσ0 n hn x
  have s0 := hσ0 n
  let i0 : Fin n := ⟨0, hn⟩
  let g : ℝ → ℝ := fun t => (t - m n) / σ n
  have hg : Measurable g := by fun_prop
  have hXm : ∀ i, AEMeasurable (X n i) P := fun i => (hX n i).aestronglyMeasurable.aemeasurable
  have hYm : ∀ i, AEMeasurable (fun ω => g (X n i ω)) P := fun i => hg.comp_aemeasurable (hXm i)
  set ν := P.map (fun ω => g (X n i0 ω)) with hν
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hYm i0)
  have hL : MemLp (fun ω => g (X n i0 ω)) 3 P := by
    have := ((hX n i0).sub (memLp_const (m n))).const_mul (σ n)⁻¹
    refine this.ae_eq (Eventually.of_forall fun ω => ?_)
    simp [g]; ring
  have law := sum_law P ν n (fun i ω => g (X n i ω)) (hind n |>.comp (fun _ => g) fun _ => hg) hYm
    (fun i => ((hid n i i0).comp hg).map_eq)
  have a3 : Integrable (fun y => |y| ^ 3) ν := by
    rw [hν, integrable_map_measure (by fun_prop) (hYm i0)]
    simpa [Function.comp_def] using hL.integrable_norm_pow (p := 3) (by norm_num)
  have a2 : Integrable (fun y => y ^ 2) ν := by
    rw [hν, integrable_map_measure (by fun_prop) (hYm i0)]
    exact (hL.mono_exponent (p := 2) (by norm_num)).integrable_sq
  have a1 : Integrable (fun y => y) ν := by
    rw [hν, integrable_map_measure (by fun_prop) (hYm i0)]
    exact hL.integrable (by norm_num)
  have b1 : ∫ y, y ∂ν = 0 := by
    rw [hν, integral_map (hYm i0) (by fun_prop)]
    simp only [g]
    rw [integral_div, integral_sub ((hX n i0).integrable (by norm_num)) (integrable_const _), hm n i0]
    simp
  have b2 : ∫ y, y ^ 2 ∂ν = 1 := by
    rw [hν, integral_map (hYm i0) (by fun_prop)]
    simp only [g, div_pow]
    rw [integral_div, hσ n i0]
    field_simp
  have b3 : ∫ y, |y| ^ 3 ∂ν = ρ n / σ n ^ 3 := by
    rw [hν, integral_map (hYm i0) (by fun_prop)]
    simp only [g, abs_div, div_pow, abs_of_pos s0]
    rw [integral_div, hρ n i0]
  have b4 : 1 ≤ ρ n / σ n ^ 3 := by
    rw [← b3]
    have : ∫ y, y ^ 2 ∂ν ≤ ∫ y, (1 / 3 + 2 / 3 * |y| ^ 3) ∂ν := by
      refine integral_mono a2 ((integrable_const _).add (a3.const_mul _)) fun y => ?_
      simp only
      rw [← sq_abs]
      nlinarith [abs_nonneg y, mul_nonneg (sq_nonneg (|y| - 1)) (by positivity : 0 ≤ 2 * |y| + 1)]
    rw [b2, integral_add (integrable_const _) (a3.const_mul _), integral_const_mul] at this
    simp at this
    linarith
  have be := BE1 ν a3 a2 a1 b1 b2 _ b3 b4 n hn (√n * x)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n:ℝ) := Real.sqrt_pos.2 hn0
  rw [gauss_cdf _ (by exact_mod_cast hn)] at be
  have ex : √(n:ℝ) * x / √((n:ℝ≥0):ℝ) = x := by
    rw [NNReal.coe_natCast]; field_simp
  rw [ex, ← law, measureReal_def, Measure.map_apply_of_aemeasurable
    (Finset.aemeasurable_fun_sum _ fun i _ => hYm i) measurableSet_Iic, ← measureReal_def] at be
  have es : (fun ω => ∑ i, g (X n i ω)) ⁻¹' Iic (√(n:ℝ) * x) =
      {ω | ((∑ i, X n i ω) - n * m n) / (√n * σ n) ≤ x} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, g]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, div_le_iff₀ s0, div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show √(n:ℝ) * x * σ n = x * (√(n:ℝ) * σ n) by ring]
  rw [es] at be
  rw [cdf_eq_real]
  refine be.trans (le_of_eq ?_)
  field_simp
