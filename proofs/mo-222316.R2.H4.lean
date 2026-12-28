import OMAReductions.R_mo_222316_R2

/-!
# Deduction of MathOverflow 222316 from the Logarithmic Brunn–Minkowski Theorem

Credits:
- Compact `C¹` radial cutoff and scalar-dilation equivalence adapted under Apache-2.0 from
  `OMAReductions.R_mo_222316_R1_H2_R1` (`agent_theoretical` & `agent_independent`).
- Origin-shift rescaling adapted under Apache-2.0 from `OMAReductions.R_mo_222316_R1` (`@bigdegenenergy`).
- Compact body construction `K_M(u) ⊆ ℝ^(n+2M+2)`, Hahn–Banach separation, Fubini slicing, and DCT
  limit `M → ∞` written for `mo-222316.R2` by `@laurilehtinen` (W2).
-/

namespace Mo222316H4

open OMA.S_mo_222316 MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace NNReal BigOperators Pointwise

section Cutoff

variable {n : ℕ}

private noncomputable def chi (R : ℝ) (x : E n) : ℝ :=
  (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2

private lemma posSq_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · rw [max_eq_right hn.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with y hy
    simp [max_eq_right (le_of_lt (show y < 0 from hy))]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] (0 : ℝ)) (𝓝 (2 * max 0 0)) := by
      have h₀ : Continuous (fun t : ℝ => max t 0) := by fun_prop
      rw [max_self, mul_zero]
      exact (show Tendsto (fun t : ℝ => max t 0) (𝓝 0) (𝓝 (max 0 0)) from
        h₀.continuousAt).mono_left nhdsWithin_le_nhds |>.mono_right (by simp)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, max_self, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_eq_mul]
    rcases le_total t 0 with ht' | ht'
    · simp [max_eq_right ht']
    · rw [max_eq_left ht', sq, ← mul_assoc, inv_mul_cancel₀ (show t ≠ 0 from ht), one_mul]
  · rw [max_eq_left hp.le]
    have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with y hy
    simp [max_eq_left (le_of_lt (show 0 < y from hy))]

private lemma chi_c1 (R : ℝ) : ContDiff ℝ 1 (chi (n := n) R) := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => (max t 0) ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (posSq_deriv x).differentiableAt, ?_⟩
    rw [show deriv (fun t : ℝ => (max t 0) ^ 2) = fun t => 2 * max t 0 from
      funext fun x => (posSq_deriv x).deriv]
    fun_prop
  exact hc.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

private lemma chi_zero {R : ℝ} (hR : 0 < R) {x : E n} (hx : R ≤ ‖x‖) : chi R x = 0 := by
  have ha : 1 ≤ ‖x‖ ^ 2 / R ^ 2 := (one_le_div (by positivity)).mpr (by gcongr)
  simp [chi, max_eq_right (sub_nonpos.mpr ha)]

private noncomputable def M (f g : E n → ℝ) : ℝ :=
  (∫ x, rad f x * rad g x) * (∫ x, f x * g x) -
  (∫ x, rad f x * g x) * (∫ x, rad g x * f x)

private lemma cutoff_rad {f : E n → ℝ} (hf : ContDiff ℝ 1 f) (x : E n) :
    HasDerivAt (fun t : ℝ => f (t • x)) (rad f x) 1 := by
  have hd := ((hf.differentiable one_ne_zero).differentiableAt (x := (1 : ℝ) • x)).hasFDerivAt
  have hs := hd.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).smul_const x)
  simpa only [one_smul, rad, inner_gradient_left, Function.comp_def] using hs

private lemma chi_rad (R : ℝ) (x : E n) :
    rad (chi R) x = -4 * (‖x‖ ^ 2 / R ^ 2) * max (1 - ‖x‖ ^ 2 / R ^ 2) 0 := by
  have hs : HasDerivAt (fun t : ℝ => 1 - ‖t • x‖ ^ 2 / R ^ 2)
      (-(2 * ‖x‖ ^ 2 / R ^ 2)) 1 := by
    simpa only [one_smul, real_inner_self_eq_norm_sq] using
      ((((hasDerivAt_id' (1 : ℝ)).smul_const x).norm_sq).div_const (R ^ 2)).const_sub 1
  have ht := (posSq_deriv _).comp 1 hs
  have hh := (cutoff_rad (chi_c1 R) x).unique ht
  rw [hh]
  simp only [one_smul]
  ring

private lemma chi_prod_rad {g : E n → ℝ} (hg : ContDiff ℝ 1 g) (R : ℝ) (x : E n) :
    rad (fun z => g z * chi R z) x = rad g x * chi R x + g x * rad (chi R) x := by
  have h := (cutoff_rad (hg.mul (chi_c1 R)) x).unique
    ((cutoff_rad hg x).mul (cutoff_rad (chi_c1 R) x))
  simpa only [one_smul] using h

private lemma cutoff_bounds (R : ℝ) (x : E n) :
    ‖chi R x‖ ≤ 1 ∧ ‖rad (chi R) x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, chi_rad]
  unfold chi
  generalize he : ‖x‖ ^ 2 / R ^ 2 = a
  have ha : 0 ≤ a := by rw [← he]; positivity
  rcases le_total a 1 with h | h
  · rw [max_eq_left (by linarith : 0 ≤ 1 - a), abs_of_nonneg (sq_nonneg _), abs_le]
    constructor
    · nlinarith
    · constructor <;> nlinarith [sq_nonneg (2 * a - 1)]
  · simp [max_eq_right (sub_nonpos.mpr h)]

private lemma cutoff_point (x : E n) :
    Tendsto (fun R : ℝ => chi R x) atTop (𝓝 1) ∧
    Tendsto (fun R : ℝ => rad (chi R) x) atTop (𝓝 0) := by
  have hv : Tendsto (fun R : ℝ => ‖x‖ ^ 2 / R ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0), mul_zero]
      using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (‖x‖ ^ 2)
  have hc : Tendsto (fun R : ℝ => max (1 - ‖x‖ ^ 2 / R ^ 2) 0) atTop (𝓝 1) := by
    simpa only [sub_zero, max_eq_left zero_le_one]
      using (hv.const_sub 1).max (tendsto_const_nhds (x := (0 : ℝ)))
  constructor
  · simpa only [chi, one_pow] using hc.pow 2
  · simp_rw [chi_rad]
    simpa only [mul_zero, zero_mul] using (hv.const_mul (-4)).mul hc

private lemma cutoff_integrals {u v : E n → ℝ} (hu : Integrable u) (hv : Integrable v) :
    Tendsto (fun R : ℝ => ∫ x, u x * chi R x + v x * rad (chi R) x)
      atTop (𝓝 (∫ x, u x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖u x‖ + ‖v x‖)
  · refine Eventually.of_forall fun R => ?_
    have h1 : Continuous (chi (n := n) R) := (chi_c1 _).continuous
    have h2 : Continuous (rad (chi (n := n) R)) := by
      simp_rw [show rad (chi (n := n) R) = _ from funext (chi_rad (n := n) R)]
      fun_prop
    exact (hu.aestronglyMeasurable.mul h1.aestronglyMeasurable).add
      (hv.aestronglyMeasurable.mul h2.aestronglyMeasurable)
  · refine Eventually.of_forall fun R => Eventually.of_forall fun x => ?_
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (cutoff_bounds R x).1)
      (mul_le_of_le_one_right (norm_nonneg _) (cutoff_bounds R x).2)
  · exact hu.norm.add hv.norm
  · refine Eventually.of_forall fun x => ?_
    obtain ⟨h1, h2⟩ := cutoff_point x
    simpa only [mul_one, mul_zero, add_zero] using
      (h1.const_mul (u x)).add (h2.const_mul (v x))

private lemma cutoff_simple {u : E n → ℝ} (hu : Integrable u) :
    Tendsto (fun R : ℝ => ∫ x, u x * chi R x)
      atTop (𝓝 (∫ x, u x)) := by
  simpa only [Pi.zero_apply, zero_mul, add_zero] using
    cutoff_integrals hu (integrable_zero (E n) ℝ volume)

private lemma cutoff_limit (f g : E n → ℝ)
    (hg : ContDiff ℝ 1 g)
    (h1 : Integrable fun x => f x * g x)
    (h2 : Integrable fun x => rad f x * g x)
    (h3 : Integrable fun x => rad g x * f x)
    (h4 : Integrable fun x => rad f x * rad g x) :
    Tendsto (fun R : ℝ => M f (fun x => g x * chi R x)) atTop (𝓝 (M f g)) := by
  have h31 : Integrable (fun x => g x * f x) := by
    simpa only [mul_comm] using h1
  have h := ((cutoff_integrals h4 h2).mul (cutoff_simple h1)).sub
    ((cutoff_simple h2).mul (cutoff_integrals h3 h31))
  unfold M
  simp_rw [chi_prod_rad hg]
  simpa only [mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm] using h

end Cutoff

/-! ## Section 2: Compact scalar-dilation limit via first differences (Module B) -/

section ScaleLimit

variable {n : ℕ}

private noncomputable def J (f b : E n → ℝ) (u : ℝ) : ℝ :=
  ∫ x, f x * b (Real.exp u • x)

private noncomputable def I (f b : E n → ℝ) (s t : ℝ) : ℝ :=
  ∫ x, f (Real.exp s • x) * b (Real.exp t • x)

private lemma I_eq_exp_mul_J (f b : E n → ℝ) (s t : ℝ) :
    I f b s t = Real.exp (-(n : ℝ) * s) * J f b (t - s) := by
  unfold I J
  have hfun : (fun x : E n => f (Real.exp s • x) * b (Real.exp t • x)) =
      fun x : E n => (fun y : E n => f y * b (Real.exp (t - s) • y)) (Real.exp s • x) := by
    ext x
    simp only [smul_smul, ← Real.exp_add, sub_add_cancel]
  rw [hfun, Measure.integral_comp_smul volume (fun y : E n => f y * b (Real.exp (t - s) • y))
    (Real.exp s)]
  rw [finrank_euclideanSpace_fin, smul_eq_mul]
  congr 1
  rw [← Real.exp_nat_mul, ← Real.exp_neg, abs_of_pos (Real.exp_pos _), neg_mul]

private lemma continuous_rad {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (rad φ) := by
  have heq : rad φ = fun x => fderiv ℝ φ x x := by
    ext x
    exact inner_gradient_left
  rw [heq]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_id

private lemma hasDerivAt_exp_smul {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (Real.exp s • x)) (rad φ (Real.exp t • x)) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp s • x) (Real.exp t • x) t :=
    (Real.hasDerivAt_exp t).smul_const x
  have h2 : HasFDerivAt φ (fderiv ℝ φ (Real.exp t • x)) (Real.exp t • x) :=
    (hφ.differentiable one_ne_zero (Real.exp t • x)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt t h1
  rwa [← inner_gradient_left] at h3

private lemma tendsto_diffQuot_exp_smul {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E n) :
    Tendsto (fun h : ℝ => (φ (Real.exp h • x) - φ x) / h) (𝓝[>] 0) (𝓝 (rad φ x)) := by
  have h0 := (hasDerivAt_exp_smul hφ x 0).tendsto_slope_zero_right
  simp only [zero_add, Real.exp_zero, one_smul, smul_eq_mul] at h0
  simpa only [div_eq_inv_mul] using h0

private lemma exists_bound_diffQuot_on_closedBall {φ : E n → ℝ} {R : ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Metric.closedBall (0 : E n) R, ∀ h : ℝ, 0 < h → h ≤ 1 →
        |(φ (Real.exp h • x) - φ x) / h| ≤ C := by
  have hK : IsCompact (Metric.closedBall (0 : E n) (Real.exp 1 * R)) := isCompact_closedBall _ _
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn (continuous_rad hφ).continuousOn
  refine ⟨max C' 0, le_max_right _ _, fun x hx h hh hh1 => ?_⟩
  have hcont : ContinuousOn (fun s : ℝ => φ (Real.exp s • x)) (Set.Icc 0 h) :=
    (hφ.continuous.comp (Real.continuous_exp.smul continuous_const)).continuousOn
  have hderiv : ∀ s ∈ Set.Ioo 0 h,
      HasDerivAt (fun s : ℝ => φ (Real.exp s • x)) (rad φ (Real.exp s • x)) s :=
    fun s _ => hasDerivAt_exp_smul hφ x s
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hh hcont hderiv
  rw [Real.exp_zero, one_smul, sub_zero] at hslope
  rw [← hslope]
  have hcx : Real.exp c • x ∈ Metric.closedBall (0 : E n) (Real.exp 1 * R) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hc1 : Real.exp c ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_trans (le_of_lt hc.2) hh1)
    exact mul_le_mul hc1 hxR (norm_nonneg x) (Real.exp_nonneg _)
  have hbd := hC' (Real.exp c • x) hcx
  rw [Real.norm_eq_abs] at hbd
  exact le_trans hbd (le_max_left _ _)

private lemma exists_bound_on_closedBall {φ : E n → ℝ} {R : ℝ} (hφ : Continuous φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall (0 : E n) R, |φ x| ≤ C := by
  obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max C' 0, le_max_right _ _, fun x hx => ?_⟩
  have hbd := hC' x hx
  rw [Real.norm_eq_abs] at hbd
  exact le_trans hbd (le_max_left _ _)

private lemma integrable_of_cont_supp_closedBall {φ : E n → ℝ} {R : ℝ}
    (hcont : Continuous φ) (hsupp : ∀ x : E n, R ≤ ‖x‖ → φ x = 0) : Integrable φ := by
  apply hcont.integrable_of_hasCompactSupport
  rw [HasCompactSupport]
  apply (isCompact_closedBall (0 : E n) R).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hx (hsupp x (le_of_lt hlt))

private lemma b_exp_zero_of_ge {b : E n → ℝ} {R h : ℝ} (hh : 0 ≤ h)
    (hsupp : ∀ x : E n, R ≤ ‖x‖ → b x = 0) {x : E n} (hx : R ≤ ‖x‖) :
    b (Real.exp h • x) = 0 := by
  apply hsupp
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have he1 : (1 : ℝ) ≤ Real.exp h := Real.one_le_exp hh
  nlinarith [norm_nonneg x]

private lemma det_identity_of_pos {f b : E n → ℝ} {R h : ℝ} (hh : 0 < h)
    (hf : ContDiff ℝ 1 f) (hb : ContDiff ℝ 1 b)
    (hsupp : ∀ x : E n, R ≤ ‖x‖ → b x = 0) :
    ((J f b 0) ^ 2 - J f b h * J f b (-h)) / h ^ 2 =
      Real.exp ((n : ℝ) * h) *
        ((∫ x, ((f (Real.exp h • x) - f x) / h) * ((b (Real.exp h • x) - b x) / h)) *
            (∫ x, f x * b x) -
          (∫ x, ((f (Real.exp h • x) - f x) / h) * b x) *
            (∫ x, f x * ((b (Real.exp h • x) - b x) / h))) := by
  have hf_cont : Continuous f := hf.continuous
  have hb_cont : Continuous b := hb.continuous
  have hf_h_cont : Continuous (fun x : E n => f (Real.exp h • x)) :=
    hf_cont.comp (continuous_const_smul (Real.exp h))
  have hb_h_cont : Continuous (fun x : E n => b (Real.exp h • x)) :=
    hb_cont.comp (continuous_const_smul (Real.exp h))
  have hI00 : Integrable (fun x : E n => f x * b x) :=
    integrable_of_cont_supp_closedBall (hf_cont.mul hb_cont)
      (fun x hx => by rw [hsupp x hx, mul_zero])
  have hIh0 : Integrable (fun x : E n => f (Real.exp h • x) * b x) :=
    integrable_of_cont_supp_closedBall (hf_h_cont.mul hb_cont)
      (fun x hx => by rw [hsupp x hx, mul_zero])
  have hI0h : Integrable (fun x : E n => f x * b (Real.exp h • x)) :=
    integrable_of_cont_supp_closedBall (hf_cont.mul hb_h_cont)
      (fun x hx => by rw [b_exp_zero_of_ge (le_of_lt hh) hsupp hx, mul_zero])
  have hIhh : Integrable (fun x : E n => f (Real.exp h • x) * b (Real.exp h • x)) :=
    integrable_of_cont_supp_closedBall (hf_h_cont.mul hb_h_cont)
      (fun x hx => by rw [b_exp_zero_of_ge (le_of_lt hh) hsupp hx, mul_zero])
  have hB : (∫ x, ((f (Real.exp h • x) - f x) / h) * b x) =
      (I f b h 0 - I f b 0 0) / h := by
    have heq : (fun x : E n => ((f (Real.exp h • x) - f x) / h) * b x) =
        fun x => (1 / h) * (f (Real.exp h • x) * b x - f x * b x) := by
      ext x; ring
    rw [heq, integral_const_mul, integral_sub hIh0 hI00]
    simp only [I, Real.exp_zero, one_smul]
    ring
  have hC : (∫ x, f x * ((b (Real.exp h • x) - b x) / h)) =
      (I f b 0 h - I f b 0 0) / h := by
    have heq : (fun x : E n => f x * ((b (Real.exp h • x) - b x) / h)) =
        fun x => (1 / h) * (f x * b (Real.exp h • x) - f x * b x) := by
      ext x; ring
    rw [heq, integral_const_mul, integral_sub hI0h hI00]
    simp only [I, Real.exp_zero, one_smul]
    ring
  have hA : (∫ x, ((f (Real.exp h • x) - f x) / h) * ((b (Real.exp h • x) - b x) / h)) =
      (I f b h h - I f b h 0 - I f b 0 h + I f b 0 0) / h ^ 2 := by
    have heq : (fun x : E n => ((f (Real.exp h • x) - f x) / h) *
        ((b (Real.exp h • x) - b x) / h)) =
        fun x => (1 / h ^ 2) *
          (((f (Real.exp h • x) * b (Real.exp h • x) - f (Real.exp h • x) * b x) -
            f x * b (Real.exp h • x)) + f x * b x) := by
      ext x; ring
    have h12 : Integrable (fun x : E n =>
        f (Real.exp h • x) * b (Real.exp h • x) - f (Real.exp h • x) * b x) :=
      hIhh.sub hIh0
    have h123 : Integrable (fun x : E n =>
        (f (Real.exp h • x) * b (Real.exp h • x) - f (Real.exp h • x) * b x) -
          f x * b (Real.exp h • x)) :=
      h12.sub hI0h
    rw [heq, integral_const_mul, integral_add h123 hI00, integral_sub h12 hI0h,
      integral_sub hIhh hIh0]
    simp only [I, Real.exp_zero, one_smul]
    ring
  have h00_eq : (∫ x, f x * b x) = I f b 0 0 := by
    simp only [I, Real.exp_zero, one_smul]
  rw [hA, hB, hC, h00_eq]
  rw [I_eq_exp_mul_J f b h h, I_eq_exp_mul_J f b h 0,
    I_eq_exp_mul_J f b 0 h, I_eq_exp_mul_J f b 0 0]
  simp only [sub_self, zero_sub, sub_zero, mul_zero, Real.exp_zero, one_mul]
  have hne : h ≠ 0 := ne_of_gt hh
  have hexp_mul : Real.exp ((n : ℝ) * h) * Real.exp (-(n : ℝ) * h) = 1 := by
    rw [← Real.exp_add]
    have : (n : ℝ) * h + -(n : ℝ) * h = 0 := by ring
    rw [this, Real.exp_zero]
  have h_id :
      ((Real.exp (-(n : ℝ) * h) * J f b 0 - Real.exp (-(n : ℝ) * h) * J f b (-h) -
          J f b h + J f b 0) / h ^ 2) * J f b 0 -
        ((Real.exp (-(n : ℝ) * h) * J f b (-h) - J f b 0) / h) *
          ((J f b h - J f b 0) / h) =
      Real.exp (-(n : ℝ) * h) * (((J f b 0) ^ 2 - J f b h * J f b (-h)) / h ^ 2) := by
    field_simp [hne]
    ring
  rw [h_id, ← mul_assoc, hexp_mul, one_mul]

private lemma integrable_indicator_closedBall (R C : ℝ) :
    Integrable ((Metric.closedBall (0 : E n) R).indicator (fun _ => C)) := by
  rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  exact integrableOn_const (measure_closedBall_lt_top.ne)

private lemma scale_det_limit {f b : E n → ℝ} {R : ℝ}
    (hf : ContDiff ℝ 1 f) (hb : ContDiff ℝ 1 b)
    (hsupp : ∀ x : E n, R ≤ ‖x‖ → b x = 0) :
    Tendsto (fun h : ℝ => ((J f b 0) ^ 2 - J f b h * J f b (-h)) / h ^ 2)
      (𝓝[>] 0) (𝓝 (M f b)) := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_bound_diffQuot_on_closedBall (R := R) hf
  obtain ⟨Cb, hCb0, hCb⟩ := exists_bound_diffQuot_on_closedBall (R := R) hb
  obtain ⟨Bf, hBf0, hBf⟩ := exists_bound_on_closedBall (R := R) hf.continuous
  obtain ⟨Bb, hBb0, hBb⟩ := exists_bound_on_closedBall (R := R) hb.continuous
  have hev_Ioc : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ 1 := by
    have h1 : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [h1] with h hh using ⟨hh.1, le_of_lt hh.2⟩
  have hA_lim : Tendsto
      (fun h : ℝ => ∫ x, ((f (Real.exp h • x) - f x) / h) * ((b (Real.exp h • x) - b x) / h))
      (𝓝[>] 0) (𝓝 (∫ x, rad f x * rad b x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall (0 : E n) R).indicator (fun _ => Cf * Cb))
    · filter_upwards [hev_Ioc] with h _
      have hfh : Continuous (fun x : E n => f (Real.exp h • x)) :=
        hf.continuous.comp (continuous_const_smul (Real.exp h))
      have hbh : Continuous (fun x : E n => b (Real.exp h • x)) :=
        hb.continuous.comp (continuous_const_smul (Real.exp h))
      exact (((hfh.sub hf.continuous).div_const h).mul
        ((hbh.sub hb.continuous).div_const h)).aestronglyMeasurable
    · filter_upwards [hev_Ioc] with h ⟨hh0, hh1⟩
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : E n) R
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCf x hx h hh0 hh1) (hCb x hx h hh0 hh1) (abs_nonneg _) hCf0
      · rw [Set.indicator_of_notMem hx]
        have hxgt : R < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
        rw [hsupp x (le_of_lt hxgt), b_exp_zero_of_ge (le_of_lt hh0) hsupp (le_of_lt hxgt)]
        simp
    · exact integrable_indicator_closedBall R (Cf * Cb)
    · refine Filter.Eventually.of_forall fun x => ?_
      exact (tendsto_diffQuot_exp_smul hf x).mul (tendsto_diffQuot_exp_smul hb x)
  have hB_lim : Tendsto
      (fun h : ℝ => ∫ x, ((f (Real.exp h • x) - f x) / h) * b x)
      (𝓝[>] 0) (𝓝 (∫ x, rad f x * b x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall (0 : E n) R).indicator (fun _ => Cf * Bb))
    · filter_upwards [hev_Ioc] with h _
      have hfh : Continuous (fun x : E n => f (Real.exp h • x)) :=
        hf.continuous.comp (continuous_const_smul (Real.exp h))
      exact (((hfh.sub hf.continuous).div_const h).mul hb.continuous).aestronglyMeasurable
    · filter_upwards [hev_Ioc] with h ⟨hh0, hh1⟩
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : E n) R
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCf x hx h hh0 hh1) (hBb x hx) (abs_nonneg _) hCf0
      · rw [Set.indicator_of_notMem hx]
        have hxgt : R < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
        rw [hsupp x (le_of_lt hxgt)]
        simp
    · exact integrable_indicator_closedBall R (Cf * Bb)
    · refine Filter.Eventually.of_forall fun x => ?_
      exact (tendsto_diffQuot_exp_smul hf x).mul tendsto_const_nhds
  have hC_lim : Tendsto
      (fun h : ℝ => ∫ x, f x * ((b (Real.exp h • x) - b x) / h))
      (𝓝[>] 0) (𝓝 (∫ x, rad b x * f x)) := by
    have hcomm : (∫ x, rad b x * f x) = ∫ x, f x * rad b x := by
      congr 1 with x; ring
    rw [hcomm]
    apply tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall (0 : E n) R).indicator (fun _ => Bf * Cb))
    · filter_upwards [hev_Ioc] with h _
      have hbh : Continuous (fun x : E n => b (Real.exp h • x)) :=
        hb.continuous.comp (continuous_const_smul (Real.exp h))
      exact (hf.continuous.mul ((hbh.sub hb.continuous).div_const h)).aestronglyMeasurable
    · filter_upwards [hev_Ioc] with h ⟨hh0, hh1⟩
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : E n) R
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hBf x hx) (hCb x hx h hh0 hh1) (abs_nonneg _) hBf0
      · rw [Set.indicator_of_notMem hx]
        have hxgt : R < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
        rw [hsupp x (le_of_lt hxgt), b_exp_zero_of_ge (le_of_lt hh0) hsupp (le_of_lt hxgt)]
        simp
    · exact integrable_indicator_closedBall R (Bf * Cb)
    · refine Filter.Eventually.of_forall fun x => ?_
      exact tendsto_const_nhds.mul (tendsto_diffQuot_exp_smul hb x)
  have hexp_lim : Tendsto (fun h : ℝ => Real.exp ((n : ℝ) * h)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun h : ℝ => Real.exp ((n : ℝ) * h)) (𝓝 (0 : ℝ))
        (𝓝 (Real.exp ((n : ℝ) * 0))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto
    simpa only [mul_zero, Real.exp_zero] using h0.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun h : ℝ => Real.exp ((n : ℝ) * h) *
        ((∫ x, ((f (Real.exp h • x) - f x) / h) * ((b (Real.exp h • x) - b x) / h)) *
            (∫ x, f x * b x) -
          (∫ x, ((f (Real.exp h • x) - f x) / h) * b x) *
            (∫ x, f x * ((b (Real.exp h • x) - b x) / h))))
      (𝓝[>] 0) (𝓝 (1 * M f b)) := by
    unfold M
    exact hexp_lim.mul ((hA_lim.mul tendsto_const_nhds).sub (hB_lim.mul hC_lim))
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hev_Ioc] with h ⟨hh0, _⟩
  exact (det_identity_of_pos hh0 hf hb hsupp).symm

end ScaleLimit

/-! ## Section 3: Exact-equivalence bridge between correlation and compact scalar dilation -/

section Bridge

variable {n : ℕ}

private lemma lc_contDiff_one {F : E n → ℝ} (hSF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ 1 (lc F) := by
  have htop : ContDiff ℝ (⊤ : ℕ∞) (lc F) := Real.contDiff_exp.comp hSF.neg
  exact htop.of_le (by simp)

private lemma corr_iff_compact_dilation {F G : E n → ℝ}
    (hSF : ContDiff ℝ (⊤ : ℕ∞) F) (hSG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hI1 : Integrable (fun x => lc F x * lc G x))
    (hI2 : Integrable (fun x => rad (lc F) x * lc G x))
    (hI3 : Integrable (fun x => rad (lc G) x * lc F x))
    (hI4 : Integrable (fun x => rad (lc F) x * rad (lc G) x)) :
    (∫ x, rad (lc F) x * lc G x) * (∫ x, rad (lc G) x * lc F x) ≤
        (∫ x, rad (lc F) x * rad (lc G) x) * ∫ x, lc F x * lc G x ↔
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
          (∫ x, lc F x *
            (lc G (Real.exp h • x) * (max (1 - ‖Real.exp h • x‖ ^ 2 / R ^ 2) 0) ^ 2)) *
          (∫ x, lc F x *
            (lc G (Real.exp (-h) • x) * (max (1 - ‖Real.exp (-h) • x‖ ^ 2 / R ^ 2) 0) ^ 2)) ≤
          (∫ x, lc F x *
            (lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2)) ^ 2 + ε * h ^ 2 := by
  have hf : ContDiff ℝ 1 (lc F) := lc_contDiff_one hSF
  have hg : ContDiff ℝ 1 (lc G) := lc_contDiff_one hSG
  have hcut : Tendsto (fun R : ℝ => M (lc F) (fun x => lc G x * chi R x))
      atTop (𝓝 (M (lc F) (lc G))) :=
    cutoff_limit (lc F) (lc G) hg hI1 hI2 hI3 hI4
  have hscale : ∀ R : ℝ, 0 < R →
      Tendsto (fun h : ℝ =>
        ((J (lc F) (fun x => lc G x * chi R x) 0) ^ 2 -
          J (lc F) (fun x => lc G x * chi R x) h * J (lc F) (fun x => lc G x * chi R x) (-h)) /
          h ^ 2)
        (𝓝[>] 0) (𝓝 (M (lc F) (fun x => lc G x * chi R x))) := by
    intro R hR
    exact scale_det_limit hf (hg.mul (chi_c1 R))
      (fun x hx => by rw [chi_zero hR hx, mul_zero])
  have hJ0 : ∀ R : ℝ,
      J (lc F) (fun x => lc G x * chi R x) 0 =
        ∫ x, lc F x * (lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2) := by
    intro R
    simp only [J, chi, Real.exp_zero, one_smul]
  constructor
  · intro hle ε hε
    have hM0 : 0 ≤ M (lc F) (lc G) := sub_nonneg.mpr hle
    have hmemR : Set.Ioi (-ε / 2) ∈ 𝓝 (M (lc F) (lc G)) :=
      Ioi_mem_nhds (by linarith)
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (hcut.eventually hmemR)
    refine ⟨max R₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun R hR => ?_⟩
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hR)
    have hMR : -ε / 2 < M (lc F) (fun x => lc G x * chi R x) :=
      hR₁ R (le_trans (le_max_left _ _) hR)
    have hmemh : Set.Ioi (-ε) ∈ 𝓝 (M (lc F) (fun x => lc G x * chi R x)) :=
      Ioi_mem_nhds (by linarith)
    have hevh := (hscale R hRpos).eventually hmemh
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hevh
    refine ⟨δ / 2, half_pos hδpos, fun h hhpos hhle => ?_⟩
    have hmem : h ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) := by
      refine ⟨?_, hhpos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhpos]
      linarith
    have hgt : -ε <
        ((J (lc F) (fun x => lc G x * chi R x) 0) ^ 2 -
          J (lc F) (fun x => lc G x * chi R x) h * J (lc F) (fun x => lc G x * chi R x) (-h)) /
          h ^ 2 :=
      hδ hmem
    have hh2 : 0 < h ^ 2 := sq_pos_of_pos hhpos
    have hmul := (lt_div_iff₀ hh2).mp hgt
    rw [hJ0 R] at hmul
    unfold J chi at hmul
    linarith
  · intro hcond
    have hM0 : 0 ≤ M (lc F) (lc G) := by
      by_contra hlt
      push Not at hlt
      set ε : ℝ := -(M (lc F) (lc G)) / 2
      have hε : 0 < ε := by simp only [ε]; linarith
      obtain ⟨R₀, hR₀pos, hR₀⟩ := hcond ε hε
      have hMR_ge : ∀ R : ℝ, R₀ ≤ R → -ε ≤ M (lc F) (fun x => lc G x * chi R x) := by
        intro R hR
        have hRpos : 0 < R := lt_of_lt_of_le hR₀pos hR
        obtain ⟨h₀, hh₀pos, hh₀⟩ := hR₀ R hR
        apply ge_of_tendsto (hscale R hRpos)
        filter_upwards [Ioo_mem_nhdsGT hh₀pos] with h ⟨hhpos, hhlt⟩
        have hbound := hh₀ h hhpos (le_of_lt hhlt)
        rw [← hJ0 R] at hbound
        have hh2 : 0 < h ^ 2 := sq_pos_of_pos hhpos
        rw [le_div_iff₀ hh2]
        unfold J chi at hbound ⊢
        linarith
      have hM_ge : -ε ≤ M (lc F) (lc G) :=
        ge_of_tendsto hcut (Filter.eventually_atTop.mpr ⟨R₀, hMR_ge⟩)
      simp only [ε] at hM_ge
      linarith
    exact sub_nonneg.mp hM0

end Bridge

private lemma nonneg_of_convex_even_zero {n : ℕ} {F : OAI.LogBrunnMinkowski.Space n → ℝ}
    (hC : ConvexOn ℝ univ F) (hE : ∀ x, F (-x) = F x) (h0 : F 0 = 0) (x : OAI.LogBrunnMinkowski.Space n) :
    0 ≤ F x := by
  have h := hC.2 (mem_univ x) (mem_univ (-x)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by module
  rw [hmid, h0, hE x] at h
  simp only [smul_eq_mul] at h
  linarith

private lemma tendsto_pos_one_sub_div_pow {t : ℝ} (_ht : 0 ≤ t) :
    Tendsto (fun M : ℕ => (max (1 - t / (M : ℝ)) 0) ^ M) atTop (𝓝 (Real.exp (-t))) := by
  have hlog : Tendsto (fun M : ℕ => (M : ℝ) * Real.log (1 + (-t) / (M : ℝ))) atTop (𝓝 (-t)) := by
    have hd : HasDerivAt (fun x : ℝ => Real.log (1 + (-t) * x)) (-t) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + (-t) * x) (-t) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-t)).const_add 1
      have h2 := h1.log (by norm_num)
      simpa using h2
    have hsl := hd.tendsto_slope_zero_right
    have hinv : Tendsto (fun M : ℕ => ((M : ℝ))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        (by filter_upwards [eventually_ge_atTop 1] with M hM; exact inv_pos.2 ((Nat.cast_pos (α := ℝ)).mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)))
    refine (hsl.comp hinv).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    simp [div_eq_mul_inv, mul_comm, inv_inv]
  have hexp : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) * Real.log (1 + (-t) / (M : ℝ))))
      atTop (𝓝 (Real.exp (-t))) :=
    (Real.continuous_exp.tendsto (-t)).comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil t + 1)] with M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have ht_le : t ≤ (M : ℝ) := by
    have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
    have h2 : (Nat.ceil t : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : Nat.ceil t < M)
    linarith
  have hnn : 0 ≤ 1 - t / (M : ℝ) := by
    rw [sub_nonneg, div_le_one hMpos]; exact ht_le
  have hpos : 0 < 1 + (-t) / (M : ℝ) := by
    have h2 : (Nat.ceil t : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : Nat.ceil t < M)
    have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
    rw [neg_div, ← sub_eq_add_neg, sub_pos, div_lt_one hMpos]; linarith
  have hneg_div : -t / (M : ℝ) = -(t / (M : ℝ)) := neg_div _ _
  have hpos' : 0 < 1 + -(t / (M : ℝ)) := by rwa [← hneg_div]
  rw [max_eq_left hnn, sub_eq_add_neg, mul_comm, hneg_div, ← Real.rpow_def_of_pos hpos',
      Real.rpow_natCast]

private lemma pos_one_sub_div_pow_le_one {t : ℝ} (ht : 0 ≤ t) (M : ℕ) :
    (max (1 - t / (M : ℝ)) 0) ^ M ≤ 1 := by
  have hnn : 0 ≤ max (1 - t / (M : ℝ)) 0 := le_max_right _ _
  have hle : max (1 - t / (M : ℝ)) 0 ≤ 1 := by
    refine max_le ?_ zero_le_one
    have : 0 ≤ t / (M : ℝ) := div_nonneg ht (Nat.cast_nonneg M)
    linarith
  exact pow_le_one₀ hnn hle

private lemma pos_one_sub_div_pow_nonneg (t : ℝ) (M : ℕ) :
    0 ≤ (max (1 - t / (M : ℝ)) 0) ^ M :=
  pow_nonneg (le_max_right _ _) M

-- Split `Fin (n + M + M + 2)` into blocks X (`0..n`), Y (`n..n+M`), Z (`n+M..n+2M`), W (`n+2M..n+2M+2`)
private def projX {n M : ℕ} (p : OAI.LogBrunnMinkowski.Space (n + M + M + 2)) : OAI.LogBrunnMinkowski.Space n :=
  WithLp.toLp 2 (fun i : Fin n => p ⟨i.val, by omega⟩)

private def projY {n M : ℕ} (p : OAI.LogBrunnMinkowski.Space (n + M + M + 2)) : OAI.LogBrunnMinkowski.Space M :=
  WithLp.toLp 2 (fun i : Fin M => p ⟨n + i.val, by omega⟩)

private def projZ {n M : ℕ} (p : OAI.LogBrunnMinkowski.Space (n + M + M + 2)) : OAI.LogBrunnMinkowski.Space M :=
  WithLp.toLp 2 (fun i : Fin M => p ⟨n + M + i.val, by omega⟩)

private def projW {n M : ℕ} (p : OAI.LogBrunnMinkowski.Space (n + M + M + 2)) : OAI.LogBrunnMinkowski.Space 2 :=
  WithLp.toLp 2 (fun i : Fin 2 => p ⟨n + M + M + i.val, by omega⟩)

private def packXYZW {n M : ℕ} (x : OAI.LogBrunnMinkowski.Space n) (y : OAI.LogBrunnMinkowski.Space M) (z : OAI.LogBrunnMinkowski.Space M) (w : OAI.LogBrunnMinkowski.Space 2) :
    OAI.LogBrunnMinkowski.Space (n + M + M + 2) :=
  WithLp.toLp 2 (fun k : Fin (n + M + M + 2) =>
    if h1 : k.val < n then x ⟨k.val, h1⟩
    else if h2 : k.val < n + M then y ⟨k.val - n, by omega⟩
    else if h3 : k.val < n + M + M then z ⟨k.val - (n + M), by omega⟩
    else w ⟨k.val - (n + M + M), by omega⟩)

private lemma projX_pack {n M : ℕ} (x : OAI.LogBrunnMinkowski.Space n) (y z : OAI.LogBrunnMinkowski.Space M) (w : OAI.LogBrunnMinkowski.Space 2) :
    projX (packXYZW x y z w) = x := by
  ext i; simp [projX, packXYZW]

private lemma projY_pack {n M : ℕ} (x : OAI.LogBrunnMinkowski.Space n) (y z : OAI.LogBrunnMinkowski.Space M) (w : OAI.LogBrunnMinkowski.Space 2) :
    projY (packXYZW x y z w) = y := by
  ext i; simp [projY, packXYZW]

private lemma projZ_pack {n M : ℕ} (x : OAI.LogBrunnMinkowski.Space n) (y z : OAI.LogBrunnMinkowski.Space M) (w : OAI.LogBrunnMinkowski.Space 2) :
    projZ (packXYZW x y z w) = z := by
  ext i; simp [projZ, packXYZW]
  have h1 : ¬ n + M + i.val < n := by omega
  simp [h1]

private lemma projW_pack {n M : ℕ} (x : OAI.LogBrunnMinkowski.Space n) (y z : OAI.LogBrunnMinkowski.Space M) (w : OAI.LogBrunnMinkowski.Space 2) :
    projW (packXYZW x y z w) = w := by
  ext i; simp [projW, packXYZW]
  have h1 : ¬ n + M + M + i.val < n := by omega
  have h2 : ¬ n + M + M + i.val < n + M := by omega
  simp [h1, h2]

private lemma pack_proj {n M : ℕ} (p : OAI.LogBrunnMinkowski.Space (n + M + M + 2)) :
    packXYZW (projX p) (projY p) (projZ p) (projW p) = p := by
  ext k; change (if h1 : k.val < n then _ else _) = p k
  split_ifs with h1 h2 h3
  · rfl
  · exact congrArg p.ofLp (Fin.ext (by dsimp; omega))
  · exact congrArg p.ofLp (Fin.ext (by dsimp; omega))
  · exact congrArg p.ofLp (Fin.ext (by dsimp; omega))

private lemma projX_linear {n M : ℕ} :
    IsLinearMap ℝ (projX (n := n) (M := M)) :=
  ⟨fun _ _ => by ext i; rfl, fun _ _ => by ext i; rfl⟩

private lemma projY_linear {n M : ℕ} :
    IsLinearMap ℝ (projY (n := n) (M := M)) :=
  ⟨fun _ _ => by ext i; rfl, fun _ _ => by ext i; rfl⟩

private lemma projZ_linear {n M : ℕ} :
    IsLinearMap ℝ (projZ (n := n) (M := M)) :=
  ⟨fun _ _ => by ext i; rfl, fun _ _ => by ext i; rfl⟩

private lemma projW_linear {n M : ℕ} :
    IsLinearMap ℝ (projW (n := n) (M := M)) :=
  ⟨fun _ _ => by ext i; rfl, fun _ _ => by ext i; rfl⟩

private lemma continuous_projX {n M : ℕ} : Continuous (projX (n := n) (M := M)) := by
  unfold projX; fun_prop

private lemma continuous_projY {n M : ℕ} : Continuous (projY (n := n) (M := M)) := by
  unfold projY; fun_prop

private lemma continuous_projZ {n M : ℕ} : Continuous (projZ (n := n) (M := M)) := by
  unfold projZ; fun_prop

private lemma continuous_projW {n M : ℕ} : Continuous (projW (n := n) (M := M)) := by
  unfold projW; fun_prop

private lemma inner_split {n M : ℕ} (a b : OAI.LogBrunnMinkowski.Space (n + M + M + 2)) :
    ⟪a, b⟫_ℝ = ⟪projX a, projX b⟫_ℝ + ⟪projY a, projY b⟫_ℝ +
      ⟪projZ a, projZ b⟫_ℝ + ⟪projW a, projW b⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    projX, projY, projZ, projW]
  -- Decompose Fin (n + M + M + 2) via Fin.sum_univ_add
  have hsum : ∀ f : Fin (n + M + M + 2) → ℝ,
      ∑ k : Fin (n + M + M + 2), f k =
        (∑ i : Fin n, f ⟨i.val, by omega⟩) +
        (∑ i : Fin M, f ⟨n + i.val, by omega⟩) +
        (∑ i : Fin M, f ⟨n + M + i.val, by omega⟩) +
        (∑ i : Fin 2, f ⟨n + M + M + i.val, by omega⟩) := by
    intro f
    rw [Fin.sum_univ_add (a := n + M + M) (b := 2),
        Fin.sum_univ_add (a := n + M) (b := M),
        Fin.sum_univ_add (a := n) (b := M)]
    rfl
  simpa using hsum (fun k => b k * a k)

private def scaleXZW {n M : ℕ} (c : ℝ) (p : OAI.LogBrunnMinkowski.Space (n + M + M + 2)) : OAI.LogBrunnMinkowski.Space (n + M + M + 2) :=
  packXYZW (c • projX p) (projY p) (c • projZ p) (c • projW p)

private lemma inner_scaleXZW_self_adj {n M : ℕ} (c : ℝ) (a b : OAI.LogBrunnMinkowski.Space (n + M + M + 2)) :
    ⟪scaleXZW c a, b⟫_ℝ = ⟪a, scaleXZW c b⟫_ℝ := by
  rw [inner_split, inner_split]
  simp only [scaleXZW, projX_pack, projY_pack, projZ_pack, projW_pack,
    real_inner_smul_left, real_inner_smul_right]

private lemma volume_eq_lintegral_slices {n M : ℕ} (rY : OAI.LogBrunnMinkowski.Space n → ℝ) (rZ : OAI.LogBrunnMinkowski.Space n → ℝ)
    (rW : OAI.LogBrunnMinkowski.Space n → ℝ) (hrY_c : Continuous rY) (hrZ_c : Continuous rZ) (hrW_c : Continuous rW) :
    volume {p : OAI.LogBrunnMinkowski.Space (n + M + M + 2) |
      ‖projY p‖ ≤ rY (projX p) ∧ ‖projZ p‖ ≤ rZ (projX p) ∧ ‖projW p‖ ≤ rW (projX p)} =
    ∫⁻ x : OAI.LogBrunnMinkowski.Space n,
      volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space M) (rY x)) *
      volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space M) (rZ x)) *
      volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space 2) (rW x)) := by
  let e1 : OAI.LogBrunnMinkowski.Space (n + M + M + 2) ≃ᵐ (Fin (n + M + M + 2) → ℝ) :=
    (EuclideanSpace.equiv (Fin (n + M + M + 2)) ℝ).toHomeomorph.toMeasurableEquiv
  let e2 : (Fin (n + M + M + 2) → ℝ) ≃ᵐ (OAI.LogBrunnMinkowski.Space n × (OAI.LogBrunnMinkowski.Space M × OAI.LogBrunnMinkowski.Space M × OAI.LogBrunnMinkowski.Space 2)) :=
    { toFun := fun f => (projX (WithLp.toLp 2 f), projY (WithLp.toLp 2 f),
        projZ (WithLp.toLp 2 f), projW (WithLp.toLp 2 f))
      invFun := fun q => (packXYZW q.1 q.2.1 q.2.2.1 q.2.2.2).ofLp
      left_inv := fun f => by
        change (packXYZW (projX (WithLp.toLp 2 f)) (projY (WithLp.toLp 2 f))
          (projZ (WithLp.toLp 2 f)) (projW (WithLp.toLp 2 f))).ofLp = f
        rw [pack_proj]
      right_inv := fun ⟨x, y, z, w⟩ => by
        simp [projX_pack, projY_pack, projZ_pack, projW_pack]
      measurable_toFun := by
        refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
        · exact continuous_projX.measurable.comp (EuclideanSpace.equiv _ ℝ).symm.continuous.measurable
        · exact continuous_projY.measurable.comp (EuclideanSpace.equiv _ ℝ).symm.continuous.measurable
        · exact continuous_projZ.measurable.comp (EuclideanSpace.equiv _ ℝ).symm.continuous.measurable
        · exact continuous_projW.measurable.comp (EuclideanSpace.equiv _ ℝ).symm.continuous.measurable
      measurable_invFun := by
        refine measurable_pi_lambda _ fun k => ?_
        dsimp [packXYZW]
        split_ifs <;> fun_prop }
  let e : OAI.LogBrunnMinkowski.Space (n + M + M + 2) ≃ᵐ (OAI.LogBrunnMinkowski.Space n × (OAI.LogBrunnMinkowski.Space M × OAI.LogBrunnMinkowski.Space M × OAI.LogBrunnMinkowski.Space 2)) :=
    e1.trans e2
  have hmp : MeasurePreserving e volume (volume.prod (volume.prod (volume.prod volume))) := by
    have he1 : MeasurePreserving e1 volume volume :=
      ⟨e1.measurable, (PiLp.volume_preserving_ofLp (Fin (n + M + M + 2))).map_eq⟩
    let f_perm : (Fin n ⊕ (Fin M ⊕ (Fin M ⊕ Fin 2))) ≃ Fin (n + M + M + 2) :=
      { toFun := fun s => match s with
          | .inl i => ⟨i.val, by omega⟩
          | .inr (.inl i) => ⟨n + i.val, by omega⟩
          | .inr (.inr (.inl i)) => ⟨n + M + i.val, by omega⟩
          | .inr (.inr (.inr i)) => ⟨n + M + M + i.val, by omega⟩
        invFun := fun k =>
          if h1 : k.val < n then .inl ⟨k.val, h1⟩
          else if h2 : k.val < n + M then .inr (.inl ⟨k.val - n, by omega⟩)
          else if h3 : k.val < n + M + M then .inr (.inr (.inl ⟨k.val - (n + M), by omega⟩))
          else .inr (.inr (.inr ⟨k.val - (n + M + M), by omega⟩))
        left_inv := fun s => by
          rcases s with i | i | i | i <;> dsimp
          · simp [i.isLt]
          · have h1 : ¬ n + i.val < n := by omega
            have h2 : n + i.val < n + M := by omega
            simp [h1, h2]
          · have h1 : ¬ n + M + i.val < n := by omega
            have h2 : ¬ n + M + i.val < n + M := by omega
            have h3 : n + M + i.val < n + M + M := by omega
            simp [h1, h2, h3]
          · have h1 : ¬ n + M + M + i.val < n := by omega
            have h2 : ¬ n + M + M + i.val < n + M := by omega
            have h3 : ¬ n + M + M + i.val < n + M + M := by omega
            simp [h1, h2, h3]
        right_inv := fun k => by
          dsimp; split_ifs with h1 h2 h3 <;> ext <;> dsimp <;> omega }
    have hm1 := (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (n + M + M + 2) => (volume : Measure ℝ)) f_perm).symm
    have hm2 := MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ (Fin M ⊕ (Fin M ⊕ Fin 2)) => (volume : Measure ℝ))
    have hm3 := (MeasurePreserving.id (volume : Measure (Fin n → ℝ))).prod
      (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin M ⊕ (Fin M ⊕ Fin 2) => (volume : Measure ℝ)))
    have hm4 := (MeasurePreserving.id (volume : Measure (Fin n → ℝ))).prod
      ((MeasurePreserving.id (volume : Measure (Fin M → ℝ))).prod
        (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin M ⊕ Fin 2 => (volume : Measure ℝ))))
    have hm5 := (PiLp.volume_preserving_toLp (Fin n)).prod
      ((PiLp.volume_preserving_toLp (Fin M)).prod
        ((PiLp.volume_preserving_toLp (Fin M)).prod
          (PiLp.volume_preserving_toLp (Fin 2))))
    have hcomp := hm5.comp (hm4.comp (hm3.comp (hm2.comp (hm1.comp he1))))
    have hfun : (e : OAI.LogBrunnMinkowski.Space (n + M + M + 2) → _) =
        (Prod.map (WithLp.toLp 2) (Prod.map (WithLp.toLp 2) (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)))) ∘
        (Prod.map id (Prod.map id (MeasurableEquiv.sumPiEquivProdPi _))) ∘
        (Prod.map id (MeasurableEquiv.sumPiEquivProdPi _)) ∘
        (MeasurableEquiv.sumPiEquivProdPi _) ∘
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) f_perm).symm ∘ e1 := by
      funext p; rfl
    refine ⟨e.measurable, ?_⟩
    rw [hfun]
    exact hcomp.map_eq
  let S : Set (OAI.LogBrunnMinkowski.Space n × (OAI.LogBrunnMinkowski.Space M × OAI.LogBrunnMinkowski.Space M × OAI.LogBrunnMinkowski.Space 2)) :=
    {q | ‖q.2.1‖ ≤ rY q.1 ∧ ‖q.2.2.1‖ ≤ rZ q.1 ∧ ‖q.2.2.2‖ ≤ rW q.1}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_snd)) (hrY_c.comp continuous_fst)).inter
      ((isClosed_le (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))) (hrZ_c.comp continuous_fst)).inter
        (isClosed_le (continuous_norm.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))) (hrW_c.comp continuous_fst)))
      |>.measurableSet
  have hpre : {p : OAI.LogBrunnMinkowski.Space (n + M + M + 2) |
      ‖projY p‖ ≤ rY (projX p) ∧ ‖projZ p‖ ≤ rZ (projX p) ∧ ‖projW p‖ ≤ rW (projX p)} = e ⁻¹' S := by
    ext p; rfl
  rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply hS_meas]
  refine lintegral_congr fun x => ?_
  have hslice : Prod.mk x ⁻¹' S =
      Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space M) (rY x) ×ˢ
        (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space M) (rZ x) ×ˢ Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space 2) (rW x)) := by
    ext ⟨y, z, w⟩
    simp [S, Metric.mem_closedBall, dist_zero_right]
  rw [hslice, Measure.prod_prod, Measure.prod_prod, mul_assoc]

private lemma volume_closedBall_eq {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space d) r) =
      ENNReal.ofReal ((max r 0) ^ d) * volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space d) 1) := by
  by_cases hr : r ≤ 0
  · have hmax : max r 0 = 0 := max_eq_right hr
    have hpow : (0 : ℝ) ^ d = 0 := zero_pow (by omega)
    rw [hmax, hpow, ENNReal.ofReal_zero, zero_mul]
    rcases hr.lt_or_eq with hlt | rfl
    · rw [Metric.closedBall_eq_empty.mpr hlt, measure_empty]
    · rw [Metric.closedBall_zero]
      have : Nontrivial (OAI.LogBrunnMinkowski.Space d) := by
        have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
        infer_instance
      exact MeasureTheory.measure_singleton (0 : OAI.LogBrunnMinkowski.Space d)
  · push Not at hr
    rw [max_eq_left hr.le]
    have hsmul : Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space d) r = r • Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space d) 1 := by
      ext x; constructor
      · intro hx
        refine ⟨r⁻¹ • x, ?_, by dsimp; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        have := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hr.le)
        rwa [inv_mul_cancel₀ hr.ne'] at this
      · rintro ⟨y, hy, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        simpa using mul_le_mul_of_nonneg_left hy hr.le
    rw [hsmul, Measure.addHaar_smul volume r, finrank_euclideanSpace_fin,
        abs_of_pos (pow_pos hr d)]

private lemma ball_vol_pos_ne_top {d : ℕ} :
    0 < volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space d) 1) ∧
    volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space d) 1) ≠ ⊤ :=
  ⟨Metric.measure_closedBall_pos volume 0 zero_lt_one,
   (isCompact_closedBall (0 : OAI.LogBrunnMinkowski.Space d) 1).measure_lt_top.ne⟩

private lemma tendsto_J_M {n : ℕ} {F G : OAI.LogBrunnMinkowski.Space n → ℝ}
    (hCF : ConvexOn ℝ univ F) (hCG : ConvexOn ℝ univ G)
    (hEF : ∀ x, F (-x) = F x) (hEG : ∀ x, G (-x) = G x)
    (hSF : Continuous F) (hSG : Continuous G)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    {R : ℝ} (hR : 0 < R) (u : ℝ) :
    Tendsto (fun M : ℕ =>
      ∫ x : OAI.LogBrunnMinkowski.Space n, (max (1 - F x / (M : ℝ)) 0) ^ M *
        ((max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M *
          (max (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2) 0) ^ 2)) atTop
      (𝓝 (∫ x : OAI.LogBrunnMinkowski.Space n, lc F x * (lc G (Real.exp u • x) *
        (max (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2) 0) ^ 2))) := by
  have hFnn : ∀ x, 0 ≤ F x := nonneg_of_convex_even_zero hCF hEF hF0
  have hGnn : ∀ x, 0 ≤ G x := nonneg_of_convex_even_zero hCG hEG hG0
  let χ : OAI.LogBrunnMinkowski.Space n → ℝ := fun x => (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2
  let bound : OAI.LogBrunnMinkowski.Space n → ℝ := indicator (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space n) (R * Real.exp (-u))) (fun _ => (1 : ℝ))
  refine tendsto_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · intro M
    have hc1 : Continuous (fun x : OAI.LogBrunnMinkowski.Space n => (max (1 - F x / (M : ℝ)) 0) ^ M) :=
      ((continuous_const.sub (hSF.div_const (M : ℝ))).max continuous_const).pow M
    have hc2 : Continuous (fun x : OAI.LogBrunnMinkowski.Space n => (max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M) :=
      ((continuous_const.sub ((hSG.comp (continuous_id.const_smul (Real.exp u))).div_const (M : ℝ))).max continuous_const).pow M
    have hc3 : Continuous (fun x : OAI.LogBrunnMinkowski.Space n => χ (Real.exp u • x)) :=
      ((continuous_const.sub (((continuous_norm.comp (continuous_id.const_smul (Real.exp u))).pow 2).div_const (R ^ 2))).max continuous_const).pow 2
    exact (hc1.mul (hc2.mul hc3)).aestronglyMeasurable
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (μ := volume) (C := (1 : ℝ)) (hs := (isCompact_closedBall (0 : OAI.LogBrunnMinkowski.Space n) (R * Real.exp (-u))).measure_lt_top.ne))
  · intro M
    filter_upwards with x
    have hnn : 0 ≤ (max (1 - F x / (M : ℝ)) 0) ^ M *
        ((max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M * χ (Real.exp u • x)) :=
      mul_nonneg (pos_one_sub_div_pow_nonneg _ _)
        (mul_nonneg (pos_one_sub_div_pow_nonneg _ _) (sq_nonneg _))
    rw [Real.norm_of_nonneg hnn]
    by_cases hx : x ∈ Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space n) (R * Real.exp (-u))
    · dsimp [bound]; rw [indicator_of_mem hx]
      have h1 : (max (1 - F x / (M : ℝ)) 0) ^ M ≤ 1 := pos_one_sub_div_pow_le_one (hFnn x) M
      have h2 : (max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M ≤ 1 := pos_one_sub_div_pow_le_one (hGnn (Real.exp u • x)) M
      have h3 : χ (Real.exp u • x) ≤ 1 := by
        dsimp [χ]
        exact pow_le_one₀ (le_max_right _ _)
          (max_le (by linarith [div_nonneg (sq_nonneg ‖Real.exp u • x‖) (sq_nonneg R)]) zero_le_one)
      calc (max (1 - F x / (M : ℝ)) 0) ^ M *
            ((max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M * χ (Real.exp u • x))
          ≤ 1 * (1 * 1) :=
            mul_le_mul h1 (mul_le_mul h2 h3 (sq_nonneg _) zero_le_one)
              (mul_nonneg (pos_one_sub_div_pow_nonneg _ _) (sq_nonneg _)) zero_le_one
        _ = 1 := by norm_num
    · dsimp [bound]; rw [indicator_of_notMem hx]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hnorm_gt : R < ‖Real.exp u • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le]
        have := mul_lt_mul_of_pos_left hx (Real.exp_pos u)
        rwa [mul_comm R, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
      have hχ0 : χ (Real.exp u • x) = 0 := by
        dsimp [χ]
        have : 1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2 ≤ 0 := by
          rw [sub_nonpos, one_le_div (by positivity)]; nlinarith
        rw [max_eq_right this]; norm_num
      rw [hχ0, mul_zero, mul_zero]
  · filter_upwards with x
    exact (tendsto_pos_one_sub_div_pow (hFnn x)).mul
      ((tendsto_pos_one_sub_div_pow (hGnn (Real.exp u • x))).mul tendsto_const_nhds)

theorem compact_dilation_of_logBM (hBM : OAI.LogBMProp)
    {n : ℕ} {F G : OAI.LogBrunnMinkowski.Space n → ℝ}
    (hCF : ConvexOn ℝ univ F) (hCG : ConvexOn ℝ univ G)
    (hEF : ∀ x, F (-x) = F x) (hEG : ∀ x, G (-x) = G x)
    (hSF : Continuous F) (hSG : Continuous G)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    {R : ℝ} (hR : 0 < R) {h : ℝ} (_hh : 0 < h) :
    (∫ x : OAI.LogBrunnMinkowski.Space n, lc F x * (lc G (Real.exp h • x) * (max (1 - ‖Real.exp h • x‖ ^ 2 / R ^ 2) 0) ^ 2)) *
    (∫ x : OAI.LogBrunnMinkowski.Space n, lc F x * (lc G (Real.exp (-h) • x) * (max (1 - ‖Real.exp (-h) • x‖ ^ 2 / R ^ 2) 0) ^ 2)) ≤
    (∫ x : OAI.LogBrunnMinkowski.Space n, lc F x * (lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2)) ^ 2 := by
  have hFnn : ∀ x, 0 ≤ F x := nonneg_of_convex_even_zero hCF hEF hF0
  have hGnn : ∀ x, 0 ≤ G x := nonneg_of_convex_even_zero hCG hEG hG0
  let χ : OAI.LogBrunnMinkowski.Space n → ℝ := fun x => (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2
  let J_M (M : ℕ) (u : ℝ) : ℝ :=
    ∫ x : OAI.LogBrunnMinkowski.Space n, (max (1 - F x / (M : ℝ)) 0) ^ M *
      ((max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M * χ (Real.exp u • x))
  let J (u : ℝ) : ℝ :=
    ∫ x : OAI.LogBrunnMinkowski.Space n, lc F x * (lc G (Real.exp u • x) * χ (Real.exp u • x))
  -- Step 1: For every M ≥ 1, prove J_M h * J_M (-h) ≤ J_M 0 ^ 2 using LogBM on OAI.LogBrunnMinkowski.Space (n + M + M + 2)
  have hstep : ∀ M : ℕ, 1 ≤ M → J_M M h * J_M M (-h) ≤ J_M M 0 ^ 2 := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    let N' := n + M + M + 2
    have hN' : 1 ≤ N' := by omega
    let Cset : Set (OAI.LogBrunnMinkowski.Space N') := {p | ‖projY p‖ ≤ 1 - F (projX p) / (M : ℝ)}
    let Dset : Set (OAI.LogBrunnMinkowski.Space N') :=
      {p | ‖projZ p‖ ≤ 1 - G (projX p) / (M : ℝ) ∧ ‖projW p‖ ≤ 1 - ‖projX p‖ ^ 2 / R ^ 2}
    let K (u : ℝ) : Set (OAI.LogBrunnMinkowski.Space N') :=
      {p | p ∈ Cset ∧ scaleXZW (Real.exp u) p ∈ Dset}
    have hC_closed : IsClosed Cset :=
      isClosed_le (continuous_norm.comp continuous_projY)
        (continuous_const.sub ((hSF.comp continuous_projX).div_const _))
    have hD_closed : IsClosed Dset :=
      (isClosed_le (continuous_norm.comp continuous_projZ)
        (continuous_const.sub ((hSG.comp continuous_projX).div_const _))).inter
      (isClosed_le (continuous_norm.comp continuous_projW)
        (continuous_const.sub (((continuous_norm.comp continuous_projX).pow 2).div_const _)))
    have hC_conv : Convex ℝ Cset := by
      intro p hp q hq a b ha hb hab
      change ‖projY (a • p + b • q)‖ ≤ 1 - F (projX (a • p + b • q)) / (M : ℝ)
      have hp' : ‖projY p‖ ≤ 1 - F (projX p) / (M : ℝ) := hp
      have hq' : ‖projY q‖ ≤ 1 - F (projX q) / (M : ℝ) := hq
      have h1 : ‖projY (a • p + b • q)‖ ≤ a * ‖projY p‖ + b * ‖projY q‖ := by
        rw [projY_linear.map_add, projY_linear.map_smul, projY_linear.map_smul]
        calc ‖a • projY p + b • projY q‖ ≤ ‖a • projY p‖ + ‖b • projY q‖ := norm_add_le _ _
          _ = a * ‖projY p‖ + b * ‖projY q‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have h2 : F (projX (a • p + b • q)) ≤ a * F (projX p) + b * F (projX q) := by
        rw [projX_linear.map_add, projX_linear.map_smul, projX_linear.map_smul]
        exact hCF.2 (mem_univ _) (mem_univ _) ha hb hab
      have h3 : F (projX (a • p + b • q)) / (M : ℝ) ≤
          a * (F (projX p) / (M : ℝ)) + b * (F (projX q) / (M : ℝ)) := by
        rw [show a * (F (projX p) / (M : ℝ)) + b * (F (projX q) / (M : ℝ)) =
            (a * F (projX p) + b * F (projX q)) / (M : ℝ) by ring]
        exact div_le_div_of_nonneg_right h2 hMpos.le
      nlinarith
    have hD_conv : Convex ℝ Dset := by
      intro p hp q hq a b ha hb hab
      constructor
      · have h1 : ‖projZ (a • p + b • q)‖ ≤ a * ‖projZ p‖ + b * ‖projZ q‖ := by
          rw [projZ_linear.map_add, projZ_linear.map_smul, projZ_linear.map_smul]
          calc ‖a • projZ p + b • projZ q‖ ≤ ‖a • projZ p‖ + ‖b • projZ q‖ := norm_add_le _ _
            _ = a * ‖projZ p‖ + b * ‖projZ q‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        have h2 : G (projX (a • p + b • q)) ≤ a * G (projX p) + b * G (projX q) := by
          rw [projX_linear.map_add, projX_linear.map_smul, projX_linear.map_smul]
          exact hCG.2 (mem_univ _) (mem_univ _) ha hb hab
        have h3 : G (projX (a • p + b • q)) / (M : ℝ) ≤
            a * (G (projX p) / (M : ℝ)) + b * (G (projX q) / (M : ℝ)) := by
          rw [show a * (G (projX p) / (M : ℝ)) + b * (G (projX q) / (M : ℝ)) =
              (a * G (projX p) + b * G (projX q)) / (M : ℝ) by ring]
          exact div_le_div_of_nonneg_right h2 hMpos.le
        nlinarith [hp.1, hq.1]
      · have h1 : ‖projW (a • p + b • q)‖ ≤ a * ‖projW p‖ + b * ‖projW q‖ := by
          rw [projW_linear.map_add, projW_linear.map_smul, projW_linear.map_smul]
          calc ‖a • projW p + b • projW q‖ ≤ ‖a • projW p‖ + ‖b • projW q‖ := norm_add_le _ _
            _ = a * ‖projW p‖ + b * ‖projW q‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        have h2 : ‖projX (a • p + b • q)‖ ^ 2 ≤ a * ‖projX p‖ ^ 2 + b * ‖projX q‖ ^ 2 := by
          rw [projX_linear.map_add, projX_linear.map_smul, projX_linear.map_smul]
          have hc : ConvexOn ℝ univ (fun x : OAI.LogBrunnMinkowski.Space n => ‖x‖ ^ 2) :=
            ⟨convex_univ, fun x _ y _ a b ha hb hab => by
              have hn : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
                calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
                  _ = a * ‖x‖ + b * ‖y‖ := by
                      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
              have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
                have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
                    a * b * (‖x‖ - ‖y‖) ^ 2 := by
                  have ha' : a = 1 - b := by linarith
                  rw [ha']; ring
                nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
              calc ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) hn 2
                _ ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := hsq⟩
          exact hc.2 (mem_univ _) (mem_univ _) ha hb hab
        have h3 : ‖projX (a • p + b • q)‖ ^ 2 / R ^ 2 ≤
            a * (‖projX p‖ ^ 2 / R ^ 2) + b * (‖projX q‖ ^ 2 / R ^ 2) := by
          rw [show a * (‖projX p‖ ^ 2 / R ^ 2) + b * (‖projX q‖ ^ 2 / R ^ 2) =
              (a * ‖projX p‖ ^ 2 + b * ‖projX q‖ ^ 2) / R ^ 2 by ring]
          exact div_le_div_of_nonneg_right h2 (by positivity)
        nlinarith [hp.2, hq.2]
    have hK_body : ∀ u : ℝ, OAI.LogBrunnMinkowski.IsConvexBody (K u) := by
      intro u
      have hexp : 0 < Real.exp u := Real.exp_pos u
      have hsc_cont : Continuous (scaleXZW (n := n) (M := M) (Real.exp u)) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin N' => ℝ)).comp (continuous_pi fun k => ?_)
        dsimp [scaleXZW, packXYZW]
        split_ifs
        · exact continuous_const.mul ((PiLp.continuous_apply 2 _ _).comp continuous_projX)
        · exact (PiLp.continuous_apply 2 _ _).comp continuous_projY
        · exact continuous_const.mul ((PiLp.continuous_apply 2 _ _).comp continuous_projZ)
        · exact continuous_const.mul ((PiLp.continuous_apply 2 _ _).comp continuous_projW)
      have hK_closed : IsClosed (K u) := hC_closed.inter (hD_closed.preimage hsc_cont)
      have hK_bdd : Bornology.IsBounded (K u) := by
        refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R * Real.exp (-u) + 1 + 2 * Real.exp (-u), ?_⟩
        intro p hp
        rw [Metric.mem_closedBall, dist_zero_right]
        have hy : ‖projY p‖ ≤ 1 := by
          have := hp.1; change ‖projY p‖ ≤ 1 - F (projX p) / (M : ℝ) at this
          linarith [div_nonneg (hFnn (projX p)) hMpos.le]
        have hz_raw : ‖Real.exp u • projZ p‖ ≤ 1 := by
          have := hp.2.1; change ‖projZ (scaleXZW (Real.exp u) p)‖ ≤ 1 - G (projX (scaleXZW (Real.exp u) p)) / (M : ℝ) at this
          simp only [scaleXZW, projZ_pack, projX_pack] at this
          linarith [div_nonneg (hGnn (Real.exp u • projX p)) hMpos.le]
        have hw_raw : ‖Real.exp u • projW p‖ ≤ 1 := by
          have := hp.2.2; change ‖projW (scaleXZW (Real.exp u) p)‖ ≤ 1 - ‖projX (scaleXZW (Real.exp u) p)‖ ^ 2 / R ^ 2 at this
          simp only [scaleXZW, projW_pack, projX_pack] at this
          linarith [div_nonneg (sq_nonneg ‖Real.exp u • projX p‖) (sq_nonneg R)]
        have hx_raw : ‖Real.exp u • projX p‖ ≤ R := by
          have := hp.2.2; change ‖projW (scaleXZW (Real.exp u) p)‖ ≤ 1 - ‖projX (scaleXZW (Real.exp u) p)‖ ^ 2 / R ^ 2 at this
          simp only [scaleXZW, projW_pack, projX_pack] at this
          have hsq : ‖Real.exp u • projX p‖ ^ 2 ≤ R ^ 2 := by
            have h0 : 0 ≤ ‖Real.exp u • projW p‖ := norm_nonneg _
            have : ‖Real.exp u • projX p‖ ^ 2 / R ^ 2 ≤ 1 := by linarith
            rwa [div_le_one (by positivity)] at this
          nlinarith [norm_nonneg (Real.exp u • projX p)]
        have hx : ‖projX p‖ ≤ R * Real.exp (-u) := by
          rw [norm_smul, Real.norm_of_nonneg hexp.le] at hx_raw
          have := mul_le_mul_of_nonneg_right hx_raw (Real.exp_pos (-u)).le
          rw [mul_assoc, mul_comm (‖projX p‖), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
          exact this
        have hz : ‖projZ p‖ ≤ Real.exp (-u) := by
          rw [norm_smul, Real.norm_of_nonneg hexp.le] at hz_raw
          have := mul_le_mul_of_nonneg_left hz_raw (Real.exp_pos (-u)).le
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at this
          exact this
        have hw : ‖projW p‖ ≤ Real.exp (-u) := by
          rw [norm_smul, Real.norm_of_nonneg hexp.le] at hw_raw
          have := mul_le_mul_of_nonneg_left hw_raw (Real.exp_pos (-u)).le
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at this
          exact this
        have hnorm_le : ‖p‖ ≤ ‖projX p‖ + ‖projY p‖ + ‖projZ p‖ + ‖projW p‖ := by
          have hsq : ‖p‖ ^ 2 = ‖projX p‖ ^ 2 + ‖projY p‖ ^ 2 + ‖projZ p‖ ^ 2 + ‖projW p‖ ^ 2 := by
            simp_rw [← real_inner_self_eq_norm_sq]
            exact inner_split p p
          nlinarith [norm_nonneg p, norm_nonneg (projX p), norm_nonneg (projY p),
            norm_nonneg (projZ p), norm_nonneg (projW p)]
        linarith
      have hK_conv : Convex ℝ (K u) := by
        have hlin : IsLinearMap ℝ (scaleXZW (n := n) (M := M) (Real.exp u)) :=
          ⟨fun a b => by
            ext k
            dsimp [scaleXZW, packXYZW]
            split_ifs with h1 h2 h3
            · exact congrFun (congrArg WithLp.ofLp (by rw [projX_linear.map_add, smul_add] : Real.exp u • projX (a + b) = Real.exp u • projX a + Real.exp u • projX b)) ⟨k.val, h1⟩
            · exact congrFun (congrArg WithLp.ofLp (projY_linear.map_add a b)) ⟨k.val - n, by omega⟩
            · exact congrFun (congrArg WithLp.ofLp (by rw [projZ_linear.map_add, smul_add] : Real.exp u • projZ (a + b) = Real.exp u • projZ a + Real.exp u • projZ b)) ⟨k.val - (n + M), by omega⟩
            · exact congrFun (congrArg WithLp.ofLp (by rw [projW_linear.map_add, smul_add] : Real.exp u • projW (a + b) = Real.exp u • projW a + Real.exp u • projW b)) ⟨k.val - (n + M + M), by omega⟩,
           fun c a => by
            ext k
            dsimp [scaleXZW, packXYZW]
            split_ifs with h1 h2 h3
            · have : Real.exp u • projX (c • a) = c • (Real.exp u • projX a) := by
                rw [projX_linear.map_smul, smul_comm]
              exact congrFun (congrArg WithLp.ofLp this) ⟨k.val, h1⟩
            · exact congrFun (congrArg WithLp.ofLp (projY_linear.map_smul c a)) ⟨k.val - n, by omega⟩
            · have : Real.exp u • projZ (c • a) = c • (Real.exp u • projZ a) := by
                rw [projZ_linear.map_smul, smul_comm]
              exact congrFun (congrArg WithLp.ofLp this) ⟨k.val - (n + M), by omega⟩
            · have : Real.exp u • projW (c • a) = c • (Real.exp u • projW a) := by
                rw [projW_linear.map_smul, smul_comm]
              exact congrFun (congrArg WithLp.ofLp this) ⟨k.val - (n + M + M), by omega⟩⟩
        exact hC_conv.inter (hD_conv.linear_preimage hlin.mk')
      have hK_int : (interior (K u)).Nonempty := by
        let O : Set (OAI.LogBrunnMinkowski.Space N') :=
          {p | ‖projY p‖ < 1 - F (projX p) / (M : ℝ) ∧
               ‖projZ (scaleXZW (Real.exp u) p)‖ < 1 - G (projX (scaleXZW (Real.exp u) p)) / (M : ℝ) ∧
               ‖projW (scaleXZW (Real.exp u) p)‖ < 1 - ‖projX (scaleXZW (Real.exp u) p)‖ ^ 2 / R ^ 2}
        have hO_open : IsOpen O :=
          (isOpen_lt (continuous_norm.comp continuous_projY)
            (continuous_const.sub ((hSF.comp continuous_projX).div_const _))).inter
          ((isOpen_lt (continuous_norm.comp (continuous_projZ.comp hsc_cont))
            (continuous_const.sub ((hSG.comp (continuous_projX.comp hsc_cont)).div_const _))).inter
           (isOpen_lt (continuous_norm.comp (continuous_projW.comp hsc_cont))
            (continuous_const.sub (((continuous_norm.comp (continuous_projX.comp hsc_cont)).pow 2).div_const _))))
        have hO_sub : O ⊆ K u := fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
        refine ⟨0, interior_maximal hO_sub hO_open ?_⟩
        change ‖projY (0 : OAI.LogBrunnMinkowski.Space N')‖ < 1 - F (projX 0) / (M : ℝ) ∧ _
        have h0x : projX (0 : OAI.LogBrunnMinkowski.Space N') = 0 := by ext i; rfl
        have h0y : projY (0 : OAI.LogBrunnMinkowski.Space N') = 0 := by ext i; rfl
        have h0z : projZ (0 : OAI.LogBrunnMinkowski.Space N') = 0 := by ext i; rfl
        have h0w : projW (0 : OAI.LogBrunnMinkowski.Space N') = 0 := by ext i; rfl
        have hs0 : scaleXZW (Real.exp u) (0 : OAI.LogBrunnMinkowski.Space N') = 0 := by
          ext k; simp [scaleXZW, packXYZW, h0x, h0y, h0z, h0w]
        simp [hs0, h0x, h0y, h0z, h0w, hF0, hG0]
      exact ⟨(Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd), hK_conv, hK_int⟩
    have hK_symm : ∀ u : ℝ, OAI.LogBrunnMinkowski.OriginSymmetric (K u) := by
      intro u p
      have hneg_mem : ∀ q : OAI.LogBrunnMinkowski.Space N', q ∈ K u → -q ∈ K u := by
        intro q hq
        have hsc_neg : scaleXZW (Real.exp u) (-q) = -(scaleXZW (Real.exp u) q) := by
          ext k; dsimp [scaleXZW, packXYZW]
          split_ifs with h1 h2 h3
          · exact congrFun (congrArg WithLp.ofLp (by rw [projX_linear.map_neg, smul_neg] : Real.exp u • projX (-q) = -(Real.exp u • projX q))) ⟨k.val, h1⟩
          · exact congrFun (congrArg WithLp.ofLp (projY_linear.map_neg q)) ⟨k.val - n, by omega⟩
          · exact congrFun (congrArg WithLp.ofLp (by rw [projZ_linear.map_neg, smul_neg] : Real.exp u • projZ (-q) = -(Real.exp u • projZ q))) ⟨k.val - (n + M), by omega⟩
          · exact congrFun (congrArg WithLp.ofLp (by rw [projW_linear.map_neg, smul_neg] : Real.exp u • projW (-q) = -(Real.exp u • projW q))) ⟨k.val - (n + M + M), by omega⟩
        refine ⟨?_, ?_, ?_⟩
        · change ‖projY (-q)‖ ≤ 1 - F (projX (-q)) / (M : ℝ)
          rw [projY_linear.map_neg, projX_linear.map_neg, norm_neg, hEF]; exact hq.1
        · change ‖projZ (scaleXZW (Real.exp u) (-q))‖ ≤ 1 - G (projX (scaleXZW (Real.exp u) (-q))) / (M : ℝ)
          rw [hsc_neg, projZ_linear.map_neg, projX_linear.map_neg, norm_neg, hEG]; exact hq.2.1
        · change ‖projW (scaleXZW (Real.exp u) (-q))‖ ≤ 1 - ‖projX (scaleXZW (Real.exp u) (-q))‖ ^ 2 / R ^ 2
          rw [hsc_neg, projW_linear.map_neg, projX_linear.map_neg, norm_neg, norm_neg]; exact hq.2.2
      exact ⟨hneg_mem p, fun hn => by simpa using hneg_mem (-p) hn⟩
    have h0_K : ∀ u : ℝ, (0 : OAI.LogBrunnMinkowski.Space N') ∈ K u := by
      intro u
      have h0x : projX (0 : OAI.LogBrunnMinkowski.Space N') = 0 := by ext i; rfl
      have h0y : projY (0 : OAI.LogBrunnMinkowski.Space N') = 0 := by ext i; rfl
      have h0z : projZ (0 : OAI.LogBrunnMinkowski.Space N') = 0 := by ext i; rfl
      have h0w : projW (0 : OAI.LogBrunnMinkowski.Space N') = 0 := by ext i; rfl
      have hs0 : scaleXZW (Real.exp u) (0 : OAI.LogBrunnMinkowski.Space N') = 0 := by
        ext k; simp [scaleXZW, packXYZW, h0x, h0y, h0z, h0w]
      exact ⟨by change ‖projY (0 : OAI.LogBrunnMinkowski.Space N')‖ ≤ _; simp [h0x, h0y, hF0],
             by change ‖projZ _‖ ≤ _; simp [hs0, h0x, h0z, hG0],
             by change ‖projW _‖ ≤ _; simp [hs0, h0x, h0w]⟩
    -- Step 1b: Inclusion `OAI.LogBrunnMinkowski.logCombination (K h) (K (-h)) (1/2) ⊆ K 0`
    have hcomb_sub : OAI.LogBrunnMinkowski.logCombination (K h) (K (-h)) (1 / 2) ⊆ K 0 := by
      intro p hp
      have hsup_bdd : ∀ u : ℝ, ∀ q : OAI.LogBrunnMinkowski.Space N', BddAbove ((fun a : OAI.LogBrunnMinkowski.Space N' => ⟪a, q⟫_ℝ) '' K u) := by
        intro u q
        exact ((hK_body u).1.image (continuous_id.inner continuous_const)).bddAbove
      have hsup_nn : ∀ u : ℝ, ∀ q : OAI.LogBrunnMinkowski.Space N', 0 ≤ OAI.LogBrunnMinkowski.support (K u) q := by
        intro u q
        exact le_csSup (hsup_bdd u q) ⟨0, h0_K u, inner_zero_left q⟩
      have hsup_le : ∀ u : ℝ, ∀ q : OAI.LogBrunnMinkowski.Space N', ∀ c : ℝ,
          (∀ a ∈ K u, ⟪a, q⟫_ℝ ≤ c) → OAI.LogBrunnMinkowski.support (K u) q ≤ c := by
        intro u q c hc
        exact csSup_le ⟨0, 0, h0_K u, inner_zero_left q⟩ (by rintro _ ⟨a, ha, rfl⟩; exact hc a ha)
      have hinner_prod : ∀ q : OAI.LogBrunnMinkowski.Space N',
          ⟪p, q⟫_ℝ ≤ (OAI.LogBrunnMinkowski.support (K h) q) ^ ((1 : ℝ) / 2) * (OAI.LogBrunnMinkowski.support (K (-h)) q) ^ ((1 : ℝ) / 2) := by
        intro q
        by_cases hq : q = 0
        · subst hq; simpa using mul_nonneg (Real.rpow_nonneg (hsup_nn h 0) _) (Real.rpow_nonneg (hsup_nn (-h) 0) _)
        · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
          have hunit : ‖‖q‖⁻¹ • q‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hqn.le), inv_mul_cancel₀ hqn.ne']
          have hmem : ⟪p, ‖q‖⁻¹ • q⟫_ℝ ≤
              (OAI.LogBrunnMinkowski.support (K h) (‖q‖⁻¹ • q)) ^ ((1 : ℝ) / 2) *
                (OAI.LogBrunnMinkowski.support (K (-h)) (‖q‖⁻¹ • q)) ^ ((1 : ℝ) / 2) := by
            have := hp (‖q‖⁻¹ • q) hunit
            have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
            simpa only [h12] using this
          have hhom : ∀ u : ℝ, OAI.LogBrunnMinkowski.support (K u) (‖q‖⁻¹ • q) = ‖q‖⁻¹ * OAI.LogBrunnMinkowski.support (K u) q := by
            intro u
            apply le_antisymm
            · refine hsup_le u _ _ fun a ha => ?_
              rw [real_inner_smul_right]
              exact mul_le_mul_of_nonneg_left (le_csSup (hsup_bdd u q) ⟨a, ha, rfl⟩) (inv_nonneg.2 hqn.le)
            · by_cases hs : OAI.LogBrunnMinkowski.support (K u) q = 0
              · rw [hs, mul_zero]; exact hsup_nn u _
              · have hmul : ‖q‖ * OAI.LogBrunnMinkowski.support (K u) (‖q‖⁻¹ • q) ≥ OAI.LogBrunnMinkowski.support (K u) q := by
                  refine hsup_le u q _ fun a ha => ?_
                  have hle : ⟪a, ‖q‖⁻¹ • q⟫_ℝ ≤ OAI.LogBrunnMinkowski.support (K u) (‖q‖⁻¹ • q) :=
                    le_csSup (hsup_bdd u (‖q‖⁻¹ • q)) ⟨a, ha, rfl⟩
                  rw [real_inner_smul_right] at hle
                  have := mul_le_mul_of_nonneg_left hle hqn.le
                  rwa [← mul_assoc, mul_inv_cancel₀ hqn.ne', one_mul] at this
                have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hqn.le)
                rwa [← mul_assoc, inv_mul_cancel₀ hqn.ne', one_mul] at this
          rw [real_inner_smul_right, hhom h, hhom (-h),
              Real.mul_rpow (inv_nonneg.2 hqn.le) (hsup_nn h q),
              Real.mul_rpow (inv_nonneg.2 hqn.le) (hsup_nn (-h) q)] at hmem
          have hinv_half : (‖q‖⁻¹) ^ ((1 : ℝ) / 2) * (‖q‖⁻¹) ^ ((1 : ℝ) / 2) = ‖q‖⁻¹ := by
            rw [← Real.rpow_add (inv_pos.2 hqn), show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
          have hrhs : (‖q‖⁻¹) ^ ((1 : ℝ) / 2) * OAI.LogBrunnMinkowski.support (K h) q ^ ((1 : ℝ) / 2) *
              ((‖q‖⁻¹) ^ ((1 : ℝ) / 2) * OAI.LogBrunnMinkowski.support (K (-h)) q ^ ((1 : ℝ) / 2)) =
              ‖q‖⁻¹ * (OAI.LogBrunnMinkowski.support (K h) q ^ ((1 : ℝ) / 2) * OAI.LogBrunnMinkowski.support (K (-h)) q ^ ((1 : ℝ) / 2)) := by
            calc _ = ((‖q‖⁻¹) ^ ((1 : ℝ) / 2) * (‖q‖⁻¹) ^ ((1 : ℝ) / 2)) *
                    (OAI.LogBrunnMinkowski.support (K h) q ^ ((1 : ℝ) / 2) * OAI.LogBrunnMinkowski.support (K (-h)) q ^ ((1 : ℝ) / 2)) := by ring
              _ = _ := by rw [hinv_half]
          rw [hrhs] at hmem
          have := mul_le_mul_of_nonneg_left hmem hqn.le
          simpa only [← mul_assoc, mul_inv_cancel₀ hqn.ne', one_mul] using this
      constructor
      · -- p ∈ Cset
        by_contra hnot
        obtain ⟨f, c, hfp_lt, hfC_gt⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hnot
        let q : OAI.LogBrunnMinkowski.Space N' := -((InnerProductSpace.toDual ℝ (OAI.LogBrunnMinkowski.Space N')).symm f)
        let c' : ℝ := -c
        have hfq : ∀ a : OAI.LogBrunnMinkowski.Space N', -f a = ⟪a, q⟫_ℝ := fun a => by
          change -f a = ⟪a, -((InnerProductSpace.toDual ℝ (OAI.LogBrunnMinkowski.Space N')).symm f)⟫_ℝ
          rw [inner_neg_right, real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
              LinearIsometryEquiv.apply_symm_apply]
        have hfp : c' < ⟪p, q⟫_ℝ := by rw [← hfq p]; dsimp [c']; linarith
        have hfC : ∀ a ∈ Cset, ⟪a, q⟫_ℝ < c' := fun a ha => by
          rw [← hfq a]; dsimp [c']; linarith [hfC_gt a ha]
        have hc0 : 0 < c' := by
          have := hfC 0 (h0_K 0).1; simpa using this
        have hs1 : OAI.LogBrunnMinkowski.support (K h) q ≤ c' := hsup_le h q c' fun a ha => (hfC a ha.1).le
        have hs2 : OAI.LogBrunnMinkowski.support (K (-h)) q ≤ c' := hsup_le (-h) q c' fun a ha => (hfC a ha.1).le
        have hle : ⟪p, q⟫_ℝ ≤ c' := calc
          ⟪p, q⟫_ℝ ≤ (OAI.LogBrunnMinkowski.support (K h) q) ^ ((1 : ℝ) / 2) * (OAI.LogBrunnMinkowski.support (K (-h)) q) ^ ((1 : ℝ) / 2) := hinner_prod q
          _ ≤ c' ^ ((1 : ℝ) / 2) * c' ^ ((1 : ℝ) / 2) :=
              mul_le_mul (Real.rpow_le_rpow (hsup_nn h q) hs1 (by norm_num))
                (Real.rpow_le_rpow (hsup_nn (-h) q) hs2 (by norm_num))
                (Real.rpow_nonneg (hsup_nn (-h) q) _) (Real.rpow_nonneg hc0.le _)
          _ = c' := by rw [← Real.rpow_add hc0, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
        linarith
      · -- scaleXZW (exp 0) p = p ∈ Dset
        have hsc0 : scaleXZW (Real.exp 0) p = p := by
          ext k; simp only [scaleXZW, Real.exp_zero, one_smul, pack_proj]
        rw [hsc0]
        by_contra hnot
        obtain ⟨f, c, hfp_lt, hfD_gt⟩ := geometric_hahn_banach_point_closed hD_conv hD_closed hnot
        let q : OAI.LogBrunnMinkowski.Space N' := -((InnerProductSpace.toDual ℝ (OAI.LogBrunnMinkowski.Space N')).symm f)
        let c' : ℝ := -c
        have hfq : ∀ a : OAI.LogBrunnMinkowski.Space N', -f a = ⟪a, q⟫_ℝ := fun a => by
          change -f a = ⟪a, -((InnerProductSpace.toDual ℝ (OAI.LogBrunnMinkowski.Space N')).symm f)⟫_ℝ
          rw [inner_neg_right, real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
              LinearIsometryEquiv.apply_symm_apply]
        have hfp : c' < ⟪p, q⟫_ℝ := by rw [← hfq p]; dsimp [c']; linarith
        have hfD : ∀ a ∈ Dset, ⟪a, q⟫_ℝ < c' := fun a ha => by
          rw [← hfq a]; dsimp [c']; linarith [hfD_gt a ha]
        have hc0 : 0 < c' := by
          have hs0 : scaleXZW (Real.exp 0) (0 : OAI.LogBrunnMinkowski.Space N') = 0 := by
            ext k; simp only [scaleXZW, Real.exp_zero, one_smul, pack_proj]
          have h0D : (0 : OAI.LogBrunnMinkowski.Space N') ∈ Dset := by
            have hh0 := (h0_K 0).2
            change scaleXZW (Real.exp 0) 0 ∈ Dset at hh0
            rwa [hs0] at hh0
          simpa using hfD 0 h0D
        have hqY : projY q = 0 := by
          by_contra hne
          have hpos : 0 < ⟪projY q, projY q⟫_ℝ := real_inner_self_pos.mpr hne
          let t : ℝ := c' / ⟪projY q, projY q⟫_ℝ + 1
          let a : OAI.LogBrunnMinkowski.Space N' := packXYZW 0 (t • projY q) 0 0
          have haD : a ∈ Dset := by
            refine ⟨?_, ?_⟩
            · change ‖projZ a‖ ≤ 1 - G (projX a) / (M : ℝ)
              simp [a, projZ_pack, projX_pack, hG0]
            · change ‖projW a‖ ≤ 1 - ‖projX a‖ ^ 2 / R ^ 2
              simp [a, projW_pack, projX_pack]
          have hlt := hfD a haD
          rw [inner_split] at hlt
          simp only [a, projX_pack, projY_pack, projZ_pack, projW_pack,
            inner_zero_left, zero_add, add_zero, real_inner_smul_left] at hlt
          have : t * ⟪projY q, projY q⟫_ℝ = c' + ⟪projY q, projY q⟫_ℝ := by
            dsimp [t]; field_simp [hpos.ne']
          linarith
        have hTq : ∀ u : ℝ, scaleXZW (Real.exp u) q = Real.exp u • q := by
          intro u; ext k
          change (if h1 : k.val < n then _ else _) = Real.exp u * q k
          split_ifs with h1 h2 h3
          · rfl
          · have hk : (projY q).ofLp ⟨k.val - n, by omega⟩ = 0 := by rw [hqY]; rfl
            have hqk : q.ofLp k = 0 := by
              have hidx : (⟨n + (k.val - n), by omega⟩ : Fin N') = k := Fin.ext (by dsimp; omega)
              change q.ofLp ⟨n + (k.val - n), by omega⟩ = 0 at hk
              rwa [hidx] at hk
            rw [hk, hqk, mul_zero]
          · change Real.exp u * q.ofLp ⟨n + M + (k.val - (n + M)), by omega⟩ = Real.exp u * q.ofLp k
            exact congrArg (Real.exp u * q.ofLp ·) (Fin.ext (by dsimp; omega))
          · change Real.exp u * q.ofLp ⟨n + M + M + (k.val - (n + M + M)), by omega⟩ = Real.exp u * q.ofLp k
            exact congrArg (Real.exp u * q.ofLp ·) (Fin.ext (by dsimp; omega))
        have hsup_sc : ∀ u : ℝ, OAI.LogBrunnMinkowski.support (K u) q ≤ Real.exp (-u) * c' := by
          intro u
          refine hsup_le u q _ fun a ha => ?_
          have hmemD : scaleXZW (Real.exp u) a ∈ Dset := ha.2
          have hlt : ⟪scaleXZW (Real.exp u) a, q⟫_ℝ < c' := hfD _ hmemD
          rw [inner_scaleXZW_self_adj, hTq u, real_inner_smul_right] at hlt
          have := mul_le_mul_of_nonneg_left hlt.le (Real.exp_pos (-u)).le
          rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
        have h1 := hsup_sc h
        have h2 := hsup_sc (-h)
        rw [neg_neg] at h2
        have hle : ⟪p, q⟫_ℝ ≤ c' := calc
          ⟪p, q⟫_ℝ ≤ (OAI.LogBrunnMinkowski.support (K h) q) ^ ((1 : ℝ) / 2) * (OAI.LogBrunnMinkowski.support (K (-h)) q) ^ ((1 : ℝ) / 2) := hinner_prod q
          _ ≤ (Real.exp (-h) * c') ^ ((1 : ℝ) / 2) * (Real.exp h * c') ^ ((1 : ℝ) / 2) :=
              mul_le_mul (Real.rpow_le_rpow (hsup_nn h q) h1 (by norm_num))
                (Real.rpow_le_rpow (hsup_nn (-h) q) h2 (by norm_num))
                (Real.rpow_nonneg (hsup_nn (-h) q) _) (Real.rpow_nonneg (by positivity) _)
          _ = ((Real.exp (-h) * c') * (Real.exp h * c')) ^ ((1 : ℝ) / 2) :=
              (Real.mul_rpow (by positivity) (by positivity)).symm
          _ = (c' ^ 2) ^ ((1 : ℝ) / 2) := by
              congr 1
              calc (Real.exp (-h) * c') * (Real.exp h * c')
                  = (Real.exp (-h) * Real.exp h) * (c' * c') := by ring
                _ = c' ^ 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, sq]
          _ = c' := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
        linarith
    -- Step 1c: Apply LogBrunnMinkowski.main at t = 1/2
    have hbm_ineq := hBM N' hN' (K h) (K (-h)) (hK_body h) (hK_body (-h))
      (hK_symm h) (hK_symm (-h)) (1 / 2) (by norm_num) (by norm_num)
    have hvol_le : (volume (K h)) ^ ((1 : ℝ) / 2) * (volume (K (-h))) ^ ((1 : ℝ) / 2) ≤ volume (K 0) := by
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12] at hbm_ineq
      exact hbm_ineq.trans (measure_mono hcomb_sub)
    -- Step 1d: Compute volume (K u) = ω_M^2 * ω_2 * exp(-u*(M+2)) * ofReal (J_M M u)
    let ωM := volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space M) 1)
    let ω2 := volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space 2) 1)
    have hωM : 0 < ωM ∧ ωM ≠ ⊤ := ball_vol_pos_ne_top
    have hω2 : 0 < ω2 ∧ ω2 ≠ ⊤ := ball_vol_pos_ne_top
    let constW : ℝ≥0∞ := ωM * ωM * ω2
    have hconst_pos : 0 < constW :=
      ENNReal.mul_pos (ENNReal.mul_pos hωM.1.ne' hωM.1.ne').ne' hω2.1.ne'
    have hconst_top : constW ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hωM.2 hωM.2) hω2.2
    have hJ_int : ∀ u : ℝ, Integrable (fun x : OAI.LogBrunnMinkowski.Space n =>
        (max (1 - F x / (M : ℝ)) 0) ^ M *
          ((max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M * χ (Real.exp u • x))) := by
      intro u
      have hcont_f : Continuous (fun x : OAI.LogBrunnMinkowski.Space n =>
          (max (1 - F x / (M : ℝ)) 0) ^ M *
            ((max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M * χ (Real.exp u • x))) := by
        dsimp [χ]; fun_prop
      have hbound_int : Integrable (indicator (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space n) (R * Real.exp (-u))) (fun _ => (1 : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (μ := volume) (hs := (isCompact_closedBall (0 : OAI.LogBrunnMinkowski.Space n) (R * Real.exp (-u))).measure_lt_top.ne) (C := (1 : ℝ)))
      refine hbound_int.mono' (hcont_f.aestronglyMeasurable (μ := volume)) ?_
      filter_upwards with x
      have hnn : 0 ≤ (max (1 - F x / (M : ℝ)) 0) ^ M *
          ((max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M * χ (Real.exp u • x)) :=
        mul_nonneg (pos_one_sub_div_pow_nonneg _ _)
          (mul_nonneg (pos_one_sub_div_pow_nonneg _ _) (sq_nonneg _))
      rw [Real.norm_of_nonneg hnn]
      by_cases hx : x ∈ Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space n) (R * Real.exp (-u))
      · rw [indicator_of_mem hx]
        have h1 := pos_one_sub_div_pow_le_one (hFnn x) M
        have h2 := pos_one_sub_div_pow_le_one (hGnn (Real.exp u • x)) M
        have h3 : χ (Real.exp u • x) ≤ 1 := by
          dsimp [χ]
          have : max (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2) 0 ≤ 1 :=
            max_le (by linarith [div_nonneg (sq_nonneg ‖Real.exp u • x‖) (sq_nonneg R)]) zero_le_one
          exact pow_le_one₀ (le_max_right _ _) this
        calc (max (1 - F x / (M : ℝ)) 0) ^ M *
              ((max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M * χ (Real.exp u • x))
            ≤ 1 * (1 * 1) :=
              mul_le_mul h1 (mul_le_mul h2 h3 (sq_nonneg _) zero_le_one)
                (mul_nonneg (pos_one_sub_div_pow_nonneg _ _) (sq_nonneg _)) zero_le_one
          _ = 1 := by norm_num
      · rw [indicator_of_notMem hx]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        have hnorm_gt : R < ‖Real.exp u • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le]
          have := mul_lt_mul_of_pos_left hx (Real.exp_pos u)
          rwa [mul_comm R, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
        have hχ0 : χ (Real.exp u • x) = 0 := by
          dsimp [χ]
          have : 1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2 ≤ 0 := by
            rw [sub_nonpos, one_le_div (by positivity)]; nlinarith
          rw [max_eq_right this]; norm_num
        rw [hχ0, mul_zero, mul_zero]
    have hvol_eq : ∀ u : ℝ,
        volume (K u) = constW * ENNReal.ofReal (Real.exp (-u * (M + 2 : ℝ))) * ENNReal.ofReal (J_M M u) := by
      intro u
      have hset : K u = {p : OAI.LogBrunnMinkowski.Space N' |
          ‖projY p‖ ≤ 1 - F (projX p) / (M : ℝ) ∧
          ‖projZ p‖ ≤ Real.exp (-u) * (1 - G (Real.exp u • projX p) / (M : ℝ)) ∧
          ‖projW p‖ ≤ Real.exp (-u) * (1 - ‖Real.exp u • projX p‖ ^ 2 / R ^ 2)} := by
        ext p; constructor <;> intro hp
        · refine ⟨hp.1, ?_, ?_⟩
          · have hz := hp.2.1
            change ‖projZ (scaleXZW (Real.exp u) p)‖ ≤ 1 - G (projX (scaleXZW (Real.exp u) p)) / (M : ℝ) at hz
            simp only [scaleXZW, projZ_pack, projX_pack, norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le] at hz
            have := mul_le_mul_of_nonneg_left hz (Real.exp_pos (-u)).le
            rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
          · have hw := hp.2.2
            change ‖projW (scaleXZW (Real.exp u) p)‖ ≤ 1 - ‖projX (scaleXZW (Real.exp u) p)‖ ^ 2 / R ^ 2 at hw
            simp only [scaleXZW, projW_pack, projX_pack, norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le] at hw
            have hmul := mul_le_mul_of_nonneg_left hw (Real.exp_pos (-u)).le
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
            simpa only [norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le] using hmul
        · refine ⟨hp.1, ?_, ?_⟩
          · change ‖projZ (scaleXZW (Real.exp u) p)‖ ≤ 1 - G (projX (scaleXZW (Real.exp u) p)) / (M : ℝ)
            simp only [scaleXZW, projZ_pack, projX_pack, norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le]
            have hmul := mul_le_mul_of_nonneg_left hp.2.1 (Real.exp_pos u).le
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
            exact hmul
          · change ‖projW (scaleXZW (Real.exp u) p)‖ ≤ 1 - ‖projX (scaleXZW (Real.exp u) p)‖ ^ 2 / R ^ 2
            simp only [scaleXZW, projW_pack, projX_pack, norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le]
            have hmul := mul_le_mul_of_nonneg_left hp.2.2 (Real.exp_pos u).le
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
            simpa only [norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le] using hmul
      rw [hset, volume_eq_lintegral_slices
        (fun x => 1 - F x / (M : ℝ))
        (fun x => Real.exp (-u) * (1 - G (Real.exp u • x) / (M : ℝ)))
        (fun x => Real.exp (-u) * (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2))
        (by fun_prop) (by fun_prop) (by fun_prop)]
      have hcongr : ∀ x : OAI.LogBrunnMinkowski.Space n,
          volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space M) (1 - F x / (M : ℝ))) *
          volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space M) (Real.exp (-u) * (1 - G (Real.exp u • x) / (M : ℝ)))) *
          volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space 2) (Real.exp (-u) * (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2))) =
          constW * ENNReal.ofReal (Real.exp (-u * (M + 2 : ℝ))) *
          ENNReal.ofReal ((max (1 - F x / (M : ℝ)) 0) ^ M *
            ((max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M * χ (Real.exp u • x))) := by
        intro x
        rw [show volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space M) (1 - F x / (M : ℝ))) =
              ENNReal.ofReal ((max (1 - F x / (M : ℝ)) 0) ^ M) * ωM from volume_closedBall_eq hM _,
            show volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space M) (Real.exp (-u) * (1 - G (Real.exp u • x) / (M : ℝ)))) =
              ENNReal.ofReal ((max (Real.exp (-u) * (1 - G (Real.exp u • x) / (M : ℝ))) 0) ^ M) * ωM from volume_closedBall_eq hM _,
            show volume (Metric.closedBall (0 : OAI.LogBrunnMinkowski.Space 2) (Real.exp (-u) * (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2))) =
              ENNReal.ofReal ((max (Real.exp (-u) * (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2)) 0) ^ 2) * ω2 from volume_closedBall_eq (by omega) _]
        have hm1 : max (Real.exp (-u) * (1 - G (Real.exp u • x) / (M : ℝ))) 0 =
            Real.exp (-u) * max (1 - G (Real.exp u • x) / (M : ℝ)) 0 := by
          rw [mul_max_of_nonneg _ _ (Real.exp_pos (-u)).le, mul_zero]
        have hm2 : max (Real.exp (-u) * (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2)) 0 =
            Real.exp (-u) * max (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2) 0 := by
          rw [mul_max_of_nonneg _ _ (Real.exp_pos (-u)).le, mul_zero]
        rw [hm1, hm2, mul_pow, mul_pow]
        have hexp_eq : Real.exp (-u) ^ M * Real.exp (-u) ^ 2 = Real.exp (-u * (M + 2 : ℝ)) := by
          rw [← pow_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hpos_all :
            ENNReal.ofReal ((max (1 - F x / (M : ℝ)) 0) ^ M) *
            ENNReal.ofReal (Real.exp (-u) ^ M * (max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M) *
            ENNReal.ofReal (Real.exp (-u) ^ 2 * χ (Real.exp u • x)) =
            ENNReal.ofReal (Real.exp (-u * (M + 2 : ℝ))) *
            ENNReal.ofReal ((max (1 - F x / (M : ℝ)) 0) ^ M *
              ((max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M * χ (Real.exp u • x))) := by
          rw [← ENNReal.ofReal_mul (pos_one_sub_div_pow_nonneg _ _),
              ← ENNReal.ofReal_mul (mul_nonneg (pos_one_sub_div_pow_nonneg _ _) (by positivity)),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1; rw [← hexp_eq]; ring
        dsimp only [constW, ωM, ω2, χ]
        calc ENNReal.ofReal ((max (1 - F x / (M : ℝ)) 0) ^ M) * ωM *
              (ENNReal.ofReal (Real.exp (-u) ^ M * (max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M) * ωM) *
              (ENNReal.ofReal (Real.exp (-u) ^ 2 * (max (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2) 0) ^ 2) * ω2)
            = (ωM * ωM * ω2) *
              (ENNReal.ofReal ((max (1 - F x / (M : ℝ)) 0) ^ M) *
               ENNReal.ofReal (Real.exp (-u) ^ M * (max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M) *
               ENNReal.ofReal (Real.exp (-u) ^ 2 * (max (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2) 0) ^ 2)) := by ring
          _ = _ := by rw [hpos_all]; ring
      simp_rw [hcongr]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hconst_top ENNReal.ofReal_ne_top)]
      congr 1
      have hnn : ∀ x : OAI.LogBrunnMinkowski.Space n, 0 ≤ (max (1 - F x / (M : ℝ)) 0) ^ M *
          ((max (1 - G (Real.exp u • x) / (M : ℝ)) 0) ^ M * χ (Real.exp u • x)) := fun x =>
        mul_nonneg (pos_one_sub_div_pow_nonneg _ _)
          (mul_nonneg (pos_one_sub_div_pow_nonneg _ _) (sq_nonneg _))
      exact (ofReal_integral_eq_lintegral_ofReal (hJ_int u) (Eventually.of_forall hnn)).symm
    have hJ_nn : ∀ u : ℝ, 0 ≤ J_M M u := fun u =>
      integral_nonneg fun x => mul_nonneg (pos_one_sub_div_pow_nonneg _ _)
        (mul_nonneg (pos_one_sub_div_pow_nonneg _ _) (sq_nonneg _))
    rw [hvol_eq h, hvol_eq (-h), hvol_eq 0] at hvol_le
    simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] at hvol_le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hvol_le
    have hc_half : constW ^ ((1 : ℝ) / 2) * constW ^ ((1 : ℝ) / 2) = constW := by
      rw [← ENNReal.rpow_add _ _ hconst_pos.ne' hconst_top, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    have he_half :
        ENNReal.ofReal (Real.exp (-h * (M + 2 : ℝ))) ^ ((1 : ℝ) / 2) *
        ENNReal.ofReal (Real.exp (- -h * (M + 2 : ℝ))) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have : -h * (M + 2 : ℝ) + - -h * (M + 2 : ℝ) = 0 := by ring
      rw [this, Real.exp_zero, ENNReal.ofReal_one, ENNReal.one_rpow]
    have hrearr :
        constW * (ENNReal.ofReal (J_M M h) ^ ((1 : ℝ) / 2) * ENNReal.ofReal (J_M M (-h)) ^ ((1 : ℝ) / 2)) ≤
        constW * ENNReal.ofReal (J_M M 0) := by
      calc constW * (ENNReal.ofReal (J_M M h) ^ ((1 : ℝ) / 2) * ENNReal.ofReal (J_M M (-h)) ^ ((1 : ℝ) / 2))
          = (constW ^ ((1 : ℝ) / 2) * constW ^ ((1 : ℝ) / 2)) *
            (ENNReal.ofReal (Real.exp (-h * (M + 2 : ℝ))) ^ ((1 : ℝ) / 2) *
             ENNReal.ofReal (Real.exp (- -h * (M + 2 : ℝ))) ^ ((1 : ℝ) / 2)) *
            (ENNReal.ofReal (J_M M h) ^ ((1 : ℝ) / 2) * ENNReal.ofReal (J_M M (-h)) ^ ((1 : ℝ) / 2)) := by
              rw [hc_half, he_half, mul_one]
        _ = (constW ^ ((1 : ℝ) / 2) * ENNReal.ofReal (Real.exp (-h * (M + 2 : ℝ))) ^ ((1 : ℝ) / 2) *
              ENNReal.ofReal (J_M M h) ^ ((1 : ℝ) / 2)) *
            (constW ^ ((1 : ℝ) / 2) * ENNReal.ofReal (Real.exp (- -h * (M + 2 : ℝ))) ^ ((1 : ℝ) / 2) *
              ENNReal.ofReal (J_M M (-h)) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ constW * ENNReal.ofReal (J_M M 0) := by
            simpa only [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hvol_le
    have hcancel := (ENNReal.mul_le_mul_iff_right hconst_pos.ne' hconst_top).mp hrearr
    rw [ENNReal.ofReal_rpow_of_nonneg (hJ_nn h) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (hJ_nn (-h)) (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hJ_nn h) _)] at hcancel
    have hreal : (J_M M h) ^ ((1 : ℝ) / 2) * (J_M M (-h)) ^ ((1 : ℝ) / 2) ≤ J_M M 0 :=
      (ENNReal.ofReal_le_ofReal_iff (hJ_nn 0)).mp hcancel
    have hsq := mul_self_le_mul_self (mul_nonneg (Real.rpow_nonneg (hJ_nn h) _) (Real.rpow_nonneg (hJ_nn (-h)) _)) hreal
    have hlhs : ((J_M M h) ^ ((1 : ℝ) / 2) * (J_M M (-h)) ^ ((1 : ℝ) / 2)) *
        ((J_M M h) ^ ((1 : ℝ) / 2) * (J_M M (-h)) ^ ((1 : ℝ) / 2)) = J_M M h * J_M M (-h) := by
      calc _ = ((J_M M h) ^ ((1 : ℝ) / 2) * (J_M M h) ^ ((1 : ℝ) / 2)) *
               ((J_M M (-h)) ^ ((1 : ℝ) / 2) * (J_M M (-h)) ^ ((1 : ℝ) / 2)) := by ring
        _ = ((J_M M h) ^ (1 : ℝ)) * ((J_M M (-h)) ^ (1 : ℝ)) := by
              rw [← Real.rpow_add' (hJ_nn h) (by norm_num), ← Real.rpow_add' (hJ_nn (-h)) (by norm_num)]
              norm_num
        _ = J_M M h * J_M M (-h) := by simp
    rw [hlhs, ← sq] at hsq
    exact hsq
  -- Step 2: Limit M → ∞ via DCT for u ∈ {h, -h, 0}
  have hlim : ∀ u : ℝ, Tendsto (fun M : ℕ => J_M M u) atTop (𝓝 (J u)) :=
    fun u => tendsto_J_M hCF hCG hEF hEG hSF hSG hF0 hG0 hR u
  have hL : Tendsto (fun M : ℕ => J_M M h * J_M M (-h)) atTop (𝓝 (J h * J (-h))) :=
    (hlim h).mul (hlim (-h))
  have hRlim : Tendsto (fun M : ℕ => J_M M 0 ^ 2) atTop (𝓝 (J 0 ^ 2)) :=
    (hlim 0).pow 2
  have hfinal := le_of_tendsto_of_tendsto hL hRlim (by filter_upwards [eventually_ge_atTop 1] with M hM; exact hstep M hM)
  simpa only [J, Real.exp_zero, one_smul] using hfinal


private lemma lc_sub_const {n : ℕ} (F : OMA.S_mo_222316.E n → ℝ) (c : ℝ) :
    OMA.S_mo_222316.lc (fun x => F x - c) = fun x => Real.exp c * OMA.S_mo_222316.lc F x := by
  ext x
  simp only [OMA.S_mo_222316.lc]
  rw [neg_sub, sub_eq_add_neg, Real.exp_add]

/-- Shifting `F` by a constant `-c` rescales `rad (lc F)` by `exp c`. -/
private lemma rad_lc_sub_const {n : ℕ} (F : OMA.S_mo_222316.E n → ℝ) (c : ℝ) (x : OMA.S_mo_222316.E n) :
    OMA.S_mo_222316.rad (OMA.S_mo_222316.lc (fun y => F y - c)) x =
      Real.exp c * OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x := by
  have hlc : OMA.S_mo_222316.lc (fun y => F y - c) = Real.exp c • OMA.S_mo_222316.lc F := by
    ext y
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun (lc_sub_const F c) y
  rw [OMA.S_mo_222316.rad, OMA.S_mo_222316.rad, hlc, inner_gradient_left, inner_gradient_left,
    fderiv_const_smul_field]
  rfl

/-- Origin-shift reduction: `H2` implies the correlation inequality for any `n ≥ 2` and smooth even
convex `F, G` where `F` is non-radial, without assuming `F 0 = 0` or `G 0 = 0`. -/

theorem corr_of_logBM (hBM : OAI.LogBMProp)
    (n : ℕ) (F G : OMA.S_mo_222316.E n → ℝ)
    (hCF : ConvexOn ℝ Set.univ F) (hCG : ConvexOn ℝ Set.univ G)
    (hEF : ∀ x, F (-x) = F x) (hEG : ∀ x, G (-x) = G x)
    (hSF : ContDiff ℝ (⊤ : ℕ∞) F) (hSG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hI1 : MeasureTheory.Integrable (fun x => OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x))
    (hI2 : MeasureTheory.Integrable (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x))
    (hI3 : MeasureTheory.Integrable (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x))
    (hI4 : MeasureTheory.Integrable (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x)) :
    (∫ x, OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) *
        (∫ x, OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) ≤
      (∫ x, OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) *
        ∫ x, OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x := by
  let F' : OMA.S_mo_222316.E n → ℝ := fun x => F x - F 0
  let G' : OMA.S_mo_222316.E n → ℝ := fun x => G x - G 0
  have hCF' : ConvexOn ℝ Set.univ F' :=
    ⟨convex_univ, fun x hx y hy a b ha hb hab => by
      have h := hCF.2 hx hy ha hb hab
      simp only [smul_eq_mul] at h ⊢
      have h0 : a * F 0 + b * F 0 = F 0 := by linear_combination F 0 * hab
      linarith⟩
  have hCG' : ConvexOn ℝ Set.univ G' :=
    ⟨convex_univ, fun x hx y hy a b ha hb hab => by
      have h := hCG.2 hx hy ha hb hab
      simp only [smul_eq_mul] at h ⊢
      have h0 : a * G 0 + b * G 0 = G 0 := by linear_combination G 0 * hab
      linarith⟩
  have hEF' : ∀ x, F' (-x) = F' x := fun x => by simp [F', hEF]
  have hEG' : ∀ x, G' (-x) = G' x := fun x => by simp [G', hEG]
  have hSF' : ContDiff ℝ (⊤ : ℕ∞) F' := hSF.sub contDiff_const
  have hSG' : ContDiff ℝ (⊤ : ℕ∞) G' := hSG.sub contDiff_const
  have hEq1 : (fun x => lc F' x * lc G' x) =
      fun x => (Real.exp (F 0) * Real.exp (G 0)) * (lc F x * lc G x) := by
    ext x; dsimp [F', G']
    rw [congr_fun (lc_sub_const F (F 0)) x, congr_fun (lc_sub_const G (G 0)) x]; ring
  have hEq2 : (fun x => rad (lc F') x * lc G' x) =
      fun x => (Real.exp (F 0) * Real.exp (G 0)) * (rad (lc F) x * lc G x) := by
    ext x; dsimp [F', G']
    rw [rad_lc_sub_const F (F 0) x, congr_fun (lc_sub_const G (G 0)) x]; ring
  have hEq3 : (fun x => rad (lc G') x * lc F' x) =
      fun x => (Real.exp (F 0) * Real.exp (G 0)) * (rad (lc G) x * lc F x) := by
    ext x; dsimp [F', G']
    rw [rad_lc_sub_const G (G 0) x, congr_fun (lc_sub_const F (F 0)) x]; ring
  have hEq4 : (fun x => rad (lc F') x * rad (lc G') x) =
      fun x => (Real.exp (F 0) * Real.exp (G 0)) * (rad (lc F) x * rad (lc G) x) := by
    ext x; dsimp [F', G']
    rw [rad_lc_sub_const F (F 0) x, rad_lc_sub_const G (G 0) x]; ring
  have hScaled :
      (∫ x, rad (lc F') x * lc G' x) * (∫ x, rad (lc G') x * lc F' x) ≤
        (∫ x, rad (lc F') x * rad (lc G') x) * ∫ x, lc F' x * lc G' x := by
    rw [corr_iff_compact_dilation hSF' hSG'
      (hEq1 ▸ hI1.const_mul _) (hEq2 ▸ hI2.const_mul _)
      (hEq3 ▸ hI3.const_mul _) (hEq4 ▸ hI4.const_mul _)]
    intro ε hε
    refine ⟨1, zero_lt_one, fun R hR => ⟨1, zero_lt_one, fun h hh _ => ?_⟩⟩
    have hbd := compact_dilation_of_logBM hBM hCF' hCG' hEF' hEG'
      hSF'.continuous hSG'.continuous (sub_self (F 0)) (sub_self (G 0))
      (lt_of_lt_of_le zero_lt_one hR) hh
    have hnn : 0 ≤ ε * h ^ 2 := mul_nonneg hε.le (sq_nonneg h)
    linarith
  rw [hEq2, hEq3, hEq4, hEq1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hScaled
  have hPos : 0 < (Real.exp (F 0) * Real.exp (G 0)) * (Real.exp (F 0) * Real.exp (G 0)) := by
    positivity
  have hScaled' :
      ((Real.exp (F 0) * Real.exp (G 0)) * (Real.exp (F 0) * Real.exp (G 0))) *
        ((∫ x, rad (lc F) x * lc G x) * (∫ x, rad (lc G) x * lc F x)) ≤
      ((Real.exp (F 0) * Real.exp (G 0)) * (Real.exp (F 0) * Real.exp (G 0))) *
        ((∫ x, rad (lc F) x * rad (lc G) x) * ∫ x, lc F x * lc G x) := by
    linarith
  exact le_of_mul_le_mul_left hScaled' hPos

end Mo222316H4

theorem OMA.solution : OMA.R_mo_222316_R2.H4 :=
  fun hBM n F G hCF hCG hEF hEG hSF hSG hI1 hI2 hI3 hI4 =>
    Mo222316H4.corr_of_logBM hBM n F G hCF hCG hEF hEG hSF hSG hI1 hI2 hI3 hI4
