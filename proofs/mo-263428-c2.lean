import OMAStatements.S_mo_263428_c2

namespace OMA.P_mo_263428_c2
open OMA.S_mo_263428_c2 Filter Topology

lemma expSum (z : ℂ) : HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

lemma partOne (s z : ℂ) (hs : 0 < s.re) (hz : 0 < z.re) :
    lowerGamma s z =
      ∫ t in (0 : ℝ)..1, ((t : ℂ) * z) ^ (s - 1) * Complex.exp (-((t : ℂ) * z)) * z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hzs : z ^ s = z ^ (s - 1) * z := by
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one]
    field_simp
  have key : HasSum (fun k : ℕ => ∫ t in (0 : ℝ)..1,
      z ^ s * ((-z) ^ k / (k.factorial : ℂ)) * (t : ℂ) ^ (s - 1 + k))
      (∫ t in (0 : ℝ)..1, ((t : ℂ) * z) ^ (s - 1) * Complex.exp (-((t : ℂ) * z)) * z) := by
    have hsum := (Real.summable_pow_div_factorial ‖z‖)
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k t => ‖z ^ s‖ * (‖z‖ ^ k / (k.factorial : ℝ)) * t ^ (s.re - 1)) ?_ ?_ ?_ ?_ ?_
    · intro k
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · intro k
      refine Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 ?_
      simp
    · refine Eventually.of_forall fun t _ => ?_
      exact (hsum.mul_left _).mul_right _
    · simp_rw [tsum_mul_right]
      refine (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    · refine Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      have h1 : ((t : ℂ) * z) ^ (s - 1) = (t : ℂ) ^ (s - 1) * z ^ (s - 1) := by
        have hl := Complex.log_ofReal_mul ht.1 hz0
        rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ht0 hz0), hl,
          Complex.cpow_def_of_ne_zero ht0, Complex.cpow_def_of_ne_zero hz0, ← Complex.exp_add,
          ← Complex.ofReal_log ht.1.le]
        ring_nf
      have h2 := (expSum (-((t : ℂ) * z))).mul_left ((t : ℂ) ^ (s - 1) * z ^ s)
      have e1 : (fun k : ℕ => z ^ s * ((-z) ^ k / (k.factorial : ℂ)) * (t : ℂ) ^ (s - 1 + k)) =
          fun k : ℕ => (t : ℂ) ^ (s - 1) * z ^ s * ((-((t : ℂ) * z)) ^ k / (k.factorial : ℂ)) := by
        funext k
        rw [Complex.cpow_add _ _ ht0, Complex.cpow_natCast,
          show -((t : ℂ) * z) = t * (-z) by ring, mul_pow]
        ring
      have e2 : ((t : ℂ) * z) ^ (s - 1) * Complex.exp (-((t : ℂ) * z)) * z =
          (t : ℂ) ^ (s - 1) * z ^ s * Complex.exp (-((t : ℂ) * z)) := by
        rw [h1, hzs]
        ring
      rw [e1, e2]
      exact h2
  rw [← key.tsum_eq, lowerGamma, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hre : 0 < (s + k).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    positivity
  have hne : s + k ≠ 0 := fun h => by simp [h] at hre
  rw [intervalIntegral.integral_const_mul, integral_cpow]
  · rw [show s - 1 + (k : ℂ) + 1 = s + k by ring]
    simp only [Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
      Complex.zero_cpow hne, sub_zero]
    field_simp
  · left
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
    have : (0 : ℝ) ≤ k := by positivity
    linarith

lemma absTop : Tendsto (fun b : ℝ => |b|) (cocompact ℝ) atTop :=
  tendsto_norm_cocompact_atTop (E := ℝ)

lemma normRatio (a u : ℝ) :
    Tendsto (fun b : ℝ => ((a : ℂ) + b * Complex.I) / ((u : ℂ) + b * Complex.I))
      (cocompact ℝ) (𝓝 1) := by
  have h : Tendsto (fun b : ℝ => ((a - u : ℝ) : ℂ) / ((u : ℂ) + b * Complex.I))
      (cocompact ℝ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (absTop.const_div_atTop |a - u|)
    filter_upwards [absTop.eventually_ge_atTop 1] with b hb
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    have := Complex.abs_im_le_norm ((u : ℂ) + b * Complex.I)
    simp at this
    gcongr
  have h' := h.const_add 1
  rw [add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [absTop.eventually_ge_atTop 1] with b hb
  have hne : (u : ℂ) + b * Complex.I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    simp [this] at hb
    linarith
  push_cast
  field_simp
  ring

lemma sumLim (a : ℝ) (z : ℂ) :
    Tendsto (fun b : ℝ => ∑' k : ℕ, ((a : ℂ) + b * Complex.I) *
      ((-z) ^ k / ((k.factorial : ℂ) * ((a : ℂ) + b * Complex.I + k))))
      (cocompact ℝ) (𝓝 (Complex.exp (-z))) := by
  rw [← (expSum (-z)).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k : ℕ => (|a| + 1) * (‖z‖ ^ k / (k.factorial : ℝ)))
    ((Real.summable_pow_div_factorial ‖z‖).mul_left _) ?_ ?_
  · intro k
    have h := (normRatio a (a + k)).const_mul ((-z) ^ k / (k.factorial : ℂ))
    rw [mul_one] at h
    refine h.congr fun b => ?_
    push_cast
    rw [show (a : ℂ) + k + b * Complex.I = a + b * Complex.I + k by ring]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · filter_upwards [absTop.eventually_ge_atTop 1] with b hb k
    have h1 := Complex.abs_im_le_norm ((a : ℂ) + b * Complex.I + k)
    simp at h1
    have h2 : ‖(a : ℂ) + b * Complex.I‖ ≤ |a| + |b| := by
      refine (norm_add_le _ _).trans ?_
      simp
    have h3 : ‖(a : ℂ) + b * Complex.I‖ / ‖(a : ℂ) + b * Complex.I + k‖ ≤ |a| + 1 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg a]
    calc _ = ‖(a : ℂ) + b * Complex.I‖ / ‖(a : ℂ) + b * Complex.I + k‖ *
          (‖z‖ ^ k / (k.factorial : ℝ)) := by
          rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
          simp only [div_eq_mul_inv, mul_inv]
          ring
      _ ≤ _ := by gcongr

lemma argEq (c d : ℝ) (hc : 0 < c) :
    ((c : ℂ) + d * Complex.I).arg = Real.arctan (d / c) := by
  have h : |((c : ℂ) + d * Complex.I).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using hc))
  rw [abs_lt] at h
  rw [← Real.arctan_tan h.1 h.2, Complex.tan_arg]
  simp

lemma partTwo (a c d : ℝ) (hc : 0 < c) :
    Asymptotics.IsEquivalent (cocompact ℝ)
      (fun b : ℝ => ‖lowerGamma (a + b * Complex.I) (c + d * Complex.I)‖)
      (fun b : ℝ => ‖(c + d * Complex.I : ℂ)‖ ^ a *
        Real.exp (-c - b * Real.arctan (d / c)) / |b|) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hz0 : (c : ℂ) + d * Complex.I ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have h1 := (sumLim a (c + d * Complex.I)).norm
  have h2 := (normRatio 0 a).norm
  have h3 := (h1.mul h2).mul_const (Real.exp c)
  have e : ‖Complex.exp (-((c : ℂ) + d * Complex.I))‖ * ‖(1 : ℂ)‖ * Real.exp c = 1 := by
    rw [Complex.norm_exp, norm_one, mul_one, ← Real.exp_add]
    simp
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [absTop.eventually_ge_atTop 1] with b hb
  have hb0 : 0 < |b| := by linarith
  have hs : 0 < ‖(a : ℂ) + b * Complex.I‖ := by
    have := Complex.abs_im_le_norm ((a : ℂ) + b * Complex.I)
    simp at this
    linarith
  have hn : 0 < ‖(c : ℂ) + d * Complex.I‖ := norm_pos_iff.2 hz0
  have hp := Real.rpow_pos_of_pos hn a
  rw [Pi.div_apply, lowerGamma, tsum_mul_left, norm_mul, norm_mul, norm_div,
    Complex.norm_cpow_of_ne_zero hz0, argEq c d hc]
  have e1 : Real.exp (-c - b * Real.arctan (d / c)) =
      (Real.exp c)⁻¹ * (Real.exp (Real.arctan (d / c) * b))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
    ring_nf
  have e2 : ‖((0 : ℝ) : ℂ) + b * Complex.I‖ = |b| := by simp
  have e3 : ((a : ℂ) + b * Complex.I).re = a := by simp
  have e4 : ((a : ℂ) + b * Complex.I).im = b := by simp
  rw [e1, e2, e3, e4]
  have hp' := hp.ne'
  have hs' := hs.ne'
  have hE := (Real.exp_pos c).ne'
  have hF := (Real.exp_pos (Real.arctan (d / c) * b)).ne'
  generalize ‖(c : ℂ) + d * Complex.I‖ ^ a = P at hp' ⊢
  generalize ‖∑' k : ℕ, (-((c : ℂ) + d * Complex.I)) ^ k / ((k.factorial : ℂ) * ((a : ℂ) + b * Complex.I + k))‖ = T
  generalize ‖(a : ℂ) + b * Complex.I‖ = N at hs' ⊢
  field_simp

end OMA.P_mo_263428_c2

theorem OMA.solution : type_of% @OMA.S_mo_263428_c2.main := by
  exact
  ⟨fun s z hs hz => OMA.P_mo_263428_c2.partOne s z hs hz,
    fun a c d hc => OMA.P_mo_263428_c2.partTwo a c d hc⟩
