import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R2_H2_R1

/-!
Step DirichletCharacter.distinct_prop_lt.R2.H2.R1.H1:
Explicit degree-50 self-dual Hermite-Gaussian Fourier certificate (U = 16/5)
giving F(0) + int_{[-1,1]} |a| F(a) da <= 1.320974 < 1321/1000.
-/

-- Credit: @benfavre

namespace DirichletH1Proof

open MeasureTheory Filter Topology Real Complex

/- Part 1: Physicist Hermite polynomials and Fourier eigenfunction identity -/

noncomputable def H : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * H (n + 1) x - 2 * ((n + 1 : ℕ) : ℝ) * H n x

lemma H_succ_succ (n : ℕ) (x : ℝ) :
    H (n + 2) x = 2 * x * H (n + 1) x - 2 * ((n + 1 : ℕ) : ℝ) * H n x := rfl

lemma hasDerivAt_H : ∀ n : ℕ, ∀ x : ℝ,
    HasDerivAt (H n) (if n = 0 then 0 else 2 * (n : ℝ) * H (n - 1) x) x
  | 0, x => by
    simpa [H] using hasDerivAt_const x (1 : ℝ)
  | 1, x => by
    have h : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hfun : H 1 = fun t : ℝ => 2 * t := funext fun _ => rfl
    rw [hfun]
    refine h.congr_deriv ?_
    simp [H]
  | n + 2, x => by
    have h1 := hasDerivAt_H (n + 1) x
    have h0 := hasDerivAt_H n x
    have hd1 : HasDerivAt (fun t => 2 * t * H (n + 1) t)
        (2 * H (n + 1) x + 2 * x * (2 * ((n + 1 : ℕ) : ℝ) * H n x)) x := by
      have h2x : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h1' : HasDerivAt (H (n + 1)) (2 * ((n + 1 : ℕ) : ℝ) * H n x) x := by
        simpa using h1
      have hm := h2x.mul h1'
      refine hm.congr_deriv ?_
      ring
    have hd0 : HasDerivAt (fun t => 2 * ((n + 1 : ℕ) : ℝ) * H n t)
        (2 * ((n + 1 : ℕ) : ℝ) * (if n = 0 then 0 else 2 * (n : ℝ) * H (n - 1) x)) x :=
      h0.const_mul _
    refine (hd1.sub hd0).congr_deriv ?_
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    cases n with
    | zero =>
      simp [H]
      ring
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      have hrec := H_succ_succ k x
      change 2 * H (k + 2) x + 2 * x * (2 * ((k + 2 : ℕ) : ℝ) * H (k + 1) x) -
          2 * ((k + 2 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) * H k x) =
          2 * ((k + 3 : ℕ) : ℝ) * H (k + 2) x
      push_cast at hrec ⊢
      linear_combination -2 * ((k : ℝ) + 2) * hrec

lemma continuous_H (n : ℕ) : Continuous (H n) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_H n x).continuousAt

lemma H_poly_bound : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |H n x| ≤ C * (1 + |x|) ^ n
  | 0 => ⟨1, by norm_num, fun x => by simp [H]⟩
  | 1 => ⟨2, by norm_num, fun x => by
      simp only [H, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), pow_one]
      linarith [abs_nonneg x]⟩
  | n + 2 => by
    obtain ⟨C1, hC1, hb1⟩ := H_poly_bound (n + 1)
    obtain ⟨C0, hC0, hb0⟩ := H_poly_bound n
    refine ⟨2 * C1 + 2 * ((n + 1 : ℕ) : ℝ) * C0, by positivity, fun x => ?_⟩
    rw [H_succ_succ]
    have hx : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
    have hx1 : |x| ≤ 1 + |x| := by linarith
    have hp0 : (1 + |x|) ^ n ≤ (1 + |x|) ^ (n + 2) := by
      have : (1 + |x|) ^ n * 1 ≤ (1 + |x|) ^ n * (1 + |x|) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      simpa [pow_add] using this
    have h2pos : (0 : ℝ) ≤ 2 := by norm_num
    have hnpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    calc |2 * x * H (n + 1) x - 2 * ((n + 1 : ℕ) : ℝ) * H n x|
        ≤ |2 * x * H (n + 1) x| + |2 * ((n + 1 : ℕ) : ℝ) * H n x| := abs_sub _ _
      _ = 2 * |x| * |H (n + 1) x| + 2 * ((n + 1 : ℕ) : ℝ) * |H n x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg h2pos, abs_of_nonneg hnpos]
      _ ≤ 2 * (1 + |x|) * (C1 * (1 + |x|) ^ (n + 1)) +
          2 * ((n + 1 : ℕ) : ℝ) * (C0 * (1 + |x|) ^ n) := by
          gcongr
          · exact hb1 x
          · exact hb0 x
      _ ≤ 2 * C1 * (1 + |x|) ^ (n + 2) +
          2 * ((n + 1 : ℕ) : ℝ) * C0 * (1 + |x|) ^ (n + 2) := by
          have hpow : (1 + |x|) * (1 + |x|) ^ (n + 1) = (1 + |x|) ^ (n + 2) := by ring
          have h1 : 2 * (1 + |x|) * (C1 * (1 + |x|) ^ (n + 1)) = 2 * C1 * (1 + |x|) ^ (n + 2) := by
            linarith [congrArg (fun t => 2 * C1 * t) hpow]
          have h2 : 2 * ((n + 1 : ℕ) : ℝ) * (C0 * (1 + |x|) ^ n) ≤
              2 * ((n + 1 : ℕ) : ℝ) * C0 * (1 + |x|) ^ (n + 2) := by
            have := mul_le_mul_of_nonneg_left hp0 (by positivity : 0 ≤ 2 * ((n + 1 : ℕ) : ℝ) * C0)
            linarith
          linarith
      _ = (2 * C1 + 2 * ((n + 1 : ℕ) : ℝ) * C0) * (1 + |x|) ^ (n + 2) := by ring

lemma integrable_pow_abs_mul_exp_neg_half (n : ℕ) :
    Integrable (fun x : ℝ => (1 + |x|) ^ n * Real.exp (-x ^ 2 / 2)) volume := by
  have hcont : Continuous (fun x : ℝ => (1 + |x|) ^ n * Real.exp (-x ^ 2 / 2)) := by
    fun_prop
  have htend : Tendsto (fun x : ℝ => (1 + x) ^ n * Real.exp (-x ^ 2 / 4)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ n * Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    have hquad : Tendsto (fun x : ℝ => x ^ 2 / 4) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num) (tendsto_pow_atTop (by norm_num))
    have hcomp := (h1.comp hquad).const_mul ((4 : ℝ) ^ n)
    rw [mul_zero] at hcomp
    refine squeeze_zero_norm' ?_ hcomp
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : 1 + x ≤ 4 * (x ^ 2 / 4) := by nlinarith
    have hpow : (1 + x) ^ n ≤ (4 * (x ^ 2 / 4)) ^ n :=
      pow_le_pow_left₀ (by positivity) hle n
    calc (1 + x) ^ n * Real.exp (-x ^ 2 / 4)
        ≤ (4 * (x ^ 2 / 4)) ^ n * Real.exp (-x ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = (4 : ℝ) ^ n * ((x ^ 2 / 4) ^ n * Real.exp (-(x ^ 2 / 4))) := by
          rw [mul_pow]; ring_nf
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend 1 (by norm_num))
  let R := max M 1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun x : ℝ => (1 + |x|) ^ n * Real.exp (-x ^ 2 / 4)) (Set.Icc (-R) R) by
      fun_prop)
  let K := max B 1
  have hdom : Integrable (fun x : ℝ => K * Real.exp (-x ^ 2 / 4)) volume := by
    have hg : Integrable (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    convert hg.const_mul K using 1
    ext x; ring_nf
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : Real.exp (-x ^ 2 / 2) = Real.exp (-x ^ 2 / 4) * Real.exp (-x ^ 2 / 4) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  by_cases hxr : |x| ≤ R
  · have hb := hB x (abs_le.mp hxr)
    rw [Real.norm_of_nonneg (by positivity)] at hb
    exact hb.trans (le_max_left _ _)
  · have hgt : R < |x| := lt_of_not_ge hxr
    have hMle : M ≤ |x| := (le_max_left M 1).trans hgt.le
    have hspec := hM |x| hMle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), sq_abs] at hspec
    exact hspec.le.trans (le_max_right _ _)

lemma integrable_H_mul_exp_cexp (n : ℕ) (y : ℝ) :
    Integrable (fun u : ℝ =>
      ((H n u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * u * y)) volume := by
  obtain ⟨C, hC, hb⟩ := H_poly_bound n
  have hcont : Continuous (fun u : ℝ =>
      ((H n u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * u * y)) := by
    have := continuous_H n
    fun_prop
  refine ((integrable_pow_abs_mul_exp_neg_half n).const_mul C).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  have hcexp : ‖Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))‖ = 1 := by
    have : Complex.I * (u : ℂ) * (y : ℂ) = ((u * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hcexp, mul_one]
  calc |H n u| * Real.exp (-u ^ 2 / 2)
      ≤ (C * (1 + |u|) ^ n) * Real.exp (-u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (hb u) (Real.exp_nonneg _)
    _ = C * ((1 + |u|) ^ n * Real.exp (-u ^ 2 / 2)) := by ring

lemma integrable_H_mul_exp_cos (n : ℕ) (y : ℝ) :
    Integrable (fun u : ℝ => H n u * Real.exp (-u ^ 2 / 2) * Real.cos (u * y)) volume := by
  have hre : Integrable (fun u : ℝ =>
      Complex.re (((H n u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * u * y))) volume :=
    (integrable_H_mul_exp_cexp n y).re
  refine hre.congr (ae_of_all _ fun u => ?_)
  dsimp only
  have he : Complex.I * (u : ℂ) * (y : ℂ) = ((u * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

lemma tendsto_H_mul_exp_cexp_zero (n : ℕ) (y : ℝ) :
    Tendsto (fun u : ℝ =>
      ((H n u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * u * y)) atTop (𝓝 0) ∧
    Tendsto (fun u : ℝ =>
      ((H n u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * u * y)) atBot (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := H_poly_bound n
  have hbase : Tendsto (fun t : ℝ => C * ((1 + t) ^ n * Real.exp (-t ^ 2 / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ n * Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    have hq : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num) (tendsto_pow_atTop (by norm_num))
    have hcomp := (h1.comp hq).const_mul (C * (2 : ℝ) ^ n)
    rw [mul_zero] at hcomp
    refine squeeze_zero_norm' ?_ hcomp
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : 1 + t ≤ 2 * (t ^ 2 / 2) := by nlinarith
    have hpow : (1 + t) ^ n ≤ (2 * (t ^ 2 / 2)) ^ n :=
      pow_le_pow_left₀ (by positivity) hle n
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg (-t ^ 2 / 2))
    have hmul2 := mul_le_mul_of_nonneg_left hmul hC
    calc C * ((1 + t) ^ n * Real.exp (-t ^ 2 / 2))
        ≤ C * ((2 * (t ^ 2 / 2)) ^ n * Real.exp (-t ^ 2 / 2)) := hmul2
      _ = C * (2 : ℝ) ^ n * ((t ^ 2 / 2) ^ n * Real.exp (-(t ^ 2 / 2))) := by
          rw [mul_pow]; ring_nf
  have hnorm : ∀ u : ℝ,
      ‖((H n u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * u * y)‖ ≤
        C * ((1 + |u|) ^ n * Real.exp (-|u| ^ 2 / 2)) := fun u => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hcexp : ‖Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))‖ = 1 := by
      have : Complex.I * (u : ℂ) * (y : ℂ) = ((u * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hcexp, mul_one, sq_abs]
    calc |H n u| * Real.exp (-u ^ 2 / 2)
        ≤ (C * (1 + |u|) ^ n) * Real.exp (-u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (hb u) (Real.exp_nonneg _)
      _ = C * ((1 + |u|) ^ n * Real.exp (-u ^ 2 / 2)) := by ring
  constructor
  · exact squeeze_zero_norm hnorm (hbase.comp tendsto_abs_atTop_atTop)
  · exact squeeze_zero_norm hnorm (hbase.comp tendsto_abs_atBot_atTop)

lemma hasDerivAt_exp_neg_sq_div_two (u : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (-u * Real.exp (-u ^ 2 / 2)) u := by
  have hp : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-u) u := by
    have h1 := (hasDerivAt_pow 2 u).neg.div_const (2 : ℝ)
    refine h1.congr_deriv ?_
    ring
  simpa [mul_comm] using hp.exp

lemma hermite_ft (y : ℝ) : ∀ n : ℕ,
    ∫ u : ℝ, ((H n u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * u * y)
      = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I ^ n *
          ((H n y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ)
  | 0 => by
    have hb : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
    have hg := fourierIntegral_gaussian hb (y : ℂ)
    have hrew : (fun u : ℝ => ((H 0 u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * u * y)) =
        (fun u : ℝ => Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2)) := by
      ext u
      simp only [H, one_mul, Complex.ofReal_exp]
      rw [mul_comm]
      congr 2 <;> push_cast <;> ring
    rw [hrew, hg]
    simp only [H, one_mul, pow_zero, mul_one]
    have h1 : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [hdiv, Real.sqrt_eq_rpow]
      rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      norm_num
    have h2 : Complex.exp (-(y : ℂ) ^ 2 / (4 * (1 / 2 : ℂ))) = ((Real.exp (-y ^ 2 / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h1, h2]
  | 1 => by
    let g0 : ℝ → ℂ := fun u =>
      ((H 0 u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * u * y)
    let g1 : ℝ → ℂ := fun u =>
      ((H 1 u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * u * y)
    let f' : ℝ → ℂ := fun u => (-(1 / 2 : ℂ)) * g1 u + (Complex.I * (y : ℂ)) * g0 u
    have hderiv : ∀ u : ℝ, HasDerivAt g0 (f' u) u := fun u => by
      have he1c : HasDerivAt (fun t : ℝ => ((H 0 t * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ))
          (((-u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ)) u := by
        simpa [H] using (hasDerivAt_exp_neg_sq_div_two u).ofReal_comp
      have he2 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)))
          (Complex.I * (y : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) u := by
        have hl : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (y : ℂ))
            (Complex.I * (y : ℂ)) u := by
          have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
          simpa [mul_one] using (h0.const_mul Complex.I).mul_const (y : ℂ)
        simpa [mul_comm] using hl.cexp
      refine (he1c.mul he2).congr_deriv ?_
      dsimp only [f', g0, g1, H]
      push_cast
      ring
    have hint1 : Integrable (fun u => (-(1 / 2 : ℂ)) * g1 u) volume :=
      (integrable_H_mul_exp_cexp 1 y).const_mul _
    have hint0 : Integrable (fun u => (Complex.I * (y : ℂ)) * g0 u) volume :=
      (integrable_H_mul_exp_cexp 0 y).const_mul _
    obtain ⟨htop, hbot⟩ := tendsto_H_mul_exp_cexp_zero 0 y
    have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (hint1.add hint0) hbot htop
    rw [sub_self] at hzero
    have hsplit : ∫ u : ℝ, f' u = (-(1 / 2 : ℂ)) * (∫ u : ℝ, g1 u) + (Complex.I * (y : ℂ)) * (∫ u : ℝ, g0 u) := by
      dsimp only [f']
      rw [integral_add hint1 hint0, integral_const_mul, integral_const_mul]
    rw [hsplit] at hzero
    have ih0 : ∫ u : ℝ, g0 u = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I ^ 0 *
        ((H 0 y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ) := hermite_ft y 0
    rw [ih0] at hzero
    change ∫ u : ℝ, g1 u = _
    simp only [H, pow_zero, pow_one, mul_one, one_mul] at hzero ⊢
    push_cast at hzero ⊢
    linear_combination -2 * hzero
  | n + 2 => by
    let gn : ℝ → ℂ := fun u =>
      ((H n u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * u * y)
    let gn1 : ℝ → ℂ := fun u =>
      ((H (n + 1) u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * u * y)
    let gn2 : ℝ → ℂ := fun u =>
      ((H (n + 2) u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * u * y)
    let f' : ℝ → ℂ := fun u =>
      ((((n + 1 : ℕ) : ℂ)) * gn u + (-(1 / 2 : ℂ)) * gn2 u) + (Complex.I * (y : ℂ)) * gn1 u
    have hderiv : ∀ u : ℝ, HasDerivAt gn1 (f' u) u := fun u => by
      have hH : HasDerivAt (H (n + 1)) (2 * ((n + 1 : ℕ) : ℝ) * H n u) u := by
        simpa using hasDerivAt_H (n + 1) u
      have hprod : HasDerivAt (fun t : ℝ => ((H (n + 1) t * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ))
          (((2 * ((n + 1 : ℕ) : ℝ) * H n u * Real.exp (-u ^ 2 / 2) +
            H (n + 1) u * (-u * Real.exp (-u ^ 2 / 2)) : ℝ) : ℂ)) u :=
        (hH.mul (hasDerivAt_exp_neg_sq_div_two u)).ofReal_comp
      have he2 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)))
          (Complex.I * (y : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) u := by
        have hl : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (y : ℂ))
            (Complex.I * (y : ℂ)) u := by
          have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
          simpa [mul_one] using (h0.const_mul Complex.I).mul_const (y : ℂ)
        simpa [mul_comm] using hl.cexp
      refine (hprod.mul he2).congr_deriv ?_
      dsimp only [f', gn, gn1, gn2]
      rw [H_succ_succ n u]
      push_cast
      ring
    have hintn : Integrable (fun u => (((n + 1 : ℕ) : ℂ)) * gn u) volume :=
      (integrable_H_mul_exp_cexp n y).const_mul _
    have hintn2 : Integrable (fun u => (-(1 / 2 : ℂ)) * gn2 u) volume :=
      (integrable_H_mul_exp_cexp (n + 2) y).const_mul _
    have hintn1 : Integrable (fun u => (Complex.I * (y : ℂ)) * gn1 u) volume :=
      (integrable_H_mul_exp_cexp (n + 1) y).const_mul _
    obtain ⟨htop, hbot⟩ := tendsto_H_mul_exp_cexp_zero (n + 1) y
    have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
      ((hintn.add hintn2).add hintn1) hbot htop
    rw [sub_self] at hzero
    have hint12 : Integrable (fun u => (((n + 1 : ℕ) : ℂ)) * gn u + (-(1 / 2 : ℂ)) * gn2 u) volume :=
      hintn.add hintn2
    have hsplit : ∫ u : ℝ, f' u =
        (((n + 1 : ℕ) : ℂ)) * (∫ u : ℝ, gn u) +
        (-(1 / 2 : ℂ)) * (∫ u : ℝ, gn2 u) +
        (Complex.I * (y : ℂ)) * (∫ u : ℝ, gn1 u) := by
      dsimp only [f']
      rw [integral_add hint12 hintn1, integral_add hintn hintn2,
          integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hsplit] at hzero
    have ihn : ∫ u : ℝ, gn u = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I ^ n *
        ((H n y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ) := hermite_ft y n
    have ihn1 : ∫ u : ℝ, gn1 u = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I ^ (n + 1) *
        ((H (n + 1) y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ) := hermite_ft y (n + 1)
    rw [ihn, ihn1] at hzero
    change ∫ u : ℝ, gn2 u = _
    rw [H_succ_succ n y]
    have hI2 : Complex.I ^ (n + 2) = -Complex.I ^ n := by
      rw [pow_add, Complex.I_sq]; ring
    have hI1 : Complex.I * Complex.I ^ (n + 1) = -Complex.I ^ n := by
      rw [← pow_succ', hI2]
    rw [hI2]
    have hzero' : ((n + 1 : ℕ) : ℂ) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I ^ n *
          ((H n y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ)) +
        -(1 / 2 : ℂ) * (∫ u : ℝ, gn2 u) +
        (y : ℂ) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (Complex.I * Complex.I ^ (n + 1)) *
          ((H (n + 1) y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ)) = 0 := by
      linear_combination hzero
    rw [hI1] at hzero'
    have hmul : (-2 : ℂ) * (((n + 1 : ℕ) : ℂ) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I ^ n *
          ((H n y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ)) +
        -(1 / 2 : ℂ) * (∫ u : ℝ, gn2 u) +
        (y : ℂ) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I ^ n) *
          ((H (n + 1) y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ))) = 0 := by
      rw [hzero', mul_zero]
    apply sub_eq_zero.mp
    rw [← hmul]
    push_cast
    ring

lemma hermite_cos_ft (j : ℕ) (y : ℝ) :
    ∫ u : ℝ, H (2 * j) u * Real.exp (-u ^ 2 / 2) * Real.cos (u * y)
      = Real.sqrt (2 * Real.pi) * (-1 : ℝ) ^ j * H (2 * j) y * Real.exp (-y ^ 2 / 2) := by
  have hft := hermite_ft y (2 * j)
  have hre := congrArg Complex.re hft
  have h1 : Complex.re (∫ u : ℝ, ((H (2 * j) u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * u * y)) =
      ∫ u : ℝ, H (2 * j) u * Real.exp (-u ^ 2 / 2) * Real.cos (u * y) := by
    have h2 : (∫ u : ℝ, Complex.re (((H (2 * j) u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * u * y))) =
        Complex.re (∫ u : ℝ, ((H (2 * j) u * Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * u * y)) :=
      integral_re (integrable_H_mul_exp_cexp (2 * j) y)
    rw [← h2]
    congr 1; ext u
    have he : Complex.I * (u : ℂ) * (y : ℂ) = ((u * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring
  rw [h1] at hre
  rw [hre]
  have hI2j : Complex.I ^ (2 * j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
    rw [pow_mul, Complex.I_sq]; push_cast; rfl
  rw [hI2j]
  have hrhs : (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (((-1 : ℝ) ^ j : ℝ) : ℂ) *
        ((H (2 * j) y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ)) =
      (((Real.sqrt (2 * Real.pi) * (-1 : ℝ) ^ j * H (2 * j) y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hrhs, Complex.ofReal_re]

/- Part 2: Pure integer polynomial engine (100% kernel-reducible via decide!) -/

def zTrim : List ℤ → List ℤ
  | [] => []
  | a :: t =>
    match zTrim t with
    | [] => if a = 0 then [] else [a]
    | t' => a :: t'

def zEval (p : List ℤ) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | a :: t => (a : ℝ) + x * zEval t x

lemma zEval_trim (p : List ℤ) (x : ℝ) : zEval (zTrim p) x = zEval p x := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    simp only [zTrim]
    cases h : zTrim t with
    | nil =>
      rw [h] at ih
      simp only [zEval] at ih ⊢
      by_cases ha : a = 0
      · simp only [ha, ↓reduceIte, zEval, Int.cast_zero, zero_add]
        rw [← ih]; ring
      · simp only [ha, ↓reduceIte, zEval, mul_zero, add_zero]
        rw [← ih]; ring
    | cons b t' =>
      rw [h] at ih
      change (a : ℝ) + x * zEval (b :: t') x = (a : ℝ) + x * zEval t x
      rw [ih]

def zAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: t, b :: s => (a + b) :: zAdd t s

lemma zEval_add (p q : List ℤ) (x : ℝ) : zEval (zAdd p q) x = zEval p x + zEval q x := by
  induction p generalizing q with
  | nil => simp [zAdd, zEval]
  | cons a t ih =>
    cases q with
    | nil => simp [zAdd, zEval]
    | cons b s =>
      simp only [zAdd, zEval, Int.cast_add, ih s]
      ring

def zScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: t => (c * a) :: zScale c t

lemma zEval_scale (c : ℤ) (p : List ℤ) (x : ℝ) : zEval (zScale c p) x = (c : ℝ) * zEval p x := by
  induction p with
  | nil => simp [zScale, zEval]
  | cons a t ih =>
    simp only [zScale, zEval, Int.cast_mul, ih]
    ring

def zMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: t, q => zAdd (zScale a q) (0 :: zMul t q)

lemma zEval_mul (p q : List ℤ) (x : ℝ) : zEval (zMul p q) x = zEval p x * zEval q x := by
  induction p with
  | nil => simp [zMul, zEval]
  | cons a t ih =>
    simp only [zMul, zEval_add, zEval_scale, zEval, Int.cast_zero, zero_add, ih]
    ring

def zEvenToFull : List ℤ → List ℤ
  | [] => []
  | a :: t => a :: 0 :: zEvenToFull t

lemma zEval_evenToFull (p : List ℤ) (x : ℝ) : zEval (zEvenToFull p) x = zEval p (x ^ 2) := by
  induction p with
  | nil => simp [zEvenToFull, zEval]
  | cons a t ih =>
    simp only [zEvenToFull, zEval, Int.cast_zero, zero_add, ih]
    ring

def zShiftScale (num den : ℤ) : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: b :: t =>
    zAdd [a * den ^ (b :: t).length] (zMul [num, den] (zShiftScale num den (b :: t)))

lemma zEval_shiftScale (num den : ℤ) (hden : (den : ℝ) ≠ 0) (p : List ℤ) (x : ℝ) :
    zEval (zShiftScale num den p) x =
      (den : ℝ) ^ (p.length - 1) * zEval p ((num : ℝ) / (den : ℝ) + x) := by
  induction p with
  | nil => simp [zShiftScale, zEval]
  | cons a t ih =>
    cases t with
    | nil => simp [zShiftScale, zEval]
    | cons b s =>
      simp only [zShiftScale, zEval_add, zEval_mul, ih]
      simp only [zEval, List.length_cons, Nat.add_sub_cancel, Int.cast_mul, Int.cast_pow,
        mul_zero, add_zero]
      have hpow : (den : ℝ) ^ (s.length + 1) = (den : ℝ) * (den : ℝ) ^ s.length := by ring
      have hlin : (num : ℝ) + x * (den : ℝ) = (den : ℝ) * ((num : ℝ) / (den : ℝ) + x) := by
        field_simp [hden]
      rw [hlin, hpow]
      ring

def zDeriv : List ℤ → List ℤ
  | [] => []
  | _ :: t => zAdd t (0 :: zDeriv t)

lemma hasDerivAt_zEval (p : List ℤ) (x : ℝ) :
    HasDerivAt (fun t => zEval p t) (zEval (zDeriv p) x) x := by
  induction p with
  | nil =>
    simpa [zEval, zDeriv] using hasDerivAt_const x (0 : ℝ)
  | cons a t ih =>
    have hmul := (hasDerivAt_id x).mul ih
    have hadd := (hasDerivAt_const x (a : ℝ)).add hmul
    refine hadd.congr_deriv ?_
    simp only [zDeriv, zEval_add, zEval, Int.cast_zero, zero_add, id_eq, one_mul]

lemma continuous_zEval (p : List ℤ) : Continuous (fun x => zEval p x) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_zEval p x).continuousAt

def zSubstScale (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: t => a :: zScale s (zSubstScale s t)

lemma zEval_substScale (s : ℤ) (p : List ℤ) (x : ℝ) :
    zEval (zSubstScale s p) x = zEval p ((s : ℝ) * x) := by
  induction p with
  | nil => simp [zSubstScale, zEval]
  | cons a t ih =>
    simp only [zSubstScale, zEval, zEval_scale, ih]
    ring

def zAllNonneg : List ℤ → Bool
  | [] => true
  | a :: t => decide (0 ≤ a) && zAllNonneg t

lemma zEval_nonneg_of_allNonneg (p : List ℤ) (hp : zAllNonneg p = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ zEval p x := by
  induction p with
  | nil => simp [zEval]
  | cons a t ih =>
    simp only [zAllNonneg, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [zEval]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hp.1
    have ht : 0 ≤ zEval t x := ih hp.2
    positivity

def zEvalFrac (num den : ℤ) : List ℤ → ℤ
  | [] => 0
  | [a] => a
  | a :: b :: t => a * den ^ (b :: t).length + num * zEvalFrac num den (b :: t)

lemma zEval_of_div (num den : ℤ) (hden : (den : ℝ) ≠ 0) (p : List ℤ) :
    zEval p ((num : ℝ) / (den : ℝ)) =
      ((zEvalFrac num den p : ℤ) : ℝ) / (den : ℝ) ^ (p.length - 1) := by
  induction p with
  | nil => simp [zEval, zEvalFrac]
  | cons a t ih =>
    cases t with
    | nil => simp [zEval, zEvalFrac]
    | cons b s =>
      rw [zEval, ih]
      simp only [zEvalFrac, List.length_cons, Nat.add_sub_cancel]
      push_cast
      have hdn : (den : ℝ) ^ s.length ≠ 0 := pow_ne_zero _ hden
      have hdn1 : (den : ℝ) ^ (s.length + 1) ≠ 0 := pow_ne_zero _ hden
      field_simp [hden, hdn, hdn1]
      ring

def zHermite : ℕ → List ℤ
  | 0 => [1]
  | 1 => [0, 2]
  | n + 2 => zAdd (zMul [0, 2] (zHermite (n + 1))) (zScale (-2 * ((n + 1 : ℕ) : ℤ)) (zHermite n))

lemma zEval_hermite : ∀ n : ℕ, ∀ x : ℝ, zEval (zHermite n) x = H n x
  | 0, x => by simp [zHermite, zEval, H]
  | 1, x => by simp [zHermite, zEval, H]; ring
  | n + 2, x => by
    simp only [zHermite, zEval_add, zEval_mul, zEval_scale, zEval_hermite (n + 1) x,
      zEval_hermite n x, H_succ_succ]
    simp only [zEval, Int.cast_zero, Int.cast_ofNat, mul_zero, add_zero, zero_add,
      Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    ring

def zHermiteLinGo (sgn : ℤ) (j : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: rest => zAdd (zScale (c * sgn ^ j) (zHermite (2 * j))) (zHermiteLinGo sgn (j + 1) rest)

noncomputable def hermiteLinRealGo (sgn : ℤ) (x : ℝ) (j : ℕ) : List ℤ → ℝ
  | [] => 0
  | c :: rest => (c : ℝ) * (sgn : ℝ) ^ j * H (2 * j) x + hermiteLinRealGo sgn x (j + 1) rest

lemma zEval_hermiteLinGo (sgn : ℤ) (x : ℝ) : ∀ (j : ℕ) (cs : List ℤ),
    zEval (zHermiteLinGo sgn j cs) x = hermiteLinRealGo sgn x j cs
  | _, [] => by simp [zHermiteLinGo, hermiteLinRealGo, zEval]
  | j, c :: rest => by
    simp only [zHermiteLinGo, hermiteLinRealGo, zEval_add, zEval_scale, zEval_hermite,
      zEval_hermiteLinGo sgn x (j + 1) rest, Int.cast_mul, Int.cast_pow]

lemma integrable_hermiteLinGo (sgn : ℤ) (y : ℝ) : ∀ (j : ℕ) (cs : List ℤ),
    Integrable (fun u : ℝ => hermiteLinRealGo sgn u j cs * Real.exp (-u ^ 2 / 2) * Real.cos (u * y)) volume
  | _, [] => by
    simp only [hermiteLinRealGo, zero_mul]
    exact integrable_zero _ _ _
  | j, c :: rest => by
    have h1 : Integrable (fun u : ℝ =>
        ((c : ℝ) * (sgn : ℝ) ^ j) * (H (2 * j) u * Real.exp (-u ^ 2 / 2) * Real.cos (u * y))) volume :=
      (integrable_H_mul_exp_cos (2 * j) y).const_mul _
    have h2 := integrable_hermiteLinGo sgn y (j + 1) rest
    refine (h1.add h2).congr (ae_of_all _ fun u => ?_)
    dsimp only [Pi.add_apply]
    simp only [hermiteLinRealGo]
    ring

lemma hermiteLin_cos_ft_go (y : ℝ) : ∀ (j : ℕ) (cs : List ℤ),
    ∫ u : ℝ, hermiteLinRealGo (-1) u j cs * Real.exp (-u ^ 2 / 2) * Real.cos (u * y)
      = Real.sqrt (2 * Real.pi) * hermiteLinRealGo 1 y j cs * Real.exp (-y ^ 2 / 2)
  | _, [] => by simp [hermiteLinRealGo]
  | j, c :: rest => by
    have hfun : (fun u : ℝ => hermiteLinRealGo (-1) u j (c :: rest) * Real.exp (-u ^ 2 / 2) * Real.cos (u * y)) =
        (fun u : ℝ => ((c : ℝ) * ((-1 : ℤ) : ℝ) ^ j) * (H (2 * j) u * Real.exp (-u ^ 2 / 2) * Real.cos (u * y)) +
          hermiteLinRealGo (-1) u (j + 1) rest * Real.exp (-u ^ 2 / 2) * Real.cos (u * y)) := by
      ext u; simp only [hermiteLinRealGo]; ring
    rw [hfun, integral_add ((integrable_H_mul_exp_cos (2 * j) y).const_mul _)
          (integrable_hermiteLinGo (-1) y (j + 1) rest),
        integral_const_mul, hermite_cos_ft j y, hermiteLin_cos_ft_go y (j + 1) rest]
    simp only [hermiteLinRealGo, Int.cast_neg, Int.cast_one, one_pow]
    have hsq : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (c : ℝ) * Real.sqrt (2 * Real.pi) * H (2 * j) y * Real.exp (-y ^ 2 / 2) * hsq

/- Part 3: Concrete degree-25 self-dual Hermite-Gaussian witness (U = 16/5) -/

def Dc : ℤ := 10000000000000000000000000000000000000000000000000000000
def cList : List ℤ := [8845335693787249703866027457014085755189939142656000000, -626468964930000000000000000000000000000000000000000000, 14901501054000000000000000000000000000000000000000000, 1415790864700000000000000000000000000000000000000000, -59466764980000000000000000000000000000000000000000, 274572612990000000000000000000000000000000000000, 25766457862000000000000000000000000000000000000, -159595002740000000000000000000000000000000000, -4765241060800000000000000000000000000000000, 77977057703000000000000000000000000000000, 529508240310000000000000000000000000000, 64394899598000000000000000000000000000, -1107411215800000000000000000000000000, 61178046158000000000000000000000000, -1184291344600000000000000000000000, 15890308100000000000000000000000, -162424725300000000000000000000, 56674002657000000000000000, 20083664851000000000000000, -130788859600000000000000, -636687157320000000000, 11761104198000000000, -4198806898100000, -454479450640000, 654784566130, 13234879727]
def polyP : List ℤ := [10000000000000000000000000000000000000000000000000000000, -1094265090123069249318431788399388874952582103040000000, -2782818129695898550904608625144855467751595048960000000, 2867300094904849154607396440408612008920178753536000000, -2011626637763575861028850497183826703348079263744000000, 863873611150160630134062294175132122712727617536000000, -229412528134335780512468603009545528931195551744000000, 40166555655413410131440604834748104431437348864000000, -5057424488142377811612473659756821619367791820800000, 537922446070222883980614618626472681529357107200000, -59036096792129518057066440516769266615818649600000, 6736512282713186102596070752395481196999475200000, -686768630622969846660952226752914571604787200000, 57285769261984142668425361220237992556232704000, -3853621231710350527772616523953620654227456000, 210315206178834187200988935218696799911936000, -9324024222181275024065134252766974181376000, 333061591205872288289256938170604322816000, -9447195318216200010726600806918573260800, 209014030568189606128078251302794035200, -3532716892339205004717851035041792000, 44432548333010230103684349637427200, -400607694316283885569233335091200, 2437871674576152392895435898880, -8942648813665923942706053120, 14901149851702632957083648]
def polyQ : List ℤ := [7865222597987479175344266764717251353600534249472000000, 1279917808051088821842141382850060169586393743360000000, 665078243320026114618186066702879438989521059840000000, -307561392975516758314494796229120767266111094784000000, 209801061334018430307706529893718915964905455616000000, -97654012474834038599152183267523014700512051200000000, 36211469229553081359609574472461195135571460096000000, -11234584061502468298503223850766884853048672256000000, 2834663532497450410092466415584341855908868915200000, -570290534660435298065759932628704314514001100800000, 91212362742721098496472781950469204526025932800000, -11658385591474154590367236922501565279685836800000, 1196431694086088630740984711561003337043148800000, -98746148555146717639383813429712561085874176000, 6549898166827023023321830668233964555075584000, -348421472966375680070570744185519144435712000, 14813092920040721369334030088552405008384000, -500728638568417707702121026215491928064000, 13353252620775507940749821383661531955200, -277711887303519214293128448691719372800, 4429086414264015823947802766160691200, -52844071388756741510725658004684800, 454253199607452841729248251084800, -2645768245302339295572100382720, 9311259754669801429721415680, -14901149851702632957083648]
def polyR : List ℤ := [369857558138942115979638253420453212569895047234681200449223971657839333142100493467648, 2307581259261098054523772589159553951453860361434929447882044100000883358953414254919680000, 617279376241882992890101029550031261391493634108985066435744131759450679209386573824000000, 49321678154117291601697588789176354663413654097581655759311245408201689664166297600000000, -1746210526987339617364494386017679803763252690174431862658618297026748591636480000000000, -290165433156964342960663133652145573071342237660990316620514449411260966502400000000000, 31809127311203320252626574783779061031030842279123646483101727632968908800000000000000, 1533143773493722500420105755501534502267986255081321430102918040125440000000000000000, -733996124349438206169355005599817319945661313254599329883968241664000000000000000000, -42742122043130215565310208338399292631131597979020492662123724800000000000000000000, 5899893273480149733250577092814972672733213586913163006312448000000000000000000000, 394943783413469429064801129054360950604253485655815651328000000000000000000000000, -32794312682681146967287389482148954914613086423431577600000000000000000000000000, -1955740650872325993320916828074437309022461913456640000000000000000000000000000, 178898182864577985547644076482387607174471135232000000000000000000000000000000, 6197866445160635286102721985751779760911851520000000000000000000000000000000, -866617383008029595755394188359823913937920000000000000000000000000000000000, -3991045572267904848614220648138557376000000000000000000000000000000000000, 2781462464589095494828687273466841600000000000000000000000000000000000000, -70128356538136277723723456401280000000000000000000000000000000000000000, -3198983033892244413003758137600000000000000000000000000000000000000000, 225266153831905202385640800000000000000000000000000000000000000000000, -5666244657425282782160000000000000000000000000000000000000000000000, 73379763705508436000000000000000000000000000000000000000000000000, -488193076420800000000000000000000000000000000000000000000000000, 1323487972700000000000000000000000000000000000000000000000000]
def polyAnt : List ℤ := [11876862774165519494319426221463443880992007887257600000, 4011640176178040318975159456746192527391473637785600000, 725902280037931337645438345523036094109343075532800000, -644803564414057706942435307096160553949580387942400000, 453921894847519089893380765684201396044827092582400000, -580579017299355159005984742523060251878732039454720000, 424058230315889012694480853672946036422942266490880000, -270496542910786884902933130366367207464804454236160000, 145941277120191132163184940316474256715678199316480000, -64414731911017352535609606897013028710776915886080000, 22757402183512552007405947860888358032039164772352000, -6422187024093986622998380077853827945691944583168000, 1454515555603756831506143428285781478925387431936000, -265082204874835553846840765405237553046411542528000, 38846160292066168361070816729354839097790693376000, -4564491418215185123535603795932695744837844992000, 428286462996688322563553646846149723751972864000, -31912023212417670182183608766895334757498880000, 1873304494556776422319377687845645735428096000, -85640555813884122700028604681732784075571200, 2998022707835167956164356171297569122549760, -78391000385149366687977860096768753008640, 1474138618905664149305612501775999303680, -18745104053072771068293058901825290240, 143717025650683115219059456060948480, -499999619420766081779422185127936]

def multP : ℤ := 19073486328125000000000000000000000000000
def leadP : ℤ := 909494009501625546697
def rP : ℤ := 1345291279026669
def drP : ℤ := 1250000000000000
def certPA : List ℤ := [394821296420215740000000000000, -206496916024275265000000000000, -9647206994326356500000000000, 20627121036185645500000000000, -4024411317470360750000000000, 319794804872027925000000000, -8603215643944663500000000, -345951330132473940000000, 33587350027323947500000, -1092258069268371200000, 18026152601799629500, -150301923214057600, 500000000000000]
def certPB : List ℤ := [2141140596409578850000000000, 269498416298300555000000000000, -139406873204448765000000000000, 21718690195339443500000000000, -269501415039071880000000000, -248916155225604770000000000, 28494570827285383000000000, -1488998885913496350000000, 42986274008171171000000, -700968557805262400000, 6022739516119556500, -21110896858869633, 0]
def certPRem : List ℤ := [209803527323981360078367742595914352113264021703124523694079507500000000000000000000, 22893153475948804539676104018165022435840932023075692948214500000000000000000000000, 61030120233815964117413146021807113197194343680020295676876500000000000000000000000, 62946072775641191164426468701176097765926252211077682023739650000000000000000000000, 43869324025834610826799510786927875790894832135069925410332218000000000000000000000, 18691570280147218505166299195558885264662725255938830901543497000000000000000000000, 4959117297381120431615645205561259473091921572673150307095403700000000000000000000, 877404651953840560794826114967068635489856636261467066921829335000000000000000000, 108714285466455238442372881219320975509260059391034307534704056900000000000000000, 11635166929191356467721956847849328815811131208883975119333093640000000000000000, 1277914362643422202517687673797959876550220188086290543924456925350000000000000, 144958172266565572284735125078980989612847690558515377385407858561300000000000, 14877407251192163649715027464717226769086929964376245740637377090000000000000, 1239764571019742019170014403638502482869198823922888954777333030000000000000, 83924214772572905838840111627627617655907554289845922361072173000000000000, 4577610938365565944169678365901741830416393879237075580257351560000000000, 209807880370700468633782057969690333608942979593619802079120990000000000, 7247986776743842462486571166318964899323803332233020501616984000000000, 209806199591522718946643598247547144552443177349581951670968200000000, 4577677798671479576746746093891420337899822964428502633366398000000, 76293424779183704687339767148961404420618951610849210631136300000, 953679185563496938777077009965341453674323070522805374859197000, 8583040753192234524047546058539059925726737588894206731878123, 53405772424515487075532581801057872640661508750000000000000, 190735426067078642767718426750000000000000000000000000000, 534057617187500000000000000000000000000000000000000000]

def multR : ℤ := 1048576
def leadR : ℤ := 55511106110001478184326171875
def rR : ℤ := 400715484263
def drR : ℤ := 2500000000000000
def certRA : List ℤ := [-123312024527900000000000000, -34304732588180000000000000, 6695271615696000000000000, 1162446081978000000000000, -86891987692460000000000, -8967361870505000000000, 572512817369200000000, 19032111706360000000, -1602617560023000000, 10919356896160000, 894465077948500, -18443436546220, 100000000000]
def certRB : List ℤ := [47212304579910000000000000, -40205589099120000000000000, -8148538969578000000000000, 822019730318200000000000, 116568207332700000000000, -7717443710925000000000, -495416000641700000000, 34615480959100000000, 302133824573400000, -51065081792580000, 1008833537442000, -5948905491179, 0]
def certRRem : List ℤ := [12107214395530775241222816108597457283677250867344369498742590536588811167038332469248, 74506576054478809156413778195907891940639254439320211297640026268997935305766658375680000, 19557904195183948578850701749845056005959671129959213371906922755402661736034074624000000, 1583149460264755670186386209007197484994608916336143820926087994941292839672217600000000, 56794760345014466634649273033321971538674849095725333203545630068776186347520000000000, 9310448006087094431993881706055374972546605882902733422139450120788779417600000000000, 1025356641624439046854074851358722898976155344016916929400561756513868800000000000000, 49538577800303419938721835287001397474452783893998172093873823373440000000000000000, 23270676520456619882832774532111779375255118299666434090661742036000000000000000000, 1395368122828963579202123106996914874062592127696675542108958950000000000000000000, 186364997025701149387946276498204492365368776731017351967212062500000000000000000, 13042999286764630200733941432833897826821597600881987371364257812500000000000000, 1024020440221495883191439821879310620113713618192088245839843750000000000000000, 63327632503363137334737158335512473072513914774193726329101562500000000000000, 5775342775215812470849119469911949723175898634706812085058593750000000000000, 195568048694687079431389373261219296974321961630143139355468750000000000000, 27937212114476426458721905393392938506573912971507978664550781250000000000, 130469214817716993207101641397747491944763533573755632470703125000000000, 89407387679167284410255739927387698986470587458128939550781250000000000, 2235091878464812277889153961186665203102268888051235286816406250000000, 102447634557458895825379854671637419319269692212226995993652343750000, 7264283900758156808297064911962973978700845236131868599609375000000, 186265090033519140881858684340209293091864291183859171614013671875, 2328297683982523215848770737127212534924828125000000000000000000, 15832534351861306901191182658425292968750000000000000000000000, 71711838245391845703125000000000000000000000000000000000000]

lemma polyP_eq_hermite : zTrim (zEvenToFull polyP) = zTrim (zHermiteLinGo 1 0 cList) := by decide
lemma polyQ_eq_hermite : zTrim (zEvenToFull polyQ) = zTrim (zHermiteLinGo (-1) 0 cList) := by decide
lemma polyR_eq_shift : zTrim polyR = zTrim (zScale (-1) (zShiftScale 256 25 polyQ)) := by decide
lemma polyQ_len : polyQ.length = 26 := by decide
lemma polyAnt_len : polyAnt.length = 26 := by decide

lemma polyP_eq_cert :
    zTrim (zScale multP polyP) =
      zTrim (zAdd (zScale leadP (zMul [rP, drP] (zAdd (zMul certPA certPA) (zMul certPB certPB)))) certPRem) := by
  decide

lemma polyR_eq_cert :
    zTrim (zScale multR polyR) =
      zTrim (zAdd (zScale leadR (zMul [rR, drR] (zAdd (zMul certRA certRA) (zMul certRB certRB)))) certRRem) := by
  decide

lemma certP_pos : (0 : ℤ) < multP ∧ (0 : ℤ) ≤ leadP ∧ (0 : ℤ) ≤ rP ∧ (0 : ℤ) ≤ drP ∧
    zAllNonneg certPRem = true := by decide

lemma certR_pos : (0 : ℤ) < multR ∧ (0 : ℤ) ≤ leadR ∧ (0 : ℤ) ≤ rR ∧ (0 : ℤ) ≤ drR ∧
    zAllNonneg certRRem = true := by decide

lemma polyAnt_deriv_eq :
    zTrim (zAdd polyAnt (zScale (-1) (zDeriv polyAnt))) = zTrim (zSubstScale 2 polyQ) := by
  decide

lemma polyP_zero : polyP.headD 0 = Dc := by decide
lemma Dc_pos : (0 : ℤ) < Dc := by decide

lemma polyP_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ zEval polyP x := by
  have heq := congrArg (fun p => zEval p x) polyP_eq_cert
  rw [zEval_trim, zEval_trim, zEval_scale, zEval_add, zEval_scale, zEval_mul, zEval_add,
    zEval_mul, zEval_mul] at heq
  have hlin : zEval [rP, drP] x = (rP : ℝ) + x * (drP : ℝ) := by simp [zEval]
  rw [hlin] at heq
  have hm : (0 : ℝ) < (multP : ℝ) := by exact_mod_cast certP_pos.1
  have h1 : (0 : ℝ) ≤ (leadP : ℝ) := by exact_mod_cast certP_pos.2.1
  have h2 : (0 : ℝ) ≤ (rP : ℝ) := by exact_mod_cast certP_pos.2.2.1
  have h3 : (0 : ℝ) ≤ (drP : ℝ) := by exact_mod_cast certP_pos.2.2.2.1
  have h4 : 0 ≤ zEval certPRem x := zEval_nonneg_of_allNonneg certPRem certP_pos.2.2.2.2 hx
  have hsq1 : 0 ≤ zEval certPA x * zEval certPA x := mul_self_nonneg _
  have hsq2 : 0 ≤ zEval certPB x * zEval certPB x := mul_self_nonneg _
  have hprod : 0 ≤ (multP : ℝ) * zEval polyP x := by rw [heq]; positivity
  exact nonneg_of_mul_nonneg_right hprod hm

lemma polyR_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ zEval polyR z := by
  have heq := congrArg (fun p => zEval p z) polyR_eq_cert
  rw [zEval_trim, zEval_trim, zEval_scale, zEval_add, zEval_scale, zEval_mul, zEval_add,
    zEval_mul, zEval_mul] at heq
  have hlin : zEval [rR, drR] z = (rR : ℝ) + z * (drR : ℝ) := by simp [zEval]
  rw [hlin] at heq
  have hm : (0 : ℝ) < (multR : ℝ) := by exact_mod_cast certR_pos.1
  have h1 : (0 : ℝ) ≤ (leadR : ℝ) := by exact_mod_cast certR_pos.2.1
  have h2 : (0 : ℝ) ≤ (rR : ℝ) := by exact_mod_cast certR_pos.2.2.1
  have h3 : (0 : ℝ) ≤ (drR : ℝ) := by exact_mod_cast certR_pos.2.2.2.1
  have h4 : 0 ≤ zEval certRRem z := zEval_nonneg_of_allNonneg certRRem certR_pos.2.2.2.2 hz
  have hsq1 : 0 ≤ zEval certRA z * zEval certRA z := mul_self_nonneg _
  have hsq2 : 0 ≤ zEval certRB z * zEval certRB z := mul_self_nonneg _
  have hprod : 0 ≤ (multR : ℝ) * zEval polyR z := by rw [heq]; positivity
  exact nonneg_of_mul_nonneg_right hprod hm

lemma polyP_eval_eq_hermite (y : ℝ) : zEval polyP (y ^ 2) = hermiteLinRealGo 1 y 0 cList := by
  have h := congrArg (fun p => zEval p y) polyP_eq_hermite
  rw [zEval_trim, zEval_trim, zEval_evenToFull, zEval_hermiteLinGo] at h
  exact h

lemma polyQ_eval_eq_hermite (u : ℝ) : zEval polyQ (u ^ 2) = hermiteLinRealGo (-1) u 0 cList := by
  have h := congrArg (fun p => zEval p u) polyQ_eq_hermite
  rw [zEval_trim, zEval_trim, zEval_evenToFull, zEval_hermiteLinGo] at h
  exact h

lemma polyQ_nonpos_of_ge {u : ℝ} (hu : (256 / 25 : ℝ) ≤ u ^ 2) : zEval polyQ (u ^ 2) ≤ 0 := by
  have hz : 0 ≤ u ^ 2 - 256 / 25 := by linarith
  have hR := polyR_nonneg hz
  have heq := congrArg (fun p => zEval p (u ^ 2 - 256 / 25)) polyR_eq_shift
  rw [zEval_trim, zEval_trim, zEval_scale, zEval_shiftScale 256 25 (by norm_num)] at heq
  rw [polyQ_len] at heq
  have hsum : ((256 : ℤ) : ℝ) / ((25 : ℤ) : ℝ) + (u ^ 2 - 256 / 25) = u ^ 2 := by norm_num
  rw [hsum] at heq
  rw [heq] at hR
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hR
  have h25pos : (0 : ℝ) < ((25 : ℤ) : ℝ) ^ (26 - 1) := by norm_num
  nlinarith

/- Part 4: Witness functions F and G and main properties -/

noncomputable def witnessF (a : ℝ) : ℝ :=
  ((16 / 5 : ℝ) / (Real.sqrt (2 * Real.pi) * (Dc : ℝ))) * zEval polyQ (((16 / 5 : ℝ) * a) ^ 2) *
    Real.exp (-((16 / 5 : ℝ) * a) ^ 2 / 2)

noncomputable def witnessG (t : ℝ) : ℝ :=
  (zEval polyP ((t / (16 / 5 : ℝ)) ^ 2) / (Dc : ℝ)) * Real.exp (-(t / (16 / 5 : ℝ)) ^ 2 / 2)

lemma Dc_real_pos : (0 : ℝ) < (Dc : ℝ) := by exact_mod_cast Dc_pos

lemma continuous_witnessF : Continuous witnessF := by
  have hq := continuous_zEval polyQ
  unfold witnessF
  fun_prop

lemma witnessG_nonneg (t : ℝ) : 0 ≤ witnessG t := by
  unfold witnessG
  have hD := Dc_real_pos
  exact mul_nonneg (div_nonneg (polyP_nonneg (sq_nonneg _)) hD.le) (Real.exp_nonneg _)

lemma zEval_zero_eq_headD (p : List ℤ) : zEval p 0 = (p.headD 0 : ℝ) := by
  cases p with
  | nil => simp [zEval]
  | cons a t => simp [zEval]

lemma witnessG_zero : witnessG 0 = 1 := by
  unfold witnessG
  have h0 : ((0 : ℝ) / (16 / 5 : ℝ)) ^ 2 = 0 := by norm_num
  rw [h0, zEval_zero_eq_headD, polyP_zero]
  have hDne : (Dc : ℝ) ≠ 0 := ne_of_gt Dc_real_pos
  rw [div_self hDne]
  norm_num

lemma witnessF_nonpos_outside {a : ℝ} (ha : a ∉ Set.Icc (-1 : ℝ) 1) : witnessF a ≤ 0 := by
  have habs : 1 < |a| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ha
    rcases ha with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have ha2 : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
  have hu2 : (256 / 25 : ℝ) ≤ ((16 / 5 : ℝ) * a) ^ 2 := by nlinarith
  have hQ := polyQ_nonpos_of_ge hu2
  unfold witnessF
  have hD := Dc_real_pos
  have hc : 0 ≤ (16 / 5 : ℝ) / (Real.sqrt (2 * Real.pi) * (Dc : ℝ)) := by positivity
  have he : 0 ≤ Real.exp (-((16 / 5 : ℝ) * a) ^ 2 / 2) := Real.exp_nonneg _
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hc hQ]

lemma integrable_witnessF_mul_cos (t : ℝ) :
    Integrable (fun a : ℝ => witnessF a * Real.cos (a * t)) volume := by
  have hUpos : (0 : ℝ) < 16 / 5 := by norm_num
  have h1 := integrable_hermiteLinGo (-1) (t / (16 / 5 : ℝ)) 0 cList
  have hcomp : Integrable (fun a : ℝ =>
      hermiteLinRealGo (-1) ((16 / 5 : ℝ) * a) 0 cList * Real.exp (-((16 / 5 : ℝ) * a) ^ 2 / 2) *
        Real.cos (((16 / 5 : ℝ) * a) * (t / (16 / 5 : ℝ)))) volume :=
    h1.comp_mul_left' (ne_of_gt hUpos)
  have hsc := hcomp.const_mul ((16 / 5 : ℝ) / (Real.sqrt (2 * Real.pi) * (Dc : ℝ)))
  refine hsc.congr (ae_of_all _ fun a => ?_)
  dsimp only
  unfold witnessF
  rw [polyQ_eval_eq_hermite]
  have harg : (16 / 5 : ℝ) * a * (t / (16 / 5 : ℝ)) = a * t := by ring
  rw [harg]
  ring

lemma witnessG_eq_integral (t : ℝ) :
    witnessG t = ∫ a : ℝ, witnessF a * Real.cos (a * t) := by
  have hUpos : (0 : ℝ) < 16 / 5 := by norm_num
  have hrew : (fun a : ℝ => witnessF a * Real.cos (a * t)) =
      (fun a : ℝ => ((16 / 5 : ℝ) / (Real.sqrt (2 * Real.pi) * (Dc : ℝ))) *
        (hermiteLinRealGo (-1) ((16 / 5 : ℝ) * a) 0 cList * Real.exp (-((16 / 5 : ℝ) * a) ^ 2 / 2) *
          Real.cos (((16 / 5 : ℝ) * a) * (t / (16 / 5 : ℝ))))) := by
    ext a
    unfold witnessF
    rw [polyQ_eval_eq_hermite]
    have harg : (16 / 5 : ℝ) * a * (t / (16 / 5 : ℝ)) = a * t := by ring
    rw [harg]
    ring
  rw [hrew, integral_const_mul]
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun u : ℝ => hermiteLinRealGo (-1) u 0 cList * Real.exp (-u ^ 2 / 2) *
      Real.cos (u * (t / (16 / 5 : ℝ)))) (16 / 5 : ℝ)
  rw [hsub, smul_eq_mul, abs_of_pos (inv_pos.mpr hUpos)]
  rw [hermiteLin_cos_ft_go (t / (16 / 5 : ℝ)) 0 cList]
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hDne : (Dc : ℝ) ≠ 0 := ne_of_gt Dc_real_pos
  unfold witnessG
  rw [polyP_eval_eq_hermite]
  field_simp [hsqrt, hDne]

/- Part 5: Exact antiderivative and numeric bound <= 1321/1000 -/

lemma witnessF_even (a : ℝ) : witnessF (-a) = witnessF a := by
  unfold witnessF
  have h : ((16 / 5 : ℝ) * (-a)) ^ 2 = ((16 / 5 : ℝ) * a) ^ 2 := by ring
  rw [h]

def Q0_z : ℤ := 7865222597987479175344266764717251353600534249472000000
def Ant0_z : ℤ := 11876862774165519494319426221463443880992007887257600000
def AntS_z : ℤ := -12365520367648841942950941000617379426142373663418089317896975766302165814541421165724827648
def A_num : ℤ := 4631566461542516754697557961934230769023445550352334976196289062500000000000000000000000000
def B_num : ℤ := -12365520367648841942950941000617379426142373663418089317896975766302165814541421165724827648
def D_AB : ℤ := 4547473508864641189575195312500000000000000000000000000000000000000000000000000000000000000

lemma polyQ_head : polyQ.headD 0 = Q0_z := by decide
lemma polyAnt_head : polyAnt.headD 0 = Ant0_z := by decide
lemma polyAnt_at_S : zEvalFrac 128 25 polyAnt = AntS_z := by decide
lemma AB_identities :
    A_num = (128 * Q0_z + 25 * Ant0_z) * 25 ^ 24 ∧
    B_num = AntS_z ∧
    D_AB = 128 * 25 ^ 24 * Dc ∧
    B_num ≤ 0 := by decide

lemma taylor_exp_16_int :
    (1673 : ℤ) * (25 ^ 15 * (Nat.factorial 15 : ℤ)) ≤
      10 * ∑ i ∈ Finset.range 16, (128 : ℤ) ^ i * 25 ^ (15 - i) * ((Nat.factorial 15 / Nat.factorial i : ℕ) : ℤ) := by
  decide

lemma final_int_ineq :
    16 * (1673 * A_num - 10 * B_num) * (10 ^ 9 : ℤ) ≤
      1321 * 2506628 * 5 * 1673 * D_AB := by
  decide

lemma witnessF_integral_bound :
    witnessF 0 + (∫ a in Set.Icc (-1 : ℝ) 1, |a| * witnessF a) ≤ 1321 / 1000 := by
  have hDpos : (0 : ℝ) < (Dc : ℝ) := Dc_real_pos
  have hDne : (Dc : ℝ) ≠ 0 := ne_of_gt hDpos
  have hint_Icc : ∫ a in Set.Icc (-1 : ℝ) 1, |a| * witnessF a =
      2 * ∫ a in (0 : ℝ)..1, a * witnessF a := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hcont : Continuous (fun a : ℝ => |a| * witnessF a) :=
      continuous_abs.mul continuous_witnessF
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
    have hleft : ∫ a in (-1 : ℝ)..0, |a| * witnessF a = ∫ a in (0 : ℝ)..1, a * witnessF a := by
      have hcomp := intervalIntegral.integral_comp_neg (f := fun a : ℝ => |a| * witnessF a) (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ha
      rw [abs_neg, witnessF_even, abs_of_nonneg ha.1]
    have hright : ∫ a in (0 : ℝ)..1, |a| * witnessF a = ∫ a in (0 : ℝ)..1, a * witnessF a := by
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ha
      rw [abs_of_nonneg ha.1]
    rw [hleft, hright]; ring
  let Φ : ℝ → ℝ := fun a =>
    -(25 / 256 : ℝ) * zEval polyAnt (((16 / 5 : ℝ) * a) ^ 2 / 2) *
      Real.exp (-((16 / 5 : ℝ) * a) ^ 2 / 2)
  have hΦ : ∀ a : ℝ, HasDerivAt Φ
      (a * zEval polyQ (((16 / 5 : ℝ) * a) ^ 2) * Real.exp (-((16 / 5 : ℝ) * a) ^ 2 / 2)) a := fun a => by
    have ht : HasDerivAt (fun x : ℝ => ((16 / 5 : ℝ) * x) ^ 2 / 2) ((256 / 25 : ℝ) * a) a := by
      have h1 : HasDerivAt (fun x : ℝ => (16 / 5 : ℝ) * x) (16 / 5 : ℝ) a := by
        simpa using (hasDerivAt_id a).const_mul (16 / 5 : ℝ)
      have h2 := (h1.pow 2).div_const (2 : ℝ)
      refine h2.congr_deriv ?_; ring
    have hA : HasDerivAt (fun x : ℝ => zEval polyAnt (((16 / 5 : ℝ) * x) ^ 2 / 2))
        (zEval (zDeriv polyAnt) (((16 / 5 : ℝ) * a) ^ 2 / 2) * ((256 / 25 : ℝ) * a)) a :=
      (hasDerivAt_zEval polyAnt _).comp a ht
    have hE : HasDerivAt (fun x : ℝ => Real.exp (-((16 / 5 : ℝ) * x) ^ 2 / 2))
        (-((256 / 25 : ℝ) * a) * Real.exp (-((16 / 5 : ℝ) * a) ^ 2 / 2)) a := by
      have hneg : HasDerivAt (fun x : ℝ => -(((16 / 5 : ℝ) * x) ^ 2 / 2)) (-((256 / 25 : ℝ) * a)) a :=
        ht.neg
      have hrew : (fun x : ℝ => -(((16 / 5 : ℝ) * x) ^ 2 / 2)) = (fun x : ℝ => -((16 / 5 : ℝ) * x) ^ 2 / 2) := by
        ext x; ring
      rw [hrew] at hneg
      simpa [mul_comm] using hneg.exp
    have hprod := (hA.const_mul (-(25 / 256 : ℝ))).mul hE
    refine hprod.congr_deriv ?_
    have hdeq := congrArg (fun p => zEval p (((16 / 5 : ℝ) * a) ^ 2 / 2)) polyAnt_deriv_eq
    rw [zEval_trim, zEval_trim, zEval_add, zEval_scale, zEval_substScale] at hdeq
    have h2t : ((2 : ℤ) : ℝ) * (((16 / 5 : ℝ) * a) ^ 2 / 2) = ((16 / 5 : ℝ) * a) ^ 2 := by
      norm_num; ring
    rw [h2t] at hdeq
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hdeq
    linear_combination a * Real.exp (-((16 / 5 : ℝ) * a) ^ 2 / 2) * hdeq
  have hint_01 : ∫ a in (0 : ℝ)..1, a * witnessF a =
      ((16 / 5 : ℝ) / (Real.sqrt (2 * Real.pi) * (Dc : ℝ))) * (Φ 1 - Φ 0) := by
    have hrew : (fun a : ℝ => a * witnessF a) =
        (fun a : ℝ => ((16 / 5 : ℝ) / (Real.sqrt (2 * Real.pi) * (Dc : ℝ))) *
          (a * zEval polyQ (((16 / 5 : ℝ) * a) ^ 2) * Real.exp (-((16 / 5 : ℝ) * a) ^ 2 / 2))) := by
      ext a; unfold witnessF; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    congr 1
    have hcont' : Continuous (fun a : ℝ => a * zEval polyQ (((16 / 5 : ℝ) * a) ^ 2) *
        Real.exp (-((16 / 5 : ℝ) * a) ^ 2 / 2)) := by
      have := continuous_zEval polyQ
      fun_prop
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hΦ a) (hcont'.intervalIntegrable 0 1)
  rw [hint_Icc, hint_01]
  have hF0 : witnessF 0 = ((16 / 5 : ℝ) / (Real.sqrt (2 * Real.pi) * (Dc : ℝ))) * (Q0_z : ℝ) := by
    unfold witnessF
    have h0 : ((16 / 5 : ℝ) * 0) ^ 2 = 0 := by norm_num
    rw [h0, zEval_zero_eq_headD, polyQ_head]
    norm_num
  have hΦ0 : Φ 0 = -(25 / 256 : ℝ) * (Ant0_z : ℝ) := by
    dsimp only [Φ]
    have h0 : ((16 / 5 : ℝ) * 0) ^ 2 / 2 = 0 := by norm_num
    rw [h0, zEval_zero_eq_headD, polyAnt_head]
    norm_num
  have hΦ1 : Φ 1 = -(25 / 256 : ℝ) * ((AntS_z : ℝ) / (25 : ℝ) ^ 25) * Real.exp (-(128 / 25 : ℝ)) := by
    dsimp only [Φ]
    have hS : ((16 / 5 : ℝ) * 1) ^ 2 / 2 = ((128 : ℤ) : ℝ) / ((25 : ℤ) : ℝ) := by norm_num
    rw [hS, zEval_of_div 128 25 (by norm_num), polyAnt_at_S, polyAnt_len]
    norm_num
  rw [hF0, hΦ0, hΦ1]
  -- Lower bound on exp(128/25) >= 1673/10 from 16 Taylor terms!
  have hexp_lb : (1673 / 10 : ℝ) ≤ Real.exp (128 / 25 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 128 / 25) 16
    have hint_cast : (1673 : ℝ) * ((25 : ℝ) ^ 15 * (Nat.factorial 15 : ℝ)) ≤
        10 * ∑ i ∈ Finset.range 16, (128 : ℝ) ^ i * (25 : ℝ) ^ (15 - i) *
          ((Nat.factorial 15 / Nat.factorial i : ℕ) : ℝ) := by
      exact_mod_cast taylor_exp_16_int
    have hsum_eq :
        (∑ i ∈ Finset.range 16, (128 / 25 : ℝ) ^ i / (Nat.factorial i : ℝ)) *
          ((25 : ℝ) ^ 15 * (Nat.factorial 15 : ℝ)) =
        ∑ i ∈ Finset.range 16, (128 : ℝ) ^ i * (25 : ℝ) ^ (15 - i) *
          ((Nat.factorial 15 / Nat.factorial i : ℕ) : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi15 : i ≤ 15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hdvd : Nat.factorial i ∣ Nat.factorial 15 := Nat.factorial_dvd_factorial hi15
      have hfac_cast : ((Nat.factorial 15 / Nat.factorial i : ℕ) : ℝ) * (Nat.factorial i : ℝ) =
          (Nat.factorial 15 : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
      have hpow25 : (25 : ℝ) ^ i * (25 : ℝ) ^ (15 - i) = (25 : ℝ) ^ 15 := by
        rw [← pow_add, Nat.add_sub_of_le hi15]
      have hfi_ne : (Nat.factorial i : ℝ) ≠ 0 := by positivity
      have h25i_ne : (25 : ℝ) ^ i ≠ 0 := by positivity
      rw [div_pow]
      field_simp [hfi_ne, h25i_ne]
      rw [← hpow25, ← hfac_cast]
      ring
    have hden_pos : (0 : ℝ) < (25 : ℝ) ^ 15 * (Nat.factorial 15 : ℝ) := by positivity
    have hrat_lb : (1673 / 10 : ℝ) ≤ ∑ i ∈ Finset.range 16, (128 / 25 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      nlinarith
    exact hrat_lb.trans hsum
  have hexp_neg_ub : Real.exp (-(128 / 25 : ℝ)) ≤ 10 / 1673 := by
    rw [Real.exp_neg]
    have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1673 / 10) hexp_lb
    simpa [one_div] using hinv
  have hsqrt_lb : (2506628 / 1000000 : ℝ) < Real.sqrt (2 * Real.pi) := by
    have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := lt_trans (by norm_num) hsqrt_lb
  have hA_eq : (A_num : ℝ) = ((128 : ℝ) * (Q0_z : ℝ) + 25 * (Ant0_z : ℝ)) * (25 : ℝ) ^ 24 := by
    exact_mod_cast AB_identities.1
  have hB_eq : (B_num : ℝ) = (AntS_z : ℝ) := by exact_mod_cast AB_identities.2.1
  have hDAB_eq : (D_AB : ℝ) = 128 * (25 : ℝ) ^ 24 * (Dc : ℝ) := by exact_mod_cast AB_identities.2.2.1
  have hB_neg : (B_num : ℝ) ≤ 0 := by exact_mod_cast AB_identities.2.2.2
  have hDAB_pos : (0 : ℝ) < (D_AB : ℝ) := by rw [hDAB_eq]; positivity
  have hcomb :
      ((16 / 5 : ℝ) / (Real.sqrt (2 * Real.pi) * (Dc : ℝ))) * (Q0_z : ℝ) +
      2 * (((16 / 5 : ℝ) / (Real.sqrt (2 * Real.pi) * (Dc : ℝ))) *
        (-(25 / 256 : ℝ) * ((AntS_z : ℝ) / (25 : ℝ) ^ 25) * Real.exp (-(128 / 25 : ℝ)) -
          -(25 / 256 : ℝ) * (Ant0_z : ℝ))) =
      ((16 / 5 : ℝ) * ((A_num : ℝ) - (B_num : ℝ) * Real.exp (-(128 / 25 : ℝ)))) /
        (Real.sqrt (2 * Real.pi) * (D_AB : ℝ)) := by
    rw [hA_eq, hB_eq, hDAB_eq]
    have hsqne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt hsqrt_pos
    field_simp [hsqne, hDne]
    ring
  rw [hcomb, div_le_iff₀ (mul_pos hsqrt_pos hDAB_pos)]
  have hnum_ub : (A_num : ℝ) - (B_num : ℝ) * Real.exp (-(128 / 25 : ℝ)) ≤
      (A_num : ℝ) - (B_num : ℝ) * (10 / 1673) := by nlinarith
  have hfin_real :
      (16 : ℝ) * (1673 * (A_num : ℝ) - 10 * (B_num : ℝ)) * (10 ^ 9 : ℝ) ≤
        1321 * 2506628 * 5 * 1673 * (D_AB : ℝ) := by
    exact_mod_cast final_int_ineq
  nlinarith

/- Part 6: Positive semidefiniteness of K - G -/

lemma psd_K_sub_G (x : ℂ → ℝ) (s : Finset ℂ) (c : ℂ → ℝ) :
    let K := fun t : ℝ => ∫ a in Set.Icc (-1 : ℝ) 1, witnessF a * Real.cos (a * t)
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (K (x i - x j) - witnessG (x i - x j)) := by
  intro K
  have hdiff : ∀ t : ℝ, K t - witnessG t =
      ∫ a in (Set.Icc (-1 : ℝ) 1)ᶜ, (-witnessF a) * Real.cos (a * t) := fun t => by
    have hadd := MeasureTheory.integral_add_compl (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
      (integrable_witnessF_mul_cos t)
    rw [← witnessG_eq_integral t] at hadd
    have hneg : ∫ a in (Set.Icc (-1 : ℝ) 1)ᶜ, (-witnessF a) * Real.cos (a * t) =
        -(∫ a in (Set.Icc (-1 : ℝ) 1)ᶜ, witnessF a * Real.cos (a * t)) := by
      rw [← integral_neg]
      congr 1; ext a; ring
    rw [hneg]
    dsimp only [K]
    linarith
  have hterm : ∀ i ∈ s, ∀ j ∈ s,
      c i * c j * (K (x i - x j) - witnessG (x i - x j)) =
      ∫ a in (Set.Icc (-1 : ℝ) 1)ᶜ, (-witnessF a) * (c i * c j * Real.cos (a * (x i - x j))) := by
    intro i _ j _
    rw [hdiff (x i - x j), ← integral_const_mul]
    congr 1; ext a; ring
  have hint_ij : ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun a : ℝ => (-witnessF a) * (c i * c j * Real.cos (a * (x i - x j))))
        (volume.restrict (Set.Icc (-1 : ℝ) 1)ᶜ) := by
    intro i _ j _
    have h1 : Integrable (fun a : ℝ => -(c i * c j) * (witnessF a * Real.cos (a * (x i - x j))))
        (volume.restrict (Set.Icc (-1 : ℝ) 1)ᶜ) :=
      ((integrable_witnessF_mul_cos (x i - x j)).const_mul (-(c i * c j))).integrableOn
    refine h1.congr (ae_of_all _ fun a => ?_)
    ring
  have hsum_eq :
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * (K (x i - x j) - witnessG (x i - x j)) =
      ∫ a in (Set.Icc (-1 : ℝ) 1)ᶜ,
        (-witnessF a) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.cos (a * (x i - x j))) := by
    trans ∑ i ∈ s, ∑ j ∈ s,
        ∫ a in (Set.Icc (-1 : ℝ) 1)ᶜ, (-witnessF a) * (c i * c j * Real.cos (a * (x i - x j)))
    · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
    · trans ∑ i ∈ s, ∫ a in (Set.Icc (-1 : ℝ) 1)ᶜ,
          ∑ j ∈ s, (-witnessF a) * (c i * c j * Real.cos (a * (x i - x j)))
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← integral_finsetSum s (fun j hj => hint_ij i hi j hj)]
      · rw [← integral_finsetSum s (fun i hi => integrable_finsetSum s (fun j hj => hint_ij i hi j hj))]
        congr 1; ext a
        simp only [Finset.mul_sum]
  rw [hsum_eq]
  refine MeasureTheory.setIntegral_nonneg measurableSet_Icc.compl fun a ha => ?_
  have hF : 0 ≤ -witnessF a := neg_nonneg.mpr (witnessF_nonpos_outside ha)
  have hcos : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.cos (a * (x i - x j)) := by
    have hid : ∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.cos (a * (x i - x j)) =
        (∑ i ∈ s, c i * Real.cos (a * x i)) ^ 2 + (∑ i ∈ s, c i * Real.sin (a * x i)) ^ 2 := by
      simp only [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_sub, Real.cos_sub]
      ring
    rw [hid]
    positivity
  exact mul_nonneg hF hcos

end DirichletH1Proof

theorem OMA.solution : OMA.R_DirichletCharacter_distinct_prop_lt_R2_H2_R1.H1 := by
  exact ⟨DirichletH1Proof.witnessF, DirichletH1Proof.witnessG,
    DirichletH1Proof.continuous_witnessF,
    DirichletH1Proof.witnessG_nonneg,
    DirichletH1Proof.witnessG_zero,
    DirichletH1Proof.witnessF_integral_bound,
    DirichletH1Proof.psd_K_sub_G⟩
