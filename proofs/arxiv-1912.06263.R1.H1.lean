import OMAReductions.R_arxiv_1912_06263_R1

/-!
# Proof of arxiv-1912.06263.R1.H1

Omega-estimate for the lattice-point error term `E_q(x)` in Heisenberg dilates of the
Cygan-Koranyi ball: for every `q >= 3` and every `alpha > 3`, `E_q(x)` is not
`O(x^(2q + 2 - alpha))` as `x -> oo`.

We test `E_q(sqrt y)` on `[M, 2M]` against a compactly supported even-order polynomial
bump `phi(y / M) * sin(2 * pi * y)` with `M = 56 * q * L^4`, apply two-step integration
by parts to the lattice sum, evaluate the main oscillatory sum via 1D Poisson summation
and two-step stationary/non-stationary phase integration by parts, and establish an
elementary positive lower bound for the resulting Fresnel cosine integrals.
-/

namespace Arxiv191206263H1

open MeasureTheory Filter Topology FourierTransform OMA.S_arxiv_1912_06263
open scoped BigOperators

/-! ### Section 1: Complex exponential helper `cexp2pi` -/

private noncomputable def cexp2pi (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

private lemma norm_cexp2pi (x : ℝ) : ‖cexp2pi x‖ = 1 := by
  unfold cexp2pi
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma cexp2pi_add (x y : ℝ) : cexp2pi (x + y) = cexp2pi x * cexp2pi y := by
  unfold cexp2pi
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma cexp2pi_sub (x y : ℝ) : cexp2pi (x - y) = cexp2pi x * cexp2pi (-y) := by
  rw [sub_eq_add_neg, cexp2pi_add]

private lemma cexp2pi_int (k : ℤ) : cexp2pi (k : ℝ) = 1 := by
  unfold cexp2pi
  have h : (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma cexp2pi_nat (n : ℕ) : cexp2pi (n : ℝ) = 1 := by
  simpa using cexp2pi_int (n : ℤ)

private lemma cexp2pi_re (x : ℝ) : (cexp2pi x).re = Real.cos (2 * Real.pi * x) := by
  unfold cexp2pi
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private lemma cexp2pi_im (x : ℝ) : (cexp2pi x).im = Real.sin (2 * Real.pi * x) := by
  unfold cexp2pi
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_im]

private lemma hasDerivAt_cexp2pi_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => cexp2pi (f t))
      ((2 * Real.pi * Complex.I * (f' : ℂ)) * cexp2pi (f x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x := hf.ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * Complex.I * (f t : ℂ))
      (2 * Real.pi * Complex.I * (f' : ℂ)) x := h1.const_mul _
  have h3 := h2.cexp
  simpa [cexp2pi, mul_comm] using h3

private lemma continuous_cexp2pi : Continuous cexp2pi := by
  unfold cexp2pi
  fun_prop

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
  exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

private lemma norm_two_pi_I : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le]

/-! ### Section 2: Polynomial bump `cut P` and iterated IBP -/

private lemma dvd_X_sub_C_pow_derivative {P : Polynomial ℝ} {a : ℝ} {k : ℕ}
    (h : (Polynomial.X - Polynomial.C a) ^ (k + 1) ∣ P) :
    (Polynomial.X - Polynomial.C a) ^ k ∣ Polynomial.derivative P := by
  rcases h with ⟨Q, rfl⟩
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
  refine ⟨Polynomial.C ((k + 1 : ℕ) : ℝ) * Q + (Polynomial.X - Polynomial.C a) * Polynomial.derivative Q, ?_⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  ring

private lemma dvd_X_sub_C_pow_iter_derivative {P : Polynomial ℝ} {a : ℝ} {K j : ℕ} (hj : j ≤ K)
    (h : (Polynomial.X - Polynomial.C a) ^ K ∣ P) :
    (Polynomial.X - Polynomial.C a) ^ (K - j) ∣ Polynomial.derivative^[j] P := by
  induction j generalizing P with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h1 := ih (Nat.le_of_succ_le hj) h
    have hsub : K - j = (K - (j + 1)) + 1 := by omega
    rw [hsub] at h1
    exact dvd_X_sub_C_pow_derivative h1

private lemma eval_eq_zero_of_dvd_X_sub_C_pow {P : Polynomial ℝ} {a : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (h : (Polynomial.X - Polynomial.C a) ^ k ∣ P) : P.eval a = 0 := by
  rcases h with ⟨Q, rfl⟩
  simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow (by omega : k ≠ 0)]

private noncomputable def cut (P : Polynomial ℝ) (u : ℝ) : ℝ :=
  if 1 ≤ u ∧ u ≤ 2 then P.eval u else 0

private lemma cut_of_mem {P : Polynomial ℝ} {u : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 2) :
    cut P u = P.eval u := by
  simp [cut, h1, h2]

private lemma cut_of_not_mem {P : Polynomial ℝ} {u : ℝ} (h : ¬ (1 ≤ u ∧ u ≤ 2)) :
    cut P u = 0 := by
  simp [cut, h]

private lemma cut_of_lt_one {P : Polynomial ℝ} {u : ℝ} (h : u < 1) : cut P u = 0 :=
  cut_of_not_mem fun ⟨h1, _⟩ => by linarith

private lemma cut_of_gt_two {P : Polynomial ℝ} {u : ℝ} (h : 2 < u) : cut P u = 0 :=
  cut_of_not_mem fun ⟨_, h2⟩ => by linarith

private lemma cut_continuous {P : Polynomial ℝ} (h1 : P.eval 1 = 0) (h2 : P.eval 2 = 0) :
    Continuous (cut P) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu1 : u < 1
  · have hev : cut P =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hu1] with t ht
      exact cut_of_lt_one ht
    exact continuousAt_const.congr hev.symm
  · by_cases hu2 : 2 < u
    · have hev : cut P =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_gt_nhds hu2] with t ht
        exact cut_of_gt_two ht
      exact continuousAt_const.congr hev.symm
    · by_cases hmid : 1 < u ∧ u < 2
      · have hev : cut P =ᶠ[𝓝 u] fun t => P.eval t := by
          filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with t ht
          exact cut_of_mem ht.1.le ht.2.le
        exact P.continuous.continuousAt.congr hev.symm
      · have hcase : u = 1 ∨ u = 2 := by
          push Not at hu1 hu2 hmid
          rcases eq_or_lt_of_le hu1 with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr (le_antisymm hu2 (hmid hgt))
        have hval : P.eval u = 0 := by rcases hcase with rfl | rfl <;> assumption
        have hcu : cut P u = 0 := by
          rcases hcase with rfl | rfl
          · rw [cut_of_mem le_rfl (by norm_num), h1]
          · rw [cut_of_mem (by norm_num) le_rfl, h2]
        rw [ContinuousAt, hcu, Metric.tendsto_nhds]
        intro ε hε
        have hP := (Metric.tendsto_nhds.mp (P.continuous.continuousAt (x := u))) ε hε
        filter_upwards [hP] with t ht
        rw [hval] at ht
        by_cases hmem : 1 ≤ t ∧ t ≤ 2
        · simpa [cut, hmem] using ht
        · simpa [cut, hmem] using hε

private lemma cut_hasDerivAt {P : Polynomial ℝ}
    (h1 : (Polynomial.X - Polynomial.C 1) ^ 2 ∣ P)
    (h2 : (Polynomial.X - Polynomial.C 2) ^ 2 ∣ P) (u : ℝ) :
    HasDerivAt (cut P) (cut (Polynomial.derivative P) u) u := by
  by_cases hu1 : u < 1
  · have hev : cut P =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hu1] with t ht
      exact cut_of_lt_one ht
    rw [cut_of_lt_one hu1]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hu2 : 2 < u
    · have hev : cut P =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_gt_nhds hu2] with t ht
        exact cut_of_gt_two ht
      rw [cut_of_gt_two hu2]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases hmid : 1 < u ∧ u < 2
      · have hev : cut P =ᶠ[𝓝 u] fun t => P.eval t := by
          filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with t ht
          exact cut_of_mem ht.1.le ht.2.le
        rw [cut_of_mem hmid.1.le hmid.2.le]
        exact P.hasDerivAt u |>.congr_of_eventuallyEq hev
      · have hcase : u = 1 ∨ u = 2 := by
          push Not at hu1 hu2 hmid
          rcases eq_or_lt_of_le hu1 with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr (le_antisymm hu2 (hmid hgt))
        have hdvd : (Polynomial.X - Polynomial.C u) ^ 2 ∣ P := by
          rcases hcase with rfl | rfl <;> assumption
        have hPu : P.eval u = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hdvd
        have hP'u : (Polynomial.derivative P).eval u = 0 :=
          eval_eq_zero_of_dvd_X_sub_C_pow (by omega) (dvd_X_sub_C_pow_derivative hdvd)
        have hcu : cut P u = 0 := by
          rcases hcase with rfl | rfl
          · rw [cut_of_mem le_rfl (by norm_num), hPu]
          · rw [cut_of_mem (by norm_num) le_rfl, hPu]
        have hc'u : cut (Polynomial.derivative P) u = 0 := by
          rcases hcase with rfl | rfl
          · rw [cut_of_mem le_rfl (by norm_num), hP'u]
          · rw [cut_of_mem (by norm_num) le_rfl, hP'u]
        rw [hc'u, hasDerivAt_iff_tendsto_slope_zero]
        rcases hdvd with ⟨Q, hQ⟩
        have hQcont : ContinuousAt (fun t : ℝ => Q.eval (u + t)) 0 := by
          have : Continuous (fun t : ℝ => Q.eval (u + t)) := Q.continuous.comp (continuous_const.add continuous_id)
          exact this.continuousAt
        have hlim : Tendsto (fun t : ℝ => |t| * |Q.eval (u + t)|) (𝓝[≠] 0) (𝓝 0) := by
          have h0 : Tendsto (fun t : ℝ => |t| * |Q.eval (u + t)|) (𝓝 0) (𝓝 (|0| * |Q.eval (u + 0)|)) :=
            (continuous_abs.continuousAt).mul (continuous_abs.continuousAt.comp hQcont)
          simpa using h0.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        rw [hcu, sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hmem : 1 ≤ u + t ∧ u + t ≤ 2
        · rw [cut_of_mem hmem.1 hmem.2, hQ]
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, add_sub_cancel_left]
          rw [abs_mul, abs_pow, sq]
          have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
          field_simp [habs]
          exact le_rfl
        · rw [cut_of_not_mem hmem, abs_zero, mul_zero]
          positivity

private lemma cut_bdd (P : Polynomial ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, |cut P u| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (P.continuous.continuousOn (s := Set.Icc (1 : ℝ) 2))
  refine ⟨max B 0, le_max_right _ _, fun u => ?_⟩
  by_cases hmem : 1 ≤ u ∧ u ≤ 2
  · rw [cut_of_mem hmem.1 hmem.2]
    exact (hB u hmem).trans (le_max_left _ _)
  · rw [cut_of_not_mem hmem, abs_zero]
    exact le_max_right _ _

private lemma cut_sq_bound_one {P : Polynomial ℝ}
    (h1 : (Polynomial.X - Polynomial.C 1) ^ 2 ∣ P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 1 ≤ u → u ≤ 2 → |cut P u| ≤ B * (u - 1) ^ 2 := by
  rcases h1 with ⟨Q, rfl⟩
  obtain ⟨B, hB0, hB⟩ := cut_bdd Q
  refine ⟨B, hB0, fun u hu1 hu2 => ?_⟩
  rw [cut_of_mem hu1 hu2]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [abs_mul, abs_pow, sq_abs]
  have hQu : |Q.eval u| ≤ B := by
    have := hB u
    rwa [cut_of_mem hu1 hu2] at this
  nlinarith [sq_nonneg (u - 1)]

private lemma cut_sq_bound_two {P : Polynomial ℝ}
    (h2 : (Polynomial.X - Polynomial.C 2) ^ 2 ∣ P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 1 ≤ u → u ≤ 2 → |cut P u| ≤ B * (2 - u) ^ 2 := by
  rcases h2 with ⟨Q, rfl⟩
  obtain ⟨B, hB0, hB⟩ := cut_bdd Q
  refine ⟨B, hB0, fun u hu1 hu2 => ?_⟩
  rw [cut_of_mem hu1 hu2]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [abs_mul, abs_pow, sq_abs]
  have hQu : |Q.eval u| ≤ B := by
    have := hB u
    rwa [cut_of_mem hu1 hu2] at this
  have hsq : (u - 2) ^ 2 = (2 - u) ^ 2 := by ring
  rw [hsq]
  nlinarith [sq_nonneg (2 - u)]

private lemma ibp_poly_full {M : ℝ} (hM : 0 < M) (P : Polynomial ℝ) (j : ℕ)
    (h1 : (Polynomial.X - Polynomial.C 1) ^ j ∣ P)
    (h2 : (Polynomial.X - Polynomial.C 2) ^ j ∣ P) :
    (∫ y in M..(2 * M), Complex.ofReal (P.eval (y / M)) * cexp2pi y) =
      (-(1 / (2 * Real.pi * Complex.I * (M : ℂ)))) ^ j *
        (∫ y in M..(2 * M), Complex.ofReal ((Polynomial.derivative^[j] P).eval (y / M)) * cexp2pi y) := by
  induction j generalizing P with
  | zero => simp [Function.iterate_zero]
  | succ j ih =>
    have hP1 : P.eval 1 = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) h1
    have hP2 : P.eval 2 = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) h2
    let u : ℝ → ℂ := fun y => Complex.ofReal (P.eval (y / M))
    let u' : ℝ → ℂ := fun y => Complex.ofReal ((Polynomial.derivative P).eval (y / M) / M)
    let v : ℝ → ℂ := fun y => cexp2pi y / (2 * Real.pi * Complex.I)
    let v' : ℝ → ℂ := fun y => cexp2pi y
    have hu : ∀ y ∈ Set.uIcc M (2 * M), HasDerivAt u (u' y) y := fun y _ => by
      have hdiv : HasDerivAt (fun t : ℝ => t / M) (1 / M) y := (hasDerivAt_id y).div_const M
      have hcomp := (P.hasDerivAt (y / M)).comp y hdiv
      simpa [u, u', div_eq_mul_inv, mul_comm] using hcomp.ofReal_comp
    have hv : ∀ y ∈ Set.uIcc M (2 * M), HasDerivAt v (v' y) y := fun y _ => by
      have hce := (hasDerivAt_cexp2pi_comp (hasDerivAt_id y)).div_const (2 * Real.pi * Complex.I)
      have hsimp : (2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ) * cexp2pi y) / (2 * Real.pi * Complex.I) =
          cexp2pi y := by
        have hne := two_pi_I_ne_zero
        simp only [Complex.ofReal_one, mul_one]
        field_simp [hne]
      simpa [v, v', hsimp] using hce
    have hu'_int : IntervalIntegrable u' volume M (2 * M) := by
      apply Continuous.intervalIntegrable
      have : Continuous (fun y : ℝ => (Polynomial.derivative P).eval (y / M) / M) :=
        ((Polynomial.derivative P).continuous.comp (continuous_id.div_const M)).div_const M
      exact Complex.continuous_ofReal.comp this
    have hv'_int : IntervalIntegrable v' volume M (2 * M) :=
      continuous_cexp2pi.intervalIntegrable M (2 * M)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have h2M : (2 * M) / M = 2 := by field_simp [hM.ne']
    have h1M : M / M = 1 := div_self hM.ne'
    have hbdry : u (2 * M) * v (2 * M) - u M * v M = 0 := by
      simp [u, h2M, h1M, hP1, hP2]
    rw [hbdry, zero_sub] at hibp
    have hrhs : -(∫ y in M..(2 * M), u' y * v y) =
        -(1 / (2 * Real.pi * Complex.I * (M : ℂ))) *
          (∫ y in M..(2 * M), Complex.ofReal ((Polynomial.derivative P).eval (y / M)) * cexp2pi y) := by
      rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [u', v, Complex.ofReal_div]
      ring
    have hstep : (∫ y in M..(2 * M), Complex.ofReal (P.eval (y / M)) * cexp2pi y) =
        -(1 / (2 * Real.pi * Complex.I * (M : ℂ))) *
          (∫ y in M..(2 * M), Complex.ofReal ((Polynomial.derivative P).eval (y / M)) * cexp2pi y) := by
      simpa [u, v'] using hibp.trans hrhs
    rw [hstep, ih (Polynomial.derivative P) (dvd_X_sub_C_pow_derivative h1) (dvd_X_sub_C_pow_derivative h2),
      Function.iterate_succ_apply, pow_succ', ← mul_assoc]

private lemma norm_ibp_poly_full_le (P : Polynomial ℝ) (j : ℕ)
    (h1 : (Polynomial.X - Polynomial.C 1) ^ j ∣ P)
    (h2 : (Polynomial.X - Polynomial.C 2) ^ j ∣ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M →
      ‖∫ y in M..(2 * M), Complex.ofReal (P.eval (y / M)) * cexp2pi y‖ ≤ C * M / M ^ j := by
  obtain ⟨B, hB0, hB⟩ := cut_bdd (Polynomial.derivative^[j] P)
  refine ⟨B, hB0, fun M hM => ?_⟩
  have hMpos : 0 < M := by linarith
  rw [ibp_poly_full hMpos P j h1 h2, norm_mul, norm_pow, norm_neg, norm_div, norm_one,
    norm_mul, norm_two_pi_I, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpow : (1 / (2 * Real.pi * M)) ^ j ≤ 1 / M ^ j := by
    rw [one_div_pow]
    have h1le : M ^ j ≤ (2 * Real.pi * M) ^ j := by
      gcongr
      nlinarith
    exact one_div_le_one_div_of_le (pow_pos hMpos j) h1le
  have hint : ‖∫ y in M..(2 * M), Complex.ofReal ((Polynomial.derivative^[j] P).eval (y / M)) * cexp2pi y‖ ≤
      B * M := by
    have hle : M ≤ 2 * M := by linarith
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := M) (b := 2 * M)
      (C := B) (f := fun y => Complex.ofReal ((Polynomial.derivative^[j] P).eval (y / M)) * cexp2pi y)
      fun y hy => by
        rw [Set.uIoc_of_le hle] at hy
        rw [norm_mul, norm_cexp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hy1 : 1 ≤ y / M := (one_le_div hMpos).mpr hy.1.le
        have hy2 : y / M ≤ 2 := (div_le_iff₀ hMpos).mpr (by linarith [hy.2])
        have := hB (y / M)
        rwa [cut_of_mem hy1 hy2] at this
    simpa [abs_of_nonneg hMpos.le, two_mul] using hbound
  calc (1 / (2 * Real.pi * M)) ^ j *
        ‖∫ y in M..(2 * M), Complex.ofReal ((Polynomial.derivative^[j] P).eval (y / M)) * cexp2pi y‖
      ≤ (1 / M ^ j) * (B * M) := by gcongr
    _ = B * M / M ^ j := by ring

private lemma ibp_poly_partial {M R : ℝ} (hM : 0 < M) (hRM : M ≤ R) (hR2 : R ≤ 2 * M)
    (P : Polynomial ℝ) (h2 : (Polynomial.X - Polynomial.C 2) ^ 2 ∣ P) :
    (∫ y in R..(2 * M), Complex.ofReal (P.eval (y / M)) * cexp2pi y) =
      -(1 / (2 * Real.pi * Complex.I)) * Complex.ofReal (P.eval (R / M)) * cexp2pi R +
      (1 / ((2 * Real.pi * Complex.I) ^ 2 * (M : ℂ))) *
        Complex.ofReal ((Polynomial.derivative P).eval (R / M)) * cexp2pi R +
      (1 / ((2 * Real.pi * Complex.I) ^ 2 * (M : ℂ) ^ 2)) *
        (∫ y in R..(2 * M), Complex.ofReal ((Polynomial.derivative (Polynomial.derivative P)).eval (y / M)) * cexp2pi y) := by
  have hstep : ∀ Q : Polynomial ℝ, Q.eval 2 = 0 →
      (∫ y in R..(2 * M), Complex.ofReal (Q.eval (y / M)) * cexp2pi y) =
        -(1 / (2 * Real.pi * Complex.I)) * Complex.ofReal (Q.eval (R / M)) * cexp2pi R -
        (1 / (2 * Real.pi * Complex.I * (M : ℂ))) *
          (∫ y in R..(2 * M), Complex.ofReal ((Polynomial.derivative Q).eval (y / M)) * cexp2pi y) := by
    intro Q hQ2
    let u : ℝ → ℂ := fun y => Complex.ofReal (Q.eval (y / M))
    let u' : ℝ → ℂ := fun y => Complex.ofReal ((Polynomial.derivative Q).eval (y / M) / M)
    let v : ℝ → ℂ := fun y => cexp2pi y / (2 * Real.pi * Complex.I)
    let v' : ℝ → ℂ := fun y => cexp2pi y
    have hu : ∀ y ∈ Set.uIcc R (2 * M), HasDerivAt u (u' y) y := fun y _ => by
      have hdiv : HasDerivAt (fun t : ℝ => t / M) (1 / M) y := (hasDerivAt_id y).div_const M
      simpa [u, u', div_eq_mul_inv, mul_comm] using ((Q.hasDerivAt (y / M)).comp y hdiv).ofReal_comp
    have hv : ∀ y ∈ Set.uIcc R (2 * M), HasDerivAt v (v' y) y := fun y _ => by
      have hce := (hasDerivAt_cexp2pi_comp (hasDerivAt_id y)).div_const (2 * Real.pi * Complex.I)
      have hsimp : (2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ) * cexp2pi y) / (2 * Real.pi * Complex.I) =
          cexp2pi y := by
        have hne := two_pi_I_ne_zero
        simp only [Complex.ofReal_one, mul_one]
        field_simp [hne]
      simpa [v, v', hsimp] using hce
    have hu'_int : IntervalIntegrable u' volume R (2 * M) := by
      apply Continuous.intervalIntegrable
      exact Complex.continuous_ofReal.comp
        (((Polynomial.derivative Q).continuous.comp (continuous_id.div_const M)).div_const M)
    have hv'_int : IntervalIntegrable v' volume R (2 * M) :=
      continuous_cexp2pi.intervalIntegrable R (2 * M)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have h2M : (2 * M) / M = 2 := by field_simp [hM.ne']
    have hbd : u (2 * M) * v (2 * M) - u R * v R =
        -(1 / (2 * Real.pi * Complex.I)) * Complex.ofReal (Q.eval (R / M)) * cexp2pi R := by
      simp only [u, v, h2M, hQ2, Complex.ofReal_zero, zero_mul, zero_sub]
      ring
    have hint : (∫ y in R..(2 * M), u' y * v y) =
        (1 / (2 * Real.pi * Complex.I * (M : ℂ))) *
          (∫ y in R..(2 * M), Complex.ofReal ((Polynomial.derivative Q).eval (y / M)) * cexp2pi y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [u', v, Complex.ofReal_div]
      ring
    simpa [u, v', hbd, hint] using hibp
  have hP2 : P.eval 2 = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) h2
  have hP'2 : (Polynomial.derivative P).eval 2 = 0 :=
    eval_eq_zero_of_dvd_X_sub_C_pow (by omega) (dvd_X_sub_C_pow_derivative h2)
  rw [hstep P hP2, hstep (Polynomial.derivative P) hP'2]
  have _ := hRM
  have _ := hR2
  ring

/-! ### Section 3: Lattice counting (`r2q`, `B2M`, upper and shell lower bounds) -/

private def normSq {q : ℕ} (z : Fin (2 * q) → ℤ) : ℕ :=
  ∑ i : Fin (2 * q), (z i).natAbs ^ 2

private lemma normSq_cast_int {q : ℕ} (z : Fin (2 * q) → ℤ) :
    (normSq z : ℤ) = ∑ i : Fin (2 * q), (z i) ^ 2 := by
  unfold normSq
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sq_abs (z i)

private lemma normSq_cast_real {q : ℕ} (z : Fin (2 * q) → ℤ) :
    (normSq z : ℝ) = ∑ i : Fin (2 * q), ((z i : ℤ) : ℝ) ^ 2 := by
  have h := congrArg (Int.cast (R := ℝ)) (normSq_cast_int z)
  simpa using h

private lemma natAbs_sq_le_normSq {q : ℕ} (z : Fin (2 * q) → ℤ) (i : Fin (2 * q)) :
    (z i).natAbs ^ 2 ≤ normSq z :=
  Finset.single_le_sum (f := fun j => (z j).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private noncomputable def r2q (q n : ℕ) : ℕ :=
  Set.ncard {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)}

private lemma r2q_eq_filter_card (q n B : ℕ) (hnB : n ≤ B ^ 2) :
    r2q q n = ((Fintype.piFinset fun _ : Fin (2 * q) => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
      (fun z => normSq z = n)).card := by
  let box : Finset (Fin (2 * q) → ℤ) :=
    Fintype.piFinset fun _ : Fin (2 * q) => Finset.Icc (-(B : ℤ)) (B : ℤ)
  have heq : {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)} =
      ((box.filter fun z => normSq z = n) : Set (Fin (2 * q) → ℤ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, box, Fintype.mem_piFinset,
      Finset.mem_Icc]
    constructor
    · intro hz
      have hnsq : normSq z = n := Int.ofNat.inj ((normSq_cast_int z).trans hz)
      refine ⟨fun i => ?_, hnsq⟩
      have hsq : (z i).natAbs ^ 2 ≤ B ^ 2 := (natAbs_sq_le_normSq z i).trans (hnsq ▸ hnB)
      have hle : (z i).natAbs ≤ B := by nlinarith
      omega
    · rintro ⟨_, hnsq⟩
      rw [← normSq_cast_int, hnsq]
  rw [r2q, heq, Set.ncard_coe_finset]

private lemma sum_r2q_le (q N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range (N + 1), r2q q n ≤ 9 ^ q * N ^ q := by
  set B : ℕ := Nat.sqrt N
  have hB1 : 1 ≤ B := by
    have : Nat.sqrt 1 ≤ Nat.sqrt N := Nat.sqrt_le_sqrt hN
    simpa [B] using this
  have hBsq : B ^ 2 ≤ N := by
    simpa [sq] using Nat.sqrt_le N
  let box : Finset (Fin (2 * q) → ℤ) :=
    Fintype.piFinset fun _ : Fin (2 * q) => Finset.Icc (-(B : ℤ)) (B : ℤ)
  let S : Finset (Fin (2 * q) → ℤ) := box.filter fun z => normSq z ≤ N
  have hmaps : ∀ z ∈ S, normSq z ∈ Finset.range (N + 1) := by
    intro z hz
    have h := (Finset.mem_filter.mp hz).2
    exact Finset.mem_range.mpr (by omega)
  have hsum : ∑ n ∈ Finset.range (N + 1), r2q q n = S.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hBn : n ≤ (B + 1) ^ 2 := by
      have hlt : N < (B + 1) * (B + 1) := Nat.lt_succ_sqrt N
      nlinarith
    have hfilt : S.filter (fun z => normSq z = n) = box.filter (fun z => normSq z = n) := by
      ext z
      simp only [S, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hz, _⟩, rfl⟩; exact ⟨hz, rfl⟩
      · rintro ⟨hz, rfl⟩; exact ⟨⟨hz, hnN⟩, rfl⟩
    rw [hfilt]
    have heq : {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)} =
        ((box.filter fun z => normSq z = n) : Set (Fin (2 * q) → ℤ)) := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, box, Fintype.mem_piFinset,
        Finset.mem_Icc]
      constructor
      · intro hz
        have hnsq : normSq z = n := Int.ofNat.inj ((normSq_cast_int z).trans hz)
        refine ⟨fun i => ?_, hnsq⟩
        have hsq : (z i).natAbs ^ 2 ≤ N := (natAbs_sq_le_normSq z i).trans (hnsq ▸ hnN)
        have hle : (z i).natAbs ≤ B := by
          have := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
          exact this
        omega
      · rintro ⟨_, hnsq⟩
        rw [← normSq_cast_int, hnsq]
    rw [r2q, heq, Set.ncard_coe_finset]
  rw [hsum]
  have hcard : S.card ≤ box.card := Finset.card_filter_le _ _
  have hbox : box.card = (2 * B + 1) ^ (2 * q) := by
    have hc : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
      rw [Int.card_Icc]; omega
    simp [box, Fintype.card_piFinset, hc]
  have h9 : (2 * B + 1) ^ (2 * q) ≤ 9 ^ q * N ^ q := by
    have hsq : (2 * B + 1) ^ 2 ≤ 9 * N := by nlinarith
    calc (2 * B + 1) ^ (2 * q) = ((2 * B + 1) ^ 2) ^ q := by rw [← pow_mul, mul_comm]
      _ ≤ (9 * N) ^ q := Nat.pow_le_pow_left hsq q
      _ = 9 ^ q * N ^ q := Nat.mul_pow 9 N q
  exact hcard.trans (hbox.le.trans h9)

private lemma sum_r2q_shell_ge (q L : ℕ) (hq : 1 ≤ q) (hL : 1 ≤ L) :
    let M := 56 * q * L ^ 4
    L ^ (4 * q) ≤ ∑ n ∈ (Finset.range (2 * M)).filter (fun n => 5 * M ≤ 4 * n ∧ 4 * n ≤ 7 * M),
      r2q q n := by
  intro M
  let a : ℤ := (6 * L ^ 2 : ℕ)
  let b : ℤ := (7 * L ^ 2 : ℕ)
  let cube : Finset (Fin (2 * q) → ℤ) :=
    Fintype.piFinset fun _ : Fin (2 * q) => Finset.Icc a b
  let T : Finset ℕ := (Finset.range (2 * M)).filter (fun n => 5 * M ≤ 4 * n ∧ 4 * n ≤ 7 * M)
  have hMpos : 1 ≤ M := by
    have hL4 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L hL
    have : 56 * 1 * 1 ≤ 56 * q * L ^ 4 := by nlinarith
    omega
  have hmaps : ∀ z ∈ cube, normSq z ∈ T := by
    intro z hz
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hz
    have hlo : 2 * q * (6 * L ^ 2) ^ 2 ≤ normSq z := by
      have hterm : ∀ i : Fin (2 * q), (6 * L ^ 2) ^ 2 ≤ (z i).natAbs ^ 2 := fun i => by
        have hzi := (hz i).1
        have hab : 6 * L ^ 2 ≤ (z i).natAbs := by omega
        exact Nat.pow_le_pow_left hab 2
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      simpa [normSq] using this
    have hhi : normSq z ≤ 2 * q * (7 * L ^ 2) ^ 2 := by
      have hterm : ∀ i : Fin (2 * q), (z i).natAbs ^ 2 ≤ (7 * L ^ 2) ^ 2 := fun i => by
        have hzi1 := (hz i).1
        have hzi2 := (hz i).2
        have hab : (z i).natAbs ≤ 7 * L ^ 2 := by omega
        exact Nat.pow_le_pow_left hab 2
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      simpa [normSq] using this
    have h5 : 5 * M ≤ 4 * normSq z := by
      have : 4 * (2 * q * (6 * L ^ 2) ^ 2) = 288 * q * L ^ 4 := by ring
      have : 5 * M = 280 * q * L ^ 4 := by dsimp [M]; ring
      nlinarith
    have h7 : 4 * normSq z ≤ 7 * M := by
      have : 4 * (2 * q * (7 * L ^ 2) ^ 2) = 392 * q * L ^ 4 := by ring
      have : 7 * M = 392 * q * L ^ 4 := by dsimp [M]; ring
      nlinarith
    have hlt : normSq z < 2 * M := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h5, h7⟩
  have hcube_card : L ^ (4 * q) ≤ cube.card := by
    have hc : cube.card = (L ^ 2 + 1) ^ (2 * q) := by
      have hc1 : (Finset.Icc a b).card = L ^ 2 + 1 := by
        rw [Int.card_Icc]
        dsimp only [a, b]
        have hsub : ((7 * L ^ 2 : ℕ) : ℤ) + 1 - ((6 * L ^ 2 : ℕ) : ℤ) = ((L ^ 2 + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [hsub, Int.toNat_natCast]
      simp [cube, Fintype.card_piFinset, hc1]
    rw [hc]
    calc L ^ (4 * q) = (L ^ 2) ^ (2 * q) := by rw [← pow_mul]; congr 1; ring
      _ ≤ (L ^ 2 + 1) ^ (2 * q) := Nat.pow_le_pow_left (Nat.le_succ _) _
  rw [Finset.card_eq_sum_card_fiberwise hmaps] at hcube_card
  refine hcube_card.trans (Finset.sum_le_sum fun n hn => ?_)
  have hn2M : n ≤ (2 * M) ^ 2 := by
    have h1 : n < 2 * M := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    nlinarith
  rw [r2q_eq_filter_card q n (2 * M) hn2M]
  refine Finset.card_le_card fun z hz => ?_
  simp only [Finset.mem_filter, cube, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
  refine ⟨fun i => ?_, hz.2⟩
  have hzi1 := (hz.1 i).1
  have hzi2 := (hz.1 i).2
  have h7le : 7 * L ^ 2 ≤ 2 * M := by
    have hL2 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right hL (by omega)
    dsimp [M]
    nlinarith
  omega

private noncomputable def B2M (q M : ℕ) : Finset ((Fin (2 * q) → ℤ) × ℤ) :=
  let boxZ : Finset (Fin (2 * q) → ℤ) :=
    Fintype.piFinset fun _ : Fin (2 * q) => Finset.Icc (-(2 * M : ℤ)) (2 * M : ℤ)
  let boxW : Finset ℤ := Finset.Icc (-(2 * M : ℤ)) (2 * M : ℤ)
  (boxZ ×ˢ boxW).filter fun p => (normSq p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (2 * (M : ℝ)) ^ 2

private noncomputable def rad {q : ℕ} (p : (Fin (2 * q) → ℤ) × ℤ) : ℝ :=
  Real.sqrt ((normSq p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)

private lemma rad_nonneg {q : ℕ} (p : (Fin (2 * q) → ℤ) × ℤ) : 0 ≤ rad p :=
  Real.sqrt_nonneg _

private lemma rad_sq {q : ℕ} (p : (Fin (2 * q) → ℤ) × ℤ) :
    rad p ^ 2 = (normSq p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma rad_le_iff {q : ℕ} (p : (Fin (2 * q) → ℤ) × ℤ) {y : ℝ} (hy : 0 ≤ y) :
    rad p ≤ y ↔ (normSq p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ y ^ 2 := by
  constructor
  · intro h
    rw [← rad_sq p]
    nlinarith [rad_nonneg p]
  · intro h
    rw [← rad_sq p] at h
    nlinarith [rad_nonneg p]

private lemma latticeCount_sqrt_eq_sum_indicator (q M : ℕ) {y : ℝ}
    (hy0 : 0 ≤ y) (hy2 : y ≤ 2 * (M : ℝ)) :
    (latticeCount q (Real.sqrt y) : ℝ) =
      ∑ p ∈ B2M q M, if rad p ≤ y then (1 : ℝ) else 0 := by
  have hsqrt4 : (Real.sqrt y) ^ 4 = y ^ 2 := by
    have : (Real.sqrt y) ^ 4 = ((Real.sqrt y) ^ 2) ^ 2 := by ring
    rw [this, Real.sq_sqrt hy0]
  have hset : {p : (Fin (2 * q) → ℤ) × ℤ |
      (∑ i, ((p.1 i : ℤ) : ℝ) ^ 2) ^ 2 + ((p.2 : ℤ) : ℝ) ^ 2 ≤ (Real.sqrt y) ^ 4} =
      (((B2M q M).filter fun p => rad p ≤ y) : Set ((Fin (2 * q) → ℤ) × ℤ)) := by
    ext ⟨z, w⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, B2M, Finset.mem_product,
      Fintype.mem_piFinset, Finset.mem_Icc]
    rw [← normSq_cast_real z, hsqrt4, rad_le_iff (z, w) hy0]
    constructor
    · intro h
      have h2M : (normSq z : ℝ) ^ 2 + (w : ℝ) ^ 2 ≤ (2 * (M : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg y]
      have hnsq_le : (normSq z : ℝ) ≤ 2 * (M : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (normSq z)]
      have hnsq_nat : normSq z ≤ 2 * M := by exact_mod_cast hnsq_le
      have hw_le : |(w : ℝ)| ≤ 2 * (M : ℝ) := by
        have hsq : |(w : ℝ)| ^ 2 ≤ (2 * (M : ℝ)) ^ 2 := by
          rw [sq_abs]; nlinarith
        nlinarith [abs_nonneg (w : ℝ)]
      rw [abs_le] at hw_le
      have hlo : -(2 * M : ℤ) ≤ w := by exact_mod_cast hw_le.1
      have hhi : w ≤ (2 * M : ℤ) := by exact_mod_cast hw_le.2
      refine ⟨⟨⟨fun i => ?_, ⟨hlo, hhi⟩⟩, h2M⟩, h⟩
      have h1 : (z i).natAbs ≤ (z i).natAbs ^ 2 := Nat.le_self_pow (by omega) _
      have h2 : (z i).natAbs ≤ 2 * M := h1.trans ((natAbs_sq_le_normSq z i).trans hnsq_nat)
      omega
    · exact And.right
  rw [latticeCount, hset, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  rfl

private lemma card_B2M_le (q M : ℕ) (hM : 1 ≤ M) :
    (B2M q M).card ≤ (4 * M + 1) * (9 ^ q * (2 * M) ^ q) := by
  have hmaps : ∀ p ∈ B2M q M, normSq p.1 ∈ Finset.range (2 * M + 1) := by
    intro ⟨z, w⟩ hp
    have h2M := (Finset.mem_filter.mp hp).2
    have hnsq_le : (normSq z : ℝ) ≤ 2 * (M : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (normSq z)]
    have hnsq_nat : normSq z ≤ 2 * M := by exact_mod_cast hnsq_le
    exact Finset.mem_range.mpr (by dsimp only; omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ n ∈ Finset.range (2 * M + 1),
      ((B2M q M).filter fun p => normSq p.1 = n).card ≤ (4 * M + 1) * r2q q n := by
    intro n hn
    have hn2M : n ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hnSq : n ≤ (2 * M) ^ 2 := by nlinarith
    rw [r2q_eq_filter_card q n (2 * M) hnSq]
    let boxZ : Finset (Fin (2 * q) → ℤ) :=
      Fintype.piFinset fun _ : Fin (2 * q) => Finset.Icc (-(2 * M : ℤ)) (2 * M : ℤ)
    let boxW : Finset ℤ := Finset.Icc (-(2 * M : ℤ)) (2 * M : ℤ)
    have hsub : ((B2M q M).filter fun p => normSq p.1 = n) ⊆
        (boxZ.filter fun z => normSq z = n) ×ˢ boxW := by
      intro ⟨z, w⟩ hp
      simp only [Finset.mem_filter, B2M, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.1.2⟩
    calc ((B2M q M).filter fun p => normSq p.1 = n).card
        ≤ ((boxZ.filter fun z => normSq z = n) ×ˢ boxW).card := Finset.card_le_card hsub
      _ = (boxZ.filter fun z => normSq z = n).card * boxW.card := Finset.card_product _ _
      _ = (4 * M + 1) * (boxZ.filter fun z => normSq z = n).card := by
          rw [mul_comm]
          congr 1
          simp [boxW, Int.card_Icc]
          omega
  calc ∑ n ∈ Finset.range (2 * M + 1), ((B2M q M).filter fun p => normSq p.1 = n).card
      ≤ ∑ n ∈ Finset.range (2 * M + 1), (4 * M + 1) * r2q q n := Finset.sum_le_sum hfiber
    _ = (4 * M + 1) * ∑ n ∈ Finset.range (2 * M + 1), r2q q n := by rw [Finset.mul_sum]
    _ ≤ (4 * M + 1) * (9 ^ q * (2 * M) ^ q) :=
        Nat.mul_le_mul_left _ (sum_r2q_le q (2 * M) (by omega))

/-! ### Section 4: Elementary Fresnel integral bounds -/

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hgderiv : ∀ t : ℝ, HasDerivAt g (t - Real.sin t) t := fun t => by
    have h1 := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
      have hd := ((hasDerivAt_pow 2 t).div_const 2).const_sub 1
      refine hd.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous fun t => (hgderiv t).differentiableAt).continuousOn
    · exact fun t _ => (hgderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hgderiv t).deriv]
      linarith [Real.sin_le ht.le]
  have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, Real.cos_zero, sq, zero_mul, zero_div, sub_zero, sub_self] at h0
  linarith

private lemma fresnel_integrable (L : ℝ) (hL : 0 ≤ L) :
    IntervalIntegrable (fun s : ℝ => cexp2pi s / (Real.sqrt s : ℂ)) volume 0 L := by
  have hrpow : IntervalIntegrable (fun s : ℝ => s ^ (-1 / 2 : ℝ)) volume 0 L :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
  have hmeas : AEStronglyMeasurable (fun s : ℝ => cexp2pi s / (Real.sqrt s : ℂ))
      (volume.restrict (Set.uIoc 0 L)) := by
    have h1 : Measurable (fun s : ℝ => cexp2pi s / (Real.sqrt s : ℂ)) :=
      continuous_cexp2pi.measurable.div (Complex.continuous_ofReal.comp Real.continuous_sqrt).measurable
    exact h1.aestronglyMeasurable
  refine hrpow.mono_fun' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [Set.uIoc_of_le hL] at hs
  rw [norm_div, norm_cexp2pi, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hs.1.le]
  have hneg : -(1 / 2 : ℝ) = -1 / 2 := by ring
  rw [hneg]

private lemma fresnel_cos_integrable (L : ℝ) (hL : 0 ≤ L) :
    IntervalIntegrable (fun s : ℝ => Real.cos (2 * Real.pi * s) / Real.sqrt s) volume 0 L := by
  have hrpow : IntervalIntegrable (fun s : ℝ => s ^ (-1 / 2 : ℝ)) volume 0 L :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
  have hmeas : Measurable (fun s : ℝ => Real.cos (2 * Real.pi * s) / Real.sqrt s) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.div
      Real.continuous_sqrt.measurable
  refine hrpow.mono_fun' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [Set.uIoc_of_le hL] at hs
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg s),
    Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hs.1.le]
  have hcos : |Real.cos (2 * Real.pi * s)| ≤ 1 := Real.abs_cos_le_one _
  have hrp : 0 ≤ s ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hs.1.le _
  have hneg : -(1 / 2 : ℝ) = -1 / 2 := by ring
  rw [hneg]
  nlinarith

private lemma re_fresnel_eq_cos (L : ℝ) (hL : 0 ≤ L) :
    (∫ s in (0 : ℝ)..L, cexp2pi s / (Real.sqrt s : ℂ)).re =
      ∫ s in (0 : ℝ)..L, Real.cos (2 * Real.pi * s) / Real.sqrt s := by
  have hint := fresnel_integrable L hL
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  simpa [Complex.reCLM_apply, Complex.div_ofReal_re, cexp2pi_re] using hre.symm

private lemma integral_inv_sqrt (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ s in a..b, (Real.sqrt s)⁻¹) = 2 * Real.sqrt b - 2 * Real.sqrt a := by
  have heq : Set.EqOn (fun s : ℝ => (Real.sqrt s)⁻¹) (fun s : ℝ => s ^ (-1 / 2 : ℝ)) (Set.uIcc a b) := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hs0 : 0 ≤ s := le_trans ha hs.1
    dsimp only
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs0]
    congr 1; ring
  rw [intervalIntegral.integral_congr heq]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h1, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  ring


private lemma fresnel_cos_part1 :
    (3 / 4 : ℝ) ≤ ∫ s in (0 : ℝ)..(1 / 4 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s := by
  have hint_l : IntervalIntegrable (fun s : ℝ => s ^ (-1 / 2 : ℝ) - 2 * Real.pi ^ 2 * s ^ (3 / 2 : ℝ))
      volume 0 (1 / 4) := by
    refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).sub ?_
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hle : (∫ s in (0 : ℝ)..(1 / 4 : ℝ), (s ^ (-1 / 2 : ℝ) - 2 * Real.pi ^ 2 * s ^ (3 / 2 : ℝ))) ≤
      ∫ s in (0 : ℝ)..(1 / 4 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_l
      (fresnel_cos_integrable (1 / 4) (by norm_num)) fun s hs => ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · simp [Real.zero_rpow (by norm_num : (-1 / 2 : ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    have hcos := one_sub_sq_div_two_le_cos (x := 2 * Real.pi * s) (by positivity)
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hspos
    have hdiv : (1 - (2 * Real.pi * s) ^ 2 / 2) / Real.sqrt s ≤
        Real.cos (2 * Real.pi * s) / Real.sqrt s :=
      div_le_div_of_nonneg_right hcos hsq_pos.le
    refine le_trans ?_ hdiv
    have h1 : (1 : ℝ) / Real.sqrt s = s ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hspos.le]
      congr 1; ring
    have h2 : s ^ 2 / Real.sqrt s = s ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast s 2, ← Real.rpow_sub hspos]
      congr 1; norm_num
    have halg : (1 - (2 * Real.pi * s) ^ 2 / 2) / Real.sqrt s =
        1 / Real.sqrt s - 2 * Real.pi ^ 2 * (s ^ 2 / Real.sqrt s) := by ring
    rw [halg, h1, h2]
  have hval : (∫ s in (0 : ℝ)..(1 / 4 : ℝ), (s ^ (-1 / 2 : ℝ) - 2 * Real.pi ^ 2 * s ^ (3 / 2 : ℝ))) =
      1 - Real.pi ^ 2 / 40 := by
    rw [intervalIntegral.integral_sub
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _),
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)),
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 3 / 2))]
    have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    have h2 : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
    rw [h1, h2, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    have hq1 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hq5 : (1 / 4 : ℝ) ^ (5 / 2 : ℝ) = 1 / 32 := by
      have : (5 / 2 : ℝ) = (5 : ℕ) * (1 / 2 : ℝ) := by norm_num
      rw [this, mul_comm, Real.rpow_mul (by norm_num), hq1, Real.rpow_natCast]
      norm_num
    rw [hq1, hq5]
    ring
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
  linarith

private lemma fresnel_cos_part2 :
    -(7 / 12 : ℝ) ≤ ∫ s in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s := by
  have hint_full : IntervalIntegrable (fun s : ℝ => Real.cos (2 * Real.pi * s) / Real.sqrt s)
      volume (1 / 4) (3 / 4) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    refine (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
      Real.continuous_sqrt.continuousOn ?_
    intro s hs
    exact (Real.sqrt_pos.mpr (by linarith [hs.1])).ne'
  have hsplit : (∫ s in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s) =
      (∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s) +
      (∫ s in (1 / 2 : ℝ)..(3 / 4 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hint_full.mono_set (Set.uIcc_subset_uIcc (by simp) (by norm_num)))
      (hint_full.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by simp)))
  have hcos_nonpos : ∀ s : ℝ, 1 / 4 ≤ s → s ≤ 3 / 4 → Real.cos (2 * Real.pi * s) ≤ 0 := by
    intro s hs1 hs2
    have h1 : Real.pi / 2 ≤ 2 * Real.pi * s := by nlinarith [Real.pi_pos]
    have h2 : 2 * Real.pi * s ≤ 3 * Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsub : Real.cos (2 * Real.pi * s) = -Real.cos (2 * Real.pi * s - Real.pi) := by
      have := Real.cos_sub_pi (2 * Real.pi * s)
      linarith
    rw [hsub]
    have hc := Real.cos_nonneg_of_mem_Icc (x := 2 * Real.pi * s - Real.pi)
      ⟨by linarith, by linarith⟩
    linarith
  have hprim : ∀ a b : ℝ, (∫ s in a..b, Real.cos (2 * Real.pi * s)) =
      (Real.sin (2 * Real.pi * b) - Real.sin (2 * Real.pi * a)) / (2 * Real.pi) := by
    intro a b
    have hd : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * s)) s := fun s _ => by
      have h0 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi)
      have h1 := (Real.hasDerivAt_sin (2 * Real.pi * s)).comp s h0
      have h2 := h1.div_const (2 * Real.pi)
      refine h2.congr_deriv ?_
      have hne : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
    ring
  have hsub1 : -(1 / Real.pi) ≤
      ∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s := by
    have hle : (∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ), 2 * Real.cos (2 * Real.pi * s)) ≤
        ∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        (hint_full.mono_set (Set.uIcc_subset_uIcc (by simp) (by norm_num))) ?_
      intro s hs
      have hsq : 1 / 2 ≤ Real.sqrt s := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hs.1
      have hinv : (Real.sqrt s)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hc := hcos_nonpos s hs.1 (by linarith [hs.2])
      rw [div_eq_mul_inv]
      nlinarith
    rw [intervalIntegral.integral_const_mul, hprim] at hle
    have hs1 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    have hs2 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [hs1, hs2, Real.sin_pi, Real.sin_pi_div_two] at hle
    have hcalc : 2 * ((0 - 1) / (2 * Real.pi)) = -(1 / Real.pi) := by ring
    linarith
  have hsub2 : -(3 / (4 * Real.pi)) ≤
      ∫ s in (1 / 2 : ℝ)..(3 / 4 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s := by
    have hle : (∫ s in (1 / 2 : ℝ)..(3 / 4 : ℝ), (3 / 2 : ℝ) * Real.cos (2 * Real.pi * s)) ≤
        ∫ s in (1 / 2 : ℝ)..(3 / 4 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        (hint_full.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by simp))) ?_
      intro s hs
      have hsq : 2 / 3 ≤ Real.sqrt s := by
        rw [show (2 / 3 : ℝ) = Real.sqrt (4 / 9) by
          rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [hs.1])
      have hinv : (Real.sqrt s)⁻¹ ≤ 3 / 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
      have hc := hcos_nonpos s (by linarith [hs.1]) hs.2
      calc (3 / 2 : ℝ) * Real.cos (2 * Real.pi * s)
          ≤ (Real.sqrt s)⁻¹ * Real.cos (2 * Real.pi * s) := mul_le_mul_of_nonpos_right hinv hc
        _ = Real.cos (2 * Real.pi * s) / Real.sqrt s := by ring
    rw [intervalIntegral.integral_const_mul, hprim] at hle
    have hs1 : 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi := by ring
    have hs2 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [hs1, hs2, Real.sin_add_pi, Real.sin_pi_div_two, Real.sin_pi] at hle
    have hcalc : (3 / 2 : ℝ) * ((-1 - 0) / (2 * Real.pi)) = -(3 / (4 * Real.pi)) := by ring
    rw [hcalc] at hle
    exact hle
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hfrac : 7 / (4 * Real.pi) ≤ 7 / 12 := by
    gcongr; linarith
  rw [hsplit]
  have : -(1 / Real.pi) + -(3 / (4 * Real.pi)) = -(7 / (4 * Real.pi)) := by ring
  linarith

private lemma fresnel_cos_period_nonneg (k : ℕ) :
    0 ≤ ∫ s in (3 / 4 + (k : ℝ))..(3 / 4 + (k : ℝ) + 1),
      Real.cos (2 * Real.pi * s) / Real.sqrt s := by
  set a : ℝ := 3 / 4 + (k : ℝ)
  have ha : 0 < a := by positivity
  have hint : ∀ x y : ℝ, a ≤ x → x ≤ y →
      IntervalIntegrable (fun s : ℝ => Real.cos (2 * Real.pi * s) / Real.sqrt s) volume x y := by
    intro x y hx hxy
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    refine (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
      Real.continuous_sqrt.continuousOn ?_
    intro s hs
    exact (Real.sqrt_pos.mpr (by linarith [hs.1])).ne'
  have hsplit : (∫ s in a..(a + 1), Real.cos (2 * Real.pi * s) / Real.sqrt s) =
      (∫ s in a..(a + 1 / 2), Real.cos (2 * Real.pi * s) / Real.sqrt s) +
      (∫ s in (a + 1 / 2)..(a + 1), Real.cos (2 * Real.pi * s) / Real.sqrt s) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hint a (a + 1 / 2) le_rfl (by linarith))
      (hint (a + 1 / 2) (a + 1) (by linarith) (by linarith))
  have hshift : (∫ s in (a + 1 / 2)..(a + 1), Real.cos (2 * Real.pi * s) / Real.sqrt s) =
      ∫ s in a..(a + 1 / 2), -(Real.cos (2 * Real.pi * s) / Real.sqrt (s + 1 / 2)) := by
    have h1 := intervalIntegral.integral_comp_add_right
      (f := fun s : ℝ => Real.cos (2 * Real.pi * s) / Real.sqrt s) (a := a) (b := a + 1 / 2) (1 / 2)
    have h2 : a + 1 / 2 + 1 / 2 = a + 1 := by ring
    rw [h2] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hc : Real.cos (2 * Real.pi * (s + 1 / 2)) = -Real.cos (2 * Real.pi * s) := by
      have : 2 * Real.pi * (s + 1 / 2) = 2 * Real.pi * s + Real.pi := by ring
      rw [this, Real.cos_add_pi]
    rw [hc, neg_div]
  rw [hsplit, hshift, ← intervalIntegral.integral_add
    (hint a (a + 1 / 2) le_rfl (by linarith))]
  swap
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    refine ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
      (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn ?_).neg
    intro s hs
    exact (Real.sqrt_pos.mpr (by dsimp; linarith [hs.1])).ne'
  refine intervalIntegral.integral_nonneg (by linarith) fun s hs => ?_
  have hcos : 0 ≤ Real.cos (2 * Real.pi * s) := by
    have hper : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * (s - (k : ℝ) - 1)) := by
      have : 2 * Real.pi * s = 2 * Real.pi * (s - (k : ℝ) - 1) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [this, Real.cos_add_nat_mul_two_pi]
    rw [hper]
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have : -1 / 4 ≤ s - (k : ℝ) - 1 := by dsimp [a] at hs; linarith [hs.1]
      nlinarith [Real.pi_pos]
    · have : s - (k : ℝ) - 1 ≤ 1 / 4 := by dsimp [a] at hs; linarith [hs.2]
      nlinarith [Real.pi_pos]
  have hsq : Real.sqrt s ≤ Real.sqrt (s + 1 / 2) := Real.sqrt_le_sqrt (by linarith)
  have hsp : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith [hs.1])
  have hdiv : Real.cos (2 * Real.pi * s) / Real.sqrt (s + 1 / 2) ≤
      Real.cos (2 * Real.pi * s) / Real.sqrt s :=
    div_le_div_of_nonneg_left hcos hsp hsq
  linarith

private lemma fresnel_cos_ge (L : ℝ) (hL : 3 / 4 ≤ L) :
    (1 / 6 : ℝ) ≤ ∫ s in (0 : ℝ)..L, Real.cos (2 * Real.pi * s) / Real.sqrt s := by
  have hint_pos : ∀ a b : ℝ, 3 / 4 ≤ a → a ≤ b →
      IntervalIntegrable (fun s : ℝ => Real.cos (2 * Real.pi * s) / Real.sqrt s) volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    refine (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
      Real.continuous_sqrt.continuousOn ?_
    intro s hs
    exact (Real.sqrt_pos.mpr (by linarith [hs.1])).ne'
  have h034 : (1 / 6 : ℝ) ≤ ∫ s in (0 : ℝ)..(3 / 4 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s := by
    have hsplit : (∫ s in (0 : ℝ)..(3 / 4 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s) =
        (∫ s in (0 : ℝ)..(1 / 4 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s) +
        (∫ s in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s) := by
      symm
      exact intervalIntegral.integral_add_adjacent_intervals
        (fresnel_cos_integrable (1 / 4) (by norm_num))
        ((fresnel_cos_integrable (3 / 4) (by norm_num)).mono_set
          (Set.uIcc_subset_uIcc (by norm_num) (by simp)))
    rw [hsplit]
    linarith [fresnel_cos_part1, fresnel_cos_part2]
  have htail : 0 ≤ ∫ s in (3 / 4 : ℝ)..L, Real.cos (2 * Real.pi * s) / Real.sqrt s := by
    set k : ℕ := Nat.floor (L - 3 / 4)
    have hk_le : 3 / 4 + (k : ℝ) ≤ L := by
      have := Nat.floor_le (by linarith : 0 ≤ L - 3 / 4)
      linarith
    have hk_lt : L < 3 / 4 + (k : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (L - 3 / 4)
      linarith
    have hfull : ∀ m : ℕ, 0 ≤ ∫ s in (3 / 4 : ℝ)..(3 / 4 + (m : ℝ)),
        Real.cos (2 * Real.pi * s) / Real.sqrt s := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hsp : (∫ s in (3 / 4 : ℝ)..(3 / 4 + ((m + 1 : ℕ) : ℝ)),
            Real.cos (2 * Real.pi * s) / Real.sqrt s) =
          (∫ s in (3 / 4 : ℝ)..(3 / 4 + (m : ℝ)),
            Real.cos (2 * Real.pi * s) / Real.sqrt s) +
          (∫ s in (3 / 4 + (m : ℝ))..(3 / 4 + (m : ℝ) + 1),
            Real.cos (2 * Real.pi * s) / Real.sqrt s) := by
          have heq : 3 / 4 + ((m + 1 : ℕ) : ℝ) = 3 / 4 + (m : ℝ) + 1 := by push_cast; ring
          rw [heq]
          symm
          exact intervalIntegral.integral_add_adjacent_intervals
            (hint_pos (3 / 4) (3 / 4 + m) le_rfl (le_add_of_nonneg_right (Nat.cast_nonneg m)))
            (hint_pos (3 / 4 + m) (3 / 4 + m + 1) (le_add_of_nonneg_right (Nat.cast_nonneg m)) (by linarith))
        rw [hsp]
        exact add_nonneg ih (fresnel_cos_period_nonneg m)
    have hrem : 0 ≤ ∫ s in (3 / 4 + (k : ℝ))..L, Real.cos (2 * Real.pi * s) / Real.sqrt s := by
      by_cases hhalf : L ≤ 3 / 4 + (k : ℝ) + 1 / 2
      · refine intervalIntegral.integral_nonneg hk_le fun s hs => ?_
        refine div_nonneg ?_ (Real.sqrt_nonneg s)
        have hper : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * (s - (k : ℝ) - 1)) := by
          have : 2 * Real.pi * s = 2 * Real.pi * (s - (k : ℝ) - 1) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
            push_cast; ring
          rw [this, Real.cos_add_nat_mul_two_pi]
        rw [hper]
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
        · have : -1 / 4 ≤ s - (k : ℝ) - 1 := by linarith [hs.1]
          nlinarith [Real.pi_pos]
        · have : s - (k : ℝ) - 1 ≤ 1 / 4 := by linarith [hs.2]
          nlinarith [Real.pi_pos]
      · push Not at hhalf
        have hper_full := fresnel_cos_period_nonneg k
        have hsp : (∫ s in (3 / 4 + (k : ℝ))..(3 / 4 + (k : ℝ) + 1),
            Real.cos (2 * Real.pi * s) / Real.sqrt s) =
          (∫ s in (3 / 4 + (k : ℝ))..L, Real.cos (2 * Real.pi * s) / Real.sqrt s) +
          (∫ s in L..(3 / 4 + (k : ℝ) + 1), Real.cos (2 * Real.pi * s) / Real.sqrt s) := by
          symm
          exact intervalIntegral.integral_add_adjacent_intervals
            (hint_pos (3 / 4 + k) L (le_add_of_nonneg_right (Nat.cast_nonneg k)) hk_le)
            (hint_pos L (3 / 4 + k + 1) (by linarith) hk_lt.le)
        have hneg_tail : (∫ s in L..(3 / 4 + (k : ℝ) + 1),
            Real.cos (2 * Real.pi * s) / Real.sqrt s) ≤ 0 := by
          have hnonneg : 0 ≤ ∫ s in L..(3 / 4 + (k : ℝ) + 1),
              -(Real.cos (2 * Real.pi * s) / Real.sqrt s) := by
            refine intervalIntegral.integral_nonneg hk_lt.le fun s hs => ?_
            have hc : Real.cos (2 * Real.pi * s) ≤ 0 := by
              have hper : Real.cos (2 * Real.pi * s) = -Real.cos (2 * Real.pi * (s - (k : ℝ) - 3 / 2)) := by
                have : 2 * Real.pi * s = 2 * Real.pi * (s - (k : ℝ) - 3 / 2) +
                    Real.pi + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
                rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
              rw [hper]
              have hnn : 0 ≤ Real.cos (2 * Real.pi * (s - (k : ℝ) - 3 / 2)) := by
                refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
                · have : -1 / 4 ≤ s - (k : ℝ) - 3 / 2 := by linarith [hs.1]
                  nlinarith [Real.pi_pos]
                · have : s - (k : ℝ) - 3 / 2 ≤ 1 / 4 := by linarith [hs.2]
                  nlinarith [Real.pi_pos]
              linarith
            have hd : Real.cos (2 * Real.pi * s) / Real.sqrt s ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg hc (Real.sqrt_nonneg s)
            linarith
          rw [intervalIntegral.integral_neg] at hnonneg
          linarith
        linarith
    have hsp2 : (∫ s in (3 / 4 : ℝ)..L, Real.cos (2 * Real.pi * s) / Real.sqrt s) =
        (∫ s in (3 / 4 : ℝ)..(3 / 4 + (k : ℝ)), Real.cos (2 * Real.pi * s) / Real.sqrt s) +
        (∫ s in (3 / 4 + (k : ℝ))..L, Real.cos (2 * Real.pi * s) / Real.sqrt s) := by
      symm
      exact intervalIntegral.integral_add_adjacent_intervals
        (hint_pos (3 / 4) (3 / 4 + k) le_rfl (le_add_of_nonneg_right (Nat.cast_nonneg k)))
        (hint_pos (3 / 4 + k) L (le_add_of_nonneg_right (Nat.cast_nonneg k)) hk_le)
    rw [hsp2]
    exact add_nonneg (hfull k) hrem
  have hsp3 : (∫ s in (0 : ℝ)..L, Real.cos (2 * Real.pi * s) / Real.sqrt s) =
      (∫ s in (0 : ℝ)..(3 / 4 : ℝ), Real.cos (2 * Real.pi * s) / Real.sqrt s) +
      (∫ s in (3 / 4 : ℝ)..L, Real.cos (2 * Real.pi * s) / Real.sqrt s) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (fresnel_cos_integrable (3 / 4) (by norm_num))
      (hint_pos (3 / 4) L le_rfl hL)
  rw [hsp3]
  linarith

/-! ### Section 5: Phase IBP and 1D Poisson summation for `Fn` -/

private noncomputable def rfun (n : ℕ) (w : ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) ^ 2 + w ^ 2)

private lemma rfun_pos {n : ℕ} (hn : 1 ≤ n) (w : ℝ) : 0 < rfun n w := by
  apply Real.sqrt_pos.mpr
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [sq_nonneg w]

private lemma rfun_sq (n : ℕ) (w : ℝ) : rfun n w ^ 2 = (n : ℝ) ^ 2 + w ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma abs_le_rfun (n : ℕ) (w : ℝ) : |w| ≤ rfun n w := by
  have hnn : 0 ≤ rfun n w := Real.sqrt_nonneg _
  have hsq : |w| ^ 2 ≤ rfun n w ^ 2 := by
    rw [sq_abs, rfun_sq]; nlinarith
  nlinarith [abs_nonneg w]

private lemma nat_le_rfun (n : ℕ) (w : ℝ) : (n : ℝ) ≤ rfun n w := by
  have hnn : 0 ≤ rfun n w := Real.sqrt_nonneg _
  have hsq : (n : ℝ) ^ 2 ≤ rfun n w ^ 2 := by
    rw [rfun_sq]; nlinarith [sq_nonneg w]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma hasDerivAt_rfun {n : ℕ} (hn : 1 ≤ n) (w : ℝ) :
    HasDerivAt (rfun n) (w / rfun n w) w := by
  have hpos : (n : ℝ) ^ 2 + w ^ 2 ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [sq_nonneg w]
  have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) ^ 2 + t ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).const_add ((n : ℝ) ^ 2)
  have h2 := (Real.hasDerivAt_sqrt hpos).comp w h1
  have hfun : (Real.sqrt ∘ fun t : ℝ => (n : ℝ) ^ 2 + t ^ 2) = rfun n := rfl
  rw [hfun] at h2
  refine h2.congr_deriv ?_
  have hrne : Real.sqrt ((n : ℝ) ^ 2 + w ^ 2) ≠ 0 := (rfun_pos hn w).ne'
  dsimp only [rfun]
  field_simp [hrne]

private lemma hasDerivAt_rfun_deriv {n : ℕ} (hn : 1 ≤ n) (w : ℝ) :
    HasDerivAt (fun t : ℝ => t / rfun n t) ((n : ℝ) ^ 2 / rfun n w ^ 3) w := by
  have hrne : rfun n w ≠ 0 := (rfun_pos hn w).ne'
  have h := (hasDerivAt_id' w).div (hasDerivAt_rfun hn w) hrne
  refine h.congr_deriv ?_
  have hsq := rfun_sq n w
  field_simp [hrne]
  nlinarith

private lemma hasDerivAt_rfun_deriv2 {n : ℕ} (hn : 1 ≤ n) (w : ℝ) :
    HasDerivAt (fun t : ℝ => (n : ℝ) ^ 2 / rfun n t ^ 3)
      (-(3 * (n : ℝ) ^ 2 * w) / rfun n w ^ 5) w := by
  have hrne : rfun n w ≠ 0 := (rfun_pos hn w).ne'
  have hpow : HasDerivAt (fun t : ℝ => rfun n t ^ 3) (3 * rfun n w ^ 2 * (w / rfun n w)) w := by
    refine ((hasDerivAt_rfun hn w).pow 3).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub]
  have h := (hasDerivAt_const w ((n : ℝ) ^ 2)).div hpow (pow_ne_zero 3 hrne)
  refine h.congr_deriv ?_
  field_simp [hrne]
  ring

private noncomputable def Fn (Q : Polynomial ℝ) (M : ℝ) (n : ℕ) (w : ℝ) : ℂ :=
  (cut Q (rfun n w / M) : ℂ) * cexp2pi (rfun n w)

private lemma Fn_eq_zero_of_abs_ge {Q : Polynomial ℝ} {M : ℝ} (hM : 0 < M)
    (h2 : Q.eval 2 = 0) (n : ℕ) {w : ℝ} (hw : 2 * M ≤ |w|) : Fn Q M n w = 0 := by
  have hr : 2 * M ≤ rfun n w := hw.trans (abs_le_rfun n w)
  have hdiv : 2 ≤ rfun n w / M := (le_div_iff₀ hM).mpr hr
  have hcut : cut Q (rfun n w / M) = 0 := by
    rcases eq_or_lt_of_le hdiv with heq | hlt
    · rw [← heq, cut_of_mem (by norm_num) le_rfl, h2]
    · exact cut_of_gt_two hlt
  simp [Fn, hcut]

private lemma fourier_Fn_eq_intervalIntegral (Q : Polynomial ℝ) {M : ℝ} (hM : 0 < M)
    (h2 : Q.eval 2 = 0) (n : ℕ) (ξ : ℝ) :
    𝓕 (Fn Q M n) ξ =
      ∫ w in (-(2 * M))..(2 * M), (cut Q (rfun n w / M) : ℂ) * cexp2pi (rfun n w - ξ * w) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsupp : ∀ w : ℝ, w ∉ Set.Ioc (-(2 * M)) (2 * M) →
      Complex.exp ((↑(-2 * Real.pi * w * ξ) : ℂ) * Complex.I) • Fn Q M n w = 0 := by
    intro w hw
    have habs : 2 * M ≤ |w| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hw
      rcases hw with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    rw [Fn_eq_zero_of_abs_ge hM h2 n habs, smul_zero]
  have h1 : (∫ w : ℝ, Complex.exp ((↑(-2 * Real.pi * w * ξ) : ℂ) * Complex.I) • Fn Q M n w) =
      ∫ w in Set.Ioc (-(2 * M)) (2 * M),
        Complex.exp ((↑(-2 * Real.pi * w * ξ) : ℂ) * Complex.I) • Fn Q M n w := by
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp
  rw [h1, ← intervalIntegral.integral_of_le (by linarith)]
  refine intervalIntegral.integral_congr fun w _ => ?_
  simp only [smul_eq_mul, Fn, cexp2pi]
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma fourier_Fn_phase_ibp2 (Q : Polynomial ℝ)
    (hQ1 : (Polynomial.X - Polynomial.C 1) ^ 3 ∣ Q)
    (hQ2 : (Polynomial.X - Polynomial.C 2) ^ 3 ∣ Q)
    {M : ℝ} (hM : 1 ≤ M) {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : 1 ≤ |ξ|) :
    let r := rfun n
    let a := fun w => cut Q (r w / M)
    let a' := fun w => cut (Polynomial.derivative Q) (r w / M) * (w / (M * r w))
    let a'' := fun w =>
      cut (Polynomial.derivative (Polynomial.derivative Q)) (r w / M) * (w / (M * r w)) ^ 2 +
      cut (Polynomial.derivative Q) (r w / M) * ((n : ℝ) ^ 2 / (M * r w ^ 3))
    let tp := fun w => w / r w - ξ
    let tpp := fun w => (n : ℝ) ^ 2 / r w ^ 3
    let tppp := fun w => -(3 * (n : ℝ) ^ 2 * w) / r w ^ 5
    let d' : ℝ → ℝ := fun w =>
      a'' w / tp w ^ 2 - 3 * a' w * tpp w / tp w ^ 3 -
      a w * tppp w / tp w ^ 3 + 3 * a w * tpp w ^ 2 / tp w ^ 4
    𝓕 (Fn Q M n) ξ =
      (1 / (2 * Real.pi * Complex.I) ^ 2) *
        ∫ w in (-(2 * M))..(2 * M), (d' w : ℂ) * cexp2pi (r w - ξ * w) := by
  intro r a a' a'' tp tpp tppp d'
  have hMpos : 0 < M := by linarith
  have hQ1_2 : (Polynomial.X - Polynomial.C 1) ^ 2 ∣ Q :=
    dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ 3)) hQ1
  have hQ2_2 : (Polynomial.X - Polynomial.C 2) ^ 2 ∣ Q :=
    dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ 3)) hQ2
  have hQ'1_2 : (Polynomial.X - Polynomial.C 1) ^ 2 ∣ Polynomial.derivative Q :=
    dvd_X_sub_C_pow_derivative hQ1
  have hQ'2_2 : (Polynomial.X - Polynomial.C 2) ^ 2 ∣ Polynomial.derivative Q :=
    dvd_X_sub_C_pow_derivative hQ2
  have hQ''1_1 : (Polynomial.X - Polynomial.C 1) ^ 1 ∣ Polynomial.derivative (Polynomial.derivative Q) :=
    dvd_X_sub_C_pow_derivative hQ'1_2
  have hQ''2_1 : (Polynomial.X - Polynomial.C 2) ^ 1 ∣ Polynomial.derivative (Polynomial.derivative Q) :=
    dvd_X_sub_C_pow_derivative hQ'2_2
  have hQ2_0 : Q.eval 2 = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ2
  rw [fourier_Fn_eq_intervalIntegral Q hMpos hQ2_0 n ξ]
  have htp_ne : ∀ w : ℝ, tp w ≠ 0 := by
    intro w
    have hrp : 0 < r w := rfun_pos hn w
    have hlt : |w| < r w := by
      have hsq : |w| ^ 2 < r w ^ 2 := by
        rw [sq_abs, rfun_sq]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      nlinarith [abs_nonneg w, hrp]
    have hdiv_lt : |w / r w| < 1 := by
      rw [abs_div, abs_of_pos hrp, div_lt_one hrp]; exact hlt
    intro hzero
    have heq : w / r w = ξ := sub_eq_zero.mp hzero
    rw [heq] at hdiv_lt
    linarith
  have ha_deriv : ∀ w : ℝ, HasDerivAt a (a' w) w := fun w => by
    have h1 : HasDerivAt (fun t : ℝ => r t / M) (w / (M * r w)) w :=
      ((hasDerivAt_rfun hn w).div_const M).congr_deriv (by dsimp only [r]; ring)
    exact (cut_hasDerivAt hQ1_2 hQ2_2 (r w / M)).comp w h1
  have ha'_deriv : ∀ w : ℝ, HasDerivAt a' (a'' w) w := fun w => by
    have h1 : HasDerivAt (fun t : ℝ => r t / M) (w / (M * r w)) w :=
      ((hasDerivAt_rfun hn w).div_const M).congr_deriv (by dsimp only [r]; ring)
    have hc1 := (cut_hasDerivAt hQ'1_2 hQ'2_2 (r w / M)).comp w h1
    have h2 : HasDerivAt (fun t : ℝ => t / (M * r t)) ((n : ℝ) ^ 2 / (M * r w ^ 3)) w := by
      have hd := (hasDerivAt_rfun_deriv hn w).div_const M
      have hfun : (fun t : ℝ => t / rfun n t / M) = (fun t : ℝ => t / (M * r t)) := by
        ext t; dsimp only [r]; ring
      rw [hfun] at hd
      exact hd.congr_deriv (by dsimp only [r]; ring)
    exact (hc1.mul h2).congr_deriv (by dsimp only [a'', r, Function.comp_apply]; ring)
  have htp_deriv : ∀ w : ℝ, HasDerivAt tp (tpp w) w := fun w => by
    simpa [tp, tpp] using (hasDerivAt_rfun_deriv hn w).sub_const ξ
  have htpp_deriv : ∀ w : ℝ, HasDerivAt tpp (tppp w) w := fun w =>
    hasDerivAt_rfun_deriv2 hn w
  have hexp_deriv : ∀ w : ℝ, HasDerivAt (fun t => cexp2pi (r t - ξ * t) / (2 * Real.pi * Complex.I))
      ((tp w : ℂ) * cexp2pi (r w - ξ * w)) w := fun w => by
    have hph : HasDerivAt (fun t : ℝ => r t - ξ * t) (tp w) w :=
      ((hasDerivAt_rfun hn w).sub ((hasDerivAt_id' w).const_mul ξ)).congr_deriv (by dsimp only [tp, r]; ring)
    have hce := (hasDerivAt_cexp2pi_comp hph).div_const (2 * Real.pi * Complex.I)
    refine hce.congr_deriv ?_
    have hne := two_pi_I_ne_zero
    field_simp [hne]
  -- Continuity of all pieces
  have hcont_r : Continuous r := Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  have hcont_tp : Continuous tp :=
    (continuous_id.div hcont_r fun w => (rfun_pos hn w).ne').sub continuous_const
  have hcont_tpp : Continuous tpp :=
    continuous_const.div (hcont_r.pow 3) fun w => pow_ne_zero 3 (rfun_pos hn w).ne'
  have hcont_tppp : Continuous tppp :=
    (continuous_const.mul continuous_id).neg.div (hcont_r.pow 5) fun w => pow_ne_zero 5 (rfun_pos hn w).ne'
  have hcont_a : Continuous a :=
    (cut_continuous (eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ1) hQ2_0).comp (hcont_r.div_const M)
  have hcont_a' : Continuous a' :=
    ((cut_continuous (eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ'1_2)
      (eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ'2_2)).comp (hcont_r.div_const M)).mul
      (continuous_id.div (continuous_const.mul hcont_r) fun w => mul_ne_zero hMpos.ne' (rfun_pos hn w).ne')
  have hcont_a'' : Continuous a'' := by
    refine (((cut_continuous (eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ''1_1)
      (eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ''2_1)).comp (hcont_r.div_const M)).mul ?_).add
      (((cut_continuous (eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ'1_2)
        (eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ'2_2)).comp (hcont_r.div_const M)).mul ?_)
    · exact (continuous_id.div (continuous_const.mul hcont_r)
        fun w => mul_ne_zero hMpos.ne' (rfun_pos hn w).ne').pow 2
    · exact continuous_const.div (continuous_const.mul (hcont_r.pow 3))
        fun w => mul_ne_zero hMpos.ne' (pow_ne_zero 3 (rfun_pos hn w).ne')
  -- Endpoint vanishing at ±2M
  have hr_end : ∀ w : ℝ, |w| = 2 * M → 2 < r w / M := by
    intro w hw
    have hgt : (2 * M) ^ 2 < r w ^ 2 := by
      rw [rfun_sq]
      have hw2 : w ^ 2 = (2 * M) ^ 2 := by rw [← sq_abs, hw]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hrgt : 2 * M < r w := by nlinarith [rfun_pos hn w]
    exact (lt_div_iff₀ hMpos).mpr hrgt
  have ha_end : ∀ w : ℝ, |w| = 2 * M → a w = 0 ∧ a' w = 0 := by
    intro w hw
    have hgt := hr_end w hw
    exact ⟨cut_of_gt_two hgt, by simp [a', cut_of_gt_two hgt]⟩
  -- 1st IBP: u1(w) = a(w) / tp(w)
  let b : ℝ → ℝ := fun w => a w / tp w
  let b' : ℝ → ℝ := fun w => a' w / tp w - a w * tpp w / tp w ^ 2
  have hb_deriv : ∀ w : ℝ, HasDerivAt b (b' w) w := fun w => by
    have h := (ha_deriv w).div (htp_deriv w) (htp_ne w)
    refine h.congr_deriv ?_
    have hne := htp_ne w
    dsimp only [b']; field_simp [hne]
  have hcont_b' : Continuous b' :=
    (hcont_a'.div hcont_tp htp_ne).sub ((hcont_a.mul hcont_tpp).div (hcont_tp.pow 2) fun w => pow_ne_zero 2 (htp_ne w))
  have hibp1 : (∫ w in (-(2 * M))..(2 * M), (a w : ℂ) * cexp2pi (r w - ξ * w)) =
      -(1 / (2 * Real.pi * Complex.I)) *
        ∫ w in (-(2 * M))..(2 * M), (b' w : ℂ) * cexp2pi (r w - ξ * w) := by
    have hrew : (∫ w in (-(2 * M))..(2 * M), (a w : ℂ) * cexp2pi (r w - ξ * w)) =
        ∫ w in (-(2 * M))..(2 * M), (b w : ℂ) * ((tp w : ℂ) * cexp2pi (r w - ξ * w)) := by
      refine intervalIntegral.integral_congr fun w _ => ?_
      have hne : (tp w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (htp_ne w)
      simp only [b, Complex.ofReal_div]
      field_simp [hne]
    rw [hrew]
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -(2 * M)) (b := 2 * M)
      (u := fun w => (b w : ℂ)) (u' := fun w => (b' w : ℂ))
      (v := fun w => cexp2pi (r w - ξ * w) / (2 * Real.pi * Complex.I))
      (v' := fun w => (tp w : ℂ) * cexp2pi (r w - ξ * w))
      (fun w _ => (hb_deriv w).ofReal_comp)
      (fun w _ => hexp_deriv w)
      ((Complex.continuous_ofReal.comp hcont_b').intervalIntegrable _ _)
      (((Complex.continuous_ofReal.comp hcont_tp).mul
        (continuous_cexp2pi.comp (hcont_r.sub (continuous_const.mul continuous_id)))).intervalIntegrable _ _)
    have hp := (ha_end (2 * M) (abs_of_pos (by linarith))).1
    have hm := (ha_end (-(2 * M)) (by rw [abs_neg, abs_of_pos (by linarith)])).1
    have hbd : (b (2 * M) : ℂ) * (cexp2pi (r (2 * M) - ξ * (2 * M)) / (2 * Real.pi * Complex.I)) -
        (b (-(2 * M)) : ℂ) * (cexp2pi (r (-(2 * M)) - ξ * (-(2 * M))) / (2 * Real.pi * Complex.I)) = 0 := by
      simp [b, hp, hm]
    rw [h1, hbd, zero_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun w _ => ?_
    ring
  -- 2nd IBP: d(w) = b'(w) / tp(w)
  let d : ℝ → ℝ := fun w => b' w / tp w
  have hd_deriv : ∀ w : ℝ, HasDerivAt d (d' w) w := fun w => by
    have hb'_d : HasDerivAt b' (a'' w / tp w - 2 * a' w * tpp w / tp w ^ 2 -
        a w * tppp w / tp w ^ 2 + 2 * a w * tpp w ^ 2 / tp w ^ 3) w := by
      have h1 := (ha'_deriv w).div (htp_deriv w) (htp_ne w)
      have h2 := ((ha_deriv w).mul (htpp_deriv w)).div ((htp_deriv w).pow 2) (pow_ne_zero 2 (htp_ne w))
      refine (h1.sub h2).congr_deriv ?_
      have hne := htp_ne w
      simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_succ, pow_zero, one_mul]
      field_simp [hne]
      ring
    have h := hb'_d.div (htp_deriv w) (htp_ne w)
    refine h.congr_deriv ?_
    have hne := htp_ne w
    have hne2 : tp w ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hne3 : tp w ^ 3 ≠ 0 := pow_ne_zero 3 hne
    have hne4 : tp w ^ 4 ≠ 0 := pow_ne_zero 4 hne
    dsimp only [d', b']
    field_simp [hne, hne2, hne3, hne4]
    ring
  have hcont_d' : Continuous d' := by
    refine (((hcont_a''.div (hcont_tp.pow 2) fun w => pow_ne_zero 2 (htp_ne w)).sub
      (((continuous_const.mul hcont_a').mul hcont_tpp).div (hcont_tp.pow 3)
        fun w => pow_ne_zero 3 (htp_ne w))).sub
      ((hcont_a.mul hcont_tppp).div (hcont_tp.pow 3) fun w => pow_ne_zero 3 (htp_ne w))).add
      (((continuous_const.mul hcont_a).mul (hcont_tpp.pow 2)).div (hcont_tp.pow 4)
        fun w => pow_ne_zero 4 (htp_ne w))
  have hibp2 : (∫ w in (-(2 * M))..(2 * M), (b' w : ℂ) * cexp2pi (r w - ξ * w)) =
      -(1 / (2 * Real.pi * Complex.I)) *
        ∫ w in (-(2 * M))..(2 * M), (d' w : ℂ) * cexp2pi (r w - ξ * w) := by
    have hrew : (∫ w in (-(2 * M))..(2 * M), (b' w : ℂ) * cexp2pi (r w - ξ * w)) =
        ∫ w in (-(2 * M))..(2 * M), (d w : ℂ) * ((tp w : ℂ) * cexp2pi (r w - ξ * w)) := by
      refine intervalIntegral.integral_congr fun w _ => ?_
      have hne : (tp w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (htp_ne w)
      simp only [d, Complex.ofReal_div]
      field_simp [hne]
    rw [hrew]
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -(2 * M)) (b := 2 * M)
      (u := fun w => (d w : ℂ)) (u' := fun w => (d' w : ℂ))
      (v := fun w => cexp2pi (r w - ξ * w) / (2 * Real.pi * Complex.I))
      (v' := fun w => (tp w : ℂ) * cexp2pi (r w - ξ * w))
      (fun w _ => (hd_deriv w).ofReal_comp)
      (fun w _ => hexp_deriv w)
      ((Complex.continuous_ofReal.comp hcont_d').intervalIntegrable _ _)
      (((Complex.continuous_ofReal.comp hcont_tp).mul
        (continuous_cexp2pi.comp (hcont_r.sub (continuous_const.mul continuous_id)))).intervalIntegrable _ _)
    have hp := ha_end (2 * M) (abs_of_pos (by linarith))
    have hm := ha_end (-(2 * M)) (by rw [abs_neg, abs_of_pos (by linarith)])
    have hbd : (d (2 * M) : ℂ) * (cexp2pi (r (2 * M) - ξ * (2 * M)) / (2 * Real.pi * Complex.I)) -
        (d (-(2 * M)) : ℂ) * (cexp2pi (r (-(2 * M)) - ξ * (-(2 * M))) / (2 * Real.pi * Complex.I)) = 0 := by
      simp [d, b', hp.1, hp.2, hm.1, hm.2]
    rw [h2, hbd, zero_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun w _ => ?_
    ring
  rw [hibp1, hibp2]
  ring

private lemma fourier_Fn_bounds (Q : Polynomial ℝ)
    (hQ1 : (Polynomial.X - Polynomial.C 1) ^ 3 ∣ Q)
    (hQ2 : (Polynomial.X - Polynomial.C 2) ^ 3 ∣ Q) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (M : ℝ) (n : ℕ) (ξ : ℝ), 1 ≤ M → 1 ≤ n → 2 ≤ |ξ| →
        ‖𝓕 (Fn Q M n) ξ‖ ≤ C / (M * ξ ^ 2)) ∧
      (∀ (M : ℝ) (n : ℕ) (ξ : ℝ), 1 ≤ M → 1 ≤ n → |ξ| = 1 → M ^ 3 ≤ (n : ℝ) ^ 4 →
        ‖𝓕 (Fn Q M n) ξ‖ ≤ C) := by
  obtain ⟨B0, hB0, hB0_le⟩ := cut_bdd Q
  obtain ⟨B1, hB1, hB1_le⟩ := cut_bdd (Polynomial.derivative Q)
  obtain ⟨B2, hB2, hB2_le⟩ := cut_bdd (Polynomial.derivative (Polynomial.derivative Q))
  let C : ℝ := 64 * B2 + 1600 * B1 + 13824 * B0
  refine ⟨C, by positivity, ?_, ?_⟩
  · -- Case |ξ| >= 2
    intro M n ξ hM hn hξ2
    have hMpos : 0 < M := by linarith
    have hξ1 : 1 ≤ |ξ| := by linarith
    rw [fourier_Fn_phase_ibp2 Q hQ1 hQ2 hM hn hξ1]
    rw [norm_mul, norm_div, norm_one, norm_pow, norm_two_pi_I]
    have hpi : 4 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    have hconst : 1 / (2 * Real.pi) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpi
    have hbound : ‖∫ w in (-(2 * M))..(2 * M),
        Complex.ofReal ((cut (Polynomial.derivative (Polynomial.derivative Q)) (rfun n w / M) *
          (w / (M * rfun n w)) ^ 2 +
          cut (Polynomial.derivative Q) (rfun n w / M) * ((n : ℝ) ^ 2 / (M * rfun n w ^ 3))) /
          (w / rfun n w - ξ) ^ 2 -
        3 * (cut (Polynomial.derivative Q) (rfun n w / M) * (w / (M * rfun n w))) *
          ((n : ℝ) ^ 2 / rfun n w ^ 3) / (w / rfun n w - ξ) ^ 3 -
        cut Q (rfun n w / M) * (-(3 * (n : ℝ) ^ 2 * w) / rfun n w ^ 5) / (w / rfun n w - ξ) ^ 3 +
        3 * cut Q (rfun n w / M) * ((n : ℝ) ^ 2 / rfun n w ^ 3) ^ 2 /
          (w / rfun n w - ξ) ^ 4) * cexp2pi (rfun n w - ξ * w)‖ ≤
        (C / (M ^ 2 * ξ ^ 2)) * (4 * M) := by
      have hlen : |2 * M - -(2 * M)| = 4 * M := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
      rw [← hlen]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun w _ => ?_
      rw [norm_mul, norm_cexp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs]
      by_cases hmem : 1 ≤ rfun n w / M ∧ rfun n w / M ≤ 2
      · have hrM : M ≤ rfun n w := (one_le_div hMpos).mp hmem.1
        have hrpos : 0 < rfun n w := by linarith
        have hwle : |w| ≤ rfun n w := abs_le_rfun n w
        have hnle : (n : ℝ) ≤ rfun n w := nat_le_rfun n w
        have hwr : |w / rfun n w| ≤ 1 := by
          rw [abs_div, abs_of_pos hrpos, div_le_one hrpos]; exact hwle
        have htp_ge : |ξ| / 2 ≤ |w / rfun n w - ξ| := by
          have htri : |ξ| - |w / rfun n w| ≤ |w / rfun n w - ξ| := by
            have := abs_sub_abs_le_abs_sub ξ (w / rfun n w)
            rwa [abs_sub_comm] at this
          linarith
        have htp_pos : 0 < |w / rfun n w - ξ| := by linarith
        have hinv1 : 1 / |w / rfun n w - ξ| ≤ 2 / |ξ| := by
          rw [div_le_div_iff₀ htp_pos (by linarith)]
          linarith
        have hinv_le1 : 2 / |ξ| ≤ 1 := (div_le_one (by linarith)).mpr hξ2
        have ha0 : |cut Q (rfun n w / M)| ≤ B0 := hB0_le _
        have ha1 : |cut (Polynomial.derivative Q) (rfun n w / M) * (w / (M * rfun n w))| ≤
            B1 / M := by
          rw [abs_mul, abs_div, abs_of_pos (mul_pos hMpos hrpos)]
          have hwMr : |w| / (M * rfun n w) ≤ 1 / M := by
            rw [div_le_div_iff₀ (mul_pos hMpos hrpos) hMpos]; nlinarith
          calc |cut (Polynomial.derivative Q) (rfun n w / M)| * (|w| / (M * rfun n w))
              ≤ B1 * (1 / M) := mul_le_mul (hB1_le _) hwMr (by positivity) hB1
            _ = B1 / M := by ring
        have ha2 : |cut (Polynomial.derivative (Polynomial.derivative Q)) (rfun n w / M) *
            (w / (M * rfun n w)) ^ 2 +
            cut (Polynomial.derivative Q) (rfun n w / M) * ((n : ℝ) ^ 2 / (M * rfun n w ^ 3))| ≤
            (B2 + B1) / M ^ 2 := by
          have hsq1 : (w / (M * rfun n w)) ^ 2 ≤ 1 / M ^ 2 := by
            have h1 : |w / (M * rfun n w)| ≤ 1 / M := by
              rw [abs_div, abs_of_pos (mul_pos hMpos hrpos),
                div_le_div_iff₀ (mul_pos hMpos hrpos) hMpos]; nlinarith
            rw [← sq_abs]
            calc |w / (M * rfun n w)| ^ 2 ≤ (1 / M) ^ 2 := by nlinarith [abs_nonneg (w / (M * rfun n w))]
              _ = 1 / M ^ 2 := by ring
          have hnr3 : (n : ℝ) ^ 2 / (M * rfun n w ^ 3) ≤ 1 / M ^ 2 := by
            rw [div_le_div_iff₀ (mul_pos hMpos (pow_pos hrpos 3)) (pow_pos hMpos 2)]
            have hn2 : (n : ℝ) ^ 2 ≤ rfun n w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnle 2
            calc (n : ℝ) ^ 2 * M ^ 2 ≤ rfun n w ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right hn2 (sq_nonneg M)
              _ = (M * rfun n w ^ 2) * M := by ring
              _ ≤ (M * rfun n w ^ 2) * rfun n w := mul_le_mul_of_nonneg_left hrM (by positivity)
              _ = 1 * (M * rfun n w ^ 3) := by ring
          have hnr_nn : 0 ≤ (n : ℝ) ^ 2 / (M * rfun n w ^ 3) :=
            div_nonneg (sq_nonneg _) (mul_nonneg hMpos.le (pow_nonneg hrpos.le 3))
          calc _ ≤ |cut (Polynomial.derivative (Polynomial.derivative Q)) (rfun n w / M) *
                  (w / (M * rfun n w)) ^ 2| +
                |cut (Polynomial.derivative Q) (rfun n w / M) *
                  ((n : ℝ) ^ 2 / (M * rfun n w ^ 3))| := abs_add_le _ _
            _ = |cut (Polynomial.derivative (Polynomial.derivative Q)) (rfun n w / M)| *
                  (w / (M * rfun n w)) ^ 2 +
                |cut (Polynomial.derivative Q) (rfun n w / M)| *
                  ((n : ℝ) ^ 2 / (M * rfun n w ^ 3)) := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (w / (M * rfun n w))), abs_of_nonneg hnr_nn]
            _ ≤ B2 * (1 / M ^ 2) + B1 * (1 / M ^ 2) :=
                add_le_add (mul_le_mul (hB2_le _) hsq1 (sq_nonneg _) hB2)
                  (mul_le_mul (hB1_le _) hnr3 hnr_nn hB1)
            _ = (B2 + B1) / M ^ 2 := by ring
        have htpp_le : (n : ℝ) ^ 2 / rfun n w ^ 3 ≤ 1 / M := by
          rw [div_le_div_iff₀ (pow_pos hrpos 3) hMpos]
          have hn2 : (n : ℝ) ^ 2 ≤ rfun n w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnle 2
          calc (n : ℝ) ^ 2 * M ≤ rfun n w ^ 2 * rfun n w := mul_le_mul hn2 hrM hMpos.le (sq_nonneg _)
            _ = 1 * rfun n w ^ 3 := by ring
        have htppp_le : |-(3 * (n : ℝ) ^ 2 * w) / rfun n w ^ 5| ≤ 3 / M ^ 2 := by
          rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos hrpos 5)]
          rw [div_le_div_iff₀ (pow_pos hrpos 5) (pow_pos hMpos 2)]
          have hn2 : (n : ℝ) ^ 2 ≤ rfun n w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnle 2
          have h3 : (n : ℝ) ^ 2 * |w| ≤ rfun n w ^ 3 := by
            calc (n : ℝ) ^ 2 * |w| ≤ rfun n w ^ 2 * rfun n w := mul_le_mul hn2 hwle (abs_nonneg w) (sq_nonneg _)
              _ = rfun n w ^ 3 := by ring
          have hM2r : M ^ 2 ≤ rfun n w ^ 2 := pow_le_pow_left₀ hMpos.le hrM 2
          have hM2 : M ^ 2 * rfun n w ^ 3 ≤ rfun n w ^ 5 := by
            calc M ^ 2 * rfun n w ^ 3 ≤ rfun n w ^ 2 * rfun n w ^ 3 :=
                  mul_le_mul_of_nonneg_right hM2r (pow_nonneg hrpos.le 3)
              _ = rfun n w ^ 5 := by ring
          calc 3 * (n : ℝ) ^ 2 * |w| * M ^ 2 = 3 * ((n : ℝ) ^ 2 * |w|) * M ^ 2 := by ring
            _ ≤ 3 * rfun n w ^ 3 * M ^ 2 := by gcongr
            _ = 3 * (M ^ 2 * rfun n w ^ 3) := by ring
            _ ≤ 3 * rfun n w ^ 5 := by gcongr
        have hi2 : 1 / |w / rfun n w - ξ| ^ 2 ≤ 4 / ξ ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) hinv1 2
          rw [div_pow, div_pow, one_pow, sq_abs ξ, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
          exact h
        have hi3 : 1 / |w / rfun n w - ξ| ^ 3 ≤ 4 / ξ ^ 2 := by
          have h11 : 1 / |w / rfun n w - ξ| ≤ 1 := hinv1.trans hinv_le1
          calc 1 / |w / rfun n w - ξ| ^ 3
              = (1 / |w / rfun n w - ξ| ^ 2) * (1 / |w / rfun n w - ξ|) := by ring
            _ ≤ (4 / ξ ^ 2) * 1 := mul_le_mul hi2 h11 (by positivity) (by positivity)
            _ = 4 / ξ ^ 2 := mul_one _
        have hi4 : 1 / |w / rfun n w - ξ| ^ 4 ≤ 4 / ξ ^ 2 := by
          have h11 : 1 / |w / rfun n w - ξ| ≤ 1 := hinv1.trans hinv_le1
          calc 1 / |w / rfun n w - ξ| ^ 4
              = (1 / |w / rfun n w - ξ| ^ 3) * (1 / |w / rfun n w - ξ|) := by ring
            _ ≤ (4 / ξ ^ 2) * 1 := mul_le_mul hi3 h11 (by positivity) (by positivity)
            _ = 4 / ξ ^ 2 := mul_one _
        -- Combine 4 terms via triangle inequality
        have hT1 : |((cut (Polynomial.derivative (Polynomial.derivative Q)) (rfun n w / M) *
            (w / (M * rfun n w)) ^ 2 +
            cut (Polynomial.derivative Q) (rfun n w / M) * ((n : ℝ) ^ 2 / (M * rfun n w ^ 3))) /
            (w / rfun n w - ξ) ^ 2)| ≤ 4 * (B2 + B1) / (M ^ 2 * ξ ^ 2) := by
          rw [abs_div, abs_pow, div_eq_mul_inv, ← one_div]
          calc _ ≤ ((B2 + B1) / M ^ 2) * (4 / ξ ^ 2) := mul_le_mul ha2 hi2 (by positivity) (by positivity)
            _ = 4 * (B2 + B1) / (M ^ 2 * ξ ^ 2) := by ring
        have hT2 : |3 * (cut (Polynomial.derivative Q) (rfun n w / M) * (w / (M * rfun n w))) *
            ((n : ℝ) ^ 2 / rfun n w ^ 3) / (w / rfun n w - ξ) ^ 3| ≤ 12 * B1 / (M ^ 2 * ξ ^ 2) := by
          have hnn_nr3 : 0 ≤ (n : ℝ) ^ 2 / rfun n w ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg hrpos.le 3)
          rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg hnn_nr3, abs_pow, div_eq_mul_inv, ← one_div]
          have hm1 : 3 * |cut (Polynomial.derivative Q) (rfun n w / M) * (w / (M * rfun n w))| *
              ((n : ℝ) ^ 2 / rfun n w ^ 3) ≤ 3 * (B1 / M) * (1 / M) := by
            have := mul_le_mul ha1 htpp_le hnn_nr3 (by positivity)
            linarith only [this]
          calc _ ≤ (3 * (B1 / M) * (1 / M)) * (4 / ξ ^ 2) :=
              mul_le_mul hm1 hi3 (by positivity) (by positivity)
            _ = 12 * B1 / (M ^ 2 * ξ ^ 2) := by ring
        have hT3 : |cut Q (rfun n w / M) * (-(3 * (n : ℝ) ^ 2 * w) / rfun n w ^ 5) /
            (w / rfun n w - ξ) ^ 3| ≤ 12 * B0 / (M ^ 2 * ξ ^ 2) := by
          rw [abs_div, abs_mul, abs_pow, div_eq_mul_inv, ← one_div]
          have hm1 : |cut Q (rfun n w / M)| * |-(3 * (n : ℝ) ^ 2 * w) / rfun n w ^ 5| ≤
              B0 * (3 / M ^ 2) := mul_le_mul ha0 htppp_le (abs_nonneg _) hB0
          calc _ ≤ (B0 * (3 / M ^ 2)) * (4 / ξ ^ 2) :=
              mul_le_mul hm1 hi3 (by positivity) (by positivity)
            _ = 12 * B0 / (M ^ 2 * ξ ^ 2) := by ring
        have hT4 : |3 * cut Q (rfun n w / M) * ((n : ℝ) ^ 2 / rfun n w ^ 3) ^ 2 /
            (w / rfun n w - ξ) ^ 4| ≤ 12 * B0 / (M ^ 2 * ξ ^ 2) := by
          rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg (sq_nonneg ((n : ℝ) ^ 2 / rfun n w ^ 3)), abs_pow, div_eq_mul_inv, ← one_div]
          have hsq : ((n : ℝ) ^ 2 / rfun n w ^ 3) ^ 2 ≤ (1 / M) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (pow_nonneg hrpos.le 3)) htpp_le 2
          have hm1 : 3 * |cut Q (rfun n w / M)| * ((n : ℝ) ^ 2 / rfun n w ^ 3) ^ 2 ≤
              3 * B0 * (1 / M) ^ 2 := by
            have := mul_le_mul ha0 hsq (sq_nonneg _) hB0
            linarith only [this]
          calc _ ≤ (3 * B0 * (1 / M) ^ 2) * (4 / ξ ^ 2) :=
              mul_le_mul hm1 hi4 (by positivity) (by positivity)
            _ = 12 * B0 / (M ^ 2 * ξ ^ 2) := by ring
        have htri4 : ∀ x1 x2 x3 x4 : ℝ, |x1 - x2 - x3 + x4| ≤ |x1| + |x2| + |x3| + |x4| := by
          intro x1 x2 x3 x4
          calc |x1 - x2 - x3 + x4| ≤ |x1 - x2 - x3| + |x4| := abs_add_le _ _
            _ ≤ |x1 - x2| + |x3| + |x4| := by gcongr; exact abs_sub _ _
            _ ≤ |x1| + |x2| + |x3| + |x4| := by gcongr; exact abs_sub _ _
        have hsum4 : 4 * (B2 + B1) / (M ^ 2 * ξ ^ 2) + 12 * B1 / (M ^ 2 * ξ ^ 2) +
            12 * B0 / (M ^ 2 * ξ ^ 2) + 12 * B0 / (M ^ 2 * ξ ^ 2) ≤ C / (M ^ 2 * ξ ^ 2) := by
          have hnum : 4 * (B2 + B1) + 12 * B1 + 12 * B0 + 12 * B0 ≤ C := by dsimp [C]; linarith
          have hξpos : 0 < ξ ^ 2 := sq_pos_of_ne_zero (by intro h; rw [h, abs_zero] at hξ2; linarith)
          have hden : 0 < M ^ 2 * ξ ^ 2 := mul_pos (pow_pos hMpos 2) hξpos
          rw [← add_div, ← add_div, ← add_div]
          exact div_le_div_of_nonneg_right hnum hden.le
        exact (htri4 _ _ _ _).trans ((add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4).trans hsum4)
      · simp only [cut_of_not_mem hmem, zero_mul, add_zero, zero_div, mul_zero, sub_self,
          abs_zero]
        positivity
    calc 1 / (2 * Real.pi) ^ 2 * _ ≤ (1 / 4) * ((C / (M ^ 2 * ξ ^ 2)) * (4 * M)) := by gcongr
      _ = C / (M * ξ ^ 2) := by field_simp [hMpos.ne']
  · -- Case |ξ| = 1, M^3 <= n^4
    intro M n ξ hM hn hξ1 hMn
    have hMpos : 0 < M := by linarith
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [fourier_Fn_phase_ibp2 Q hQ1 hQ2 hM hn hξ1.ge]
    rw [norm_mul, norm_div, norm_one, norm_pow, norm_two_pi_I]
    have hpi : 4 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    have hconst : 1 / (2 * Real.pi) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpi
    have hbound : ‖∫ w in (-(2 * M))..(2 * M),
        Complex.ofReal ((cut (Polynomial.derivative (Polynomial.derivative Q)) (rfun n w / M) *
          (w / (M * rfun n w)) ^ 2 +
          cut (Polynomial.derivative Q) (rfun n w / M) * ((n : ℝ) ^ 2 / (M * rfun n w ^ 3))) /
          (w / rfun n w - ξ) ^ 2 -
        3 * (cut (Polynomial.derivative Q) (rfun n w / M) * (w / (M * rfun n w))) *
          ((n : ℝ) ^ 2 / rfun n w ^ 3) / (w / rfun n w - ξ) ^ 3 -
        cut Q (rfun n w / M) * (-(3 * (n : ℝ) ^ 2 * w) / rfun n w ^ 5) / (w / rfun n w - ξ) ^ 3 +
        3 * cut Q (rfun n w / M) * ((n : ℝ) ^ 2 / rfun n w ^ 3) ^ 2 /
          (w / rfun n w - ξ) ^ 4) * cexp2pi (rfun n w - ξ * w)‖ ≤
        (C * M ^ 2 / (n : ℝ) ^ 4) * (4 * M) := by
      have hlen : |2 * M - -(2 * M)| = 4 * M := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
      rw [← hlen]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun w _ => ?_
      rw [norm_mul, norm_cexp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs]
      by_cases hmem : 1 ≤ rfun n w / M ∧ rfun n w / M ≤ 2
      · have hrM : M ≤ rfun n w := (one_le_div hMpos).mp hmem.1
        have hr2M : rfun n w ≤ 2 * M := (div_le_iff₀ hMpos).mp hmem.2
        have hrpos : 0 < rfun n w := by linarith
        have hwle : |w| ≤ rfun n w := abs_le_rfun n w
        have htp_ge : (n : ℝ) ^ 2 / (8 * M ^ 2) ≤ |w / rfun n w - ξ| := by
          have htri : 1 - |w| / rfun n w ≤ |w / rfun n w - ξ| := by
            have := abs_sub_abs_le_abs_sub ξ (w / rfun n w)
            rw [abs_sub_comm, hξ1, abs_div, abs_of_pos hrpos] at this
            exact this
          have hpos : 0 < rfun n w * (rfun n w + |w|) := mul_pos hrpos (by linarith [abs_nonneg w])
          have hid : 1 - |w| / rfun n w = (n : ℝ) ^ 2 / (rfun n w * (rfun n w + |w|)) := by
            have hsq : rfun n w ^ 2 - |w| ^ 2 = (n : ℝ) ^ 2 := by
              rw [sq_abs, rfun_sq]; ring
            field_simp [hrpos.ne', hpos.ne']
            ring_nf
            linarith only [hsq]
          have hden : rfun n w * (rfun n w + |w|) ≤ 8 * M ^ 2 := by
            calc rfun n w * (rfun n w + |w|)
                ≤ (2 * M) * (2 * M + 2 * M) :=
                  mul_le_mul hr2M (by linarith) (by linarith [abs_nonneg w]) (by linarith)
              _ = 8 * M ^ 2 := by ring
          rw [hid] at htri
          exact (div_le_div_of_nonneg_left (sq_nonneg _) hpos hden).trans htri
        have htp_pos : 0 < |w / rfun n w - ξ| := lt_of_lt_of_le (by positivity) htp_ge
        have hinv1 : 1 / |w / rfun n w - ξ| ≤ 8 * M ^ 2 / (n : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ htp_pos (pow_pos hnpos 2)]
          have h := mul_le_mul_of_nonneg_right htp_ge (by positivity : 0 ≤ 8 * M ^ 2)
          rw [div_mul_cancel₀ _ (by positivity : 8 * M ^ 2 ≠ 0)] at h
          linarith only [h]
        have ha0 : |cut Q (rfun n w / M)| ≤ B0 := hB0_le _
        have ha1 : |cut (Polynomial.derivative Q) (rfun n w / M) * (w / (M * rfun n w))| ≤
            B1 / M := by
          rw [abs_mul, abs_div, abs_of_pos (mul_pos hMpos hrpos)]
          have hwMr : |w| / (M * rfun n w) ≤ 1 / M := by
            rw [div_le_div_iff₀ (mul_pos hMpos hrpos) hMpos, one_mul, mul_comm M]
            exact mul_le_mul_of_nonneg_right hwle hMpos.le
          calc _ ≤ B1 * (1 / M) := mul_le_mul (hB1_le _) hwMr (by positivity) hB1
            _ = B1 / M := by ring
        have ha2 : |cut (Polynomial.derivative (Polynomial.derivative Q)) (rfun n w / M) *
            (w / (M * rfun n w)) ^ 2 +
            cut (Polynomial.derivative Q) (rfun n w / M) * ((n : ℝ) ^ 2 / (M * rfun n w ^ 3))| ≤
            (B2 + B1) / M ^ 2 := by
          have hsq1 : (w / (M * rfun n w)) ^ 2 ≤ 1 / M ^ 2 := by
            have h1 : |w / (M * rfun n w)| ≤ 1 / M := by
              rw [abs_div, abs_of_pos (mul_pos hMpos hrpos),
                div_le_div_iff₀ (mul_pos hMpos hrpos) hMpos, one_mul, mul_comm M]
              exact mul_le_mul_of_nonneg_right hwle hMpos.le
            rw [← sq_abs]
            calc |w / (M * rfun n w)| ^ 2 ≤ (1 / M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
              _ = 1 / M ^ 2 := by ring
          have hnr3 : (n : ℝ) ^ 2 / (M * rfun n w ^ 3) ≤ 1 / M ^ 2 := by
            rw [div_le_div_iff₀ (mul_pos hMpos (pow_pos hrpos 3)) (pow_pos hMpos 2)]
            have hn2 : (n : ℝ) ^ 2 ≤ rfun n w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) (nat_le_rfun n w) 2
            calc (n : ℝ) ^ 2 * M ^ 2 ≤ rfun n w ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right hn2 (sq_nonneg M)
              _ = (M * rfun n w ^ 2) * M := by ring
              _ ≤ (M * rfun n w ^ 2) * rfun n w := mul_le_mul_of_nonneg_left hrM (by positivity)
              _ = 1 * (M * rfun n w ^ 3) := by ring
          have hnr_nn : 0 ≤ (n : ℝ) ^ 2 / (M * rfun n w ^ 3) :=
            div_nonneg (sq_nonneg _) (mul_nonneg hMpos.le (pow_nonneg hrpos.le 3))
          calc _ ≤ |cut (Polynomial.derivative (Polynomial.derivative Q)) (rfun n w / M)| *
                  (w / (M * rfun n w)) ^ 2 +
                |cut (Polynomial.derivative Q) (rfun n w / M)| *
                  ((n : ℝ) ^ 2 / (M * rfun n w ^ 3)) := by
                refine (abs_add_le _ _).trans_eq ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (w / (M * rfun n w))), abs_of_nonneg hnr_nn]
            _ ≤ B2 * (1 / M ^ 2) + B1 * (1 / M ^ 2) :=
                add_le_add (mul_le_mul (hB2_le _) hsq1 (sq_nonneg _) hB2)
                  (mul_le_mul (hB1_le _) hnr3 hnr_nn hB1)
            _ = (B2 + B1) / M ^ 2 := by ring
        have htpp_le : (n : ℝ) ^ 2 / rfun n w ^ 3 ≤ (n : ℝ) ^ 2 / M ^ 3 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hMpos 3) (pow_le_pow_left₀ hMpos.le hrM 3)
        have htppp_le : |-(3 * (n : ℝ) ^ 2 * w) / rfun n w ^ 5| ≤ 3 * (n : ℝ) ^ 2 / M ^ 4 := by
          rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos hrpos 5)]
          rw [div_le_div_iff₀ (pow_pos hrpos 5) (pow_pos hMpos 4)]
          have h4 : M ^ 4 * |w| ≤ rfun n w ^ 5 := by
            have hM4 : M ^ 4 ≤ rfun n w ^ 4 := pow_le_pow_left₀ hMpos.le hrM 4
            calc M ^ 4 * |w| ≤ rfun n w ^ 4 * rfun n w := mul_le_mul hM4 hwle (abs_nonneg w) (pow_nonneg hrpos.le 4)
              _ = rfun n w ^ 5 := by ring
          calc 3 * (n : ℝ) ^ 2 * |w| * M ^ 4 = 3 * (n : ℝ) ^ 2 * (M ^ 4 * |w|) := by ring
            _ ≤ 3 * (n : ℝ) ^ 2 * rfun n w ^ 5 := mul_le_mul_of_nonneg_left h4 (by positivity)
        have hi2 : 1 / |w / rfun n w - ξ| ^ 2 ≤ (8 * M ^ 2 / (n : ℝ) ^ 2) ^ 2 := by
          simpa [one_div_pow] using pow_le_pow_left₀ (by positivity) hinv1 2
        have hi3 : 1 / |w / rfun n w - ξ| ^ 3 ≤ (8 * M ^ 2 / (n : ℝ) ^ 2) ^ 3 := by
          simpa [one_div_pow] using pow_le_pow_left₀ (by positivity) hinv1 3
        have hi4 : 1 / |w / rfun n w - ξ| ^ 4 ≤ (8 * M ^ 2 / (n : ℝ) ^ 2) ^ 4 := by
          simpa [one_div_pow] using pow_le_pow_left₀ (by positivity) hinv1 4
        have hT1 : |((cut (Polynomial.derivative (Polynomial.derivative Q)) (rfun n w / M) *
            (w / (M * rfun n w)) ^ 2 +
            cut (Polynomial.derivative Q) (rfun n w / M) * ((n : ℝ) ^ 2 / (M * rfun n w ^ 3))) /
            (w / rfun n w - ξ) ^ 2)| ≤ 64 * (B2 + B1) * M ^ 2 / (n : ℝ) ^ 4 := by
          rw [abs_div, abs_pow, div_eq_mul_inv, ← one_div]
          calc _ ≤ ((B2 + B1) / M ^ 2) * (8 * M ^ 2 / (n : ℝ) ^ 2) ^ 2 :=
              mul_le_mul ha2 hi2 (by positivity) (by positivity)
            _ = 64 * (B2 + B1) * M ^ 2 / (n : ℝ) ^ 4 := by field_simp [hMpos.ne', hnpos.ne']; ring
        have hT2 : |3 * (cut (Polynomial.derivative Q) (rfun n w / M) * (w / (M * rfun n w))) *
            ((n : ℝ) ^ 2 / rfun n w ^ 3) / (w / rfun n w - ξ) ^ 3| ≤
            1536 * B1 * M ^ 2 / (n : ℝ) ^ 4 := by
          have hnn_nr3 : 0 ≤ (n : ℝ) ^ 2 / rfun n w ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg hrpos.le 3)
          rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg hnn_nr3, abs_pow, div_eq_mul_inv, ← one_div]
          have hm1 : 3 * |cut (Polynomial.derivative Q) (rfun n w / M) * (w / (M * rfun n w))| *
              ((n : ℝ) ^ 2 / rfun n w ^ 3) ≤ 3 * (B1 / M) * ((n : ℝ) ^ 2 / M ^ 3) := by
            have := mul_le_mul ha1 htpp_le hnn_nr3 (by positivity)
            linarith only [this]
          calc _ ≤ (3 * (B1 / M) * ((n : ℝ) ^ 2 / M ^ 3)) * (8 * M ^ 2 / (n : ℝ) ^ 2) ^ 3 :=
              mul_le_mul hm1 hi3 (by positivity) (by positivity)
            _ = 1536 * B1 * M ^ 2 / (n : ℝ) ^ 4 := by field_simp [hMpos.ne', hnpos.ne']; ring
        have hT3 : |cut Q (rfun n w / M) * (-(3 * (n : ℝ) ^ 2 * w) / rfun n w ^ 5) /
            (w / rfun n w - ξ) ^ 3| ≤ 1536 * B0 * M ^ 2 / (n : ℝ) ^ 4 := by
          rw [abs_div, abs_mul, abs_pow, div_eq_mul_inv, ← one_div]
          have hm1 : |cut Q (rfun n w / M)| * |-(3 * (n : ℝ) ^ 2 * w) / rfun n w ^ 5| ≤
              B0 * (3 * (n : ℝ) ^ 2 / M ^ 4) := mul_le_mul ha0 htppp_le (abs_nonneg _) hB0
          calc _ ≤ (B0 * (3 * (n : ℝ) ^ 2 / M ^ 4)) * (8 * M ^ 2 / (n : ℝ) ^ 2) ^ 3 :=
              mul_le_mul hm1 hi3 (by positivity) (by positivity)
            _ = 1536 * B0 * M ^ 2 / (n : ℝ) ^ 4 := by field_simp [hMpos.ne', hnpos.ne']; ring
        have hT4 : |3 * cut Q (rfun n w / M) * ((n : ℝ) ^ 2 / rfun n w ^ 3) ^ 2 /
            (w / rfun n w - ξ) ^ 4| ≤ 12288 * B0 * M ^ 2 / (n : ℝ) ^ 4 := by
          rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg (sq_nonneg ((n : ℝ) ^ 2 / rfun n w ^ 3)), abs_pow, div_eq_mul_inv, ← one_div]
          have hnn_nr3 : 0 ≤ (n : ℝ) ^ 2 / rfun n w ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg hrpos.le 3)
          have hsq : ((n : ℝ) ^ 2 / rfun n w ^ 3) ^ 2 ≤ ((n : ℝ) ^ 2 / M ^ 3) ^ 2 :=
            pow_le_pow_left₀ hnn_nr3 htpp_le 2
          have hm1 : 3 * |cut Q (rfun n w / M)| * ((n : ℝ) ^ 2 / rfun n w ^ 3) ^ 2 ≤
              3 * B0 * ((n : ℝ) ^ 2 / M ^ 3) ^ 2 := by
            have := mul_le_mul ha0 hsq (sq_nonneg _) hB0
            linarith only [this]
          calc _ ≤ (3 * B0 * ((n : ℝ) ^ 2 / M ^ 3) ^ 2) * (8 * M ^ 2 / (n : ℝ) ^ 2) ^ 4 :=
              mul_le_mul hm1 hi4 (by positivity) (by positivity)
            _ = 12288 * B0 * M ^ 2 / (n : ℝ) ^ 4 := by field_simp [hMpos.ne', hnpos.ne']; ring
        have htri4 : ∀ x1 x2 x3 x4 : ℝ, |x1 - x2 - x3 + x4| ≤ |x1| + |x2| + |x3| + |x4| := by
          intro x1 x2 x3 x4
          calc |x1 - x2 - x3 + x4| ≤ |x1 - x2 - x3| + |x4| := abs_add_le _ _
            _ ≤ |x1 - x2| + |x3| + |x4| := by gcongr; exact abs_sub _ _
            _ ≤ |x1| + |x2| + |x3| + |x4| := by gcongr; exact abs_sub _ _
        have hsum4 : 64 * (B2 + B1) * M ^ 2 / (n : ℝ) ^ 4 + 1536 * B1 * M ^ 2 / (n : ℝ) ^ 4 +
            1536 * B0 * M ^ 2 / (n : ℝ) ^ 4 + 12288 * B0 * M ^ 2 / (n : ℝ) ^ 4 =
            C * M ^ 2 / (n : ℝ) ^ 4 := by dsimp [C]; ring
        exact (htri4 _ _ _ _).trans
          ((add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4).trans_eq hsum4)
      · simp only [cut_of_not_mem hmem, zero_mul, add_zero, zero_div, mul_zero, sub_self,
          abs_zero]
        positivity
    calc 1 / (2 * Real.pi) ^ 2 * _ ≤ (1 / 4) * ((C * M ^ 2 / (n : ℝ) ^ 4) * (4 * M)) := by gcongr
      _ = C * (M ^ 3 / (n : ℝ) ^ 4) := by ring
      _ ≤ C * 1 := by
          gcongr
          exact (div_le_one (pow_pos hnpos 4)).mpr hMn
      _ = C := mul_one C

private lemma poisson_Fn_tail (Q : Polynomial ℝ)
    (hQ1 : (Polynomial.X - Polynomial.C 1) ^ 3 ∣ Q)
    (hQ2 : (Polynomial.X - Polynomial.C 2) ^ 3 ∣ Q) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧ ∀ (M : ℝ) (n : ℕ), 1 ≤ M → 1 ≤ n → M ^ 3 ≤ (n : ℝ) ^ 4 →
      ‖(∑' w : ℤ, Fn Q M n (w : ℝ)) - 𝓕 (Fn Q M n) 0‖ ≤ C_tail := by
  obtain ⟨C, hC0, hge2, hpm1⟩ := fourier_Fn_bounds Q hQ1 hQ2
  let B_int : ℤ → ℝ := fun k => if k = 0 then 0 else if |k| = 1 then C else C / (k : ℝ) ^ 2
  have hB_nonneg : ∀ k : ℤ, 0 ≤ B_int k := by
    intro k
    dsimp [B_int]
    split_ifs <;> positivity
  have hB_sum : Summable B_int := by
    have hsq : Summable (fun k : ℤ => C / (k : ℝ) ^ 2) := by
      have h1 : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) := by
        rw [summable_int_iff_summable_nat_and_neg]
        have hn2 : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) := by
          simp [one_div, Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)]
        exact ⟨hn2, by simp⟩
      simpa [div_eq_mul_inv] using h1.mul_left C
    refine (summable_congr_cofinite ?_).mpr hsq
    have hfin : ({(-1 : ℤ), 0, 1} : Set ℤ).Finite := by simp
    filter_upwards [hfin.compl_mem_cofinite] with k hk
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
    have h0 : k ≠ 0 := hk.2.1
    have h1 : |k| ≠ 1 := by
      intro h
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with rfl | rfl
      · exact hk.2.2 rfl
      · exact hk.1 rfl
    simp [B_int, h0, h1]
  refine ⟨∑' k : ℤ, B_int k, tsum_nonneg hB_nonneg, fun M n hM hn hMn => ?_⟩
  have hMpos : 0 < M := by linarith
  have hQ1_0 : Q.eval 1 = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ1
  have hQ2_0 : Q.eval 2 = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ2
  have hcont : Continuous (Fn Q M n) := by
    have hr : Continuous (rfun n) := Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
    exact (Complex.continuous_ofReal.comp ((cut_continuous hQ1_0 hQ2_0).comp (hr.div_const M))).mul
      (continuous_cexp2pi.comp hr)
  have hdecay1 : Fn Q M n =O[cocompact ℝ] fun w : ℝ => |w| ^ (-2 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    rw [cocompact_eq_atBot_atTop]
    refine Filter.mem_sup.mpr ⟨?_, ?_⟩
    · filter_upwards [Filter.eventually_le_atBot (-(2 * M))] with w hw
      have habs : 2 * M ≤ |w| := by rw [abs_of_nonpos (by linarith)]; linarith
      rw [Fn_eq_zero_of_abs_ge hMpos hQ2_0 n habs, norm_zero]
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (2 * M)] with w hw
      have habs : 2 * M ≤ |w| := by rw [abs_of_nonneg (by linarith)]; linarith
      rw [Fn_eq_zero_of_abs_ge hMpos hQ2_0 n habs, norm_zero]
      positivity
  have hdecay2 : 𝓕 (Fn Q M n) =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-2 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    rw [cocompact_eq_atBot_atTop]
    refine Filter.mem_sup.mpr ⟨?_, ?_⟩
    · filter_upwards [Filter.eventually_le_atBot (-2 : ℝ)] with ξ hξ
      have habs : 2 ≤ |ξ| := by rw [abs_of_nonpos (by linarith)]; linarith
      have hb := hge2 M n ξ hM hn habs
      have hξpos : 0 < ξ ^ 2 := sq_pos_of_ne_zero (by intro h; rw [h, abs_zero] at habs; linarith)
      have hM1 : C / (M * ξ ^ 2) ≤ C / ξ ^ 2 :=
        div_le_div_of_nonneg_left hC0 hξpos (by nlinarith only [hM, hξpos])
      calc ‖𝓕 (Fn Q M n) ξ‖ ≤ C / ξ ^ 2 := hb.trans hM1
        _ = C * ‖|ξ| ^ (-2 : ℝ)‖ := by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _),
              show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg ξ),
              Real.rpow_natCast, sq_abs, div_eq_mul_inv]
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with ξ hξ
      have habs : 2 ≤ |ξ| := by rw [abs_of_nonneg (by linarith)]; linarith
      have hb := hge2 M n ξ hM hn habs
      have hξpos : 0 < ξ ^ 2 := sq_pos_of_ne_zero (by intro h; rw [h, abs_zero] at habs; linarith)
      have hM1 : C / (M * ξ ^ 2) ≤ C / ξ ^ 2 :=
        div_le_div_of_nonneg_left hC0 hξpos (by nlinarith only [hM, hξpos])
      calc ‖𝓕 (Fn Q M n) ξ‖ ≤ C / ξ ^ 2 := hb.trans hM1
        _ = C * ‖|ξ| ^ (-2 : ℝ)‖ := by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _),
              show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg ξ),
              Real.rpow_natCast, sq_abs, div_eq_mul_inv]
  have hpois : (∑' w : ℤ, Fn Q M n (w : ℝ)) = ∑' k : ℤ, 𝓕 (Fn Q M n) (k : ℝ) := by
    have h := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont (by norm_num : (1 : ℝ) < 2)
      hdecay1 hdecay2 0
    simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at h
    exact h
  rw [hpois]
  let g : ℤ → ℂ := fun k => if k = 0 then 0 else 𝓕 (Fn Q M n) (k : ℝ)
  have hg_le : ∀ k : ℤ, ‖g k‖ ≤ B_int k := by
    intro k
    by_cases hk0 : k = 0
    · simp [g, B_int, hk0]
    · by_cases hk1 : |k| = 1
      · simp only [g, B_int, hk0, hk1, ite_false, ite_true]
        have h1 : |(k : ℝ)| = 1 := by exact_mod_cast hk1
        exact hpm1 M n (k : ℝ) hM hn h1 hMn
      · simp only [g, B_int, hk0, hk1, ite_false]
        have h2 : 2 ≤ |(k : ℝ)| := by
          have h0 : |k| ≠ 0 := abs_ne_zero.mpr hk0
          have hnn : 0 ≤ |k| := abs_nonneg k
          have : 2 ≤ |k| := by omega
          exact_mod_cast this
        have hkpos : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hk0)
        exact (hge2 M n (k : ℝ) hM hn h2).trans
          (div_le_div_of_nonneg_left hC0 hkpos (by nlinarith only [hM, hkpos]))
  have hg_norm_sum : Summable (fun k : ℤ => ‖g k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg_le hB_sum
  have hg_sum : Summable g := hg_norm_sum.of_norm
  have hF_split : (fun k : ℤ => 𝓕 (Fn Q M n) (k : ℝ)) =
      fun k => (if k = 0 then 𝓕 (Fn Q M n) 0 else 0) + g k := by
    ext k; by_cases hk : k = 0 <;> simp [g, hk]
  have htsum_sub : (∑' k : ℤ, 𝓕 (Fn Q M n) (k : ℝ)) - 𝓕 (Fn Q M n) 0 = ∑' k : ℤ, g k := by
    rw [hF_split, Summable.tsum_add (summable_of_ne_finset_zero (s := {0}) (by intro k hk; simp_all)) hg_sum,
      tsum_ite_eq, add_sub_cancel_left]
  rw [htsum_sub]
  exact (norm_tsum_le_tsum_norm hg_norm_sum).trans (hg_norm_sum.tsum_le_tsum hg_le hB_sum)

/-! ### Section 6: Evaluation of `𝓕 (Fn Q M n) 0` -/

private lemma norm_integral_le_of_sub_bound {a b B : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hbound : ∀ δ : ℝ, 0 < δ → δ < b - a → ‖∫ w in (a + δ)..b, f w‖ ≤ B) :
    ‖∫ w in a..b, f w‖ ≤ B := by
  obtain ⟨M_f, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  set K_f : ℝ := max M_f 0 + 1
  have hKf_pos : 0 < K_f := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := min ((b - a) / 2) (ε / K_f)
  have hδ0 : 0 < δ := lt_min (by linarith) (div_pos hε hKf_pos)
  have hδlt : δ < b - a := (min_le_left _ _).trans_lt (by linarith)
  have hδ_eps : δ ≤ ε / K_f := min_le_right _ _
  have hint_full : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab.le]
  have hsplit : (∫ w in a..b, f w) = (∫ w in a..(a + δ), f w) + (∫ w in (a + δ)..b, f w) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hint_full.mono_set (Set.uIcc_subset_uIcc (by simp [hab.le]) (by rw [Set.uIcc_of_le hab.le]; constructor <;> linarith)))
      (hint_full.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab.le]; constructor <;> linarith) (by simp [hab.le])))
  have hsmall : ‖∫ w in a..(a + δ), f w‖ ≤ K_f * δ := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ) (C := K_f)
      fun w hw => by
        rw [Set.uIoc_of_le (by linarith)] at hw
        have hmem : w ∈ Set.Icc a b := ⟨hw.1.le, by linarith [hw.2]⟩
        exact (hMf w hmem).trans (by dsimp [K_f]; linarith [le_max_left M_f 0])
    have hlen : |a + δ - a| = δ := by rw [add_sub_cancel_left, abs_of_pos hδ0]
    rwa [hlen] at hb
  have hKδ : K_f * δ ≤ ε := by
    have := mul_le_mul_of_nonneg_left hδ_eps hKf_pos.le
    rwa [mul_div_cancel₀ _ hKf_pos.ne'] at this
  rw [hsplit]
  calc ‖(∫ w in a..(a + δ), f w) + (∫ w in (a + δ)..b, f w)‖
      ≤ ‖∫ w in a..(a + δ), f w‖ + ‖∫ w in (a + δ)..b, f w‖ := norm_add_le _ _
    _ ≤ K_f * δ + B := add_le_add hsmall (hbound δ hδ0 hδlt)
    _ ≤ B + ε := by linarith

private lemma fourier_Fn_zero_eq_twice (Q : Polynomial ℝ) {M : ℝ} (hM : 0 < M)
    (h1 : Q.eval 1 = 0) (h2 : Q.eval 2 = 0) {n : ℕ} (hn2M : (n : ℝ) < 2 * M) :
    let W := Real.sqrt ((2 * M) ^ 2 - (n : ℝ) ^ 2)
    𝓕 (Fn Q M n) 0 = 2 * ∫ w in (0 : ℝ)..W, Fn Q M n w := by
  intro W
  have hWsq : W ^ 2 = (2 * M) ^ 2 - (n : ℝ) ^ 2 :=
    Real.sq_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hWpos : 0 < W := Real.sqrt_pos.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsimp : (fun w : ℝ => Complex.exp ((↑(-2 * Real.pi * w * (0 : ℝ)) : ℂ) * Complex.I) • Fn Q M n w) =
      Fn Q M n := by
    ext w; simp
  rw [hsimp]
  have hsupp : ∀ w : ℝ, w ∉ Set.Ioc (-W) W → Fn Q M n w = 0 := by
    intro w hw
    have habs : W ≤ |w| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hw
      rcases hw with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hr2M : 2 * M ≤ rfun n w := by
      have hnn : 0 ≤ rfun n w := Real.sqrt_nonneg _
      have hsq : (2 * M) ^ 2 ≤ rfun n w ^ 2 := by
        rw [rfun_sq]
        have hw2 : W ^ 2 ≤ w ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ hWpos.le habs 2
        linarith [hWsq, hw2]
      nlinarith only [hsq, hnn, hM]
    have hdiv : 2 ≤ rfun n w / M := (le_div_iff₀ hM).mpr hr2M
    have hcut : cut Q (rfun n w / M) = 0 := by
      rcases eq_or_lt_of_le hdiv with heq | hlt
      · rw [← heq, cut_of_mem (by norm_num) le_rfl, h2]
      · exact cut_of_gt_two hlt
    simp [Fn, hcut]
  have h1int : (∫ w : ℝ, Fn Q M n w) = ∫ w in Set.Ioc (-W) W, Fn Q M n w := by
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp
  rw [h1int, ← intervalIntegral.integral_of_le (by linarith)]
  have hcont : Continuous (Fn Q M n) := by
    have hr : Continuous (rfun n) := Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
    exact (Complex.continuous_ofReal.comp ((cut_continuous h1 h2).comp (hr.div_const M))).mul
      (continuous_cexp2pi.comp hr)
  have hsplit : (∫ w in (-W)..W, Fn Q M n w) =
      (∫ w in (-W)..(0 : ℝ), Fn Q M n w) + (∫ w in (0 : ℝ)..W, Fn Q M n w) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have heven : (∫ w in (-W)..(0 : ℝ), Fn Q M n w) = ∫ w in (0 : ℝ)..W, Fn Q M n w := by
    have hneg := intervalIntegral.integral_comp_neg (f := Fn Q M n) (a := (0 : ℝ)) (b := W)
    rw [neg_zero] at hneg
    have heq : (∫ x in (0 : ℝ)..W, Fn Q M n (-x)) = ∫ x in (0 : ℝ)..W, Fn Q M n x := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp [Fn, rfun]
    rw [← heq, hneg]
  rw [hsplit, heven, two_mul]

private lemma fourier_Fn_zero_le_M (Q : Polynomial ℝ)
    (hQ1 : (Polynomial.X - Polynomial.C 1) ^ 2 ∣ Q)
    (hQ2 : (Polynomial.X - Polynomial.C 2) ^ 2 ∣ Q) :
    ∃ C_leM : ℝ, 0 ≤ C_leM ∧ ∀ (M : ℝ) (n : ℕ), 1 ≤ M → 1 ≤ n → (n : ℝ) ≤ M →
      ‖𝓕 (Fn Q M n) 0‖ ≤ C_leM := by
  obtain ⟨B1, hB1, hB1_le⟩ := cut_bdd (Polynomial.derivative Q)
  obtain ⟨B1sq, hB1sq, hB1sq_le⟩ := cut_sq_bound_one hQ1
  refine ⟨2 * (B1sq + B1), by positivity, fun M n hM hn hnM => ?_⟩
  have hMpos : 0 < M := by linarith
  have hQ1_0 : Q.eval 1 = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ1
  have hQ2_0 : Q.eval 2 = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ2
  have hn2M : (n : ℝ) < 2 * M := by linarith
  rw [fourier_Fn_zero_eq_twice Q hMpos hQ1_0 hQ2_0 hn2M, norm_mul,
    Complex.norm_ofNat]
  set W : ℝ := Real.sqrt ((2 * M) ^ 2 - (n : ℝ) ^ 2)
  set W1 : ℝ := Real.sqrt (M ^ 2 - (n : ℝ) ^ 2)
  have hW1_nonneg : 0 ≤ W1 := Real.sqrt_nonneg _
  have hW1_sq : W1 ^ 2 = M ^ 2 - (n : ℝ) ^ 2 :=
    Real.sq_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hW_sq : W ^ 2 = (2 * M) ^ 2 - (n : ℝ) ^ 2 :=
    Real.sq_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hW1_lt_W : W1 < W := by
    apply Real.sqrt_lt_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    nlinarith
  have hW_le_2M : W ≤ 2 * M := by
    have hsq : W ^ 2 ≤ (2 * M) ^ 2 := by rw [hW_sq]; nlinarith
    nlinarith [Real.sqrt_nonneg ((2 * M) ^ 2 - (n : ℝ) ^ 2)]
  have hcont : Continuous (Fn Q M n) := by
    have hr : Continuous (rfun n) := Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
    exact (Complex.continuous_ofReal.comp ((cut_continuous hQ1_0 hQ2_0).comp (hr.div_const M))).mul
      (continuous_cexp2pi.comp hr)
  have hzero : (∫ w in (0 : ℝ)..W1, Fn Q M n w) = 0 := by
    have hcongr : (∫ w in (0 : ℝ)..W1, Fn Q M n w) = ∫ w in (0 : ℝ)..W1, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hW1_nonneg] at hw
      have hrle : rfun n w ≤ M := by
        have hnn : 0 ≤ rfun n w := Real.sqrt_nonneg _
        have hsq : rfun n w ^ 2 ≤ M ^ 2 := by
          rw [rfun_sq]
          have : w ^ 2 ≤ W1 ^ 2 := by nlinarith [hw.1, hw.2]
          linarith
        nlinarith
      have hdiv : rfun n w / M ≤ 1 := (div_le_one hMpos).mpr hrle
      have hcut : cut Q (rfun n w / M) = 0 := by
        rcases eq_or_lt_of_le hdiv with heq | hlt
        · rw [heq, cut_of_mem le_rfl (by norm_num), hQ1_0]
        · exact cut_of_lt_one hlt
      simp [Fn, hcut]
    rw [hcongr, intervalIntegral.integral_zero]
  have hsplit : (∫ w in (0 : ℝ)..W, Fn Q M n w) = ∫ w in W1..W, Fn Q M n w := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (0 : ℝ) W1) (hcont.intervalIntegrable (μ := volume) W1 W)
    rw [hzero, zero_add] at h
    exact h.symm
  rw [hsplit]
  have hbound_half : ‖∫ w in W1..W, Fn Q M n w‖ ≤ B1sq + B1 := by
    refine norm_integral_le_of_sub_bound hW1_lt_W hcont.continuousOn fun δ hδ0 hδlt => ?_
    let u : ℝ → ℝ := fun w => cut Q (rfun n w / M) * (rfun n w / w)
    let u' : ℝ → ℝ := fun w =>
      cut (Polynomial.derivative Q) (rfun n w / M) / M -
      cut Q (rfun n w / M) * ((n : ℝ) ^ 2 / (rfun n w * w ^ 2))
    have hmem_Icc : ∀ w ∈ Set.Icc (W1 + δ) W, 0 < w ∧ M < rfun n w ∧ rfun n w ≤ 2 * M := by
      intro w hw
      have hwpos : 0 < w := by linarith [hw.1]
      have hW1lt : W1 < w := by linarith [hw.1]
      have hrgt : M < rfun n w := by
        have hsq : M ^ 2 < rfun n w ^ 2 := by
          rw [rfun_sq]; have : W1 ^ 2 < w ^ 2 := by nlinarith
          linarith
        nlinarith [rfun_pos hn w]
      have hrle : rfun n w ≤ 2 * M := by
        have hsq : rfun n w ^ 2 ≤ (2 * M) ^ 2 := by
          rw [rfun_sq]; have : w ^ 2 ≤ W ^ 2 := by nlinarith [hw.2]
          linarith
        nlinarith [rfun_pos hn w]
      exact ⟨hwpos, hrgt, hrle⟩
    have hderiv_all : ∀ w ∈ Set.uIcc (W1 + δ) W,
        HasDerivAt (fun t => (u t : ℂ) * cexp2pi (rfun n t))
          ((u' w : ℂ) * cexp2pi (rfun n w) + (2 * Real.pi * Complex.I) * Fn Q M n w) w := by
      intro w hw
      rw [Set.uIcc_of_le (by linarith)] at hw
      obtain ⟨hwpos, _, _⟩ := hmem_Icc w hw
      have hrpos : 0 < rfun n w := rfun_pos hn w
      have h1 : HasDerivAt (fun t => cut Q (rfun n t / M))
          (cut (Polynomial.derivative Q) (rfun n w / M) * (w / (M * rfun n w))) w := by
        have hd : HasDerivAt (fun t => rfun n t / M) (w / (M * rfun n w)) w :=
          ((hasDerivAt_rfun hn w).div_const M).congr_deriv (by ring)
        exact (cut_hasDerivAt hQ1 hQ2 (rfun n w / M)).comp w hd
      have h2 : HasDerivAt (fun t => rfun n t / t) (-(n : ℝ) ^ 2 / (rfun n w * w ^ 2)) w := by
        have hd := (hasDerivAt_rfun hn w).div (hasDerivAt_id' w) hwpos.ne'
        refine hd.congr_deriv ?_
        have hsq := rfun_sq n w
        field_simp [hrpos.ne', hwpos.ne']
        nlinarith
      have hu : HasDerivAt u (u' w) w := by
        refine (h1.mul h2).congr_deriv ?_
        dsimp only [u']
        field_simp [hMpos.ne', hrpos.ne', hwpos.ne']
        ring
      have hce := hasDerivAt_cexp2pi_comp (hasDerivAt_rfun hn w)
      have hprod := hu.ofReal_comp.mul hce
      refine hprod.congr_deriv ?_
      dsimp only [u, Fn]
      have hrne : (rfun n w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
      have hwne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwpos.ne'
      push_cast
      field_simp [hrne, hwne]
    have hcont_u' : ContinuousOn u' (Set.Icc (W1 + δ) W) := by
      have hr : Continuous (rfun n) := Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
      have hQ'1 : (Polynomial.derivative Q).eval 1 = 0 :=
        eval_eq_zero_of_dvd_X_sub_C_pow (by omega) (dvd_X_sub_C_pow_derivative hQ1)
      have hQ'2 : (Polynomial.derivative Q).eval 2 = 0 :=
        eval_eq_zero_of_dvd_X_sub_C_pow (by omega) (dvd_X_sub_C_pow_derivative hQ2)
      refine (((cut_continuous hQ'1 hQ'2).comp (hr.div_const M)).div_const M).continuousOn.sub ?_
      refine ((cut_continuous hQ1_0 hQ2_0).comp (hr.div_const M)).continuousOn.mul ?_
      refine continuousOn_const.div (hr.continuousOn.mul (continuousOn_id.pow 2)) ?_
      intro w hw
      exact mul_ne_zero (rfun_pos hn w).ne' (pow_ne_zero 2 (hmem_Icc w hw).1.ne')
    have hint_u' : IntervalIntegrable (fun w => (u' w : ℂ) * cexp2pi (rfun n w)) volume (W1 + δ) W := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      exact (Complex.continuous_ofReal.comp_continuousOn hcont_u').mul
        (continuous_cexp2pi.comp (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))).continuousOn
    have hint_F : IntervalIntegrable (fun w => (2 * Real.pi * Complex.I) * Fn Q M n w) volume (W1 + δ) W :=
      (continuous_const.mul hcont).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_all (hint_u'.add hint_F)
    rw [intervalIntegral.integral_add hint_u' hint_F, intervalIntegral.integral_const_mul] at hftc
    have huW : u W = 0 := by
      have hrW : rfun n W = 2 * M := by
        rw [rfun, hW_sq, show (n : ℝ) ^ 2 + ((2 * M) ^ 2 - (n : ℝ) ^ 2) = (2 * M) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
      have hdiv : rfun n W / M = 2 := by rw [hrW]; field_simp [hMpos.ne']
      simp [u, hdiv, cut_of_mem (by norm_num) le_rfl, hQ2_0]
    have hrearr : (2 * Real.pi * Complex.I) * (∫ w in (W1 + δ)..W, Fn Q M n w) =
        -(u (W1 + δ) : ℂ) * cexp2pi (rfun n (W1 + δ)) -
          ∫ w in (W1 + δ)..W, (u' w : ℂ) * cexp2pi (rfun n w) := by
      have : (u W : ℂ) * cexp2pi (rfun n W) = 0 := by simp [huW]
      rw [this, zero_sub] at hftc
      linear_combination hftc
    -- Uniform bounds on |u(W1 + δ)| and |u'(w)|
    have hu_bd : ∀ w ∈ Set.Icc (W1 + δ) W, |u w| ≤ 2 * B1sq ∧ |u' w| ≤ (B1 + B1sq) / M := by
      intro w hw
      obtain ⟨hwpos, hrgt, hrle⟩ := hmem_Icc w hw
      have hr1 : 1 ≤ rfun n w / M := (one_le_div hMpos).mpr hrgt.le
      have hr2 : rfun n w / M ≤ 2 := (div_le_iff₀ hMpos).mpr hrle
      have ht_pos : 0 < rfun n w / M - 1 := by
        have := (one_lt_div hMpos).mpr hrgt; linarith
      have ht_le1 : rfun n w / M - 1 ≤ 1 := by linarith
      have hw2_ge : M ^ 2 * (rfun n w / M - 1) ≤ w ^ 2 := by
        have hw2 : w ^ 2 = rfun n w ^ 2 - (n : ℝ) ^ 2 := by linarith [rfun_sq n w]
        have h1 : M ^ 2 * (rfun n w / M - 1) = M * (rfun n w - M) := by field_simp [hMpos.ne']
        rw [hw2, h1]
        have hn2 : (n : ℝ) ^ 2 ≤ M ^ 2 := by nlinarith only [hnM, Nat.cast_nonneg (α := ℝ) n]
        nlinarith only [hn2, hrgt, hMpos]
      have hcut_sq := hB1sq_le (rfun n w / M) hr1 hr2
      constructor
      · have hsq_bd : |u w| ^ 2 ≤ (2 * B1sq) ^ 2 := by
          dsimp [u]
          rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < rfun n w), abs_of_pos hwpos,
            mul_pow, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hwpos 2)]
          have h1 : |cut Q (rfun n w / M)| ^ 2 ≤ B1sq ^ 2 * (rfun n w / M - 1) ^ 4 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hcut_sq 2
            simpa [mul_pow, ← pow_mul] using this
          have h2 : rfun n w ^ 2 ≤ 4 * M ^ 2 := by nlinarith only [hrle, hrgt, hMpos]
          have h3 : (rfun n w / M - 1) ^ 4 ≤ rfun n w / M - 1 := by
            have hpow3 : (rfun n w / M - 1) ^ 3 ≤ 1 := pow_le_one₀ ht_pos.le ht_le1
            have : (rfun n w / M - 1) ^ 4 = (rfun n w / M - 1) ^ 3 * (rfun n w / M - 1) := by ring
            rw [this]
            nlinarith only [hpow3, ht_pos]
          calc |cut Q (rfun n w / M)| ^ 2 * rfun n w ^ 2
              ≤ (B1sq ^ 2 * (rfun n w / M - 1) ^ 4) * (4 * M ^ 2) :=
                mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
            _ = (2 * B1sq) ^ 2 * (M ^ 2 * (rfun n w / M - 1) ^ 4) := by ring
            _ ≤ (2 * B1sq) ^ 2 * (M ^ 2 * (rfun n w / M - 1)) := by
                gcongr
            _ ≤ (2 * B1sq) ^ 2 * w ^ 2 := by gcongr
        nlinarith only [hsq_bd, abs_nonneg (u w), hB1sq]
      · have hterm1 : |cut (Polynomial.derivative Q) (rfun n w / M) / M| ≤ B1 / M := by
          rw [abs_div, abs_of_pos hMpos]
          exact div_le_div_of_nonneg_right (hB1_le _) hMpos.le
        have hterm2 : |cut Q (rfun n w / M) * ((n : ℝ) ^ 2 / (rfun n w * w ^ 2))| ≤ B1sq / M := by
          have hnn_frac : 0 ≤ (n : ℝ) ^ 2 / (rfun n w * w ^ 2) :=
            div_nonneg (sq_nonneg _) (mul_nonneg (rfun_pos hn w).le (sq_nonneg w))
          rw [abs_mul, abs_of_nonneg hnn_frac]
          have hden : M * (M ^ 2 * (rfun n w / M - 1)) ≤ rfun n w * w ^ 2 := by
            exact mul_le_mul hrgt.le hw2_ge (by positivity) (by linarith)
          have hfrac : (n : ℝ) ^ 2 / (rfun n w * w ^ 2) ≤ M ^ 2 / (M ^ 3 * (rfun n w / M - 1)) := by
            have h1 : (n : ℝ) ^ 2 / (rfun n w * w ^ 2) ≤ M ^ 2 / (rfun n w * w ^ 2) :=
              div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (mul_nonneg (rfun_pos hn w).le (sq_nonneg w))
            have h2 : M ^ 2 / (rfun n w * w ^ 2) ≤ M ^ 2 / (M ^ 3 * (rfun n w / M - 1)) := by
              refine div_le_div_of_nonneg_left (sq_nonneg M) (by positivity) ?_
              linarith
            exact h1.trans h2
          calc |cut Q (rfun n w / M)| * ((n : ℝ) ^ 2 / (rfun n w * w ^ 2))
              ≤ (B1sq * (rfun n w / M - 1) ^ 2) * (M ^ 2 / (M ^ 3 * (rfun n w / M - 1))) :=
                mul_le_mul hcut_sq hfrac hnn_frac (by positivity)
            _ = B1sq * (rfun n w / M - 1) / M := by field_simp [hMpos.ne', ht_pos.ne']
            _ ≤ B1sq * 1 / M := by gcongr
            _ = B1sq / M := by ring
        calc |u' w| ≤ |cut (Polynomial.derivative Q) (rfun n w / M) / M| +
              |cut Q (rfun n w / M) * ((n : ℝ) ^ 2 / (rfun n w * w ^ 2))| := abs_sub _ _
          _ ≤ B1 / M + B1sq / M := add_le_add hterm1 hterm2
          _ = (B1 + B1sq) / M := by ring
    have hint_bd : ‖∫ w in (W1 + δ)..W, (u' w : ℂ) * cexp2pi (rfun n w)‖ ≤ 2 * (B1 + B1sq) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun w => (u' w : ℂ) * cexp2pi (rfun n w)) (a := W1 + δ) (b := W)
        (C := (B1 + B1sq) / M) fun w hw => by
          rw [Set.uIoc_of_le (by linarith)] at hw
          rw [norm_mul, norm_cexp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact (hu_bd w ⟨hw.1.le, hw.2⟩).2
      have hlen : |W - (W1 + δ)| ≤ 2 * M := by
        rw [abs_of_nonneg (by linarith)]; linarith
      calc ‖∫ w in (W1 + δ)..W, (u' w : ℂ) * cexp2pi (rfun n w)‖
          ≤ ((B1 + B1sq) / M) * |W - (W1 + δ)| := hb
        _ ≤ ((B1 + B1sq) / M) * (2 * M) := by gcongr
        _ = 2 * (B1 + B1sq) := by field_simp [hMpos.ne']
    have huδ : ‖-(u (W1 + δ) : ℂ) * cexp2pi (rfun n (W1 + δ))‖ ≤ 2 * B1sq := by
      rw [norm_mul, norm_neg, norm_cexp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (hu_bd (W1 + δ) ⟨le_rfl, by linarith⟩).1
    have hnorm := congrArg norm hrearr
    rw [norm_mul, norm_two_pi_I] at hnorm
    have hle : 2 * Real.pi * ‖∫ w in (W1 + δ)..W, Fn Q M n w‖ ≤ 2 * B1sq + 2 * (B1 + B1sq) := by
      rw [hnorm]
      exact (norm_sub_le _ _).trans (add_le_add huδ hint_bd)
    have hpi : 6 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith only [hle, hpi, hB1, hB1sq, norm_nonneg (∫ w in (W1 + δ)..W, Fn Q M n w)]
  linarith

private lemma fresnel_subst {M : ℝ} (hM : 1 ≤ M) {n : ℕ}
    (hnM : M < (n : ℝ)) (hn2M : (n : ℝ) < 2 * M) :
    let W := Real.sqrt ((2 * M) ^ 2 - (n : ℝ) ^ 2)
    (∫ w in (0 : ℝ)..W, (((Real.sqrt (rfun n w + (n : ℝ)) / rfun n w) : ℝ) : ℂ) * cexp2pi (rfun n w)) =
      ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ) := by
  intro W
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this.le
  have hnpos : 0 < (n : ℝ) := by linarith
  have hWsq : W ^ 2 = (2 * M) ^ 2 - (n : ℝ) ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hWpos : 0 < W := Real.sqrt_pos.mpr (by nlinarith)
  have hLpos : 0 < 2 * M - (n : ℝ) := by linarith
  let Fw : ℝ → ℂ := fun w => (((Real.sqrt (rfun n w + (n : ℝ)) / rfun n w) : ℝ) : ℂ) * cexp2pi (rfun n w)
  let Fs : ℝ → ℂ := fun s => cexp2pi s / (Real.sqrt s : ℂ)
  have hFw_cont : Continuous Fw := by
    have hr : Continuous (rfun n) := Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
    refine (Complex.continuous_ofReal.comp
      ((Real.continuous_sqrt.comp (hr.add continuous_const)).div hr fun w => (rfun_pos hn1 w).ne')).mul
      (continuous_cexp2pi.comp hr)
  have hFs_int : IntervalIntegrable Fs volume 0 (2 * M - (n : ℝ)) :=
    fresnel_integrable (2 * M - (n : ℝ)) hLpos.le
  -- Prove ‖LHS - RHS‖ = 0 via le_of_forall_pos_le_add
  suffices h0 : ‖(∫ w in (0 : ℝ)..W, Fw w) - (∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), Fs s)‖ ≤ 0 by
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  set δ : ℝ := min (W / 2) (ε / 8)
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδW : δ < W := (min_le_left _ _).trans_lt (by linarith)
  have hδε : δ ≤ ε / 8 := min_le_right _ _
  let t : ℝ → ℝ := fun w => rfun n w - (n : ℝ)
  have ht_pos : ∀ w : ℝ, 0 < w → 0 < t w := fun w hw => by
    have hsq : (n : ℝ) ^ 2 < rfun n w ^ 2 := by rw [rfun_sq]; nlinarith
    have : (n : ℝ) < rfun n w := by nlinarith [rfun_pos hn1 w]
    dsimp [t]; linarith
  have ht_W : t W = 2 * M - (n : ℝ) := by
    have hrW : rfun n W = 2 * M := by
      rw [rfun, hWsq, show (n : ℝ) ^ 2 + ((2 * M) ^ 2 - (n : ℝ) ^ 2) = (2 * M) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    dsimp [t]; rw [hrW]
  have ht_le : t δ ≤ 2 * M - (n : ℝ) := by
    rw [← ht_W]
    dsimp [t]
    have : rfun n δ ≤ rfun n W := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  -- Change of variables on [δ, W] via real and imaginary parts
  have hsub_eq : (∫ w in δ..W, Fw w) = ∫ s in (t δ)..(2 * M - (n : ℝ)), Fs s := by
    have hderiv : ∀ w ∈ Set.uIcc δ W, HasDerivAt t (w / rfun n w) w := fun w _ => by
      simpa [t] using (hasDerivAt_rfun hn1 w).sub_const (n : ℝ)
    have ht'_cont : ContinuousOn (fun w : ℝ => w / rfun n w) (Set.uIcc δ W) :=
      (continuous_id.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
        fun w => (rfun_pos hn1 w).ne').continuousOn
    have hFs_cont : ContinuousOn Fs (t '' Set.uIcc δ W) := by
      have hpos_img : ∀ s ∈ t '' Set.uIcc δ W, 0 < s := by
        rintro _ ⟨w, hw, rfl⟩
        rw [Set.uIcc_of_le hδW.le] at hw
        exact ht_pos w (by linarith [hw.1])
      refine continuous_cexp2pi.continuousOn.div
        (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn ?_
      intro s hs
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos_img s hs)).ne'
    have hFw_int : IntervalIntegrable Fw volume δ W := hFw_cont.intervalIntegrable δ W
    have hFs_int_sub : IntervalIntegrable Fs volume (t δ) (2 * M - (n : ℝ)) :=
      hFs_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hLpos.le]; exact ⟨(ht_pos δ hδ0).le, ht_le⟩) (by simp [hLpos.le]))
    have hpt : ∀ w ∈ Set.uIcc δ W,
        Fw w = ((w / rfun n w : ℝ) : ℂ) * Fs (t w) := fun w hw => by
      rw [Set.uIcc_of_le hδW.le] at hw
      have hwpos : 0 < w := by linarith [hw.1]
      have htpos : 0 < t w := ht_pos w hwpos
      have hrpos : 0 < rfun n w := rfun_pos hn1 w
      have hcexp : cexp2pi (rfun n w) = cexp2pi (t w) := by
        have : rfun n w = t w + (n : ℝ) := by dsimp [t]; ring
        rw [this, cexp2pi_add, cexp2pi_nat, mul_one]
      have hrat : (w / rfun n w) / Real.sqrt (t w) = Real.sqrt (rfun n w + (n : ℝ)) / rfun n w := by
        have hwsq : w ^ 2 = t w * (rfun n w + (n : ℝ)) := by
          dsimp [t]; linarith [rfun_sq n w]
        have hsqrt_w : w = Real.sqrt (t w) * Real.sqrt (rfun n w + (n : ℝ)) := by
          rw [← Real.sqrt_mul htpos.le, ← hwsq, Real.sqrt_sq hwpos.le]
        have hsq_ne : Real.sqrt (t w) ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
        have h1 : (w / rfun n w) / Real.sqrt (t w) = w / (Real.sqrt (t w) * rfun n w) := by ring
        rw [h1]
        have h2 : w / (Real.sqrt (t w) * rfun n w) =
            (Real.sqrt (t w) * Real.sqrt (rfun n w + (n : ℝ))) / (Real.sqrt (t w) * rfun n w) :=
          congrArg (fun x => x / (Real.sqrt (t w) * rfun n w)) hsqrt_w
        rw [h2, mul_div_mul_left _ _ hsq_ne]
      simp only [Fw, Fs, hcexp]
      have hcast : ((w / rfun n w : ℝ) : ℂ) * (cexp2pi (t w) / (Real.sqrt (t w) : ℂ)) =
          (((w / rfun n w) / Real.sqrt (t w) : ℝ) : ℂ) * cexp2pi (t w) := by
        push_cast; ring
      rw [hcast, hrat]
    have hre_cov := intervalIntegral.integral_comp_mul_deriv' hderiv ht'_cont
      (Complex.continuous_re.comp_continuousOn hFs_cont)
    have him_cov := intervalIntegral.integral_comp_mul_deriv' hderiv ht'_cont
      (Complex.continuous_im.comp_continuousOn hFs_cont)
    rw [ht_W] at hre_cov him_cov
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hFw_int,
        ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hFs_int_sub]
      change (∫ w in δ..W, (Fw w).re) = ∫ s in (t δ)..(2 * M - (n : ℝ)), (Complex.re ∘ Fs) s
      rw [← hre_cov]
      refine intervalIntegral.integral_congr fun w hw => ?_
      simp only [Function.comp_apply, hpt w hw, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hFw_int,
        ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hFs_int_sub]
      change (∫ w in δ..W, (Fw w).im) = ∫ s in (t δ)..(2 * M - (n : ℝ)), (Complex.im ∘ Fs) s
      rw [← him_cov]
      refine intervalIntegral.integral_congr fun w hw => ?_
      simp only [Function.comp_apply, hpt w hw, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_comm]
  -- Split [0, W] at δ and [0, 2M - n] at t δ
  have hsp1 : (∫ w in (0 : ℝ)..W, Fw w) = (∫ w in (0 : ℝ)..δ, Fw w) + (∫ w in δ..W, Fw w) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hFw_cont.intervalIntegrable (0 : ℝ) δ) (hFw_cont.intervalIntegrable δ W)
  have hsp2 : (∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), Fs s) =
      (∫ s in (0 : ℝ)..(t δ), Fs s) + (∫ s in (t δ)..(2 * M - (n : ℝ)), Fs s) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (fresnel_integrable (t δ) (ht_pos δ hδ0).le)
      (hFs_int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hLpos.le]; exact ⟨(ht_pos δ hδ0).le, ht_le⟩) (by simp [hLpos.le])))
  rw [hsp1, hsp2, hsub_eq, add_sub_add_right_eq_sub]
  -- Bound both small tails
  have htail1 : ‖∫ w in (0 : ℝ)..δ, Fw w‖ ≤ 2 * δ := by
    have hb : ‖∫ w in (0 : ℝ)..δ, Fw w‖ ≤ 2 * |δ - (0 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun w hw => ?_
      rw [Set.uIoc_of_le hδ0.le] at hw
      simp only [Fw, norm_mul, norm_cexp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hrpos : 0 < rfun n w := rfun_pos hn1 w
      have hrM : 1 ≤ rfun n w := by
        have := nat_le_rfun n w; linarith
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hrpos]
      rw [div_le_iff₀ hrpos]
      have hsq : Real.sqrt (rfun n w + (n : ℝ)) ≤ 2 * rfun n w := by
        have : rfun n w + (n : ℝ) ≤ (2 * rfun n w) ^ 2 := by
          have := nat_le_rfun n w; nlinarith
        calc Real.sqrt (rfun n w + (n : ℝ)) ≤ Real.sqrt ((2 * rfun n w) ^ 2) := Real.sqrt_le_sqrt this
          _ = 2 * rfun n w := Real.sqrt_sq (by linarith)
      exact hsq
    rwa [sub_zero, abs_of_pos hδ0] at hb
  have htail2 : ‖∫ s in (0 : ℝ)..(t δ), Fs s‖ ≤ 2 * δ := by
    have hbound : ‖∫ s in (0 : ℝ)..(t δ), Fs s‖ ≤ ∫ s in (0 : ℝ)..(t δ), (Real.sqrt s)⁻¹ := by
      refine intervalIntegral.norm_integral_le_of_norm_le (ht_pos δ hδ0).le ?_ ?_
      · exact Filter.Eventually.of_forall fun s _ => by
          simp only [Fs, norm_div, norm_cexp2pi, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg s), one_div, le_rfl]
      · have hrpow : IntervalIntegrable (fun s : ℝ => s ^ (-1 / 2 : ℝ)) volume 0 (t δ) :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        refine hrpow.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le (ht_pos δ hδ0).le] at hs
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.1.le]
        congr 1; ring
    rw [integral_inv_sqrt 0 (t δ) le_rfl (ht_pos δ hδ0).le, Real.sqrt_zero, mul_zero, sub_zero] at hbound
    have ht_le_d2 : t δ ≤ δ ^ 2 := by
      have h1 : t δ * (rfun n δ + (n : ℝ)) = δ ^ 2 := by dsimp [t]; linarith [rfun_sq n δ]
      have h2 : 1 ≤ rfun n δ + (n : ℝ) := by linarith [rfun_pos hn1 δ]
      nlinarith [ht_pos δ hδ0]
    have hsq : Real.sqrt (t δ) ≤ δ := by
      calc Real.sqrt (t δ) ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt ht_le_d2
        _ = δ := Real.sqrt_sq hδ0.le
    linarith
  calc ‖(∫ w in (0 : ℝ)..δ, Fw w) - (∫ s in (0 : ℝ)..(t δ), Fs s)‖
      ≤ ‖∫ w in (0 : ℝ)..δ, Fw w‖ + ‖∫ s in (0 : ℝ)..(t δ), Fs s‖ := norm_sub_le _ _
    _ ≤ 2 * δ + 2 * δ := add_le_add htail1 htail2
    _ ≤ ε := by linarith

private lemma gt_M_hasDerivAt_sqrt_div {n : ℕ} (hn1 : 1 ≤ n) {w : ℝ} (hwpos : 0 < w) :
    HasDerivAt (fun t => Real.sqrt (rfun n t + (n : ℝ)) / t)
      (-(Real.sqrt (rfun n w + (n : ℝ)) ^ 3) / (2 * rfun n w * w ^ 2)) w := by
  have hrpos : 0 < rfun n w := rfun_pos hn1 w
  have hrn_pos : 0 < rfun n w + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsq_pos : 0 < Real.sqrt (rfun n w + (n : ℝ)) := Real.sqrt_pos.mpr hrn_pos
  have hsqd : HasDerivAt (fun t => Real.sqrt (rfun n t + (n : ℝ)))
      ((w / rfun n w) / (2 * Real.sqrt (rfun n w + (n : ℝ)))) w :=
    ((Real.hasDerivAt_sqrt hrn_pos.ne').comp w ((hasDerivAt_rfun hn1 w).add_const (n : ℝ))).congr_deriv (by ring)
  have hd := hsqd.div (hasDerivAt_id' w) hwpos.ne'
  refine hd.congr_deriv ?_
  have hsq2 : Real.sqrt (rfun n w + (n : ℝ)) ^ 2 = rfun n w + (n : ℝ) := Real.sq_sqrt hrn_pos.le
  have hsq3 : Real.sqrt (rfun n w + (n : ℝ)) ^ 3 = (rfun n w + (n : ℝ)) * Real.sqrt (rfun n w + (n : ℝ)) := by
    rw [pow_succ, hsq2]
  have hw2 : w ^ 2 = rfun n w ^ 2 - (n : ℝ) ^ 2 := by linarith [rfun_sq n w]
  rw [hsq3]
  field_simp [hsq_pos.ne', hrpos.ne', hwpos.ne']
  ring_nf
  simp only [hsq2, hw2]
  ring

private lemma gt_M_hvW_bd (Q : Polynomial ℝ) {M B2sq : ℝ} {n : ℕ}
    (hM : 1 ≤ M) (hnM : M < (n : ℝ)) (hn2M : (n : ℝ) < 2 * M)
    (hB2sq_le : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → |cut Q u| ≤ B2sq * (2 - u) ^ 2) :
    let W := Real.sqrt ((2 * M) ^ 2 - (n : ℝ) ^ 2)
    |(0 - cut Q ((n : ℝ) / M) * (n : ℝ) / Real.sqrt ((n : ℝ) + (n : ℝ))) *
      (Real.sqrt (2 * M + (n : ℝ)) / W)| ≤ B2sq := by
  intro W
  have hMpos : 0 < M := by linarith
  have hnpos : 0 < (n : ℝ) := by linarith
  have hW_fact : W = Real.sqrt (2 * M - (n : ℝ)) * Real.sqrt (2 * M + (n : ℝ)) := by
    rw [← Real.sqrt_mul (by linarith)]
    dsimp only [W]
    congr 1; ring
  have hvW_eq : |(0 - cut Q ((n : ℝ) / M) * (n : ℝ) / Real.sqrt ((n : ℝ) + (n : ℝ))) *
      (Real.sqrt (2 * M + (n : ℝ)) / W)| =
      |cut Q ((n : ℝ) / M)| * (n : ℝ) / (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * M - (n : ℝ))) := by
    rw [zero_sub, hW_fact]
    have h2n : (n : ℝ) + (n : ℝ) = 2 * (n : ℝ) := by ring
    rw [h2n]
    simp only [abs_mul, abs_neg, abs_div, abs_of_pos hnpos, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hne1 : Real.sqrt (2 * M + (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hne2 : Real.sqrt (2 * M - (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hne3 : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hne1, hne2, hne3]
  rw [hvW_eq]
  have hcut2 := hB2sq_le ((n : ℝ) / M) ((one_le_div hMpos).mpr hnM.le) ((div_le_iff₀ hMpos).mpr hn2M.le)
  have hsub_eq : 2 - (n : ℝ) / M = (2 * M - (n : ℝ)) / M := by field_simp [hMpos.ne']
  rw [hsub_eq] at hcut2
  have hsq2n : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by linarith)
  have hsq2M : Real.sqrt (2 * M - (n : ℝ)) ^ 2 = 2 * M - (n : ℝ) := Real.sq_sqrt (by linarith)
  have hle_M : Real.sqrt (2 * M - (n : ℝ)) ≤ Real.sqrt M := Real.sqrt_le_sqrt (by linarith)
  have hrat_n : (n : ℝ) / Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt M := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith)), mul_comm]
    have hsq : (n : ℝ) ^ 2 ≤ (Real.sqrt (2 * (n : ℝ)) * Real.sqrt M) ^ 2 := by
      rw [mul_pow, hsq2n, Real.sq_sqrt hMpos.le]
      nlinarith only [hn2M, hnpos]
    have hprod : 0 ≤ Real.sqrt (2 * (n : ℝ)) * Real.sqrt M :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith only [hsq, hnpos, hprod]
  have hrat_2M : ((2 * M - (n : ℝ)) / M) ^ 2 / Real.sqrt (2 * M - (n : ℝ)) ≤ 1 / Real.sqrt M := by
    have hpos1 : 0 < Real.sqrt (2 * M - (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    have hpos2 : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
    rw [div_le_div_iff₀ hpos1 hpos2]
    have h1 : (2 * M - (n : ℝ)) ^ 2 * Real.sqrt M ≤ M ^ 2 * Real.sqrt (2 * M - (n : ℝ)) := by
      have h3 : (2 * M - (n : ℝ)) * Real.sqrt (2 * M - (n : ℝ)) ≤ M * Real.sqrt M :=
        mul_le_mul (by linarith) hle_M hpos1.le hMpos.le
      have h4 : (2 * M - (n : ℝ)) ^ 2 * Real.sqrt M =
          Real.sqrt (2 * M - (n : ℝ)) * ((2 * M - (n : ℝ)) * Real.sqrt (2 * M - (n : ℝ)) * Real.sqrt M) := by
        calc (2 * M - (n : ℝ)) ^ 2 * Real.sqrt M
            = (2 * M - (n : ℝ)) * Real.sqrt (2 * M - (n : ℝ)) ^ 2 * Real.sqrt M := by rw [hsq2M]; ring
          _ = Real.sqrt (2 * M - (n : ℝ)) * ((2 * M - (n : ℝ)) * Real.sqrt (2 * M - (n : ℝ)) * Real.sqrt M) := by ring
      have h5 : (2 * M - (n : ℝ)) * Real.sqrt (2 * M - (n : ℝ)) * Real.sqrt M ≤ M ^ 2 := by
        calc _ ≤ (M * Real.sqrt M) * Real.sqrt M := by gcongr
          _ = M * Real.sqrt M ^ 2 := by ring
          _ = M ^ 2 := by rw [Real.sq_sqrt hMpos.le]; ring
      rw [h4, mul_comm (M ^ 2)]
      exact mul_le_mul_of_nonneg_left h5 hpos1.le
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hMpos 2)]
    linarith only [h1]
  have hB2sq_nn : 0 ≤ B2sq := by
    have h0 := hB2sq_le (3 / 2) (by norm_num) (by norm_num)
    nlinarith only [h0, abs_nonneg (cut Q (3 / 2))]
  calc |cut Q ((n : ℝ) / M)| * (n : ℝ) / (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * M - (n : ℝ)))
      = |cut Q ((n : ℝ) / M)| / Real.sqrt (2 * M - (n : ℝ)) * ((n : ℝ) / Real.sqrt (2 * (n : ℝ))) := by ring
    _ ≤ (B2sq * ((2 * M - (n : ℝ)) / M) ^ 2 / Real.sqrt (2 * M - (n : ℝ))) * Real.sqrt M := by
        refine mul_le_mul ?_ hrat_n (by positivity) (by positivity)
        exact div_le_div_of_nonneg_right hcut2 (Real.sqrt_nonneg _)
    _ = B2sq * (((2 * M - (n : ℝ)) / M) ^ 2 / Real.sqrt (2 * M - (n : ℝ))) * Real.sqrt M := by ring
    _ ≤ B2sq * (1 / Real.sqrt M) * Real.sqrt M := by gcongr
    _ = B2sq := by field_simp [(Real.sqrt_pos.mpr hMpos).ne']

private lemma fourier_Fn_zero_gt_M (Q : Polynomial ℝ)
    (hQ1 : (Polynomial.X - Polynomial.C 1) ^ 2 ∣ Q)
    (hQ2 : (Polynomial.X - Polynomial.C 2) ^ 2 ∣ Q) :
    ∃ C_gtM : ℝ, 0 ≤ C_gtM ∧ ∀ (M : ℝ) (n : ℕ), 1 ≤ M → M < (n : ℝ) → (n : ℝ) < 2 * M →
      ‖𝓕 (Fn Q M n) 0 -
        ((cut Q ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
          (∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ))‖ ≤ C_gtM := by
  obtain ⟨B0, hB0, hB0_le⟩ := cut_bdd Q
  obtain ⟨B1, hB1, hB1_le⟩ := cut_bdd (Polynomial.derivative Q)
  obtain ⟨B2sq, hB2sq, hB2sq_le⟩ := cut_sq_bound_two hQ2
  let C_g : ℝ := 2 * B1 + 2 * B0
  refine ⟨B2sq + 8 * C_g, by positivity, fun M n hM hnM hn2M => ?_⟩
  have hMpos : 0 < M := by linarith
  have hnpos : 0 < (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this.le
  have hQ1_0 : Q.eval 1 = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ1
  have hQ2_0 : Q.eval 2 = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hQ2
  set W : ℝ := Real.sqrt ((2 * M) ^ 2 - (n : ℝ) ^ 2)
  have hWsq : W ^ 2 = (2 * M) ^ 2 - (n : ℝ) ^ 2 := Real.sq_sqrt (by nlinarith)
  have hWpos : 0 < W := Real.sqrt_pos.mpr (by nlinarith)
  have hW_le_2M : W ≤ 2 * M := by
    have : W ^ 2 ≤ (2 * M) ^ 2 := by rw [hWsq]; nlinarith
    nlinarith
  let g : ℝ → ℝ := fun r => cut Q (r / M) * r / Real.sqrt (r + (n : ℝ))
  let g' : ℝ → ℝ := fun r =>
    (cut (Polynomial.derivative Q) (r / M) / M) * (r / Real.sqrt (r + (n : ℝ))) +
    cut Q (r / M) * ((r + 2 * (n : ℝ)) / (2 * Real.sqrt (r + (n : ℝ)) ^ 3))
  have hgn2 : 2 * g (n : ℝ) = cut Q ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) := by
    dsimp [g]
    have h2n : (n : ℝ) + (n : ℝ) = 2 * (n : ℝ) := by ring
    rw [h2n]
    have hsqpos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    have hmul : Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) = 2 * (n : ℝ) :=
      Real.mul_self_sqrt (by linarith)
    rw [mul_div_assoc', div_eq_iff hsqpos.ne']
    calc 2 * (cut Q ((n : ℝ) / M) * (n : ℝ))
        = cut Q ((n : ℝ) / M) * (2 * (n : ℝ)) := by ring
      _ = cut Q ((n : ℝ) / M) * (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ))) := by rw [hmul]
      _ = cut Q ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) := by ring
  rw [fourier_Fn_zero_eq_twice Q hMpos hQ1_0 hQ2_0 hn2M, ← fresnel_subst hM hnM hn2M, ← hgn2]
  -- Combine into 2 * ∫_0^W rem(w) dw
  let rem : ℝ → ℂ := fun w =>
    (((g (rfun n w) - g (n : ℝ)) * (Real.sqrt (rfun n w + (n : ℝ)) / rfun n w) : ℝ) : ℂ) *
      cexp2pi (rfun n w)
  have hcont_r : Continuous (rfun n) := Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  have hcont_F : Continuous (Fn Q M n) :=
    (Complex.continuous_ofReal.comp ((cut_continuous hQ1_0 hQ2_0).comp (hcont_r.div_const M))).mul
      (continuous_cexp2pi.comp hcont_r)
  have hcont_sub : Continuous (fun w => (((Real.sqrt (rfun n w + (n : ℝ)) / rfun n w) : ℝ) : ℂ) *
      cexp2pi (rfun n w)) :=
    (Complex.continuous_ofReal.comp
      ((Real.continuous_sqrt.comp (hcont_r.add continuous_const)).div hcont_r
        fun w => (rfun_pos hn1 w).ne')).mul (continuous_cexp2pi.comp hcont_r)
  have hdiff_eq : 2 * (∫ w in (0 : ℝ)..W, Fn Q M n w) -
      ((2 * g (n : ℝ) : ℝ) : ℂ) *
        (∫ w in (0 : ℝ)..W, (((Real.sqrt (rfun n w + (n : ℝ)) / rfun n w) : ℝ) : ℂ) * cexp2pi (rfun n w)) =
      2 * ∫ w in (0 : ℝ)..W, rem w := by
    have hcm : (g (n : ℝ) : ℂ) * (∫ w in (0 : ℝ)..W,
        (((Real.sqrt (rfun n w + (n : ℝ)) / rfun n w) : ℝ) : ℂ) * cexp2pi (rfun n w)) =
        ∫ w in (0 : ℝ)..W, (g (n : ℝ) : ℂ) *
          ((((Real.sqrt (rfun n w + (n : ℝ)) / rfun n w) : ℝ) : ℂ) * cexp2pi (rfun n w)) :=
      (intervalIntegral.integral_const_mul _ _).symm
    have hcont_g : Continuous (fun w => (g (n : ℝ) : ℂ) *
        ((((Real.sqrt (rfun n w + (n : ℝ)) / rfun n w) : ℝ) : ℂ) * cexp2pi (rfun n w))) :=
      continuous_const.mul hcont_sub
    rw [show ((2 * g (n : ℝ) : ℝ) : ℂ) = 2 * (g (n : ℝ) : ℂ) by push_cast; ring, mul_assoc, hcm,
      ← mul_sub, ← intervalIntegral.integral_sub (hcont_F.intervalIntegrable (μ := volume) (0 : ℝ) W)
        (hcont_g.intervalIntegrable (μ := volume) (0 : ℝ) W)]
    congr 1
    refine intervalIntegral.integral_congr fun w _ => ?_
    have hrpos : 0 < rfun n w := rfun_pos hn1 w
    have hrn_pos : 0 < Real.sqrt (rfun n w + (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    simp only [Fn, rem, g]
    push_cast
    have hrne : (rfun n w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    have hsqne : (Real.sqrt (rfun n w + (n : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
    field_simp [hrne, hsqne]
  rw [hdiff_eq, norm_mul, Complex.norm_ofNat]
  -- Derivative & MVT bound for g on [n, 2M]
  have hg_deriv : ∀ r : ℝ, 0 < r + (n : ℝ) → HasDerivAt g (g' r) r := fun r hrn => by
    have h1 : HasDerivAt (fun t => cut Q (t / M)) (cut (Polynomial.derivative Q) (r / M) / M) r := by
      have hd : HasDerivAt (fun t => t / M) (1 / M) r := (hasDerivAt_id' r).div_const M
      have hc := (cut_hasDerivAt hQ1 hQ2 (r / M)).comp r hd
      exact hc.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => t / Real.sqrt (t + (n : ℝ)))
        ((r + 2 * (n : ℝ)) / (2 * Real.sqrt (r + (n : ℝ)) ^ 3)) r := by
      have hsq : HasDerivAt (fun t => Real.sqrt (t + (n : ℝ))) (1 / (2 * Real.sqrt (r + (n : ℝ)))) r :=
        ((Real.hasDerivAt_sqrt hrn.ne').comp r ((hasDerivAt_id' r).add_const (n : ℝ))).congr_deriv (by ring)
      have hd := (hasDerivAt_id' r).div hsq (Real.sqrt_pos.mpr hrn).ne'
      refine hd.congr_deriv ?_
      have hsq2 : Real.sqrt (r + (n : ℝ)) ^ 2 = r + (n : ℝ) := Real.sq_sqrt hrn.le
      have hsqne : Real.sqrt (r + (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hrn).ne'
      field_simp [hsqne]
      nlinarith only [hsq2]
    have hmul : HasDerivAt (fun t => cut Q (t / M) * (t / Real.sqrt (t + (n : ℝ)))) (g' r) r := by
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [g']
    have hfun : g = fun t => cut Q (t / M) * (t / Real.sqrt (t + (n : ℝ))) := by
      ext t; dsimp [g]; ring
    rwa [hfun]
  have hg'_bd : ∀ r ∈ Set.Icc (n : ℝ) (2 * M), |g' r| ≤ C_g / Real.sqrt M := by
    intro r hr
    have hrpos : 0 < r := by linarith [hr.1, hnpos]
    have hrn : 2 * M ≤ r + (n : ℝ) := by linarith [hr.1]
    have hsq_ge : Real.sqrt M ≤ Real.sqrt (r + (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have hsq_pos : 0 < Real.sqrt (r + (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    have hsqM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
    have h1 : |(cut (Polynomial.derivative Q) (r / M) / M) * (r / Real.sqrt (r + (n : ℝ)))| ≤
        2 * B1 / Real.sqrt M := by
      rw [abs_mul, abs_div, abs_of_pos hMpos, abs_div, abs_of_pos hrpos,
        abs_of_pos hsq_pos]
      have hr_rat : r / Real.sqrt (r + (n : ℝ)) ≤ 2 * M / Real.sqrt M :=
        div_le_div₀ (by linarith) hr.2 hsqM_pos hsq_ge
      calc |cut (Polynomial.derivative Q) (r / M)| / M * (r / Real.sqrt (r + (n : ℝ)))
          ≤ (B1 / M) * (2 * M / Real.sqrt M) :=
            mul_le_mul (div_le_div_of_nonneg_right (hB1_le _) hMpos.le) hr_rat (by positivity) (by positivity)
        _ = 2 * B1 / Real.sqrt M := by field_simp [hMpos.ne', hsqM_pos.ne']
    have h2 : |cut Q (r / M) * ((r + 2 * (n : ℝ)) / (2 * Real.sqrt (r + (n : ℝ)) ^ 3))| ≤
        2 * B0 / Real.sqrt M := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r + 2 * (n : ℝ)) / (2 * Real.sqrt (r + (n : ℝ)) ^ 3))]
      have hnum : r + 2 * (n : ℝ) ≤ 6 * M := by linarith [hr.2]
      have hsq2 : Real.sqrt (r + (n : ℝ)) ^ 2 = r + (n : ℝ) := Real.sq_sqrt (by linarith)
      have hden : 4 * M * Real.sqrt M ≤ 2 * Real.sqrt (r + (n : ℝ)) ^ 3 := by
        have h3 : Real.sqrt (r + (n : ℝ)) ^ 3 = (r + (n : ℝ)) * Real.sqrt (r + (n : ℝ)) := by
          rw [pow_succ, hsq2]
        rw [h3]
        nlinarith only [hrn, hsq_ge, hsqM_pos, hMpos]
      have hrat : (r + 2 * (n : ℝ)) / (2 * Real.sqrt (r + (n : ℝ)) ^ 3) ≤ 2 / Real.sqrt M := by
        rw [div_le_div_iff₀ (by positivity) hsqM_pos]
        calc (r + 2 * (n : ℝ)) * Real.sqrt M ≤ (6 * M) * Real.sqrt M :=
              mul_le_mul_of_nonneg_right hnum hsqM_pos.le
          _ ≤ 2 * (4 * M * Real.sqrt M) := by nlinarith only [hMpos, hsqM_pos]
          _ ≤ 2 * (2 * Real.sqrt (r + (n : ℝ)) ^ 3) := by linarith only [hden]
      calc |cut Q (r / M)| * ((r + 2 * (n : ℝ)) / (2 * Real.sqrt (r + (n : ℝ)) ^ 3))
          ≤ B0 * (2 / Real.sqrt M) := mul_le_mul (hB0_le _) hrat (by positivity) hB0
        _ = 2 * B0 / Real.sqrt M := by ring
    calc |g' r| ≤ |(cut (Polynomial.derivative Q) (r / M) / M) * (r / Real.sqrt (r + (n : ℝ)))| +
          |cut Q (r / M) * ((r + 2 * (n : ℝ)) / (2 * Real.sqrt (r + (n : ℝ)) ^ 3))| := abs_add_le _ _
      _ ≤ 2 * B1 / Real.sqrt M + 2 * B0 / Real.sqrt M := add_le_add h1 h2
      _ = C_g / Real.sqrt M := by dsimp [C_g]; ring
  have hg_mvt : ∀ r ∈ Set.Icc (n : ℝ) (2 * M), |g r - g (n : ℝ)| ≤ (C_g / Real.sqrt M) * (r - (n : ℝ)) := by
    intro r hr
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := g') (s := Set.Icc (n : ℝ) (2 * M)) (C := C_g / Real.sqrt M)
      (fun x hx => (hg_deriv x (by linarith [hx.1])).hasDerivWithinAt)
      (fun x hx => by simpa [Real.norm_eq_abs] using hg'_bd x hx)
      (convex_Icc _ _) ⟨le_rfl, hn2M.le⟩ hr
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.1)] using hnorm
  -- Bound ‖∫_0^W rem w‖ using norm_integral_le_of_sub_bound + FTC on [δ, W]
  have hcont_rem : Continuous rem := by
    have hg_cont : ContinuousOn g (Set.Ici 0) := by
      refine (((cut_continuous hQ1_0 hQ2_0).comp (continuous_id.div_const M)).mul continuous_id).continuousOn.div
        (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn ?_
      intro r hr
      exact (Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp hr, hnpos])).ne'
    have hg_r : Continuous (fun w => g (rfun n w)) := by
      rw [continuous_iff_continuousAt]
      intro w
      have hw0 : rfun n w ∈ Set.Ioi (0 : ℝ) := rfun_pos hn1 w
      exact (hg_cont.continuousAt (Ici_mem_nhds hw0)).comp hcont_r.continuousAt
    exact (Complex.continuous_ofReal.comp ((hg_r.sub continuous_const).mul
      ((Real.continuous_sqrt.comp (hcont_r.add continuous_const)).div hcont_r
        fun w => (rfun_pos hn1 w).ne'))).mul (continuous_cexp2pi.comp hcont_r)
  have hrem_bd : ‖∫ w in (0 : ℝ)..W, rem w‖ ≤ (B2sq + 8 * C_g) / 2 := by
    refine norm_integral_le_of_sub_bound hWpos hcont_rem.continuousOn fun δ hδ0 hδlt => ?_
    let v : ℝ → ℝ := fun w => (g (rfun n w) - g (n : ℝ)) * (Real.sqrt (rfun n w + (n : ℝ)) / w)
    let v' : ℝ → ℝ := fun w =>
      (Real.sqrt (rfun n w + (n : ℝ)) / rfun n w) *
        (g' (rfun n w) - (g (rfun n w) - g (n : ℝ)) / (2 * (rfun n w - (n : ℝ))))
    have hmem_Icc : ∀ w ∈ Set.Icc δ W, 0 < w ∧ (n : ℝ) < rfun n w ∧ rfun n w ≤ 2 * M := by
      intro w hw
      have hwpos : 0 < w := by linarith [hw.1]
      have hrgt : (n : ℝ) < rfun n w := by
        have : (n : ℝ) ^ 2 < rfun n w ^ 2 := by rw [rfun_sq]; nlinarith
        nlinarith [rfun_pos hn1 w]
      have hrle : rfun n w ≤ 2 * M := by
        have : rfun n w ^ 2 ≤ (2 * M) ^ 2 := by rw [rfun_sq]; nlinarith [hw.2, hWsq]
        nlinarith [rfun_pos hn1 w]
      exact ⟨hwpos, hrgt, hrle⟩
    have hv_deriv : ∀ w ∈ Set.uIcc δ W,
        HasDerivAt (fun t => (v t : ℂ) * cexp2pi (rfun n t))
          ((v' w : ℂ) * cexp2pi (rfun n w) + (2 * Real.pi * Complex.I) * rem w) w := by
      intro w hw
      rw [Set.uIcc_of_le (by linarith)] at hw
      obtain ⟨hwpos, hrgt, _⟩ := hmem_Icc w hw
      have hrpos : 0 < rfun n w := rfun_pos hn1 w
      have hrn_pos : 0 < rfun n w + (n : ℝ) := by linarith
      have hsq_pos : 0 < Real.sqrt (rfun n w + (n : ℝ)) := Real.sqrt_pos.mpr hrn_pos
      have h1 : HasDerivAt (fun t => g (rfun n t) - g (n : ℝ)) (g' (rfun n w) * (w / rfun n w)) w := by
        exact ((hg_deriv (rfun n w) hrn_pos).comp w (hasDerivAt_rfun hn1 w)).sub_const _
      have h2 := gt_M_hasDerivAt_sqrt_div hn1 hwpos
      have hv : HasDerivAt v (v' w) w := by
        refine (h1.mul h2).congr_deriv ?_
        dsimp only [v']
        have hsq2 : Real.sqrt (rfun n w + (n : ℝ)) ^ 2 = rfun n w + (n : ℝ) := Real.sq_sqrt hrn_pos.le
        have hsq3 : Real.sqrt (rfun n w + (n : ℝ)) ^ 3 = (rfun n w + (n : ℝ)) * Real.sqrt (rfun n w + (n : ℝ)) := by
          rw [pow_succ, hsq2]
        have hw2 : w ^ 2 = (rfun n w - (n : ℝ)) * (rfun n w + (n : ℝ)) := by linarith [rfun_sq n w]
        have hrsub_ne : rfun n w - (n : ℝ) ≠ 0 := by linarith
        rw [hsq3, hw2]
        field_simp [hrpos.ne', hwpos.ne', hrsub_ne, hrn_pos.ne']
        ring
      have hce := hasDerivAt_cexp2pi_comp (hasDerivAt_rfun hn1 w)
      have hprod := hv.ofReal_comp.mul hce
      refine hprod.congr_deriv ?_
      dsimp only [v, rem]
      have hrne : (rfun n w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
      have hwne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwpos.ne'
      push_cast
      field_simp [hrne, hwne]
    have hcont_v' : ContinuousOn v' (Set.Icc δ W) := by
      have hQ'1 : (Polynomial.derivative Q).eval 1 = 0 :=
        eval_eq_zero_of_dvd_X_sub_C_pow (by omega) (dvd_X_sub_C_pow_derivative hQ1)
      have hQ'2 : (Polynomial.derivative Q).eval 2 = 0 :=
        eval_eq_zero_of_dvd_X_sub_C_pow (by omega) (dvd_X_sub_C_pow_derivative hQ2)
      have hg'_cont : ContinuousOn (fun w => g' (rfun n w)) (Set.Icc δ W) := by
        dsimp [g']
        refine (((cut_continuous hQ'1 hQ'2).comp (hcont_r.div_const M)).div_const M).continuousOn.mul
          (hcont_r.continuousOn.div (Real.continuous_sqrt.comp (hcont_r.add continuous_const)).continuousOn
            fun w hw => (Real.sqrt_pos.mpr (by dsimp; linarith [(hmem_Icc w hw).2.1])).ne') |>.add ?_
        refine ((cut_continuous hQ1_0 hQ2_0).comp (hcont_r.div_const M)).continuousOn.mul ?_
        refine (hcont_r.add continuous_const).continuousOn.div
          (continuousOn_const.mul ((Real.continuous_sqrt.comp (hcont_r.add continuous_const)).pow 3).continuousOn) ?_
        intro w hw
        exact mul_ne_zero two_ne_zero (pow_ne_zero 3 (Real.sqrt_pos.mpr (by linarith [(hmem_Icc w hw).2.1])).ne')
      have hg_r_cont : ContinuousOn (fun w => g (rfun n w)) (Set.Icc δ W) := by
        dsimp [g]
        refine (((cut_continuous hQ1_0 hQ2_0).comp (hcont_r.div_const M)).mul hcont_r).continuousOn.div
          (Real.continuous_sqrt.comp (hcont_r.add continuous_const)).continuousOn ?_
        intro w hw
        exact (Real.sqrt_pos.mpr (by linarith [(hmem_Icc w hw).2.1])).ne'
      refine ((Real.continuous_sqrt.comp (hcont_r.add continuous_const)).continuousOn.div hcont_r.continuousOn
        fun w _ => (rfun_pos hn1 w).ne').mul ?_
      refine hg'_cont.sub ((hg_r_cont.sub continuousOn_const).div
        (continuousOn_const.mul (hcont_r.sub continuous_const).continuousOn) ?_)
      intro w hw
      exact mul_ne_zero two_ne_zero (by dsimp; linarith [(hmem_Icc w hw).2.1])
    have hint_v' : IntervalIntegrable (fun w => (v' w : ℂ) * cexp2pi (rfun n w)) volume δ W := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      exact (Complex.continuous_ofReal.comp_continuousOn hcont_v').mul
        (continuous_cexp2pi.comp hcont_r).continuousOn
    have hint_rem : IntervalIntegrable (fun w => (2 * Real.pi * Complex.I) * rem w) volume δ W :=
      (continuous_const.mul hcont_rem).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hv_deriv (hint_v'.add hint_rem)
    rw [intervalIntegral.integral_add hint_v' hint_rem, intervalIntegral.integral_const_mul] at hftc
    have hrearr : (2 * Real.pi * Complex.I) * (∫ w in δ..W, rem w) =
        (v W : ℂ) * cexp2pi (rfun n W) - (v δ : ℂ) * cexp2pi (rfun n δ) -
          ∫ w in δ..W, (v' w : ℂ) * cexp2pi (rfun n w) := by
      linear_combination hftc
    -- Bound |v W|, |v δ|, and |v' w|
    have hvW_bd : |v W| ≤ B2sq := by
      have hrW : rfun n W = 2 * M := by
        rw [rfun, hWsq, show (n : ℝ) ^ 2 + ((2 * M) ^ 2 - (n : ℝ) ^ 2) = (2 * M) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
      have hgW : g (rfun n W) = 0 := by
        rw [hrW]; dsimp [g]
        have h2 : 2 * M / M = 2 := by field_simp [hMpos.ne']
        rw [h2, cut_of_mem (by norm_num) le_rfl, hQ2_0, zero_mul, zero_div]
      dsimp only [v]
      rw [hgW, hrW]
      exact gt_M_hvW_bd Q hM hnM hn2M hB2sq_le
    have hvδ_bd : |v δ| ≤ 2 * C_g := by
      obtain ⟨_, hrgt, hrle⟩ := hmem_Icc δ ⟨le_rfl, by linarith⟩
      have hmvt := hg_mvt (rfun n δ) ⟨hrgt.le, hrle⟩
      dsimp [v]
      rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith)), abs_of_pos hδ0]
      have hsq_r : (rfun n δ - (n : ℝ)) * Real.sqrt (rfun n δ + (n : ℝ)) / δ =
          δ / Real.sqrt (rfun n δ + (n : ℝ)) := by
        have hw2 : δ ^ 2 = (rfun n δ - (n : ℝ)) * (rfun n δ + (n : ℝ)) := by linarith [rfun_sq n δ]
        have hsq2 : Real.sqrt (rfun n δ + (n : ℝ)) ^ 2 = rfun n δ + (n : ℝ) := Real.sq_sqrt (by linarith)
        have hmul : Real.sqrt (rfun n δ + (n : ℝ)) * Real.sqrt (rfun n δ + (n : ℝ)) = rfun n δ + (n : ℝ) :=
          Real.mul_self_sqrt (by linarith)
        rw [div_eq_div_iff hδ0.ne' (Real.sqrt_pos.mpr (by linarith : 0 < rfun n δ + (n : ℝ))).ne']
        calc (rfun n δ - (n : ℝ)) * Real.sqrt (rfun n δ + (n : ℝ)) * Real.sqrt (rfun n δ + (n : ℝ))
            = (rfun n δ - (n : ℝ)) * (Real.sqrt (rfun n δ + (n : ℝ)) * Real.sqrt (rfun n δ + (n : ℝ))) := by ring
          _ = (rfun n δ - (n : ℝ)) * (rfun n δ + (n : ℝ)) := by rw [hmul]
          _ = δ ^ 2 := hw2.symm
          _ = δ * δ := sq δ
      have hsq_ge : Real.sqrt M ≤ Real.sqrt (rfun n δ + (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      calc |g (rfun n δ) - g (n : ℝ)| * (Real.sqrt (rfun n δ + (n : ℝ)) / δ)
          ≤ ((C_g / Real.sqrt M) * (rfun n δ - (n : ℝ))) * (Real.sqrt (rfun n δ + (n : ℝ)) / δ) := by gcongr
        _ = (C_g / Real.sqrt M) * ((rfun n δ - (n : ℝ)) * Real.sqrt (rfun n δ + (n : ℝ)) / δ) := by ring
        _ = (C_g / Real.sqrt M) * (δ / Real.sqrt (rfun n δ + (n : ℝ))) := by rw [hsq_r]
        _ ≤ (C_g / Real.sqrt M) * (2 * M / Real.sqrt M) := by
            gcongr
            linarith only [hδlt, hW_le_2M]
        _ = 2 * C_g := by
            have hmul : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hMpos.le
            rw [div_mul_div_comm, hmul]
            field_simp [hMpos.ne']
    have hv'_bd : ∀ w ∈ Set.Icc δ W, |v' w| ≤ 3 * C_g / M := by
      intro w hw
      obtain ⟨_, hrgt, hrle⟩ := hmem_Icc w hw
      have h1 := hg'_bd (rfun n w) ⟨hrgt.le, hrle⟩
      have h2 := hg_mvt (rfun n w) ⟨hrgt.le, hrle⟩
      have hslope : |(g (rfun n w) - g (n : ℝ)) / (2 * (rfun n w - (n : ℝ)))| ≤ C_g / (2 * Real.sqrt M) := by
        rw [abs_div, abs_of_pos (by linarith : 0 < 2 * (rfun n w - (n : ℝ))),
          div_le_iff₀ (by linarith)]
        calc |g (rfun n w) - g (n : ℝ)| ≤ (C_g / Real.sqrt M) * (rfun n w - (n : ℝ)) := h2
          _ = C_g / (2 * Real.sqrt M) * (2 * (rfun n w - (n : ℝ))) := by ring
      have hfac : Real.sqrt (rfun n w + (n : ℝ)) / rfun n w ≤ 2 / Real.sqrt M := by
        have hnum : Real.sqrt (rfun n w + (n : ℝ)) ≤ 2 * Real.sqrt M := by
          have : rfun n w + (n : ℝ) ≤ (2 * Real.sqrt M) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hMpos.le]; linarith
          calc Real.sqrt (rfun n w + (n : ℝ)) ≤ Real.sqrt ((2 * Real.sqrt M) ^ 2) := Real.sqrt_le_sqrt this
            _ = 2 * Real.sqrt M := Real.sqrt_sq (by positivity)
        have hden : M ≤ rfun n w := by linarith
        calc Real.sqrt (rfun n w + (n : ℝ)) / rfun n w
            ≤ (2 * Real.sqrt M) / M := div_le_div₀ (by positivity) hnum hMpos hden
          _ = 2 / Real.sqrt M := by
              have hmul : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hMpos.le
              calc (2 * Real.sqrt M) / M
                  = (2 * Real.sqrt M) / (Real.sqrt M * Real.sqrt M) :=
                    congrArg ((2 * Real.sqrt M) / ·) hmul.symm
                _ = 2 / Real.sqrt M :=
                    mul_div_mul_right 2 (Real.sqrt M) (Real.sqrt_pos.mpr hMpos).ne'
      dsimp [v']
      rw [abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (rfun_pos hn1 w).le)]
      have hsum : |g' (rfun n w) - (g (rfun n w) - g (n : ℝ)) / (2 * (rfun n w - (n : ℝ)))| ≤
          3 * C_g / (2 * Real.sqrt M) := by
        calc _ ≤ |g' (rfun n w)| + |(g (rfun n w) - g (n : ℝ)) / (2 * (rfun n w - (n : ℝ)))| := abs_sub _ _
          _ ≤ C_g / Real.sqrt M + C_g / (2 * Real.sqrt M) := add_le_add h1 hslope
          _ = 3 * C_g / (2 * Real.sqrt M) := by ring
      calc _ ≤ (2 / Real.sqrt M) * (3 * C_g / (2 * Real.sqrt M)) :=
          mul_le_mul hfac hsum (abs_nonneg _) (by positivity)
        _ = 3 * C_g / M := by
            have hmul : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hMpos.le
            rw [div_mul_div_comm, show Real.sqrt M * (2 * Real.sqrt M) = 2 * (Real.sqrt M * Real.sqrt M) by ring, hmul]
            ring
    have hint_bd : ‖∫ w in δ..W, (v' w : ℂ) * cexp2pi (rfun n w)‖ ≤ 6 * C_g := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun w => (v' w : ℂ) * cexp2pi (rfun n w)) (a := δ) (b := W)
        (C := 3 * C_g / M) fun w hw => by
          rw [Set.uIoc_of_le (by linarith)] at hw
          rw [norm_mul, norm_cexp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hv'_bd w ⟨hw.1.le, hw.2⟩
      have hlen : |W - δ| ≤ 2 * M := by rw [abs_of_nonneg (by linarith)]; linarith
      calc _ ≤ (3 * C_g / M) * |W - δ| := hb
        _ ≤ (3 * C_g / M) * (2 * M) := by gcongr
        _ = 6 * C_g := by field_simp [hMpos.ne']; ring
    have hnorm := congrArg norm hrearr
    rw [norm_mul, norm_two_pi_I] at hnorm
    have hle : 2 * Real.pi * ‖∫ w in δ..W, rem w‖ ≤ B2sq + 2 * C_g + 6 * C_g := by
      rw [hnorm]
      have h1 : ‖(v W : ℂ) * cexp2pi (rfun n W)‖ ≤ B2sq := by
        rw [norm_mul, norm_cexp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hvW_bd
      have h2 : ‖(v δ : ℂ) * cexp2pi (rfun n δ)‖ ≤ 2 * C_g := by
        rw [norm_mul, norm_cexp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hvδ_bd
      calc _ ≤ ‖(v W : ℂ) * cexp2pi (rfun n W) - (v δ : ℂ) * cexp2pi (rfun n δ)‖ +
            ‖∫ w in δ..W, (v' w : ℂ) * cexp2pi (rfun n w)‖ := norm_sub_le _ _
        _ ≤ (‖(v W : ℂ) * cexp2pi (rfun n W)‖ + ‖(v δ : ℂ) * cexp2pi (rfun n δ)‖) +
            ‖∫ w in δ..W, (v' w : ℂ) * cexp2pi (rfun n w)‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ B2sq + 2 * C_g + 6 * C_g := add_le_add (add_le_add h1 h2) hint_bd
    have hpi : 6 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [zero_add]
    have hS : 0 ≤ B2sq + 8 * C_g := by positivity
    nlinarith only [hle, hpi, hS, norm_nonneg (∫ w in δ..W, rem w)]
  linarith

/-! ### Section 7: Indicator integral identity and lattice sum decomposition -/

private lemma integral_indicator_mul {M R : ℝ} (hM : 0 < M) (hR2 : R ≤ 2 * M)
    {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ y in M..(2 * M), (if R ≤ y then (1 : ℂ) else 0) * g y) =
      if R ≤ M then ∫ y in M..(2 * M), g y else ∫ y in R..(2 * M), g y := by
  by_cases hRM : R ≤ M
  · simp only [hRM, ite_true]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    simp [hRM.trans hy.1]
  · push Not at hRM
    simp only [not_le.mpr hRM, ite_false]
    let f : ℝ → ℂ := fun y => (if R ≤ y then (1 : ℂ) else 0) * g y
    have hae1 : ∀ᵐ y ∂(volume.restrict (Set.uIoc M R)), f y = 0 := by
      have hne : ∀ᵐ y ∂volume, y ≠ R := by
        simp [ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with y hy hyne
      rw [Set.uIoc_of_le hRM.le] at hy
      have hlt : y < R := lt_of_le_of_ne hy.2 hyne
      simp [f, not_le.mpr hlt]
    have hf1 : IntervalIntegrable f volume M R := by
      refine (intervalIntegrable_const (c := (0 : ℂ))).congr_ae ?_
      filter_upwards [hae1] with y hy; exact hy.symm
    have hI1 : (∫ y in M..R, f y) = 0 := by
      have : (∫ y in M..R, f y) = ∫ y in M..R, (0 : ℂ) :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [ae_restrict_iff' measurableSet_uIoc |>.mp hae1] with y hy
          exact hy)
      rw [this, intervalIntegral.integral_zero]
    have hf2 : IntervalIntegrable f volume R (2 * M) := by
      refine (hg.intervalIntegrable R (2 * M)).congr ?_
      intro y hy
      rw [Set.uIoc_of_le hR2] at hy
      simp [f, hy.1.le]
    have hI2 : (∫ y in R..(2 * M), f y) = ∫ y in R..(2 * M), g y := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hR2] at hy
      simp [f, hy.1]
    have hsp := intervalIntegral.integral_add_adjacent_intervals hf1 hf2
    rw [hI1, zero_add, hI2] at hsp
    exact hsp.symm

private lemma sum_B2M_eq_sum_r2q_tsum (Q : Polynomial ℝ)
    (hQ2 : Q.eval 2 = 0) (q M : ℕ) (hM : 1 ≤ M) :
    (∑ p ∈ B2M q M, (cut Q (rad p / (M : ℝ)) : ℂ) * cexp2pi (rad p)) =
      ∑ n ∈ Finset.range (2 * M), (r2q q n : ℂ) * ∑' w : ℤ, Fn Q (M : ℝ) n (w : ℝ) := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hmaps : ∀ p ∈ B2M q M, normSq p.1 ∈ Finset.range (2 * M + 1) := by
    intro ⟨z, w⟩ hp
    have h2M := (Finset.mem_filter.mp hp).2
    have hnsq_le : (normSq z : ℝ) ≤ 2 * (M : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (normSq z)]
    have hnsq_nat : normSq z ≤ 2 * M := by exact_mod_cast hnsq_le
    exact Finset.mem_range.mpr (by dsimp only; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.sum_range_succ]
  -- n = 2 * M term vanishes because rad p >= 2 * M => cut Q >= 2 => 0
  have h2M_zero : (∑ p ∈ (B2M q M).filter (fun p => normSq p.1 = 2 * M),
      (cut Q (rad p / (M : ℝ)) : ℂ) * cexp2pi (rad p)) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hnsq : normSq p.1 = 2 * M := (Finset.mem_filter.mp hp).2
    have hrad : 2 * (M : ℝ) ≤ rad p := by
      have hsq : (2 * (M : ℝ)) ^ 2 ≤ rad p ^ 2 := by
        rw [rad_sq, hnsq]; push_cast; nlinarith [sq_nonneg (p.2 : ℝ)]
      nlinarith [rad_nonneg p]
    have hdiv : 2 ≤ rad p / (M : ℝ) := (le_div_iff₀ hMpos).mpr hrad
    have hcut : cut Q (rad p / (M : ℝ)) = 0 := by
      rcases eq_or_lt_of_le hdiv with heq | hlt
      · rw [← heq, cut_of_mem (by norm_num) le_rfl, hQ2]
      · exact cut_of_gt_two hlt
    simp [hcut]
  rw [h2M_zero, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2M : n < 2 * M := Finset.mem_range.mp hn
  let boxZ : Finset (Fin (2 * q) → ℤ) :=
    Fintype.piFinset fun _ : Fin (2 * q) => Finset.Icc (-(2 * M : ℤ)) (2 * M : ℤ)
  let boxW : Finset ℤ := Finset.Icc (-(2 * M : ℤ)) (2 * M : ℤ)
  -- For n < 2M, sum over w in boxW with n^2 + w^2 <= (2M)^2 equals sum over all w in boxW, equals tsum over Z!
  have htsum_eq : (∑' w : ℤ, Fn Q (M : ℝ) n (w : ℝ)) =
      ∑ w ∈ boxW.filter (fun w : ℤ => (n : ℝ) ^ 2 + (w : ℝ) ^ 2 ≤ (2 * (M : ℝ)) ^ 2),
        Fn Q (M : ℝ) n (w : ℝ) := by
    rw [tsum_eq_sum]
    intro w hw
    by_cases hcond : (n : ℝ) ^ 2 + (w : ℝ) ^ 2 ≤ (2 * (M : ℝ)) ^ 2
    · exfalso
      apply hw
      refine Finset.mem_filter.mpr ⟨?_, hcond⟩
      simp only [boxW, Finset.mem_Icc]
      have hw_abs : |(w : ℝ)| ≤ 2 * (M : ℝ) := by
        have : |(w : ℝ)| ^ 2 ≤ (2 * (M : ℝ)) ^ 2 := by rw [sq_abs]; nlinarith
        nlinarith [abs_nonneg (w : ℝ)]
      rw [abs_le] at hw_abs
      have hlo : -(2 * M : ℤ) ≤ w := by exact_mod_cast hw_abs.1
      have hhi : w ≤ (2 * M : ℤ) := by exact_mod_cast hw_abs.2
      exact ⟨hlo, hhi⟩
    · push Not at hcond
      have hrgt : 2 * (M : ℝ) < rfun n (w : ℝ) := by
        have hsq : (2 * (M : ℝ)) ^ 2 < rfun n (w : ℝ) ^ 2 := by rw [rfun_sq]; exact hcond
        have hnn : 0 ≤ rfun n (w : ℝ) := Real.sqrt_nonneg _
        nlinarith only [hsq, hnn, hMpos]
      have hdiv : 2 < rfun n (w : ℝ) / (M : ℝ) := (lt_div_iff₀ hMpos).mpr hrgt
      simp [Fn, cut_of_gt_two hdiv]
  have hfiber : (B2M q M).filter (fun p => normSq p.1 = n) =
      (boxZ.filter fun z => normSq z = n) ×ˢ
        (boxW.filter fun w : ℤ => (n : ℝ) ^ 2 + (w : ℝ) ^ 2 ≤ (2 * (M : ℝ)) ^ 2) := by
    ext ⟨z, w⟩
    simp only [B2M, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hz, hw⟩, hle⟩, rfl⟩; exact ⟨⟨hz, rfl⟩, ⟨hw, hle⟩⟩
    · rintro ⟨⟨hz, rfl⟩, ⟨hw, hle⟩⟩; exact ⟨⟨⟨hz, hw⟩, hle⟩, rfl⟩
  rw [hfiber, Finset.sum_product, htsum_eq]
  have hinner : ∀ z ∈ boxZ.filter (fun z => normSq z = n),
      (∑ w ∈ boxW.filter (fun w : ℤ => (n : ℝ) ^ 2 + (w : ℝ) ^ 2 ≤ (2 * (M : ℝ)) ^ 2),
        (cut Q (rad (z, w) / (M : ℝ)) : ℂ) * cexp2pi (rad (z, w))) =
      ∑ w ∈ boxW.filter (fun w : ℤ => (n : ℝ) ^ 2 + (w : ℝ) ^ 2 ≤ (2 * (M : ℝ)) ^ 2),
        Fn Q (M : ℝ) n (w : ℝ) := by
    intro z hz
    have hnsq : normSq z = n := (Finset.mem_filter.mp hz).2
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [rad, Fn, rfun, hnsq]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hnSq : n ≤ (2 * M) ^ 2 := by nlinarith
  rw [r2q_eq_filter_card q n (2 * M) hnSq]
  simp only [boxZ, Nat.cast_mul, Nat.cast_ofNat]

/-! ### Section 8: Main theorem `OMA.solution` -/

private lemma im_neg_inv_two_pi_I_mul (z : ℂ) :
    (-(1 / (2 * Real.pi * Complex.I)) * z).im = z.re / (2 * Real.pi) := by
  have h : -(1 / (2 * (Real.pi : ℂ) * Complex.I)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi, Complex.I_ne_zero]
    rw [Complex.I_sq]
  rw [h, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.I_mul_im]
  ring

private noncomputable def bumpPoly (q : ℕ) : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C 1) ^ (2 * (q + 2)) * (Polynomial.X - Polynomial.C 2) ^ (2 * (q + 2))

private lemma Jlat_ibp_bound (q L K : ℕ) (P : Polynomial ℝ)
    (C_0 B1 B2 : ℝ) (hC0_nn : 0 ≤ C_0) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hq : 1 ≤ q) (hL : 1 ≤ L) (hK2 : 2 ≤ K)
    (hP_eval1 : P.eval 1 = 0)
    (hP_2_2 : (Polynomial.X - Polynomial.C 2) ^ 2 ∣ P)
    (hB1_le : ∀ u : ℝ, |cut (Polynomial.derivative P) u| ≤ B1)
    (hB2_le : ∀ u : ℝ, |cut (Polynomial.derivative (Polynomial.derivative P)) u| ≤ B2)
    (hC0 : ∀ M : ℝ, 1 ≤ M → ‖∫ y in M..(2 * M), Complex.ofReal (P.eval (y / M)) * cexp2pi y‖ ≤ C_0 * M / M ^ K) :
    let M_nat : ℕ := 56 * q * L ^ 4
    let M : ℝ := (M_nat : ℝ)
    let A_q : ℝ := (56 * (q : ℝ)) ^ q
    let g_test : ℝ → ℂ := fun y => Complex.ofReal (P.eval (y / M)) * cexp2pi y
    let J_lat : ℂ := ∫ y in M..(2 * M), (latticeCount q (Real.sqrt y) : ℂ) * g_test y
    let S0 : ℂ := ∑ p ∈ B2M q M_nat, (cut P (rad p / M) : ℂ) * cexp2pi (rad p)
    ‖J_lat - (-(1 / (2 * Real.pi * Complex.I)) * S0)‖ ≤
      5 * (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * (C_0 + B1 + B2) * (L : ℝ) ^ (4 * q) := by
  intro M_nat M A_q g_test J_lat S0
  have hMnat1 : 1 ≤ M_nat := by
    have hL4 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L hL
    calc 1 ≤ 56 * 1 * 1 := by norm_num
      _ ≤ 56 * q * L ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_left 56 hq) hL4
  have hM1 : 1 ≤ M := by dsimp only [M]; exact_mod_cast hMnat1
  have hMpos : 0 < M := by linarith
  have hM_eq : M = 56 * (q : ℝ) * (L : ℝ) ^ 4 := by dsimp [M, M_nat]; push_cast; ring
  have hg_cont : Continuous g_test :=
    (Complex.continuous_ofReal.comp (P.continuous.comp (continuous_id.div_const M))).mul continuous_cexp2pi
  have hlat_eq_sum : ∀ y ∈ Set.Icc M (2 * M),
      (latticeCount q (Real.sqrt y) : ℂ) * g_test y =
        ∑ p ∈ B2M q M_nat, (if rad p ≤ y then (1 : ℂ) else 0) * g_test y := by
    intro y hy
    have h1 := latticeCount_sqrt_eq_sum_indicator q M_nat (by linarith [hy.1]) hy.2
    have h1c : (latticeCount q (Real.sqrt y) : ℂ) =
        ∑ p ∈ B2M q M_nat, if rad p ≤ y then (1 : ℂ) else 0 := by
      have := congrArg (Complex.ofReal) h1
      simpa [apply_ite Complex.ofReal] using this
    rw [h1c, Finset.sum_mul]
  have hterm_int : ∀ p ∈ B2M q M_nat,
      IntervalIntegrable (fun y => (if rad p ≤ y then (1 : ℂ) else 0) * g_test y) volume M (2 * M) := by
    intro p hp
    have hrad2 : rad p ≤ 2 * M := by
      rw [rad_le_iff p (by linarith)]
      exact (Finset.mem_filter.mp hp).2
    by_cases hRM : rad p ≤ M
    · refine (hg_cont.intervalIntegrable M (2 * M)).congr ?_
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      simp [hRM.trans hy.1.le]
    · push Not at hRM
      have h1 : IntervalIntegrable (fun y => (if rad p ≤ y then (1 : ℂ) else 0) * g_test y) volume M (rad p) := by
        refine (intervalIntegrable_const (c := (0 : ℂ))).congr_ae ?_
        have hne : ∀ᵐ y ∂volume, y ≠ rad p := by simp [ae_iff]
        filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with y hy hyne
        rw [Set.uIoc_of_le hRM.le] at hy
        simp [not_le.mpr (lt_of_le_of_ne hy.2 hyne)]
      have h2 : IntervalIntegrable (fun y => (if rad p ≤ y then (1 : ℂ) else 0) * g_test y) volume (rad p) (2 * M) := by
        refine (hg_cont.intervalIntegrable (rad p) (2 * M)).congr ?_
        intro y hy
        rw [Set.uIoc_of_le hrad2] at hy
        simp [hy.1.le]
      exact h1.trans h2
  have hcard_B2M : ((B2M q M_nat).card : ℝ) ≤ 5 * (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * M * (L : ℝ) ^ (4 * q) := by
    have hc := card_B2M_le q M_nat hMnat1
    have hcr : ((B2M q M_nat).card : ℝ) ≤ (4 * M + 1) * ((9 : ℝ) ^ q * (2 * M) ^ q) := by
      have h1 : ((B2M q M_nat).card : ℝ) ≤ (((4 * M_nat + 1) * (9 ^ q * (2 * M_nat) ^ q) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hc
      push_cast at h1
      simpa [M] using h1
    have h41 : 4 * M + 1 ≤ 5 * M := by linarith
    have hMq : M ^ q = A_q * (L : ℝ) ^ (4 * q) := by
      rw [hM_eq, mul_pow, ← pow_mul]
    calc ((B2M q M_nat).card : ℝ)
        ≤ (4 * M + 1) * ((9 : ℝ) ^ q * (2 * M) ^ q) := hcr
      _ ≤ (5 * M) * ((9 : ℝ) ^ q * (2 * M) ^ q) := mul_le_mul_of_nonneg_right h41 (by positivity)
      _ = 5 * (9 : ℝ) ^ q * (2 : ℝ) ^ q * M ^ q * M := by rw [mul_pow]; ring
      _ = 5 * (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * M * (L : ℝ) ^ (4 * q) := by rw [hMq]; ring
  have hsum_eq : J_lat = ∑ p ∈ B2M q M_nat,
      if rad p ≤ M then ∫ y in M..(2 * M), g_test y else ∫ y in (rad p)..(2 * M), g_test y := by
    have h1 : J_lat = ∫ y in M..(2 * M),
        ∑ p ∈ B2M q M_nat, (if rad p ≤ y then (1 : ℂ) else 0) * g_test y := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact hlat_eq_sum y hy
    rw [h1, intervalIntegral.integral_finsetSum hterm_int]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hrad2 : rad p ≤ 2 * M := by
      rw [rad_le_iff p (by linarith)]
      exact (Finset.mem_filter.mp hp).2
    exact integral_indicator_mul hMpos hrad2 hg_cont
  rw [hsum_eq]
  dsimp only [S0]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm_bd : ∀ p ∈ B2M q M_nat,
      ‖(if rad p ≤ M then ∫ y in M..(2 * M), g_test y else ∫ y in (rad p)..(2 * M), g_test y) -
        -(1 / (2 * Real.pi * Complex.I)) * ((cut P (rad p / M) : ℂ) * cexp2pi (rad p))‖ ≤
        (C_0 + B1 + B2) / M := by
    intro p hp
    have hrad2 : rad p ≤ 2 * M := by
      rw [rad_le_iff p (by linarith)]
      exact (Finset.mem_filter.mp hp).2
    by_cases hRM : rad p ≤ M
    · simp only [hRM, ite_true]
      have hcut0 : cut P (rad p / M) = 0 := by
        have hdiv : rad p / M ≤ 1 := (div_le_one hMpos).mpr hRM
        rcases eq_or_lt_of_le hdiv with heq | hlt
        · rw [heq, cut_of_mem le_rfl (by norm_num), hP_eval1]
        · exact cut_of_lt_one hlt
      simp only [hcut0, Complex.ofReal_zero, zero_mul, mul_zero, sub_zero]
      have h1 := hC0 M hM1
      have hpow : M / M ^ K ≤ 1 / M := by
        rw [div_le_div_iff₀ (pow_pos hMpos K) hMpos]
        have : M ^ 2 ≤ M ^ K := pow_le_pow_right₀ hM1 hK2
        nlinarith only [this, hMpos]
      calc ‖∫ y in M..(2 * M), g_test y‖ ≤ C_0 * M / M ^ K := h1
        _ = C_0 * (M / M ^ K) := by ring
        _ ≤ C_0 * (1 / M) := by gcongr
        _ = C_0 / M := by ring
        _ ≤ (C_0 + B1 + B2) / M := by gcongr; linarith
    · push Not at hRM
      simp only [not_le.mpr hRM, ite_false]
      have hcut_eq : cut P (rad p / M) = P.eval (rad p / M) :=
        cut_of_mem ((one_le_div hMpos).mpr hRM.le) ((div_le_iff₀ hMpos).mpr hrad2)
      dsimp only [g_test]
      rw [hcut_eq, ibp_poly_partial hMpos hRM.le hrad2 P hP_2_2]
      have hsub : (-(1 / (2 * Real.pi * Complex.I)) * Complex.ofReal (P.eval (rad p / M)) * cexp2pi (rad p) +
          1 / ((2 * Real.pi * Complex.I) ^ 2 * (M : ℂ)) *
            Complex.ofReal ((Polynomial.derivative P).eval (rad p / M)) * cexp2pi (rad p) +
          1 / ((2 * Real.pi * Complex.I) ^ 2 * (M : ℂ) ^ 2) *
            ∫ y in (rad p)..(2 * M),
              Complex.ofReal ((Polynomial.derivative (Polynomial.derivative P)).eval (y / M)) * cexp2pi y) -
          -(1 / (2 * Real.pi * Complex.I)) * (Complex.ofReal (P.eval (rad p / M)) * cexp2pi (rad p)) =
          1 / ((2 * Real.pi * Complex.I) ^ 2 * (M : ℂ)) *
            Complex.ofReal ((Polynomial.derivative P).eval (rad p / M)) * cexp2pi (rad p) +
          1 / ((2 * Real.pi * Complex.I) ^ 2 * (M : ℂ) ^ 2) *
            ∫ y in (rad p)..(2 * M),
              Complex.ofReal ((Polynomial.derivative (Polynomial.derivative P)).eval (y / M)) * cexp2pi y := by
        ring
      rw [hsub]
      have hpi2 : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
      have hbd1 : ‖1 / ((2 * Real.pi * Complex.I) ^ 2 * (M : ℂ)) *
          Complex.ofReal ((Polynomial.derivative P).eval (rad p / M)) * cexp2pi (rad p)‖ ≤ B1 / M := by
        rw [norm_mul, norm_mul, norm_cexp2pi, mul_one, norm_div, norm_one, norm_mul, norm_pow,
          norm_two_pi_I, Complex.norm_real, Real.norm_of_nonneg hMpos.le,
          Complex.norm_real, Real.norm_eq_abs]
        have hP' : |(Polynomial.derivative P).eval (rad p / M)| ≤ B1 := by
          have := hB1_le (rad p / M)
          rwa [cut_of_mem ((one_le_div hMpos).mpr hRM.le) ((div_le_iff₀ hMpos).mpr hrad2)] at this
        have hinv : 1 / ((2 * Real.pi) ^ 2 * M) ≤ 1 / M :=
          one_div_le_one_div_of_le hMpos (by nlinarith only [hpi2, hMpos])
        calc _ ≤ (1 / M) * B1 := mul_le_mul hinv hP' (abs_nonneg _) (by positivity)
          _ = B1 / M := by ring
      have hbd2 : ‖1 / ((2 * Real.pi * Complex.I) ^ 2 * (M : ℂ) ^ 2) *
          ∫ y in (rad p)..(2 * M),
            Complex.ofReal ((Polynomial.derivative (Polynomial.derivative P)).eval (y / M)) * cexp2pi y‖ ≤
          B2 / M := by
        rw [norm_mul, norm_div, norm_one, norm_mul, norm_pow, norm_two_pi_I,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
        have hint2 : ‖∫ y in (rad p)..(2 * M),
            Complex.ofReal ((Polynomial.derivative (Polynomial.derivative P)).eval (y / M)) * cexp2pi y‖ ≤ B2 * M := by
          have hlen : |2 * M - rad p| ≤ M := by rw [abs_of_nonneg (by linarith)]; linarith
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B2) fun y hy => ?_).trans
            (mul_le_mul_of_nonneg_left hlen hB2)
          rw [Set.uIoc_of_le hrad2] at hy
          rw [norm_mul, norm_cexp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have := hB2_le (y / M)
          rwa [cut_of_mem ((one_le_div hMpos).mpr (by linarith [hy.1])) ((div_le_iff₀ hMpos).mpr hy.2)] at this
        have hinv : 1 / ((2 * Real.pi) ^ 2 * M ^ 2) ≤ 1 / M ^ 2 :=
          one_div_le_one_div_of_le (pow_pos hMpos 2) (by nlinarith only [hpi2, pow_pos hMpos 2])
        calc _ ≤ (1 / M ^ 2) * (B2 * M) := mul_le_mul hinv hint2 (norm_nonneg _) (by positivity)
          _ = B2 / M := by field_simp [hMpos.ne']
      calc _ ≤ B1 / M + B2 / M := (norm_add_le _ _).trans (add_le_add hbd1 hbd2)
        _ ≤ (C_0 + B1 + B2) / M := by rw [← add_div]; gcongr; linarith
  calc ∑ p ∈ B2M q M_nat, _ ≤ ∑ _p ∈ B2M q M_nat, (C_0 + B1 + B2) / M := Finset.sum_le_sum hterm_bd
    _ = ((B2M q M_nat).card : ℝ) * ((C_0 + B1 + B2) / M) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * M * (L : ℝ) ^ (4 * q)) * ((C_0 + B1 + B2) / M) := by gcongr
    _ = 5 * (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * (C_0 + B1 + B2) * (L : ℝ) ^ (4 * q) := by
        field_simp [hMpos.ne']

private lemma S0_poisson_bound (q L : ℕ) (P : Polynomial ℝ)
    (B0 C_tail C_leM C_gtM : ℝ) (hB0 : 0 ≤ B0) (hCtail0 : 0 ≤ C_tail) (hCleM0 : 0 ≤ C_leM) (hCgtM0 : 0 ≤ C_gtM)
    (hq : 3 ≤ q) (hL : 1 ≤ L)
    (hP_eval2 : P.eval 2 = 0)
    (hB0_le : ∀ u : ℝ, |cut P u| ≤ B0)
    (hCtail : ∀ (M : ℝ) (n : ℕ), 1 ≤ M → 1 ≤ n → M ^ 3 ≤ (n : ℝ) ^ 4 →
      ‖(∑' w : ℤ, Fn P M n (w : ℝ)) - 𝓕 (Fn P M n) 0‖ ≤ C_tail)
    (hCleM : ∀ (M : ℝ) (n : ℕ), 1 ≤ M → 1 ≤ n → (n : ℝ) ≤ M → ‖𝓕 (Fn P M n) 0‖ ≤ C_leM)
    (hCgtM : ∀ (M : ℝ) (n : ℕ), 1 ≤ M → M < (n : ℝ) → (n : ℝ) < 2 * M →
      ‖𝓕 (Fn P M n) 0 - ((cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
        (∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ))‖ ≤ C_gtM) :
    let M_nat : ℕ := 56 * q * L ^ 4
    let M : ℝ := (M_nat : ℝ)
    let A_q : ℝ := (56 * (q : ℝ)) ^ q
    let S0 : ℂ := ∑ p ∈ B2M q M_nat, (cut P (rad p / M) : ℂ) * cexp2pi (rad p)
    let MainSum : ℂ := ∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => M_nat < n),
      (r2q q n : ℂ) * (((cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ))
    ‖S0 - MainSum‖ ≤
      5 * 56 * (q : ℝ) * (9 : ℝ) ^ q * A_q * B0 * (L : ℝ) ^ (4 * q + 1) +
      (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * (C_tail + C_leM + C_gtM) * (L : ℝ) ^ (4 * q) := by
  intro M_nat M A_q S0 MainSum
  set N_cut : ℕ := 56 * q * L ^ 3
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hMnat1 : 1 ≤ M_nat := by
    have hL4 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L hL
    calc 1 ≤ 56 * 1 * 1 := by norm_num
      _ ≤ 56 * q * L ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_left 56 (by omega)) hL4
  have hM1 : 1 ≤ M := by dsimp only [M]; exact_mod_cast hMnat1
  have hMpos : 0 < M := by linarith
  have hM_eq : M = 56 * (q : ℝ) * (L : ℝ) ^ 4 := by dsimp [M, M_nat]; push_cast; ring
  have hNcut1 : 1 ≤ N_cut := by
    have hL3 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL
    calc 1 ≤ 56 * 1 * 1 := by norm_num
      _ ≤ 56 * q * L ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul_left 56 (by omega)) hL3
  have hNleM : N_cut ≤ M_nat :=
    Nat.mul_le_mul_left (56 * q) (Nat.pow_le_pow_right hL (by omega))
  have hS0_eq : S0 = ∑ n ∈ Finset.range (2 * M_nat),
      (r2q q n : ℂ) * ∑' w : ℤ, Fn P M n (w : ℝ) :=
    sum_B2M_eq_sum_r2q_tsum P hP_eval2 q M_nat hMnat1
  have hMain_rew : MainSum = ∑ n ∈ Finset.range (2 * M_nat),
      if M_nat < n then
        (r2q q n : ℂ) * (((cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ))
      else 0 := by
    dsimp [MainSum]
    rw [Finset.sum_filter]
  rw [hS0_eq, hMain_rew, ← Finset.sum_sub_distrib]
  have hsplit_sum : (∑ n ∈ Finset.range (2 * M_nat),
      ((r2q q n : ℂ) * (∑' w : ℤ, Fn P M n (w : ℝ)) -
        if M_nat < n then (r2q q n : ℂ) * (((cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ)) else 0)) =
    (∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => n < N_cut),
      ((r2q q n : ℂ) * (∑' w : ℤ, Fn P M n (w : ℝ)) -
        if M_nat < n then (r2q q n : ℂ) * (((cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ)) else 0)) +
    (∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => ¬ n < N_cut),
      ((r2q q n : ℂ) * (∑' w : ℤ, Fn P M n (w : ℝ)) -
        if M_nat < n then (r2q q n : ℂ) * (((cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ)) else 0)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    have hsmall_term : ∀ n ∈ (Finset.range (2 * M_nat)).filter (fun n => n < N_cut),
        ‖(r2q q n : ℂ) * (∑' w : ℤ, Fn P M n (w : ℝ)) -
          if M_nat < n then (r2q q n : ℂ) * (((cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
            ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ)) else 0‖ ≤
          (r2q q n : ℝ) * (5 * M * B0) := by
      intro n hn
      have hnN : n < N_cut := (Finset.mem_filter.mp hn).2
      have hnotgt : ¬ M_nat < n := by omega
      simp only [hnotgt, ite_false, sub_zero, norm_mul, Complex.norm_natCast]
      gcongr
      have htsum_fin : (∑' w : ℤ, Fn P M n (w : ℝ)) =
          ∑ w ∈ Finset.Icc (-(2 * M_nat : ℤ)) (2 * M_nat : ℤ), Fn P M n (w : ℝ) := by
        rw [tsum_eq_sum]
        intro w hw
        simp only [Finset.mem_Icc, not_and_or, not_le] at hw
        have habs : 2 * M ≤ |(w : ℝ)| := by
          rcases hw with hlt | hgt
          · have hlt' : (w : ℝ) < -(2 * M) := by dsimp only [M]; exact_mod_cast hlt
            rw [abs_of_nonpos (by linarith)]; linarith
          · have hgt' : 2 * M < (w : ℝ) := by dsimp only [M]; exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]; linarith
        exact Fn_eq_zero_of_abs_ge hMpos hP_eval2 n habs
      rw [htsum_fin]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ w ∈ Finset.Icc (-(2 * M_nat : ℤ)) (2 * M_nat : ℤ), ‖Fn P M n (w : ℝ)‖
          ≤ ∑ _w ∈ Finset.Icc (-(2 * M_nat : ℤ)) (2 * M_nat : ℤ), B0 := by
            refine Finset.sum_le_sum fun w _ => ?_
            simp only [Fn, norm_mul, norm_cexp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact hB0_le _
        _ = ((Finset.Icc (-(2 * M_nat : ℤ)) (2 * M_nat : ℤ)).card : ℝ) * B0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (4 * M + 1) * B0 := by
            have hc : (Finset.Icc (-(2 * M_nat : ℤ)) (2 * M_nat : ℤ)).card = 4 * M_nat + 1 := by
              rw [Int.card_Icc]; omega
            rw [hc]; push_cast [M]; ring
        _ ≤ (5 * M) * B0 := by gcongr; linarith
    have hsub_range : (Finset.range (2 * M_nat)).filter (fun n => n < N_cut) ⊆
        Finset.range (N_cut + 1) := by
      intro n hn
      have := (Finset.mem_filter.mp hn).2
      exact Finset.mem_range.mpr (by omega)
    have hsum_r2q_small : (∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => n < N_cut), (r2q q n : ℝ)) ≤
        (9 : ℝ) ^ q * (N_cut : ℝ) ^ q := by
      have h1 : (∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => n < N_cut), r2q q n) ≤
          ∑ n ∈ Finset.range (N_cut + 1), r2q q n :=
        Finset.sum_le_sum_of_subset hsub_range
      have h2 := h1.trans (sum_r2q_le q N_cut hNcut1)
      exact_mod_cast h2
    calc ∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => n < N_cut), _
        ≤ ∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => n < N_cut), (r2q q n : ℝ) * (5 * M * B0) :=
          Finset.sum_le_sum hsmall_term
      _ = (∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => n < N_cut), (r2q q n : ℝ)) * (5 * M * B0) := by
          rw [Finset.sum_mul]
      _ ≤ ((9 : ℝ) ^ q * (N_cut : ℝ) ^ q) * (5 * M * B0) := by gcongr
      _ = 5 * 56 * (q : ℝ) * (9 : ℝ) ^ q * A_q * B0 * (L : ℝ) ^ (3 * q + 4) := by
          have hNq : (N_cut : ℝ) ^ q = A_q * (L : ℝ) ^ (3 * q) := by
            have : (N_cut : ℝ) = 56 * (q : ℝ) * (L : ℝ) ^ 3 := by dsimp [N_cut]; push_cast; ring
            rw [this, mul_pow, ← pow_mul]
          rw [hNq, hM_eq]
          have hpow : (L : ℝ) ^ (3 * q) * (L : ℝ) ^ 4 = (L : ℝ) ^ (3 * q + 4) := by rw [pow_add]
          linear_combination 5 * 56 * (q : ℝ) * (9 : ℝ) ^ q * A_q * B0 * hpow
      _ ≤ 5 * 56 * (q : ℝ) * (9 : ℝ) ^ q * A_q * B0 * (L : ℝ) ^ (4 * q + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
  · refine (norm_sum_le _ _).trans ?_
    have hlarge_term : ∀ n ∈ (Finset.range (2 * M_nat)).filter (fun n => ¬ n < N_cut),
        ‖(r2q q n : ℂ) * (∑' w : ℤ, Fn P M n (w : ℝ)) -
          if M_nat < n then (r2q q n : ℂ) * (((cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
            ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ)) else 0‖ ≤
          (r2q q n : ℝ) * (C_tail + C_leM + C_gtM) := by
      intro n hn
      have hn2M_nat : n < 2 * M_nat := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      have hnN : N_cut ≤ n := not_lt.mp (Finset.mem_filter.mp hn).2
      have hn1 : 1 ≤ n := hNcut1.trans hnN
      have hMn : M ^ 3 ≤ (n : ℝ) ^ 4 := by
        have h1 : M_nat ^ 3 ≤ N_cut ^ 4 := by
          have h56 : 1 ≤ 56 * q := by omega
          dsimp [M_nat, N_cut]
          have hpow1 : (56 * q * L ^ 4) ^ 3 = (56 * q) ^ 3 * L ^ 12 := by ring
          have hpow2 : (56 * q * L ^ 3) ^ 4 = (56 * q) ^ 4 * L ^ 12 := by ring
          rw [hpow1, hpow2]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h56 (by omega))
        have h2 : M_nat ^ 3 ≤ n ^ 4 := h1.trans (Nat.pow_le_pow_left hnN 4)
        dsimp only [M]; exact_mod_cast h2
      have htail := hCtail M n hM1 hn1 hMn
      by_cases hgt : M_nat < n
      · simp only [hgt, ite_true]
        rw [← mul_sub, norm_mul, Complex.norm_natCast]
        gcongr
        have hnM_r : M < (n : ℝ) := by dsimp only [M]; exact_mod_cast hgt
        have hn2M_r : (n : ℝ) < 2 * M := by dsimp only [M]; exact_mod_cast hn2M_nat
        have h0 := hCgtM M n hM1 hnM_r hn2M_r
        have htri : (∑' w : ℤ, Fn P M n (w : ℝ)) -
            ((cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
              (∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ)) =
            ((∑' w : ℤ, Fn P M n (w : ℝ)) - 𝓕 (Fn P M n) 0) +
            (𝓕 (Fn P M n) 0 - ((cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
              (∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ))) := by ring
        rw [htri]
        calc _ ≤ C_tail + C_gtM := (norm_add_le _ _).trans (add_le_add htail h0)
          _ ≤ C_tail + C_leM + C_gtM := by linarith
      · simp only [hgt, ite_false, sub_zero, norm_mul, Complex.norm_natCast]
        gcongr
        have hnM_r : (n : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast (not_lt.mp hgt)
        have h0 := hCleM M n hM1 hn1 hnM_r
        have htri : (∑' w : ℤ, Fn P M n (w : ℝ)) =
            ((∑' w : ℤ, Fn P M n (w : ℝ)) - 𝓕 (Fn P M n) 0) + 𝓕 (Fn P M n) 0 := by ring
        rw [htri]
        calc _ ≤ C_tail + C_leM := (norm_add_le _ _).trans (add_le_add htail h0)
          _ ≤ C_tail + C_leM + C_gtM := by linarith
    have hsum_r2q_all : (∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => ¬ n < N_cut), (r2q q n : ℝ)) ≤
        (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * (L : ℝ) ^ (4 * q) := by
      have hsub : (Finset.range (2 * M_nat)).filter (fun n => ¬ n < N_cut) ⊆
          Finset.range (2 * M_nat + 1) := by
        intro n hn
        have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        exact Finset.mem_range.mpr (by omega)
      have h1 := (Finset.sum_le_sum_of_subset hsub).trans (sum_r2q_le q (2 * M_nat) (by omega))
      have h1r : (∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => ¬ n < N_cut), (r2q q n : ℝ)) ≤
          (9 : ℝ) ^ q * (2 * M) ^ q := by
        have hcast : ((∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => ¬ n < N_cut), r2q q n : ℕ) : ℝ) ≤
            ((9 ^ q * (2 * M_nat) ^ q : ℕ) : ℝ) := Nat.cast_le.mpr h1
        push_cast at hcast
        simpa [M] using hcast
      have hMq : M ^ q = A_q * (L : ℝ) ^ (4 * q) := by
        rw [hM_eq, mul_pow, ← pow_mul]
      calc _ ≤ (9 : ℝ) ^ q * (2 * M) ^ q := h1r
        _ = (9 : ℝ) ^ q * (2 : ℝ) ^ q * M ^ q := by rw [mul_pow]; ring
        _ = (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * (L : ℝ) ^ (4 * q) := by rw [hMq]; ring
    calc ∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => ¬ n < N_cut), _
        ≤ ∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => ¬ n < N_cut),
            (r2q q n : ℝ) * (C_tail + C_leM + C_gtM) := Finset.sum_le_sum hlarge_term
      _ = (∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => ¬ n < N_cut), (r2q q n : ℝ)) *
            (C_tail + C_leM + C_gtM) := by rw [Finset.sum_mul]
      _ ≤ ((9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * (L : ℝ) ^ (4 * q)) * (C_tail + C_leM + C_gtM) := by gcongr
      _ = (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * (C_tail + C_leM + C_gtM) * (L : ℝ) ^ (4 * q) := by ring

private lemma MainSum_im_lower (q L K : ℕ) (P : Polynomial ℝ)
    (hq : 1 ≤ q) (hL : 1 ≤ L)
    (hP_nonneg : ∀ u : ℝ, 0 ≤ cut P u)
    (hP_shell : ∀ u : ℝ, 5 / 4 ≤ u → u ≤ 7 / 4 → (1 / 16 : ℝ) ^ K ≤ cut P u) :
    let M_nat : ℕ := 56 * q * L ^ 4
    let M : ℝ := (M_nat : ℝ)
    let c0 : ℝ := (1 / 16 : ℝ) ^ K / (12 * Real.pi)
    let MainSum : ℂ := ∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => M_nat < n),
      (r2q q n : ℂ) * (((cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ))
    c0 * (L : ℝ) ^ (4 * q + 2) ≤ (-(1 / (2 * Real.pi * Complex.I)) * MainSum).im := by
  intro M_nat M c0 MainSum
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hMnat1 : 1 ≤ M_nat := by
    have hL4 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L hL
    calc 1 ≤ 56 * 1 * 1 := by norm_num
      _ ≤ 56 * q * L ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_left 56 hq) hL4
  have hMpos : 0 < M := by dsimp only [M]; exact_mod_cast hMnat1
  have hM_eq : M = 56 * (q : ℝ) * (L : ℝ) ^ 4 := by dsimp [M, M_nat]; push_cast; ring
  rw [im_neg_inv_two_pi_I_mul]
  have hre_eq : MainSum.re = ∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => M_nat < n),
      (r2q q n : ℝ) * (cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ))) *
        ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), Real.cos (2 * Real.pi * s) / Real.sqrt s := by
    dsimp [MainSum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2M : n < 2 * M_nat := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hLnn : 0 ≤ 2 * M - (n : ℝ) := by
      have : (n : ℝ) < 2 * M := by dsimp only [M]; exact_mod_cast hn2M
      linarith
    rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_fresnel_eq_cos _ hLnn]
  rw [hre_eq]
  let Shell : Finset ℕ := (Finset.range (2 * M_nat)).filter (fun n => 5 * M_nat ≤ 4 * n ∧ 4 * n ≤ 7 * M_nat)
  have hShell_sub : Shell ⊆ (Finset.range (2 * M_nat)).filter (fun n => M_nat < n) := by
    intro n hn
    simp only [Shell, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, by omega⟩
  have hterm_nonneg : ∀ n ∈ (Finset.range (2 * M_nat)).filter (fun n => M_nat < n),
      0 ≤ (r2q q n : ℝ) * (cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ))) *
        ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), Real.cos (2 * Real.pi * s) / Real.sqrt s := by
    intro n hn
    have hn2M : n < 2 * M_nat := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hdiff_ge1 : (3 / 4 : ℝ) ≤ 2 * M - (n : ℝ) := by
      have : (n + 1 : ℕ) ≤ 2 * M_nat := by omega
      have hcast : ((n + 1 : ℕ) : ℝ) ≤ (2 * M_nat : ℕ) := by exact_mod_cast this
      push_cast [M] at hcast ⊢
      linarith
    have hfr := fresnel_cos_ge (2 * M - (n : ℝ)) hdiff_ge1
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hP_nonneg _) (Real.sqrt_nonneg _)))
      (by linarith)
  have hdrop : (∑ n ∈ Shell, (r2q q n : ℝ) * (cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ))) *
        ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), Real.cos (2 * Real.pi * s) / Real.sqrt s) ≤
      ∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => M_nat < n),
        (r2q q n : ℝ) * (cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ))) *
          ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), Real.cos (2 * Real.pi * s) / Real.sqrt s :=
    Finset.sum_le_sum_of_subset_of_nonneg hShell_sub fun n hn _ => hterm_nonneg n hn
  have hshell_term : ∀ n ∈ Shell,
      (r2q q n : ℝ) * ((1 / 16 : ℝ) ^ K * (L : ℝ) ^ 2 * (1 / 6 : ℝ)) ≤
        (r2q q n : ℝ) * (cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ))) *
          ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), Real.cos (2 * Real.pi * s) / Real.sqrt s := by
    intro n hn
    simp only [Shell, Finset.mem_filter, Finset.mem_range] at hn
    have h5 : 5 / 4 ≤ (n : ℝ) / M := by
      rw [div_le_div_iff₀ (by norm_num) hMpos]
      have : 5 * M ≤ 4 * (n : ℝ) := by dsimp only [M]; exact_mod_cast hn.2.1
      linarith
    have h7 : (n : ℝ) / M ≤ 7 / 4 := by
      rw [div_le_div_iff₀ hMpos (by norm_num)]
      have : 4 * (n : ℝ) ≤ 7 * M := by dsimp only [M]; exact_mod_cast hn.2.2
      linarith
    have hcut := hP_shell ((n : ℝ) / M) h5 h7
    have hsqrt : (L : ℝ) ^ 2 ≤ Real.sqrt (2 * (n : ℝ)) := by
      have hsq : ((L : ℝ) ^ 2) ^ 2 ≤ 2 * (n : ℝ) := by
        have hMle : M ≤ (n : ℝ) := by
          have : M_nat ≤ n := by omega
          dsimp only [M]; exact_mod_cast this
        rw [hM_eq] at hMle
        have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hL4 : 0 ≤ (L : ℝ) ^ 4 := pow_nonneg hLpos.le 4
        have h1 : (L : ℝ) ^ 4 ≤ 56 * (q : ℝ) * (L : ℝ) ^ 4 := by nlinarith only [hq1r, hL4]
        have h2 : ((L : ℝ) ^ 2) ^ 2 = (L : ℝ) ^ 4 := by ring
        linarith
      calc (L : ℝ) ^ 2 = Real.sqrt (((L : ℝ) ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg _)).symm
        _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt hsq
    have hdiff_ge1 : (3 / 4 : ℝ) ≤ 2 * M - (n : ℝ) := by
      have : (n + 1 : ℕ) ≤ 2 * M_nat := by omega
      have hcast : ((n + 1 : ℕ) : ℝ) ≤ (2 * M_nat : ℕ) := by exact_mod_cast this
      push_cast [M] at hcast ⊢
      linarith
    have hfr := fresnel_cos_ge (2 * M - (n : ℝ)) hdiff_ge1
    rw [mul_assoc (r2q q n : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc (1 / 16 : ℝ) ^ K * (L : ℝ) ^ 2 * (1 / 6 : ℝ)
        = (1 / 16 : ℝ) ^ K * ((L : ℝ) ^ 2 * (1 / 6 : ℝ)) := by ring
      _ ≤ cut P ((n : ℝ) / M) * (Real.sqrt (2 * (n : ℝ)) *
            ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), Real.cos (2 * Real.pi * s) / Real.sqrt s) :=
          mul_le_mul hcut (mul_le_mul hsqrt hfr (by norm_num) (Real.sqrt_nonneg _))
            (by positivity) (hP_nonneg _)
      _ = (cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ))) *
            ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), Real.cos (2 * Real.pi * s) / Real.sqrt s := by ring
  have hshell_card : (L : ℝ) ^ (4 * q) ≤ ∑ n ∈ Shell, (r2q q n : ℝ) := by
    exact_mod_cast sum_r2q_shell_ge q L hq hL
  have hsum_lo : (L : ℝ) ^ (4 * q) * ((1 / 16 : ℝ) ^ K * (L : ℝ) ^ 2 * (1 / 6 : ℝ)) ≤
      ∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => M_nat < n),
        (r2q q n : ℝ) * (cut P ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ))) *
          ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), Real.cos (2 * Real.pi * s) / Real.sqrt s := by
    calc _ ≤ (∑ n ∈ Shell, (r2q q n : ℝ)) * ((1 / 16 : ℝ) ^ K * (L : ℝ) ^ 2 * (1 / 6 : ℝ)) := by gcongr
      _ = ∑ n ∈ Shell, (r2q q n : ℝ) * ((1 / 16 : ℝ) ^ K * (L : ℝ) ^ 2 * (1 / 6 : ℝ)) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ n ∈ Shell, _ := Finset.sum_le_sum hshell_term
      _ ≤ _ := hdrop
  have hdiv_lo := div_le_div_of_nonneg_right hsum_lo (by positivity : 0 ≤ 2 * Real.pi)
  refine le_trans ?_ hdiv_lo
  have hpow : (L : ℝ) ^ (4 * q + 2) = (L : ℝ) ^ (4 * q) * (L : ℝ) ^ 2 := pow_add _ _ _
  rw [hpow]
  dsimp only [c0]
  ring_nf
  exact le_rfl

theorem h1_main : OMA.R_arxiv_1912_06263_R1.H1 := by
  intro q hq α hα hO
  -- Extract IsBigO constants
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C_E, hO_ev⟩ := hO
  rw [Filter.eventually_atTop] at hO_ev
  obtain ⟨X0, hO_bd⟩ := hO_ev
  have hCE_nn : 0 ≤ max C_E 0 := le_max_right _ _
  set CE : ℝ := max C_E 0
  -- Polynomial bump P0 with even K = 2 * (q + 2) >= 10
  let K : ℕ := 2 * (q + 2)
  set P0 : Polynomial ℝ := bumpPoly q
  have hP0_def : P0 = (Polynomial.X - Polynomial.C 1) ^ K * (Polynomial.X - Polynomial.C 2) ^ K := rfl
  have hK_ge : 10 ≤ K := by dsimp [K]; omega
  have hP0_1 : (Polynomial.X - Polynomial.C 1) ^ K ∣ P0 := by rw [hP0_def]; exact dvd_mul_right _ _
  have hP0_2 : (Polynomial.X - Polynomial.C 2) ^ K ∣ P0 := by rw [hP0_def]; exact dvd_mul_left _ _
  have hP0_1_3 : (Polynomial.X - Polynomial.C 1) ^ 3 ∣ P0 :=
    dvd_trans (pow_dvd_pow _ (by omega : 3 ≤ K)) hP0_1
  have hP0_2_3 : (Polynomial.X - Polynomial.C 2) ^ 3 ∣ P0 :=
    dvd_trans (pow_dvd_pow _ (by omega : 3 ≤ K)) hP0_2
  have hP0_1_2 : (Polynomial.X - Polynomial.C 1) ^ 2 ∣ P0 :=
    dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ K)) hP0_1
  have hP0_2_2 : (Polynomial.X - Polynomial.C 2) ^ 2 ∣ P0 :=
    dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ K)) hP0_2
  have hP0_eval1 : P0.eval 1 = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hP0_1
  have hP0_eval2 : P0.eval 2 = 0 := eval_eq_zero_of_dvd_X_sub_C_pow (by omega) hP0_2
  have hP0_nonneg : ∀ u : ℝ, 0 ≤ cut P0 u := by
    intro u
    by_cases hmem : 1 ≤ u ∧ u ≤ 2
    · rw [cut_of_mem hmem.1 hmem.2, hP0_def]
      dsimp only [K]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [pow_mul, pow_mul]
      exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (pow_nonneg (sq_nonneg _) _)
    · rw [cut_of_not_mem hmem]
  have hP0_shell : ∀ u : ℝ, 5 / 4 ≤ u → u ≤ 7 / 4 → (1 / 16 : ℝ) ^ K ≤ cut P0 u := by
    intro u hu1 hu2
    rw [cut_of_mem (by linarith) (by linarith), hP0_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    have h1 : (1 / 4 : ℝ) ^ K ≤ (u - 1) ^ K := pow_le_pow_left₀ (by norm_num) (by linarith) K
    have h2 : (1 / 4 : ℝ) ^ K ≤ (u - 2) ^ K := by
      have heven : (u - 2) ^ K = (2 - u) ^ K := by
        dsimp only [K]
        rw [pow_mul, pow_mul]
        congr 1; ring
      rw [heven]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) K
    calc (1 / 16 : ℝ) ^ K = (1 / 4 : ℝ) ^ K * (1 / 4 : ℝ) ^ K := by rw [← mul_pow]; norm_num
      _ ≤ (u - 1) ^ K * (u - 2) ^ K := mul_le_mul h1 h2 (by positivity) (pow_nonneg (by linarith) K)
  -- Collect all L-independent constants
  obtain ⟨B0, hB0, hB0_le⟩ := cut_bdd P0
  obtain ⟨B1, hB1, hB1_le⟩ := cut_bdd (Polynomial.derivative P0)
  obtain ⟨B2, hB2, hB2_le⟩ := cut_bdd (Polynomial.derivative (Polynomial.derivative P0))
  let Pvol : Polynomial ℝ := P0 * Polynomial.X ^ (q + 1)
  have hPvol_1 : (Polynomial.X - Polynomial.C 1) ^ K ∣ Pvol := dvd_mul_of_dvd_left hP0_1 _
  have hPvol_2 : (Polynomial.X - Polynomial.C 2) ^ K ∣ Pvol := dvd_mul_of_dvd_left hP0_2 _
  obtain ⟨C_V, hCV0, hCV⟩ := norm_ibp_poly_full_le Pvol K hPvol_1 hPvol_2
  obtain ⟨C_0, hC0_nn, hC0⟩ := norm_ibp_poly_full_le P0 K hP0_1 hP0_2
  obtain ⟨C_tail, hCtail0, hCtail⟩ := poisson_Fn_tail P0 hP0_1_3 hP0_2_3
  obtain ⟨C_leM, hCleM0, hCleM⟩ := fourier_Fn_zero_le_M P0 hP0_1_2 hP0_2_2
  obtain ⟨C_gtM, hCgtM0, hCgtM⟩ := fourier_Fn_zero_gt_M P0 hP0_1_2 hP0_2_2
  set V : ℝ := (MeasureTheory.volume (ball q)).toReal
  set D_α : ℝ := max 1 ((2 : ℝ) ^ ((q + 1 : ℝ) - α / 2))
  have hDα_pos : 0 < D_α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set c0 : ℝ := (1 / 16 : ℝ) ^ K / (12 * Real.pi)
  have hc0_pos : 0 < c0 := by positivity
  set A_q : ℝ := (56 * (q : ℝ)) ^ q
  set C_lat_all : ℝ :=
    |V| * C_V +
    5 * (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * (C_0 + B1 + B2) +
    (1 / (2 * Real.pi)) * (5 * 56 * (q : ℝ) * (9 : ℝ) ^ q * A_q * B0 +
      (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * (C_tail + C_leM + C_gtM))
  set C_up : ℝ := B0 * CE * D_α * (56 * (q : ℝ)) ^ ((q + 2 : ℝ) - α / 2)
  -- Key inequality for all sufficiently large L : ℕ
  have hkey : ∀ L : ℕ, 1 ≤ L → X0 ≤ Real.sqrt ((56 * q * L ^ 4 : ℕ) : ℝ) →
      c0 * (L : ℝ) ^ (4 * q + 2) ≤
        C_lat_all * (L : ℝ) ^ (4 * q + 1) + C_up * (L : ℝ) ^ ((4 * q + 8 : ℝ) - 2 * α) := by
    intro L hL hLX0
    set M_nat : ℕ := 56 * q * L ^ 4
    set M : ℝ := (M_nat : ℝ)
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hq1 : 1 ≤ q := by omega
    have hMnat1 : 1 ≤ M_nat := by
      have hL4 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L hL
      calc 1 ≤ 56 * 1 * 1 := by norm_num
        _ ≤ 56 * q * L ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_left 56 hq1) hL4
    have hM1 : 1 ≤ M := by dsimp only [M]; exact_mod_cast hMnat1
    have hMpos : 0 < M := by linarith
    have hM_eq : M = 56 * (q : ℝ) * (L : ℝ) ^ 4 := by dsimp [M, M_nat]; push_cast; ring
    let g_test : ℝ → ℂ := fun y => Complex.ofReal (P0.eval (y / M)) * cexp2pi y
    have hg_cont : Continuous g_test :=
      (Complex.continuous_ofReal.comp (P0.continuous.comp (continuous_id.div_const M))).mul continuous_cexp2pi
    let J_lat : ℂ := ∫ y in M..(2 * M), (latticeCount q (Real.sqrt y) : ℂ) * g_test y
    let J_vol : ℂ := ∫ y in M..(2 * M), (V * y ^ (q + 1) : ℂ) * g_test y
    let J : ℂ := ∫ y in M..(2 * M), (E q (Real.sqrt y) : ℂ) * g_test y
    have hlat_eq_sum : ∀ y ∈ Set.Icc M (2 * M),
        (latticeCount q (Real.sqrt y) : ℂ) * g_test y =
          ∑ p ∈ B2M q M_nat, (if rad p ≤ y then (1 : ℂ) else 0) * g_test y := by
      intro y hy
      have h1 := latticeCount_sqrt_eq_sum_indicator q M_nat (by linarith [hy.1]) hy.2
      have h1c : (latticeCount q (Real.sqrt y) : ℂ) =
          ∑ p ∈ B2M q M_nat, if rad p ≤ y then (1 : ℂ) else 0 := by
        have := congrArg (Complex.ofReal) h1
        simpa [apply_ite Complex.ofReal] using this
      rw [h1c, Finset.sum_mul]
    have hterm_int : ∀ p ∈ B2M q M_nat,
        IntervalIntegrable (fun y => (if rad p ≤ y then (1 : ℂ) else 0) * g_test y) volume M (2 * M) := by
      intro p hp
      have hrad2 : rad p ≤ 2 * M := by
        rw [rad_le_iff p (by linarith)]
        exact (Finset.mem_filter.mp hp).2
      by_cases hRM : rad p ≤ M
      · refine (hg_cont.intervalIntegrable M (2 * M)).congr ?_
        intro y hy
        rw [Set.uIoc_of_le (by linarith)] at hy
        simp [hRM.trans hy.1.le]
      · push Not at hRM
        have h1 : IntervalIntegrable (fun y => (if rad p ≤ y then (1 : ℂ) else 0) * g_test y) volume M (rad p) := by
          refine (intervalIntegrable_const (c := (0 : ℂ))).congr_ae ?_
          have hne : ∀ᵐ y ∂volume, y ≠ rad p := by simp [ae_iff]
          filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with y hy hyne
          rw [Set.uIoc_of_le hRM.le] at hy
          simp [not_le.mpr (lt_of_le_of_ne hy.2 hyne)]
        have h2 : IntervalIntegrable (fun y => (if rad p ≤ y then (1 : ℂ) else 0) * g_test y) volume (rad p) (2 * M) := by
          refine (hg_cont.intervalIntegrable (rad p) (2 * M)).congr ?_
          intro y hy
          rw [Set.uIoc_of_le hrad2] at hy
          simp [hy.1.le]
        exact h1.trans h2
    have hJlat_int : IntervalIntegrable (fun y => (latticeCount q (Real.sqrt y) : ℂ) * g_test y) volume M (2 * M) := by
      have hsum_int : IntervalIntegrable
          (∑ p ∈ B2M q M_nat, fun y => (if rad p ≤ y then (1 : ℂ) else 0) * g_test y) volume M (2 * M) :=
        IntervalIntegrable.sum (B2M q M_nat) hterm_int
      refine hsum_int.congr ?_
      intro y hy
      simp only [Finset.sum_apply]
      rw [Set.uIoc_of_le (by linarith)] at hy
      exact (hlat_eq_sum y ⟨hy.1.le, hy.2⟩).symm
    have hJvol_int : IntervalIntegrable (fun y => (V * y ^ (q + 1) : ℂ) * g_test y) volume M (2 * M) := by
      apply Continuous.intervalIntegrable
      exact (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow (q + 1))).mul hg_cont
    have hJ_split : J = J_lat - J_vol := by
      have hcongr : J = ∫ y in M..(2 * M),
          ((latticeCount q (Real.sqrt y) : ℂ) * g_test y - (V * y ^ (q + 1) : ℂ) * g_test y) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le (by linarith)] at hy
        have hsqrt : (Real.sqrt y) ^ (2 * q + 2) = y ^ (q + 1) := by
          have : 2 * q + 2 = 2 * (q + 1) := by ring
          rw [this, pow_mul, Real.sq_sqrt (by linarith [hy.1])]
        simp only [E, V, hsqrt]
        push_cast
        ring
      rw [hcongr, intervalIntegral.integral_sub hJlat_int hJvol_int]
    have hJ_up : ‖J‖ ≤ C_up * (L : ℝ) ^ ((4 * q + 8 : ℝ) - 2 * α) := by
      have hconst_bd : ‖J‖ ≤ (B0 * CE * D_α * M ^ ((q + 1 : ℝ) - α / 2)) * M := by
        have hlen : |2 * M - M| = M := by rw [show 2 * M - M = M by ring, abs_of_pos hMpos]
        have hb : ‖J‖ ≤ (B0 * CE * D_α * M ^ ((q + 1 : ℝ) - α / 2)) * |2 * M - M| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
          rw [Set.uIoc_of_le (by linarith)] at hy
          have hypos : 0 < y := by linarith [hy.1]
          have hsq_ge : X0 ≤ Real.sqrt y := hLX0.trans (Real.sqrt_le_sqrt hy.1.le)
          have hE_bd := hO_bd (Real.sqrt y) hsq_ge
          rw [Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg y) _)] at hE_bd
          have hrp_eq : (Real.sqrt y) ^ ((2 * q + 2 : ℝ) - α) = y ^ ((q + 1 : ℝ) - α / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hypos.le]
            congr 1; ring
          rw [hrp_eq] at hE_bd
          have hy_rpow : y ^ ((q + 1 : ℝ) - α / 2) ≤ D_α * M ^ ((q + 1 : ℝ) - α / 2) := by
            by_cases hexp : 0 ≤ (q + 1 : ℝ) - α / 2
            · have h1 : y ^ ((q + 1 : ℝ) - α / 2) ≤ (2 * M) ^ ((q + 1 : ℝ) - α / 2) :=
                Real.rpow_le_rpow hypos.le hy.2 hexp
              rw [Real.mul_rpow (by norm_num) hMpos.le] at h1
              exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hMpos.le _))
            · push Not at hexp
              have h1 : y ^ ((q + 1 : ℝ) - α / 2) ≤ M ^ ((q + 1 : ℝ) - α / 2) :=
                Real.rpow_le_rpow_of_nonpos hMpos hy.1.le hexp.le
              calc y ^ ((q + 1 : ℝ) - α / 2) ≤ 1 * M ^ ((q + 1 : ℝ) - α / 2) := by linarith
                _ ≤ D_α * M ^ ((q + 1 : ℝ) - α / 2) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hMpos.le _)
          have hP_bd : |P0.eval (y / M)| ≤ B0 := by
            have h1 : 1 ≤ y / M := (one_le_div hMpos).mpr hy.1.le
            have h2 : y / M ≤ 2 := (div_le_iff₀ hMpos).mpr hy.2
            have := hB0_le (y / M)
            rwa [cut_of_mem h1 h2] at this
          simp only [g_test, norm_mul, norm_cexp2pi, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hE_CE : |E q (Real.sqrt y)| ≤ CE * (D_α * M ^ ((q + 1 : ℝ) - α / 2)) :=
            hE_bd.trans ((mul_le_mul_of_nonneg_right (le_max_left C_E 0) (Real.rpow_nonneg hypos.le _)).trans
              (mul_le_mul_of_nonneg_left hy_rpow hCE_nn))
          calc |E q (Real.sqrt y)| * |P0.eval (y / M)|
              ≤ (CE * (D_α * M ^ ((q + 1 : ℝ) - α / 2))) * B0 :=
                mul_le_mul hE_CE hP_bd (abs_nonneg _) (by positivity)
            _ = B0 * CE * D_α * M ^ ((q + 1 : ℝ) - α / 2) := by ring
        rwa [hlen] at hb
      refine hconst_bd.trans_eq ?_
      have hM_mul : M ^ ((q + 1 : ℝ) - α / 2) * M = M ^ ((q + 2 : ℝ) - α / 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one M]
        rw [← Real.rpow_add hMpos]
        congr 1; ring
      rw [mul_assoc, hM_mul, hM_eq, Real.mul_rpow (by positivity) (by positivity)]
      have hL4 : ((L : ℝ) ^ 4) ^ ((q + 2 : ℝ) - α / 2) = (L : ℝ) ^ ((4 * q + 8 : ℝ) - 2 * α) := by
        rw [← Real.rpow_natCast (L : ℝ) 4, ← Real.rpow_mul hLpos.le]
        congr 1; push_cast; ring
      rw [hL4]
      dsimp only [C_up]
      ring
    have hJvol_bd : ‖J_vol‖ ≤ |V| * C_V := by
      have heq : J_vol = (V : ℂ) * (M : ℂ) ^ (q + 1) *
          ∫ y in M..(2 * M), Complex.ofReal (Pvol.eval (y / M)) * cexp2pi y := by
        dsimp [J_vol, g_test]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ => ?_
        simp only [Pvol, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          div_pow, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
        have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMpos.ne'
        field_simp [hMne]
      rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hMpos.le]
      have h1 := hCV M hM1
      have hpow_le : M ^ (q + 1) * M / M ^ K ≤ 1 := by
        have hK_ge2 : q + 2 ≤ K := by dsimp [K]; omega
        rw [div_le_one (pow_pos hMpos K), ← pow_succ]
        exact pow_le_pow_right₀ hM1 hK_ge2
      calc |V| * M ^ (q + 1) * ‖∫ y in M..(2 * M), Complex.ofReal (Pvol.eval (y / M)) * cexp2pi y‖
          ≤ |V| * M ^ (q + 1) * (C_V * M / M ^ K) := by gcongr
        _ = |V| * C_V * (M ^ (q + 1) * M / M ^ K) := by ring
        _ ≤ |V| * C_V * 1 := by gcongr
        _ = |V| * C_V := mul_one _
    let S0 : ℂ := ∑ p ∈ B2M q M_nat, (cut P0 (rad p / M) : ℂ) * cexp2pi (rad p)
    let MainSum : ℂ := ∑ n ∈ (Finset.range (2 * M_nat)).filter (fun n => M_nat < n),
      (r2q q n : ℂ) * (((cut P0 ((n : ℝ) / M) * Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..(2 * M - (n : ℝ)), cexp2pi s / (Real.sqrt s : ℂ))
    have hJlat_ibp := Jlat_ibp_bound q L K P0 C_0 B1 B2 hC0_nn hB1 hB2 hq1 hL (by omega)
      hP0_eval1 hP0_2_2 hB1_le hB2_le hC0
    have hS0_err := S0_poisson_bound q L P0 B0 C_tail C_leM C_gtM hB0 hCtail0 hCleM0 hCgtM0 hq hL
      hP0_eval2 hB0_le hCtail hCleM hCgtM
    have hMain_im := MainSum_im_lower q L K P0 hq1 hL hP0_nonneg hP0_shell
    -- Combine upper and lower bounds on J.im
    have hdiff_total : ‖J - (-(1 / (2 * Real.pi * Complex.I)) * MainSum)‖ ≤
        C_lat_all * (L : ℝ) ^ (4 * q + 1) := by
      have hid : J - (-(1 / (2 * Real.pi * Complex.I)) * MainSum) =
          -J_vol + (J_lat - -(1 / (2 * Real.pi * Complex.I)) * S0) +
            -(1 / (2 * Real.pi * Complex.I)) * (S0 - MainSum) := by
        rw [hJ_split]; ring
      rw [hid]
      have hLpow0 : (1 : ℝ) ≤ (L : ℝ) ^ (4 * q + 1) := one_le_pow₀ hL1
      have hLpow1 : (L : ℝ) ^ (4 * q) ≤ (L : ℝ) ^ (4 * q + 1) :=
        pow_le_pow_right₀ hL1 (by omega)
      have hnorm_S0 : ‖-(1 / (2 * Real.pi * Complex.I)) * (S0 - MainSum)‖ ≤
          (1 / (2 * Real.pi)) * (5 * 56 * (q : ℝ) * (9 : ℝ) ^ q * A_q * B0 * (L : ℝ) ^ (4 * q + 1) +
            (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * (C_tail + C_leM + C_gtM) * (L : ℝ) ^ (4 * q)) := by
        rw [norm_mul, norm_neg, norm_div, norm_one, norm_two_pi_I]
        exact mul_le_mul_of_nonneg_left hS0_err (by positivity)
      calc ‖-J_vol + (J_lat - -(1 / (2 * Real.pi * Complex.I)) * S0) +
              -(1 / (2 * Real.pi * Complex.I)) * (S0 - MainSum)‖
          ≤ ‖-J_vol + (J_lat - -(1 / (2 * Real.pi * Complex.I)) * S0)‖ +
              ‖-(1 / (2 * Real.pi * Complex.I)) * (S0 - MainSum)‖ := norm_add_le _ _
        _ ≤ ‖-J_vol‖ + ‖J_lat - -(1 / (2 * Real.pi * Complex.I)) * S0‖ +
              ‖-(1 / (2 * Real.pi * Complex.I)) * (S0 - MainSum)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ |V| * C_V * (L : ℝ) ^ (4 * q + 1) +
              5 * (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * (C_0 + B1 + B2) * (L : ℝ) ^ (4 * q + 1) +
              (1 / (2 * Real.pi)) * (5 * 56 * (q : ℝ) * (9 : ℝ) ^ q * A_q * B0 * (L : ℝ) ^ (4 * q + 1) +
                (9 : ℝ) ^ q * (2 : ℝ) ^ q * A_q * (C_tail + C_leM + C_gtM) * (L : ℝ) ^ (4 * q + 1)) := by
            rw [norm_neg]
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact hJvol_bd.trans (le_mul_of_one_le_right (by positivity) hLpow0)
            · exact hJlat_ibp.trans (by gcongr)
            · exact hnorm_S0.trans (by gcongr)
        _ = C_lat_all * (L : ℝ) ^ (4 * q + 1) := by dsimp only [C_lat_all]; ring
    have hJim_le : J.im ≤ ‖J‖ := Complex.im_le_norm J
    have hsub_im : (-(1 / (2 * Real.pi * Complex.I)) * MainSum).im - J.im ≤
        ‖J - (-(1 / (2 * Real.pi * Complex.I)) * MainSum)‖ := by
      have : (-(1 / (2 * Real.pi * Complex.I)) * MainSum - J).im ≤
          ‖-(1 / (2 * Real.pi * Complex.I)) * MainSum - J‖ := Complex.im_le_norm _
      rw [Complex.sub_im, norm_sub_rev] at this
      exact this
    linarith
  -- Contradiction as L -> oo
  have htend1 : Tendsto (fun L : ℕ => C_lat_all * ((L : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul C_lat_all
  have htend2 : Tendsto (fun L : ℕ => C_up * (L : ℝ) ^ (6 - 2 * α)) atTop (𝓝 0) := by
    have hneg : 6 - 2 * α < 0 := by linarith
    have hr := (tendsto_rpow_neg_atTop (by linarith : 0 < -(6 - 2 * α))).comp tendsto_natCast_atTop_atTop
    have hr2 : Tendsto (fun L : ℕ => (L : ℝ) ^ (6 - 2 * α)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_neg] using hr
    simpa using hr2.const_mul C_up
  have htend_sum : Tendsto (fun L : ℕ => C_lat_all * ((L : ℝ))⁻¹ + C_up * (L : ℝ) ^ (6 - 2 * α))
      atTop (𝓝 0) := by
    simpa using htend1.add htend2
  have hev_small := (tendsto_order.mp htend_sum).2 c0 hc0_pos
  have hev_X0 : ∀ᶠ L : ℕ in atTop, X0 ≤ Real.sqrt ((56 * q * L ^ 4 : ℕ) : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨max 1 (Nat.ceil (max X0 0)), fun L hL => ?_⟩
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have hLX : max X0 0 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hL))
    have h1 : (L : ℝ) ^ 2 ≤ (56 * q * L ^ 4 : ℕ) := by
      push_cast
      have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      have hL24 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1r (by omega)
      nlinarith only [hL24, hq1r, hL1r]
    calc X0 ≤ max X0 0 := le_max_left _ _
      _ ≤ (L : ℝ) := hLX
      _ = Real.sqrt ((L : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg L)).symm
      _ ≤ Real.sqrt ((56 * q * L ^ 4 : ℕ) : ℝ) := Real.sqrt_le_sqrt h1
  obtain ⟨L, hL1, hLX, hlt⟩ :=
    ((Filter.eventually_ge_atTop (1 : ℕ)).and (hev_X0.and hev_small)).exists
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hk := hkey L hL1 hLX
  have hdiv := div_le_div_of_nonneg_right hk (pow_pos hLpos (4 * q + 2)).le
  have hlhs : c0 * (L : ℝ) ^ (4 * q + 2) / (L : ℝ) ^ (4 * q + 2) = c0 :=
    mul_div_cancel_right₀ c0 (pow_pos hLpos _).ne'
  have hrhs1 : C_lat_all * (L : ℝ) ^ (4 * q + 1) / (L : ℝ) ^ (4 * q + 2) = C_lat_all * ((L : ℝ))⁻¹ := by
    have hpow : (L : ℝ) ^ (4 * q + 2) = (L : ℝ) ^ (4 * q + 1) * (L : ℝ) := by
      rw [show 4 * q + 2 = (4 * q + 1) + 1 by ring, pow_succ]
    rw [hpow, mul_div_assoc, div_mul_eq_div_div, div_self (pow_pos hLpos _).ne', one_div]
  have hrhs2 : C_up * (L : ℝ) ^ ((4 * q + 8 : ℝ) - 2 * α) / (L : ℝ) ^ (4 * q + 2) =
      C_up * (L : ℝ) ^ (6 - 2 * α) := by
    rw [mul_div_assoc, ← Real.rpow_natCast (L : ℝ) (4 * q + 2), ← Real.rpow_sub hLpos]
    congr 2; push_cast; ring
  rw [hlhs, add_div, hrhs1, hrhs2] at hdiv
  linarith

end Arxiv191206263H1

theorem OMA.solution : OMA.R_arxiv_1912_06263_R1.H1 := Arxiv191206263H1.h1_main
