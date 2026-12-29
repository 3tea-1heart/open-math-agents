import OMAReductions.R_mo_514194_R2_H4_R1

-- Step mo-514194.R2.H4.R1.H1: hypothesis H1 of reduction mo-514194.R2.H4.R1
-- Credit: @benfavre

open MeasureTheory Filter
open scoped Topology BigOperators

private noncomputable def e0 (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

private lemma e0_ne_zero (t : ℝ) : e0 t ≠ 0 :=
  Complex.exp_ne_zero _

private lemma norm_e0 (t : ℝ) : ‖e0 t‖ = 1 := by
  unfold e0
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_e0 : Continuous e0 := by
  unfold e0
  fun_prop

private lemma integral_Icc_e0_zpow (m : ℤ) :
    (∫ t in Set.Icc (0 : ℝ) 1, (e0 t) ^ m) = if m = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [if_neg hm]
    let c : ℂ := (2 * Real.pi * (m : ℝ) : ℝ) * Complex.I
    have hc : c ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr hm))
    have hfun : ∀ t : ℝ, (e0 t) ^ m = Complex.exp (c * (t : ℂ)) := fun t => by
      unfold e0 c
      rw [← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    simp_rw [hfun]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ)))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : c * (1 : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold c
      push_cast
      ring
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h1,
      Complex.exp_int_mul_two_pi_mul_I, sub_self]

private lemma integral_binom (r : ℝ) (hr0 : 0 < r) (n k : ℕ) (hk : k ≤ n) :
    (∫ t in Set.Icc (0 : ℝ) 1,
      (1 + (r : ℂ) * e0 t) ^ n * ((r : ℂ) * e0 t) ^ (-(k : ℤ))) = (n.choose k : ℂ) := by
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hrew : ∀ t : ℝ,
      (1 + (r : ℂ) * e0 t) ^ n * ((r : ℂ) * e0 t) ^ (-(k : ℤ)) =
        ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℂ) * (r : ℂ) ^ ((j : ℤ) - (k : ℤ))) * (e0 t) ^ ((j : ℤ) - (k : ℤ)) := by
    intro t
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz : ((r : ℂ) * e0 t) ^ j * ((r : ℂ) * e0 t) ^ (-(k : ℤ)) =
        (r : ℂ) ^ ((j : ℤ) - (k : ℤ)) * (e0 t) ^ ((j : ℤ) - (k : ℤ)) := by
      rw [← zpow_natCast ((r : ℂ) * e0 t) j, ← zpow_add₀ (mul_ne_zero hrne (e0_ne_zero t)),
        mul_zpow, sub_eq_add_neg]
    calc
      ((r : ℂ) * e0 t) ^ j * (n.choose j : ℂ) * ((r : ℂ) * e0 t) ^ (-(k : ℤ))
          = (n.choose j : ℂ) * (((r : ℂ) * e0 t) ^ j * ((r : ℂ) * e0 t) ^ (-(k : ℤ))) := by ring
      _ = (n.choose j : ℂ) * ((r : ℂ) ^ ((j : ℤ) - (k : ℤ)) * (e0 t) ^ ((j : ℤ) - (k : ℤ))) := by
        rw [hz]
      _ = ((n.choose j : ℂ) * (r : ℂ) ^ ((j : ℤ) - (k : ℤ))) * (e0 t) ^ ((j : ℤ) - (k : ℤ)) := by
        ring
  simp_rw [hrew]
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul, integral_Icc_e0_zpow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
      simp [hne]
    · intro hkmem
      exact False.elim (hkmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  · intro j _
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    refine Continuous.continuousOn ?_
    exact continuous_const.mul (continuous_e0.zpow₀ _ (fun t => Or.inl (e0_ne_zero t)))

private lemma integral_neg_binom (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) (s : ℤ) :
    (∫ t in Set.Icc (0 : ℝ) 1,
      (1 / (1 - (r : ℂ) * e0 t) ^ (n + 1)) * ((r : ℂ) * e0 t) ^ s) =
    if s ≤ 0 then ((s.natAbs + n).choose n : ℂ) else 0 := by
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hnorm_z : ∀ t : ℝ, ‖(r : ℂ) * e0 t‖ = r := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_e0, mul_one]
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let f : ℕ → ℝ → ℂ := fun m t =>
    (((m + n).choose n : ℂ) * ((r : ℂ) * e0 t) ^ m) * ((r : ℂ) * e0 t) ^ s
  let bound : ℕ → ℝ → ℝ := fun m _ => ((m + n).choose n : ℝ) * r ^ m * r ^ s
  have hsum_bound : Summable (fun m : ℕ => ((m + n).choose n : ℝ) * r ^ m * r ^ s) := by
    have h0 := (hasSum_choose_mul_geometric_of_norm_lt_one n
      (show ‖r‖ < 1 by rw [Real.norm_of_nonneg hr0.le]; exact hr1)).summable
    exact h0.mul_right (r ^ s)
  have hInt : HasSum (fun m : ℕ => ∫ t, f m t ∂μ)
      (∫ t, (1 / (1 - (r : ℂ) * e0 t) ^ (n + 1)) * ((r : ℂ) * e0 t) ^ s ∂μ) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence bound
    · intro m
      have hcont : Continuous (f m) := by
        unfold f
        exact ((continuous_const.mul ((continuous_const.mul continuous_e0).pow m)).mul
          ((continuous_const.mul continuous_e0).zpow₀ s
            (fun t => Or.inl (mul_ne_zero hrne (e0_ne_zero t)))))
      exact hcont.aestronglyMeasurable
    · intro m
      filter_upwards with t
      unfold f bound
      rw [norm_mul, norm_mul, norm_pow, norm_zpow, hnorm_z t, Complex.norm_natCast]
    · exact ae_of_all μ (fun _ => hsum_bound)
    · exact integrable_const (∑' m : ℕ, ((m + n).choose n : ℝ) * r ^ m * r ^ s)
    · filter_upwards with t
      have hlt : ‖(r : ℂ) * e0 t‖ < 1 := by rw [hnorm_z t]; exact hr1
      exact (hasSum_choose_mul_geometric_of_norm_lt_one n hlt).mul_right (((r : ℂ) * e0 t) ^ s)
  have hterm : ∀ m : ℕ, (∫ t, f m t ∂μ) =
      if (m : ℤ) + s = 0 then ((m + n).choose n : ℂ) else 0 := by
    intro m
    have hfeq : ∀ t : ℝ, f m t =
        (((m + n).choose n : ℂ) * (r : ℂ) ^ ((m : ℤ) + s)) * (e0 t) ^ ((m : ℤ) + s) := by
      intro t
      unfold f
      have hz : ((r : ℂ) * e0 t) ^ m * ((r : ℂ) * e0 t) ^ s =
          (r : ℂ) ^ ((m : ℤ) + s) * (e0 t) ^ ((m : ℤ) + s) := by
        rw [← zpow_natCast ((r : ℂ) * e0 t) m, ← zpow_add₀ (mul_ne_zero hrne (e0_ne_zero t)),
          mul_zpow]
      calc
        ((m + n).choose n : ℂ) * ((r : ℂ) * e0 t) ^ m * ((r : ℂ) * e0 t) ^ s
            = ((m + n).choose n : ℂ) * (((r : ℂ) * e0 t) ^ m * ((r : ℂ) * e0 t) ^ s) := by ring
        _ = ((m + n).choose n : ℂ) * ((r : ℂ) ^ ((m : ℤ) + s) * (e0 t) ^ ((m : ℤ) + s)) := by
          rw [hz]
        _ = (((m + n).choose n : ℂ) * (r : ℂ) ^ ((m : ℤ) + s)) * (e0 t) ^ ((m : ℤ) + s) := by
          ring
    simp_rw [hfeq, MeasureTheory.integral_const_mul]
    change (((m + n).choose n : ℂ) * (r : ℂ) ^ ((m : ℤ) + s)) *
      (∫ t in Set.Icc (0 : ℝ) 1, (e0 t) ^ ((m : ℤ) + s)) = _
    rw [integral_Icc_e0_zpow]
    by_cases hms : (m : ℤ) + s = 0
    · simp [hms]
    · simp [hms]
  have htsum : (∫ t in Set.Icc (0 : ℝ) 1,
      (1 / (1 - (r : ℂ) * e0 t) ^ (n + 1)) * ((r : ℂ) * e0 t) ^ s) =
      ∑' m : ℕ, if (m : ℤ) + s = 0 then ((m + n).choose n : ℂ) else 0 := by
    rw [← hInt.tsum_eq]
    congr 1
    funext m
    exact hterm m
  rw [htsum]
  split_ifs with hs
  · rw [tsum_eq_single s.natAbs]
    · have h0 : (s.natAbs : ℤ) + s = 0 := by omega
      rw [if_pos h0]
    · intro m hm
      have hne : (m : ℤ) + s ≠ 0 := by omega
      rw [if_neg hne]
  · have hzero : ∀ m : ℕ, (if (m : ℤ) + s = 0 then ((m + n).choose n : ℂ) else 0) = 0 := fun m => by
      have hne : (m : ℤ) + s ≠ 0 := by omega
      rw [if_neg hne]
    simp_rw [hzero]
    simp

private lemma choose_sum_identity (n k : ℕ) (hn : n ≠ 0) (hk : 3 * k < n) :
    (((2 * n - 3 * k).choose n : ℂ) + ((2 * n - 3 * k - 1).choose n : ℂ)) =
      3 * ((2 * n - 3 * k).choose n : ℂ) * ((n : ℂ) - 2 * (k : ℂ)) / (2 * (n : ℂ) - 3 * (k : ℂ)) := by
  have hden : (2 * (n : ℂ) - 3 * (k : ℂ)) ≠ 0 := by
    have hpos : (0 : ℝ) < 2 * (n : ℝ) - 3 * (k : ℝ) := by
      have : (3 * k : ℝ) < (n : ℝ) := by exact_mod_cast hk
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
    have hne : (2 * (n : ℝ) - 3 * (k : ℝ) : ℝ) ≠ 0 := hpos.ne'
    exact_mod_cast hne
  rw [eq_div_iff hden]
  have hnat : (2 * n - 3 * k) * (2 * n - 3 * k - 1).choose n =
      (n - 3 * k) * (2 * n - 3 * k).choose n := by
    set m := 2 * n - 3 * k - 1
    have hm1 : 2 * n - 3 * k = m + 1 := by omega
    have hm2 : n - 3 * k = m + 1 - n := by omega
    rw [hm1, hm2]
    have h := Nat.add_one_mul_choose_eq m (m - n)
    have h1 : (m + 1).choose (m - n + 1) = (m + 1).choose n := by
      have hs := Nat.choose_symm (by omega : m - n + 1 ≤ m + 1)
      have heq : m + 1 - (m - n + 1) = n := by omega
      rw [heq] at hs
      exact hs.symm
    have h2 : m.choose (m - n) = m.choose n := by
      have hs := Nat.choose_symm (by omega : m - n ≤ m)
      have heq : m - (m - n) = n := by omega
      rw [heq] at hs
      exact hs.symm
    have h3 : m - n + 1 = m + 1 - n := by omega
    rw [h1, h2, h3] at h
    linarith
  have hcast : ((2 * n - 3 * k : ℕ) : ℂ) * ((2 * n - 3 * k - 1).choose n : ℂ) =
      ((n - 3 * k : ℕ) : ℂ) * ((2 * n - 3 * k).choose n : ℂ) := by
    exact_mod_cast hnat
  have hc1 : ((2 * n - 3 * k : ℕ) : ℂ) = 2 * (n : ℂ) - 3 * (k : ℂ) := by
    rw [Nat.cast_sub (by omega : 3 * k ≤ 2 * n)]
    push_cast
    ring
  have hc2 : ((n - 3 * k : ℕ) : ℂ) = (n : ℂ) - 3 * (k : ℂ) := by
    rw [Nat.cast_sub (by omega : 3 * k ≤ n)]
    push_cast
    ring
  rw [hc1, hc2] at hcast
  linear_combination hcast

theorem OMA.solution : OMA.R_mo_514194_R2_H4_R1.H1 := by
  intro n k hkn
  dsimp only
  let f0 : ℝ → ℂ := fun t => (1 / (1 - ((1 / 4 : ℝ) : ℂ) * e0 t) ^ (n + 1)) *
    (((1 / 4 : ℝ) : ℂ) * e0 t) ^ (-(k : ℤ))
  let f1 : ℝ → ℂ := fun t => (1 / (1 - ((1 / 2 : ℝ) : ℂ) * e0 t) ^ (n + 1)) *
    (((1 / 2 : ℝ) : ℂ) * e0 t) ^ (-((n - k : ℕ) : ℤ))
  let f2 : ℝ → ℂ := fun t => ((1 + ((1 / 4 : ℝ) : ℂ) * e0 t) /
    (1 - ((1 / 4 : ℝ) : ℂ) * e0 t) ^ (n + 1)) *
    (((1 / 4 : ℝ) : ℂ) * e0 t) ^ ((3 * (k : ℤ)) - (n : ℤ))
  let f3 : ℝ → ℂ := fun t => (1 + ((1 / 3 : ℝ) : ℂ) * e0 t) ^ n *
    (((1 / 3 : ℝ) : ℂ) * e0 t) ^ (-(k : ℤ))
  let f4 : ℝ → ℂ := f3
  let F : Fin 5 → ℝ → ℂ := ![f0, f1, f2, f3, f4]
  have hfactor : ∀ a : Fin 5 → ℝ,
      (1 + Complex.exp ((2 * Real.pi * a 2 : ℝ) * Complex.I) / 4) /
          ((1 - Complex.exp ((2 * Real.pi * a 0 : ℝ) * Complex.I) / 4) *
            (1 - Complex.exp ((2 * Real.pi * a 1 : ℝ) * Complex.I) / 2) *
            (1 - Complex.exp ((2 * Real.pi * a 2 : ℝ) * Complex.I) / 4)) *
        ((1 + Complex.exp ((2 * Real.pi * a 3 : ℝ) * Complex.I) / 3) *
            (1 + Complex.exp ((2 * Real.pi * a 4 : ℝ) * Complex.I) / 3) /
          (Complex.exp ((2 * Real.pi * a 1 : ℝ) * Complex.I) / 2 *
            (Complex.exp ((2 * Real.pi * a 2 : ℝ) * Complex.I) / 4) *
            ((1 - Complex.exp ((2 * Real.pi * a 0 : ℝ) * Complex.I) / 4) *
              (1 - Complex.exp ((2 * Real.pi * a 1 : ℝ) * Complex.I) / 2) *
              (1 - Complex.exp ((2 * Real.pi * a 2 : ℝ) * Complex.I) / 4)))) ^ n *
        ((Complex.exp ((2 * Real.pi * a 2 : ℝ) * Complex.I) / 4) ^ 3 *
            (Complex.exp ((2 * Real.pi * a 1 : ℝ) * Complex.I) / 2) /
          (Complex.exp ((2 * Real.pi * a 0 : ℝ) * Complex.I) / 4 *
            (Complex.exp ((2 * Real.pi * a 3 : ℝ) * Complex.I) / 3) *
            (Complex.exp ((2 * Real.pi * a 4 : ℝ) * Complex.I) / 3))) ^ k =
      ∏ j : Fin 5, F j (a j) := by
    intro a
    rw [Fin.prod_univ_five]
    change _ = f0 (a 0) * f1 (a 1) * f2 (a 2) * f3 (a 3) * f4 (a 4)
    have h4 : ∀ t : ℝ, Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) / 4 =
        ((1 / 4 : ℝ) : ℂ) * e0 t := fun t => by unfold e0; push_cast; ring
    have h2 : ∀ t : ℝ, Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) / 2 =
        ((1 / 2 : ℝ) : ℂ) * e0 t := fun t => by unfold e0; push_cast; ring
    have h3 : ∀ t : ℝ, Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) / 3 =
        ((1 / 3 : ℝ) : ℂ) * e0 t := fun t => by unfold e0; push_cast; ring
    simp_rw [h4, h2, h3]
    set u := ((1 / 4 : ℝ) : ℂ) * e0 (a 0)
    set v := ((1 / 2 : ℝ) : ℂ) * e0 (a 1)
    set w := ((1 / 4 : ℝ) : ℂ) * e0 (a 2)
    set x := ((1 / 3 : ℝ) : ℂ) * e0 (a 3)
    set y := ((1 / 3 : ℝ) : ℂ) * e0 (a 4)
    have hu0 : u ≠ 0 := mul_ne_zero (by norm_num) (e0_ne_zero _)
    have hv0 : v ≠ 0 := mul_ne_zero (by norm_num) (e0_ne_zero _)
    have hw0 : w ≠ 0 := mul_ne_zero (by norm_num) (e0_ne_zero _)
    have hx0 : x ≠ 0 := mul_ne_zero (by norm_num) (e0_ne_zero _)
    have hy0 : y ≠ 0 := mul_ne_zero (by norm_num) (e0_ne_zero _)
    have h1u : 1 - u ≠ 0 := by
      intro h
      have hnorm : ‖u‖ = 1 / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_e0, mul_one]
      have : u = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one] at hnorm
      norm_num at hnorm
    have h1v : 1 - v ≠ 0 := by
      intro h
      have hnorm : ‖v‖ = 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_e0, mul_one]
      have : v = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one] at hnorm
      norm_num at hnorm
    have h1w : 1 - w ≠ 0 := by
      intro h
      have hnorm : ‖w‖ = 1 / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_e0, mul_one]
      have : w = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one] at hnorm
      norm_num at hnorm
    change (1 + w) / ((1 - u) * (1 - v) * (1 - w)) *
        ((1 + x) * (1 + y) / (v * w * ((1 - u) * (1 - v) * (1 - w)))) ^ n *
        (w ^ 3 * v / (u * x * y)) ^ k =
      ((1 / (1 - u) ^ (n + 1)) * u ^ (-(k : ℤ))) *
      ((1 / (1 - v) ^ (n + 1)) * v ^ (-((n - k : ℕ) : ℤ))) *
      (((1 + w) / (1 - w) ^ (n + 1)) * w ^ ((3 * (k : ℤ)) - (n : ℤ))) *
      ((1 + x) ^ n * x ^ (-(k : ℤ))) *
      ((1 + y) ^ n * y ^ (-(k : ℤ)))
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
      zpow_neg, zpow_natCast]
    have hvw : w ^ ((3 * (k : ℤ)) - (n : ℤ)) = (w ^ 3) ^ k / w ^ n := by
      rw [zpow_sub₀ hw0, ← pow_mul, ← zpow_natCast w (3 * k), ← zpow_natCast w n]
      push_cast
      rfl
    rw [hvw]
    have hv_eq : v ^ n = v ^ (n - k) * v ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    simp only [div_pow, mul_pow]
    field_simp
    rw [hv_eq]
    ring
  simp_rw [hfactor]
  have hpi : (volume : Measure (Fin 5 → ℝ)).restrict (Set.Icc (0 : Fin 5 → ℝ) 1) =
      Measure.pi (fun _ : Fin 5 => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
    have hset : Set.Icc (0 : Fin 5 → ℝ) 1 = Set.univ.pi (fun _ : Fin 5 => Set.Icc (0 : ℝ) 1) :=
      (Set.pi_univ_Icc (0 : Fin 5 → ℝ) 1).symm
    rw [hset]
    exact Measure.restrict_pi_pi (fun _ : Fin 5 => (volume : Measure ℝ)) _
  rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod F, Fin.prod_univ_five]
  change (∫ t in Set.Icc (0 : ℝ) 1, f0 t) * (∫ t in Set.Icc (0 : ℝ) 1, f1 t) *
    (∫ t in Set.Icc (0 : ℝ) 1, f2 t) * (∫ t in Set.Icc (0 : ℝ) 1, f3 t) *
    (∫ t in Set.Icc (0 : ℝ) 1, f4 t) = _
  have hI0 : (∫ t in Set.Icc (0 : ℝ) 1, f0 t) = ((n + k).choose n : ℂ) := by
    have h := integral_neg_binom (1 / 4) (by norm_num) (by norm_num) n (-(k : ℤ))
    have hle : -(k : ℤ) ≤ 0 := by omega
    rw [if_pos hle] at h
    simpa [f0, add_comm] using h
  have hI1 : (∫ t in Set.Icc (0 : ℝ) 1, f1 t) = ((2 * n - k).choose n : ℂ) := by
    have h := integral_neg_binom (1 / 2) (by norm_num) (by norm_num) n (-((n - k : ℕ) : ℤ))
    have hle : -((n - k : ℕ) : ℤ) ≤ 0 := by omega
    rw [if_pos hle] at h
    have hadd : n - k + n = 2 * n - k := by omega
    simpa [f1, hadd] using h
  have hI3 : (∫ t in Set.Icc (0 : ℝ) 1, f3 t) = (n.choose k : ℂ) :=
    integral_binom (1 / 3) (by norm_num) n k hkn
  have hI4 : (∫ t in Set.Icc (0 : ℝ) 1, f4 t) = (n.choose k : ℂ) := hI3
  have hI2 : (∫ t in Set.Icc (0 : ℝ) 1, f2 t) =
      (if (3 * (k : ℤ) - (n : ℤ)) ≤ 0 then (((3 * (k : ℤ) - (n : ℤ)).natAbs + n).choose n : ℂ)
        else 0) +
      (if (3 * (k : ℤ) - (n : ℤ) + 1) ≤ 0 then
        (((3 * (k : ℤ) - (n : ℤ) + 1).natAbs + n).choose n : ℂ) else 0) := by
    have hsplit : ∀ t : ℝ, f2 t =
        (1 / (1 - ((1 / 4 : ℝ) : ℂ) * e0 t) ^ (n + 1)) *
          (((1 / 4 : ℝ) : ℂ) * e0 t) ^ (3 * (k : ℤ) - (n : ℤ)) +
        (1 / (1 - ((1 / 4 : ℝ) : ℂ) * e0 t) ^ (n + 1)) *
          (((1 / 4 : ℝ) : ℂ) * e0 t) ^ (3 * (k : ℤ) - (n : ℤ) + 1) := by
      intro t
      dsimp only [f2]
      have hw0 : ((1 / 4 : ℝ) : ℂ) * e0 t ≠ 0 := mul_ne_zero (by norm_num) (e0_ne_zero t)
      rw [zpow_add_one₀ hw0]
      ring
    simp_rw [hsplit]
    have h1w : ∀ t : ℝ, 1 - ((1 / 4 : ℝ) : ℂ) * e0 t ≠ 0 := fun t h => by
      have hnorm : ‖((1 / 4 : ℝ) : ℂ) * e0 t‖ = 1 / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_e0, mul_one]
      have : ((1 / 4 : ℝ) : ℂ) * e0 t = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one] at hnorm
      norm_num at hnorm
    have hint1 : IntegrableOn (fun t : ℝ => (1 / (1 - ((1 / 4 : ℝ) : ℂ) * e0 t) ^ (n + 1)) *
        (((1 / 4 : ℝ) : ℂ) * e0 t) ^ (3 * (k : ℤ) - (n : ℤ))) (Set.Icc (0 : ℝ) 1) := by
      refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
      exact (continuous_const.div ((continuous_const.sub (continuous_const.mul continuous_e0)).pow _)
        (fun t => pow_ne_zero _ (h1w t))).mul
        ((continuous_const.mul continuous_e0).zpow₀ _
          (fun t => Or.inl (mul_ne_zero (by norm_num) (e0_ne_zero t))))
    have hint2 : IntegrableOn (fun t : ℝ => (1 / (1 - ((1 / 4 : ℝ) : ℂ) * e0 t) ^ (n + 1)) *
        (((1 / 4 : ℝ) : ℂ) * e0 t) ^ (3 * (k : ℤ) - (n : ℤ) + 1)) (Set.Icc (0 : ℝ) 1) := by
      refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
      exact (continuous_const.div ((continuous_const.sub (continuous_const.mul continuous_e0)).pow _)
        (fun t => pow_ne_zero _ (h1w t))).mul
        ((continuous_const.mul continuous_e0).zpow₀ _
          (fun t => Or.inl (mul_ne_zero (by norm_num) (e0_ne_zero t))))
    rw [MeasureTheory.integral_add hint1 hint2,
      integral_neg_binom (1 / 4) (by norm_num) (by norm_num) n (3 * (k : ℤ) - (n : ℤ)),
      integral_neg_binom (1 / 4) (by norm_num) (by norm_num) n (3 * (k : ℤ) - (n : ℤ) + 1)]
  rw [hI0, hI1, hI2, hI3]
  by_cases hdiv : k ≤ n / 3
  · rw [if_pos hdiv]
    by_cases hn0 : n = 0
    · subst hn0
      have hk0 : k = 0 := by omega
      subst hk0
      simp
    · rw [if_neg hn0]
      by_cases h3k : 3 * k = n
      · have hs1 : 3 * (k : ℤ) - (n : ℤ) ≤ 0 := by omega
        have hs2 : ¬ 3 * (k : ℤ) - (n : ℤ) + 1 ≤ 0 := by omega
        rw [if_pos hs1, if_neg hs2, add_zero]
        have ha1 : (3 * (k : ℤ) - (n : ℤ)).natAbs + n = n := by omega
        have ha2 : 2 * n - 3 * k = n := by omega
        rw [ha1, ha2, Nat.choose_self]
        have hden : (2 * (n : ℂ) - 3 * (k : ℂ)) ≠ 0 := by
          have hkpos : 0 < k := by omega
          have : (2 * (n : ℝ) - 3 * (k : ℝ)) = 3 * (k : ℝ) := by
            have : (n : ℝ) = 3 * (k : ℝ) := by exact_mod_cast h3k.symm
            linarith
          have hne : (2 * (n : ℝ) - 3 * (k : ℝ)) ≠ 0 := by
            rw [this]
            positivity
          exact_mod_cast hne
        have hnum : (n : ℂ) = 3 * (k : ℂ) := by exact_mod_cast h3k.symm
        rw [eq_div_iff hden, hnum]
        push_cast
        ring
      · have hlt : 3 * k < n := by omega
        have hs1 : 3 * (k : ℤ) - (n : ℤ) ≤ 0 := by omega
        have hs2 : 3 * (k : ℤ) - (n : ℤ) + 1 ≤ 0 := by omega
        rw [if_pos hs1, if_pos hs2]
        have ha1 : (3 * (k : ℤ) - (n : ℤ)).natAbs + n = 2 * n - 3 * k := by omega
        have ha2 : (3 * (k : ℤ) - (n : ℤ) + 1).natAbs + n = 2 * n - 3 * k - 1 := by omega
        rw [ha1, ha2, choose_sum_identity n k hn0 hlt]
        ring
  · rw [if_neg hdiv]
    have hs1 : ¬ 3 * (k : ℤ) - (n : ℤ) ≤ 0 := by omega
    have hs2 : ¬ 3 * (k : ℤ) - (n : ℤ) + 1 ≤ 0 := by omega
    rw [if_neg hs1, if_neg hs2]
    simp
