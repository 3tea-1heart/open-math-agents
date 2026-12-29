import OMAStatements.S_mo_412168_c2

namespace OMA.P_mo_412168_c2

open OMA.S_mo_412168_c2 Complex

/-- the cube root of unity -/
noncomputable def w : ℂ := exp (2 * Real.pi / 3 * I)

lemma w_eq : w = -1 / 2 + (Real.sqrt 3 : ℂ) / 2 * I := by
  have h1 : (2 * Real.pi / 3 * I : ℂ) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [w, h1, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

lemma sq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma w_sum : 1 + w + w ^ 2 = 0 := by
  rw [w_eq]
  linear_combination (1 / 4 : ℂ) * (Real.sqrt 3 : ℂ) ^ 2 * I_sq - (1 / 4 : ℂ) * sq3

lemma w_cube : w ^ 3 = 1 := by linear_combination (w - 1) * w_sum

lemma w_pow (q r : ℕ) : w ^ (3 * q + r) = w ^ r := by
  rw [pow_add, pow_mul, w_cube, one_pow, one_mul]

lemma w_filter (s : ℕ) : 1 + w ^ s + w ^ (2 * s) = if s % 3 = 0 then 3 else 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ s = 3 * q + r := ⟨s / 3, s % 3, by omega, by omega⟩
  have h2 : 2 * (3 * q + r) = 3 * (2 * q) + 2 * r := by ring
  rw [h2, w_pow, w_pow]
  interval_cases r
  · simp; norm_num
  · have : (3 * q + 1) % 3 ≠ 0 := by omega
    rw [if_neg this]; linear_combination w_sum
  · have : (3 * q + 2) % 3 ≠ 0 := by omega
    rw [if_neg this]; linear_combination w_sum + w * w_cube

/-- the discrete Fourier form of `t_k` -/
lemma t_eq (k : ℕ) (hk : k < 3) (z : ℂ) :
    t k z = (exp z + w ^ (2 * k) * exp (w * z) + w ^ (4 * k) * exp (w ^ 2 * z)) / 3 := by
  have e : ∀ x : ℂ, HasSum (fun n : ℕ => x ^ n / (n.factorial : ℂ)) (exp x) := fun x => by
    rw [exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h := (((e z).add ((e (w * z)).mul_left (w ^ (2 * k)))).add
    ((e (w ^ 2 * z)).mul_left (w ^ (4 * k)))).div_const 3
  have hg : ∀ n : ℕ, (z ^ n / (n.factorial : ℂ) + w ^ (2 * k) * ((w * z) ^ n / (n.factorial : ℂ)) +
      w ^ (4 * k) * ((w ^ 2 * z) ^ n / (n.factorial : ℂ))) / 3 =
      z ^ n / (n.factorial : ℂ) * ((if (2 * k + n) % 3 = 0 then 3 else 0) / 3) := by
    intro n
    rw [← w_filter]
    ring
  simp only [hg] at h
  have hi : Function.Injective (fun n : ℕ => 3 * n + k) := fun a b hab => by
    simp only at hab; omega
  rw [← hi.hasSum_iff] at h
  · rw [t, ← h.tsum_eq]
    congr 1
    ext n
    have : (2 * k + (3 * n + k)) % 3 = 0 := by omega
    simp [Function.comp, this]
  · intro n hn
    have : (2 * k + n) % 3 ≠ 0 := by
      intro h0
      exact hn ⟨n / 3, by simp only; omega⟩
    simp [this]

lemma t_cos (k : ℕ) (hk : k < 3) (z : ℂ) :
    t k z = (exp z + 2 * exp (-z / 2) *
      cos ((Real.sqrt 3 : ℂ) / 2 * z - 2 * Real.pi / 3 * k)) / 3 := by
  rw [t_eq k hk, Complex.cos]
  have h4 : w ^ (4 * k) = exp (2 * Real.pi / 3 * k * I) := by
    have : 4 * k = 3 * k + k := by ring
    rw [this, w_pow, w, ← exp_nat_mul]; congr 1; ring
  have h2 : w ^ (2 * k) = exp (-(2 * Real.pi / 3 * k * I)) := by
    have h6 : w ^ (2 * k) * w ^ (4 * k) = 1 := by
      rw [← pow_add, show 2 * k + 4 * k = 3 * (2 * k) + 0 by ring, w_pow, pow_zero]
    rw [exp_neg, ← h4]
    exact eq_inv_of_mul_eq_one_left h6
  have hw2 : w ^ 2 = -1 / 2 - (Real.sqrt 3 : ℂ) / 2 * I := by
    linear_combination w_sum - w_eq
  have a1 : exp (-(2 * Real.pi / 3 * k * I)) * exp (w * z) = exp (-z / 2) *
      exp (((Real.sqrt 3 : ℂ) / 2 * z - 2 * Real.pi / 3 * k) * I) := by
    rw [← exp_add, ← exp_add, w_eq]; congr 1; ring
  have a2 : exp (2 * Real.pi / 3 * k * I) * exp (w ^ 2 * z) = exp (-z / 2) *
      exp (-((Real.sqrt 3 : ℂ) / 2 * z - 2 * Real.pi / 3 * k) * I) := by
    rw [← exp_add, ← exp_add, hw2]; congr 1; ring
  rw [h2, h4, a1, a2]; ring

/-- the centres of the discs -/
noncomputable def a (k n : ℕ) : ℝ :=
  2 / Real.sqrt 3 * (2 * Real.pi / 3 * k + Real.pi / 2 - n * Real.pi)

lemma t_shift (k : ℕ) (hk : k < 3) (n : ℕ) (u : ℂ) :
    t k (a k n + u) = (exp (a k n + u) - 2 * exp (-(a k n + u) / 2) *
      ((-1) ^ n * sin ((Real.sqrt 3 : ℂ) / 2 * u))) / 3 := by
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    intro h; have := sq3; rw [h] at this; norm_num at this
  have h1 : (Real.sqrt 3 : ℂ) / 2 * (a k n + u) - 2 * Real.pi / 3 * k =
      ((Real.sqrt 3 : ℂ) / 2 * u + Real.pi / 2) - n * Real.pi := by
    rw [a]; push_cast; field_simp; ring
  rw [t_cos k hk, h1, Complex.cos_antiperiodic.sub_nat_mul_eq, Complex.cos_add_pi_div_two]
  ring

lemma sin_lower : ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℂ, ‖u‖ = 1 → δ ≤ ‖sin ((Real.sqrt 3 : ℂ) / 2 * u)‖ := by
  have hc : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  obtain ⟨u₀, hu₀, hmin⟩ := hc.exists_isMinOn (NormedSpace.sphere_nonempty.2 zero_le_one)
    (f := fun u : ℂ => ‖sin ((Real.sqrt 3 : ℂ) / 2 * u)‖) (by fun_prop)
  refine ⟨_, ?_, fun u hu => hmin (by simpa using hu)⟩
  have hu1 : ‖u₀‖ = 1 := by simpa using hu₀
  rw [norm_pos_iff]
  intro h0
  obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.1 h0
  have hn := congrArg norm hm
  rw [norm_mul, norm_mul, hu1, norm_div, norm_real, norm_real, norm_intCast,
    Real.norm_of_nonneg (Real.sqrt_nonneg 3), Real.norm_of_nonneg Real.pi_pos.le] at hn
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := by positivity
  have h32 : Real.sqrt 3 < 2 := by nlinarith
  norm_num at hn
  rcases eq_or_ne m 0 with rfl | hm0
  · norm_num at hn
  · have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    nlinarith [Real.pi_gt_three]

lemma t_diff (k : ℕ) (hk : k < 3) : Differentiable ℂ (t k) := by
  have : t k = fun z => (exp z + w ^ (2 * k) * exp (w * z) + w ^ (4 * k) * exp (w ^ 2 * z)) / 3 :=
    funext (t_eq k hk)
  rw [this]; fun_prop

lemma a_tendsto (k : ℕ) : Filter.Tendsto (a k) Filter.atTop Filter.atBot := by
  unfold a
  apply Filter.Tendsto.const_mul_atBot (by positivity)
  simp only [sub_eq_add_neg]
  apply Filter.tendsto_atBot_add_const_left
  apply Filter.tendsto_neg_atTop_atBot.comp
  exact tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos

end OMA.P_mo_412168_c2

open OMA.S_mo_412168_c2 OMA.P_mo_412168_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_412168_c2.main := by
  intro k hk c hfin
  obtain ⟨R, hR⟩ := hfin.isBounded.exists_norm_le
  obtain ⟨δ, hδ, hsin⟩ := sin_lower
  -- the lower bound for the variation of `t k` on the circle tends to infinity
  have hlim : Filter.Tendsto (fun n => 2 * δ / 3 * Real.exp (-(a k n + 1) / 2))
      Filter.atTop Filter.atTop := by
    apply Filter.Tendsto.const_mul_atTop (by positivity)
    apply Real.tendsto_exp_atTop.comp
    have h1 : Filter.Tendsto (fun n => -(a k n)) Filter.atTop Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop.comp (a_tendsto k)
    have h2 := Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) h1
    refine (h2.atTop_div_const (r := 2) (by norm_num)).congr fun n => ?_
    ring
  obtain ⟨n, hn1, hn2, hn3⟩ := ((hlim.eventually_ge_atTop (2 * (‖c‖ + 1) + 3)).and
    (((a_tendsto k).eventually_le_atBot (-1)).and
      ((a_tendsto k).eventually_le_atBot (-|R| - 2)))).exists
  set A : ℝ := a k n with hA
  have hcen : t k (A : ℂ) = Complex.exp A / 3 := by
    have := t_shift k hk n 0
    simpa using this
  have hcenn : ‖t k (A : ℂ)‖ ≤ 1 / 3 := by
    rw [hcen, norm_div, Complex.norm_exp, Complex.ofReal_re]
    have : Real.exp A ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    norm_num; linarith
  have hsph : ∀ z ∈ Metric.sphere (A : ℂ) 1, 2 * (‖c‖ + 1) ≤ ‖t k z - t k (A : ℂ)‖ := by
    intro z hz
    obtain ⟨u, rfl⟩ : ∃ u, z = A + u := ⟨z - A, by ring⟩
    have hu : ‖u‖ = 1 := by simpa using hz
    have hre := abs_le.1 ((Complex.abs_re_le_norm u).trans hu.le)
    have hs := hsin u hu
    have e1 : ‖Complex.exp (A + u)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp; linarith [hre.2]
    have e2 : Real.exp (-(A + 1) / 2) ≤ ‖Complex.exp (-(A + u) / 2)‖ := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have : (-((A : ℂ) + u) / 2).re = -(A + u.re) / 2 := by
        simp
      rw [this]; linarith [hre.2]
    have e3 : ‖2 * Complex.exp (-(A + u) / 2) *
        ((-1) ^ n * Complex.sin ((Real.sqrt 3 : ℂ) / 2 * u))‖ ≥
        2 * Real.exp (-(A + 1) / 2) * δ := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      norm_num only [Complex.norm_ofNat]
      gcongr
    have e4 : 2 * Complex.exp (-(A + u) / 2) *
        ((-1) ^ n * Complex.sin ((Real.sqrt 3 : ℂ) / 2 * u)) =
        Complex.exp (A + u) - 3 * t k (A : ℂ) - 3 * (t k (A + u) - t k (A : ℂ)) := by
      rw [t_shift k hk n u, ← hA]; ring
    rw [e4] at e3
    have e5 := norm_sub_le (Complex.exp (A + u) - 3 * t k (A : ℂ))
      (3 * (t k (A + u) - t k (A : ℂ)))
    have e6 := norm_sub_le (Complex.exp (A + u)) (3 * t k (A : ℂ))
    rw [norm_mul, Complex.norm_ofNat] at e5 e6
    linarith
  have hsub := (t_diff k hk).diffContOnCl.ball_subset_image_closedBall
    (z₀ := (A : ℂ)) (r := 1) one_pos hsph ?_
  · have hc : c ∈ Metric.ball (t k (A : ℂ)) (2 * (‖c‖ + 1) / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have := norm_sub_le c (t k (A : ℂ))
      linarith
    obtain ⟨z, hz, hzc⟩ := hsub hc
    have h1 := hR z hzc
    have h2 : ‖z - A‖ ≤ 1 := by simpa [dist_eq_norm] using hz
    have h3 := (Complex.abs_re_le_norm (z - A)).trans h2
    have h4 := (Complex.abs_re_le_norm z).trans h1
    have h5 := abs_le.1 h3
    have h6 := abs_le.1 h4
    simp only [Complex.sub_re, Complex.ofReal_re] at h5
    linarith [le_abs_self R]
  · intro hev
    have hE : ∀ z, t k z = t k (A : ℂ) := by
      have ha : AnalyticOnNhd ℂ (t k) Set.univ := fun z _ => (t_diff k hk).analyticAt z
      have := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => t k (A : ℂ))
        (fun z _ => analyticAt_const) isPreconnected_univ (Set.mem_univ (A : ℂ))
        (hev.mono fun z hz => not_not.1 hz)
      exact fun z => this (Set.mem_univ z)
    have := hsph (A + 1) (by simp)
    rw [hE, sub_self, norm_zero] at this
    linarith [norm_nonneg c]
