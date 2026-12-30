import OMAStatements.S_mo_224713_c2
open OMA.S_mo_224713_c2 Filter Topology

namespace OMA.P_mo_224713_c2

theorem exp_lin {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∀ z, f z ≠ 0) (B : ℕ → ℝ)
    (hB : ∀ R : ℕ, ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ Real.exp (B R))
    (hlim : Tendsto (fun R : ℕ => B R / (R : ℝ) ^ 2) atTop (𝓝 0)) :
    ∃ A C : ℂ, ∀ z, f z = Complex.exp (A + C * z) := by
  have hd : Differentiable ℂ (fun z => deriv f z / f z) := by
    intro z
    exact ((hf.contDiff (n := 2)).differentiable_deriv_two z).div (hf z) (hne z)
  obtain ⟨g0, hg0⟩ := hd.isExactOn_univ
  have hg0' : ∀ z, HasDerivAt g0 (deriv f z / f z) z := fun z => hg0 z (Set.mem_univ z)
  have hconst : ∀ z, f z * Complex.exp (-g0 z) = f 0 * Complex.exp (-g0 0) := by
    have hD : ∀ z, HasDerivAt (fun z => f z * Complex.exp (-g0 z)) 0 z := by
      intro z
      have h := (hf z).hasDerivAt.mul ((hg0' z).neg.cexp)
      refine h.congr_deriv ?_
      have e : f z * (deriv f z / f z) = deriv f z := mul_div_cancel₀ _ (hne z)
      linear_combination (-Complex.exp (-g0 z)) * e
    intro z
    exact is_const_of_deriv_eq_zero (fun z => (hD z).differentiableAt) (fun z => (hD z).deriv) z 0
  obtain ⟨c, hc⟩ : ∃ c, Complex.exp c = f 0 * Complex.exp (-g0 0) :=
    ⟨Complex.log (f 0 * Complex.exp (-g0 0)),
      Complex.exp_log (mul_ne_zero (hne 0) (Complex.exp_ne_zero _))⟩
  set g : ℂ → ℂ := fun z => g0 z + c with hg
  have hgd : Differentiable ℂ g := fun z => ((hg0' z).differentiableAt).add_const c
  have hfg : ∀ z, f z = Complex.exp (g z) := by
    intro z
    rw [hg]
    simp only [Complex.exp_add]
    rw [hc, ← hconst z, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  have hre : ∀ R : ℕ, ∀ z : ℂ, ‖z‖ < R → (g z).re ≤ |B R| + 1 := by
    intro R z hz
    have h := hB R z hz
    rw [hfg, Complex.norm_exp, Real.exp_le_exp] at h
    linarith [le_abs_self (B R)]
  have h2 : ∀ z, iteratedDeriv 2 g z = 0 := by
    intro z
    have hb : ∀ᶠ R : ℕ in atTop, ‖iteratedDeriv 2 g z‖ ≤
        64 * |B R / (R : ℝ) ^ 2| + (64 + 96 * ‖g 0‖) * (1 / (R : ℝ)) ^ 2 := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (4 * ‖z‖) + 1)] with R hR
      have hR1 : 4 * ‖z‖ < R := by
        have := Nat.le_ceil (4 * ‖z‖)
        have h3 : ((Nat.ceil (4 * ‖z‖) + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hR
        push_cast at h3
        linarith
      have hR0 : (0 : ℝ) < R := lt_of_le_of_lt (by positivity) hR1
      have key := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := z)
        (R := (R : ℝ) / 4) (C := 2 * (|B R| + 1) + 3 * ‖g 0‖) (f := g) 2 (by positivity)
        hgd.diffContOnCl (by
          intro w hw
          have hw1 : ‖w‖ ≤ R / 2 := by
            have : ‖w - z‖ = R / 4 := by simpa [dist_eq_norm] using hw
            have h4 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
            linarith
          have hbc := Complex.borelCaratheodory (f := g) (M := |B R| + 1) (R := (R : ℝ)) (z := w)
            (by positivity) hgd.differentiableOn
            (fun y hy => hre R y (by simpa using hy)) hR0 (by simp; linarith)
          have hp : 0 < (R : ℝ) - ‖w‖ := by linarith
          have e1 : 2 * (|B R| + 1) * ‖w‖ / (R - ‖w‖) ≤ 2 * (|B R| + 1) := by
            rw [div_le_iff₀ hp]
            have : 0 ≤ |B R| := abs_nonneg _
            nlinarith
          have e2 : ‖g 0‖ * (R + ‖w‖) / (R - ‖w‖) ≤ 3 * ‖g 0‖ := by
            rw [div_le_iff₀ hp]
            have : 0 ≤ ‖g 0‖ := norm_nonneg _
            nlinarith
          linarith)
      refine key.trans (le_of_eq ?_)
      rw [abs_div, abs_of_pos (show (0 : ℝ) < (R : ℝ) ^ 2 by positivity)]
      simp only [Nat.factorial]
      push_cast
      field_simp
      ring
    have hl : Tendsto (fun R : ℕ => 64 * |B R / (R : ℝ) ^ 2| +
        (64 + 96 * ‖g 0‖) * (1 / (R : ℝ)) ^ 2) atTop (𝓝 0) := by
      have h1 := (hlim.abs.const_mul 64).add
        (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul (64 + 96 * ‖g 0‖))
      simpa using h1
    have := ge_of_tendsto hl hb
    exact norm_le_zero_iff.1 this
  have hdg : Differentiable ℂ (deriv g) := (hgd.contDiff (n := 2)).differentiable_deriv_two
  have hdc : ∀ z, deriv g z = deriv g 0 := by
    intro z
    refine is_const_of_deriv_eq_zero hdg (fun y => ?_) z 0
    have := h2 y
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  refine ⟨g 0, deriv g 0, fun z => ?_⟩
  rw [hfg z]
  congr 1
  have hD : ∀ z, HasDerivAt (fun z => g z - deriv g 0 * z) 0 z := by
    intro z
    have h := (hgd z).hasDerivAt.sub ((hasDerivAt_id z).const_mul (deriv g 0))
    rw [hdc z] at h
    refine h.congr_deriv ?_
    simp
  have := is_const_of_deriv_eq_zero (fun z => (hD z).differentiableAt) (fun z => (hD z).deriv) z 0
  simp only [mul_zero, sub_zero] at this
  linear_combination this

theorem base_eq (n : ℕ) : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl

theorem norm_term (s : ℂ) (a : ℝ) (n : ℕ) :
    ‖(Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)‖ =
      Real.exp (-a * n) * ((n : ℝ) + 1) ^ (-s.re) := by
  rw [norm_mul, base_eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Complex.neg_re]

theorem term_bound {a : ℝ} (ha : 0 < a) (R : ℕ) (s : ℂ) (hs : ‖s‖ ≤ R) (n : ℕ) :
    ‖(Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)‖ ≤
      (R.factorial / (a / 2) ^ R * Real.exp (a / 2)) * Real.exp (-(a / 2)) ^ n := by
  rw [norm_term]
  have h1 : ((n : ℝ) + 1) ^ (-s.re) ≤ ((n : ℝ) + 1) ^ R := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le
    · have : (0 : ℝ) ≤ n := by positivity
      linarith
    · have := Complex.abs_re_le_norm s
      have := neg_abs_le s.re
      linarith
  have h2 := Real.pow_div_factorial_le_exp (a / 2 * ((n : ℝ) + 1)) (by positivity) R
  rw [mul_pow, div_le_iff₀ (by positivity)] at h2
  have h3 : ((n : ℝ) + 1) ^ R ≤
      R.factorial / (a / 2) ^ R * Real.exp (a / 2 * ((n : ℝ) + 1)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc _ ≤ Real.exp (-a * n) *
        (R.factorial / (a / 2) ^ R * Real.exp (a / 2 * ((n : ℝ) + 1))) := by
        gcongr
        exact h1.trans h3
    _ = R.factorial / (a / 2) ^ R * (Real.exp (-a * n) * Real.exp (a / 2 * ((n : ℝ) + 1))) := by
        ring
    _ = R.factorial / (a / 2) ^ R * (Real.exp (a / 2) * Real.exp (-(a / 2)) ^ n) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
    _ = _ := by ring

theorem summable_bound {a : ℝ} (ha : 0 < a) (K : ℝ) :
    Summable (fun n : ℕ => K * Real.exp (-(a / 2)) ^ n) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (by rw [Real.exp_lt_one_iff]; linarith)).mul_left K

theorem summable_term {a : ℝ} (ha : 0 < a) (s : ℂ) :
    Summable (fun n : ℕ => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) :=
  Summable.of_norm_bounded (summable_bound ha _)
    (term_bound ha (Nat.ceil ‖s‖) s (Nat.le_ceil _))

theorem differentiable_phi {a : ℝ} (ha : 0 < a) : Differentiable ℂ (fun s => phi s a) := by
  intro s
  obtain ⟨R, hR⟩ := exists_nat_gt ‖s‖
  have h : DifferentiableOn ℂ (fun s => phi s a) (Metric.ball 0 R) := by
    unfold phi
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_bound ha _) ?_
      Metric.isOpen_ball (fun n w hw => term_bound ha R w (by simpa using (le_of_lt (by simpa using hw))) n)
    intro n
    have h0 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    exact fun w _ => (((differentiableAt_id.neg).const_cpow (Or.inl h0)).const_mul _).differentiableWithinAt
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hR))

theorem phi_growth {a : ℝ} (ha : 0 < a) : ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ s : ℂ, ‖s‖ < R →
    ‖phi s a‖ ≤ Real.exp (R * Real.log R + R * |Real.log (a / 2)| + Real.log K) := by
  have hlt : Real.exp (-(a / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  refine ⟨Real.exp (a / 2) * (1 - Real.exp (-(a / 2)))⁻¹,
    mul_pos (Real.exp_pos _) (inv_pos.2 (by linarith)), fun R s hs => ?_⟩
  have hK : 0 < Real.exp (a / 2) * (1 - Real.exp (-(a / 2)))⁻¹ :=
    mul_pos (Real.exp_pos _) (inv_pos.2 (by linarith))
  have h := tsum_of_norm_bounded (summable_bound ha _).hasSum (term_bound ha R s hs.le)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt] at h
  refine h.trans ?_
  have hR0 : (0 : ℝ) < R := lt_of_le_of_lt (norm_nonneg _) hs
  rw [Real.exp_add, Real.exp_add, Real.exp_log hK]
  have e1 : (R.factorial : ℝ) ≤ Real.exp (R * Real.log R) := by
    rw [Real.exp_nat_mul, Real.exp_log hR0]
    exact_mod_cast Nat.factorial_le_pow R
  have e2 : ((a / 2) ^ R)⁻¹ ≤ Real.exp (R * |Real.log (a / 2)|) := by
    rw [Real.exp_nat_mul, ← inv_pow]
    gcongr
    calc (a / 2)⁻¹ = Real.exp (- Real.log (a / 2)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ ≤ _ := by
          gcongr
          exact neg_le_abs _
  calc _ = R.factorial * ((a / 2) ^ R)⁻¹ * (Real.exp (a / 2) * (1 - Real.exp (-(a / 2)))⁻¹) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ _ := by gcongr

theorem growth_lim (c d : ℝ) : Tendsto (fun R : ℕ => ((R : ℝ) * Real.log R + R * c + d) / (R : ℝ) ^ 2)
    atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h1' := h1.comp tendsto_natCast_atTop_atTop (α := ℕ)
  have h2 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h3 := (h1'.add (h2.const_mul c)).add ((h2.pow 2).const_mul d)
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have : (0 : ℝ) < R := by exact_mod_cast hR
  simp only [Function.comp]
  field_simp

theorem partA {a : ℝ} (ha : 0 < a) : ∃ s : ℂ, phi s a = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hK, hg⟩ := phi_growth ha
  obtain ⟨A, C, h⟩ := exp_lin (differentiable_phi ha) hcon _ hg (growth_lim _ _)
  set x : ℂ := (Real.exp (-a) : ℂ) with hx
  have hx1 : ‖x‖ < 1 := by
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hx0 : x ≠ 0 := by rw [hx]; exact_mod_cast (Real.exp_pos (-a)).ne'
  have hxn : ∀ n : ℕ, (Real.exp (-a * n) : ℂ) = x ^ n := by
    intro n
    rw [hx, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have h1x : 1 - x ≠ 0 := by
    intro h0
    have : x = 1 := by linear_combination -h0
    rw [this] at hx1
    simp at hx1
  have c0 := tsum_choose_mul_geometric_of_norm_lt_one 0 hx1
  have c1 := tsum_choose_mul_geometric_of_norm_lt_one 1 hx1
  have c2 := tsum_choose_mul_geometric_of_norm_lt_one 2 hx1
  have v0 : phi 0 a = 1 / (1 - x) := by
    rw [phi]
    simp only [hxn]
    simpa using c0
  have v1 : phi (-1) a = 1 / (1 - x) ^ 2 := by
    rw [phi]
    simp only [hxn]
    rw [← c1]
    congr 1
    ext n
    simp
    ring
  have v2 : phi (-2) a = 2 / (1 - x) ^ 3 - 1 / (1 - x) ^ 2 := by
    rw [phi]
    simp only [hxn]
    have s1 := (summable_choose_mul_geometric_of_norm_lt_one 1 hx1)
    have s2 := (summable_choose_mul_geometric_of_norm_lt_one 2 hx1)
    have e : 2 / (1 - x) ^ 3 - 1 / (1 - x) ^ 2 =
        ∑' n : ℕ, (2 * (((n + 2).choose 2 : ℕ) * x ^ n) - ((n + 1).choose 1 : ℕ) * x ^ n) := by
      rw [(s2.mul_left 2).tsum_sub s1, tsum_mul_left, c1, c2]
      ring
    rw [e]
    congr 1
    ext n
    have h2 : (((n + 2).choose 2 : ℕ) : ℂ) = ((n : ℂ) + 2) * (n + 1) / 2 := by
      rw [Nat.cast_choose_two]
      push_cast
      ring
    rw [h2]
    have h3 : ((n : ℂ) + 1) ^ (-(-2) : ℂ) = ((n : ℂ) + 1) ^ 2 := by
      rw [neg_neg]
      exact_mod_cast Complex.cpow_natCast ((n : ℂ) + 1) 2
    rw [h3]
    simp
    ring
  have hrel : phi 0 a * phi (-2) a = phi (-1) a ^ 2 := by
    have e0 := h 0
    have e1 := h (-1)
    have e2 := h (-2)
    rw [e0, e1, e2, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [v0, v1, v2] at hrel
  field_simp at hrel
  apply hx0
  linear_combination hrel

theorem hasDeriv_cpow (c : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (t : ℂ) ^ (c - 1)) t := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ c) (c * (t : ℂ) ^ (c - 1) * 1) (t : ℂ) :=
    (hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simpa using ht))
  simpa using h1.comp_ofReal

/-- First comparison: the power varies little on a unit interval. -/
theorem cpow_diff {u : ℂ} (hu : 1 / 2 ≤ u.re) (hu2 : ‖u‖ ≤ 2) {X t : ℝ} (hX : 1 ≤ X)
    (ht : t ∈ Set.Icc X (X + 1)) :
    ‖(t : ℂ) ^ (-u) - (X : ℂ) ^ (-u)‖ ≤ 2 * X ^ (-(3 / 2) : ℝ) := by
  have hX0 : 0 < X := by linarith
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun y : ℝ => (y : ℂ) ^ (-u))
    (f' := fun y : ℝ => (-u) * (y : ℂ) ^ (-u - 1)) (a := X) (b := X + 1)
    (C := 2 * X ^ (-(3 / 2) : ℝ))
    (fun y hy => (hasDeriv_cpow (-u) (lt_of_lt_of_le hX0 hy.1)).hasDerivWithinAt)
    (fun y hy => by
      have hy0 : 0 < y := lt_of_lt_of_le hX0 hy.1
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      have e1 : y ^ (-u - 1).re ≤ X ^ (-(3 / 2) : ℝ) := by
        calc y ^ (-u - 1).re ≤ y ^ (-(3 / 2) : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith [hy.1])
              simp
              linarith
          _ ≤ _ := Real.rpow_le_rpow_of_nonpos hX0 hy.1 (by norm_num)
      gcongr) t ht
  refine h.trans ?_
  have : 0 ≤ X ^ (-(3 / 2) : ℝ) := by positivity
  nlinarith [ht.2]

/-- Second comparison: one term against the increment of the primitive. -/
theorem term_diff {v : ℂ} (hv0 : v ≠ 0) (hu : 1 / 2 ≤ (1 + v).re) (hu2 : ‖1 + v‖ ≤ 2) {X : ℝ}
    (hX : 1 ≤ X) :
    ‖(X : ℂ) ^ (-(1 + v)) - ((X : ℂ) ^ (-v) - ((X + 1 : ℝ) : ℂ) ^ (-v)) / v‖ ≤
      2 * X ^ (-(3 / 2) : ℝ) := by
  have hX0 : 0 < X := by linarith
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun y : ℝ => (y : ℂ) * (X : ℂ) ^ (-(1 + v)) + (y : ℂ) ^ (-v) / v)
    (f' := fun y : ℝ => 1 * (X : ℂ) ^ (-(1 + v)) + (-v) * (y : ℂ) ^ (-v - 1) / v)
    (a := X) (b := X + 1)
    (C := 2 * X ^ (-(3 / 2) : ℝ))
    (fun y hy => (((hasDerivAt_id (y : ℂ)).comp_ofReal.mul_const _).add
      ((hasDeriv_cpow (-v) (lt_of_lt_of_le hX0 hy.1)).div_const v)).hasDerivWithinAt)
    (fun y hy => by
      have e : 1 * (X : ℂ) ^ (-(1 + v)) + (-v) * (y : ℂ) ^ (-v - 1) / v =
          -((y : ℂ) ^ (-(1 + v)) - (X : ℂ) ^ (-(1 + v))) := by
        rw [show -v - 1 = -(1 + v) by ring]
        field_simp
        ring
      rw [e, norm_neg]
      exact cpow_diff hu hu2 hX ⟨hy.1, hy.2.le⟩) (X + 1) ⟨by linarith, le_rfl⟩
  have e2 : (X : ℂ) ^ (-(1 + v)) - ((X : ℂ) ^ (-v) - ((X + 1 : ℝ) : ℂ) ^ (-v)) / v =
      ((X + 1 : ℝ) : ℂ) * (X : ℂ) ^ (-(1 + v)) + ((X + 1 : ℝ) : ℂ) ^ (-v) / v -
        ((X : ℂ) * (X : ℂ) ^ (-(1 + v)) + (X : ℂ) ^ (-v) / v) := by
    push_cast
    ring
  rw [e2]
  refine h.trans (le_of_eq (by ring))

theorem w_facts {w : ℂ} (hw : ‖w - 2 * Real.pi * Complex.I‖ ≤ 1) :
    |w.re| ≤ 1 ∧ ‖w‖ ≤ 8 ∧ w ≠ 0 := by
  have hpi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_d2
  refine ⟨?_, ?_, ?_⟩
  · have := (Complex.abs_re_le_norm _).trans hw
    simpa using this
  · have := norm_add_le (w - 2 * Real.pi * Complex.I) (2 * Real.pi * Complex.I)
    rw [sub_add_cancel, hpi] at this
    linarith
  · rintro rfl
    rw [zero_sub, norm_neg, hpi] at hw
    linarith

theorem last_diff {L : ℝ} (hL : 16 ≤ L) {w : ℂ} (hw : ‖w - 2 * Real.pi * Complex.I‖ ≤ 1) {N : ℕ}
    (hN1 : Real.exp L ≤ N) (hN2 : (N : ℝ) < Real.exp L + 1) :
    ‖((1 : ℂ) ^ (-(w / L)) / (w / L) - ((N : ℂ) + 1) ^ (-(w / L)) / (w / L)) -
      L * ((1 - Complex.exp (-w)) / w)‖ ≤ 4 * Real.exp 1 := by
  obtain ⟨hre, hn8, hw0⟩ := w_facts hw
  have hL0 : 0 < L := by linarith
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  have hE1 : 1 ≤ Real.exp L := Real.one_le_exp hL0.le
  have hE3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  set η : ℝ := Real.log ((N : ℝ) + 1) - L with hη
  have hη0 : 0 ≤ η := by
    rw [hη, sub_nonneg, Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hη2 : η ≤ 2 := by
    rw [hη, sub_le_iff_le_add, Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    nlinarith
  have hqN : ((N : ℂ) + 1) ^ (-(w / L)) / (w / L) = L / w * (Complex.exp (-w) * Complex.exp (-(w * η / L))) := by
    rw [base_eq, Complex.cpow_def_of_ne_zero (by
      exact_mod_cast (show ((N : ℝ) + 1) ≠ 0 by positivity)), ← Complex.ofReal_log (by positivity),
      ← Complex.exp_add]
    have : ((Real.log ((N : ℝ) + 1) : ℝ) : ℂ) = L + η := by rw [hη]; push_cast; ring
    rw [this]
    have e : ((L : ℂ) + η) * (-(w / L)) = -w + -(w * η / L) := by field_simp; ring
    rw [e]
    field_simp
  have hq0 : (1 : ℂ) ^ (-(w / L)) / (w / L) = L / w := by
    simp
  have e : ((1 : ℂ) ^ (-(w / L)) / (w / L) - ((N : ℂ) + 1) ^ (-(w / L)) / (w / L)) - L * ((1 - Complex.exp (-w)) / w) =
      -(L / w * Complex.exp (-w) * (Complex.exp (-(w * η / L)) - 1)) := by
    rw [hq0, hqN]; ring
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hnn : ‖-(w * η / L)‖ = ‖w‖ * η / L := by
    rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hL0.le, Real.norm_of_nonneg hη0]
  have hx := Complex.norm_exp_sub_one_le (x := -(w * η / L)) (by
    rw [hnn, div_le_one hL0]
    nlinarith)
  rw [hnn] at hx
  have hexp : ‖Complex.exp (-w)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re]
    linarith [(abs_le.1 hre).1]
  rw [e, norm_neg, norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hL0.le]
  calc _ ≤ L / ‖w‖ * Real.exp 1 * (2 * (‖w‖ * η / L)) := by gcongr
    _ = 2 * η * Real.exp 1 := by field_simp
    _ ≤ _ := by nlinarith [Real.exp_pos 1]

set_option maxHeartbeats 1000000 in
theorem est : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 16 ≤ L → ∀ w : ℂ, ‖w - 2 * Real.pi * Complex.I‖ ≤ 1 →
    ‖phi (1 + w / L) (Real.exp (-L)) - L * ((1 - Complex.exp (-w)) / w)‖ ≤ C := by
  have hZ : Summable (fun n : ℕ => 2 * ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ)) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show (-(3 / 2) : ℝ) < -1 by norm_num))
    simpa using this.mul_left 2
  set Z : ℝ := ∑' n : ℕ, 2 * ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ) with hZdef
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun n => by positivity)
  refine ⟨2 * Real.exp 2 + 2 * Real.exp 1 + Z + 4 * Real.exp 1, by positivity, ?_⟩
  intro L hL w hw
  obtain ⟨hre, hn8, hw0⟩ := w_facts hw
  have hL0 : 0 < L := by linarith
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  set a : ℝ := Real.exp (-L) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := by rw [ha, Real.exp_le_one_iff]; linarith
  have haL : a * Real.exp L = 1 := by rw [ha, ← Real.exp_add]; simp
  have hE1 : 1 ≤ Real.exp L := Real.one_le_exp hL0.le
  have hE2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hE3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  set v : ℂ := w / L with hv
  have hv0 : v ≠ 0 := div_ne_zero hw0 hLc
  have hvre : v.re = w.re / L := by rw [hv, Complex.div_ofReal_re]
  have hvre1 : |v.re| ≤ 1 / L := by
    rw [hvre, abs_div, abs_of_pos hL0]
    gcongr
  have hL16 : 1 / L ≤ 1 / 16 := by gcongr
  have hvn : ‖v‖ ≤ 1 / 2 := by
    rw [hv, norm_div, Complex.norm_real, Real.norm_of_nonneg hL0.le, div_le_iff₀ hL0]
    linarith
  have hu : 1 / 2 ≤ (1 + v).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [(abs_le.1 hvre1).1]
  have hu2 : ‖1 + v‖ ≤ 2 := by
    have := norm_add_le (1 : ℂ) v
    rw [norm_one] at this
    linarith
  have hsig : -(1 + v).re ≤ -1 + 1 / L := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [(abs_le.1 hvre1).1]
  set N : ℕ := ⌈Real.exp L⌉₊ with hN
  have hN1 : Real.exp L ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < Real.exp L + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hN0 : (0 : ℝ) < N := by linarith
  -- the pieces
  set T : ℕ → ℂ := fun n => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-(1 + v)) with hT
  set p : ℕ → ℂ := fun n => ((n : ℂ) + 1) ^ (-(1 + v)) with hp
  set q : ℕ → ℂ := fun n => ((n : ℂ) + 1) ^ (-v) / v with hq
  have hsplit : phi (1 + v) a = ∑ n ∈ Finset.range N, T n + ∑' n : ℕ, T (n + N) :=
    ((summable_term ha0 (1 + v)).sum_add_tsum_nat_add N).symm
  have hpn : ∀ n : ℕ, ‖p n‖ = ((n : ℝ) + 1) ^ (-(1 + v).re) := by
    intro n
    rw [hp]
    simp only
    rw [base_eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
  -- (i)
  have h1 : ‖∑ n ∈ Finset.range N, T n - ∑ n ∈ Finset.range N, p n‖ ≤ 2 * Real.exp 2 := by
    rw [← Finset.sum_sub_distrib]
    have hb : ∀ n ∈ Finset.range N, ‖T n - p n‖ ≤ a * Real.exp 2 := by
      intro n hn
      have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hn
      have e : T n - p n = ((Real.exp (-a * n) - 1 : ℝ) : ℂ) * p n := by
        rw [hT, hp]; push_cast; ring
      rw [e, norm_mul, hpn, Complex.norm_real]
      have e1 : ‖Real.exp (-a * n) - 1‖ ≤ a * n := by
        rw [Real.norm_eq_abs, abs_le]
        have := Real.add_one_le_exp (-a * n)
        have h3 : Real.exp (-a * n) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ a * n := by positivity
          linarith
        have : 0 ≤ a * n := by positivity
        constructor <;> linarith
      have e2 : ((n : ℝ) + 1) ^ (-(1 + v).re) ≤ ((n : ℝ) + 1)⁻¹ * Real.exp 2 := by
        calc ((n : ℝ) + 1) ^ (-(1 + v).re) ≤ ((n : ℝ) + 1) ^ (-1 + 1 / L) := by
              apply Real.rpow_le_rpow_of_exponent_le _ hsig
              have : (0 : ℝ) ≤ n := by positivity
              linarith
          _ = ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) ^ (1 / L) := by
              rw [Real.rpow_add (by positivity), Real.rpow_neg_one]
          _ ≤ ((n : ℝ) + 1)⁻¹ * (Real.exp (L + 1)) ^ (1 / L) := by
              gcongr
              rw [Real.exp_add]
              have := mul_le_mul_of_nonneg_left hE2 (Real.exp_pos L).le
              linarith
          _ ≤ _ := by
              rw [← Real.exp_mul]
              gcongr
              rw [mul_one_div, div_le_iff₀ hL0]
              linarith
      calc _ ≤ (a * n) * (((n : ℝ) + 1)⁻¹ * Real.exp 2) := by gcongr
        _ = a * Real.exp 2 * (n / (n + 1)) := by ring
        _ ≤ a * Real.exp 2 * 1 := by
            gcongr
            rw [div_le_one (by positivity)]
            linarith
        _ = _ := mul_one _
    refine (norm_sum_le_of_le _ hb).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h7 : (N : ℝ) * a ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hN2.le ha0.le
      linarith
    have := mul_le_mul_of_nonneg_right h7 (Real.exp_pos 2).le
    linarith
  -- (ii)
  have h2 : ‖∑' n : ℕ, T (n + N)‖ ≤ 2 * Real.exp 1 := by
    have hlt : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have hb : ∀ n : ℕ, ‖T (n + N)‖ ≤ a * Real.exp 1 * Real.exp (-a) ^ n := by
      intro n
      rw [hT]
      simp only
      rw [norm_term]
      have e1 : (((n + N : ℕ) : ℝ) + 1) ^ (-(1 + v).re) ≤ a * Real.exp 1 := by
        have hge : Real.exp L ≤ ((n + N : ℕ) : ℝ) + 1 := by
          push_cast
          have : (0 : ℝ) ≤ n := by positivity
          linarith
        calc _ ≤ (((n + N : ℕ) : ℝ) + 1) ^ (-1 + 1 / L) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hsig
          _ ≤ (Real.exp L) ^ (-1 + 1 / L) :=
              Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hge (by linarith)
          _ = _ := by
              rw [← Real.exp_mul, ha, ← Real.exp_add]
              congr 1
              field_simp
      have e2 : Real.exp (-a * ((n + N : ℕ) : ℝ)) ≤ Real.exp (-a) ^ n := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        push_cast
        have : 0 ≤ a * N := by positivity
        linarith
      calc _ ≤ Real.exp (-a) ^ n * (a * Real.exp 1) := by gcongr
        _ = _ := by ring
    have h := tsum_of_norm_bounded
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (a * Real.exp 1)).hasSum hb
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt] at h
    refine h.trans ?_
    have h5 : a / 2 ≤ 1 - Real.exp (-a) := by
      have h6 : Real.exp (-a) * (1 + a) ≤ 1 := by
        have := Real.add_one_le_exp a
        have h7 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (-a)]
      nlinarith [Real.exp_pos (-a)]
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h5 (Real.exp_pos 1).le
    linarith
  -- (iii)
  have h3 : ‖∑ n ∈ Finset.range N, p n - (q 0 - q N)‖ ≤ Z := by
    rw [← Finset.sum_range_sub', ← Finset.sum_sub_distrib]
    have hb : ∀ n ∈ Finset.range N, ‖p n - (q n - q (n + 1))‖ ≤
        2 * ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ) := by
      intro n _
      have h := term_diff hv0 hu hu2 (X := (n : ℝ) + 1)
        (by have : (0 : ℝ) ≤ n := by positivity
            linarith)
      rw [sub_div] at h
      rw [hp, hq]
      push_cast at h ⊢
      exact h
    exact (norm_sum_le_of_le _ hb).trans (hZ.sum_le_tsum _ (fun n _ => by positivity))
  -- (iv)
  have h4 : ‖(q 0 - q N) - L * ((1 - Complex.exp (-w)) / w)‖ ≤ 4 * Real.exp 1 := by
    have h := last_diff hL hw (N := N) hN1 hN2
    rw [hq]
    simpa only [Nat.cast_zero, zero_add] using h
  have e : phi (1 + v) a - L * ((1 - Complex.exp (-w)) / w) =
      (∑ n ∈ Finset.range N, T n - ∑ n ∈ Finset.range N, p n) + ∑' n : ℕ, T (n + N) +
      (∑ n ∈ Finset.range N, p n - (q 0 - q N)) +
      ((q 0 - q N) - L * ((1 - Complex.exp (-w)) / w)) := by
    rw [hsplit]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)

theorem lower : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Metric.sphere (2 * Real.pi * Complex.I : ℂ) 1,
    δ ≤ ‖(1 - Complex.exp (-w)) / w‖ := by
  have hne : ∀ w ∈ Metric.sphere (2 * Real.pi * Complex.I : ℂ) 1, w ≠ 0 := fun w hw =>
    (w_facts (by rw [← dist_eq_norm]; exact (Metric.mem_sphere.1 hw).le)).2.2
  have hc : ContinuousOn (fun w : ℂ => ‖(1 - Complex.exp (-w)) / w‖)
      (Metric.sphere (2 * Real.pi * Complex.I : ℂ) 1) :=
    ((by fun_prop : Continuous fun w : ℂ => 1 - Complex.exp (-w)).continuousOn.div
      continuousOn_id hne).norm
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (2 * Real.pi * Complex.I : ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hc
  refine ⟨_, norm_pos_iff.2 (div_ne_zero ?_ (hne w hw)), fun y hy => hmin hy⟩
  intro h0
  have h1 : Complex.exp (-w) = 1 := by linear_combination -h0
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have h2 : ‖w - 2 * Real.pi * Complex.I‖ = 1 := by
    rw [← dist_eq_norm]; exact Metric.mem_sphere.1 hw
  have h3 : w - 2 * Real.pi * Complex.I = ((-(n + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    linear_combination -hn
  rw [h3, norm_mul] at h2
  have hpi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [hpi, Complex.norm_intCast] at h2
  have h5 := Real.pi_gt_three
  rcases eq_or_ne (-(n + 1)) 0 with h | h
  · rw [h] at h2
    simp at h2
  · have h6 : (1 : ℝ) ≤ |((-(n + 1) : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h
    nlinarith

theorem partB : ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s : ℂ, 0 < s.re ∧ phi s a = 0 := by
  obtain ⟨C, hC, hest⟩ := est
  obtain ⟨δ, hδ, hlow⟩ := lower
  have hlog : ∀ᶠ a : ℝ in 𝓝[>] 0, max 16 (2 * C / δ + 1) ≤ -Real.log a :=
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_ge_atTop _
  filter_upwards [hlog, self_mem_nhdsWithin] with a hL ha
  have ha0 : 0 < a := ha
  set L : ℝ := -Real.log a with hLd
  have haL : Real.exp (-L) = a := by rw [hLd, neg_neg, Real.exp_log ha0]
  have hL16 : 16 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hL2 : 2 * C < L * δ := by
    have h1 : 2 * C / δ < L := by linarith [(le_max_right _ _).trans hL]
    rwa [div_lt_iff₀ hδ] at h1
  have hest' := hest L hL16
  rw [haL] at hest'
  set w0 : ℂ := 2 * Real.pi * Complex.I with hw0
  by_contra hcon
  push Not at hcon
  set G : ℂ → ℂ := fun w => phi (1 + w / L) a with hG
  have hGd : Differentiable ℂ G := by
    have h1 : Differentiable ℂ (fun w : ℂ => 1 + w / (L : ℂ)) := by fun_prop
    exact (differentiable_phi ha0).comp h1
  have hGne : ∀ w ∈ Metric.closedBall w0 1, G w ≠ 0 := by
    intro w hw
    have hw1 : ‖w - w0‖ ≤ 1 := by rw [← dist_eq_norm]; exact hw
    have hre := (w_facts hw1).1
    apply hcon
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re]
    have : -1 / L ≤ w.re / L := by
      gcongr
      exact (abs_le.1 hre).1
    have h2 : (1 : ℝ) / L ≤ 1 / 16 := by gcongr
    rw [neg_div] at this
    linarith
  have hfr : ∀ w ∈ frontier (Metric.ball w0 1), ‖(G w)⁻¹‖ ≤ (L * δ - C)⁻¹ := by
    intro w hw
    rw [frontier_ball _ one_ne_zero] at hw
    have hw1 : ‖w - w0‖ ≤ 1 := by rw [← dist_eq_norm]; exact (Metric.mem_sphere.1 hw).le
    have h1 := hest' w hw1
    have h2 := hlow w hw
    rw [norm_inv]
    apply inv_anti₀ (by linarith)
    have h3 : L * δ ≤ ‖(L : ℂ) * ((1 - Complex.exp (-w)) / w)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL0.le]
      gcongr
    have h4 := norm_sub_norm_le ((L : ℂ) * ((1 - Complex.exp (-w)) / w)) (G w)
    rw [norm_sub_rev] at h4
    linarith
  have hdc : DiffContOnCl ℂ (fun w => (G w)⁻¹) (Metric.ball w0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    exact hGd.differentiableOn.inv hGne
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc hfr
    (subset_closure (Metric.mem_ball_self one_pos))
  rw [norm_inv] at hmax
  have hc := hest' w0 (by simp)
  have he : Complex.exp (-w0) = 1 := by
    rw [Complex.exp_neg, hw0, Complex.exp_two_pi_mul_I, inv_one]
  rw [he, sub_self, zero_div, mul_zero, sub_zero] at hc
  have hG0 : 0 < ‖G w0‖ := norm_pos_iff.2 (hGne w0 (Metric.mem_closedBall_self zero_le_one))
  have := (inv_le_inv₀ hG0 (by linarith)).1 hmax
  linarith

end OMA.P_mo_224713_c2

theorem OMA.solution : type_of% @OMA.S_mo_224713_c2.main :=
  ⟨fun _ ha => OMA.P_mo_224713_c2.partA ha, OMA.P_mo_224713_c2.partB⟩
