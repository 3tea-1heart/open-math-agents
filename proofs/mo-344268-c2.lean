import OMAStatements.S_mo_344268_c2

namespace OMA.P_mo_344268_c2

open Real

/-- concavity of the sine: `y sin (x+y) ≤ (x+y) sin y`. -/
lemma sin_ineq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ π) :
    y * sin (x + y) ≤ (x + y) * sin y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | h0
  · have : y = 0 := by linarith
    subst this; simp
  · have hc := strictConcaveOn_sin_Icc.concaveOn.2 (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_refl _, pi_pos.le⟩)
      (show x + y ∈ Set.Icc 0 π from ⟨h0.le, h⟩)
      (show 0 ≤ x / (x + y) by positivity) (show 0 ≤ y / (x + y) by positivity)
      (by rw [← add_div, div_self h0.ne'])
    simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at hc
    rw [div_mul_cancel₀ _ h0.ne', div_mul_eq_mul_div, div_le_iff₀ h0] at hc
    linarith

set_option maxHeartbeats 1000000 in
/-- The core estimate in polar coordinates, with the angles ordered. -/
lemma core {a b r₁ r₂ r t₁ t₂ t C : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) (hr : 0 < r) (hC : 0 ≤ C)
    (ht1 : |t₁| ≤ π / 2) (ht2 : |t₂| ≤ π / 2) (ht : |t| ≤ π / 2) (h12 : t₁ ≤ t₂)
    (hcos : r = a * r₁ * cos (t - t₁) + b * r₂ * cos (t₂ - t))
    (hsin : a * r₁ * sin (t - t₁) = b * r₂ * sin (t₂ - t))
    (k1 : |t₁| ≤ C * (1 - r₁)) (k2 : |t₂| ≤ C * (1 - r₂)) :
    |t| ≤ C * (1 - r) := by
  rw [abs_le] at ht1 ht2 ht
  obtain ⟨p, hp⟩ : ∃ p, p = a * r₁ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = b * r₂ := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  rw [← hp, ← hq] at hcos hsin
  have hx : t₁ ≤ t := by
    by_contra hlt
    push Not at hlt
    have s2 : 0 ≤ sin (t₂ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have s1 : 0 ≤ sin (t₁ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have e1 : sin (t - t₁) = - sin (t₁ - t) := by rw [← sin_neg]; ring_nf
    rw [e1] at hsin
    have z1 : p * sin (t₁ - t) = 0 := by
      have := mul_nonneg hp0 s1
      have := mul_nonneg hq0 s2
      linarith
    have z2 : q * sin (t₂ - t) = 0 := by linarith
    have c1 : p * cos (t - t₁) ≤ 0 := by
      rcases mul_eq_zero.1 z1 with h | h
      · simp [h]
      · have : t₁ - t = π := by
          by_contra hne
          have := sin_pos_of_pos_of_lt_pi (x := t₁ - t) (by linarith)
            (lt_of_le_of_ne (by linarith) hne)
          linarith
        have : cos (t - t₁) = -1 := by rw [← cos_neg, neg_sub, this, cos_pi]
        rw [this]; linarith
    have c2 : q * cos (t₂ - t) ≤ 0 := by
      rcases mul_eq_zero.1 z2 with h | h
      · simp [h]
      · have : t₂ - t = π := by
          by_contra hne
          have := sin_pos_of_pos_of_lt_pi (x := t₂ - t) (by linarith)
            (lt_of_le_of_ne (by linarith) hne)
          linarith
        rw [this, cos_pi]; linarith
    linarith
  have hy : t ≤ t₂ := by
    by_contra hlt
    push Not at hlt
    have s2 : 0 ≤ sin (t - t₂) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have s1 : 0 ≤ sin (t - t₁) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have e1 : sin (t₂ - t) = - sin (t - t₂) := by rw [← sin_neg]; ring_nf
    rw [e1] at hsin
    have z1 : p * sin (t - t₁) = 0 := by
      have := mul_nonneg hp0 s1
      have := mul_nonneg hq0 s2
      linarith
    have z2 : q * sin (t - t₂) = 0 := by linarith
    have c1 : p * cos (t - t₁) ≤ 0 := by
      rcases mul_eq_zero.1 z1 with h | h
      · simp [h]
      · have : t - t₁ = π := by
          by_contra hne
          have := sin_pos_of_pos_of_lt_pi (x := t - t₁) (by linarith)
            (lt_of_le_of_ne (by linarith) hne)
          linarith
        rw [this, cos_pi]; linarith
    have c2 : q * cos (t₂ - t) ≤ 0 := by
      rcases mul_eq_zero.1 z2 with h | h
      · simp [h]
      · have : t - t₂ = π := by
          by_contra hne
          have := sin_pos_of_pos_of_lt_pi (x := t - t₂) (by linarith)
            (lt_of_le_of_ne (by linarith) hne)
          linarith
        have : cos (t₂ - t) = -1 := by rw [← cos_neg, neg_sub, this, cos_pi]
        rw [this]; linarith
    linarith
  obtain ⟨x, hxd⟩ : ∃ x, x = t - t₁ := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = t₂ - t := ⟨_, rfl⟩
  rw [← hxd, ← hyd] at hcos hsin
  have x0 : 0 ≤ x := by linarith
  have y0 : 0 ≤ y := by linarith
  have xy : x + y ≤ π := by linarith
  have ry : r * sin y = p * sin (x + y) := by
    rw [sin_add, hcos]; linear_combination (-cos y) * hsin
  have rx : r * sin x = q * sin (x + y) := by
    rw [sin_add, hcos]; linear_combination (cos x) * hsin
  have P : y * r ≤ (x + y) * p := by
    rcases eq_or_lt_of_le y0 with h | h
    · rw [← h]; linear_combination mul_nonneg x0 hp0
    rcases eq_or_lt_of_le (show y ≤ π by linarith) with h' | h'
    · have : x = 0 := by linarith
      rw [this, h'] at hcos ⊢
      simp at hcos
      linear_combination π * hcos + mul_nonneg pi_pos.le hq0
    · have sy := sin_pos_of_pos_of_lt_pi h h'
      have := mul_le_mul_of_nonneg_left (sin_ineq x0 y0 xy) hp0
      refine le_of_mul_le_mul_right ?_ sy
      linear_combination this + y * ry
  have Q : x * r ≤ (x + y) * q := by
    rcases eq_or_lt_of_le x0 with h | h
    · rw [← h]; linear_combination mul_nonneg y0 hq0
    rcases eq_or_lt_of_le (show x ≤ π by linarith) with h' | h'
    · have : y = 0 := by linarith
      rw [this, h'] at hcos ⊢
      simp at hcos
      linear_combination π * hcos + mul_nonneg pi_pos.le hp0
    · have sx := sin_pos_of_pos_of_lt_pi h h'
      have := mul_le_mul_of_nonneg_left (sin_ineq y0 x0 (by linarith)) hq0
      rw [add_comm y x] at this
      refine le_of_mul_le_mul_right ?_ sx
      linear_combination this + x * rx
  rcases eq_or_lt_of_le (add_nonneg x0 y0) with h0 | h0
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    rw [hx', hy'] at hcos
    simp only [cos_zero, mul_one] at hcos
    have e1 : t₁ = t := by linarith
    have e2 : t₂ = t := by linarith
    rw [e1] at k1
    rw [e2] at k2
    have hb' : b = 1 - a := by linarith
    subst hb'
    have m1 := mul_le_mul_of_nonneg_left k1 ha.le
    have m2 := mul_le_mul_of_nonneg_left k2 hb.le
    rw [hcos, hp, hq]
    linear_combination m1 + m2
  · have key : r * (x + y) ≤ y * r₁ + x * r₂ := by
      have P' : y * r / a ≤ (x + y) * r₁ := by
        rw [div_le_iff₀ ha]; rw [hp] at P; linarith
      have Q' : x * r / b ≤ (x + y) * r₂ := by
        rw [div_le_iff₀ hb]; rw [hq] at Q; linarith
      have CS : (x + y) ^ 2 ≤ y ^ 2 / a + x ^ 2 / b := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (by positivity)]
        linear_combination sq_nonneg (y * (1 - a) - x * a)
      refine le_of_mul_le_mul_left ?_ h0
      calc (x + y) * (r * (x + y)) = r * (x + y) ^ 2 := by ring
        _ ≤ r * (y ^ 2 / a + x ^ 2 / b) := by gcongr
        _ = y * (y * r / a) + x * (x * r / b) := by ring
        _ ≤ y * ((x + y) * r₁) + x * ((x + y) * r₂) := by gcongr
        _ = _ := by ring
    have tri : (x + y) * |t| ≤ y * |t₁| + x * |t₂| := by
      have : (x + y) * t = y * t₁ + x * t₂ := by rw [hxd, hyd]; ring
      calc (x + y) * |t| = |(x + y) * t| := by rw [abs_mul, abs_of_pos h0]
        _ = |y * t₁ + x * t₂| := by rw [this]
        _ ≤ |y * t₁| + |x * t₂| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg x0, abs_of_nonneg y0]
    have m1 := mul_le_mul_of_nonneg_left k1 y0
    have m2 := mul_le_mul_of_nonneg_left k2 x0
    have m3 := mul_le_mul_of_nonneg_left key hC
    refine le_of_mul_le_mul_left ?_ h0
    linear_combination tri + m1 + m2 + m3

/-- The set of points in the right half of the disk with `|t| ≤ C (1 - r)`. -/
def K (C : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.re ∧ |Complex.arg z| ≤ C * (1 - ‖z‖)}

lemma polar_re (z : ℂ) (s : ℝ) :
    z.re * cos s + z.im * sin s = ‖z‖ * cos (Complex.arg z - s) := by
  rw [cos_sub, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
  simp only [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  rw [mul_add, ← mul_assoc, ← mul_assoc, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

lemma polar_im (z : ℂ) (s : ℝ) :
    z.im * cos s - z.re * sin s = ‖z‖ * sin (Complex.arg z - s) := by
  rw [sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg]

lemma step {C : ℝ} (hC : 0 ≤ C) {u v : ℂ} (hu : u ∈ K C) (hv : v ∈ K C)
    (huv : Complex.arg u ≤ Complex.arg v) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) : a • u + b • v ∈ K C := by
  obtain ⟨u1, u2, u3⟩ := hu
  obtain ⟨v1, v2, v3⟩ := hv
  obtain ⟨w, hw⟩ : ∃ w, w = a • u + b • v := ⟨_, rfl⟩
  have wre : w.re = a * u.re + b * v.re := by simp [hw]
  have wim : w.im = a * u.im + b * v.im := by simp [hw]
  have w1 : ‖w‖ ≤ 1 := by
    have : ‖w‖ ≤ a * ‖u‖ + b * ‖v‖ := by
      rw [hw]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    nlinarith
  have w2 : 0 ≤ w.re := by rw [wre]; positivity
  rw [← hw]
  refine ⟨w1, w2, ?_⟩
  rcases eq_or_ne w 0 with h0 | h0
  · simp [h0, hC]
  have A := Complex.norm_mul_cos_arg w
  have B := Complex.norm_mul_sin_arg w
  have p1 := polar_re u (Complex.arg w)
  have p2 := polar_im u (Complex.arg w)
  have q1 := polar_re v (Complex.arg w)
  have q2 := polar_im v (Complex.arg w)
  have r1 := polar_re w (Complex.arg w)
  have r2 := polar_im w (Complex.arg w)
  rw [sub_self, cos_zero, mul_one] at r1
  rw [sub_self, sin_zero, mul_zero] at r2
  have n1 : cos (Complex.arg w - Complex.arg u) = cos (Complex.arg u - Complex.arg w) := by
    rw [← cos_neg, neg_sub]
  have n2 : sin (Complex.arg w - Complex.arg u) = - sin (Complex.arg u - Complex.arg w) := by
    rw [← sin_neg, neg_sub]
  refine core ha hb hab (norm_nonneg u) (norm_nonneg v) (norm_pos_iff.2 h0) hC
    (Complex.abs_arg_le_pi_div_two_iff.2 u2) (Complex.abs_arg_le_pi_div_two_iff.2 v2)
    (Complex.abs_arg_le_pi_div_two_iff.2 w2) huv ?_ ?_ u3 v3
  · rw [n1, mul_assoc, mul_assoc, ← p1, ← q1, ← r1, wre, wim]; ring
  · rw [n2]
    rw [wre, wim] at r2
    linear_combination a * p2 + b * q2 - r2

lemma convex_K {C : ℝ} (hC : 0 ≤ C) : Convex ℝ (K C) := by
  rw [convex_iff_forall_pos]
  intro u hu v hv a b ha hb hab
  rcases le_total (Complex.arg u) (Complex.arg v) with h | h
  · exact step hC hu hv h ha hb hab
  · rw [add_comm]
    exact step hC hv hu h hb ha (by linarith)

end OMA.P_mo_344268_c2

open OMA.P_mo_344268_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_344268_c2.main := by
  intro z₁ z₂ h1 h2 a1 a2 _ z hz hne
  obtain ⟨C, hCd⟩ : ∃ C, C = max (|Complex.arg z₁| / (1 - ‖z₁‖)) (|Complex.arg z₂| / (1 - ‖z₂‖)) :=
    ⟨_, rfl⟩
  rw [← hCd]
  have d1 : 0 < 1 - ‖z₁‖ := by linarith
  have d2 : 0 < 1 - ‖z₂‖ := by linarith
  have c1 : |Complex.arg z₁| / (1 - ‖z₁‖) ≤ C := hCd ▸ le_max_left _ _
  have c2 : |Complex.arg z₂| / (1 - ‖z₂‖) ≤ C := hCd ▸ le_max_right _ _
  have hC : 0 ≤ C := le_trans (by positivity) c1
  have hsub : ({z₁, z₂, 1} : Set ℂ) ⊆ K C := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨h1.le, Complex.abs_arg_le_pi_div_two_iff.1 a1, (div_le_iff₀ d1).1 c1⟩
    · exact ⟨h2.le, Complex.abs_arg_le_pi_div_two_iff.1 a2, (div_le_iff₀ d2).1 c2⟩
    · simp [K]
  obtain ⟨k1, k2, k3⟩ := convexHull_min hsub (convex_K hC) hz
  have hlt : ‖z‖ < 1 := by
    refine lt_of_le_of_ne k1 fun h => hne ?_
    rw [h, sub_self, mul_zero] at k3
    have h0 : Complex.arg z = 0 := abs_eq_zero.1 (le_antisymm k3 (abs_nonneg _))
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [h, h0] at this
    simpa using this.symm
  rw [div_le_iff₀ (by linarith)]
  exact k3
