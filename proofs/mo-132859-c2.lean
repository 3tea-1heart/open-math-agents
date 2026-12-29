import OMAStatements.S_mo_132859_c2

namespace OMA.P_mo_132859_c2

lemma norm_lt_one_iff (z : ℂ) : ‖z‖ < 1 ↔ z.re ^ 2 + z.im ^ 2 < 1 := by
  have h : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← h]
  constructor
  · intro h1; nlinarith [norm_nonneg z]
  · intro h1; nlinarith [norm_nonneg z]

lemma quad_eq (p q : ℝ) (z : ℂ) : z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 ↔
    z.re ^ 2 - z.im ^ 2 + p * z.re + q = 0 ∧ z.im * (2 * z.re + p) = 0 := by
  have hre : (z ^ 2 + (p : ℂ) * z + (q : ℂ)).re = z.re ^ 2 - z.im ^ 2 + p * z.re + q := by
    simp [pow_two]
  have him : (z ^ 2 + (p : ℂ) * z + (q : ℂ)).im = z.im * (2 * z.re + p) := by
    simp [pow_two]; ring
  rw [Complex.ext_iff, hre, him, Complex.zero_re, Complex.zero_im]

lemma quad (p q : ℝ) : (∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < 1) ↔
    q < 1 ∧ 0 < 1 + p + q ∧ 0 < 1 - p + q := by
  constructor
  · intro h
    rcases le_or_gt 0 (p ^ 2 - 4 * q) with hD | hD
    · have hs := Real.sq_sqrt hD
      set s := Real.sqrt (p ^ 2 - 4 * q)
      have h1 := h (((-p + s) / 2 : ℝ) : ℂ) (by
        rw [quad_eq]; simp only [Complex.ofReal_re, Complex.ofReal_im]
        constructor <;> nlinarith)
      have h2 := h (((-p - s) / 2 : ℝ) : ℂ) (by
        rw [quad_eq]; simp only [Complex.ofReal_re, Complex.ofReal_im]
        constructor <;> nlinarith)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1 h2
      obtain ⟨u, hu⟩ : ∃ u, u = (-p + s) / 2 := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = (-p - s) / 2 := ⟨_, rfl⟩
      rw [← hu] at h1
      rw [← hv] at h2
      have e1 : p = -(u + v) := by rw [hu, hv]; ring
      have e2 : q = u * v := by rw [hu, hv]; nlinarith
      obtain ⟨a1, a2⟩ := h1
      obtain ⟨b1, b2⟩ := h2
      rw [e1, e2]
      refine ⟨?_, ?_, ?_⟩
      · linarith [mul_pos (sub_pos.2 a2) (sub_pos.2 b1), mul_pos (sub_pos.2 a1) (sub_pos.2 b2)]
      · linarith [mul_pos (sub_pos.2 a2) (sub_pos.2 b2)]
      · linarith [mul_pos (sub_pos.2 a1) (sub_pos.2 b1)]
    · have hs := Real.sq_sqrt (show 0 ≤ 4 * q - p ^ 2 by linarith)
      set s := Real.sqrt (4 * q - p ^ 2)
      have h1 := h ⟨-p / 2, s / 2⟩ (by
        rw [quad_eq]
        constructor
        · show (-p / 2) ^ 2 - (s / 2) ^ 2 + p * (-p / 2) + q = 0
          nlinarith
        · show s / 2 * (2 * (-p / 2) + p) = 0
          ring)
      rw [norm_lt_one_iff] at h1
      have h2 : (-p / 2) ^ 2 + (s / 2) ^ 2 < 1 := h1
      have hq : q < 1 := by nlinarith
      refine ⟨hq, ?_, ?_⟩
      · linarith [sq_nonneg (p + 2)]
      · linarith [sq_nonneg (p - 2)]
  · rintro ⟨h1, h2, h3⟩ z hz
    rw [quad_eq] at hz
    rw [norm_lt_one_iff]
    obtain ⟨e1, e2⟩ := hz
    generalize z.re = x at *
    generalize z.im = y at *
    rcases mul_eq_zero.1 e2 with hy | hy
    · subst hy
      have hx1 : x < 1 := by
        by_contra hc
        push Not at hc
        linarith [mul_nonneg (sub_nonneg.2 hc) (show 0 ≤ x - q by linarith),
          mul_pos (show 0 < x by linarith) h2]
      have hx2 : -1 < x := by
        by_contra hc
        push Not at hc
        linarith [mul_nonneg (show 0 ≤ -x - 1 by linarith) (show 0 ≤ -x - q by linarith),
          mul_pos (show 0 < -x by linarith) h3]
      nlinarith
    · have : p = -2 * x := by linarith
      subst this
      nlinarith

lemma real_root (b c d : ℝ) : ∃ r : ℝ, r ^ 3 + b * r ^ 2 + c * r + d = 0 := by
  set M := 1 + |b| + |c| + |d| with hM
  have hb := abs_le.1 (le_refl |b|)
  have hc := abs_le.1 (le_refl |c|)
  have hd := abs_le.1 (le_refl |d|)
  have nb := abs_nonneg b
  have nc := abs_nonneg c
  have nd := abs_nonneg d
  have hM1 : 1 ≤ M := by linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM3 : 1 ≤ M ^ 2 := by linarith
  have key : M ^ 3 = M ^ 2 + |b| * M ^ 2 + |c| * M ^ 2 + |d| * M ^ 2 := by
    calc M ^ 3 = M * M ^ 2 := by ring
      _ = (1 + |b| + |c| + |d|) * M ^ 2 := by rw [← hM]
      _ = _ := by ring
  have k1 : |c| * M ≤ |c| * M ^ 2 := mul_le_mul_of_nonneg_left hM2 nc
  have k2 : |d| ≤ |d| * M ^ 2 := by nlinarith
  have k3 : -(|b| * M ^ 2) ≤ b * M ^ 2 := by nlinarith
  have k3' : b * M ^ 2 ≤ |b| * M ^ 2 := by nlinarith
  have k4 : -(|c| * M) ≤ c * M := by nlinarith
  have k4' : c * M ≤ |c| * M := by nlinarith
  have hcont : ContinuousOn (fun r : ℝ => r ^ 3 + b * r ^ 2 + c * r + d) (Set.Icc (-M) M) := by
    fun_prop
  have := intermediate_value_Icc (show -M ≤ M by linarith) hcont
  obtain ⟨r, -, hr⟩ := this (show (0 : ℝ) ∈ Set.Icc _ _ by
    constructor
    · show (-M) ^ 3 + b * (-M) ^ 2 + c * (-M) + d ≤ 0
      have : (-M) ^ 3 + b * (-M) ^ 2 + c * (-M) + d = -M ^ 3 + b * M ^ 2 - c * M + d := by ring
      rw [this]; linarith
    · show 0 ≤ M ^ 3 + b * M ^ 2 + c * M + d
      linarith)
  exact ⟨r, hr⟩

/-- real part of the argument: `r` the real root, `x ^ 2 + p x + q` the cofactor. -/
lemma alg (r p q : ℝ) : ((-1 < r ∧ r < 1) ∧ q < 1 ∧ 0 < 1 + p + q ∧ 0 < 1 - p + q) ↔
    (|-(r * q)| < 1 ∧ |(p - r) + -(r * q)| < |1 + (q - r * p)| ∧
      |-(r * q) * (p - r) - (q - r * p)| < 1 - (-(r * q)) ^ 2) := by
  have P1 : (1 - r) * (1 + p + q) = 1 + (q - r * p) + ((p - r) + -(r * q)) := by ring
  have P2 : (1 + r) * (1 - p + q) = 1 + (q - r * p) - ((p - r) + -(r * q)) := by ring
  have P3 : (1 - q) * (1 + r * p + r ^ 2 * q) =
    1 - (-(r * q)) ^ 2 + (-(r * q) * (p - r) - (q - r * p)) := by ring
  constructor
  · rintro ⟨⟨r1, r2⟩, q1, h1, h2⟩
    have q0 : -1 < q := by linarith
    have m1 := mul_pos (sub_pos.2 r2) h1
    have m2 := mul_pos (show 0 < 1 + r by linarith) h2
    have w1 : r * q < 1 := by
      linarith [mul_pos (sub_pos.2 r2) (sub_pos.2 q0),
      mul_pos (sub_pos.2 r1) (sub_pos.2 q1)]
    have w2 : -1 < r * q := by
      linarith [mul_pos (sub_pos.2 r2) (sub_pos.2 q1),
      mul_pos (sub_pos.2 r1) (sub_pos.2 q0)]
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [P1] at m1
      rw [P2] at m2
      rw [abs_of_pos (show 0 < 1 + (q - r * p) by linarith), abs_lt]
      constructor <;> linarith
    · have t1 : 0 < 1 + r * p + r ^ 2 * q := by
        rcases le_or_gt 0 r with hr | hr
        · linarith [mul_nonneg hr h1.le, mul_pos (sub_pos.2 r2) (sub_pos.2 w1)]
        · linarith [mul_pos (neg_pos.2 hr) h2,
            mul_pos (show 0 < 1 + r by linarith) (show 0 < 1 + r * q by linarith)]
      have t2 : 0 < 1 - r * p + r ^ 2 * q := by
        rcases le_or_gt 0 r with hr | hr
        · linarith [mul_nonneg hr h2.le, mul_pos (sub_pos.2 r2) (sub_pos.2 w1)]
        · linarith [mul_pos (neg_pos.2 hr) h1,
            mul_pos (show 0 < 1 + r by linarith) (show 0 < 1 + r * q by linarith)]
      rw [abs_lt]
      constructor
      · linarith [mul_pos (sub_pos.2 q1) t1]
      · have s1 : 0 < (1 - r * q) * (1 + r * q) := mul_pos (by linarith) (by linarith)
        -- linear in p, positive at both ends p = 1 + q and p = -(1 + q)
        have e1 : 0 < (1 + r) * (1 + q) * (1 - r * q) :=
          mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        have e2 : 0 < (1 - r) * (1 + q) * (1 + r * q) :=
          mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        rcases le_or_gt 0 r with hr | hr
        · have := mul_nonneg (mul_nonneg hr (sub_pos.2 q1).le) h2.le
          linarith [mul_pos (mul_pos (sub_pos.2 r2) (show 0 < 1 + q by linarith))
            (show 0 < 1 + r * q by linarith)]
        · have := mul_pos (mul_pos (neg_pos.2 hr) (sub_pos.2 q1)) h1
          linarith [mul_pos (mul_pos (show 0 < 1 + r by linarith) (show 0 < 1 + q by linarith))
            (show 0 < 1 - r * q by linarith)]
  · rintro ⟨h1, h2, h3⟩
    rw [abs_lt] at h1 h3
    obtain ⟨w1, w2⟩ := h1
    obtain ⟨h3, h3'⟩ := h3
    have t : 0 < (1 - q) * (1 + r * p + r ^ 2 * q) := by rw [P3]; linarith
    have hA : 0 < 1 + (q - r * p) := by
      by_contra hc
      push Not at hc
      rw [abs_of_nonpos hc, abs_lt] at h2
      obtain ⟨h2, h2'⟩ := h2
      generalize hd : -(r * q) = d at *
      generalize hB : (p - r) + d = B at *
      have hpr : p - r = B - d := by linarith
      rw [hpr] at h3'
      generalize q - r * p = C at *
      have k : d * B < 1 + C := by nlinarith
      rcases le_or_gt 0 d with h0 | h0
      · linarith [mul_nonneg h0 (show 0 ≤ B - (1 + C) by linarith),
          mul_nonneg (show 0 ≤ 1 - d by linarith) (neg_nonneg.2 hc)]
      · linarith [mul_nonneg (neg_pos.2 h0).le (show 0 ≤ -(1 + C) - B by linarith),
          mul_nonneg (show 0 ≤ 1 + d by linarith) (neg_nonneg.2 hc)]
    rw [abs_of_pos hA, abs_lt] at h2
    obtain ⟨h2, h2'⟩ := h2
    have u : 0 < (1 - r) * (1 + p + q) := by rw [P1]; linarith
    have v : 0 < (1 + r) * (1 - p + q) := by rw [P2]; linarith
    have w3 : 0 < 1 - r * q := by linarith
    have w4 : 0 < 1 + r * q := by linarith
    have r2 : r < 1 := by
      by_contra hc
      push Not at hc
      have hq : q < 1 := by
        by_contra hq
        push Not at hq
        linarith [mul_nonneg (sub_nonneg.2 hc) (show 0 ≤ q by linarith)]
      have t1 : 0 < 1 + r * p + r ^ 2 * q := pos_of_mul_pos_right t (by linarith)
      have h6 : 1 + p + q < 0 := by
        by_contra h
        push Not at h
        linarith [mul_nonneg (sub_nonneg.2 hc) h]
      linarith [mul_pos (show 0 < r by linarith) (neg_pos.2 h6),
        mul_nonneg (sub_nonneg.2 hc) w3.le]
    have r1 : -1 < r := by
      by_contra hc
      push Not at hc
      have hq : q < 1 := by
        by_contra hq
        push Not at hq
        linarith [mul_nonneg (show 0 ≤ -1 - r by linarith) (show 0 ≤ q by linarith)]
      have t1 : 0 < 1 + r * p + r ^ 2 * q := pos_of_mul_pos_right t (by linarith)
      have h6 : 1 - p + q < 0 := by
        by_contra h
        push Not at h
        linarith [mul_nonneg (show 0 ≤ -1 - r by linarith) h]
      linarith [mul_pos (show 0 < -r by linarith) (neg_pos.2 h6),
        mul_nonneg (show 0 ≤ -1 - r by linarith) w4.le]
    have g1 : 0 < 1 + p + q := pos_of_mul_pos_right u (by linarith)
    have g2 : 0 < 1 - p + q := pos_of_mul_pos_right v (by linarith)
    refine ⟨⟨r1, r2⟩, ?_, g1, g2⟩
    by_contra hq
    push Not at hq
    have t1 : 0 < 1 + r * p + r ^ 2 * q := by
      rcases le_or_gt 0 r with hr | hr
      · linarith [mul_nonneg hr g1.le, mul_pos (sub_pos.2 r2) w3]
      · linarith [mul_pos (neg_pos.2 hr) g2, mul_pos (show 0 < 1 + r by linarith) w4]
    linarith [mul_nonneg (sub_nonneg.2 hq) t1.le]

lemma cubic (b c d : ℝ) :
    (∀ z : ℂ, z ^ 3 + (b : ℂ) * z ^ 2 + (c : ℂ) * z + (d : ℂ) = 0 → ‖z‖ < 1) ↔
      (|d| < 1 ∧ |b + d| < |1 + c| ∧ |d * b - c| < 1 - d ^ 2) := by
  obtain ⟨r, hr⟩ := real_root b c d
  obtain ⟨p, hp⟩ : ∃ p, p = b + r := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = c + r * p := ⟨_, rfl⟩
  have hb : b = p - r := by linarith
  have hc : c = q - r * p := by linarith
  have hd : d = -(r * q) := by rw [hq, hp]; linear_combination hr
  rw [hb, hc, hd, ← alg, ← quad]
  have fac : ∀ z : ℂ, z ^ 3 + ((p - r : ℝ) : ℂ) * z ^ 2 + ((q - r * p : ℝ) : ℂ) * z +
      ((-(r * q) : ℝ) : ℂ) = (z - r) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
    intro z; push_cast; ring
  constructor
  · intro h
    refine ⟨?_, fun z hz => h z (by rw [fac, hz, mul_zero])⟩
    have := h (r : ℂ) (by rw [fac, sub_self, zero_mul])
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_lt] at this
  · rintro ⟨h1, h2⟩ z hz
    rw [fac] at hz
    rcases mul_eq_zero.1 hz with h | h
    · rw [sub_eq_zero.1 h, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact h1
    · exact h2 z h

end OMA.P_mo_132859_c2

open OMA.P_mo_132859_c2

theorem OMA.solution : type_of% @OMA.S_mo_132859_c2.main := by
  constructor
  · intro a b c ha
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    have hp : 0 < |a| := abs_pos.2 ha
    have e : ∀ z : ℂ, (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 ↔
        z ^ 2 + ((b / a : ℝ) : ℂ) * z + ((c / a : ℝ) : ℂ) = 0 := by
      intro z
      have : (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) =
          a * (z ^ 2 + ((b / a : ℝ) : ℂ) * z + ((c / a : ℝ) : ℂ)) := by
        push_cast; field_simp
      rw [this, mul_eq_zero, or_iff_right ha']
    simp only [e]
    rw [quad]
    obtain ⟨p, hpb⟩ : ∃ p, p = b / a := ⟨_, rfl⟩
    obtain ⟨q, hqc⟩ : ∃ q, q = c / a := ⟨_, rfl⟩
    have hb : b = a * p := by rw [hpb]; field_simp
    have hc : c = a * q := by rw [hqc]; field_simp
    rw [← hpb, ← hqc, hb, hc, show a + a * q = a * (1 + q) by ring, abs_mul, abs_mul, abs_mul,
      mul_lt_iff_lt_one_right hp, mul_lt_mul_iff_right₀ hp]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [abs_of_pos (show 0 < 1 + q by linarith), abs_lt, abs_lt]
      exact ⟨⟨by linarith, h1⟩, by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      rw [abs_lt] at h1
      rw [abs_of_pos (show 0 < 1 + q by linarith), abs_lt] at h2
      exact ⟨h1.2, by linarith, by linarith⟩
  · intro a b c d ha
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    have hp : 0 < |a| := abs_pos.2 ha
    have hp2 : 0 < a ^ 2 := by positivity
    have e : ∀ z : ℂ, (a : ℂ) * z ^ 3 + (b : ℂ) * z ^ 2 + (c : ℂ) * z + (d : ℂ) = 0 ↔
        z ^ 3 + ((b / a : ℝ) : ℂ) * z ^ 2 + ((c / a : ℝ) : ℂ) * z + ((d / a : ℝ) : ℂ) = 0 := by
      intro z
      have : (a : ℂ) * z ^ 3 + (b : ℂ) * z ^ 2 + (c : ℂ) * z + (d : ℂ) =
          a * (z ^ 3 + ((b / a : ℝ) : ℂ) * z ^ 2 + ((c / a : ℝ) : ℂ) * z +
            ((d / a : ℝ) : ℂ)) := by
        push_cast; field_simp
      rw [this, mul_eq_zero, or_iff_right ha']
    simp only [e]
    rw [cubic]
    obtain ⟨p, hpb⟩ : ∃ p, p = b / a := ⟨_, rfl⟩
    obtain ⟨q, hqc⟩ : ∃ q, q = c / a := ⟨_, rfl⟩
    obtain ⟨s, hsd⟩ : ∃ s, s = d / a := ⟨_, rfl⟩
    have hb : b = a * p := by rw [hpb]; field_simp
    have hc : c = a * q := by rw [hqc]; field_simp
    have hd : d = a * s := by rw [hsd]; field_simp
    rw [← hpb, ← hqc, ← hsd, hb, hc, hd, show a * p + a * s = a * (p + s) by ring,
      show a + a * q = a * (1 + q) by ring,
      show a * s * (a * p) - a * q * a = a ^ 2 * (s * p - q) by ring,
      show a ^ 2 - (a * s) ^ 2 = a ^ 2 * (1 - s ^ 2) by ring, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos hp2, mul_lt_iff_lt_one_right hp, mul_lt_mul_iff_right₀ hp,
      mul_lt_mul_iff_right₀ hp2]
