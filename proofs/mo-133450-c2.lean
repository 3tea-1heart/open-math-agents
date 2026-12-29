import OMAStatements.S_mo_133450_c2

namespace OMA.P_mo_133450_c2
open MeasureTheory OMA.S_mo_133450_c2

lemma g1 (s : ℂ) : Integrable (fun u : ℝ => Complex.exp (-(1/4 : ℂ) * (u : ℂ) ^ 2 + s * u + 0)) :=
  integrable_cexp_quadratic' (by norm_num) s 0

lemma g2 (s : ℂ) : ∫ u : ℝ, Complex.exp (-(1/4 : ℂ) * (u : ℂ) ^ 2 + s * u + 0) =
    (4 * (Real.pi : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (s ^ 2) := by
  rw [integral_cexp_quadratic (by norm_num) s 0]
  congr 2
  · congr 1; ring
  · ring

lemma kernel_eq (x y : ℂ) : kernel x y = fun p : ℝ × ℝ =>
    Complex.exp (-(1/4 : ℂ) * (p.1 : ℂ) ^ 2 + (-((x + y) / 2)) * p.1 + 0) *
    Complex.exp (-(1/4 : ℂ) * (p.2 : ℂ) ^ 2 + (-(Complex.I * ((x - y) / 2))) * p.2 + 0) := by
  funext p
  rw [kernel, ← Complex.exp_add]
  congr 1; ring

lemma part1 (x y : ℂ) : Integrable (kernel x y) ∧
      Complex.exp (x * y) = 1 / (4 * (Real.pi : ℂ)) * ∫ p : ℝ × ℝ, kernel x y p := by
  have hpi : (4 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_ne_zero
    simp [this]
  rw [kernel_eq]
  refine ⟨(g1 _).mul_prod (g1 _), ?_⟩
  have h := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun u : ℝ => Complex.exp (-(1/4 : ℂ) * (u : ℂ) ^ 2 + (-((x + y) / 2)) * u + 0))
    (fun u : ℝ => Complex.exp (-(1/4 : ℂ) * (u : ℂ) ^ 2 + (-(Complex.I * ((x - y) / 2))) * u + 0))
  rw [Measure.volume_eq_prod, h, g2, g2]
  have hs : (4 * (Real.pi : ℂ)) ^ (1 / 2 : ℂ) * (4 * (Real.pi : ℂ)) ^ (1 / 2 : ℂ)
      = 4 * (Real.pi : ℂ) := by
    rw [← Complex.cpow_add _ _ hpi]; norm_num
  have he : Complex.exp ((-((x + y) / 2)) ^ 2) * Complex.exp ((-(Complex.I * ((x - y) / 2))) ^ 2)
      = Complex.exp (x * y) := by
    rw [← Complex.exp_add]; congr 1
    linear_combination ((x - y) / 2) ^ 2 * Complex.I_sq
  rw [mul_mul_mul_comm, hs, he]
  field_simp

lemma exp_const {t : ℂ} (h : ∀ x : ℝ, Complex.exp (t * (x : ℂ) ^ 2) = 1) : t = 0 := by
  by_contra ht
  have hn : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have h1 := h (Real.sqrt (1 / ‖t‖))
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 := congrArg norm hk
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_intCast, norm_div,
    norm_one, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one] at h2
  rw [abs_of_pos (by positivity), mul_one_div_cancel hn.ne'] at h2
  have hp := Real.pi_gt_three
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at h2
  · have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    nlinarith

lemma part2 : ¬ ∃ C a b c : ℂ, 0 < a.re ∧ ∀ x y : ℝ,
      Complex.exp ((x : ℂ) * y) =
        C * ∫ u : ℝ, Complex.exp (-a * (u : ℂ) ^ 2 + (b * x + c * y) * u) := by
  rintro ⟨C, a, b, c, ha, h⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have key : ∀ x y : ℝ, Complex.exp ((x : ℂ) * y) =
      C * (Real.pi / a) ^ (1 / 2 : ℂ) * Complex.exp ((b * x + c * y) ^ 2 / (4 * a)) := by
    intro x y
    have := integral_cexp_quadratic (b := -a) (by simpa using ha) (b * x + c * y) 0
    simp only [add_zero] at this
    rw [h, this, neg_neg, mul_assoc]
    congr 3
    field_simp
    ring
  have h0 : C * (Real.pi / a) ^ (1 / 2 : ℂ) = 1 := by simpa using (key 0 0).symm
  simp only [h0, one_mul] at key
  have hb : b ^ 2 / (4 * a) = 0 := by
    apply exp_const
    intro x
    have := key x 0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero] at this
    rw [this]; congr 1; ring
  have hb0 : b = 0 := by simpa [ha0] using hb
  have e1 := key 0 1
  have e2 := key 1 1
  simp only [hb0, zero_mul, zero_add] at e1 e2
  rw [← e1] at e2
  have e3 : Real.exp 1 = 1 := by
    have : Complex.exp 1 = 1 := by simpa using e2
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp] at this
    exact Complex.ofReal_injective this
  have := Real.add_one_lt_exp (one_ne_zero)
  linarith

lemma part3 : ¬ ∃ (n : ℕ) (μ : Measure (Fin n → ℝ)) (b c : Fin n → ℝ), ∀ x y : ℝ,
      Real.exp (x * y) =
        ∫ u : Fin n → ℝ, Real.exp (x * ∑ i, b i * u i + y * ∑ i, c i * u i) ∂μ := by
  rintro ⟨n, μ, b, c, h⟩
  have hint : ∀ x y : ℝ, Integrable
      (fun u : Fin n → ℝ => Real.exp (x * ∑ i, b i * u i + y * ∑ i, c i * u i)) μ := by
    intro x y
    by_contra hc
    have := h x y
    rw [integral_undef hc] at this
    exact (Real.exp_pos _).ne' this
  have i0 := hint 0 0
  have i1 := hint 1 0
  have i2 := hint (-1) 0
  have h0 := h 0 0
  have h1 := h 1 0
  have h2 := h (-1) 0
  have hz : ∫ u : Fin n → ℝ, (Real.exp (1 * ∑ i, b i * u i + 0 * ∑ i, c i * u i)
      + Real.exp (-1 * ∑ i, b i * u i + 0 * ∑ i, c i * u i)
      - 2 * Real.exp (0 * ∑ i, b i * u i + 0 * ∑ i, c i * u i)) ∂μ = 0 := by
    have hs := integral_sub (i1.add i2) (i0.const_mul 2)
    simp only [Pi.add_apply] at hs
    rw [hs, integral_add i1 i2, integral_const_mul,
      ← h0, ← h1, ← h2]
    norm_num
  have hae := (integral_eq_zero_iff_of_nonneg (fun u => ?_)
    ((i1.add i2).sub (i0.const_mul 2))).mp hz
  · have hf : ∀ᵐ u ∂μ, ∑ i, b i * u i = 0 := by
      filter_upwards [hae] with u hu
      by_contra hne
      have a1 := Real.add_one_lt_exp hne
      have a2 := Real.add_one_lt_exp (neg_ne_zero.mpr hne)
      simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, zero_mul, one_mul, add_zero,
        Real.exp_zero, neg_mul] at hu
      linarith
    have e : Real.exp (1 * 1) = Real.exp (0 * 1) := by
      rw [h 1 1, h 0 1]
      apply integral_congr_ae
      filter_upwards [hf] with u hu
      simp only [hu, mul_zero]
    rw [Real.exp_eq_exp] at e
    norm_num at e
  · have a1 := Real.add_one_le_exp (∑ i, b i * u i)
    have a2 := Real.add_one_le_exp (-∑ i, b i * u i)
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, zero_mul, one_mul, add_zero,
      Real.exp_zero, neg_mul]
    linarith

end OMA.P_mo_133450_c2

theorem OMA.solution : type_of% @OMA.S_mo_133450_c2.main :=
  ⟨OMA.P_mo_133450_c2.part1, OMA.P_mo_133450_c2.part2, OMA.P_mo_133450_c2.part3⟩
