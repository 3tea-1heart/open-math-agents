import OMAStatements.S_mo_359831
import Mathlib

/-! Supercritical case: put `A = ∫ ‖𝓕 u‖`, which bounds `‖u‖` by inversion and hence `‖𝓕 u‖`, as `u` lives on an interval of
length 1. The pointwise inequality `A a ≤ b a ^ 2 + A ^ 2 / (1 + b)` for `0 ≤ a ≤ A`, with `b = B |ξ| ^ (2 s)` and `B` so large
that `∫ 1 / (1 + b) ≤ 1 / 2`, integrates to `A ^ 2 ≤ 2 B ∫ |ξ| ^ (2 s) ‖𝓕 u‖ ^ 2`. No splitting of the line, no Cauchy-Schwarz.
Critical case: start from a bump `p` with `p (3 / 2) = 1` and iterate `u ↦ p + u (2 x - 3 / 2)`. The value at `3 / 2` grows by 1
at each step, `‖𝓕 u‖ ≤ 2` is preserved, and the energy grows by at most the constant `3 ∫ (1 + |ξ|) ‖𝓕 p‖`, because it does not
increase under the dilation. So the value is `n` and the energy is `O(n)`. The previous proof also absorbed low frequencies and
added up rescaled bumps; the pointwise inequality and the self-similar recursion are what is new here. -/

open MeasureTheory Measure FourierTransform Real VectorFourier Set

theorem c {u : ℝ → ℂ} (h : Continuous u) (k : ∀ x ∉ Ioo (1:ℝ) 2, u x = 0) :
    Integrable u ∧ Continuous (𝓕 u) ∧ ∀ A, (∀ x, ‖u x‖ ≤ A) → ∀ ξ, ‖𝓕 u ξ‖ ≤ A := by
  have i : Integrable u := h.integrable_of_hasCompactSupport (.intro isCompact_Icc fun x i => k x fun j => i (Ioo_subset_Icc_self j))
  refine ⟨i, fourierIntegral_continuous continuous_fourierChar (L := innerₗ ℝ) (by fun_prop) i, fun A a ξ => ?_⟩
  rw [fourier_real_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 1 2) (by simp +contextual [k])]
  exact (norm_setIntegral_le_of_norm_le_const (C := A) (by simp) (by simp [a])).trans_eq (by norm_num)

theorem T {p u : ℝ → ℂ} (hp : Integrable p) (hu : Integrable u) (ξ : ℝ) :
    ‖𝓕 (p + (fun x => u (2 * x)) ∘ (· + -3 / 4)) ξ‖ ≤ ‖𝓕 p ξ‖ + ‖𝓕 u (ξ / 2)‖ / 2 := by
  refine congr(‖$(fourierIntegral_add continuous_fourierChar (L := innerₗ ℝ) (by fun_prop) hp ((hu.comp_mul_left' two_ne_zero).comp_add_right (-3 / 4))) ξ‖).trans_le (norm_add_le_of_le le_rfl (congr(‖$(fourierIntegral_comp_add_right _ _ _ (fun x => u (2 * x)) (-3 / 4)) ξ‖).trans ?_).le)
  simpa [Circle.norm_smul, fourierIntegral, fourier_real_eq, div_eq_inv_mul, mul_comm, mul_left_comm] using congr(‖$(integral_comp_mul_left (fun y => 𝐞 (-(y * (ξ / 2))) • u y) 2)‖)

theorem P {a : ℂ} {w B D G : ℝ} (b : 0 ≤ B * w) (h : ‖a‖ ≤ D) (g : (1 + B * w)⁻¹ ≤ G) : D * ‖a‖ ≤ B * (w * ‖a‖ ^ 2) + D ^ 2 * G := by
  rw [inv_le_iff_one_le_mul₀ (by positivity)] at g
  nlinarith [sq_nonneg (B * w * ‖a‖ - (D - ‖a‖) / 2), mul_nonneg (norm_nonneg a) (sub_nonneg.2 h), sq_nonneg (D - ‖a‖)]

theorem OMA.solution : type_of% @OMA.S_mo_359831.main := by
  refine ⟨fun s hs => ?_, fun C => ?_⟩
  · let G (x : ℝ) := 2 ^ (2 * s - 1) * (1 + ‖x‖) ^ (-(2 * s))
    have I : Integrable G := (integrable_one_add_norm (by simp; linarith)).const_mul _
    have j : 0 ≤ ∫ x, G x := by positivity
    set k := 2 * (∫ x, G x) + 1
    have hk : 0 < k := by positivity
    have hG x : (1 + k ^ (2 * s) * |x| ^ (2 * s))⁻¹ ≤ G (k * x) := by
      have := NNReal.coe_le_coe.2 (NNReal.rpow_add_le_mul_rpow_add_rpow 1 ‖k * x‖₊ (by linarith : 1 ≤ 2 * s))
      simp [abs_of_pos hk, mul_rpow hk.le] at this
      simp only [G, rpow_neg (by positivity : 0 ≤ 1 + ‖k * x‖)]
      field_simp
      simpa [abs_of_pos hk, mul_comm] using this
    have e : ∫ x, G (k * x) ≤ 1 / 2 := by
      rw [integral_comp_mul_left, abs_of_pos (by positivity), smul_eq_mul, inv_mul_le_iff₀ hk]
      linarith
    replace I := I.comp_mul_left' hk.ne'
    have hB : 0 < k ^ (2 * s) := by positivity
    generalize k ^ (2 * s) = B at *
    refine ⟨√(2 * B), by positivity, fun u hu h i x => ?_⟩
    obtain ⟨c₁, c₂, c₃⟩ := c hu h
    have r D := (i.const_mul B).add (I.const_mul (D ^ 2))
    have F : Integrable (𝓕 u) := (r (1 + ∫ x, ‖u x‖)).mono' (by fun_prop) (.of_forall fun ξ =>
      (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))).trans (P (by positivity) ((norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans (by simp)) (hG ξ)))
    set A := ∫ ξ, ‖𝓕 u ξ‖
    have m x : ‖u x‖ ≤ A := by
      rw [← hu.fourierInv_fourier_eq c₁ F]
      exact norm_fourierIntegral_le_integral_norm _ _ _ _ _
    have := (integral_mono (F.norm.const_mul A) (r A) fun ξ => P (by positivity) (c₃ A m ξ) (hG ξ)).trans_eq (integral_add (i.const_mul B) (I.const_mul (A ^ 2)))
    simp only [integral_const_mul] at this
    rw [← sqrt_mul (by positivity)]
    exact (m x).trans (le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg A)]))
  · obtain ⟨f, f1, f2, f3, f5, f4⟩ := exists_contDiff_tsupport_subset (n := ⊤) (Ioo_mem_nhds (by norm_num : (1:ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2))
    let p x : ℂ := f x
    have p0 x (h : x ∉ Ioo (1:ℝ) 2) : p x = 0 := by
      simp [p, image_eq_zero_of_notMem_tsupport fun k => h (f1 k)]
    let P : SchwartzMap ℝ ℂ := (f2.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp f3)
    have q : Integrable fun ξ : ℝ => 3 * ((1 + |ξ|) * ‖𝓕 p ξ‖) :=
      ((((𝓕 P).integrable_pow_mul volume 0).add ((𝓕 P).integrable_pow_mul volume 1)).congr (.of_forall fun ξ => by simp [add_mul]; rfl)).const_mul 3
    obtain ⟨c₁, c₂, c₃⟩ := c (by fun_prop) p0
    set K := ∫ ξ : ℝ, 3 * ((1 + |ξ|) * ‖𝓕 p ξ‖) with hK
    have R (n : ℕ) : ∃ (u : ℝ → ℂ) (g : ℝ → ℝ), Continuous u ∧ (∀ x ∉ Ioo (1:ℝ) 2, u x = 0) ∧ Integrable g ∧ ∫ ξ, g ξ = n * K ∧ u (3 / 2) = n ∧ ∀ ξ, ‖𝓕 u ξ‖ ≤ 2 ∧ (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2 ≤ g ξ := by
      induction' n with n k
      · exact ⟨0, 0, by simp [continuous_zero, fourier_real_eq]⟩
      obtain ⟨u, g, u1, u2, u3, u4, u5, u6⟩ := k
      refine ⟨p + (fun x => u (2 * x)) ∘ (· + -3 / 4), _, by fun_prop, fun x h => ?_, q.add ((u3.comp_div two_ne_zero).const_mul (1 / 2)), (integral_add q ((u3.comp_div two_ne_zero).const_mul _)).trans ?_, by norm_num [p, f4, u5, add_comm], fun ξ => ?_⟩
      · simp [p0 x h, u2 (2 * (x + -3 / 4)) (by simp at *; grind)]
      · rw [← hK, integral_const_mul, integral_comp_div g, u4]
        simp
        ring
      · have t := T c₁ (c u1 u2).1 ξ
        have := c₃ 1 (fun x => by
          have := f5 ⟨x, rfl⟩
          simp [p, abs_le]
          grind) ξ
        obtain ⟨h, k⟩ := u6 (ξ / 2)
        have h := (pow_le_pow_left₀ (norm_nonneg _) t 2).trans (by nlinarith [norm_nonneg (𝓕 p ξ)] : _ ≤ 3 * ‖𝓕 p ξ‖ + ‖𝓕 u (ξ / 2)‖ ^ 2 / 4)
        rw [abs_div, abs_two] at k
        exact ⟨by linarith, by
          simp only [Pi.add_apply]
          nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + |ξ|), sq_nonneg ‖𝓕 u (ξ / 2)‖]⟩
    obtain ⟨n, k⟩ := exists_nat_gt (C ^ 2 * K)
    obtain ⟨u, g, u1, u2, u3, u4, u5, u6⟩ := R n
    have := (c u1 u2).2.1
    have i := u3.mono' (by fun_prop) (.of_forall fun ξ => (norm_of_nonneg (by positivity)).trans_le (u6 ξ).2)
    have d := (integral_mono i u3 fun ξ => (u6 ξ).2).trans_eq u4
    have : (0:ℝ) < n := k.trans_le' (by positivity)
    refine ⟨u, u1, u2, i, 3 / 2, lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_⟩
    rw [mul_pow, sq_sqrt (by positivity), u5]
    norm_num
    nlinarith [sq_nonneg C]
