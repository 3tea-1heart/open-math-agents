import OMAStatements.S_arxiv_1905_01694_c2

namespace OMA.P_arxiv_1905_01694_c2
open Metric OMA.S_arxiv_1905_01694_c2

/-- small correction to the first coefficient -/
noncomputable def d : ℂ :=
  ⟨-5778958020125756344777628293/8487248018406140802000000000 + 6809/10000,
    1664190705509680105079616175501129379/4243199646802150093959900000000000000 - 3922/10000⟩
noncomputable def a0 : ℂ := ⟨-6809/10000, 3922/10000⟩
noncomputable def b : ℂ := ⟨-1/4, -7/50⟩
noncomputable def c : ℂ := ⟨0, 11/100⟩
noncomputable def a : ℂ := a0 + d
noncomputable def z1 : ℂ := ⟨99/101, -20/101⟩
noncomputable def z2 : ℂ := ⟨99/101, 20/101⟩
noncomputable def b1 : ℂ := -(z2 + a * z1 + b / 4 * z1 ^ 2 + c / 9 * z1 ^ 3)

noncomputable def g (z : ℂ) : ℂ := 1 + b1 * z + a * z ^ 2 + b / 4 * z ^ 3 + c / 9 * z ^ 4
noncomputable def g' (z : ℂ) : ℂ := b1 + 2 * a * z + 3 * (b / 4) * z ^ 2 + 4 * (c / 9) * z ^ 3
noncomputable def g'' (z : ℂ) : ℂ := 2 * a + 6 * (b / 4) * z + 12 * (c / 9) * z ^ 2
noncomputable def f (z : ℂ) : ℂ := z / g z

lemma norm_le_of {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2) : ‖z‖ ≤ r := by
  rw [← abs_of_nonneg hr, ← abs_of_nonneg (norm_nonneg z)]
  apply sq_le_sq.mp
  rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith

lemma hd : ‖d‖ ≤ 1/10000 := by
  apply norm_le_of (by norm_num); norm_num [d]
lemma ha : ‖a‖ ≤ 79/100 := by
  have : ‖a0‖ ≤ 789/1000 := by apply norm_le_of (by norm_num); norm_num [a0]
  have h2 := norm_add_le a0 d
  have := hd
  unfold a; linarith
lemma hb : ‖b‖ ≤ 29/100 := by
  apply norm_le_of (by norm_num); norm_num [b]
lemma hc : ‖c‖ ≤ 11/100 := by
  apply norm_le_of (by norm_num); norm_num [c]

lemma hz1 : ‖z1‖ = 1 := by
  have h : ‖z1‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num [z1]
  nlinarith [norm_nonneg z1]
lemma hz2 : ‖z2‖ = 1 := by
  have h : ‖z2‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num [z2]
  nlinarith [norm_nonneg z2]

lemma circle_bound (z : ℂ) (hz : ‖z‖ = 1) : ‖a0 + b * z + c * z ^ 2‖ ≤ 9998/10000 := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply, hz] at this; nlinarith
  apply norm_le_of (by norm_num)
  obtain ⟨x, y⟩ := z
  simp only at h
  have key : (a0 + b * ⟨x, y⟩ + c * ⟨x, y⟩ ^ 2 : ℂ).re ^ 2 + (a0 + b * ⟨x, y⟩ + c * ⟨x, y⟩ ^ 2 : ℂ).im ^ 2
     = (-6809/10000 + (-1/4 * x + 7/50 * y) - 11/100 * (2 * x * y)) ^ 2
      + (3922/10000 + (-1/4 * y - 7/50 * x) + 11/100 * (x^2 - y^2)) ^ 2 := by
    simp [a0, b, c, pow_two]; ring
  rw [key]
  have key2 : (-6809/10000 + (-1/4 * x + 7/50 * y) - 11/100 * (2 * x * y)) ^ 2
      + (3922/10000 + (-1/4 * y - 7/50 * x) + 11/100 * (x^2 - y^2)) ^ 2
      = (14232913/20000000) + 2 * (99917/1000000) * x + 2 * (-41469/250000) * y + 2 * (21571/500000) * (x^2 - y^2) + 4 * (74899/1000000) * (x * y) := by
    linear_combination ((821/10000) + (121/10000) * (x^2 + y^2 + 1) + 2 * ((-77/5000) * x + (11/400) * y)) * h
  rw [key2]
  nlinarith [sq_nonneg (x + (-1633/1000) * y + (-1089/1000)), sq_nonneg (y + (137/1000)), h]

lemma disk_bound (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖a + b * z + c * z ^ 2‖ ≤ 1 := by
  have h1 : ‖a0 + b * z + c * z ^ 2‖ ≤ 9998/10000 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0:ℂ) 1)
      (f := fun z => a0 + b * z + c * z ^ 2) isBounded_ball ?_ ?_ ?_
    · exact (by fun_prop : Differentiable ℂ (fun z => a0 + b * z + c * z ^ 2)).diffContOnCl
    · intro w hw
      rw [frontier_ball _ one_ne_zero] at hw
      exact circle_bound w (by simpa using hw)
    · rw [closure_ball _ one_ne_zero]; simpa using hz
  have h2 : a + b * z + c * z ^ 2 = (a0 + b * z + c * z ^ 2) + d := by unfold a; ring
  rw [h2]
  have := norm_add_le (a0 + b * z + c * z ^ 2) d
  have := hd
  linarith

/-- The function `g z / z` is injective on the punctured disk, also against boundary points. -/
lemma inj {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) (h : w * g z = z * g w) : z = w := by
  by_contra hne
  have h1 : (z - w) * (-1 + z * w * (a + b / 4 * (z + w) + c / 9 * (z ^ 2 + z * w + w ^ 2))) = 0 := by
    have : (z - w) * (-1 + z * w * (a + b / 4 * (z + w) + c / 9 * (z ^ 2 + z * w + w ^ 2)))
      = w * g z - z * g w := by unfold g; ring
    rw [this, h, sub_self]
  have h2 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
  have h3 : z * w * (a + b / 4 * (z + w) + c / 9 * (z ^ 2 + z * w + w ^ 2)) = 1 := by
    linear_combination h2
  have h4 : ‖a + b / 4 * (z + w) + c / 9 * (z ^ 2 + z * w + w ^ 2)‖ ≤ 1 := by
    have e1 : ‖z + w‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    have e2 : ‖z ^ 2 + z * w + w ^ 2‖ ≤ 3 := by
      refine (norm_add₃_le).trans ?_
      rw [norm_pow, norm_mul, norm_pow]
      nlinarith [norm_nonneg z, norm_nonneg w]
    have e3 : ‖b / 4 * (z + w)‖ ≤ 29/200 := by
      rw [norm_mul, norm_div]
      have := hb
      norm_num
      nlinarith [norm_nonneg b, norm_nonneg (z + w)]
    have e4 : ‖c / 9 * (z ^ 2 + z * w + w ^ 2)‖ ≤ 11/300 := by
      rw [norm_mul, norm_div]
      have := hc
      norm_num
      nlinarith [norm_nonneg c, norm_nonneg (z ^ 2 + z * w + w ^ 2)]
    refine (norm_add₃_le).trans ?_
    linarith [ha]
  have h5 := congrArg norm h3
  rw [norm_mul, norm_mul, norm_one] at h5
  have h6 : ‖z‖ * ‖w‖ < 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg w), norm_nonneg (a + b / 4 * (z + w) + c / 9 * (z ^ 2 + z * w + w ^ 2))]

lemma g_z1 : g z1 = 0 := by
  have h : z1 * z2 = 1 := by apply Complex.ext <;> norm_num [z1, z2]
  unfold g b1; linear_combination -h

lemma g_ne {z : ℂ} (hz : ‖z‖ < 1) : g z ≠ 0 := by
  intro h
  have := inj hz hz1.le (by rw [h, g_z1]; ring)
  rw [this, hz1] at hz
  exact lt_irrefl _ hz

lemma hg (z : ℂ) : HasDerivAt g (g' z) z := by
  have h := ((((hasDerivAt_const z (1:ℂ)).add ((hasDerivAt_id z).const_mul b1)).add
    ((hasDerivAt_pow 2 z).const_mul a)).add ((hasDerivAt_pow 3 z).const_mul (b/4))).add
    ((hasDerivAt_pow 4 z).const_mul (c/9))
  refine h.congr_deriv ?_
  unfold g'; push_cast; ring

lemma hg' (z : ℂ) : HasDerivAt g' (g'' z) z := by
  have h := (((hasDerivAt_const z b1).add ((hasDerivAt_id z).const_mul (2 * a))).add
    ((hasDerivAt_pow 2 z).const_mul (3 * (b/4)))).add ((hasDerivAt_pow 3 z).const_mul (4 * (c/9)))
  refine h.congr_deriv ?_
  unfold g''; push_cast; ring

lemma hf {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt f ((g z - z * g' z) / g z ^ 2) z := by
  have h := (hasDerivAt_id z).div (hg z) (g_ne hz)
  refine h.congr_deriv ?_
  simp

lemma g_zero : g 0 = 1 := by simp [g]

lemma f_mem : f ∈ classM := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    exact (hf (by simpa using hz)).differentiableAt.differentiableWithinAt
  · simp [f]
  · rw [(hf (z := 0) (by simp)).deriv, g_zero]; simp
  · intro z hz h0
    exact div_ne_zero h0 (g_ne (by simpa using hz))
  · intro z hz h0
    have hz' : ‖z‖ < 1 := by simpa using hz
    have hgz := g_ne hz'
    have e1 : (fun w => w / f w) =ᶠ[nhds z] g := by
      filter_upwards [isOpen_ne.mem_nhds h0] with w hw
      have hw : w ≠ 0 := hw
      unfold f
      rw [div_div_cancel₀ hw]
    have e2 : iteratedDeriv 2 (fun w => w / f w) z = g'' z := by
      rw [e1.iteratedDeriv_eq, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv g = g' from funext fun w => (hg w).deriv, (hg' z).deriv]
    have e3 : z / f z = g z := e1.eq_of_nhds
    have e4 : z ^ 2 * g'' z + (g z - z * g' z) / g z ^ 2 * g z ^ 2 - 1
        = z ^ 2 * (a + b * z + c * z ^ 2) := by
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hgz)]
      unfold g g' g''; ring
    rw [e2, e3, (hf hz').deriv, e4, norm_mul, norm_pow]
    have := disk_bound z hz'.le
    have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz'.le
    nlinarith [norm_nonneg (a + b * z + c * z ^ 2), sq_nonneg ‖z‖]

noncomputable def r : ℂ := ⟨999999/1000000, 0⟩

lemma hr : ‖r‖ < 1 := by
  refine lt_of_le_of_lt (norm_le_of (r := 999999/1000000) (by norm_num) ?_) (by norm_num)
  norm_num [r]

/-- `f z2 = (49/100) f r`, cleared of denominators. -/
lemma chord : r * (49/100) * g z2 = z2 * g r := by
  have h49 : (49/100 : ℂ) = ⟨49/100, 0⟩ := by apply Complex.ext <;> norm_num
  have h4 : (b / 4 : ℂ) = ⟨-1/16, -7/200⟩ := by
    rw [div_eq_iff (by norm_num)]; apply Complex.ext <;> norm_num [b]
  have h9 : (c / 9 : ℂ) = ⟨0, 11/900⟩ := by
    rw [div_eq_iff (by norm_num)]; apply Complex.ext <;> norm_num [c]
  rw [h49]
  unfold g b1
  rw [h4, h9]
  apply Complex.ext <;> norm_num [a, a0, d, r, z1, z2, pow_succ]

end OMA.P_arxiv_1905_01694_c2

open OMA.S_arxiv_1905_01694_c2 OMA.P_arxiv_1905_01694_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_01694_c2.main := by
  intro hsub
  obtain ⟨-, -, hst⟩ := hsub f_mem
  have hmem : f r ∈ f '' Metric.ball 0 1 := ⟨r, by simpa using hr, rfl⟩
  have h := hst hmem (a := 51/100) (b := 49/100) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z, hz, hzr⟩ := h
  have hz' : ‖z‖ < 1 := by simpa using hz
  have hgz := g_ne hz'
  have hgr := g_ne hr
  have e : z / g z = 49/100 * (r / g r) := by
    have : f z = 49/100 * f r := by
      rw [hzr, smul_zero, zero_add, Complex.real_smul]; norm_num
    exact this
  have e2 : z * g r = 49/100 * r * g z := by
    field_simp at e
    linear_combination e / 100
  have hz20 : z2 ≠ 0 := by
    intro h0; have := hz2; rw [h0, norm_zero] at this; norm_num at this
  have hr0 : r ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; norm_num [r] at this
  have e3 : z2 * g z = z * g z2 := by
    have h1 : (49/100 * r) * (z2 * g z) = (49/100 * r) * (z * g z2) := by
      linear_combination (-z2) * e2 - z * chord
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hr0) h1
  have := inj hz' hz2.le e3
  rw [this, hz2] at hz'
  exact lt_irrefl _ hz'
