import OMAReductions.R_aist_complex_grothendieck_constant_R2

/-!
Credit: @bigdegenenergy

Proof of `OMA.R_aist_complex_grothendieck_constant_R2.H1`:
Every `2 × n` complex matrix satisfies the complex Grothendieck inequality
with constant `6 / 5` across all Hilbert dimensions `d`.
-/

private lemma real_bound (p q u v r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ q) (hqp : q ≤ p)
    (h0 : -1 ≤ r) (h1 : r ≤ 1) (hs : u ^ 2 + v ^ 2 = p ^ 2 + q ^ 2)
    (huv : p ^ 2 - q ^ 2 ≤ 2 * u * v) :
    (1 + r) / 2 * p ^ 2 + (1 - r) / 2 * q ^ 2 ≤
      (6 / 5 * ((1 + r) / 4 * p + 1 / 4 * u + (1 - r) / 4 * q + 1 / 4 * v)) ^ 2 := by
  have h75 : 7 / 5 * p ≤ u + v :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by nlinarith [sq_nonneg p])
  have hp : 0 ≤ p := hq.trans hqp
  have a : 0 ≤ 1 + r := by linarith
  have b : 0 ≤ 1 - r := by linarith
  refine le_trans ?_ (pow_le_pow_left₀
    (show 0 ≤ 6 / 5 * ((1 + r) / 4 * p + (1 - r) / 4 * q + 7 / 20 * p) by positivity)
    (by linarith) 2)
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hqp) hq) (show 0 ≤ 1172 - 970 * r by linarith),
    mul_nonneg (show 0 ≤ 225 * r ^ 2 - 170 * r + 46 by nlinarith [sq_nonneg (45 * r - 17)])
      (sq_nonneg (p - q)), sq_nonneg q]

private lemma pointwise (A B : ℂ) (r V : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hV : V ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * r * (A * starRingEnd ℂ B).re) :
    V ≤ 6 / 5 * ((1 + r) / 4 * ‖A + B‖ + 1 / 4 * ‖A + Complex.I * B‖ +
      (1 - r) / 4 * ‖A - B‖ + 1 / 4 * ‖A - Complex.I * B‖) := by
  have huv : |‖A + B‖ ^ 2 - ‖A - B‖ ^ 2| ≤ 2 * ‖A + Complex.I * B‖ * ‖A - Complex.I * B‖ := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    simp [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (A.re ^ 2 + A.im ^ 2 - B.re ^ 2 - B.im ^ 2)]
  have hs : ‖A + Complex.I * B‖ ^ 2 + ‖A - Complex.I * B‖ ^ 2 = ‖A + B‖ ^ 2 + ‖A - B‖ ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]; ring
  have hV' : V ^ 2 = (1 + r) / 2 * ‖A + B‖ ^ 2 + (1 - r) / 2 * ‖A - B‖ ^ 2 := by
    rw [hV]; simp [Complex.sq_norm, Complex.normSq_apply]; ring
  have := sub_nonneg.2 hr1
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hV'.trans_le ?_)
  obtain ⟨h1, h2⟩ := abs_le.1 huv
  rcases le_total ‖A - B‖ ‖A + B‖ with h | h
  · exact real_bound _ _ _ _ r (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h (by linarith) hr1 hs h2
  · linarith [real_bound _ _ _ _ (-r) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h
      (by linarith) (by linarith) (hs.trans (add_comm _ _))
      (show ‖A - B‖ ^ 2 - ‖A + B‖ ^ 2 ≤ _ by linarith)]

theorem OMA.solution : OMA.R_aist_complex_grothendieck_constant_R2.H1 := by
  intro n d a x y hx hy
  let X : Fin 2 → EuclideanSpace ℂ (Fin d) := fun i => WithLp.toLp 2 (x i)
  let Y : Fin n → EuclideanSpace ℂ (Fin d) := fun j => WithLp.toLp 2 (y j)
  have hX : ∀ i, ‖X i‖ = 1 := fun i => by simp [X, EuclideanSpace.norm_eq, hx]
  have hY : ∀ j, ‖Y j‖ = 1 := fun j => by simp [Y, EuclideanSpace.norm_eq, hy]
  have hS : ∀ j, ∑ i, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k =
      inner ℂ (∑ i, starRingEnd ℂ (a i j) • X i) (Y j) := fun j => by
    simp [X, Y, PiLp.inner_apply, mul_comm]
  obtain ⟨r, hr0, hr1, u, hu, hz⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ∃ u : ℂ, ‖u‖ = 1 ∧ u * r = inner ℂ (X 0) (X 1) :=
    ⟨_, norm_nonneg _, (norm_inner_le_norm _ _).trans (by simp [hX]), Complex.exists_norm_mul_eq_self _⟩
  let f : ℂ → ℝ := fun w => ∑ j, ‖a 0 j + w * (a 1 j * starRingEnd ℂ u)‖
  obtain ⟨w, hw, hge⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ (1 + r) / 4 * f 1 + 1 / 4 * f Complex.I +
      (1 - r) / 4 * f (-1) + 1 / 4 * f (-Complex.I) ≤ f w := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left (h 1 (by simp)).le (show 0 ≤ (1 + r) / 4 by linarith),
      mul_le_mul_of_nonneg_left (h (-1) (by simp)).le (show 0 ≤ (1 - r) / 4 by linarith),
      h Complex.I (by simp), h (-Complex.I) (by simp)]
  choose t ht htc using fun j => Complex.exists_norm_eq_mul_self (a 0 j + w * (a 1 j * starRingEnd ℂ u))
  refine ⟨![1, starRingEnd ℂ u * w], t, fun i => by fin_cases i <;> simp [hu, hw], ht, ?_⟩
  have e : ∑ i, ∑ j, a i j * ![1, starRingEnd ℂ u * w] i * t j = (f w : ℂ) := by
    rw [Finset.sum_comm]
    simp only [f, Complex.ofReal_sum, htc, Fin.sum_univ_two]
    exact Finset.sum_congr rfl fun j _ => by simp; ring
  rw [e, Complex.norm_of_nonneg (by positivity), Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hge (by norm_num))
  simp_rw [hS]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (norm_inner_le_norm _ _).trans
    (pointwise (a 0 j) (a 1 j * starRingEnd ℂ u) r _ hr0 hr1 ?_)).trans_eq ?_)
  · rw [hY, mul_one, Fin.sum_univ_two, norm_add_sq (𝕜 := ℂ)]
    simp [norm_smul, inner_smul_left, inner_smul_right, hX, ← hz, hu, Complex.mul_re, Complex.mul_im]
    ring
  · simp [f, ← Finset.mul_sum, Finset.sum_add_distrib, sub_eq_add_neg]
