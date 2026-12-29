import OMAStatements.S_mo_73705_c2
namespace OMA.P_mo_73705_c2
open Real

noncomputable def H (r : ℝ) : ℝ := √(r ^ 2 - (1 + log r) ^ 2) - arccos ((1 + log r) / r)

lemma log_bd {r : ℝ} (h : 1 ≤ r) : 0 ≤ log r ∧ 1 + log r ≤ r :=
  ⟨log_nonneg h, by have := log_le_sub_one_of_pos (show 0 < r by linarith); linarith⟩

lemma outer (R T : ℝ) (hR : 1 ≤ R) (hT : 0 < T) (h : T < H R) :
    ∃ r φ : ℝ, 1 < r ∧ r < R ∧ 0 < φ ∧ φ < π / 2 ∧ r * cos φ = 1 + log r ∧ r * sin φ = φ + T := by
  have hc : ContinuousOn H (Set.Icc 1 R) := by
    unfold H
    have h1 : ContinuousOn (fun r : ℝ => log r) (Set.Icc 1 R) :=
      continuousOn_log.mono (fun x hx => by have := hx.1; simp; linarith)
    apply ContinuousOn.sub
    · exact (((continuousOn_id.pow 2).sub ((continuousOn_const.add h1).pow 2))).sqrt
    · exact continuous_arccos.comp_continuousOn
        ((continuousOn_const.add h1).div continuousOn_id (fun x hx => by have := hx.1; simp; linarith))
  have h1 : H 1 = 0 := by simp [H]
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Ioo hR hc (show T ∈ Set.Ioo (H 1) (H R) from ⟨by rw [h1]; exact hT, h⟩)
  have hb := log_bd hr1.le
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < (1 + log r) / r := div_pos (by linarith) hr0
  have hx1 : (1 + log r) / r ≤ 1 := by rw [div_le_one hr0]; exact hb.2
  have hs : r * sin (arccos ((1 + log r) / r)) = arccos ((1 + log r) / r) + T := by
    rw [sin_arccos, ← hr, H]
    have : r ^ 2 - (1 + log r) ^ 2 = r ^ 2 * (1 - ((1 + log r) / r) ^ 2) := by field_simp
    rw [this, sqrt_mul (by positivity), sqrt_sq hr0.le]; ring
  refine ⟨r, arccos ((1 + log r) / r), hr1, hr2, ?_, arccos_lt_pi_div_two.2 hx0, ?_, hs⟩
  · rcases (arccos_nonneg ((1 + log r) / r)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hs; simp at hs; linarith
  · rw [cos_arccos (by linarith) hx1]; field_simp

lemma H_pos (R : ℝ) (hR : 1 < R) : 0 < H R := by
  have hb := log_bd hR.le
  have hl : 0 < log R := log_pos hR
  have hr0 : 0 < R := by linarith
  have hx0 : 0 < (1 + log R) / R := div_pos (by linarith) hr0
  have hlt : 1 + log R < R := by
    have := log_lt_sub_one_of_pos hr0 hR.ne'; linarith
  have hx1 : (1 + log R) / R < 1 := by rw [div_lt_one hr0]; exact hlt
  set φ := arccos ((1 + log R) / R) with hφ
  have h1 : 0 < φ := arccos_pos.2 hx1
  have h2 : φ < π / 2 := arccos_lt_pi_div_two.2 hx0
  have hs : √(R ^ 2 - (1 + log R) ^ 2) = R * sin φ := by
    rw [hφ, sin_arccos]
    have : R ^ 2 - (1 + log R) ^ 2 = R ^ 2 * (1 - ((1 + log R) / R) ^ 2) := by field_simp
    rw [this, sqrt_mul (by positivity), sqrt_sq hr0.le]
  have hc : R * cos φ = 1 + log R := by rw [hφ, cos_arccos (by linarith) hx1.le]; field_simp
  have ht := lt_tan h1 h2
  have hcp : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have hsp : 0 < sin φ := sin_pos_of_pos_of_lt_pi h1 (by linarith)
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hcp] at ht
  have : H R = R * sin φ - φ := by rw [H, hs]
  rw [this]
  have h3 : sin φ / cos φ ≤ R * sin φ := by
    rw [div_le_iff₀ hcp]
    have : R * sin φ * cos φ = sin φ * (R * cos φ) := by ring
    rw [this, hc]; nlinarith
  have h4 : φ < sin φ / cos φ := by rw [lt_div_iff₀ hcp]; exact ht
  linarith

lemma H_sq (N : ℕ) (hN : 2 ≤ N) : (N : ℝ) ^ 2 - 1 - π / 2 ≤ H ((N : ℝ) ^ 2) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < N := by linarith
  have hl : log N ≤ N / 2 - 1 + 0.6931471808 := by
    have h3 := log_le_sub_one_of_pos (show (0 : ℝ) < N / 2 by linarith)
    rw [log_div h0.ne' (by norm_num)] at h3
    linarith [log_two_lt_d9]
  have hl0 : 0 ≤ log N := log_nonneg (by linarith)
  have hlog : log ((N : ℝ) ^ 2) = 2 * log N := by rw [log_pow]; norm_num
  have h5 : arccos ((1 + log ((N : ℝ) ^ 2)) / (N : ℝ) ^ 2) ≤ π / 2 :=
    arccos_le_pi_div_two.2 (by rw [hlog]; positivity)
  have h6 : (N : ℝ) ^ 2 - 1 ≤ √(((N : ℝ) ^ 2) ^ 2 - (1 + log ((N : ℝ) ^ 2)) ^ 2) := by
    apply le_sqrt_of_sq_le
    rw [hlog]
    have : (1 + 2 * log N) ^ 2 ≤ (N + 0.3863) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith); linarith
    nlinarith
  unfold H; linarith

lemma H_four : 2 * π / 3 < H 4 := by
  have hlog : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have a := log_two_lt_d9
  have b := log_two_gt_d9
  have h5 : arccos ((1 + log (4 : ℝ)) / 4) ≤ π / 3 := by
    rw [← arccos_cos (show 0 ≤ π / 3 by positivity) (by linarith [pi_pos]), cos_pi_div_three]
    apply arccos_le_arccos
    rw [hlog]; linarith
  have h6 : π < √((4 : ℝ) ^ 2 - (1 + log (4 : ℝ)) ^ 2) := by
    apply lt_sqrt_of_sq_lt
    rw [hlog]
    have := pi_lt_d2
    have := pi_pos
    nlinarith
  have h7 : H 4 = √((4 : ℝ) ^ 2 - (1 + log (4 : ℝ)) ^ 2) - arccos ((1 + log (4 : ℝ)) / 4) := rfl
  rw [h7]
  generalize √((4 : ℝ) ^ 2 - (1 + log (4 : ℝ)) ^ 2) = A at *
  generalize arccos ((1 + log (4 : ℝ)) / 4) = B at *
  linarith

open Complex in
lemma eq_exp_one {u : ℂ} (c : ℝ) (h : u = cexp (u - 1 - c * I)) (hu : 1 ≤ ‖u‖) (hu2 : ‖u‖ ≤ 1) :
    u = 1 := by
  have hn : ‖u‖ = 1 := le_antisymm hu2 hu
  have h1 := congrArg norm h
  rw [Complex.norm_exp, hn] at h1
  have h2 : u.re = 1 := by
    have := (Real.exp_eq_one_iff _).1 h1.symm
    simp at this; linarith
  have h3 : u.im = 0 := by
    have h4 := Complex.sq_norm u
    rw [hn, Complex.normSq_apply, h2] at h4
    nlinarith
  apply Complex.ext <;> simp [h2, h3]

open Complex in
lemma inner (t : ℝ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ u = cexp (u - 1 - t * I) := by
  have hb : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ‖cexp (u - 1 - t * I)‖ ≤ 1 := by
    intro u hu
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have := (Complex.re_le_norm u).trans (by simpa using hu)
    simp; linarith
  have key : ∀ m : ℕ, ∃ u ∈ Metric.closedBall (0 : ℂ) 1,
      ((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * cexp (u - 1 - t * I) = u := by
    intro m
    have hs0 : 0 ≤ 1 - 1 / ((m : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith [m.cast_nonneg (α := ℝ)]
    have hs1 : 1 - 1 / ((m : ℝ) + 1) < 1 := by
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    generalize 1 - 1 / ((m : ℝ) + 1) = s at hs0 hs1 ⊢
    lift s to NNReal using hs0
    have hs0 := s.coe_nonneg
    let f : ℂ → ℂ := fun u => ((s : ℝ) : ℂ) * cexp (u - 1 - t * I)
    have hm : Set.MapsTo f (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
      intro u hu
      have := hb u hu
      simp only [f, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [norm_nonneg (cexp (u - 1 - t * I))]
    have hd : ∀ u : ℂ, HasDerivAt f (((s : ℝ) : ℂ) * cexp (u - 1 - t * I)) u := by
      intro u
      have := (((hasDerivAt_id u).sub_const (1 : ℂ)).sub_const (t * I)).cexp.const_mul ((s : ℝ) : ℂ)
      simpa [f] using this
    have hL : LipschitzOnWith s f (Metric.closedBall (0 : ℂ) 1) := by
      apply Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_closedBall _ _)
        (fun x _ => (hd x).hasDerivWithinAt)
      intro x hx
      have := hb x hx
      rw [← NNReal.coe_le_coe]
      simp only [coe_nnnorm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [norm_nonneg (cexp (x - 1 - t * I))]
    have hC : ContractingWith s (hm.restrict f _ _) :=
      ⟨by rw [← NNReal.coe_lt_coe]; exact hs1, fun x y => hL x.2 y.2⟩
    obtain ⟨y, hy, hy2, -⟩ := hC.exists_fixedPoint' (x := 0) (Metric.isClosed_closedBall.isComplete) hm (by simp) (edist_ne_top _ _)
    exact ⟨y, hy, hy2⟩
  choose u hu hu2 using key
  obtain ⟨a, ha, φ, hφ, hl⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hu
  refine ⟨a, by simpa using ha, ?_⟩
  have h1 : Filter.Tendsto (fun m : ℕ => ((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ)) Filter.atTop (nhds ((1 - 0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
  have h2 : Filter.Tendsto (fun m => cexp (u (φ m) - 1 - t * I)) Filter.atTop (nhds (cexp (a - 1 - t * I))) :=
    ((hl.sub_const _).sub_const _).cexp
  have h3 := (h1.comp hφ.tendsto_atTop).mul h2
  have h4 := tendsto_nhds_unique hl (h3.congr (fun m => hu2 (φ m)))
  simpa using h4

open Complex in
lemma outerC (R T : ℝ) (hR : 1 ≤ R) (hT : 0 < T) (h : T < H R) :
    ∃ u : ℂ, 1 < ‖u‖ ∧ ‖u‖ < R ∧ 0 < u.im ∧ u = cexp (u - 1 - T * I) := by
  obtain ⟨r, φ, h1, h2, h3, h4, h5, h6⟩ := outer R T hR hT h
  have hr0 : 0 < r := by linarith
  have hre : ((r : ℂ) * cexp (φ * I)).re = 1 + Real.log r := by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, h5]
  have him : ((r : ℂ) * cexp (φ * I)).im = φ + T := by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, h6]
  have hn : ‖(r : ℂ) * cexp (φ * I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_one]
  refine ⟨r * cexp (φ * I), by rw [hn]; exact h1, by rw [hn]; exact h2, by rw [him]; linarith, ?_⟩
  have : (r : ℂ) * cexp (φ * I) - 1 - T * I = Real.log r + φ * I := by
    apply Complex.ext
    · simp only [Complex.sub_re, hre]; simp
    · simp only [Complex.sub_im, him]; simp
  rw [this, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0]

open Complex in
/-- injectivity of `u e^{-u}` on the open unit disc -/
lemma inj_disc {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (h : a * cexp (-a) = b * cexp (-b)) : a = b := by
  have main : ∀ a b : ℂ, ‖a‖ < 1 → a * cexp (-a) = b * cexp (-b) → 0 ≤ (a - b).re → a = b := by
    intro a b ha h hre
    have h1 : b = a * cexp (-(a - b)) := by
      calc b = b * cexp (-b) * cexp b := by rw [mul_assoc, ← Complex.exp_add]; simp
        _ = a * (cexp (-a) * cexp b) := by rw [← h]; ring
        _ = _ := by rw [← Complex.exp_add]; congr 2; ring
    have h2 : ‖cexp (-(a - b)) - cexp 0‖ ≤ 1 * ‖-(a - b) - 0‖ := by
      apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := {z : ℂ | z.re ≤ 0}) (f' := cexp)
        (fun x _ => (Complex.hasDerivAt_exp x).hasDerivWithinAt)
      · intro x hx; rw [Complex.norm_exp, Real.exp_le_one_iff]; exact hx
      · exact convex_halfSpace_re_le 0
      · simp
      · simp only [Set.mem_ofPred_eq, Complex.neg_re]; linarith
    rw [Complex.exp_zero, one_mul, sub_zero, norm_neg] at h2
    have h3 : ‖a - b‖ = ‖a‖ * ‖cexp (-(a - b)) - 1‖ := by
      rw [← norm_mul, ← norm_neg]; congr 1
      linear_combination h1
    by_contra hne
    have h4 : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith [norm_nonneg a]
  rcases le_total 0 (a - b).re with h0 | h0
  · exact main a b ha h h0
  · exact (main b a hb h.symm (by have : b - a = -(a - b) := by ring
                                  rw [this, Complex.neg_re]; linarith)).symm
end OMA.P_mo_73705_c2
namespace OMA.P_mo_73705_c2
open Complex OMA.S_mo_73705_c2

lemma radius_pos {N : ℕ} (hN : 0 < N) : 0 < radius N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

lemma radius_pow {N : ℕ} (hN : 0 < N) : radius N ^ N = N := by
  unfold radius
  rw [one_div]
  exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hN.ne'

lemma norm_lt {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) :
    ‖z‖ < ρ ↔ ‖(N : ℂ) * z ^ N‖ < N * ρ ^ N := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  rw [norm_mul, norm_pow, Complex.norm_natCast, mul_lt_mul_iff_right₀ h,
    pow_lt_pow_iff_left₀ (norm_nonneg _) hρ hN.ne']

lemma norm_lt_radius {N : ℕ} (hN : 0 < N) (z : ℂ) :
    ‖z‖ < radius N ↔ ‖(N : ℂ) * z ^ N‖ < (N : ℝ) ^ 2 := by
  rw [norm_lt hN (radius_pos hN).le, radius_pow hN, sq]

lemma w_pow {N : ℕ} (hN : 0 < N) (j : ℕ) : (N : ℂ) * w N j ^ N = 1 := by
  have h : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : (radius N : ℂ) ^ N = N := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (radius_pow hN)
  unfold w
  rw [mul_pow, div_pow, h1, ← Complex.exp_nat_mul,
    show (N : ℂ) * (2 * Real.pi * I * j / N) = j * (2 * Real.pi * I) by field_simp,
    Complex.exp_nat_mul_two_pi_mul_I, one_pow]
  field_simp

lemma w_of_pow {N : ℕ} (hN : 0 < N) {z : ℂ} (h : (N : ℂ) * z ^ N = 1) :
    ∃ j ∈ Finset.Icc 1 N, z = w N j := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : (radius N : ℂ) ^ N = N := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (radius_pow hN)
  have hr : (radius N : ℂ) ≠ 0 := by exact_mod_cast (radius_pos hN).ne'
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨i, hi, hi2⟩ := (Complex.isPrimitiveRoot_exp N hN.ne').eq_pow_of_pow_eq_one
    (show ((radius N : ℂ) * z) ^ N = 1 by rw [mul_pow, h1, h])
  rw [← Complex.exp_nat_mul] at hi2
  rcases Nat.eq_zero_or_pos i with rfl | hp
  · refine ⟨N, by simp; omega, ?_⟩
    simp only [Nat.cast_zero, zero_mul, Complex.exp_zero] at hi2
    unfold w
    rw [show (2 * Real.pi * I * N / N : ℂ) = 2 * Real.pi * I by field_simp, Complex.exp_two_pi_mul_I]
    field_simp; rw [mul_comm]; exact hi2.symm
  · refine ⟨i, by simp; omega, ?_⟩
    unfold w
    rw [show (2 * Real.pi * I * i / N : ℂ) = i * (2 * Real.pi * I / N) by ring, hi2]
    field_simp

lemma mem_small {N : ℕ} (hN : 0 < N) {ρ : ℝ} {z : ℂ} (hz : ‖z‖ < ρ) (h0 : z ≠ 0)
    (h1 : (N : ℂ) * z ^ N ≠ 1) : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε ≤ δ → z ∈ U N ρ ε := by
  obtain ⟨j, hj, hj2⟩ := Finset.exists_min_image (Finset.Icc 1 N) (fun j => dist z (w N j)) ⟨1, by simp; omega⟩
  refine ⟨dist z (w N j), dist_pos.2 (fun h => h1 (h ▸ w_pow hN j)), fun ε hε => ?_⟩
  refine ⟨⟨by simpa using hz, ?_⟩, by simpa using h0⟩
  simp only [Set.mem_iUnion, Metric.mem_ball, not_exists, not_lt]
  intro i hi
  exact hε.trans (hj2 i hi)

lemma mem_U {N : ℕ} (hN : 0 < N) {ρ ε : ℝ} (hε : 0 < ε) {z : ℂ} (h : z ∈ U N ρ ε) :
    ‖z‖ < ρ ∧ z ≠ 0 ∧ (N : ℂ) * z ^ N ≠ 1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by simpa using h1, by simpa using h3, fun h => h2 ?_⟩
  obtain ⟨j, hj, rfl⟩ := w_of_pow hN h
  simp only [Set.mem_iUnion]
  exact ⟨j, hj, Metric.mem_ball_self hε⟩

lemma not_unique {N : ℕ} (hN : 0 < N) {E : ℂ → Prop} {a b : ℂ} (hab : a ≠ b)
    (ha : ‖a‖ < radius N) (hb : ‖b‖ < radius N) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha1 : (N : ℂ) * a ^ N ≠ 1) (hb1 : (N : ℂ) * b ^ N ≠ 1) (hEa : E a) (hEb : E b) :
    ¬ UniqueSolution N E := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨d1, hd1, h1⟩ := mem_small hN ha ha0 ha1
  obtain ⟨d2, hd2, h2⟩ := mem_small hN hb hb0 hb1
  have hm : 0 < min (δ / 2) (min d1 d2) := by positivity
  obtain ⟨z, -, hz⟩ := h _ hm ((min_le_left _ _).trans_lt (by linarith))
  exact hab ((hz a ⟨h1 _ ((min_le_right _ _).trans (min_le_left _ _)), hEa⟩).trans
    (hz b ⟨h2 _ ((min_le_right _ _).trans (min_le_right _ _)), hEb⟩).symm)

lemma is_unique {N : ℕ} (hN : 0 < N) {E : ℂ → Prop} {a : ℂ}
    (ha : ‖a‖ < radius N) (ha0 : a ≠ 0) (ha1 : (N : ℂ) * a ^ N ≠ 1) (hEa : E a)
    (h : ∀ z, ‖z‖ < radius N → z ≠ 0 → E z → z = a) : UniqueSolution N E := by
  obtain ⟨d1, hd1, h1⟩ := mem_small hN ha ha0 ha1
  refine ⟨d1, hd1, fun ε h0 h2 => ⟨a, ⟨h1 ε h2.le, hEa⟩, fun z hz => ?_⟩⟩
  obtain ⟨p, q, -⟩ := mem_U hN h0 hz.1
  exact h z p q hz.2

lemma exp_logN {N : ℕ} (hN : 0 < N) : cexp (Real.log N : ℂ) = N := by
  rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hN)]; simp

/-- the right side of the equation modulo `2πi` with phase `β` -/
noncomputable def C (N : ℕ) (β : ℝ) : ℂ := cexp (1 / N + (Real.log N : ℂ) / N + β * I)

lemma mod_iff (N n k : ℕ) (z : ℂ) : EquationMod N n k z ↔ g N z = C N (2 * Real.pi * k / n) := by
  unfold EquationMod C
  rw [show ((2 * Real.pi * k / n : ℝ) : ℂ) * I = 2 * Real.pi * I * k / n by push_cast; ring]

lemma lift {N : ℕ} (hN : 0 < N) (β : ℝ) {u : ℂ} (h : u = cexp (u - 1 - ((N * β : ℝ) : ℂ) * I)) :
    ∃ z : ℂ, z ≠ 0 ∧ (N : ℂ) * z ^ N = u ∧ g N z = C N β := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : cexp (u / N - 1 / N - (Real.log N : ℂ) / N - β * I) ^ N = u / N := by
    rw [← Complex.exp_nat_mul,
      show (N : ℂ) * (u / N - 1 / N - (Real.log N : ℂ) / N - β * I)
        = (u - 1 - ((N * β : ℝ) : ℂ) * I) - Real.log N by push_cast; field_simp; ring,
      Complex.exp_sub, ← h, exp_logN hN]
  refine ⟨cexp (u / N - 1 / N - (Real.log N : ℂ) / N - β * I), Complex.exp_ne_zero _, ?_, ?_⟩
  · rw [h1]; field_simp
  · unfold g C
    rw [h1, ← Complex.exp_sub]; congr 1; ring

lemma unlift {N : ℕ} (hN : 0 < N) (β : ℝ) {z : ℂ} (hz : z ≠ 0) (h : g N z = C N β) :
    (N : ℂ) * z ^ N = cexp ((N : ℂ) * z ^ N - 1 - ((N * β : ℝ) : ℂ) * I) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : z = cexp (z ^ N - (1 / N + (Real.log N : ℂ) / N + β * I)) := by
    unfold g C at h
    rw [Complex.exp_sub, ← h]; field_simp [Complex.exp_ne_zero]
  have h2 : z ^ N = cexp ((N : ℂ) * z ^ N - 1 - ((N * β : ℝ) : ℂ) * I) / N := by
    conv_lhs => rw [h1]
    rw [← exp_logN hN, ← Complex.exp_sub, ← Complex.exp_nat_mul, exp_logN hN]
    congr 1; push_cast; field_simp; ring
  conv_lhs => rw [h2]
  field_simp

/-- changing the phase by a multiple of `2π` -/
lemma phase {u : ℂ} {s t : ℝ} (m : ℤ) (hst : s = t + 2 * Real.pi * m) (h : u = cexp (u - 1 - t * I)) :
    u = cexp (u - 1 - s * I) := by
  have : u - 1 - s * I = (u - 1 - t * I) + ((-m : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hst]; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; exact h

lemma conj_sol {u : ℂ} {t : ℝ} (h : u = cexp (u - 1 - t * I)) :
    (starRingEnd ℂ) u = cexp ((starRingEnd ℂ) u - 1 - ((-t : ℝ) : ℂ) * I) := by
  conv_lhs => rw [h]
  rw [← Complex.exp_conj]; congr 1; simp

/-- injectivity in the small disc -/
lemma g_inj {N : ℕ} (hN : 0 < N) {a b : ℂ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : ‖(N : ℂ) * a ^ N‖ < 1) (hb : ‖(N : ℂ) * b ^ N‖ < 1) (h : g N a = g N b) : a = b := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold g at h
  have h1 : a * cexp (-(a ^ N)) = b * cexp (-(b ^ N)) := by
    rw [Complex.exp_neg, Complex.exp_neg]
    have := congrArg (fun x => x⁻¹) h
    simpa [inv_div, div_eq_mul_inv] using this
  have h2 : ∀ x : ℂ, (N : ℂ) * x ^ N * cexp (-((N : ℂ) * x ^ N)) = N * (x * cexp (-(x ^ N))) ^ N := by
    intro x; rw [mul_pow, ← Complex.exp_nat_mul]; ring_nf
  have h3 := inj_disc ha hb (by rw [h2, h2, h1])
  have h4 : a ^ N = b ^ N := mul_left_cancel₀ hN0 h3
  rw [h4] at h1
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) h1

/-- if the right side is real up to sign, uniqueness fails by complex conjugation -/
lemma conj_fail {N : ℕ} (hN : 0 < N) {β : ℝ} (m l : ℤ) (h1 : 2 * β = 2 * Real.pi * m)
    (h2 : N * β = 2 * Real.pi * l) : ¬ UniqueSolution N (fun z => g N z = C N β) := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨z, ⟨hz, hE⟩, -⟩ := h (δ / 2) (by linarith) (by linarith)
  obtain ⟨p, q, r⟩ := mem_U hN (by linarith) hz
  have hcE : g N ((starRingEnd ℂ) z) = C N β := by
    have : g N ((starRingEnd ℂ) z) = (starRingEnd ℂ) (g N z) := by
      unfold g; rw [map_div₀, ← Complex.exp_conj, map_pow]
    rw [this, hE]; unfold C
    rw [← Complex.exp_conj, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-m, ?_⟩
    have h1' : (2 : ℂ) * β = 2 * Real.pi * m := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h1
    simp only [map_add, map_div₀, map_one, map_natCast, Complex.conj_ofReal, map_mul, Complex.conj_I]
    push_cast
    linear_combination -I * h1'
  have hreal : z = (starRingEnd ℂ) z := by
    by_contra hne
    exact not_unique hN hne p (by simpa using p) q (by simpa using q) r
      (by intro h; apply r; have := congrArg (starRingEnd ℂ) h; simpa using this) hE hcE ⟨δ, hδ, h⟩
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 hreal.symm
  have hu := phase (s := 0) (-l) (by rw [h2]; push_cast; ring) (unlift hN β q hE)
  rw [hx] at hu r
  have hu2 : (N : ℝ) * x ^ N = Real.exp ((N : ℝ) * x ^ N - 1) := by
    have : ((((N : ℝ) * x ^ N : ℝ)) : ℂ) = ((Real.exp ((N : ℝ) * x ^ N - 1) : ℝ) : ℂ) := by
      push_cast; simpa using hu
    exact_mod_cast this
  apply r
  have h3 : (N : ℝ) * x ^ N = 1 := by
    by_contra hne
    have := Real.add_one_lt_exp (sub_ne_zero.2 hne)
    linarith
  exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h3

/-- two solutions `u` give two solutions `z` -/
lemma two_fail {N : ℕ} (hN : 0 < N) {β : ℝ} {u v : ℂ} (huv : u ≠ v) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (hu2 : ‖u‖ < (N : ℝ) ^ 2) (hv2 : ‖v‖ < (N : ℝ) ^ 2)
    (hu : u = cexp (u - 1 - ((N * β : ℝ) : ℂ) * I)) (hv : v = cexp (v - 1 - ((N * β : ℝ) : ℂ) * I)) :
    ¬ UniqueSolution N (fun z => g N z = C N β) := by
  obtain ⟨a, ha0, ha, hEa⟩ := lift hN β hu
  obtain ⟨b, hb0, hb, hEb⟩ := lift hN β hv
  exact not_unique hN (fun h => huv (by rw [← ha, ← hb, h])) ((norm_lt_radius hN a).2 (ha ▸ hu2))
    ((norm_lt_radius hN b).2 (hb ▸ hv2)) ha0 hb0 (ha ▸ hu1) (hb ▸ hv1) hEa hEb
end OMA.P_mo_73705_c2
namespace OMA.P_mo_73705_c2
open Complex OMA.S_mo_73705_c2

lemma lit_exist {N n k j : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hk : 0 < k) (hj : j < N)
    (hT : 2 * Real.pi * ((N : ℝ) * k / n + j) < H ((N : ℝ) ^ 2)) :
    ∃ z : ℂ, ‖z‖ < radius N ∧ z ≠ 0 ∧ (N : ℂ) * z ^ N ≠ 1 ∧ Equation N n k z ∧
      2 * Real.pi * ((N : ℝ) * k / n + j) < ((N : ℂ) * z ^ N).im ∧
      ((N : ℂ) * z ^ N).im < 2 * Real.pi * ((N : ℝ) * k / n + j) + 2 := by
  have hN' : 0 < N := by omega
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNr : (0 : ℝ) < N := by linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hjr : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d2
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨r, φ, h1, hr2, h3, h4, h5, h6⟩ := outer ((N : ℝ) ^ 2) _ (by nlinarith)
    (show 0 < 2 * Real.pi * ((N : ℝ) * k / n + j) by positivity) hT
  have hr0 : 0 < r := by linarith
  have hre : ((r : ℂ) * cexp (φ * I)).re = 1 + Real.log r := by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, h5]
  have him : ((r : ℂ) * cexp (φ * I)).im = φ + 2 * Real.pi * ((N : ℝ) * k / n + j) := by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, h6]
  have hu : (r : ℂ) * cexp (φ * I) = (1 + Real.log r : ℝ) + (φ + 2 * Real.pi * ((N : ℝ) * k / n + j) : ℝ) * I := by
    rw [← hre, ← him, Complex.re_add_im]
  have hn1 : ‖(r : ℂ) * cexp (φ * I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_one]
  set l : ℂ := (((Real.log r - Real.log N) / N : ℝ) : ℂ) + (((φ + 2 * Real.pi * j) / N : ℝ) : ℂ) * I with hl
  have hlim : l.im = (φ + 2 * Real.pi * j) / N := by
    rw [hl]; simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring
  have hpow : (N : ℂ) * cexp l ^ N = r * cexp (φ * I) := by
    have : (N : ℂ) * l = Real.log r + (φ * I + j * (2 * Real.pi * I)) - Real.log N := by
      rw [hl]; push_cast; field_simp; ring
    rw [← Complex.exp_nat_mul, this, Complex.exp_sub, exp_logN hN', Complex.exp_add, Complex.exp_add,
      Complex.exp_nat_mul_two_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hr0]
    field_simp
  refine ⟨cexp l, ?_, Complex.exp_ne_zero _, ?_, ⟨l, rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [norm_lt_radius hN', hpow, hn1]; exact hr2
  · intro h; rw [hpow] at h; rw [h] at hn1; simp at hn1; linarith
  · rw [hlim]; positivity
  · rw [hlim, div_lt_iff₀ hNr]; nlinarith
  · have : cexp l ^ N = (r * cexp (φ * I)) / N := by rw [← hpow]; field_simp
    rw [this, hu, hl]; push_cast; field_simp; ring
  · rw [hpow, him]; linarith
  · rw [hpow, him]; linarith

lemma lit_two {N n k : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hk : 0 < k)
    (hT : 2 * Real.pi * ((N : ℝ) * k / n + 1) < H ((N : ℝ) ^ 2)) :
    ¬ UniqueSolution N (Equation N n k) := by
  have hpi := Real.pi_gt_three
  obtain ⟨a, a1, a2, a3, a4, -, a6⟩ := lit_exist (j := 0) hN hn hk (by omega) (by push_cast; nlinarith)
  obtain ⟨b, b1, b2, b3, b4, b5, -⟩ := lit_exist (j := 1) hN hn hk (by omega) (by push_cast; exact hT)
  refine not_unique (by omega) ?_ a1 b1 a2 b2 a3 b3 a4 b4
  rintro rfl
  push_cast at a6 b5
  nlinarith

lemma lit_last {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {z : ℂ} (hz : ‖z‖ < radius N)
    (h : Equation N n n z) : 7 ≤ N := by
  obtain ⟨l, -, h1, -, h3⟩ := h
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h4 : z ^ N = l + ((1 / N + Real.log N / N : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I := by
    have : 2 * Real.pi * I * n / n = (2 * Real.pi * I : ℂ) := by field_simp
    rw [this] at h3
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination h3
  have h5 : (z ^ N).im = l.im + 2 * Real.pi := by
    rw [h4]; simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring
  have h6 := (Complex.abs_im_le_norm (z ^ N))
  have h7 : ‖z ^ N‖ < N := by
    rw [norm_pow, ← radius_pow hN]
    exact pow_lt_pow_left₀ hz (norm_nonneg _) hN.ne'
  have h8 := (abs_le.1 h6).2
  have := Real.pi_gt_three
  have : (6 : ℝ) < N := by linarith
  exact_mod_cast this

/-- real form of a solution for `N = 7`, `n = k = 1` -/
lemma seven_real {z l : ℂ} (hz : ‖z‖ < radius 7) (h0 : cexp l = z) (h1 : 0 < l.im)
    (h3 : z ^ 7 - l - 1 / (7 : ℕ) - (Real.log (7 : ℕ) : ℂ) / (7 : ℕ) = 2 * Real.pi * I * (1 : ℕ) / (1 : ℕ)) :
    ∃ r φ : ℝ, l = (((Real.log r - Real.log 7) / 7 : ℝ) : ℂ) + ((φ / 7 : ℝ) : ℂ) * I ∧
      1 < r ∧ 0 < φ ∧ φ < Real.pi / 2 ∧ r * Real.cos φ = 1 + Real.log r ∧
      r * Real.sin φ = φ + 14 * Real.pi := by
  have hp := Real.pi_gt_d2
  have h7 : (0 : ℝ) < 7 := by norm_num
  set r := 7 * Real.exp (7 * l.re) with hr
  set φ := 7 * l.im with hφ
  have hr0 : 0 < r := by positivity
  have hlr : Real.log r = Real.log 7 + 7 * l.re := by
    rw [hr, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hu : 7 * z ^ 7 = r * cexp (φ * I) := by
    have : (7 : ℂ) * l = ((7 * l.re : ℝ) : ℂ) + φ * I := by
      rw [hφ]; conv_lhs => rw [← Complex.re_add_im l]
      push_cast; ring
    have h9 : cexp l ^ 7 = cexp (7 * l) := by rw [← Complex.exp_nat_mul]; norm_num
    rw [← h0, h9, this, Complex.exp_add, hr]
    push_cast; ring
  have hn1 : ‖(r : ℂ) * cexp (φ * I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_one]
  have hr49 : r < 49 := by
    have := (norm_lt_radius (N := 7) (by norm_num) z).1 hz
    push_cast at this
    rw [hu, hn1] at this; linarith
  have h4 : 7 * z ^ 7 = ((7 * l.re + 1 + Real.log 7 : ℝ) : ℂ) + ((7 * l.im + 14 * Real.pi : ℝ) : ℂ) * I := by
    push_cast at h3 ⊢
    have h5 := Complex.re_add_im l
    linear_combination 7 * h3 - 7 * h5
  rw [hu] at h4
  have e1 : r * Real.cos φ = 1 + Real.log r := by
    have := congrArg Complex.re h4
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re] at this
    rw [this, hlr]; ring
  have e2 : r * Real.sin φ = φ + 14 * Real.pi := by
    have := congrArg Complex.im h4
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
    simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im] at this
    rw [this]; ring
  have p0 : 0 < φ := by positivity
  have hs := Real.sin_le_one φ
  have p1 : φ + 14 * Real.pi ≤ r := by nlinarith
  have p2 : φ < 2 * Real.pi := by linarith
  have p3 : 0 < Real.sin φ := by
    by_contra hh; push Not at hh; nlinarith
  have p4 : φ < Real.pi := by
    by_contra hh; push Not at hh
    have : Real.sin φ ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ φ - Real.pi by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    linarith
  have p5 : 0 < Real.log r := Real.log_pos (by linarith)
  have p6 : φ < Real.pi / 2 := by
    by_contra hh; push Not at hh
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hh (by linarith)
    nlinarith
  refine ⟨r, φ, ?_, by linarith, p0, p6, e1, e2⟩
  rw [hlr, hφ]
  conv_lhs => rw [← Complex.re_add_im l]
  congr 2
  · ring_nf
  · ring_nf

lemma seven_mono {r s φ ψ : ℝ} (hr : 1 < r) (hs : 1 < s) (h0 : 0 < φ) (h1 : ψ < Real.pi / 2) (h : φ < ψ)
    (a1 : r * Real.cos φ = 1 + Real.log r) (a2 : r * Real.sin φ = φ + 14 * Real.pi)
    (b1 : s * Real.cos ψ = 1 + Real.log s) (b2 : s * Real.sin ψ = ψ + 14 * Real.pi) : False := by
  have hp := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have c1 : Real.cos ψ < Real.cos φ := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two h0.le h1.le h
  have c0 : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have s0 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hr40 : 40 < r := by nlinarith [Real.sin_le_one φ]
  have hs40 : 40 < s := by nlinarith [Real.sin_le_one ψ]
  have hls : 0 < Real.log s := Real.log_pos hs
  have hlr : 0 < Real.log r := Real.log_pos hr
  have hrs : s < r := by
    by_contra hh; push Not at hh
    have hm : (ψ - φ) * Real.cos ψ ≤ Real.sin ψ - Real.sin φ := by
      obtain ⟨c, hc, hc2⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos h
        Real.continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x)
      have : Real.cos ψ ≤ Real.cos c := (Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith [hc.1]) h1.le hc.2).le
      rw [hc2, le_div_iff₀ (by linarith)] at this
      linarith
    have : s * Real.sin φ - (φ + 14 * Real.pi) ≥ 0 := by nlinarith
    have h5 : s * ((ψ - φ) * Real.cos ψ) ≤ s * (Real.sin ψ - Real.sin φ) :=
      mul_le_mul_of_nonneg_left hm (by linarith)
    have h6 : s * ((ψ - φ) * Real.cos ψ) = (ψ - φ) * (1 + Real.log s) := by rw [← b1]; ring
    nlinarith
  have hlog : Real.log r - Real.log s ≤ (r - s) / s := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show 0 < r / s by positivity)
    have e : (r - s) / s = r / s - 1 := by field_simp
    linarith
  have h7 : (r - s) / s < (r - s) * Real.cos ψ := by
    rw [div_lt_iff₀ (by linarith)]
    have : (r - s) * Real.cos ψ * s = (r - s) * (s * Real.cos ψ) := by ring
    rw [this, b1]; nlinarith
  nlinarith

lemma lit_seven : UniqueSolution 7 (Equation 7 1 1) := by
  have hp := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  obtain ⟨a, a1, a2, a3, a4, -, -⟩ := lit_exist (N := 7) (n := 1) (k := 1) (j := 0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by
      have := H_sq 7 (by norm_num)
      push_cast at this ⊢; nlinarith)
  refine is_unique (by norm_num) a1 a2 a3 a4 ?_
  rintro z hz - ⟨l, h0, h1, -, h3⟩
  obtain ⟨m, k0, k1, -, k3⟩ := a4
  obtain ⟨r, φ, e, r1, f0, f1, r2, r3⟩ := seven_real hz h0 h1 h3
  obtain ⟨s, ψ, e', s1, g0, g1, s2, s3⟩ := seven_real a1 k0 k1 k3
  have hφ : φ = ψ := by
    rcases lt_trichotomy φ ψ with h | h | h
    · exact (seven_mono r1 s1 f0 g1 h r2 r3 s2 s3).elim
    · exact h
    · exact (seven_mono s1 r1 g0 f1 h s2 s3 r2 r3).elim
  have hrs : r = s := by
    rw [hφ] at r3
    have : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi g0 (by linarith)
    exact mul_right_cancel₀ this.ne' (r3.trans s3.symm)
  rw [← h0, ← k0, e, e', hφ, hrs]

lemma part1 (N n : ℕ) (hN : 0 < N) (hn : 0 < n) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n → UniqueSolution N (Equation N n k)) ↔ N = 7 ∧ n = 1 := by
  constructor
  · intro h
    have hp := Real.pi_gt_d2
    have hp2 := Real.pi_lt_d2
    have h7 : 7 ≤ N := by
      obtain ⟨δ, hδ, h'⟩ := h n hn le_rfl
      obtain ⟨z, ⟨hz, hE⟩, -⟩ := h' (δ / 2) (by linarith) (by linarith)
      exact lit_last hN hn (mem_U hN (by linarith) hz).1 hE
    have h7r : (7 : ℝ) ≤ N := by exact_mod_cast h7
    have hH := H_sq N (by omega)
    have hn1 : n = 1 := by
      by_contra hne
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      refine lit_two (by omega) hn one_pos ?_ (h 1 le_rfl hn)
      have : (N : ℝ) * (1 : ℕ) / n ≤ N / 2 := by
        push_cast; rw [mul_one]
        exact div_le_div_of_nonneg_left (by linarith) (by norm_num) h2
      nlinarith
    subst hn1
    refine ⟨?_, rfl⟩
    by_contra hne
    have h8 : (8 : ℝ) ≤ N := by exact_mod_cast (show 8 ≤ N by omega)
    refine lit_two (by omega) one_pos one_pos ?_ (h 1 le_rfl le_rfl)
    push_cast
    nlinarith
  · rintro ⟨rfl, rfl⟩ k h1 h2
    obtain rfl : k = 1 := by omega
    exact lit_seven
end OMA.P_mo_73705_c2
namespace OMA.P_mo_73705_c2
open Complex OMA.S_mo_73705_c2

lemma inner_lt {u : ℂ} {t : ℝ} (h1 : ‖u‖ ≤ 1) (h : u = cexp (u - 1 - t * I)) (ht : cexp (t * I) ≠ 1) :
    ‖u‖ < 1 ∧ u ≠ 1 := by
  have hu : u ≠ 1 := by
    rintro rfl
    apply ht
    rw [sub_self, zero_sub, Complex.exp_neg] at h
    exact inv_eq_one.1 h.symm
  exact ⟨lt_of_le_of_ne h1 (fun h2 => hu (eq_exp_one t h h2.ge h1)), hu⟩

lemma ne_one_of_norm {u : ℂ} (h : 1 < ‖u‖) : u ≠ 1 := by rintro rfl; simp at h

lemma exp_ne_one {t : ℝ} (h0 : 0 < t) (h1 : t < 2 * Real.pi) : cexp (t * I) ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h
  have h2 : t = m * (2 * Real.pi) := by
    have : (t : ℂ) = ((m * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero; rw [hm]; push_cast; ring
    exact_mod_cast this
  have hp := Real.pi_pos
  have h3 : (0 : ℝ) < m := by
    by_contra hh; push Not at hh; nlinarith
  have h4 : (m : ℝ) < 1 := by
    by_contra hh; push Not at hh; nlinarith
  have h5 : 0 < m := by exact_mod_cast h3
  have h6 : m < 1 := by exact_mod_cast h4
  omega

/-- For `N ≥ 3` uniqueness fails for every phase. -/
lemma fail_three {N : ℕ} (hN : 3 ≤ N) (β : ℝ) : ¬ UniqueSolution N (fun z => g N z = C N β) := by
  have hp := Real.pi_pos
  have hp2 := Real.pi_lt_d2
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hH := H_sq N (by omega)
  obtain ⟨m, ⟨hm1, hm2⟩, -⟩ := existsUnique_sub_zsmul_mem_Ioc (show 0 < 2 * Real.pi by linarith) ((N : ℝ) * β) 0
  simp only [zsmul_eq_mul, zero_add] at hm1 hm2
  set t := (N : ℝ) * β - m * (2 * Real.pi) with ht
  have e : (N : ℝ) * β = t + 2 * Real.pi * m := by rw [ht]; ring
  obtain ⟨u, u1, u2, u3, u4⟩ := outerC ((N : ℝ) ^ 2) t (by nlinarith) hm1 (by nlinarith)
  rcases hm2.lt_or_eq with hlt | heq
  · obtain ⟨v, v1, v2⟩ := inner t
    obtain ⟨v3, v4⟩ := inner_lt v1 v2 (exp_ne_one hm1 hlt)
    exact two_fail (by omega) (fun h => by rw [h] at u1; linarith) (ne_one_of_norm u1) v4 u2
      (by nlinarith) (phase m e u4) (phase m e v2)
  · have hv := conj_sol u4
    have hn : ‖(starRingEnd ℂ) u‖ = ‖u‖ := by simp
    exact two_fail (by omega) (fun h => by
        have := congrArg Complex.im h
        simp at this; linarith) (ne_one_of_norm u1)
      (ne_one_of_norm (by rw [hn]; exact u1)) u2 (by rw [hn]; exact u2) (phase m e u4)
      (phase (m + 2) (by rw [e, heq]; push_cast; ring) hv)

lemma fail_last {N n : ℕ} (hN : 0 < N) (hn : 0 < n) : ¬ UniqueSolution N (EquationMod N n n) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show EquationMod N n n = fun z => g N z = C N (2 * Real.pi * n / n) from
    funext fun z => propext (mod_iff N n n z)]
  exact conj_fail hN 2 N (by field_simp; push_cast; ring) (by field_simp; push_cast; ring)

lemma fail_two {n : ℕ} (hn : 2 ≤ n) : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ ¬ UniqueSolution 2 (EquationMod 2 n k) := by
  have hp := Real.pi_pos
  rcases Nat.even_or_odd' n with ⟨c, hc | hc⟩
  · refine ⟨c, by omega, by omega, ?_⟩
    rw [show EquationMod 2 n c = fun z => g 2 z = C 2 (2 * Real.pi * c / n) from
      funext fun z => propext (mod_iff 2 n c z)]
    have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
    exact conj_fail (by norm_num) 1 1 (by rw [hc]; push_cast; field_simp)
      (by rw [hc]; push_cast; field_simp)
  · refine ⟨c + 1, by omega, by omega, ?_⟩
    rw [show EquationMod 2 n (c + 1) = fun z => g 2 z = C 2 (2 * Real.pi * ((c + 1 : ℕ) : ℝ) / n) from
      funext fun z => propext (mod_iff 2 n (c + 1) z)]
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have hnc : (n : ℝ) = 2 * c + 1 := by rw [hc]; push_cast; ring
    have t0 : 0 < 2 * Real.pi / n := by positivity
    have t1 : 2 * Real.pi / n ≤ 2 * Real.pi / 3 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) h3
    have e : ((2 : ℕ) : ℝ) * (2 * Real.pi * ((c + 1 : ℕ) : ℝ) / n) = 2 * Real.pi / n + 2 * Real.pi * (1 : ℤ) := by
      have : (n : ℝ) ≠ 0 := by linarith
      field_simp; push_cast; rw [hnc]; ring
    obtain ⟨u, u1, u2, u3, u4⟩ := outerC 4 (2 * Real.pi / n) (by norm_num) t0 (t1.trans_lt H_four)
    obtain ⟨v, v1, v2⟩ := inner (2 * Real.pi / n)
    obtain ⟨v3, v4⟩ := inner_lt v1 v2 (exp_ne_one t0 (by linarith))
    exact two_fail (by norm_num) (fun h => by rw [h] at u1; linarith) (ne_one_of_norm u1) v4
      (by push_cast; linarith) (by push_cast; linarith) (phase 1 e u4) (phase 1 e v2)

lemma radius_one : radius 1 = 1 := by simp [radius]

lemma good_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : UniqueSolution 1 (EquationMod 1 n k) := by
  rw [show EquationMod 1 n k = fun z => g 1 z = C 1 (2 * Real.pi * k / n) from
    funext fun z => propext (mod_iff 1 n k z)]
  have hp := Real.pi_pos
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hnr : (k : ℝ) < n := by exact_mod_cast hkn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨v, v1, v2⟩ := inner (((1 : ℕ) : ℝ) * (2 * Real.pi * k / n))
  obtain ⟨v3, v4⟩ := inner_lt v1 v2 (exp_ne_one (by positivity) (by
    push_cast; rw [one_mul, div_lt_iff₀ hn0]; nlinarith))
  obtain ⟨a, ha0, ha, hEa⟩ := lift one_pos _ v2
  refine is_unique one_pos ((norm_lt_radius one_pos a).2 (by rw [ha]; simpa using v3)) ha0 (ha ▸ v4) hEa ?_
  intro z hz hz0 hE
  exact g_inj one_pos hz0 ha0 (by simpa using (norm_lt_radius one_pos z).1 hz) (ha ▸ v3) (hE.trans hEa.symm)

lemma part2 (N n : ℕ) (hN : 0 < N) (hn : 0 < n) :
    ¬ UniqueSolution N (EquationMod N n n) ∧
      ((∀ k : ℕ, 1 ≤ k → k < n → UniqueSolution N (EquationMod N n k)) ↔ N = 1 ∨ n = 1) := by
  refine ⟨fail_last hN hn, ?_, ?_⟩
  · intro h
    by_contra hne
    push Not at hne
    rcases (show N = 2 ∨ 3 ≤ N by omega) with rfl | h3
    · obtain ⟨k, k1, k2, k3⟩ := fail_two (n := n) (by omega)
      exact k3 (h k k1 k2)
    · have := h 1 le_rfl (by omega)
      rw [show EquationMod N n 1 = fun z => g N z = C N (2 * Real.pi * ((1 : ℕ) : ℝ) / n) from
        funext fun z => propext (mod_iff N n 1 z)] at this
      exact fail_three h3 _ this
  · rintro (rfl | rfl) k h1 h2
    · exact good_one h1 h2
    · omega

lemma part4 (N : ℕ) (hN : 0 < N) (ρ : ℝ) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → Set.InjOn (g N) (U N ρ ε)) ↔ ρ ≤ 1 / radius N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hr := radius_pos hN
  have hone : (N : ℝ) * (1 / radius N) ^ N = 1 := by
    rw [div_pow, radius_pow hN, one_pow]; field_simp
  constructor
  · rintro ⟨δ, hδ, h⟩
    by_contra hlt
    push Not at hlt
    have hρ : 0 < ρ := lt_trans (by positivity) hlt
    have hR : 1 < N * ρ ^ N := by
      rw [← hone]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (by positivity) hN.ne') hNr
    have hH := H_pos _ hR
    set T := min (H (N * ρ ^ N) / 2) 1 with hT
    have T0 : 0 < T := by positivity
    have T1 : T < H (N * ρ ^ N) := (min_le_left _ _).trans_lt (by linarith)
    have T2 : T ≤ 1 := min_le_right _ _
    have e : (N : ℝ) * (T / N) = T := by field_simp
    obtain ⟨u, u1, u2, u3, u4⟩ := outerC _ T hR.le T0 T1
    obtain ⟨v, v1, v2⟩ := inner T
    obtain ⟨v3, v4⟩ := inner_lt v1 v2 (exp_ne_one T0 (by linarith [Real.pi_gt_three]))
    obtain ⟨a, ha0, ha, hEa⟩ := lift hN (T / N) (by rw [e]; exact u4)
    obtain ⟨b, hb0, hb, hEb⟩ := lift hN (T / N) (by rw [e]; exact v2)
    obtain ⟨d1, hd1, h1⟩ := mem_small hN ((norm_lt hN hρ.le a).2 (ha ▸ u2)) ha0 (ha ▸ ne_one_of_norm u1)
    obtain ⟨d2, hd2, h2⟩ := mem_small hN ((norm_lt hN hρ.le b).2 (hb ▸ v3.trans hR)) hb0 (hb ▸ v4)
    have hm : 0 < min (δ / 2) (min d1 d2) := by positivity
    have hab := h _ hm ((min_le_left _ _).trans_lt (by linarith))
      (h1 _ ((min_le_right _ _).trans (min_le_left _ _)))
      (h2 _ ((min_le_right _ _).trans (min_le_right _ _))) (hEa.trans hEb.symm)
    rw [hab, hb] at ha
    rw [ha] at v3; linarith
  · intro h
    refine ⟨1, one_pos, fun ε h0 _ a ha b hb hab => ?_⟩
    obtain ⟨a1, a2, -⟩ := mem_U hN h0 ha
    obtain ⟨b1, b2, -⟩ := mem_U hN h0 hb
    have key : ∀ x : ℂ, ‖x‖ < ρ → ‖(N : ℂ) * x ^ N‖ < 1 := by
      intro x hx
      rw [← hone]; exact (norm_lt hN (by positivity) x).1 (hx.trans_le h)
    exact g_inj hN a2 b2 (key a a1) (key b b1) hab

lemma part3 (N : ℕ) (hN : 0 < N) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → Set.InjOn (g N) (U N (radius N) ε)) ↔ N = 1 := by
  rw [part4 N hN]
  have hr := radius_pos hN
  constructor
  · intro h
    rw [le_div_iff₀ hr] at h
    have h1 : radius N ≤ 1 := by nlinarith
    have h2 := pow_le_one₀ (n := N) hr.le h1
    rw [radius_pow hN] at h2
    have : N ≤ 1 := by exact_mod_cast h2
    omega
  · rintro rfl
    simp [radius_one]
end OMA.P_mo_73705_c2

theorem OMA.solution : type_of% @OMA.S_mo_73705_c2.main :=
  ⟨OMA.P_mo_73705_c2.part1, OMA.P_mo_73705_c2.part2, OMA.P_mo_73705_c2.part3,
    OMA.P_mo_73705_c2.part4⟩
