import OMAStatements.S_mo_391045_c2

open Real MeasureTheory Filter Topology Set intervalIntegral
open OMA.S_mo_391045_c2

namespace OMA.P_mo_391045_c2

lemma hzero {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hh : PosHomogeneous p h) : h 0 = 0 := by
  have h1 := hh 2 0 (by norm_num)
  have h2 : (1:ℝ) < 2 ^ p := Real.one_lt_rpow (by norm_num) (by linarith)
  rw [mul_zero] at h1
  have : ((2:ℝ) ^ p - 1) * h 0 = 0 := by linarith
  rcases mul_eq_zero.mp this with h3 | h3
  · linarith
  · exact h3

lemma hpos {p : ℝ} {h : ℝ → ℝ} (hh : PosHomogeneous p h) {x : ℝ} (hx : 0 < x) :
    h x = h 1 * x ^ p := by
  have := hh x 1 hx
  rw [mul_one] at this
  linarith

lemma hneg {p : ℝ} {h : ℝ → ℝ} (hh : PosHomogeneous p h) {x : ℝ} (hx : x < 0) :
    h x = h (-1) * (-x) ^ p := by
  have := hh (-x) (-1) (by linarith)
  rw [neg_mul_neg, mul_one] at this
  linarith

lemma hall {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hh : PosHomogeneous p h) (x : ℝ) :
    h x = h 1 * (max x 0) ^ p + h (-1) * (max (-x) 0) ^ p := by
  have h0 : (0:ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [hneg hh hx, max_eq_right hx.le, max_eq_left (by linarith), h0]; ring
  · subst hx; simp [h0, hzero hp hh]
  · rw [hpos hh hx, max_eq_left hx.le, max_eq_right (by linarith), h0]; ring

lemma pow_lip {p : ℝ} (hp : 1 ≤ p) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 2) (hy : y ∈ Icc (0:ℝ) 2) :
    |x ^ p - y ^ p| ≤ (p * 2 ^ (p - 1)) * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Icc (0:ℝ) 2)
    (f := fun x => x ^ p) (f' := fun x => p * x ^ (p - 1)) (C := p * 2 ^ (p - 1))
    (fun x _ => (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt)
    (fun x hx => by
      have h1 : 0 ≤ x ^ (p - 1) := Real.rpow_nonneg hx.1 _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := Real.rpow_le_rpow hx.1 hx.2 (by linarith : 0 ≤ p - 1)
      gcongr) (convex_Icc _ _) hy hx
  simpa [Real.norm_eq_abs] using this

lemma h_lip {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hh : PosHomogeneous p h) :
    ∃ C : NNReal, LipschitzOnWith C h (Icc (-2) 2) := by
  have hK : 0 ≤ p * (2:ℝ) ^ (p - 1) := by positivity
  refine ⟨((|h 1| + |h (-1)|) * (p * 2 ^ (p - 1))).toNNReal, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  rw [hall hp hh x, hall hp hh y]
  have e1 := pow_lip hp (x := max x 0) (y := max y 0) ⟨le_max_right _ _, max_le hx.2 (by norm_num)⟩
    ⟨le_max_right _ _, max_le hy.2 (by norm_num)⟩
  have e2 := pow_lip hp (x := max (-x) 0) (y := max (-y) 0)
    ⟨le_max_right _ _, max_le (by linarith [hx.1]) (by norm_num)⟩
    ⟨le_max_right _ _, max_le (by linarith [hy.1]) (by norm_num)⟩
  have e3 := abs_max_sub_max_le_abs x y 0
  have e4 := abs_max_sub_max_le_abs (-x) (-y) 0
  have e5 : |(-x) - (-y)| = |x - y| := by rw [← abs_neg]; congr 1; ring
  rw [e5] at e4
  have e6 := e1.trans (mul_le_mul_of_nonneg_left e3 hK)
  have e7 := e2.trans (mul_le_mul_of_nonneg_left e4 hK)
  calc _ = |h 1 * ((max x 0) ^ p - (max y 0) ^ p) + h (-1) * ((max (-x) 0) ^ p - (max (-y) 0) ^ p)| := by
        congr 1; ring
    _ ≤ |h 1| * |(max x 0) ^ p - (max y 0) ^ p| + |h (-1)| * |(max (-x) 0) ^ p - (max (-y) 0) ^ p| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |h 1| * (p * 2 ^ (p - 1) * |x - y|) + |h (-1)| * (p * 2 ^ (p - 1) * |x - y|) := by gcongr
    _ = _ := by ring

lemma h_der_pos {p : ℝ} {h : ℝ → ℝ} (hh : PosHomogeneous p h) {x : ℝ} (hx : 0 < x) :
    HasDerivAt h (h 1 * (p * x ^ (p - 1))) x := by
  refine ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (h 1)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy using hpos hh hy

lemma h_der_neg {p : ℝ} {h : ℝ → ℝ} (hh : PosHomogeneous p h) {x : ℝ} (hx : x < 0) :
    HasDerivAt h (h (-1) * (-(p * (-x) ^ (p - 1)))) x := by
  have h1 : HasDerivAt (fun y : ℝ => (-y) ^ p) (-(p * (-x) ^ (p - 1))) x := by
    have := (Real.hasDerivAt_rpow_const (x := -x) (p := p) (Or.inl (by linarith))).comp x
      (hasDerivAt_neg x)
    simpa [Function.comp_def] using this
  refine (h1.const_mul (h (-1))).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hx] with y hy using hneg hh hy

lemma h_diff {p : ℝ} {h : ℝ → ℝ} (hh : PosHomogeneous p h) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt h (deriv h x) x := by
  rcases lt_or_gt_of_ne hx with h1 | h1
  · exact (h_der_neg hh h1).differentiableAt.hasDerivAt
  · exact (h_der_pos hh h1).differentiableAt.hasDerivAt

lemma g_cont {p : ℝ} {h : ℝ → ℝ} (hh : PosHomogeneous p h) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (deriv h) x := by
  rcases lt_or_gt_of_ne hx with h1 | h1
  · have : ContinuousAt (fun x : ℝ => h (-1) * (-(p * (-x) ^ (p - 1)))) x := by
      have : ContinuousAt (fun x : ℝ => (-x) ^ (p - 1)) x :=
        continuousAt_neg.rpow_const (Or.inl (by linarith))
      fun_prop
    refine this.congr ?_
    filter_upwards [gt_mem_nhds h1] with y hy using (h_der_neg hh hy).deriv.symm
  · have : ContinuousAt (fun x : ℝ => h 1 * (p * x ^ (p - 1))) x := by
      have : ContinuousAt (fun x : ℝ => x ^ (p - 1)) x :=
        continuousAt_id.rpow_const (Or.inl h1.ne')
      fun_prop
    refine this.congr ?_
    filter_upwards [lt_mem_nhds h1] with y hy using (h_der_pos hh hy).deriv.symm

lemma euler {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hh : PosHomogeneous p h) (x : ℝ) :
    x * deriv h x = p * h x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [(h_der_neg hh hx).deriv, hneg hh hx]
    have : (-x) ^ p = (-x) ^ (p - 1) * (-x) := by
      rw [← Real.rpow_add_one (by linarith)]; congr 1; ring
    rw [this]; ring
  · subst hx; simp [hzero hp hh]
  · rw [(h_der_pos hh hx).deriv, hpos hh hx]
    have : x ^ p = x ^ (p - 1) * x := by
      rw [← Real.rpow_add_one hx.ne']; congr 1; ring
    rw [this]; ring

lemma cos_ne (θ : ℝ) : ∀ᵐ t : ℝ, cos (t - θ) ≠ 0 := by
  have : (range fun k : ℤ => (2 * (k:ℝ) + 1) * π / 2 + θ).Countable := countable_range _
  filter_upwards [this.ae_notMem volume] with t ht h0
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h0
  exact ht ⟨k, by simp only; linarith⟩

lemma g_bdd {C : NNReal} {h : ℝ → ℝ} (hC : LipschitzOnWith C h (Icc (-2) 2)) (t : ℝ) :
    |deriv h (cos t)| ≤ C := by
  have := norm_deriv_le_of_lipschitzOn (x₀ := cos t)
    (Icc_mem_nhds (by linarith [neg_one_le_cos t]) (by linarith [cos_le_one t])) hC
  simpa using this

lemma f_lip {C : NNReal} {h : ℝ → ℝ} (hC : LipschitzOnWith C h (Icc (-2) 2)) (s t : ℝ) :
    |h (cos s) - h (cos t)| ≤ C * |s - t| := by
  have h1 := hC.dist_le_mul (cos s) ⟨by linarith [neg_one_le_cos s], by linarith [cos_le_one s]⟩
    (cos t) ⟨by linarith [neg_one_le_cos t], by linarith [cos_le_one t]⟩
  have h2 := Real.lipschitzWith_cos.dist_le_mul s t
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1 h2
  exact h1.trans (by gcongr)

/-- the correlation as a function of the angle -/
noncomputable def K (h : ℝ → ℝ) (θ : ℝ) : ℝ := ∫ t in (0:ℝ)..(2 * π), h (cos t) * h (cos (t - θ))

lemma shift {F : ℝ → ℝ} (hF : ∀ t, F (t + 2 * π) = F t) (θ : ℝ) :
    ∫ t in (0:ℝ)..(2 * π), F (t - θ) = ∫ t in (0:ℝ)..(2 * π), F t := by
  rw [intervalIntegral.integral_comp_sub_right F θ]
  have := Function.Periodic.intervalIntegral_add_eq (f := F) (T := 2 * π) hF (0 - θ) 0
  rw [show 2 * π - θ = 0 - θ + 2 * π by ring, this, zero_add]

lemma K_even (h : ℝ → ℝ) (θ : ℝ) : K h (-θ) = K h θ := by
  unfold K
  rw [← shift (F := fun t => h (cos t) * h (cos (t - -θ))) (fun t => ?_) θ]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    try beta_reduce
    rw [show t - θ - -θ = t by ring, mul_comm]
  · try beta_reduce
    rw [cos_add_two_pi, show t + 2 * π - -θ = t - -θ + 2 * π by ring, cos_add_two_pi]

lemma K_der {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hc : Continuous h) (hh : PosHomogeneous p h) (θ : ℝ) :
    HasDerivAt (K h) (∫ t in (0:ℝ)..(2 * π), h (cos t) * (deriv h (cos (t - θ)) * sin (t - θ))) θ := by
  obtain ⟨C, hC⟩ := h_lip hp hh
  have hm : Measurable (deriv h) := measurable_deriv h
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := volume)
    (F := fun θ t => h (cos t) * h (cos (t - θ))) (s := univ)
    (bound := fun t => |h (cos t)| * C) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (by fun_prop : Continuous _).aestronglyMeasurable
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by fun_prop : Measurable _).aestronglyMeasurable
  · refine Eventually.of_forall fun t _ => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Real.coe_nnabs,
      abs_of_nonneg (by positivity : 0 ≤ |h (cos t)| * (C:ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := f_lip hC (t - x) (t - y)
    rwa [show t - x - (t - y) = -(x - y) by ring, abs_neg] at this
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · filter_upwards [cos_ne θ] with t ht _
    have h1 : HasDerivAt (fun θ => cos (t - θ)) (sin (t - θ)) θ := by
      have := ((hasDerivAt_id θ).const_sub t).cos
      simpa using this
    exact ((h_diff hh ht).comp θ h1).const_mul _

lemma int_bdd {C : ℝ} {F : ℝ → ℝ} (hF : Measurable F) (hb : ∀ t, |F t| ≤ C) (a b : ℝ) :
    IntervalIntegrable F volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun hF.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => (hb t).trans (le_abs_self C)

lemma K_der' {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hc : Continuous h) (hh : PosHomogeneous p h) (θ : ℝ) :
    HasDerivAt (K h) (-(sin θ * K (deriv h) θ) / (2 * p)) θ := by
  obtain ⟨C, hC⟩ := h_lip hp hh
  have hm : Measurable (deriv h) := measurable_deriv h
  have hb := g_bdd hC
  have hp0 : p ≠ 0 := by linarith
  have d1 := K_der hp hc hh θ
  have d2 : HasDerivAt (K h) (-∫ t in (0:ℝ)..(2 * π), h (cos (t - θ)) * (deriv h (cos t) * sin t)) θ := by
    have h1 := (K_der hp hc hh (-θ)).comp θ (hasDerivAt_neg θ)
    have h2 : (K h ∘ fun x => -x) = K h := funext (K_even h)
    have h3 : (K h ∘ Neg.neg) = K h := funext (K_even h)
    rw [← shift (F := fun t => h (cos t) * (deriv h (cos (t - -θ)) * sin (t - -θ))) (fun t => ?_) θ] at h1
    · simp only [h3, mul_neg, mul_one, sub_neg_eq_add, sub_add_cancel] at h1
      exact h1
    · try beta_reduce
      rw [cos_add_two_pi, show t + 2 * π - -θ = t - -θ + 2 * π by ring, cos_add_two_pi,
        sin_add_two_pi]
  have e := d1.unique d2
  set A := ∫ t in (0:ℝ)..(2 * π), h (cos t) * (deriv h (cos (t - θ)) * sin (t - θ)) with hA
  have i1 : p * A = ∫ t in (0:ℝ)..(2 * π),
      cos t * sin (t - θ) * (deriv h (cos t) * deriv h (cos (t - θ))) := by
    rw [hA, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have := euler hp hh (cos t)
    try beta_reduce
    linear_combination (-(deriv h (cos (t - θ)) * sin (t - θ))) * this
  have i2 : p * A = -∫ t in (0:ℝ)..(2 * π),
      sin t * cos (t - θ) * (deriv h (cos t) * deriv h (cos (t - θ))) := by
    rw [e, mul_neg, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have := euler hp hh (cos (t - θ))
    try beta_reduce
    linear_combination (-(deriv h (cos t) * sin t)) * this
  have bd : ∀ a b t : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      |a * b * (deriv h (cos t) * deriv h (cos (t - θ)))| ≤ C * C := by
    intro a b t ha hb'
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := hb t
    have h2 := hb (t - θ)
    calc _ ≤ 1 * 1 * ((C:ℝ) * C) := by gcongr
      _ = _ := by ring
  have i3 : 2 * p * A = -(sin θ * K (deriv h) θ) := by
    have : 2 * p * A = p * A + p * A := by ring
    rw [this]
    nth_rewrite 1 [i1]
    rw [i2, ← sub_eq_add_neg, ← intervalIntegral.integral_sub]
    · unfold K
      rw [← neg_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have : sin θ = sin t * cos (t - θ) - cos t * sin (t - θ) := by
        rw [← sin_sub]; congr 1; ring
      try beta_reduce
      rw [this]; ring
    · exact int_bdd (C := C * C) (by fun_prop) (fun t => bd _ _ t (abs_cos_le_one _) (abs_sin_le_one _)) _ _
    · exact int_bdd (C := C * C) (by fun_prop) (fun t => bd _ _ t (abs_sin_le_one _) (abs_cos_le_one _)) _ _
  convert d1 using 1
  rw [← i3]; field_simp

lemma Kg_cont {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hh : PosHomogeneous p h) :
    Continuous (K (deriv h)) := by
  obtain ⟨C, hC⟩ := h_lip hp hh
  have hm : Measurable (deriv h) := measurable_deriv h
  have hb := g_bdd hC
  refine continuous_iff_continuousAt.mpr fun θ => ?_
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => (C:ℝ) * C) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => (by fun_prop : Measurable _).aestronglyMeasurable
  · refine Eventually.of_forall fun x => Eventually.of_forall fun t _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hb t
    have h2 := hb (t - x)
    gcongr
  · exact intervalIntegrable_const
  · filter_upwards [cos_ne θ] with t ht _
    refine continuousAt_const.mul ?_
    exact ContinuousAt.comp (f := fun x => cos (t - x)) (g := deriv h) (g_cont hh ht) (by fun_prop)

lemma G_eq (h : ℝ → ℝ) (u : ℝ) : G h u = K h (arccos u) := rfl

lemma G_int {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hc : Continuous h) (hh : PosHomogeneous p h)
    {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) : HasDerivAt (G h) (G (deriv h) u / (2 * p)) u := by
  have h1 := (K_der' hp hc hh (arccos u)).comp u
    (Real.hasDerivAt_arccos (by linarith [hu.1]) (by linarith [hu.2]))
  have h2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have h3 : √(1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have hp0 : p ≠ 0 := by linarith
  refine (h1 : HasDerivAt (G h) _ u).congr_deriv ?_
  rw [Real.sin_arccos, G_eq]
  field_simp

lemma G_main {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hc : Continuous h) (hh : PosHomogeneous p h)
    {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    HasDerivWithinAt (G h) (G (deriv h) u / (2 * p)) (Icc (-1) 1) u := by
  have cG : Continuous (G h) := by
    have : Continuous (K h) := continuous_iff_continuousAt.mpr fun θ => (K_der hp hc hh θ).continuousAt
    exact this.comp Real.continuous_arccos
  have cg : Continuous fun u => G (deriv h) u / (2 * p) :=
    ((Kg_cont hp hh).comp Real.continuous_arccos).div_const _
  have dO : DifferentiableOn ℝ (G h) (Ioo (-1) 1) := fun x hx =>
    (G_int hp hc hh hx).differentiableAt.differentiableWithinAt
  rcases eq_or_lt_of_le hu.1 with h1 | h1
  · subst h1
    have hs : Ioo (-1:ℝ) 1 ∈ 𝓝[>] (-1:ℝ) := Ioo_mem_nhdsGT (by norm_num)
    refine (hasDerivWithinAt_Ici_of_tendsto_deriv dO cG.continuousWithinAt hs ?_).mono Icc_subset_Ici_self
    refine Tendsto.congr' ?_ (cg.continuousAt (x := -1)).continuousWithinAt.tendsto
    filter_upwards [hs] with x hx using (G_int hp hc hh hx).deriv.symm
  rcases eq_or_lt_of_le hu.2 with h2 | h2
  · subst h2
    have hs : Ioo (-1:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT (by norm_num)
    refine (hasDerivWithinAt_Iic_of_tendsto_deriv dO cG.continuousWithinAt hs ?_).mono Icc_subset_Iic_self
    refine Tendsto.congr' ?_ (cg.continuousAt (x := 1)).continuousWithinAt.tendsto
    filter_upwards [hs] with x hx using (G_int hp hc hh hx).deriv.symm
  · exact (G_int hp hc hh ⟨h1, h2⟩).hasDerivWithinAt

lemma G_dw {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hc : Continuous h) (hh : PosHomogeneous p h)
    {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    derivWithin (G h) (Icc (-1) 1) u = G (deriv h) u / (2 * p) :=
  (G_main hp hc hh hu).derivWithin (uniqueDiffOn_Icc (by norm_num) u hu)

lemma ph_abs {p : ℝ} (c : ℝ) : PosHomogeneous p (fun x => c * |x| ^ p) := by
  intro a x ha
  try beta_reduce
  rw [abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg _)]; ring

lemma c_abs {p : ℝ} (hp : 1 ≤ p) (c : ℝ) : Continuous (fun x : ℝ => c * |x| ^ p) :=
  continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by linarith))

/-- `D = ∫ h'(cos t)^2 dt` for `h = |x|^p` -/
lemma D_pos {p : ℝ} (hp : 1 ≤ p) :
    0 < ∫ t in (0:ℝ)..(2 * π), deriv (fun x : ℝ => |x| ^ p) (cos t) ^ 2 := by
  have hh : PosHomogeneous p (fun x : ℝ => |x| ^ p) := by simpa using ph_abs (p := p) 1
  obtain ⟨C, hC⟩ := h_lip hp hh
  have hm : Measurable (deriv (fun x : ℝ => |x| ^ p)) := measurable_deriv _
  have hb := g_bdd hC
  have c1 : Continuous fun t : ℝ => (p * |cos t| ^ p) ^ 2 :=
    (continuous_const.mul (continuous_cos.abs.rpow_const fun _ => Or.inr (by linarith))).pow 2
  have h1 : 0 < ∫ t in (0:ℝ)..(2 * π), (p * |cos t| ^ p) ^ 2 := by
    refine intervalIntegral.integral_pos (by positivity) c1.continuousOn (fun _ _ => by positivity)
      ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    simp; nlinarith
  refine h1.trans_le (intervalIntegral.integral_mono_on (by positivity) (c1.intervalIntegrable _ _)
    (int_bdd (C := (C:ℝ) ^ 2) (by fun_prop) (fun t => ?_) _ _) fun t _ => ?_)
  · rw [abs_pow]; have := hb t; gcongr
  · have e := euler hp hh (cos t)
    rw [← e, mul_pow]
    have : cos t ^ 2 ≤ 1 := cos_sq_le_one t
    nlinarith [sq_nonneg (deriv (fun x : ℝ => |x| ^ p) (cos t))]

lemma der_c {p : ℝ} (c x : ℝ) :
    deriv (fun x : ℝ => c * |x| ^ p) x = c * deriv (fun x : ℝ => |x| ^ p) x :=
  deriv_const_mul_field c

lemma der_odd {p : ℝ} (x : ℝ) :
    deriv (fun x : ℝ => |x| ^ p) (-x) = - deriv (fun x : ℝ => |x| ^ p) x := by
  have := deriv_comp_neg (fun x : ℝ => |x| ^ p) x
  simp only [abs_neg] at this
  linarith

lemma surj {p : ℝ} (hp : 1 ≤ p) (z : ℝ) : ∃ h : ℝ → ℝ, Continuous h ∧ PosHomogeneous p h ∧
    ∃ u ∈ Icc (-1:ℝ) 1, G (deriv h) u = z := by
  have hD := D_pos hp
  set D := ∫ t in (0:ℝ)..(2 * π), deriv (fun x : ℝ => |x| ^ p) (cos t) ^ 2 with hDdef
  obtain ⟨c, hs⟩ : ∃ c : ℝ, c ^ 2 * D = |z| :=
    ⟨√(|z| / D), by rw [Real.sq_sqrt (by positivity)]; field_simp⟩
  refine ⟨fun x => c * |x| ^ p, c_abs hp _, ph_abs _, ?_⟩
  rcases le_total 0 z with hz | hz
  · refine ⟨1, by norm_num, ?_⟩
    refine Eq.trans ?_ (hs.trans (abs_of_nonneg hz))
    rw [hDdef, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [der_c, Real.arccos_one, sub_zero]
    ring
  · refine ⟨-1, by norm_num, ?_⟩
    have : z = - (c ^ 2 * D) := by rw [hs, abs_of_nonpos hz]; ring
    refine Eq.trans ?_ this.symm
    rw [← neg_mul]
    rw [hDdef, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [der_c, Real.arccos_neg_one, cos_sub_pi, der_odd]
    ring

end OMA.P_mo_391045_c2

open OMA.P_mo_391045_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_391045_c2.main := by
  intro p hp
  have hp0 : p ≠ 0 := by linarith
  refine ⟨fun h hc hh u hu => (G_main hp hc hh hu).differentiableWithinAt, fun f => ⟨fun H z => ?_, ?_⟩⟩
  · obtain ⟨h, hc, hh, u, hu, e⟩ := surj hp (2 * p * z)
    have := H h hc hh u hu
    rw [G_dw hp hc hh hu, e, show 2 * p * z / (2 * p) = z by field_simp] at this
    exact this.symm
  · intro hf h hc hh u hu
    rw [G_dw hp hc hh hu, hf]
    field_simp
