import OMAStatements.S_mo_370727

open Real MeasureTheory

namespace OMA_Helpers
open OMA.S_mo_370727

lemma area (X Y : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hX : ∀ t, HasDerivAt X (Y t) t)
    (hYc : Continuous Y) (hpos : ∀ t ∈ Set.Ioo a b, 0 < Y t) (hnn : ∀ t, 0 ≤ Y t) :
    (volume {p : ℝ × ℝ | ∃ θ ∈ Set.Icc a b, p.1 = X θ ∧ 0 ≤ p.2 ∧ p.2 ≤ Y θ}).toReal
      = ∫ t in a..b, Y t ^ 2 := by
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun t => (hX t).continuousAt
  have hinj : Set.InjOn X (Set.Icc a b) := by
    apply StrictMonoOn.injOn
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hXc.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hX t).deriv]
    exact hpos t ht
  set S := {p : ℝ × ℝ | ∃ θ ∈ Set.Icc a b, p.1 = X θ ∧ 0 ≤ p.2 ∧ p.2 ≤ Y θ}
  have hSm : MeasurableSet S := by
    have : S = (fun q : ℝ × ℝ => (X q.1, q.2 * Y q.1)) '' (Set.Icc a b ×ˢ Set.Icc 0 1) := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨t, ht, h1, h2, h3⟩
        change x = X t at h1
        change 0 ≤ y at h2
        change y ≤ Y t at h3
        refine ⟨(t, y / Y t), ⟨ht, div_nonneg h2 (hnn t), div_le_one_of_le₀ h3 (hnn t)⟩, ?_⟩
        rcases (hnn t).eq_or_lt with h0 | h0
        · have : y = 0 := by linarith
          simp [h1, this]
        · simp [h1, div_mul_cancel₀ _ h0.ne']
      · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, h⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨t, ht, rfl, mul_nonneg hs.1 (hnn t), mul_le_of_le_one_left (hnn t) hs.2⟩
    rw [this]
    refine ((isCompact_Icc.prod isCompact_Icc).image ?_).measurableSet
    fun_prop
  have hsl : ∀ t ∈ Set.Icc a b, volume (Prod.mk (X t) ⁻¹' S) = ENNReal.ofReal (Y t) := by
    intro t ht
    have : Prod.mk (X t) ⁻¹' S = Set.Icc 0 (Y t) := by
      ext y
      constructor
      · rintro ⟨u, hu, h1, h2, h3⟩
        have := hinj ht hu h1
        subst u
        exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩
        exact ⟨t, ht, rfl, h2, h3⟩
    rw [this, Real.volume_Icc, sub_zero]
  have hv : volume S = ∫⁻ t in Set.Icc a b, ENNReal.ofReal (Y t ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
    have h0 : ∫⁻ x, volume (Prod.mk x ⁻¹' S) = ∫⁻ x in X '' Set.Icc a b, volume (Prod.mk x ⁻¹' S) := by
      symm
      apply setLIntegral_eq_of_support_subset
      intro x hx
      by_contra hc
      apply hx
      have : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨u, hu, h1, _⟩
        exact hc ⟨u, hu, h1.symm⟩
      simp [this]
    rw [h0, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun t _ => (hX t).hasDerivWithinAt) hinj]
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    change ENNReal.ofReal |Y t| * volume (Prod.mk (X t) ⁻¹' S) = ENNReal.ofReal (Y t ^ 2)
    rw [hsl t ht, abs_of_nonneg (hnn t), ← ENNReal.ofReal_mul (hnn t), pow_two]
  rw [hv, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t => sq_nonneg _)
      (by fun_prop)]

noncomputable def H (e : ℝ) (k : ℕ) (t : ℝ) : ℝ := 1 + e * cos (k * t)
noncomputable def R (e : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  1 + e * (1 - (k : ℝ) ^ 2) * cos (k * t)

lemma dcos (k : ℕ) (t : ℝ) : HasDerivAt (fun t : ℝ => cos (k * t)) (-(k * sin (k * t))) t := by
  refine HasDerivAt.congr_deriv ((hasDerivAt_id t).const_mul (k : ℝ)).cos ?_
  simp only [id]; ring

lemma dsin (k : ℕ) (t : ℝ) : HasDerivAt (fun t : ℝ => sin (k * t)) (k * cos (k * t)) t := by
  refine HasDerivAt.congr_deriv ((hasDerivAt_id t).const_mul (k : ℝ)).sin ?_
  simp only [id]; ring

lemma dH (e : ℝ) (k : ℕ) : deriv (H e k) = fun t => -(e * k * sin (k * t)) := by
  ext t
  have := ((dcos k t).const_mul e).const_add 1
  refine (HasDerivAt.deriv this).trans ?_
  ring

lemma ddH (e : ℝ) (k : ℕ) :
    deriv (deriv (H e k)) = fun t => -(e * (k : ℝ) ^ 2 * cos (k * t)) := by
  rw [dH]
  ext t
  refine (HasDerivAt.deriv ((dsin k t).const_mul (e * k)).neg).trans ?_
  ring

lemma drimX (e : ℝ) (k : ℕ) (t : ℝ) : HasDerivAt (rimX (H e k)) (-(R e k t * sin t)) t := by
  have : rimX (H e k) = fun t => (1 + e * cos (k * t)) * cos t - -(e * k * sin (k * t)) * sin t := by
    ext t; simp only [rimX, dH, H]
  rw [this]
  refine HasDerivAt.congr_deriv ((((dcos k t).const_mul e).const_add 1).mul (hasDerivAt_cos t) |>.sub
    ((((dsin k t).const_mul (e * k)).neg).mul (hasDerivAt_sin t))) ?_
  simp only [R, Pi.neg_apply]; ring

lemma drimY (e : ℝ) (k : ℕ) (t : ℝ) : HasDerivAt (rimY (H e k)) (R e k t * cos t) t := by
  have : rimY (H e k) = fun t => (1 + e * cos (k * t)) * sin t + -(e * k * sin (k * t)) * cos t := by
    ext t; simp only [rimY, dH, H]
  rw [this]
  refine HasDerivAt.congr_deriv ((((dcos k t).const_mul e).const_add 1).mul (hasDerivAt_sin t) |>.add
    ((((dsin k t).const_mul (e * k)).neg).mul (hasDerivAt_cos t))) ?_
  simp only [R, Pi.neg_apply]; ring

lemma speedH {e : ℝ} {k : ℕ} (hR : ∀ t, 0 < R e k t) : speed (H e k) = R e k := by
  ext t
  rw [speed, (drimX e k t).deriv, (drimY e k t).deriv]
  rw [show (-(R e k t * sin t)) ^ 2 + (R e k t * cos t) ^ 2 = R e k t ^ 2 by
    linear_combination (R e k t ^ 2) * sin_sq_add_cos_sq t]
  exact Real.sqrt_sq (hR t).le

lemma contR (e : ℝ) (k : ℕ) : Continuous (R e k) := by unfold R; fun_prop

lemma darc {e : ℝ} {k : ℕ} (hR : ∀ t, 0 < R e k t) (t : ℝ) :
    HasDerivAt (arcLength (H e k)) (R e k t) t := by
  have : arcLength (H e k) = fun t => ∫ s in (0)..t, R e k s := by
    ext t; rw [arcLength, speedH hR]
  rw [this]
  exact intervalIntegral.integral_hasDerivAt_right ((contR e k).intervalIntegrable _ _)
    ((contR e k).stronglyMeasurableAtFilter _ _) (contR e k).continuousAt

lemma per (k : ℕ) (t : ℝ) :
    cos (k * (t + 2 * π)) = cos (k * t) ∧ sin (k * (t + 2 * π)) = sin (k * t) := by
  rw [mul_add]
  exact ⟨Real.cos_add_nat_mul_two_pi _ _, Real.sin_add_nat_mul_two_pi _ _⟩

lemma perim {e : ℝ} {k : ℕ} (hk : 2 ≤ k) (hR : ∀ t, 0 < R e k t) :
    perimeter (H e k) = 2 * π := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [perimeter, arcLength, speedH hR]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t + e * (1 - (k : ℝ) ^ 2) / k * sin (k * t)) (fun t _ => by
      refine HasDerivAt.congr_deriv ((hasDerivAt_id t).add
        ((dsin k t).const_mul (e * (1 - (k : ℝ) ^ 2) / k))) ?_
      simp only [R]; field_simp) ((contR e k).intervalIntegrable _ _)]
  have := (per k 0).2
  rw [zero_add] at this
  simp only [this]; ring

lemma tX {e : ℝ} {k : ℕ} (hR : ∀ t, 0 < R e k t) (t : ℝ) : tanX (H e k) t = - sin t := by
  rw [tanX, (drimX e k t).deriv, speedH hR]
  have := (hR t).ne'
  field_simp

lemma tY {e : ℝ} {k : ℕ} (hR : ∀ t, 0 < R e k t) (t : ℝ) : tanY (H e k) t = cos t := by
  rw [tanY, (drimY e k t).deriv, speedH hR]
  have := (hR t).ne'
  field_simp

lemma rY {e : ℝ} {k : ℕ} (hR : ∀ t, 0 < R e k t) (p t : ℝ) : rouletteY (H e k) p t =
    1 + e * cos (k * t) - rimX (H e k) p * cos t - rimY (H e k) p * sin t := by
  rw [rouletteY, tX hR, tY hR]
  simp only [rimX, rimY, dH, H]
  linear_combination (1 + e * cos (k * t)) * sin_sq_add_cos_sq t

lemma drX {e : ℝ} {k : ℕ} (hR : ∀ t, 0 < R e k t) (p t : ℝ) :
    HasDerivAt (rouletteX (H e k) p) (rouletteY (H e k) p t) t := by
  have : rouletteX (H e k) p = fun t => arcLength (H e k) t +
      (rimX (H e k) p - rimX (H e k) t) * (- sin t) + (rimY (H e k) p - rimY (H e k) t) * cos t := by
    ext t; rw [rouletteX, tX hR, tY hR]
  rw [this]
  refine HasDerivAt.congr_deriv (((darc hR t).add
    (((drimX e k t).const_sub (rimX (H e k) p)).mul (hasDerivAt_sin t).neg)).add
    (((drimY e k t).const_sub (rimY (H e k) p)).mul (hasDerivAt_cos t))) ?_
  rw [rouletteY, tX hR, tY hR]
  simp only [Pi.neg_apply]
  linear_combination (-R e k t) * sin_sq_add_cos_sq t

lemma sqIntegral (e P Q p : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (∫ t in p..p + 2 * π, (1 + e * cos (k * t) - P * cos t - Q * sin t) ^ 2)
      = 2 * π + π * e ^ 2 + π * (P ^ 2 + Q ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => (1 + e * cos (k * t) - P * cos t - Q * sin t) ^ 2)
    (f := fun t => t + 2 * e / k * sin (k * t) + e ^ 2 / 2 * (t + 1 / (k : ℝ) * (sin (k * t) * cos (k * t)))
      + P ^ 2 / 2 * (t + sin t * cos t) + Q ^ 2 / 2 * (t - sin t * cos t) + P * Q * (sin t * sin t)
      - 2 * P * sin t + 2 * Q * cos t
      - 2 * e * P / ((k : ℝ) ^ 2 - 1) * (k * (sin (k * t) * cos t) - cos (k * t) * sin t)
      - 2 * e * Q / ((k : ℝ) ^ 2 - 1) * (k * (sin (k * t) * sin t) + cos (k * t) * cos t))
    (fun t _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp only [(per k p).1, (per k p).2, Real.sin_add_two_pi, Real.cos_add_two_pi]
    ring
  · have i := hasDerivAt_id t
    have S := dsin k t
    have C := dcos k t
    have s := hasDerivAt_sin t
    have c := hasDerivAt_cos t
    have u := ((((S.mul c).const_mul (k : ℝ)).sub (C.mul s)).const_mul
      (2 * e * P / ((k : ℝ) ^ 2 - 1))).congr_deriv
      (show _ = 2 * e * P * cos (k * t) * cos t by field_simp; ring)
    have v := ((((S.mul s).const_mul (k : ℝ)).add (C.mul c)).const_mul
      (2 * e * Q / ((k : ℝ) ^ 2 - 1))).congr_deriv
      (show _ = 2 * e * Q * cos (k * t) * sin t by field_simp; ring)
    refine HasDerivAt.congr_deriv (((((((((i.add (S.const_mul (2 * e / k))).add
      ((i.add ((S.mul C).const_mul (1 / (k : ℝ)))).const_mul (e ^ 2 / 2))).add
      ((i.add (s.mul c)).const_mul (P ^ 2 / 2))).add
      ((i.sub (s.mul c)).const_mul (Q ^ 2 / 2))).add
      ((s.mul s).const_mul (P * Q))).sub
      (s.const_mul (2 * P))).add
      (c.const_mul (2 * Q))).sub u).sub v) ?_
    field_simp
    ring_nf
    simp only [sin_sq]
    ring

lemma arch {e : ℝ} {k : ℕ} (hk : 2 ≤ k) (hR : ∀ t, 0 < R e k t)
    (hG : ∀ p t, ∃ g, 0 < g ∧ rouletteY (H e k) p t = (1 - cos (t - p)) * g) (p : ℝ) :
    archArea (H e k) p = 2 * π + π * e ^ 2
      + π * ((1 + e * cos (k * p)) ^ 2 + e ^ 2 * (k : ℝ) ^ 2 * sin (k * p) ^ 2) := by
  have hc : Continuous (rouletteY (H e k) p) := by
    rw [funext (rY hR p)]; fun_prop
  rw [archArea, archRegion, area (rouletteX (H e k) p) (rouletteY (H e k) p) p (p + 2 * π)
    (by linarith [pi_pos]) (drX hR p) hc ?_ ?_]
  · have hPQ : (1 + e * cos (k * p)) ^ 2 + e ^ 2 * (k : ℝ) ^ 2 * sin (k * p) ^ 2
        = rimX (H e k) p ^ 2 + rimY (H e k) p ^ 2 := by
      simp only [rimX, rimY, dH, H]
      linear_combination (-(1 + e * cos (k * p)) ^ 2 - e ^ 2 * (k : ℝ) ^ 2 * sin (k * p) ^ 2)
        * sin_sq_add_cos_sq p
    rw [hPQ, funext (rY hR p)]
    exact sqIntegral _ _ _ _ hk
  · intro t ht
    obtain ⟨g, hg, h⟩ := hG p t
    rw [h]
    apply mul_pos _ hg
    have h1 : cos (t - p) ≠ 1 := by
      intro h
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [ht.1, pi_pos]) (by linarith [ht.2])).1 h
      linarith [ht.1]
    exact sub_pos.mpr (lt_of_le_of_ne (cos_le_one (t - p)) h1)
  · intro t
    obtain ⟨g, hg, h⟩ := hG p t
    rw [h]
    exact mul_nonneg (sub_nonneg.mpr (cos_le_one _)) hg.le

lemma avg {e : ℝ} {k : ℕ} (hk : 2 ≤ k) (hR : ∀ t, 0 < R e k t)
    (hG : ∀ p t, ∃ g, 0 < g ∧ rouletteY (H e k) p t = (1 - cos (t - p)) * g) :
    avgArchArea (H e k) = 3 * π + π * e ^ 2 * (5 - (k : ℝ) ^ 2) / 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgArchArea, perim hk hR, speedH hR]
  simp_rw [arch hk hR hG]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => (2 * π + π * e ^ 2 + π * ((1 + e * cos (k * t)) ^ 2 +
      e ^ 2 * (k : ℝ) ^ 2 * sin (k * t) ^ 2)) * R e k t)
    (f := fun t => π * ((3 + e ^ 2 + e ^ 2 * (k : ℝ) ^ 2) * t
      + ((3 + e ^ 2 + e ^ 2 * (k : ℝ) ^ 2) * (e * (1 - (k : ℝ) ^ 2)) + 2 * e) / k * sin (k * t)
      + 3 * e ^ 2 * (1 - (k : ℝ) ^ 2) / 2 * (t + 1 / (k : ℝ) * (sin (k * t) * cos (k * t)))
      + e ^ 3 * (1 - (k : ℝ) ^ 2) ^ 2 / k * (sin (k * t) - 1 / 3 * sin (k * t) ^ 3)))
    (fun t _ => ?_) (Continuous.intervalIntegrable (by unfold R; fun_prop) _ _)]
  · have := per k 0
    rw [zero_add, mul_zero, sin_zero, cos_zero] at this
    simp only [this.1, this.2, mul_zero, sin_zero, cos_zero]
    field_simp
    ring
  · have i := hasDerivAt_id t
    have S := dsin k t
    have C := dcos k t
    refine HasDerivAt.congr_deriv ((((i.const_mul (3 + e ^ 2 + e ^ 2 * (k : ℝ) ^ 2)).add
      (S.const_mul (((3 + e ^ 2 + e ^ 2 * (k : ℝ) ^ 2) * (e * (1 - (k : ℝ) ^ 2)) + 2 * e) / k))).add
      ((i.add ((S.mul C).const_mul (1 / (k : ℝ)))).const_mul (3 * e ^ 2 * (1 - (k : ℝ) ^ 2) / 2))).add
      ((S.sub ((S.pow 3).const_mul (1 / 3))).const_mul (e ^ 3 * (1 - (k : ℝ) ^ 2) ^ 2 / k)) |>.const_mul π) ?_
    simp only [R]
    field_simp
    push_cast
    ring_nf
    simp only [sin_sq]
    ring

lemma wheel {e : ℝ} {k : ℕ} (hR : ∀ t, 0 < R e k t) : IsWheel (H e k) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold H; fun_prop
  · intro t; simp only [H, (per k t).1]
  · intro t
    rw [ddH]
    convert hR t using 1
    unfold H R
    ring

lemma rYd {e : ℝ} {k : ℕ} (hR : ∀ t, 0 < R e k t) (p d : ℝ) : rouletteY (H e k) p (p + d) =
    1 - cos d + e * (cos (k * p) * (cos (k * d) - cos d) + sin (k * p) * (k * sin d - sin (k * d))) := by
  rw [rY hR, mul_add, cos_add (k * p), cos_add p, sin_add p]
  simp only [rimX, rimY, dH, H]
  linear_combination (-(1 + e * cos (k * p)) * cos d + e * k * sin (k * p) * sin d) * sin_sq_add_cos_sq p

lemma R0 : ∀ t, 0 < R 0 2 t := by intro t; simp [R]

lemma R2 : ∀ t, 0 < R (1/10) 2 t := by
  intro t; simp only [R]; push_cast; linarith [cos_le_one ((2:ℝ) * t)]

lemma R3 : ∀ t, 0 < R (1/10) 3 t := by
  intro t; simp only [R]; push_cast; linarith [cos_le_one ((3:ℝ) * t)]

lemma G0 (p t : ℝ) : ∃ g, 0 < g ∧ rouletteY (H 0 2) p t = (1 - cos (t - p)) * g := by
  refine ⟨1, one_pos, ?_⟩
  have := rYd R0 p (t - p)
  rw [show p + (t - p) = t by ring] at this
  rw [this]; ring

lemma G2 (p t : ℝ) : ∃ g, 0 < g ∧ rouletteY (H (1/10) 2) p t = (1 - cos (t - p)) * g := by
  have := rYd R2 p (t - p)
  rw [show p + (t - p) = t by ring] at this
  rw [this]
  push_cast
  generalize t - p = d
  refine ⟨1 + 1/10 * (-cos (2 * p) - 2 * cos (2 * p + d)), ?_, ?_⟩
  · linarith [cos_le_one (2 * p), cos_le_one (2 * p + d)]
  · rw [cos_add, cos_two_mul d, sin_two_mul d]; ring

lemma G3 (p t : ℝ) : ∃ g, 0 < g ∧ rouletteY (H (1/10) 3) p t = (1 - cos (t - p)) * g := by
  have := rYd R3 p (t - p)
  rw [show p + (t - p) = t by ring] at this
  rw [this]
  push_cast
  generalize t - p = d
  refine ⟨1 - 4/10 * ((1 + cos d) * cos (3 * p + d)), ?_, ?_⟩
  · nlinarith [cos_le_one d, neg_one_le_cos d, cos_le_one (3 * p + d)]
  · rw [cos_add, cos_three_mul d, sin_three_mul d]
    have h3 : sin d ^ 3 = sin d * (1 - cos d ^ 2) := by rw [← sin_sq]; ring
    rw [h3]; ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370727.main) := by
  intro h
  have hc : (fun _ : ℝ => 2 * π / (2 * π)) = H 0 2 := by
    ext t
    simp only [H, zero_mul, add_zero]
    exact div_self (by positivity)
  have hp := pi_pos
  rcases h (2 * π) (by positivity) with h | h
  · have := h _ (wheel R2) (perim le_rfl R2)
    rw [hc, avg le_rfl R0 G0, avg le_rfl R2 G2] at this
    push_cast at this
    linarith
  · have := h _ (wheel R3) (perim (by norm_num) R3)
    rw [hc, avg le_rfl R0 G0, avg (by norm_num) R3 G3] at this
    push_cast at this
    linarith
