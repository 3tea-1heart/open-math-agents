import OMAReductions.R_mo_277035_R1
import Mathlib

section

open OMA.S_mo_277035 Set MeasureTheory

private lemma cut {a b l r : ℝ} (hab : a ≤ b) (h : max a l ≤ min b r) (f : ℝ → ℝ) :
    (∫ x in a..b, (Icc l r).indicator f x) = ∫ x in max a l..min b r, f x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le h,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Icc, Icc_inter_Icc]

private lemma chord_integral {z k : ℝ} (hz : 0 < z) (hk0 : 0 ≤ k) (hkz : k ≤ z) :
    (∫ t in (-k)..k, Real.sqrt (z ^ 2 - t ^ 2)) = chordPrimitive z k := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => chordPrimitive z t / 2)
    (by linarith) (by unfold chordPrimitive; fun_prop) ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp [chordPrimitive, neg_div]
    ring
  intro t ⟨h1, h2⟩
  have h : 0 < z ^ 2 - t ^ 2 := by nlinarith
  have hd := (((hasDerivAt_id' t).mul (((hasDerivAt_pow 2 t).const_sub (z ^ 2)).sqrt h.ne')).add
    (((Real.hasDerivAt_arcsin (x := t / z) ?_ ?_).comp t
      ((hasDerivAt_id' t).div_const z)).const_mul (z ^ 2))).div_const 2
  · refine hd.congr_deriv ?_
    have := (Real.sqrt_pos.2 h).ne'
    rw [show 1 - (t / z) ^ 2 = (z ^ 2 - t ^ 2) / z ^ 2 by field_simp, Real.sqrt_div h.le,
      Real.sqrt_sq hz.le]
    simp
    field_simp
    nlinarith [Real.sq_sqrt h.le]
  · exact ((lt_div_iff₀ hz).2 (by linarith)).ne'
  · exact ((div_lt_one hz).2 (by linarith)).ne

theorem OMA.solution : OMA.R_mo_277035_R1.H2 :=
  by
  intro n z hn hz1 hzn
  have hz : 0 < z := by linarith
  let G : ℝ → ℝ → ℝ := fun a s => (Icc 1 n).indicator (fun b => heron a b z) (s - a)
  have hG : IntegrableOn (Function.uncurry G) (uIoc 1 n ×ˢ uIoc 2 (2 * n)) := by
    have hc : Continuous fun p : ℝ × ℝ => heron p.1 (p.2 - p.1) z := by unfold heron; fun_prop
    exact ((hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)).indicator
      (measurableSet_Icc.preimage (measurable_snd.sub measurable_fst))
  have h1 : ∀ a ∈ uIcc 1 n, (∫ b in (1 : ℝ)..n, heron a b z) = ∫ s in (2 : ℝ)..2 * n, G a s := by
    intro a ha
    rw [uIcc_of_le hn.le] at ha
    obtain ⟨h1, h2⟩ := ha
    have e1 : max (2 - a) 1 = 1 := max_eq_right (by linarith)
    have e2 : min (2 * n - a) n = n := min_eq_right (by linarith)
    dsimp only [G]
    rw [intervalIntegral.integral_comp_sub_right ((Icc 1 n).indicator fun b => heron a b z),
      cut (by linarith) (by rw [e1, e2]; exact hn.le), e1, e2]
  let J : ℝ → ℝ := fun s => Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8
  have h2 : ∀ s ∈ uIcc 2 (2 * n), (∫ a in (1 : ℝ)..n, G a s) = J s := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    obtain ⟨hs1, hs2⟩ := hs
    set m := min (s - 2) (2 * n - s) with hm
    have hm0 : 0 ≤ m := le_min (by linarith) (by linarith)
    have hms : m ≤ s - 2 := min_le_left _ _
    have e1 : max 1 (s - n) = (s - m) / 2 := by
      simp only [hm, max_def, min_def]; split_ifs <;> linarith
    have e2 : min n (s - 1) = (s + m) / 2 := by
      simp only [hm, min_def]; split_ifs <;> linarith
    have hG' : (fun a => G a s) = (Icc (s - n) (s - 1)).indicator fun a => heron a (s - a) z := by
      ext a
      simp only [G, indicator_apply, sub_mem_Icc_iff_right]
    rw [hG', cut hn.le (by rw [e1, e2]; linarith), e1, e2]
    have h3 : ∀ a ∈ uIcc ((s - m) / 2) ((s + m) / 2), heron a (s - a) z =
        Real.sqrt (s ^ 2 - z ^ 2) / 4 * Real.sqrt (z ^ 2 - (2 * a - s) ^ 2) := by
      intro a ha
      rw [uIcc_of_le (by linarith)] at ha
      obtain ⟨ha1, ha2⟩ := ha
      have e : heron a (s - a) z = Real.sqrt ((s ^ 2 - z ^ 2) * (z ^ 2 - (2 * a - s) ^ 2)) / 4 := by
        unfold heron; ring_nf
      rw [e, div_mul_eq_mul_div]
      congr 1
      rcases le_total 0 (s ^ 2 - z ^ 2) with h | h
      · exact Real.sqrt_mul h _
      · exact Real.sqrt_mul' _ (by nlinarith)
    rw [intervalIntegral.integral_congr h3, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_sub (fun t => Real.sqrt (z ^ 2 - t ^ 2)) two_ne_zero,
      show 2 * ((s - m) / 2) - s = -m by ring, show 2 * ((s + m) / 2) - s = m by ring]
    have hr : ∀ r, z ≤ r → (∫ t in (-r)..r, Real.sqrt (z ^ 2 - t ^ 2)) =
        ∫ t, Real.sqrt (z ^ 2 - t ^ 2) := fun r hr =>
      intervalIntegral.integral_eq_integral_of_support_subset fun t ht => by
        have := Real.sqrt_ne_zero'.1 ht
        constructor <;> nlinarith
    have hc : (∫ t in (-m)..m, Real.sqrt (z ^ 2 - t ^ 2)) = chordPrimitive z (min z m) := by
      rcases le_total m z with h | h
      · rw [min_eq_right h, chord_integral hz hm0 h]
      · rw [min_eq_left h, ← chord_integral hz hz.le le_rfl, hr m h, hr z le_rfl]
    rw [hc]
    simp only [J, spanAt, ← hm, smul_eq_mul]
    ring
  have hJ : Continuous J := by
    unfold J chordPrimitive spanAt; fun_prop
  have h0 : (∫ s in (2 : ℝ)..max z 2, J s) = 0 := by
    rcases le_total z 2 with h | h
    · simp [max_eq_right h]
    rw [max_eq_left h]
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le h] at hs
    have : s ^ 2 - z ^ 2 ≤ 0 := by nlinarith [hs.1, hs.2]
    simp [J, Real.sqrt_eq_zero_of_nonpos this]
  rw [intervalIntegral.integral_congr h1, intervalIntegral_intervalIntegral_swap hG,
    intervalIntegral.integral_congr h2, ← intervalIntegral.integral_add_adjacent_intervals
      (hJ.intervalIntegrable 2 (max z 2)) (hJ.intervalIntegrable _ _), h0, zero_add,
    intervalIntegral.integral_div]
  rfl

end
