import OMAStatements.S_mo_140435

namespace OMA.S_mo_140435

noncomputable def Q (l : PlaneLine) (x y : ℝ) : ℝ :=
  (x ^ 2 + 1 / 4) * (l.a ^ 2 + l.b ^ 2) - (l.a * x + l.b * y - l.c) ^ 2

lemma N2_pos (l : PlaneLine) : 0 < l.a ^ 2 + l.b ^ 2 := by
  rcases l.ne with h | h <;> positivity

lemma rev (l : PlaneLine) (x y : ℝ) (h : Q l x y ≠ 0) :
    reveal l (x, y) (Real.sqrt (x ^ 2 + 1 / 4)) = if 0 < Q l x y then
      Reveal.chord (2 * Real.sqrt (Q l x y / (l.a ^ 2 + l.b ^ 2))) else Reveal.miss := by
  have hN := N2_pos l
  have e : Real.sqrt (x ^ 2 + 1 / 4) ^ 2 - l.distTo (x, y) ^ 2 = Q l x y / (l.a ^ 2 + l.b ^ 2) := by
    unfold PlaneLine.distTo Q
    rw [div_pow, sq_abs, Real.sq_sqrt hN.le, Real.sq_sqrt (by positivity)]
    field_simp
  split_ifs with hQ
  · have := div_pos hQ hN
    rw [reveal, if_pos (lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by linarith)), e]
  · have := div_neg_of_neg_of_pos (h.lt_of_le (not_lt.1 hQ)) hN
    have := lt_of_pow_lt_pow_left₀ 2 (b := l.distTo (x, y)) (a := Real.sqrt (x ^ 2 + 1 / 4))
      (by unfold PlaneLine.distTo; positivity) (by linarith)
    rw [reveal, if_neg this.not_gt, if_neg this.ne']

lemma near_miss (l : PlaneLine) (h : (l.a ^ 2 + l.b ^ 2) / 4 < l.c ^ 2) :
    ∃ η > 0, ∀ x y : ℝ, x ^ 2 = y ^ 2 → |x| < η →
      reveal l (x, y) (Real.sqrt (x ^ 2 + 1 / 4)) = Reveal.miss := by
  have hc : Continuous fun p : ℝ × ℝ => Q l p.1 p.2 := by unfold Q; fun_prop
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto (0, 0)).eventually_lt_const (show Q l 0 0 < 0 by simp [Q]; linarith))
  refine ⟨ε, hε, fun x y e hx => ?_⟩
  have : Q l x y < 0 := H (y := (x, y)) (max_lt (by simpa)
    (by simpa [(sq_eq_sq_iff_abs_eq_abs _ _).1 e] using hx))
  rw [rev _ _ _ this.ne, if_neg this.not_gt]

lemma arm (a b c η : ℝ) (hc : c ≠ 0) (h : a ≠ 0 ∨ b ≠ 0) (hη : 0 < η) :
    ∃ d, |d| < η ∧ 0 < d * (c * (a + b) - a * b * d) := by
  by_cases hab : a + b = 0
  · obtain rfl := eq_neg_of_add_eq_zero_right hab
    have ha : a ≠ 0 := by simpa using h
    refine ⟨η / 2, by rw [abs_of_pos] <;> linarith, ?_⟩
    rw [hab]; ring_nf; positivity
  obtain ⟨t, ht, h⟩ := exists_pos_mul_lt (lt_min hη one_pos) (|c * (a + b)| + |a * b|)
  have := lt_min_iff.1 h
  have hu : c * (a + b) ≠ 0 := mul_ne_zero hc hab
  refine ⟨t * (c * (a + b)), ?_, ?_⟩
  · rw [abs_mul, abs_of_pos ht]; nlinarith [mul_nonneg (abs_nonneg (a * b)) ht.le]
  · have : 0 < 1 - a * b * t := by
      nlinarith [le_abs_self (a * b), mul_nonneg (abs_nonneg (c * (a + b))) ht.le]
    have : 0 < t * (c * (a + b)) ^ 2 * (1 - a * b * t) := by positivity
    linarith

lemma pair (l : PlaneLine) (hK : l.c ^ 2 ≤ (l.a ^ 2 + l.b ^ 2) / 4) (η : ℝ) (hη : 0 < η)
    (hη2 : η ≤ 1 / 2) :
    ∃ x y x' y' : ℝ, x ^ 2 = y ^ 2 ∧ x' ^ 2 = y' ^ 2 ∧ |x| < η ∧ |x'| < η ∧
      (x, y) ≠ (x', y') ∧ 0 < Q l x y ∧ Q l x y = Q l x' y' := by
  have hN := N2_pos l
  by_cases hc : l.c = 0
  · have h1 : |η / 2| < η := by rw [abs_of_pos] <;> linarith
    refine ⟨η / 2, η / 2, -(η / 2), -(η / 2), rfl, rfl, h1, by rwa [abs_neg], ?_, ?_, ?_⟩
    · simp; intro; linarith
    · have : 0 < 1 / 4 - (η / 2) ^ 2 := by nlinarith
      unfold Q; rw [hc]; nlinarith [sq_nonneg (l.a - l.b), mul_pos this hN]
    · unfold Q; rw [hc]; ring
  obtain ⟨d, hd, hd'⟩ := arm _ _ _ η hc l.ne hη
  obtain ⟨e, he, he'⟩ := arm l.a (-l.b) _ η hc (by simpa using l.ne) hη
  set m := min (Q l d d) (Q l e (-e))
  have h0 : Q l 0 0 < m := by apply lt_min <;> unfold Q <;> nlinarith
  have hit : ∀ f : ℝ → ℝ, Continuous f → f 0 ≤ m → ∀ d, |d| < η → m ≤ f d →
      ∃ s, |s| < η ∧ f s = m := by
    intro f hf h0 d hd h
    obtain ⟨s, hs, e⟩ := isPreconnected_Ioo.intermediate_value₂ (abs_lt.1 (by simpa : |(0:ℝ)| < η))
      (abs_lt.1 hd) hf.continuousOn (continuousOn_const (c := m)) h0 h
    exact ⟨s, abs_lt.2 hs, e⟩
  obtain ⟨s, hs, hs'⟩ := hit (fun t => Q l t t) (by unfold Q; fun_prop) h0.le d hd (min_le_left _ _)
  obtain ⟨t, ht, ht'⟩ := hit (fun t => Q l t (-t)) (by unfold Q; fun_prop) (by simpa using h0.le)
    e he (min_le_right _ _)
  have : 0 ≤ Q l 0 0 := by simp [Q]; linarith
  refine ⟨s, s, t, -t, rfl, by ring, hs, ht, ?_, by linarith, by rw [hs', ht']⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rw [show s = 0 by linarith] at hs'
  linarith

lemma one (l : PlaneLine) (x y : ℝ) (h : Q l x y = 1 / 4) (hN : l.a ^ 2 + l.b ^ 2 = 1) :
    reveal l (x, y) (Real.sqrt (x ^ 2 + 1 / 4)) = Reveal.chord 1 := by
  rw [rev _ _ _ (by rw [h]; norm_num), h, hN]; norm_num

def L1 : PlaneLine := ⟨0, 1, 0, Or.inr one_ne_zero⟩
def L2 : PlaneLine := ⟨1, 0, 0, Or.inl one_ne_zero⟩

lemma cons (x y : ℝ) (hxy : x ^ 2 = y ^ 2) (hx : |x| < 1 / 2) :
    Consistent L1 L2 1 1 (x, y) (Real.sqrt (x ^ 2 + 1 / 4)) :=
  ⟨by positivity, Real.sqrt_le_one.2 (by nlinarith [sq_abs x, abs_nonneg x]),
    one _ _ _ (by simp [Q, L1]; linarith) (by simp [L1]),
    one _ _ _ (by simp [Q, L2]) (by simp [L2])⟩

lemma bad (l₃ l₄ : PlaneLine) : ∃ x y x' y' : ℝ, x ^ 2 = y ^ 2 ∧ x' ^ 2 = y' ^ 2 ∧
    |x| < 1 / 2 ∧ |x'| < 1 / 2 ∧ (x, y) ≠ (x', y') ∧
    outcome l₃ l₄ (x, y) (Real.sqrt (x ^ 2 + 1 / 4)) =
      outcome l₃ l₄ (x', y') (Real.sqrt (x' ^ 2 + 1 / 4)) := by
  by_cases h3 : l₃.c ^ 2 ≤ (l₃.a ^ 2 + l₃.b ^ 2) / 4
  · obtain ⟨x, y, x', y', e1, e2, h1, h2, h3, h4, h5⟩ := pair l₃ h3 (1 / 2) (by norm_num) le_rfl
    refine ⟨x, y, x', y', e1, e2, h1, h2, h3, ?_⟩
    simp only [outcome, rev _ _ _ h4.ne', rev _ _ _ (h5 ▸ h4).ne', ← h5, if_pos h4]
  obtain ⟨η, hη, H⟩ := near_miss l₃ (not_le.1 h3)
  by_cases h4 : l₄.c ^ 2 ≤ (l₄.a ^ 2 + l₄.b ^ 2) / 4
  · obtain ⟨x, y, x', y', e1, e2, h1, h2, h3, h4, h5⟩ :=
      pair l₄ h4 (min η (1 / 2)) (lt_min hη (by norm_num)) (min_le_right _ _)
    rw [lt_min_iff] at h1 h2
    refine ⟨x, y, x', y', e1, e2, h1.2, h2.2, h3, ?_⟩
    simp only [outcome, H x y e1 h1.1, H x' y' e2 h2.1, rev _ _ _ h4.ne', rev _ _ _ (h5 ▸ h4).ne', h5]
  obtain ⟨η₂, hη₂, H₂⟩ := near_miss l₄ (not_le.1 h4)
  obtain ⟨s, hs0, hs⟩ := exists_between (lt_min (lt_min hη hη₂) one_half_pos)
  simp only [lt_min_iff] at hs
  have a1 : |s| = s := abs_of_pos hs0
  have a2 : |-s| = s := by rw [abs_neg, a1]
  refine ⟨s, s, -s, -s, rfl, rfl, by linarith, by linarith, by simp; intro; linarith, ?_⟩
  simp only [outcome, H s s rfl (by linarith), H (-s) (-s) rfl (by linarith),
    H₂ s s rfl (by linarith), H₂ (-s) (-s) rfl (by linarith)]

end OMA.S_mo_140435

open OMA.S_mo_140435 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140435.main) := by
  intro hmain
  obtain ⟨l₃, l₄, H⟩ := hmain L1 L2 (by simp [L1, L2]) 1 1 (by norm_num) le_rfl one_pos
  obtain ⟨x, y, x', y', e1, e2, h1, h2, hne, ho⟩ := bad l₃ l₄
  exact hne (H _ _ _ _ (cons x y e1 h1) (cons x' y' e2 h2) ho)
