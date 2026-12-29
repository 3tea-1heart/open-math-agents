import OMAStatements.S_mo_345785_c2

namespace OMA.P_mo_345785_c2

open MeasureTheory OMA.S_mo_345785_c2

lemma vol_zero {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) :
    volume (l1Ball (0 : Fin n → ℝ) r) = ENNReal.ofReal ((2 * r) ^ n / (n.factorial : ℝ)) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := MeasureTheory.volume_sum_rpow_le (Fin n) (p := 1) le_rfl r
  have hs : l1Ball (0 : Fin n → ℝ) r = {x : Fin n → ℝ | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ r} := by
    ext x
    simp [l1Ball, l1Dist]
  have hG : Real.Gamma (1 / 1 + 1) = 1 := by
    norm_num [Real.Gamma_two]
  rw [hs, h, hG, Fintype.card_fin, div_one, Real.Gamma_nat_eq_factorial,
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow]
  ring

lemma vol_ball {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℝ) (r : ℝ) (hr : 0 < r) :
    volume (l1Ball c r) = ENNReal.ofReal ((2 * r) ^ n / (n.factorial : ℝ)) := by
  rw [← vol_zero hn r hr]
  have : l1Ball c r = (fun x => x + (-c)) ⁻¹' l1Ball (0 : Fin n → ℝ) r := by
    ext x
    simp [l1Ball, l1Dist, sub_eq_add_neg]
  rw [this, measure_preimage_add_right]

lemma mid_sub {n : ℕ} (a b : Fin n → ℝ) (R d : ℝ) (h : l1Dist a b = d) :
    l1Ball (fun i => (a i + b i) / 2) (R - d / 2) ⊆ l1Ball a R ∩ l1Ball b R := by
  intro x hx
  simp only [l1Ball, l1Dist, Set.mem_inter_iff, Set.mem_ofPred_eq] at *
  have key : ∀ c : Fin n → ℝ, (∀ i, |(a i + b i) / 2 - c i| = |a i - b i| / 2) →
      ∑ i, |x i - c i| ≤ R := by
    intro c hc
    have : ∑ i, |x i - c i| ≤ ∑ i, (|x i - (a i + b i) / 2| + |a i - b i| / 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← hc i]
      exact abs_sub_le _ _ _
    rw [Finset.sum_add_distrib, ← Finset.sum_div, h] at this
    linarith
  refine ⟨key a fun i => ?_, key b fun i => ?_⟩
  · rw [show (a i + b i) / 2 - a i = -((a i - b i) / 2) by ring, abs_neg, abs_div]
    norm_num
  · rw [show (a i + b i) / 2 - b i = (a i - b i) / 2 by ring, abs_div]
    norm_num

lemma axis_eq (m : ℕ) (R d : ℝ) (hd : 0 ≤ d) :
    l1Ball (0 : Fin (m + 1) → ℝ) R ∩ l1Ball (Fin.cons d 0) R ⊆
      l1Ball (Fin.cons (d / 2) 0) (R - d / 2) := by
  rintro x ⟨h1, h2⟩
  simp only [l1Ball, l1Dist, Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, sub_zero] at *
  rcases abs_cases (x 0 - d / 2) with h | h <;> rcases abs_cases (x 0) with h' | h' <;>
    rcases abs_cases (x 0 - d) with h'' | h'' <;> linarith

end OMA.P_mo_345785_c2

open OMA.P_mo_345785_c2 OMA.S_mo_345785_c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_345785_c2.main := by
  intro n hn R d hd hR
  have hr : 0 < R - d / 2 := by linarith
  have e : 2 * R - d = 2 * (R - d / 2) := by ring
  have low : ∀ a b : Fin n → ℝ, l1Dist a b = d →
      ENNReal.ofReal ((2 * R - d) ^ n / (n.factorial : ℝ)) ≤
        volume (l1Ball a R ∩ l1Ball b R) := by
    intro a b h
    rw [e, ← vol_ball hn (fun i => (a i + b i) / 2) _ hr]
    exact measure_mono (mid_sub a b R d h)
  constructor
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hdist : l1Dist (0 : Fin (m + 1) → ℝ) (Fin.cons d 0) = d := by
      simp [l1Dist, Fin.sum_univ_succ, abs_of_nonneg hd]
    refine ⟨0, Fin.cons d 0, hdist, le_antisymm (low _ _ hdist) ?_⟩
    rw [e, ← vol_ball hn (Fin.cons (d / 2) 0) _ hr]
    exact measure_mono (axis_eq m R d hd)
  · rintro v ⟨a, b, h, rfl⟩
    exact low a b h
