import OMAStatements.S_mo_448571
import Mathlib

/-! The probabilistic part is as in the previous proof (a union bound over the coordinates of the score). The deterministic part is shorter: after expanding the
loss (`E`), the comparison with `b` is done coordinate by coordinate (`p`). A coordinate in the support contributes at most `3 t |v j|` and one outside at most
`-t |v j|`, which gives the basic inequality and the cone condition together, without splitting the norms of `hat w` and `b`. -/

open OMA.S_mo_448571 MeasureTheory Finset Real
theorem OMA.solution : type_of% @OMA.S_mo_448571.main := by
  intro Ω _ P _ n d hn hd X b e u σ δ γ i j k g _ m h A L l r o
  have N : (0 : ℝ) < n := mod_cast hn
  have D : (1 : ℝ) ≤ d := mod_cast hd
  have R : 1 < 2 * d / δ := (lt_div_iff₀ j).2 (by linarith)
  have K := log_pos R
  let t := σ * √(2 * L / n)
  have T : 0 < t := by positivity
  let S := ⋃ j, {w | t < |score X (e w) j|}
  have B : P.real S ≤ δ := (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun j _ ↦ h j L K).trans_eq (by simp [L, exp_neg, exp_log (one_pos.trans R)]; field_simp))
  refine (by rw [probReal_compl_eq_one_sub (.iUnion fun j ↦ measurableSet_lt measurable_const (m j).abs)]; linarith : 1 - δ ≤ P.real Sᶜ).trans (measureReal_mono fun w q ↦ ?_)
  simp [S] at q
  let v := u w - b
  have F : fit X (u w) = fit X b + fit X v := by ext; simp [fit, v, ← sum_add_distrib, ← mul_add]
  have E : sumSq (e w - fit X v) / n = sumSq (e w) / n - ∑ j, score X (e w) j * v j + sumSq (fit X v) / n := by
    have : ∑ j, score X (e w) j * v j = ∑ i, 2 * e w i * fit X v i / n := by
      simp only [score, fit, mul_sum, sum_mul, sum_div]
      rw [sum_comm]
      congr! 2
      ring
    simp [this, sumSq, sub_sq, sum_add_distrib, sum_div, add_div, sub_div]
  have a j : score X (e w) j * v j ≤ t * |v j| := (le_abs_self _).trans ((abs_mul ..).trans_le (by gcongr; exact q j))
  have p : ∑ j, (score X (e w) j * v j + 2 * t * (|b j| - |u w j|)) ≤ ∑ j ∈ A, 3 * t * |v j| + ∑ j ∈ Aᶜ, -(t * |v j|) := by
    rw [← sum_add_sum_compl A]
    refine add_le_add (sum_le_sum fun j z ↦ ?_) (sum_le_sum fun j z ↦ ?_)
    · have : |b j| - |u w j| ≤ |v j| := abs_sub_comm (b j) _ ▸ abs_sub_abs_le_abs_sub ..
      nlinarith [a j]
    · have := a j
      simp_all [A, v]
      linarith
  have Q := o w b
  rw [loss, loss, F, add_sub_add_left_eq_sub, E, add_sub_cancel_left, show l = 2 * t by unfold l t; ring] at Q
  simp [sum_add_distrib, ← mul_sum] at p
  have ⟨G, O, I⟩ : 0 ≤ sumSq (fit X v) / n ∧ 0 ≤ mass Aᶜ v ∧ 0 ≤ sumSq v := by unfold sumSq mass; refine ⟨?_, ?_, ?_⟩ <;> positivity
  have H : sumSq (fit X v) / n ≤ 3 * t * mass A v - t * mass Aᶜ v := by unfold mass at *; linarith
  have C : mass A v ≤ √(#A) * √(sumSq v) := by
    rw [← sqrt_mul (by simp)]
    refine le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans ?_)
    gcongr
    simp [sumSq]
    exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have e : √(2 * L) * √(#A / n) = √(2 * L / n) * √(#A) := by rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]; ring_nf
  change √(sumSq v) ≤ _
  rw [show 6 / γ * √(2 * L) * σ * √(#A / n) = 6 * t * √(#A) / γ by linear_combination 6 / γ * σ * e, le_div_iff₀ g]
  obtain z | z := (sqrt_nonneg (sumSq v)).eq_or_lt
  · simp [← z]; positivity
  refine le_of_mul_le_mul_right ?_ z
  nlinarith [r v (by nlinarith), sq_sqrt I, mul_le_mul_of_nonneg_left C T.le, (by positivity : 0 ≤ t * √(#A) * √(sumSq v))]
