import OMAStatements.S_mo_389658
import Mathlib

/-! Same statements in the same order. `and_iff_left_of_imp` makes the product formula for one component (`K`) available to the second part without restating it.
`P` merges two normalized Gaussian factors into one, and is used on both sides of the product formula, so that only two field identities are left.
The comparison of the variances is done in `ℝ≥0`, where positivity is free and `gcongr` applies. -/

open OMA.S_mo_389658 MeasureTheory ProbabilityTheory Finset Real
theorem OMA.solution : type_of% @OMA.S_mo_389658.main := by
  refine (and_iff_left_of_imp fun K ↦ ⟨fun n t w s y a b c d ↦ ?_, fun n w m v c ↦ ?_, fun t u s q a b c d ↦ ?_⟩).2 fun t s x y a b ↦ ?_
  · rify at a b
    simp only [gaussianPDFReal, componentMean, componentVar]
    push_cast
    have P (a b c d : ℝ) (h : 0 ≤ a) : (√a)⁻¹ * exp b * ((√c)⁻¹ * exp d) = (√(a * c))⁻¹ * exp (b + d) := by
      rw [sqrt_mul h, exp_add]
      ring
    rw [P _ _ _ _ (by positivity), P _ _ _ _ (by positivity)]
    congr 2
    · field_simp
    · field_simp
      ring
  · have m x : posteriorDensity t w s y x = ∑ i, hyperWeight t w s y i * gaussianPDFReal (componentMean (t i) s y) (componentVar (t i) s) x := by
      simp only [posteriorDensity, hyperWeight, sum_div, mul_assoc, K _ _ _ _ (a _) d]
      congr with i
      ring
    have ⟨i, _, h⟩ := exists_ne_zero_of_sum_ne_zero (c.trans_ne one_ne_zero)
    have e : 0 < evidence t w s y := sum_pos' (fun j _ ↦ mul_nonneg (b j) (gaussianPDFReal_nonneg ..)) ⟨i, mem_univ i, mul_pos ((b i).lt_of_ne' h) (gaussianPDFReal_pos _ _ _ (add_pos (a i) d).ne')⟩
    have o : ∑ i, hyperWeight t w s y i = 1 := (sum_div ..).symm.trans (div_self e.ne')
    refine ⟨e, fun i ↦ div_nonneg (mul_nonneg (b i) (gaussianPDFReal_nonneg ..)) e.le, o, m, ?_⟩
    simp [m, integral_finset_sum, (integrable_gaussianPDFReal _ _).const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one, componentVar, (a _).ne', d.ne', o]
  · intro μ
    simp_rw [show ∀ i, w i * (m i - μ) ^ 2 = w i * m i ^ 2 - 2 * μ * (w i * m i) + w i * μ ^ 2 by intro; ring, mul_add, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, c]
    unfold μ
    ring
  · have h : (componentVar t s : ℝ) < componentVar u s := by
      unfold componentVar
      norm_cast
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      convert (by gcongr : t * s * u + t * s * s < t * s * u + u * s * s) using 1 <;> ring
    refine ⟨?_, by nlinarith⟩
    simp [gaussianPDFReal]
    gcongr
