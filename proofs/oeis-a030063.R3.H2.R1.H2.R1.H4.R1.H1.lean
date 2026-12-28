import OMAReductions.R_oeis_a030063_R3_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Compare the growth of the logarithm with the growth of the square root. -/

open Real

private theorem compare_roots {x y : ℝ} (hx : 1 ≤ x) (hy : x < y) :
    √(y / x) + 1 ≤ 2 * √((y + 1) / (x + 1)) := by
  have hx0 : 0 < x := by linarith
  have hy0 := hx0.trans hy
  have h : y / x + 1 ≤ 2 * ((y + 1) / (x + 1)) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy.le)]
  have h₁ := sq_sqrt (show 0 ≤ y / x by positivity)
  have h₂ := sq_sqrt (show 0 ≤ (y + 1) / (x + 1) by positivity)
  nlinarith only [h, h₁, h₂, sq_nonneg (√(y / x) - 1),
    sqrt_nonneg ((y + 1) / (x + 1)), sqrt_nonneg (y / x)]

theorem OMA.solution : OMA.R_oeis_a030063_R3_H2_R1_H2_R1_H4_R1.H1 := by
  intro d x y hd hx hy
  have hx0 : 0 < x := by linarith
  have hd0 : 0 < d := by linarith
  have hy0 := hx0.trans hy
  let A (t : ℝ) := √(t * d + 1) + √(t * d)
  let u := √(y / x)
  let v := √((y + 1) / (x + 1))
  have hu : 0 < u := by unfold u; positivity
  have hv : 1 < v := by
    have ht := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
      ((one_lt_div (by positivity : 0 < x + 1)).mpr (show x + 1 < y + 1 by linarith))
    simpa [v] using ht
  have hA : 8 ≤ A x := by
    have hxd : 16 ≤ x * d := by nlinarith
    unfold A
    exact (show (8 : ℝ) = 4 + 4 by norm_num).le.trans
      (add_le_add (le_sqrt_of_sq_le (by linarith)) (le_sqrt_of_sq_le (by linarith)))
  have hAx : 0 < A x := by linarith
  have hAy : 0 < A y := by unfold A; positivity
  have hlog : 2 < log (A x) := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2 ^ 3)
      (show (2 : ℝ) ^ 3 ≤ A x by norm_num; assumption)
    rw [log_pow] at h
    push_cast at h
    linarith [log_two_gt_d9]
  have hratio : A y ≤ u * A x := by
    have hu2 : u ^ 2 = y / x := sq_sqrt (by positivity)
    unfold A
    rw [mul_add]
    apply add_le_add
    · apply sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, hu2, sq_sqrt (by positivity)]
      field_simp
      linarith
    · apply sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, hu2, sq_sqrt (by positivity)]
      field_simp
      exact le_rfl
  have hcomp : log (A y) < v * log (A x) := by
    have hl := log_le_log hAy hratio
    rw [log_mul hu.ne' hAx.ne'] at hl
    have hc : u + 1 ≤ 2 * v := compare_roots hx hy
    nlinarith only [hc, hl, log_le_sub_one_of_pos hu, hv,
      mul_pos (sub_pos.mpr hv) (sub_pos.mpr hlog)]
  change log (A y ^ 2) * √(x + 1) < log (A x ^ 2) * √(y + 1)
  rw [log_pow, log_pow]
  unfold v at hcomp
  rw [sqrt_div (by positivity), div_mul_eq_mul_div] at hcomp
  have h := (lt_div_iff₀ (by positivity)).mp hcomp
  push_cast
  linarith
