import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Elementary numeric bound for `Erdos114...H2.R1.H2.R1.H2.R1.H2.R1.H3` on `τ ∈ (0, 1 / 3390]`.

We bound `Γ(x) ≤ 1` on `[1, 2]` via `Real.convexOn_Gamma`, shift to `Γ(8/9) ≤ 9/8` and
`Γ(5/9) ≤ 9/5` via `Real.Gamma_add_one`, deduce `Γ(4/9) ≥ (5/9) * π` from Euler's reflection
formula `Real.Gamma_mul_Gamma_one_sub`, and finish with coarse `rpow` and `sqrt` bounds.
-/

namespace Erdos114Deg9NumH3

private lemma gamma_le_one_of_mem_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    Real.Gamma x ≤ 1 := by
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  have hconv := Real.convexOn_Gamma.2
    (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
    (show (0 : ℝ) ≤ 2 - x by linarith)
    (show (0 : ℝ) ≤ x - 1 by linarith)
    (by ring : (2 - x) + (x - 1) = 1)
  have hlin : (2 - x) • (1 : ℝ) + (x - 1) • (2 : ℝ) = x := by
    simp only [smul_eq_mul]; ring
  rw [hlin, smul_eq_mul, smul_eq_mul, Real.Gamma_one, hG2] at hconv
  linarith

private lemma gamma_factor_le :
    2 * Real.pi - 2 * Real.pi * (Real.Gamma (-(9 : ℝ)⁻¹) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2)
      ≤ 38 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hGm_eq : Real.Gamma (-(9 : ℝ)⁻¹) = -9 * Real.Gamma (8 / 9 : ℝ) := by
    have h := Real.Gamma_add_one (show -(9 : ℝ)⁻¹ ≠ 0 by norm_num)
    rw [show -(9 : ℝ)⁻¹ + 1 = (8 / 9 : ℝ) by norm_num] at h
    linarith
  have hG8_pos : 0 < Real.Gamma (8 / 9 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG8_le : Real.Gamma (8 / 9 : ℝ) ≤ 9 / 8 := by
    have h := Real.Gamma_add_one (show (8 / 9 : ℝ) ≠ 0 by norm_num)
    have h17 : Real.Gamma ((8 / 9 : ℝ) + 1) ≤ 1 :=
      gamma_le_one_of_mem_Icc (by norm_num) (by norm_num)
    linarith
  have hG5_pos : 0 < Real.Gamma (5 / 9 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG5_le : Real.Gamma (5 / 9 : ℝ) ≤ 9 / 5 := by
    have h := Real.Gamma_add_one (show (5 / 9 : ℝ) ≠ 0 by norm_num)
    have h14 : Real.Gamma ((5 / 9 : ℝ) + 1) ≤ 1 :=
      gamma_le_one_of_mem_Icc (by norm_num) (by norm_num)
    linarith
  have hG4_ge : (5 / 3 : ℝ) ≤ Real.Gamma (4 / 9 : ℝ) := by
    have href := Real.Gamma_mul_Gamma_one_sub (4 / 9 : ℝ)
    rw [show (1 : ℝ) - 4 / 9 = 5 / 9 by norm_num] at href
    have hsin_pos : 0 < Real.sin (Real.pi * (4 / 9 : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    have hsin_le : Real.sin (Real.pi * (4 / 9 : ℝ)) ≤ 1 := Real.sin_le_one _
    have hpi_le : Real.pi ≤ Real.pi / Real.sin (Real.pi * (4 / 9 : ℝ)) :=
      (le_div_iff₀ hsin_pos).mpr (by nlinarith)
    have hG4_pos : 0 < Real.Gamma (4 / 9 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hprod : Real.pi ≤ Real.Gamma (4 / 9 : ℝ) * (9 / 5 : ℝ) := by
      calc Real.pi ≤ Real.Gamma (4 / 9 : ℝ) * Real.Gamma (5 / 9 : ℝ) := by linarith
        _ ≤ Real.Gamma (4 / 9 : ℝ) * (9 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left hG5_le hG4_pos.le
    nlinarith
  have hG4_sq : (25 / 9 : ℝ) ≤ Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2 := by
    rw [show (1 - (9 : ℝ)⁻¹) / 2 = (4 / 9 : ℝ) by norm_num]
    nlinarith
  have hquot :
      Real.Gamma (8 / 9 : ℝ) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2 ≤ (9 / 8) / (25 / 9) := by
    have hsq_pos : (0 : ℝ) < Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2 := by linarith
    rw [div_le_div_iff₀ hsq_pos (by norm_num : (0 : ℝ) < 25 / 9)]
    nlinarith
  have hterm :
      -2 * Real.pi * (Real.Gamma (-(9 : ℝ)⁻¹) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2) ≤ 30 := by
    rw [hGm_eq]
    have hrew :
        -2 * Real.pi * (-9 * Real.Gamma (8 / 9 : ℝ) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2) =
          18 * Real.pi * (Real.Gamma (8 / 9 : ℝ) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2) := by
      ring
    rw [hrew]
    nlinarith
  linarith

private lemma main_bound :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro τ hτ hτ_le
  have hsub_ge : (9 / 10 : ℝ) ^ 2 ≤ 1 - (τ * 3) ^ 2 := by nlinarith
  have hsqrt_ge : (9 / 10 : ℝ) ≤ Real.sqrt (1 - (τ * 3) ^ 2) :=
    Real.le_sqrt_of_sq_le hsub_ge
  have hsqrt_pos : 0 < Real.sqrt (1 - (τ * 3) ^ 2) := by linarith
  set u : ℝ := (τ * 3) / Real.sqrt (1 - (τ * 3) ^ 2) with hu_def
  have hu_nonneg : 0 ≤ u := div_nonneg (by linarith) hsqrt_pos.le
  have hu_le : u ≤ 1 / 1000 := by
    rw [hu_def, div_le_iff₀ hsqrt_pos]
    nlinarith
  have hu_poly : u + u ^ 2 ≤ 1001 / 1000000 := by nlinarith
  have hrpow1 : (3 / 2 : ℝ) ^ ((9 : ℝ)⁻¹) ≤ 3 / 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (9 : ℝ)⁻¹ ≤ 1)
  have hrpow1_nonneg : 0 ≤ (3 / 2 : ℝ) ^ ((9 : ℝ)⁻¹) := Real.rpow_nonneg (by norm_num) _
  have hgam := gamma_factor_le
  have hgam_nonneg :
      0 ≤ 2 * Real.pi - 2 * Real.pi * (Real.Gamma (-(9 : ℝ)⁻¹) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2) := by
    have hGm_eq : Real.Gamma (-(9 : ℝ)⁻¹) = -9 * Real.Gamma (8 / 9 : ℝ) := by
      have h := Real.Gamma_add_one (show -(9 : ℝ)⁻¹ ≠ 0 by norm_num)
      rw [show -(9 : ℝ)⁻¹ + 1 = (8 / 9 : ℝ) by norm_num] at h
      linarith
    have hG8_pos : 0 < Real.Gamma (8 / 9 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hsq_nonneg : 0 ≤ Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2 := sq_nonneg _
    have hdiv_nonneg : 0 ≤ Real.Gamma (8 / 9 : ℝ) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2 :=
      div_nonneg hG8_pos.le hsq_nonneg
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    rw [hGm_eq]
    have hrew :
        2 * Real.pi - 2 * Real.pi * (-9 * Real.Gamma (8 / 9 : ℝ) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2) =
          2 * Real.pi + 18 * Real.pi * (Real.Gamma (8 / 9 : ℝ) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2) := by
      ring
    rw [hrew]
    nlinarith
  have hbig_le :
      (2 * Real.pi - 2 * Real.pi * (Real.Gamma (-(9 : ℝ)⁻¹) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2)) *
        (3 / 2 : ℝ) ^ ((9 : ℝ)⁻¹) / (1 - (9 : ℝ)⁻¹) ≤ 65 := by
    have hprod :
        (2 * Real.pi - 2 * Real.pi * (Real.Gamma (-(9 : ℝ)⁻¹) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2)) *
          (3 / 2 : ℝ) ^ ((9 : ℝ)⁻¹) ≤ 38 * (3 / 2 : ℝ) :=
      mul_le_mul hgam hrpow1 hrpow1_nonneg (by norm_num)
    have hden : (1 - (9 : ℝ)⁻¹) = 8 / 9 := by norm_num
    rw [hden]
    linarith
  have hbig_nonneg :
      0 ≤ (2 * Real.pi - 2 * Real.pi * (Real.Gamma (-(9 : ℝ)⁻¹) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2)) *
        (3 / 2 : ℝ) ^ ((9 : ℝ)⁻¹) / (1 - (9 : ℝ)⁻¹) :=
    div_nonneg (mul_nonneg hgam_nonneg hrpow1_nonneg) (by norm_num)
  have hfirst :
      (u + u ^ 2) *
        ((2 * Real.pi - 2 * Real.pi * (Real.Gamma (-(9 : ℝ)⁻¹) / Real.Gamma ((1 - (9 : ℝ)⁻¹) / 2) ^ 2)) *
          (3 / 2 : ℝ) ^ ((9 : ℝ)⁻¹) / (1 - (9 : ℝ)⁻¹)) ≤ (1001 / 1000000 : ℝ) * 65 :=
    mul_le_mul hu_poly hbig_le hbig_nonneg (by norm_num)
  have hrpow2 : (3 : ℝ) ^ (2 + (9 : ℝ)⁻¹) ≤ 27 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (2 + (9 : ℝ)⁻¹) ≤ 3)
    have h3 : (3 : ℝ) ^ (3 : ℝ) = 27 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  have hsecond :
      (1 + (9 : ℝ)⁻¹) * τ ^ 2 * (3 : ℝ) ^ (2 + (9 : ℝ)⁻¹) / (2 + (9 : ℝ)⁻¹) ≤ 1 / 1000 := by
    have hτ2 : τ ^ 2 ≤ (1 / 3390 : ℝ) ^ 2 := by nlinarith
    have hprod2 : (1 + (9 : ℝ)⁻¹) * τ ^ 2 * (3 : ℝ) ^ (2 + (9 : ℝ)⁻¹) ≤
        (1 + (9 : ℝ)⁻¹) * (1 / 3390 : ℝ) ^ 2 * 27 := by
      have h1 : (1 + (9 : ℝ)⁻¹) * τ ^ 2 ≤ (1 + (9 : ℝ)⁻¹) * (1 / 3390 : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul h1 hrpow2 (Real.rpow_nonneg (by norm_num) _) (by positivity)
    have hden2 : (2 + (9 : ℝ)⁻¹) = (19 / 9 : ℝ) := by norm_num
    rw [hden2]
    linarith
  linarith

end Erdos114Deg9NumH3

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
  Erdos114Deg9NumH3.main_bound
