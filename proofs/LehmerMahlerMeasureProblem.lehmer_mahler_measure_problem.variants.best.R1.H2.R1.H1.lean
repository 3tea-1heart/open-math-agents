import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R1_H2_R1

/-
Proof of `LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.best.R1.H2.R1.H1`:
Strong Lehmer's conjecture for all even-degree self-reciprocal monic irreducible polynomials
`p : ℤ[X]` of degree `2 ≤ p.natDegree ≤ 3` (hence degree `2`, `p = X^2 + a X + 1`).

For `|a| ≤ 2`, both complex roots lie on the unit circle, giving `M(p) = 1`, contradicting
`1 < M(p)`. For `|a| ≥ 3`, the quadratic factors over `ℝ` as `(X - r₁)(X - r₂)` with
`|r₁| = (|a| + √(a^2 - 4)) / 2 ≥ (3 + √5) / 2 > 2 > 6 / 5 ≥ M(lehmerPolynomial)`.
-/

namespace OMA.P_Lehmer_H2_R1_H1

open Polynomial
open OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R1

private lemma mahlerMeasure_quad_unit {w : ℝ} (hw : |w| ≤ 2) :
    (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X]).mahlerMeasure = 1 := by
  let s : ℝ := Real.sqrt (4 - w ^ 2)
  have hs_nonneg : 0 ≤ 4 - w ^ 2 := by nlinarith [abs_le.mp hw]
  have hs_sq : s ^ 2 = 4 - w ^ 2 := Real.sq_sqrt hs_nonneg
  let α : ℂ := ((w / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
  let β : ℂ := ((w / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I
  have hsum : α + β = (w : ℂ) := by simp only [α, β]; push_cast; ring
  have hprod : α * β = 1 := by
    have h1 : α * β = (((w / 2) ^ 2 + (s / 2) ^ 2 : ℝ) : ℂ) := by
      simp only [α, β]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [h1]
    exact_mod_cast (show (w / 2) ^ 2 + (s / 2) ^ 2 = 1 by linarith [hs_sq])
  have hfac : (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X]) = (X - C α) * (X - C β) := by
    calc (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X])
        = X ^ 2 - C (α + β) * X + C (α * β) := by rw [hsum, hprod, map_one]
      _ = (X - C α) * (X - C β) := by simp only [map_add, map_mul]; ring
  have hnorm_α : ‖α‖ = 1 := by
    have hnsq : Complex.normSq α = 1 := by
      have hid : α = ⟨w / 2, s / 2⟩ := by apply Complex.ext <;> simp [α]
      rw [hid, Complex.normSq_mk]; linarith [hs_sq]
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  have hnorm_β : ‖β‖ = 1 := by
    have hnsq : Complex.normSq β = 1 := by
      have hid : β = ⟨w / 2, -(s / 2)⟩ := by apply Complex.ext <;> simp [β]
      rw [hid, Complex.normSq_mk]; linarith [hs_sq]
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
    Polynomial.mahlerMeasure_X_sub_C, hnorm_α, hnorm_β]
  norm_num

private lemma mahlerMeasure_quad_ge_two {w : ℝ} (hw : 3 ≤ |w|) :
    (2 : ℝ) ≤ (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X]).mahlerMeasure := by
  let u : ℝ := |w|
  have hu3 : 3 ≤ u := hw
  let s : ℝ := Real.sqrt (u ^ 2 - 4)
  have hs_nonneg : 0 ≤ u ^ 2 - 4 := by nlinarith
  have hs_sq : s ^ 2 = u ^ 2 - 4 := Real.sq_sqrt hs_nonneg
  have hs_ge1 : 1 ≤ s := by
    rw [Real.le_sqrt (by norm_num) hs_nonneg]; nlinarith
  let r₁ : ℝ := (u + s) / 2
  let r₂ : ℝ := (u - s) / 2
  have hr₁_ge2 : 2 ≤ r₁ := by dsimp only [r₁]; linarith
  have hr_prod : r₁ * r₂ = 1 := by dsimp only [r₁, r₂]; linarith [hs_sq]
  have hr₂_pos : 0 < r₂ := by nlinarith
  have hr₂_le1 : r₂ ≤ 1 := by nlinarith
  let ε : ℝ := if 0 ≤ w then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by
    dsimp only [ε]; split_ifs <;> norm_num
  have hε_abs : |ε| = 1 := by
    dsimp only [ε]; split_ifs <;> norm_num
  have hε_u : ε * u = w := by
    dsimp only [ε, u]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [abs_of_neg h]; ring
  let z₁ : ℝ := ε * r₁
  let z₂ : ℝ := ε * r₂
  have hz_sum : z₁ + z₂ = w := by
    dsimp only [z₁, z₂, r₁, r₂]; rw [← mul_add]; linarith [hε_u]
  have hz_prod : z₁ * z₂ = 1 := by
    dsimp only [z₁, z₂]
    calc (ε * r₁) * (ε * r₂) = ε ^ 2 * (r₁ * r₂) := by ring
      _ = 1 := by rw [hε_sq, hr_prod, mul_one]
  have hfac : (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X]) = (X - C (z₁ : ℂ)) * (X - C (z₂ : ℂ)) := by
    have hsumC : (z₁ : ℂ) + (z₂ : ℂ) = (w : ℂ) := by exact_mod_cast hz_sum
    have hmulC : (z₁ : ℂ) * (z₂ : ℂ) = 1 := by exact_mod_cast hz_prod
    calc (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X])
        = X ^ 2 - C ((z₁ : ℂ) + (z₂ : ℂ)) * X + C ((z₁ : ℂ) * (z₂ : ℂ)) := by
          rw [hsumC, hmulC, map_one]
      _ = (X - C (z₁ : ℂ)) * (X - C (z₂ : ℂ)) := by simp only [map_add, map_mul]; ring
  have hz₁_abs : |z₁| = r₁ := by
    dsimp only [z₁]; rw [abs_mul, hε_abs, one_mul, abs_of_pos (by linarith)]
  have hz₂_abs : |z₂| = r₂ := by
    dsimp only [z₂]; rw [abs_mul, hε_abs, one_mul, abs_of_pos hr₂_pos]
  rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
    Polynomial.mahlerMeasure_X_sub_C, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, hz₁_abs, hz₂_abs,
    max_eq_right (by linarith : (1 : ℝ) ≤ r₁), max_eq_left hr₂_le1, mul_one]
  exact hr₁_ge2

theorem main_proof :
    OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R1_H2_R1.H1 := by
  intro p hdeg_le3 hmonic _ heven hdeg_ge2 _ hgt1 hrev
  have hdeg2 : p.natDegree = 2 := by
    obtain ⟨k, hk⟩ := heven; omega
  have hc2 : p.coeff 2 = 1 := by
    rw [← hdeg2]; exact hmonic.leadingCoeff
  have hc0 : p.coeff 0 = 1 := by
    have h0 := Polynomial.coeff_reverse p 2
    rw [hrev, hdeg2] at h0
    have hrev2 : revAt 2 2 = 0 := by decide
    rw [hrev2] at h0
    linarith [hc2]
  have hp_eq : p = X ^ 2 + C (p.coeff 1) * X + 1 := by
    ext k
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
    match k with
    | 0 => simp [hc0]
    | 1 => simp
    | 2 => simp [hc2]
    | n + 3 =>
      have h0 : p.coeff (n + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  let a : ℤ := p.coeff 1
  let w : ℝ := -(a : ℝ)
  have hmap : p.map (Int.castRingHom ℂ) = (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X]) := by
    rw [hp_eq]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_one, Int.coe_castRingHom]
    have hwC : (w : ℂ) = -((a : ℤ) : ℂ) := by dsimp only [w]; push_cast; ring
    rw [hwC, map_neg, neg_mul, sub_neg_eq_add]
  have hm_eq : LehmerMahlerMeasureProblem.mahlerMeasureZ p =
      (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X]).mahlerMeasure := by
    rw [bridge, hmap]
  have ha_ge3 : 3 ≤ |a| := by
    by_contra! hlt
    have hle2 : |a| ≤ 2 := by omega
    have hw_le2 : |w| ≤ 2 := by
      dsimp only [w]; rw [abs_neg]; exact_mod_cast hle2
    rw [hm_eq, mahlerMeasure_quad_unit hw_le2] at hgt1
    linarith
  have hw_ge3 : 3 ≤ |w| := by
    dsimp only [w]; rw [abs_neg]; exact_mod_cast ha_ge3
  have hp_ge2 : (2 : ℝ) ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ p := by
    rw [hm_eq]; exact mahlerMeasure_quad_ge_two hw_ge3
  have hlehmer := lehmerPolynomial_le_six_fifths
  linarith

end OMA.P_Lehmer_H2_R1_H1

theorem OMA.solution :
    OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R1_H2_R1.H1 :=
  OMA.P_Lehmer_H2_R1_H1.main_proof
