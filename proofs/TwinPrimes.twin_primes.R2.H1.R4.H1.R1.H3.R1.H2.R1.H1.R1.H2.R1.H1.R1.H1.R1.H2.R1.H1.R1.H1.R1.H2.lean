import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Proof of `TwinPrimes.twin_primes.R2.H1.R4.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2`.

Since `h x t` vanishes outside `[1/2048, 48]` and satisfies `0 ≤ h x t ≤ 48^5 / 120` for
`t ∈ [0, 64]`, the integral `D t s` restricts to `[1/2048, 48]` with uniformly bounded norm
`‖D t s‖ ≤ K`. For each `i ∈ range I`, at most one `j ∈ range J` satisfies `A + i = B + j`,
so the double sum has norm at most `I * K`.
-/

open Finset Real MeasureTheory
open scoped BigOperators Classical

theorem OMA.solution :
    OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  set h : ℝ → ℝ → ℝ := fun x t =>
    smoothTransition (2048 * x - 1) * smoothTransition (2 - x / 24) * max (x - t) 0 ^ 5 / 120
  set D : ℝ → ℝ → ℂ := fun t s => ∫ x in Set.Ioi (0 : ℝ), ((h x t * h x s / x ^ 2 : ℝ) : ℂ)
  set M : ℝ := ((48 : ℝ) ^ 5 / 120) ^ 2 * 2048 ^ 2
  set K : ℝ := 48 * M
  refine ⟨K, by positivity, ?_⟩
  intro A B I J t s ht hs
  have hD_le : ‖D t s‖ ≤ K := by
    have hsub : Set.Icc (1 / 2048 : ℝ) 48 ⊆ Set.Ioi (0 : ℝ) := by
      intro x hx
      rw [Set.mem_Ioi]
      linarith [hx.1]
    have hzero : ∀ x ∈ Set.Ioi (0 : ℝ) \ Set.Icc (1 / 2048 : ℝ) 48,
        ((h x t * h x s / x ^ 2 : ℝ) : ℂ) = 0 := by
      intro x hx
      have hnot : ¬((1 / 2048 : ℝ) ≤ x ∧ x ≤ 48) := hx.2
      have hht : h x t = 0 := by
        rcases lt_or_ge x (1 / 2048 : ℝ) with hlo | hge
        · have h1 : smoothTransition (2048 * x - 1) = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith)
          simp only [h, h1, zero_mul, zero_div]
        · have hhi : 48 < x := lt_of_not_ge (fun hle => hnot ⟨hge, hle⟩)
          have h2 : smoothTransition (2 - x / 24) = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith)
          simp only [h, h2, mul_zero, zero_mul, zero_div]
      simp only [hht, zero_mul, zero_div, Complex.ofReal_zero]
    have heq_int :
        D t s = ∫ x in Set.Icc (1 / 2048 : ℝ) 48, ((h x t * h x s / x ^ 2 : ℝ) : ℂ) := by
      dsimp only [D]
      exact MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        measurableSet_Ioi.nullMeasurableSet hsub (Filter.Eventually.of_forall hzero)
    rw [heq_int]
    have hmeas_lt : volume (Set.Icc (1 / 2048 : ℝ) 48) < ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hpt : ∀ x ∈ Set.Icc (1 / 2048 : ℝ) 48,
        ‖((h x t * h x s / x ^ 2 : ℝ) : ℂ)‖ ≤ M := by
      intro x hx
      have hx1 : (1 / 2048 : ℝ) ≤ x := hx.1
      have hx2 : x ≤ 48 := hx.2
      have hbound : ∀ u ∈ Set.Icc (0 : ℝ) 64, 0 ≤ h x u ∧ h x u ≤ 48 ^ 5 / 120 := by
        intro u hu
        have hs1_nn : 0 ≤ smoothTransition (2048 * x - 1) := Real.smoothTransition.nonneg _
        have hs1_le : smoothTransition (2048 * x - 1) ≤ 1 := Real.smoothTransition.le_one _
        have hs2_nn : 0 ≤ smoothTransition (2 - x / 24) := Real.smoothTransition.nonneg _
        have hs2_le : smoothTransition (2 - x / 24) ≤ 1 := Real.smoothTransition.le_one _
        have hm_nn : 0 ≤ max (x - u) 0 := le_max_right _ _
        have hm_le : max (x - u) 0 ≤ 48 := max_le (by linarith [hu.1]) (by norm_num)
        constructor
        · dsimp only [h]
          positivity
        · dsimp only [h]
          have hp1 : smoothTransition (2048 * x - 1) * smoothTransition (2 - x / 24) ≤ 1 := by
            nlinarith
          have hp2 : max (x - u) 0 ^ 5 ≤ 48 ^ 5 := pow_le_pow_left₀ hm_nn hm_le 5
          have hp3 :
              smoothTransition (2048 * x - 1) * smoothTransition (2 - x / 24) * max (x - u) 0 ^ 5 ≤
                1 * 48 ^ 5 :=
            mul_le_mul hp1 hp2 (pow_nonneg hm_nn 5) (by norm_num)
          linarith
      have hbt := hbound t ht
      have hbs := hbound s hs
      have hval_nn : 0 ≤ h x t * h x s / x ^ 2 := div_nonneg (mul_nonneg hbt.1 hbs.1) (sq_nonneg x)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hval_nn]
      have hxsq : (1 / 2048 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
      have hinv : 1 / x ^ 2 ≤ 2048 ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hprod : h x t * h x s ≤ ((48 : ℝ) ^ 5 / 120) ^ 2 := by
        rw [sq]
        exact mul_le_mul hbt.2 hbs.2 hbs.1 (by positivity)
      calc
        h x t * h x s / x ^ 2 = (h x t * h x s) * (1 / x ^ 2) := by ring
        _ ≤ ((48 : ℝ) ^ 5 / 120) ^ 2 * 2048 ^ 2 :=
          mul_le_mul hprod hinv (by positivity) (by positivity)
    have hint_le :
        ‖∫ x in Set.Icc (1 / 2048 : ℝ) 48, ((h x t * h x s / x ^ 2 : ℝ) : ℂ)‖ ≤
          M * (volume (Set.Icc (1 / 2048 : ℝ) 48)).toReal :=
      MeasureTheory.norm_setIntegral_le_of_norm_le_const hmeas_lt hpt
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at hint_le
    have hM_nn : 0 ≤ M := by positivity
    nlinarith
  calc
    ‖∑ i ∈ range I, ∑ j ∈ range J, if A + (i : ℤ) = B + (j : ℤ) then D t s else 0‖
        ≤ ∑ i ∈ range I, ‖∑ j ∈ range J, if A + (i : ℤ) = B + (j : ℤ) then D t s else 0‖ :=
      norm_sum_le (range I) _
    _ ≤ ∑ _i ∈ range I, K := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
      have hcard : ((range J).filter fun j : ℕ => A + (i : ℤ) = B + (j : ℤ)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
        have h1 : A + (i : ℤ) = B + (j₁ : ℤ) := (mem_filter.mp hj₁).2
        have h2 : A + (i : ℤ) = B + (j₂ : ℤ) := (mem_filter.mp hj₂).2
        omega
      have hcardR : (((range J).filter fun j : ℕ => A + (i : ℤ) = B + (j : ℤ)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      calc
        (((range J).filter fun j : ℕ => A + (i : ℤ) = B + (j : ℤ)).card : ℝ) * ‖D t s‖
            ≤ 1 * K := mul_le_mul hcardR hD_le (norm_nonneg _) (by norm_num)
        _ = K := one_mul K
    _ = (I : ℝ) * K := by
      rw [sum_const, card_range, nsmul_eq_mul]
