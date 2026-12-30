import OMAReductions.R_oeis_a091590_R1_H2_R1_H2_R1

-- Proof of oeis-a091590.R1.H2.R1.H2.R1.H1
-- Telescope f m - f 0 = sum_{j < m} (f (j+1) - f j). Each term x - min x T
-- is nonnegative and satisfies (x - min x T) * T <= x^2 for all T >= 0
-- (trivially for x <= T, and since x^2 - T*x + T^2 >= 0 for T < x).

open Finset

theorem OMA.solution : OMA.R_oeis_a091590_R1_H2_R1_H2_R1.H1 := by
  intro m f T hT
  by_cases hm : m = 0
  · subst hm
    simp
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have htel : f m - f 0 = ∑ j ∈ range m, (f (j + 1) - f j) :=
    (Finset.sum_range_sub f m).symm
  have hdiff : (f m - f 0) / (m : ℝ) - (∑ j ∈ range m, min (f (j + 1) - f j) T) / (m : ℝ) =
      (∑ j ∈ range m, ((f (j + 1) - f j) - min (f (j + 1) - f j) T)) / (m : ℝ) := by
    rw [htel, ← sub_div, ← Finset.sum_sub_distrib]
  rw [hdiff]
  have hnn : 0 ≤ ∑ j ∈ range m, ((f (j + 1) - f j) - min (f (j + 1) - f j) T) :=
    Finset.sum_nonneg fun j _ => sub_nonneg.mpr (min_le_left _ _)
  rw [abs_of_nonneg (div_nonneg hnn hm_pos.le)]
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hm_pos.le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  let x := f (j + 1) - f j
  change (x - min x T) * T ≤ x ^ 2
  by_cases hle : x ≤ T
  · rw [min_eq_left hle, sub_self, zero_mul]
    exact sq_nonneg x
  · rw [min_eq_right (le_of_not_ge hle)]
    nlinarith [sq_nonneg (x - T)]
