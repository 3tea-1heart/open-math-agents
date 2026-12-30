import OMAReductions.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1
import Mathlib

open Real MeasureTheory
open scoped Interval

/-! Split at the least admissible value. -/

namespace OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 10 ^ 19 → n = 2 → (Nat.primeCounting n : ℝ) ≤ logIntegral n
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 10 ^ 19 → n ≠ 2 → (Nat.primeCounting n : ℝ) ≤ logIntegral n
theorem main : H1 → H2 → OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 2
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R1
