import OMAReductions.R_oeis_a004642_R1_H2_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a004642_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 1457 < n → n % 1458 ∈ [15, 45, 101, 135, 143, 153, 155, 159, 263, 267, 269, 299, 305, 315, 317, 393] → n = 1458 → 0 ∈ Nat.digits 3 (2 ^ n)
def H2 : Prop := ∀ n : ℕ, 1457 < n → n % 1458 ∈ [15, 45, 101, 135, 143, 153, 155, 159, 263, 267, 269, 299, 305, 315, 317, 393] → n ≠ 1458 → 0 ∈ Nat.digits 3 (2 ^ n)
theorem main : H1 → H2 → OMA.R_oeis_a004642_R1_H2_R1.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 1458
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_oeis_a004642_R1_H2_R1_H1_R1
