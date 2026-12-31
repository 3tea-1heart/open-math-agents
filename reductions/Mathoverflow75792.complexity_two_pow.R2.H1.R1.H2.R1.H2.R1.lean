import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1
import Mathlib

open Mathoverflow75792

/-! Split at the least admissible value. -/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 45 ≤ n → n ≤ 126 → n = 45 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k
def H2 : Prop := ∀ n : ℕ, 45 ≤ n → n ≤ 126 → n ≠ 45 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k
theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1.H2 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 45
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1
