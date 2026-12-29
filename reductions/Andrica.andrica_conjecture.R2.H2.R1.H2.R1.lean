import OMAReductions.R_Andrica_andrica_conjecture_R2_H2_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_Andrica_andrica_conjecture_R2_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 50 ≤ n → n = 50 → ((n + 1).nth Nat.Prime - n.nth Nat.Prime - 1) ^ 2 < 4 * n.nth Nat.Prime
def H2 : Prop := ∀ n : ℕ, 50 ≤ n → n ≠ 50 → ((n + 1).nth Nat.Prime - n.nth Nat.Prime - 1) ^ 2 < 4 * n.nth Nat.Prime
theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R2_H2_R1.H2 := by
  intro hA hB n
  intro h1
  by_cases h : n = 50
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_Andrica_andrica_conjecture_R2_H2_R1_H2_R1
