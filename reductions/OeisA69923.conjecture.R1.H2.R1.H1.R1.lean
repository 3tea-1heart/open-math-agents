import OMAReductions.R_OeisA69923_conjecture_R1_H2_R1
import Mathlib

open scoped BigOperators

/-! Split at the least admissible value. -/

namespace OMA.R_OeisA69923_conjecture_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 250 < n → n = 251 → 0 < ∑ m ∈ Finset.Ioc (2 ^ n) (2 ^ n + Nat.nth Nat.Prime (n - 1)), ArithmeticFunction.vonMangoldt m
def H2 : Prop := ∀ n : ℕ, 250 < n → n ≠ 251 → 0 < ∑ m ∈ Finset.Ioc (2 ^ n) (2 ^ n + Nat.nth Nat.Prime (n - 1)), ArithmeticFunction.vonMangoldt m
theorem main : H1 → H2 → OMA.R_OeisA69923_conjecture_R1_H2_R1.H1 := by
  intro hA hB n
  intro h1
  by_cases h : n = 251
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_OeisA69923_conjecture_R1_H2_R1_H1_R1
