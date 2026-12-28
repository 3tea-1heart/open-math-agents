import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 10000000 < n → n = 10000001 → ((∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p < 23) → n = 11859211) ∧ ((∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p < 101) → n ≤ 9591468737351909376)
def H2 : Prop := ∀ n : ℕ, 10000000 < n → n ≠ 10000001 → ((∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p < 23) → n = 11859211) ∧ ((∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p < 101) → n ≤ 9591468737351909376)
theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1.H1 := by
  intro hA hB n
  intro h1
  by_cases h : n = 10000001
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1_H1_R1
