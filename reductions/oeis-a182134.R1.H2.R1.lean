import OMAReductions.R_oeis_a182134_R1
import Mathlib

open OMA.S_oeis_a182134

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a182134_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 16 ≤ n → nthPrime (n+2)^n < nthPrime n^(n+1) → nthPrime n^(n+1) ≤ nthPrime (n+3)^n → n = 16 → nthPrime (n+3)^(n+1) < nthPrime (n+1)^(n+2)
def H2 : Prop := ∀ n : ℕ, 16 ≤ n → nthPrime (n+2)^n < nthPrime n^(n+1) → nthPrime n^(n+1) ≤ nthPrime (n+3)^n → n ≠ 16 → nthPrime (n+3)^(n+1) < nthPrime (n+1)^(n+2)
theorem main : H1 → H2 → OMA.R_oeis_a182134_R1.H2 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  by_cases h : n = 16
  · exact hA n h1 h2 h3 h
  · exact hB n h1 h2 h3 h
end OMA.R_oeis_a182134_R1_H2_R1
