import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2_H2_R1

def H1 : Prop := ∀ n : ℕ, n % 4 = 3 → 9 ≤ n → ¬ n.Prime → n = 9 → n ∈ Erdos10.sumPrimeAndTwoPows 3
def H2 : Prop := ∀ n : ℕ, n % 4 = 3 → 9 ≤ n → ¬ n.Prime → n ≠ 9 → n ∈ Erdos10.sumPrimeAndTwoPows 3
theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2.H2 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  by_cases h : n = 9
  · exact hA n h1 h2 h3 h
  · exact hB n h1 h2 h3 h
end OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2_H2_R1
