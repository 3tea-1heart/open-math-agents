import OMAReductions.R_oeis_a128378_R1_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a128378_R1_H2_R1_H2_R1

open PowerSeries

def H1 : Prop :=
  ∀ k n : ℕ, 300 < k → k ≤ 600 → 25 ≤ k → 6 ≤ n → OMA.S_oeis_a128378.S k n ≠ 0

def H2 : Prop :=
  ∀ k n : ℕ, 600 < k → 25 ≤ k → 6 ≤ n → OMA.S_oeis_a128378.S k n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a128378_R1_H2_R1.H2 := by
  intro h1 h2 k n hlo
  by_cases h : k ≤ 600
  · exact h1 k n hlo h
  · exact h2 k n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a128378_R1_H2_R1_H2_R1
