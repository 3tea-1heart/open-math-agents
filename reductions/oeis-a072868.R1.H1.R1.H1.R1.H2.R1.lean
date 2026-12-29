import OMAReductions.R_oeis_a072868_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a072868_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ k s : ℕ, 300 < k → k ≤ 600 → 1 ≤ k → Odd k → Odd s → sigma 1 k - k = s ^ 2 → sigma 1 (s ^ 2) ≠ k

def H2 : Prop :=
  ∀ k s : ℕ, 600 < k → 1 ≤ k → Odd k → Odd s → sigma 1 k - k = s ^ 2 → sigma 1 (s ^ 2) ≠ k

theorem main : H1 → H2 → OMA.R_oeis_a072868_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k s hlo
  by_cases h : k ≤ 600
  · exact h1 k s hlo h
  · exact h2 k s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a072868_R1_H1_R1_H1_R1_H2_R1
