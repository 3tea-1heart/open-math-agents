import OMAReductions.R_oeis_a353639_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a353639_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353639
open scoped BigOperators

def H1 : Prop :=
  ∀ n e : ℕ, 300 < n → n ≤ 600 → Odd n → 166 ≤ n.primeFactors.card → 3 ≤ e → sigma n ≠ 2 ^ e * n

def H2 : Prop :=
  ∀ n e : ℕ, 600 < n → Odd n → 166 ≤ n.primeFactors.card → 3 ≤ e → sigma n ≠ 2 ^ e * n

theorem main : H1 → H2 → OMA.R_oeis_a353639_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n e hlo
  by_cases h : n ≤ 600
  · exact h1 n e hlo h
  · exact h2 n e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a353639_R1_H2_R1_H2_R1_H2_R1
