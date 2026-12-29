import OMAReductions.R_oeis_a303255_R1_H2_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_oeis_a303255_R1_H2_R1_H2_R1

open OMA.S_oeis_a303255

def H1 : Prop :=
  ∀ m p : ℕ, 300 < m → m ≤ 600 → m % 4 = 3 → 1 ≤ p → collatz^[p] m ≠ m

def H2 : Prop :=
  ∀ m p : ℕ, 600 < m → m % 4 = 3 → 1 ≤ p → collatz^[p] m ≠ m

theorem main : H1 → H2 → OMA.R_oeis_a303255_R1_H2_R1.H2 := by
  intro h1 h2 m p hlo
  by_cases h : m ≤ 600
  · exact h1 m p hlo h
  · exact h2 m p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a303255_R1_H2_R1_H2_R1
