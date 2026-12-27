import OMAReductions.R_oeis_a117149_R1

/-!
Split H2 at p = 10300.
-/

namespace OMA.R_oeis_a117149_R1_H2_R1

open OMA.S_oeis_a117149

def H1 : Prop :=
  ∀ p : ℕ, 10000 < p → p ≤ 10300 → traj p ≠ 4

def H2 : Prop :=
  ∀ p : ℕ, 10300 < p → traj p ≠ 4

theorem main : H1 → H2 → OMA.R_oeis_a117149_R1.H2 := by
  intro h1 h2 p hn
  by_cases h : p ≤ 10300
  · exact h1 p hn h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a117149_R1_H2_R1
