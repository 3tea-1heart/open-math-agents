import OMAReductions.R_oeis_a281292_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a281292_R1_H2_R1_H1_R1

open OMA.S_oeis_a281292

def H1 : Prop :=
  ∀ k : Nat, k ≤ 300 → 250 ≤ k → ∃ a : Nat, a ≤ k ∧ (a ^ 2 + (2 * k + 1 - a) ^ 2).Prime

def H2 : Prop :=
  ∀ k : Nat, 300 < k → 250 ≤ k → ∃ a : Nat, a ≤ k ∧ (a ^ 2 + (2 * k + 1 - a) ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a281292_R1_H2_R1.H1 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a281292_R1_H2_R1_H1_R1
