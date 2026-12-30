import OMAReductions.R_oeis_a281292_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a281292_R1_H2_R1_H2_R1

open OMA.S_oeis_a281292

def H1 : Prop :=
  ∀ k : Nat, k ≤ 300 → 251 ≤ k → ∃ d : Nat, d < k ∧ (k ^ 2 + d ^ 2).Prime

def H2 : Prop :=
  ∀ k : Nat, 300 < k → 251 ≤ k → ∃ d : Nat, d < k ∧ (k ^ 2 + d ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a281292_R1_H2_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a281292_R1_H2_R1_H2_R1
