import OMAReductions.R_oeis_a227938_R1_H2_R1

/-!
Split H1 at N = 300.
-/

namespace OMA.R_oeis_a227938_R1_H2_R1_H1_R1

open OMA.S_oeis_a227938
open Classical in
open Classical in

def H1 : Prop :=
  ∀ N : Nat, N ≤ 300 → ∃ z : Nat, N < z ∧ IsSophieGermain (6 * z - 1)

open Classical in

def H2 : Prop :=
  ∀ N : Nat, 300 < N → ∃ z : Nat, N < z ∧ IsSophieGermain (6 * z - 1)

open Classical in

theorem main : H1 → H2 → OMA.R_oeis_a227938_R1_H2_R1.H1 := by
  intro h1 h2 N
  by_cases h : N ≤ 300
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_oeis_a227938_R1_H2_R1_H1_R1
