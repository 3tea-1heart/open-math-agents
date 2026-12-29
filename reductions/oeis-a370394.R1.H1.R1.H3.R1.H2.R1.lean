import OMAReductions.R_oeis_a370394_R1_H1_R1_H3_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a370394_R1_H1_R1_H3_R1_H2_R1

open OMA.S_oeis_a370394

def H1 : Prop :=
  ∀ q : Nat, q ≤ 300 → (q % 81 = 16 ∨ q % 81 = 52 ∨ q % 81 = 67 ∨ q % 81 = 73) →
    ∃ k : Nat, f^[k] (4374*q + 4275) < 4374*q + 4275

def H2 : Prop :=
  ∀ q : Nat, 300 < q → (q % 81 = 16 ∨ q % 81 = 52 ∨ q % 81 = 67 ∨ q % 81 = 73) →
    ∃ k : Nat, f^[k] (4374*q + 4275) < 4374*q + 4275

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 q
  by_cases h : q ≤ 300
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a370394_R1_H1_R1_H3_R1_H2_R1
