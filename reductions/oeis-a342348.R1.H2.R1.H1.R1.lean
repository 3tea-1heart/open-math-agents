import OMAReductions.R_oeis_a342348_R1_H2_R1

/-!
Split H1 by q ≤ 10 vs 10 < q.
-/

namespace OMA.R_oeis_a342348_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (q r : Nat), q ≤ 10 → r ∈ ([1, 801, 1011, 1731, 1801, 2611, 3531, 3601,
      3801, 4411, 5131, 5601, 6211, 6931, 7401, 8001,
      8011, 8211, 8731, 9201, 9801, 10011, 10531, 10731,
      10801, 11601, 11811, 12531] : List Nat) →
    10^100 ≤ 12600*q+r →
    ¬ ∀ b : Nat, 5 ≤ b → b ≤ 10 → ∀ k : Nat, ((12600*q+r) / b^k) % b ≤ 3

def H2 : Prop :=
  ∀ (q r : Nat), 10 < q → r ∈ ([1, 801, 1011, 1731, 1801, 2611, 3531, 3601,
      3801, 4411, 5131, 5601, 6211, 6931, 7401, 8001,
      8011, 8211, 8731, 9201, 9801, 10011, 10531, 10731,
      10801, 11601, 11811, 12531] : List Nat) →
    10^100 ≤ 12600*q+r →
    ¬ ∀ b : Nat, 5 ≤ b → b ≤ 10 → ∀ k : Nat, ((12600*q+r) / b^k) % b ≤ 3

theorem main : H1 → H2 → OMA.R_oeis_a342348_R1_H2_R1.H1 := by
  intro h1 h2 q r
  by_cases h : q ≤ 10
  · exact h1 q r h
  · exact h2 q r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a342348_R1_H2_R1_H1_R1
