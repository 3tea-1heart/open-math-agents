import OMAReductions.R_oeis_a227864_R1_H2_R3

/-!
Split H2 by p ≤ 10 vs 10 < p.
-/

namespace OMA.R_oeis_a227864_R1_H2_R3_H2_R1

open OMA.S_oeis_a227864

def H1 : Prop :=
  ∀ (p : Nat), p ≤ 10 → 8192 < p → p.Prime → p % 4 = 3 →
    (∀ b : Nat, p < b → b ≤ p^2 → ¬((p^2 % b)*b + p^2/b).Prime) →
    ∃ b : Nat, 2 ≤ b ∧ b ≤ p ∧ (reversal b (p^2)).Prime

def H2 : Prop :=
  ∀ (p : Nat), 10 < p → 8192 < p → p.Prime → p % 4 = 3 →
    (∀ b : Nat, p < b → b ≤ p^2 → ¬((p^2 % b)*b + p^2/b).Prime) →
    ∃ b : Nat, 2 ≤ b ∧ b ≤ p ∧ (reversal b (p^2)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a227864_R1_H2_R3.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 10
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a227864_R1_H2_R3_H2_R1
