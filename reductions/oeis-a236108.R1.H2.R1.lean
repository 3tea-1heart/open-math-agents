import OMAReductions.R_oeis_a236108_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a236108_R1_H2_R1

open OMA.S_oeis_a236108

def H1 : Prop :=
  ∀ p q r : ℕ, p ≤ 300 → p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ¬ (IsPartNum p ∧ IsPartNum q ∧ IsPartNum r ∧
      IsPartNum (p * q) ∧ IsPartNum (p * r) ∧ IsPartNum (q * r))

def H2 : Prop :=
  ∀ p q r : ℕ, 300 < p → p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ¬ (IsPartNum p ∧ IsPartNum q ∧ IsPartNum r ∧
      IsPartNum (p * q) ∧ IsPartNum (p * r) ∧ IsPartNum (q * r))

theorem main : H1 → H2 → OMA.R_oeis_a236108_R1.H2 := by
  intro h1 h2 p q r
  by_cases h : p ≤ 300
  · exact h1 p q r h
  · exact h2 p q r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a236108_R1_H2_R1
