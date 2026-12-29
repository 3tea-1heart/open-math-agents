import OMAReductions.R_mo_417511_R1_H2_R1_H2_R1

/-!
Refine H2 at q = 600.
-/

namespace OMA.R_mo_417511_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q r : ℕ, 300 < q → q ≤ 600 → q.Prime → r.Prime → Odd q → q < r → r < q ^ 2 →
    ∃ p : ℕ, p.Prime ∧ (q - 1) * r < p ∧ p < q * r

def H2 : Prop :=
  ∀ q r : ℕ, 600 < q → q.Prime → r.Prime → Odd q → q < r → r < q ^ 2 →
    ∃ p : ℕ, p.Prime ∧ (q - 1) * r < p ∧ p < q * r

theorem main : H1 → H2 → OMA.R_mo_417511_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q r hlo
  by_cases h : q ≤ 600
  · exact h1 q r hlo h
  · exact h2 q r (Nat.lt_of_not_ge h)

end OMA.R_mo_417511_R1_H2_R1_H2_R1_H2_R1
