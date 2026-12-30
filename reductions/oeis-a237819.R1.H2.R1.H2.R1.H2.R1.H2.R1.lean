import OMAReductions.R_oeis_a237819_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at q = 600.
-/

namespace OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q r : ℕ, 300 < q → q ≤ 600 → 53 ≤ q → q.Prime → (2*q+1).Prime → q < r →
    r.Prime → (2*r+1).Prime →
    (∀ t : ℕ, q < t → t < r → t.Prime → ¬(2*t+1).Prime) →
    ∀ m : ℕ, 2 ≤ m → m+q^2 < r^2+2 →
      ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ m ≤ p+2*q

def H2 : Prop :=
  ∀ q r : ℕ, 600 < q → 53 ≤ q → q.Prime → (2*q+1).Prime → q < r →
    r.Prime → (2*r+1).Prime →
    (∀ t : ℕ, q < t → t < r → t.Prime → ¬(2*t+1).Prime) →
    ∀ m : ℕ, 2 ≤ m → m+q^2 < r^2+2 →
      ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ m ≤ p+2*q

theorem main : H1 → H2 → OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q r hlo
  by_cases h : q ≤ 600
  · exact h1 q r hlo h
  · exact h2 q r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H2_R1_H2_R1
