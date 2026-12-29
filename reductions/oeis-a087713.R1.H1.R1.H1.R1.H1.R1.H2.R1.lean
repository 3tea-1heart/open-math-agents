import OMAReductions.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a087713

def H1 : Prop :=
  ∀ p q : ℕ, 300 < p → p ≤ 600 → p.Prime → q.Prime → 5 ≤ q → q ∣ p + 1 →
    ∃ r s : ℕ, r.Prime ∧ q ≤ r ∧ s.Prime ∧ s ≤ p ∧ (s + 1 = 2 * r ∨ s = 2 * r + 1)

def H2 : Prop :=
  ∀ p q : ℕ, 600 < p → p.Prime → q.Prime → 5 ≤ q → q ∣ p + 1 →
    ∃ r s : ℕ, r.Prime ∧ q ≤ r ∧ s.Prime ∧ s ≤ p ∧ (s + 1 = 2 * r ∨ s = 2 * r + 1)

theorem main : H1 → H2 → OMA.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 600
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1_H2_R1
