import OMAReductions.R_oeis_a276825_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a276825_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k t : ℕ, 300 < k → k ≤ 600 → 6 ≤ k → 0 < t → t ≤ 3 * k ^ 2 + 3 * k → 300 < k ^ 3 + t →
    ∃ x : ℕ, 0 < x ∧ x ≤ k ∧
      (k ^ 3 - x ^ 3 + t).primeFactorsList.length ≤ 2

def H2 : Prop :=
  ∀ k t : ℕ, 600 < k → 6 ≤ k → 0 < t → t ≤ 3 * k ^ 2 + 3 * k → 300 < k ^ 3 + t →
    ∃ x : ℕ, 0 < x ∧ x ≤ k ∧
      (k ^ 3 - x ^ 3 + t).primeFactorsList.length ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a276825_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k t hlo
  by_cases h : k ≤ 600
  · exact h1 k t hlo h
  · exact h2 k t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a276825_R1_H2_R1_H2_R1_H2_R1
