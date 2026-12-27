import OMAReductions.R_oeis_a365259_R1_H1_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a365259_R1_H1_R1_H2_R1

open OMA.S_oeis_a365259 (Eligible)

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → a 1 = 1 → a 2 = 2 →
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) →
    ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      (∀ r, p < r → r < q → ¬ Nat.Prime r) →
      (∃ i, 0 < i ∧ a i = q) → ∃ j, 0 < j ∧ a j = p

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → a 1 = 1 → a 2 = 2 →
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) →
    ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      (∀ r, p < r → r < q → ¬ Nat.Prime r) →
      (∃ i, 0 < i ∧ a i = q) → ∃ j, 0 < j ∧ a j = p

theorem main : H1 → H2 → OMA.R_oeis_a365259_R1_H1_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a365259_R1_H1_R1_H2_R1
