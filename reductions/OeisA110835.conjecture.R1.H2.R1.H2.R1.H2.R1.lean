import OMAReductions.R_OeisA110835_conjecture_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_OeisA110835_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p q : ℕ, 300 < p → p ≤ 600 → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) →
    ∀ n : ℕ, 9 ≤ n → p < n * (n - 3) → n * 7 < q →
      q - p + p % n ≤ 2 * n

def H2 : Prop :=
  ∀ p q : ℕ, 600 < p → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) →
    ∀ n : ℕ, 9 ≤ n → p < n * (n - 3) → n * 7 < q →
      q - p + p % n ≤ 2 * n

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 600
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_OeisA110835_conjecture_R1_H2_R1_H2_R1_H2_R1
