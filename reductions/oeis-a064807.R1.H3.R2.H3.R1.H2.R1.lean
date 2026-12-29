import OMAReductions.R_oeis_a064807_R1_H3_R2_H3_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a064807_R1_H3_R2_H3_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n k : ℕ, 300 < n → n ≤ 600 → 0 < n → n % 9 = 7 → ¬ 9 ∣ k → (Odd n ∨ k ≠ 2) →
    (∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →
    sigma 3 n % 9 = 4 * k % 9 → sigma 1 n = n * k → 7 ∣ n

def H2 : Prop :=
  ∀ n k : ℕ, 600 < n → 0 < n → n % 9 = 7 → ¬ 9 ∣ k → (Odd n ∨ k ≠ 2) →
    (∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →
    sigma 3 n % 9 = 4 * k % 9 → sigma 1 n = n * k → 7 ∣ n

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H3_R2_H3_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 600
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a064807_R1_H3_R2_H3_R1_H2_R1
