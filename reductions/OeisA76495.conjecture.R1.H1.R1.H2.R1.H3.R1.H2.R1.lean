import OMAReductions.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H3_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H3_R1_H2_R1

open ArithmeticFunction Finset SigmaFive

def H1 : Prop :=
  ∀ n k : ℕ, 300 < n → n ≤ 600 → Odd n → ¬ IsSquare n → 54 ≤ n.primeFactors.card →
    Odd k → 5 ≤ k →
    (∀ p ∈ n.primeFactors, (Odd (n.factorization p) → n.gcd (p+1) ∣ 5) ∧
      (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5) →
    sigma 1 n ≠ k*n+5

def H2 : Prop :=
  ∀ n k : ℕ, 600 < n → Odd n → ¬ IsSquare n → 54 ≤ n.primeFactors.card →
    Odd k → 5 ≤ k →
    (∀ p ∈ n.primeFactors, (Odd (n.factorization p) → n.gcd (p+1) ∣ 5) ∧
      (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5) →
    sigma 1 n ≠ k*n+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 600
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H3_R1_H2_R1
