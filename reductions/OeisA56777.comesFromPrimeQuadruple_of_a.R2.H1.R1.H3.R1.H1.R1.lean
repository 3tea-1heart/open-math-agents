import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H1_R1

open scoped ArithmeticFunction.sigma
open Nat ArithmeticFunction OeisA56777

def H1 : Prop :=
  ∀ n p q b : ℕ, n ≤ 300 → Odd n → A n →
    3 ≤ (n + 12).primeFactors.card →
    4 ≤ (n + 12).primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ (n + 12).totient →
    n.totient % 8 = 4 →
    1 ≤ ((n + 12).primeFactors.filter fun r => Odd ((n + 12).factorization r)).card →
    p.Prime → q.Prime → p < q → p % 4 = 3 → q % 4 = 3 → 3 ≤ b →
    n = p * q ^ b →
    False

def H2 : Prop :=
  ∀ n p q b : ℕ, 300 < n → Odd n → A n →
    3 ≤ (n + 12).primeFactors.card →
    4 ≤ (n + 12).primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ (n + 12).totient →
    n.totient % 8 = 4 →
    1 ≤ ((n + 12).primeFactors.filter fun r => Odd ((n + 12).factorization r)).card →
    p.Prime → q.Prime → p < q → p % 4 = 3 → q % 4 = 3 → 3 ≤ b →
    n = p * q ^ b →
    False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1.H1 := by
  intro h1 h2 n p q b
  by_cases h : n ≤ 300
  · exact h1 n p q b h
  · exact h2 n p q b (Nat.lt_of_not_ge h)

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H1_R1
