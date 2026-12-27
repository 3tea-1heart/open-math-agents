import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1_H1_R1

open scoped ArithmeticFunction.sigma
open Nat ArithmeticFunction OeisA56777

def H1 : Prop :=
  ∀ n p q b : ℕ, n ≤ 300 → Odd n → A n →
    3 ≤ n.primeFactors.card →
    ¬ Squarefree n →
    8 ∣ n.totient →
    (n + 12).totient % 8 = 4 →
    1 ≤ (n.primeFactors.filter fun r => Odd (n.factorization r)).card →
    (n.primeFactors.filter fun r => Odd (n.factorization r)).card ≤ 2 →
    p.Prime → q.Prime → p < q → p % 4 = 3 → q % 4 = 3 → 2 ≤ b →
    n + 12 = p * q ^ b →
    False

def H2 : Prop :=
  ∀ n p q b : ℕ, 300 < n → Odd n → A n →
    3 ≤ n.primeFactors.card →
    ¬ Squarefree n →
    8 ∣ n.totient →
    (n + 12).totient % 8 = 4 →
    1 ≤ (n.primeFactors.filter fun r => Odd (n.factorization r)).card →
    (n.primeFactors.filter fun r => Odd (n.factorization r)).card ≤ 2 →
    p.Prime → q.Prime → p < q → p % 4 = 3 → q % 4 = 3 → 2 ≤ b →
    n + 12 = p * q ^ b →
    False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 n p q b
  by_cases h : n ≤ 300
  · exact h1 n p q b h
  · exact h2 n p q b (Nat.lt_of_not_ge h)

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1_H1_R1
