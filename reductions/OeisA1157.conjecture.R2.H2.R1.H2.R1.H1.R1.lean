import OMAReductions.R_OeisA1157_conjecture_R2_H2_R1_H2_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_OeisA1157_conjecture_R2_H2_R1_H2_R1_H1_R1

open ArithmeticFunction Finset
open OMA.R_OeisA1157_conjecture_R2

def H1 : Prop :=
  ∀ r n m : ℕ, r ≤ 150 → r.Prime → Odd n → Odd m → 3 ∣ n → 3 ∣ m →
    n.factorization 3 ≠ m.factorization 3 →
    ¬ n ∣ m → ¬ m ∣ n → n.primeFactors ≠ m.primeFactors →
    2 ≤ n.primeFactors.card → 2 ≤ m.primeFactors.card →
    (∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p) →
    (∀ p : ℕ, p.Prime → n.factorization p < m.factorization p →
      p ^ (r * (m.factorization p - n.factorization p)) ∣ sigma r (m / p ^ m.factorization p)) →
    (∀ p : ℕ, p.Prime → m.factorization p < n.factorization p →
      p ^ (r * (n.factorization p - m.factorization p)) ∣ sigma r (n / p ^ n.factorization p)) →
    sigma r n * m ^ r ≠ sigma r m * n ^ r

def H2 : Prop :=
  ∀ r n m : ℕ, 150 < r → r ≤ 300 → r.Prime → Odd n → Odd m → 3 ∣ n → 3 ∣ m →
    n.factorization 3 ≠ m.factorization 3 →
    ¬ n ∣ m → ¬ m ∣ n → n.primeFactors ≠ m.primeFactors →
    2 ≤ n.primeFactors.card → 2 ≤ m.primeFactors.card →
    (∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p) →
    (∀ p : ℕ, p.Prime → n.factorization p < m.factorization p →
      p ^ (r * (m.factorization p - n.factorization p)) ∣ sigma r (m / p ^ m.factorization p)) →
    (∀ p : ℕ, p.Prime → m.factorization p < n.factorization p →
      p ^ (r * (n.factorization p - m.factorization p)) ∣ sigma r (n / p ^ n.factorization p)) →
    sigma r n * m ^ r ≠ sigma r m * n ^ r

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 r n m hhi
  by_cases h : r ≤ 150
  · exact h1 r n m h
  · exact h2 r n m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA1157_conjecture_R2_H2_R1_H2_R1_H1_R1
