import OMAReductions.R_mo_376777_R1_H1_R2_H1_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_mo_376777_R1_H1_R2_H1_R1_H1_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 300 → 0 < m → m < n → ¬ m ∣ n → m.Coprime n → Squarefree m → Squarefree n →
    (∀ a b : ℕ, (a = m ∧ b = n) ∨ (a = n ∧ b = m) →
      ∀ q : ℕ, q.Prime → (∀ r ∈ b.primeFactors, r < q) →
      (q ∈ a.primeFactors ∨ ∃ p ∈ a.primeFactors, q ∣ p ^ 3 - 1) →
      3 ∣ q - 1 ∧ ∀ p ∈ a.primeFactors, p < q → q ∣ p ^ 3 - 1 →
        ∃ r ∈ b.primeFactors, q = p + r + 1) →
    (∏ p ∈ m.primeFactors, p * (p ^ 3 - 1)) ≠ ∏ p ∈ n.primeFactors, p * (p ^ 3 - 1)

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → 0 < m → m < n → ¬ m ∣ n → m.Coprime n → Squarefree m → Squarefree n →
    (∀ a b : ℕ, (a = m ∧ b = n) ∨ (a = n ∧ b = m) →
      ∀ q : ℕ, q.Prime → (∀ r ∈ b.primeFactors, r < q) →
      (q ∈ a.primeFactors ∨ ∃ p ∈ a.primeFactors, q ∣ p ^ 3 - 1) →
      3 ∣ q - 1 ∧ ∀ p ∈ a.primeFactors, p < q → q ∣ p ^ 3 - 1 →
        ∃ r ∈ b.primeFactors, q = p + r + 1) →
    (∏ p ∈ m.primeFactors, p * (p ^ 3 - 1)) ≠ ∏ p ∈ n.primeFactors, p * (p ^ 3 - 1)

theorem main : H1 → H2 → OMA.R_mo_376777_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 m n
  by_cases h : m ≤ 300
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_mo_376777_R1_H1_R2_H1_R1_H1_R1
