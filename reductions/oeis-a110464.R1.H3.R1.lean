import OMAReductions.R_oeis_a110464_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a110464_R1_H3_R1

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (ε : ℝ), 0 < ε → Odd n → 1 < n →
    (∀ k : ℕ, Odd k → 1 < k →
      (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
        (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε)) →
    3 ∣ n ∧
    (∀ q : ℕ, q.Prime → Odd q →
      (ArithmeticFunction.sigma 1 (q ^ (n.factorization q + 1)) : ℝ) /
        (ArithmeticFunction.sigma 1 (q ^ n.factorization q) : ℝ) ≤ (q : ℝ) ^ (1 + ε)) ∧
    (∀ q : ℕ, q.Prime → q ∣ n → q < n →
      (q : ℝ) ^ (1 + ε) ≤ (ArithmeticFunction.sigma 1 (q ^ (n.factorization q - 1 + 1)) : ℝ) /
        (ArithmeticFunction.sigma 1 (q ^ (n.factorization q - 1)) : ℝ))

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (ε : ℝ), 0 < ε → Odd n → 1 < n →
    (∀ k : ℕ, Odd k → 1 < k →
      (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
        (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε)) →
    3 ∣ n ∧
    (∀ q : ℕ, q.Prime → Odd q →
      (ArithmeticFunction.sigma 1 (q ^ (n.factorization q + 1)) : ℝ) /
        (ArithmeticFunction.sigma 1 (q ^ n.factorization q) : ℝ) ≤ (q : ℝ) ^ (1 + ε)) ∧
    (∀ q : ℕ, q.Prime → q ∣ n → q < n →
      (q : ℝ) ^ (1 + ε) ≤ (ArithmeticFunction.sigma 1 (q ^ (n.factorization q - 1 + 1)) : ℝ) /
        (ArithmeticFunction.sigma 1 (q ^ (n.factorization q - 1)) : ℝ))

theorem main : H1 → H2 → OMA.R_oeis_a110464_R1.H3 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a110464_R1_H3_R1
