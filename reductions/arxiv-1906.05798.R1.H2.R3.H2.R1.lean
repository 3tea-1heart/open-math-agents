import OMAReductions.R_arxiv_1906_05798_R1_H2_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_1906_05798_R1_H2_R3_H2_R1

open ArithmeticFunction OMA.S_arxiv_1906_05798

def H1 : Prop :=
  ∀ n a b : ℕ, n ≤ 300 → Odd n → 1 < b → Odd b → b ∣ n → a.Coprime b →
    sigma 1 b < a → a ≤ cardDistinctFactors n →
    (1 : ℝ) - (b : ℝ) / a < ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ →
    2 ^ (∑ p ∈ n.primeFactors, if Odd (n.factorization p) then (p + 1).factorization 2 else 0) ∣ a →
    b * sigma 1 n ≠ a * n

def H2 : Prop :=
  ∀ n a b : ℕ, 300 < n → Odd n → 1 < b → Odd b → b ∣ n → a.Coprime b →
    sigma 1 b < a → a ≤ cardDistinctFactors n →
    (1 : ℝ) - (b : ℝ) / a < ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ →
    2 ^ (∑ p ∈ n.primeFactors, if Odd (n.factorization p) then (p + 1).factorization 2 else 0) ∣ a →
    b * sigma 1 n ≠ a * n

theorem main : H1 → H2 → OMA.R_arxiv_1906_05798_R1_H2_R3.H2 := by
  intro h1 h2 n a b
  by_cases h : n ≤ 300
  · exact h1 n a b h
  · exact h2 n a b (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1906_05798_R1_H2_R3_H2_R1
