import OMAReductions.R_arxiv_2611_05154_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_arxiv_2611_05154_R1_H1_R1

open OMA.S_arxiv_2611_05154
open MeasureTheory
open scoped ENNReal NNReal FourierTransform

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (α p : ℝ), 2 ≤ n → 1 ≤ p → (∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ)) →
    StrongBounded n α p →
      1 < p ∧
        ((p < 2 ∧ 1 - (n : ℝ) + (n : ℝ) / p < α) ∨
         (2 ≤ p ∧ p ≤ criticalExponent n ∧ 1 / p - ((n : ℝ) - 1) / 2 < α) ∨
         (criticalExponent n < p ∧ -((n : ℝ) - 1) / p ≤ α))

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (α p : ℝ), 2 ≤ n → 1 ≤ p → (∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ)) →
    StrongBounded n α p →
      1 < p ∧
        ((p < 2 ∧ 1 - (n : ℝ) + (n : ℝ) / p < α) ∨
         (2 ≤ p ∧ p ≤ criticalExponent n ∧ 1 / p - ((n : ℝ) - 1) / 2 < α) ∨
         (criticalExponent n < p ∧ -((n : ℝ) - 1) / p ≤ α))

theorem main : H1 → H2 → OMA.R_arxiv_2611_05154_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2611_05154_R1_H1_R1
