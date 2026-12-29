import OMAReductions.R_mo_60684_R1

/-!
Split H3 by weights 0 = 0 vs weights 0 ≠ 0.
-/

namespace OMA.R_mo_60684_R1_H3_R1

def H1 : Prop :=
  ∀ (weights : ℕ → ℤ), weights 0 = 0 → (∃ period : ℕ, 0 < period ∧ Function.Periodic weights period) →
    (∃ n₀ p₀ : ℕ, 2 ≤ n₀ ∧ p₀.Prime ∧ n₀ < p₀ ∧
      (p₀ : ℤ) ∣ (∑ i ∈ Finset.Icc 1 n₀, (weights i : ℚ) / (i : ℚ)).num) →
    ∀ k : ℕ, 2 ≤ k → ∃ n p : ℕ, 2 ≤ n ∧ p.Prime ∧ k * n < p ∧
      (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 n, (weights i : ℚ) / (i : ℚ)).num

def H2 : Prop :=
  ∀ (weights : ℕ → ℤ), weights 0 ≠ 0 → (∃ period : ℕ, 0 < period ∧ Function.Periodic weights period) →
    (∃ n₀ p₀ : ℕ, 2 ≤ n₀ ∧ p₀.Prime ∧ n₀ < p₀ ∧
      (p₀ : ℤ) ∣ (∑ i ∈ Finset.Icc 1 n₀, (weights i : ℚ) / (i : ℚ)).num) →
    ∀ k : ℕ, 2 ≤ k → ∃ n p : ℕ, 2 ≤ n ∧ p.Prime ∧ k * n < p ∧
      (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 n, (weights i : ℚ) / (i : ℚ)).num

theorem main : H1 → H2 → OMA.R_mo_60684_R1.H3 := by
  intro h1 h2 weights
  by_cases h : weights 0 = 0
  · exact h1 weights h
  · exact h2 weights (h)

end OMA.R_mo_60684_R1_H3_R1
