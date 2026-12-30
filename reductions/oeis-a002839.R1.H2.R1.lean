import OMAReductions.R_oeis_a002839_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a002839_R1_H2_R1

open Filter
open OMA.S_oeis_a002839

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ≤ n →
    ((k : ℝ) + 1) * (243 * Real.sqrt Real.pi * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
      (OMA.S_oeis_a002839.simplePerfectSquaredRectCount n : ℝ)) ≤
      ((k : ℝ) + 2) * (4 : ℝ) ^ n

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ≤ n →
    ((k : ℝ) + 1) * (243 * Real.sqrt Real.pi * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
      (OMA.S_oeis_a002839.simplePerfectSquaredRectCount n : ℝ)) ≤
      ((k : ℝ) + 2) * (4 : ℝ) ^ n

theorem main : H1 → H2 → OMA.R_oeis_a002839_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002839_R1_H2_R1
