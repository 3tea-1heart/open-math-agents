import OMAReductions.R_oeis_a077510_R2

/-!
Split H2 at k = 397038.
-/

namespace OMA.R_oeis_a077510_R2_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 396738 ≤ k → k ≤ 397038 → ∃ q : ℕ, q.Prime ∧ k < q ∧ (q : ℝ) ≤ (k : ℝ) * (1 + 1 / (25 * (Real.log (k : ℝ)) ^ 2))

def H2 : Prop :=
  ∀ k : ℕ, 397038 < k → ∃ q : ℕ, q.Prime ∧ k < q ∧ (q : ℝ) ≤ (k : ℝ) * (1 + 1 / (25 * (Real.log (k : ℝ)) ^ 2))

theorem main : H1 → H2 → OMA.R_oeis_a077510_R2.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 397038
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a077510_R2_H2_R1
