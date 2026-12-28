import OMAStatements.S_arxiv_2506_06463

-- Reduction arxiv-2506.06463.R2 of Galois groups of random integer matrices
-- Credit: @adavidzh

namespace OMA.R_arxiv_2506_06463_R2
open OMA.S_arxiv_2506_06463

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n →
      ∃ c C T₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < T₀ ∧
        ∀ T : ℝ, T₀ ≤ T →
          c * scale n T ≤ (exceptionalCount n T : ℝ) ∧
          (exceptionalCount n T : ℝ) ≤ C * scale n T

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n →
      ∃ c C T₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < T₀ ∧
        ∀ T : ℝ, T₀ ≤ T →
          c * scale n T ≤ (exceptionalCount n T : ℝ) ∧
          (exceptionalCount n T : ℝ) ≤ C * scale n T

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2506_06463.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_arxiv_2506_06463_R2
