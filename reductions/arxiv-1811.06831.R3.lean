import OMAStatements.S_arxiv_1811_06831

-- Reduction arxiv-1811.06831.R3 of The diophantine exponent of the $\mathbb{Z}/q\mathbb{Z}$ points of $S^{d-2}\subset S^d$
-- Credit: @adavidzh

namespace OMA.R_arxiv_1811_06831_R3
open OMA.S_arxiv_1811_06831
open scoped BigOperators

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ Real.log (q : ℝ) →
        ∀ a : Fin n → ZMod q, (∑ i, a i ^ 2) = 1 →
          ∃ k : ℕ, HasLift a p k ∧
            (n : ℝ) / ((n : ℝ) + 1) * ((k : ℝ) * Real.log (p : ℝ) / Real.log (q : ℝ)) ≤
              (n : ℝ) / ((n : ℝ) + 1) * (1 + latticeHeight a) +
                C * (Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ))

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ Real.log (q : ℝ) →
        ∀ a : Fin n → ZMod q, (∑ i, a i ^ 2) = 1 →
          ∃ k : ℕ, HasLift a p k ∧
            (n : ℝ) / ((n : ℝ) + 1) * ((k : ℝ) * Real.log (p : ℝ) / Real.log (q : ℝ)) ≤
              (n : ℝ) / ((n : ℝ) + 1) * (1 + latticeHeight a) +
                C * (Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1811_06831.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_arxiv_1811_06831_R3
