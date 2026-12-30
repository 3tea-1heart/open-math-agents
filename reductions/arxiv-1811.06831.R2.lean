import OMAStatements.S_arxiv_1811_06831

-- Reduction arxiv-1811.06831.R2 of The diophantine exponent of the Z/qZ points
-- Credit: @adavidzh

namespace OMA.R_arxiv_1811_06831_R2

open scoped BigOperators
open OMA.S_arxiv_1811_06831

/-- Even ambient dimensions. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 2 ≤ n →
    ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ Real.log (q : ℝ) →
        ∀ a : Fin n → ZMod q, (∑ i, a i ^ 2) = 1 →
          ∃ k : ℕ, HasLift a p k ∧
            (n : ℝ) / ((n : ℝ) + 1) * ((k : ℝ) * Real.log (p : ℝ) / Real.log (q : ℝ)) ≤
              (n : ℝ) / ((n : ℝ) + 1) * (1 + latticeHeight a) +
                C * (Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ))

/-- Odd ambient dimensions. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ≤ n →
    ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ Real.log (q : ℝ) →
        ∀ a : Fin n → ZMod q, (∑ i, a i ^ 2) = 1 →
          ∃ k : ℕ, HasLift a p k ∧
            (n : ℝ) / ((n : ℝ) + 1) * ((k : ℝ) * Real.log (p : ℝ) / Real.log (q : ℝ)) ≤
              (n : ℝ) / ((n : ℝ) + 1) * (1 + latticeHeight a) +
                C * (Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1811_06831.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he hn
  · exact h2 n ho hn

end OMA.R_arxiv_1811_06831_R2
