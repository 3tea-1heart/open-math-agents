import FormalConjectures.ErdosProblems.«572»

-- Reduction Erdos572.erdos_572.R3 of Erdős Problem 572
-- Credit: @adavidzh

namespace OMA.R_Erdos572_erdos_572_R3
open Erdos572
open Filter

/-- Even residues. -/
def H1 : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k), k % 2 = 0 → ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤
        (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k), k % 2 ≠ 0 → ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤
        (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ)

theorem main : H1 → H2 →
    type_of% @Erdos572.erdos_572 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k hk
  by_cases hc : k % 2 = 0
  · exact @h1 k hk hc
  · exact @h2 k hk hc

end OMA.R_Erdos572_erdos_572_R3
