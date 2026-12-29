import OMAStatements.S_oeis_a048211

-- Reduction oeis-a048211.R3 of A048211: Number of distinct resistances that can be produced from a circuit of n equal resistors using only series and parallel combination
-- Credit: @adavidzh

namespace OMA.R_oeis_a048211_R3
open OMA.S_oeis_a048211

/-- First half. -/
def H1 : Prop :=
  ∃ (K : ℝ), K ≤ 1 ∧ 0 < K ∧
      Filter.Tendsto (fun n : ℕ => (resCount n : ℝ) / (resCount (n - 1) : ℝ))
        Filter.atTop (nhds K)

/-- Second half. -/
def H2 : Prop :=
  ∃ (K : ℝ), ¬ K ≤ 1 ∧ 0 < K ∧
      Filter.Tendsto (fun n : ℕ => (resCount n : ℝ) / (resCount (n - 1) : ℝ))
        Filter.atTop (nhds K)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a048211.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨K, _hc, hrest⟩
  exact ⟨K, hrest⟩

end OMA.R_oeis_a048211_R3
