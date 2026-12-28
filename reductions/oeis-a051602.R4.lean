import OMAStatements.S_oeis_a051602

-- Reduction oeis-a051602.R4 of A051602: a(n) is the maximal number of squares that can be formed from n points in the plane.
-- Credit: @adavidzh

namespace OMA.R_oeis_a051602_R4

open Filter
open Classical
open OMA.S_oeis_a051602

/-- Even subsequence limit. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ => ((fun N : ℕ =>
        (((Finset.range N).filter (fun n => ¬ HasCircleGridMax n)).card : ℝ) / (N : ℝ))) (2 * k))
      Filter.atTop (nhds 0)

/-- Odd subsequence limit. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => ((fun N : ℕ =>
        (((Finset.range N).filter (fun n => ¬ HasCircleGridMax n)).card : ℝ) / (N : ℝ))) (2 * k + 1))
      Filter.atTop (nhds 0)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a051602.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rw [tendsto_atTop'] at h1 h2 ⊢
  intro s hs
  rcases h1 s hs with ⟨a1, h1⟩
  rcases h2 s hs with ⟨a2, h2⟩
  refine ⟨2 * max a1 a2 + 1, ?_⟩
  intro b hb
  by_cases hc : b % 2 = 0
  · have hb2 : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
    rcases hb2 with ⟨k, rfl⟩
    exact h1 k (by omega)
  · have hb2 : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    rcases hb2 with ⟨k, rfl⟩
    exact h2 k (by omega)

end OMA.R_oeis_a051602_R4
