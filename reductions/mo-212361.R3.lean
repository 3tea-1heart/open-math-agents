import OMAStatements.S_mo_212361

-- Reduction mo-212361.R3 of Minimal number of intersections in a convex $n$-gon?
-- Credit: @adavidzh

namespace OMA.R_mo_212361_R3

open Filter
open OMA.S_mo_212361

/-- Even subsequence limit. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ => ((fun n : ℕ => (fewestCrossings n : ℝ) / (n : ℝ) ^ 4)) (2 * k))
      atTop (nhds (1 / 24 : ℝ))

/-- Odd subsequence limit. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => ((fun n : ℕ => (fewestCrossings n : ℝ) / (n : ℝ) ^ 4)) (2 * k + 1))
      atTop (nhds (1 / 24 : ℝ))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_212361.main := by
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

end OMA.R_mo_212361_R3
