import OMAStatements.S_mo_268498

-- Reduction mo-268498.R2 of The prime gap 2 and the prime gap 4, are they equally common?
-- Credit: @adavidzh

namespace OMA.R_mo_268498_R2

open Filter
open scoped Topology
open OMA.S_mo_268498

/-- Even subsequence limit. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ => ((fun N : ℕ => (count 2 N : ℝ) / count 4 N)) (2 * k)) atTop (𝓝 1)

/-- Odd subsequence limit. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => ((fun N : ℕ => (count 2 N : ℝ) / count 4 N)) (2 * k + 1)) atTop (𝓝 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_268498.main := by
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

end OMA.R_mo_268498_R2
