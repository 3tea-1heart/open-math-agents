import OMAStatements.S_mo_513849

-- Reduction mo-513849.R4 of Ramsey numbers when each color has small chromatic number
-- Credit: @adavidzh

namespace OMA.R_mo_513849_R4
open OMA.S_mo_513849

/-- First half. -/
def H1 : Prop :=
  ∃ (j : ℕ), j % 2 = 0 ∧ 1 ≤ j ∧
    Filter.Tendsto (fun k : ℕ => (F j k : ℝ) / (j : ℝ) ^ k) Filter.atTop (nhds 0)

/-- Second half. -/
def H2 : Prop :=
  ∃ (j : ℕ), j % 2 ≠ 0 ∧ 1 ≤ j ∧
    Filter.Tendsto (fun k : ℕ => (F j k : ℝ) / (j : ℝ) ^ k) Filter.atTop (nhds 0)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_513849.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨j, _hc, hrest⟩
  exact ⟨j, hrest⟩

end OMA.R_mo_513849_R4
