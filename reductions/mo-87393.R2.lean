import OMAStatements.S_mo_87393

-- Reduction mo-87393.R2 of Are there lots of integer homology three-spheres?
-- Credit: @adavidzh

namespace OMA.R_mo_87393_R2
open OMA.S_mo_87393
open AlgebraicTopology
open scoped BigOperators

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ 0 < C ∧ ∀ N : ℕ, (count N : ℝ) ≤ C ^ N

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ 0 < C ∧ ∀ N : ℕ, (count N : ℝ) ≤ C ^ N

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_87393.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_mo_87393_R2
