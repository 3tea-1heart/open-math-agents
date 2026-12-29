import OMAStatements.S_mo_222646

-- Reduction mo-222646.R2 of Partition regularity in the squares
-- Credit: @adavidzh

namespace OMA.R_mo_222646_R2
open OMA.S_mo_222646

/-- First half. -/
def H1 : Prop :=
  ∃ (s : ℕ), s % 2 = 0 ∧ ∃ (c : Fin s → ℤ), (∀ i, c i ≠ 0) ∧ PR s c ∧ ¬ PRSq s c

/-- Second half. -/
def H2 : Prop :=
  ∃ (s : ℕ), s % 2 ≠ 0 ∧ ∃ (c : Fin s → ℤ), (∀ i, c i ≠ 0) ∧ PR s c ∧ ¬ PRSq s c

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_222646.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨s, _hc, hrest⟩
  exact ⟨s, hrest⟩

end OMA.R_mo_222646_R2
