import FormalConjectures.ErdosProblems.«724»

-- Reduction Erdos724.erdos_724.R2 of Erdős Problem 724
-- Credit: @adavidzh

namespace OMA.R_Erdos724_erdos_724_R2
open Erdos724
open Filter Finset

/-- First half. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, c * Real.sqrt (n : ℝ) ≤ (maxMOLS n : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ¬ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, c * Real.sqrt (n : ℝ) ≤ (maxMOLS n : ℝ)

theorem main : H1 → H2 →
    type_of% @Erdos724.erdos_724 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hpos, _hle, hrest⟩
  exact ⟨c, _hpos, hrest⟩

end OMA.R_Erdos724_erdos_724_R2
