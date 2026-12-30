import FormalConjectures.ErdosProblems.«11»

-- Reduction Erdos11.erdos_11.R3 of Erdős Problem 11
-- Credit: @adavidzh

namespace OMA.R_Erdos11_erdos_11_R3
open Erdos11
open Filter


open Filter

/-- Even residues. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 2 = 0 → Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Odd residues. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 2 ≠ 0 → Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 →
    type_of% @Erdos11.erdos_11 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  filter_upwards [h1, h2] with n h1n h2n
  by_cases hc : n % 2 = 0
  · exact h1n hc
  · exact h2n hc

end OMA.R_Erdos11_erdos_11_R3
