import OMAStatements.S_efr_near_quadratic_17_14
import Mathlib

-- Reduction efr-near-quadratic-17-14.R1 of Erdős–Frankl–Rödl near-quadratic lower bounds for (17,14) and (18,15)
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_efr_near_quadratic_17_14_R1

open OMA.S_efr_near_quadratic_17_14

/-- The near-quadratic lower bound for the (17,14) case. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ H : Finset (Finset (Fin n)),
      IsFree 17 14 H ∧ (n : ℝ) ^ (2 - ε) ≤ (H.card : ℝ)

/-- The near-quadratic lower bound for the (18,15) case. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ H : Finset (Finset (Fin n)),
      IsFree 18 15 H ∧ (n : ℝ) ^ (2 - ε) ≤ (H.card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_efr_near_quadratic_17_14.main := by
  intro h1 h2 ε hε
  obtain ⟨n1, h1⟩ := h1 ε hε
  obtain ⟨n2, h2⟩ := h2 ε hε
  refine ⟨max n1 n2, ?_⟩
  intro n hn
  exact ⟨h1 n (le_trans (le_max_left n1 n2) hn),
    h2 n (le_trans (le_max_right n1 n2) hn)⟩

end OMA.R_efr_near_quadratic_17_14_R1
