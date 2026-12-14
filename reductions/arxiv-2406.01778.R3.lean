import OMAStatements.S_arxiv_2406_01778
import Mathlib

/-!
# Lower Bound, Upper Bound, and Sharpness Split of Polya Functional Conjecture (arxiv-2406.01778)

Splits the two-sided sharp Polya functional conjecture for planar convex domains into:
1. `H1`: universal strict lower bound `π^2 / 24 < polyaFunctional Ω`,
2. `H2`: universal strict upper bound `polyaFunctional Ω < π^2 / 12`,
3. `H3`: asymptotic sharpness of both bounds (`π^2 / 24 + ε` and `π^2 / 12 - ε`).
-/

namespace OMA.R_arxiv_2406_01778_R3

open OMA.S_arxiv_2406_01778

/-- Universal strict lower bound `π^2 / 24 < polyaFunctional Ω` on convex domains. -/
def H1 : Prop :=
  ∀ Ω : Set Plane, IsConvexDomain Ω → Real.pi ^ 2 / 24 < polyaFunctional Ω

/-- Universal strict upper bound `polyaFunctional Ω < π^2 / 12` on convex domains. -/
def H2 : Prop :=
  ∀ Ω : Set Plane, IsConvexDomain Ω → polyaFunctional Ω < Real.pi ^ 2 / 12

/-- Sharpness: convex domains approach both endpoints `π^2 / 24` and `π^2 / 12`. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A B : Set Plane, IsConvexDomain A ∧ IsConvexDomain B ∧
    polyaFunctional A < Real.pi ^ 2 / 24 + ε ∧ Real.pi ^ 2 / 12 - ε < polyaFunctional B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2406_01778.main := by
  intro h1 h2 h3
  exact ⟨fun Ω hΩ => ⟨h1 Ω hΩ, h2 Ω hΩ⟩, h3⟩

end OMA.R_arxiv_2406_01778_R3
