import OMAStatements.S_arxiv_2104_12015

-- Reduction arxiv-2104.12015.R1 of Klein's ten planar dessins of degree 11, and beyond
-- Credit: @adavidzh

namespace OMA.R_arxiv_2104_12015_R1
open OMA.S_arxiv_2104_12015

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (IsProjectivePrime p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (IsProjectivePrime p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2104_12015.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_arxiv_2104_12015_R1
