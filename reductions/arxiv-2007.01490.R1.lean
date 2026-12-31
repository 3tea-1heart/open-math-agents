import OMAStatements.S_arxiv_2007_01490

-- Reduction arxiv-2007.01490.R1 of Poincaré polynomials of a map and a relative Hilali conjecture
-- Credit: @adavidzh

namespace OMA.R_arxiv_2007_01490_R1
open OMA.S_arxiv_2007_01490

/-- First half. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (x : X), Nonempty X → IsRationallyHyperbolic x → ∀ r : ℝ,
        IsLUB {t : ℝ | 0 ≤ t ∧ Summable (homotopyTerm x t)} r →
        Summable (homotopyTerm x r) →
        (∑' k, homotopyTerm x r k) ≤ homologyPolynomial X r

/-- Second half. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (x : X), ¬ Nonempty X → IsRationallyHyperbolic x → ∀ r : ℝ,
        IsLUB {t : ℝ | 0 ≤ t ∧ Summable (homotopyTerm x t)} r →
        Summable (homotopyTerm x r) →
        (∑' k, homotopyTerm x r k) ≤ homologyPolynomial X r

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2007_01490.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X _inst1 _inst2 x
  by_cases hc : Nonempty X
  · exact @h1 X _inst1 _inst2 x hc
  · exact @h2 X _inst1 _inst2 x hc

end OMA.R_arxiv_2007_01490_R1
