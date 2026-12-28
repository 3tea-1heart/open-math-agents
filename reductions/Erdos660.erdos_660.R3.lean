import FormalConjectures.ErdosProblems.«660»

-- Reduction Erdos660.erdos_660.R3 of Erdős Problem 660
-- Credit: @adavidzh

namespace OMA.R_Erdos660_erdos_660_R3
open Erdos660
open scoped EuclideanGeometry

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
      P.card = n → IsPolyhedronVertices P →
      (1 - ε) * ((n : ℝ) / 2) ≤ (distinctDistances P : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
      P.card = n → IsPolyhedronVertices P →
      (1 - ε) * ((n : ℝ) / 2) ≤ (distinctDistances P : ℝ)

theorem main : H1 → H2 →
    type_of% @Erdos660.erdos_660 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos660_erdos_660_R3
