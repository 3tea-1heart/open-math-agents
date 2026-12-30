import FormalConjectures.Wikipedia.BingBorsuk

-- Reduction BingBorsuk.bing_borsuk_conjecture.R3 of The Bing-Borsuk Conjecture
-- Credit: @adavidzh

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R3
open BingBorsuk
open scoped Manifold
open TopologicalSpace

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [MetrizableSpace X] [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X], n % 2 = 0 → HasLebesgueCoveringDimensionEq X n → Nonempty (ChartedSpace (Fin n → ℝ) X)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [MetrizableSpace X] [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X], n % 2 ≠ 0 → HasLebesgueCoveringDimensionEq X n → Nonempty (ChartedSpace (Fin n → ℝ) X)

theorem main : H1 → H2 →
    type_of% @BingBorsuk.bing_borsuk_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n X _inst1 _inst2 _inst3 _inst4
  by_cases hc : n % 2 = 0
  · exact @h1 n X _inst1 _inst2 _inst3 _inst4 hc
  · exact @h2 n X _inst1 _inst2 _inst3 _inst4 hc

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R3
