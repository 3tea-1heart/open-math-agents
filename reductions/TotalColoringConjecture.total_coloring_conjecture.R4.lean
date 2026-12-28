import FormalConjectures.Wikipedia.TotalColoringConjecture

-- Reduction TotalColoringConjecture.total_coloring_conjecture.R4 of The total colouring conjecture (Behzad 1965, Vizing 1968).
-- Credit: @adavidzh

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R4
open TotalColoringConjecture
open SimpleGraph

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Nonempty V → G.totalChromaticNumber ≤ G.maxDegree + 2

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], ¬ Nonempty V → G.totalChromaticNumber ≤ G.maxDegree + 2

theorem main : H1 → H2 →
    type_of% @TotalColoringConjecture.total_coloring_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 hc
  · exact @h2 V _inst1 _inst2 G _inst4 hc

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R4
