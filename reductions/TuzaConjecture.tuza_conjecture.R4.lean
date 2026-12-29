import FormalConjectures.Wikipedia.TuzaConjecture

-- Reduction TuzaConjecture.tuza_conjecture.R4 of Tuza's conjecture
-- Credit: @adavidzh

namespace OMA.R_TuzaConjecture_tuza_conjecture_R4
open TuzaConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), Nonempty V → triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 →
    type_of% @TuzaConjecture.tuza_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_TuzaConjecture_tuza_conjecture_R4
