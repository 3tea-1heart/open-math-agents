import FormalConjectures.Wikipedia.LinearArboricityConjecture

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R4 of The linear arboricity conjecture
-- Credit: @adavidzh

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R4
open LinearArboricityConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Nonempty V → linearArboricity G ≤ (G.maxDegree + 2) / 2

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], ¬ Nonempty V → linearArboricity G ≤ (G.maxDegree + 2) / 2

theorem main : H1 → H2 →
    type_of% @LinearArboricityConjecture.linear_arboricity_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G _inst3
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G _inst3 hc
  · exact @h2 V _inst1 G _inst3 hc

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R4
