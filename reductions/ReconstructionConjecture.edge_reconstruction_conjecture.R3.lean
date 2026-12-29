import FormalConjectures.Wikipedia.ReconstructionConjecture

-- Reduction ReconstructionConjecture.edge_reconstruction_conjecture.R3 of The edge reconstruction conjecture
-- Credit: @adavidzh

namespace OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R3
open ReconstructionConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V) (hE : 4 ≤ G.edgeSet.ncard) (h : EdgeHypomorphic G H), Nonempty V → Nonempty (G ≃g H)

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V) (hE : 4 ≤ G.edgeSet.ncard) (h : EdgeHypomorphic G H), ¬ Nonempty V → Nonempty (G ≃g H)

theorem main : H1 → H2 →
    type_of% @ReconstructionConjecture.edge_reconstruction_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G H hE h
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G H hE h hc
  · exact @h2 V _inst1 G H hE h hc

end OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R3
