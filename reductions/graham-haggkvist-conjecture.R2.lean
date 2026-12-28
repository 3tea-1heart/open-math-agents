import OMAStatements.S_graham_haggkvist_conjecture

-- Reduction graham-haggkvist-conjecture.R2 of Graham–Häggkvist conjecture: 2m-regular graphs decompose into copies of any tree with m edges
-- Credit: @adavidzh

namespace OMA.R_graham_haggkvist_conjecture_R2
open OMA.S_graham_haggkvist_conjecture

/-- Even residues. -/
def H1 : Prop :=
  ∀ (m : ℕ) (T : SimpleGraph (Fin (m + 1))), m % 2 = 0 → T.IsTree →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), (∀ v, (G.neighborSet v).ncard = 2 * m) →
      HasTDecomposition T G

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (m : ℕ) (T : SimpleGraph (Fin (m + 1))), m % 2 ≠ 0 → T.IsTree →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), (∀ v, (G.neighborSet v).ncard = 2 * m) →
      HasTDecomposition T G

theorem main : H1 → H2 →
    type_of% @OMA.S_graham_haggkvist_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m T
  by_cases hc : m % 2 = 0
  · exact @h1 m T hc
  · exact @h2 m T hc

end OMA.R_graham_haggkvist_conjecture_R2
