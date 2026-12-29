import OMAStatements.S_arxiv_2401_11152

-- Reduction arxiv-2401.11152.R2 of Vertex Bounds in Triangulated $d$-Manifolds and an Application to 4-Manifold Complexity
-- Credit: @adavidzh

namespace OMA.R_arxiv_2401_11152_R2
open OMA.S_arxiv_2401_11152

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d n : ℕ), d % 2 = 0 → 0 < d → Even d → 0 < n →
      ∀ T : ClosedTriangulation d n,
        (∀ a b, Relation.EqvGen T.dualStep a b) →
        T.HasNoFaceReversal →
        (∀ v, T.HasPLSphereLink v) →
        2 * Nat.card T.vertexClasses ≤ n + 2 * d

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d n : ℕ), d % 2 ≠ 0 → 0 < d → Even d → 0 < n →
      ∀ T : ClosedTriangulation d n,
        (∀ a b, Relation.EqvGen T.dualStep a b) →
        T.HasNoFaceReversal →
        (∀ v, T.HasPLSphereLink v) →
        2 * Nat.card T.vertexClasses ≤ n + 2 * d

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2401_11152.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d n
  by_cases hc : d % 2 = 0
  · exact @h1 d n hc
  · exact @h2 d n hc

end OMA.R_arxiv_2401_11152_R2
