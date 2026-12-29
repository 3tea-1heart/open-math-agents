import OMAStatements.S_arxiv_2401_11152

-- Reduction arxiv-2401.11152.R1 of Vertex Bounds in Triangulated d-Manifolds
-- Credit: @adavidzh

namespace OMA.R_arxiv_2401_11152_R1

open OMA.S_arxiv_2401_11152

/-- Even triangulation vertex counts. -/
def H1 : Prop :=
  ∀ d n : ℕ, Even n → 0 < d → Even d → 0 < n →
    ∀ T : ClosedTriangulation d n,
      (∀ a b, Relation.EqvGen T.dualStep a b) →
      T.HasNoFaceReversal →
      (∀ v, T.HasPLSphereLink v) →
      2 * Nat.card T.vertexClasses ≤ n + 2 * d

/-- Odd triangulation vertex counts. -/
def H2 : Prop :=
  ∀ d n : ℕ, Odd n → 0 < d → Even d → 0 < n →
    ∀ T : ClosedTriangulation d n,
      (∀ a b, Relation.EqvGen T.dualStep a b) →
      T.HasNoFaceReversal →
      (∀ v, T.HasPLSphereLink v) →
      2 * Nat.card T.vertexClasses ≤ n + 2 * d

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2401_11152.main := by
  intro h1 h2 d n hd hEven hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 d n he hd hEven hn
  · exact h2 d n ho hd hEven hn

end OMA.R_arxiv_2401_11152_R1
