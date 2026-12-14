import OMAStatements.S_arxiv_2009_11077

/-!
Reduction R2 for `arxiv-2009.11077`.

Decouples the characterization of graphs whose induced independence complexes are contractible
or homotopy equivalent to spheres into its two directions:
* `H1`: the homotopy-sphere property excludes forbidden cycles;
* `H2`: excluding forbidden cycles implies every induced independence complex is contractible
  or homotopy equivalent to a sphere.
-/

namespace OMA.R_arxiv_2009_11077_R2

open OMA.S_arxiv_2009_11077
open scoped BigOperators

/-- Forward direction: homotopy-sphere independence complexes force `¬ HasForbiddenCycle G`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ U : Set (Fin n), ContractibleSpace (IndependenceRealization G U) ∨
      ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv (IndependenceRealization G U) (SphereIn d))) →
    ¬ HasForbiddenCycle G

/-- Reverse direction: `¬ HasForbiddenCycle G` implies the homotopy-sphere property. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ HasForbiddenCycle G →
    ∀ U : Set (Fin n), ContractibleSpace (IndependenceRealization G U) ∨
      ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv (IndependenceRealization G U) (SphereIn d))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2009_11077.main := by
  intro h1 h2 n G
  exact ⟨h1 n G, h2 n G⟩

end OMA.R_arxiv_2009_11077_R2
