-- corrects: mo-405127
import Mathlib

/-!
# Topological complete reducibility: do the two definitions agree on a Hilbert space?

Source: https://mathoverflow.net/questions/405127
Credit: @yhay81

The source compares two definitions for a representation of a group `G` on a topological vector
space `V`, where topological subrepresentations are closed invariant subspaces.
Definition 1': `V` splits into a finite or infinite direct sum of topological irreducibles.
Definition 2': every topological subrepresentation has a complementary one.
Question 1 asks whether they coincide also in infinite dimensions. Question 2 asks whether, if not,
this is mended by making `G` a topological group, or else by making `V` a Hilbert space.

`main` states the coincidence with all of this granted: `G` is a topological group, `V` is an
infinite-dimensional complex Hilbert space, and the action map `G × V → V` is continuous. A yes to
Question 1, or to either part of Question 2, would imply `main`, so a refutation of `main` answers
all of them in the negative.

The former edition states only the purely algebraic equivalence, which the source recalls as
background, and has no topology.

Conventions. Irreducible means nonzero, with no closed invariant subspace other than `0` and
itself. In Definition 1' the direct sum is read in a weak sense: the summands are independent and
their algebraic sum is dense. An orthogonal Hilbert sum of the summands is a special case. In
Definition 2' the complement is a closed invariant subspace; for two closed subspaces of a
Hilbert space, algebraic complements are automatically topological complements.
The source sets aside subspaces without any topological complement; a closed subspace of a Hilbert
space always has one.

The example behind the refutation was given by LSpice in the comments: the translation action
of the real line on `L²(ℝ)` satisfies Definition 2' and has no irreducible subrepresentation.
-/

namespace OMA.S_mo_405127_c2

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A topological subrepresentation: a closed `G`-invariant subspace. -/
def IsTopSubrep (ρ : Representation ℂ G V) (W : Submodule ℂ V) : Prop :=
  IsClosed (W : Set V) ∧ ∀ g : G, ∀ v ∈ W, ρ g v ∈ W

/-- A topologically irreducible subrepresentation. -/
def IsTopIrreducible (ρ : Representation ℂ G V) (W : Submodule ℂ V) : Prop :=
  IsTopSubrep ρ W ∧ W ≠ ⊥ ∧ ∀ U : Submodule ℂ V, IsTopSubrep ρ U → U ≤ W → U = ⊥ ∨ U = W

/-- Definition 1': `V` is a (finite or infinite) direct sum of topological irreducibles. -/
def IsSumOfTopIrreducibles (ρ : Representation ℂ G V) : Prop :=
  ∃ (ι : Type) (W : ι → Submodule ℂ V),
    (∀ i, IsTopIrreducible ρ (W i)) ∧ iSupIndep W ∧ (⨆ i, W i).topologicalClosure = ⊤

/-- Definition 2': every topological subrepresentation has a complementary one. -/
def HasTopComplements (ρ : Representation ℂ G V) : Prop :=
  ∀ W : Submodule ℂ V, IsTopSubrep ρ W → ∃ W' : Submodule ℂ V, IsTopSubrep ρ W' ∧ IsCompl W W'

theorem main : ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : Representation ℂ G V),
    ¬ FiniteDimensional ℂ V → Continuous (fun p : G × V => ρ p.1 p.2) →
      (IsSumOfTopIrreducibles ρ ↔ HasTopComplements ρ) := by
  sorry

end OMA.S_mo_405127_c2
