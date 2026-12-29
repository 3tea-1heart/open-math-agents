-- corrects: mo-462475
import Mathlib

/-!
# Positive CNF systems with several minimal and several minimum solutions, in the plane setting

Source: https://mathoverflow.net/questions/462475
Credit: @yhay81

A positive CNF system on a finite set `V` of variables is a finite set of clauses, each clause a
set of variables (no negated literals). An assignment is identified with the set `T` of variables
that are true.

Question QB asks whether one can construct such a system with both several inclusion-minimal
solutions of non-minimum cardinality and several solutions of minimum cardinality. The source then
asks what QB becomes when the variables are the vertices of a planar graph whose faces have
degree 4 and the variables of every clause form a connected subgraph.

Stated here is a positive answer to QB under these restrictions, hence also without them.
The word several is covered for every meaning of it: for each `k` there is a system with at least
`k` solutions of each of the two kinds. The former edition stated only QB without the restrictions.
A comment under the question says that the equivalence with vertex cover answers QB. The proof given
with this edition uses other systems: the graph is `K_{2,2k+1}`, and there are two clauses.

Not treated: question QA (the complexity of finding an inclusion-minimal solution, and a solution
of minimum cardinality), neither in general nor under the restrictions.

Convention: a plane embedding of a connected graph is given by a rotation system, that is, a
cyclic order of the darts (oriented edges) leaving each vertex. The faces, the outer one included,
are the cycles of `rot * flip`, the degree of a face is the length of its cycle, and the embedding
is in the plane when Euler's formula `V + F = E + 2` holds.
-/

namespace OMA.S_mo_462475_c2

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The permutation of the darts of `G` that reverses every dart. -/
def flip (G : SimpleGraph V) : Equiv.Perm G.Dart :=
  ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm, fun d => d.symm_symm, fun d => d.symm_symm⟩

/-- `rot` is the rotation system of a plane embedding of the connected graph `G` in which every
face has degree 4. -/
structure IsPlaneQuadrangulation (G : SimpleGraph V) [DecidableRel G.Adj]
    (rot : Equiv.Perm G.Dart) : Prop where
  /-- the graph is connected -/
  connected : G.Connected
  /-- `rot` maps a dart to a dart leaving the same vertex -/
  source : ∀ d, (rot d).fst = d.fst
  /-- the darts leaving a vertex form a single cycle of `rot` -/
  cyclic : ∀ d e : G.Dart, d.fst = e.fst → rot.SameCycle d e
  /-- every face has degree 4 -/
  faces : ∀ d, Function.minimalPeriod (rot * flip G) d = 4
  /-- Euler's formula for the plane: `V + F = E + 2` -/
  euler : Fintype.card V + (rot * flip G).cycleType.card = G.edgeFinset.card + 2

/-- `T` satisfies the system `C`: every clause contains a true variable. -/
def IsSolution (C : Finset (Finset V)) (T : Finset V) : Prop :=
  ∀ c ∈ C, (c ∩ T).Nonempty

/-- `T` is a solution, and no proper subset of `T` is a solution. -/
def IsInclusionMinimal (C : Finset (Finset V)) (T : Finset V) : Prop :=
  IsSolution C T ∧ ∀ S, S ⊂ T → ¬ IsSolution C S

/-- `T` is a solution, and no solution has fewer elements. -/
def IsMinimum (C : Finset (Finset V)) (T : Finset V) : Prop :=
  IsSolution C T ∧ ∀ S, IsSolution C S → T.card ≤ S.card

/-- For every `k` there is a positive CNF system on the vertices of a plane graph with all faces
of degree 4, with connected clauses, that has at least `k` solutions of minimum cardinality and at
least `k` inclusion-minimal solutions that are not of minimum cardinality. -/
theorem main : ∀ k : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (_ : DecidableRel G.Adj) (rot : Equiv.Perm G.Dart) (C : Finset (Finset V)),
    IsPlaneQuadrangulation G rot ∧
    (∀ c ∈ C, (G.induce (c : Set V)).Connected) ∧
    k ≤ {T : Finset V | IsMinimum C T}.ncard ∧
    k ≤ {T : Finset V | IsInclusionMinimal C T ∧ ¬ IsMinimum C T}.ncard := by
  sorry

end OMA.S_mo_462475_c2
