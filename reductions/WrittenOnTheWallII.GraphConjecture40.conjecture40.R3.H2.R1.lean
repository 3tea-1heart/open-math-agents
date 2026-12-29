import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3
import Mathlib

/-! Split the directed forest bound by the size of a vertex cover of the arcs. -/
-- Credit: @bigdegenenergy
-- Cycle and forest helpers adapted from the parent reduction by @queelius.

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3_H2_R1

open SimpleGraph

/-- The complement of an arc vertex cover induces a matching. One extra split vertex
can be kept because its neighbors lie in distinct components of that matching. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) (r : ℕ),
    r ≤ Fintype.card V → (∃ A B : Finset V, r + A.card + B.card ≤ Fintype.card V + 1 ∧
      ∀ u v, adj u v → u ∈ A ∨ v ∈ B) →
    Fintype.card V + r ≤ (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v,
        x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize

/-- The remaining case has an arc matching of at least `|V| - r + 2` edges by König's theorem.
Every maximum arc matching has at least two vertex-disjoint directed cycles. Removing one
arc per cycle would otherwise produce a path cover with fewer than r paths.
The residual bound therefore concerns a gap of at least two between path and matching deficiency. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (r : ℕ),
    3 ≤ r →
    (∀ v, ¬ adj v v) →
    (∃ P : Fin r → List V, (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) →
    (∀ k < r, ¬ ∃ P : Fin k → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) →
    (∀ u, (Finset.univ.filter (fun v => adj u v)).card ≠ 1) →
    (∀ v, (Finset.univ.filter (fun u => adj u v)).card ≠ 1) →
    (∀ u, (Finset.univ.filter (fun v => adj u v)).card ≠ 0 ∨
          (Finset.univ.filter (fun w => adj w u)).card ≠ 0) →
    (∃ v, Relation.TransGen adj v v) →
    (∀ u, ∃ P : Fin r → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain adj ∧ u ∉ P i) ∧ ∀ v, v ≠ u → ∃! i, v ∈ P i) →
    (∀ E : V → V → Prop, E < adj →
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize <
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ E u v))).largestInducedForestSize) →
    ¬ (∃ A B : Finset V, r + A.card + B.card ≤ Fintype.card V + 1 ∧
      ∀ u v, adj u v → u ∈ A ∨ v ∈ B) →
    Fintype.card V + r ≤ (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v,
        x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3.H2 := by
  intro h1 h2 V _ _ adj _ r hr hloop hcover hmin hout hin hiso hcycle hdel harc
  by_cases hs : (∃ A B : Finset V, r + A.card + B.card ≤ Fintype.card V + 1 ∧
    ∀ u v, adj u v → u ∈ A ∨ v ∈ B)
  · have hrV : r ≤ Fintype.card V := by
      by_contra! hlt
      let e := Fintype.equivFin V
      refine hmin _ hlt ⟨fun i => [e.symm i], fun i => by simp, ?_⟩
      intro v
      refine ⟨e v, by simp, ?_⟩
      intro j hj
      apply e.symm.injective
      simpa using (List.mem_singleton.mp hj).symm
    exact h1 V adj r hrV hs
  · exact h2 V adj r hr hloop hcover hmin hout hin hiso hcycle hdel harc hs

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3_H2_R1
