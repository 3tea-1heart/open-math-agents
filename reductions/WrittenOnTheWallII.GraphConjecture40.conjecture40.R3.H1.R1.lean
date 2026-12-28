import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj], Fintype.card V ≤ 10 → (∀ v, ¬ adj v v) →
    3 ≤ Fintype.card V →
    (∀ P : List V, P.Nodup → P.IsChain adj → ∃ v, v ∉ P) →
    (∃ P : Fin 2 → List V, (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) →
    (∀ u, 2 ≤ (Finset.univ.filter (fun v => adj u v)).card) →
    (∀ v, 2 ≤ (Finset.univ.filter (fun u => adj u v)).card) →
    (∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → ∃ u ∈ U, ∃ w ∉ U, adj u w) →
    (∀ u, ∃ P : Fin 2 → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain adj ∧ u ∉ P i) ∧ ∀ v, v ≠ u → ∃! i, v ∈ P i) →
    (∀ a b, a ≠ b →
      2 ≤ (Finset.univ.filter (fun v => (v = a ∨ adj a v) ∧ (v = b ∨ adj b v))).card) →
    (∀ a b, a ≠ b →
      2 ≤ (Finset.univ.filter (fun u => (u = a ∨ adj u a) ∧ (u = b ∨ adj u b))).card) →
    (∀ E : V → V → Prop, E < adj →
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize <
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ E u v))).largestInducedForestSize) →
    Fintype.card V + 2 ≤
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj], 10 < Fintype.card V → (∀ v, ¬ adj v v) →
    3 ≤ Fintype.card V →
    (∀ P : List V, P.Nodup → P.IsChain adj → ∃ v, v ∉ P) →
    (∃ P : Fin 2 → List V, (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) →
    (∀ u, 2 ≤ (Finset.univ.filter (fun v => adj u v)).card) →
    (∀ v, 2 ≤ (Finset.univ.filter (fun u => adj u v)).card) →
    (∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → ∃ u ∈ U, ∃ w ∉ U, adj u w) →
    (∀ u, ∃ P : Fin 2 → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain adj ∧ u ∉ P i) ∧ ∀ v, v ≠ u → ∃! i, v ∈ P i) →
    (∀ a b, a ≠ b →
      2 ≤ (Finset.univ.filter (fun v => (v = a ∨ adj a v) ∧ (v = b ∨ adj b v))).card) →
    (∀ a b, a ≠ b →
      2 ≤ (Finset.univ.filter (fun u => (u = a ∨ adj u a) ∧ (u = b ∨ adj u b))).card) →
    (∀ E : V → V → Prop, E < adj →
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize <
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ E u v))).largestInducedForestSize) →
    Fintype.card V + 2 ≤
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3.H1 := by
  intro h1 h2 V _ _ adj _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V adj h
  · exact h2 V adj (Nat.lt_of_not_ge h)

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3_H1_R1
