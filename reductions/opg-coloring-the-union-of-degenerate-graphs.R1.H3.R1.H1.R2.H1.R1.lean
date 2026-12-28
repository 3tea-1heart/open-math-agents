import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1_H1_R2

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1_H1_R2_H1_R1

open OMA.S_opg_coloring_the_union_of_degenerate_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj], Fintype.card V ≤ 10 → 12 ≤ Fintype.card V → IsDegenerate F 1 → IsDegenerate D 2 → Disjoint F D →
    (F ⊔ D).Connected → (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Connected) →
    (∀ x y : V, x ≠ y → ((F ⊔ D).induce {u : V | u ≠ x ∧ u ≠ y}).Connected) →
    (∀ v : V, 5 ≤ (F ⊔ D).degree v) → 3 ≤ F.maxDegree → 4 ≤ D.maxDegree →
    5 * Fintype.card V + 3 ≤ 2 * (F ⊔ D).edgeFinset.card →
    (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Colorable 5) →
    (¬ ∃ (m : ℕ) (e : ZMod m ↪ V), 4 ≤ m ∧ Even m ∧
      (∀ i j, (F ⊔ D).Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1) ∧
      (∀ i, (F ⊔ D).degree (e i) ≤ 5)) →
    D.maxDegree = 4 → (F ⊔ D).Colorable 5

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj], 10 < Fintype.card V → 12 ≤ Fintype.card V → IsDegenerate F 1 → IsDegenerate D 2 → Disjoint F D →
    (F ⊔ D).Connected → (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Connected) →
    (∀ x y : V, x ≠ y → ((F ⊔ D).induce {u : V | u ≠ x ∧ u ≠ y}).Connected) →
    (∀ v : V, 5 ≤ (F ⊔ D).degree v) → 3 ≤ F.maxDegree → 4 ≤ D.maxDegree →
    5 * Fintype.card V + 3 ≤ 2 * (F ⊔ D).edgeFinset.card →
    (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Colorable 5) →
    (¬ ∃ (m : ℕ) (e : ZMod m ↪ V), 4 ≤ m ∧ Even m ∧
      (∀ i j, (F ⊔ D).Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1) ∧
      (∀ i, (F ⊔ D).degree (e i) ≤ 5)) →
    D.maxDegree = 4 → (F ⊔ D).Colorable 5

theorem main : H1 → H2 → OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1_H1_R2.H1 := by
  intro h1 h2 V _ _ F D _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V F D h
  · exact h2 V F D (Nat.lt_of_not_ge h)

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1_H1_R2_H1_R1
