import OMAReductions.R_VizingConjecture_vizing_conjecture_R3_H2_R2_H2_R1

/-!
Split H1 by Fintype.card α ≤ 10 vs 10 < Fintype.card α.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R2_H2_R1_H1_R1

open SimpleGraph Finset
open SimpleGraph
open SimpleGraph Finset
open SimpleGraph Finset
open Finset
open Finset SimpleGraph
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in

def H1 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β), Fintype.card α ≤ 10 → 3 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    (¬ ∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y) →
    (¬ ∃ d : β → Fin H.dominationNumber, ∀ x y, x ≠ y → d x = d y → H.Adj x y) →
    (¬ ∃ S : Finset α, S.card = G.dominationNumber ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z, ¬ (G.Adj x z ∧ G.Adj y z)) →
    (¬ ∃ T : Finset β, T.card = H.dominationNumber ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H.Adj x y ∧ ∀ z, ¬ (H.Adj x z ∧ H.Adj y z)) →
    G.dominationNumber = 4 →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β), 10 < Fintype.card α → 3 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    (¬ ∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y) →
    (¬ ∃ d : β → Fin H.dominationNumber, ∀ x y, x ≠ y → d x = d y → H.Adj x y) →
    (¬ ∃ S : Finset α, S.card = G.dominationNumber ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z, ¬ (G.Adj x z ∧ G.Adj y z)) →
    (¬ ∃ T : Finset β, T.card = H.dominationNumber ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H.Adj x y ∧ ∀ z, ¬ (H.Adj x z ∧ H.Adj y z)) →
    G.dominationNumber = 4 →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R2_H2_R1.H1 := by
  intro h1 h2 α β _ _ _ _ G H
  by_cases h : Fintype.card α ≤ 10
  · exact h1 G H h
  · exact h2 G H (Nat.lt_of_not_ge h)

end OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R2_H2_R1_H1_R1
