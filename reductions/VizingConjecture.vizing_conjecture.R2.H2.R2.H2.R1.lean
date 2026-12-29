import OMAReductions.R_VizingConjecture_vizing_conjecture_R2_H2_R2

/-!
Split H2 by Fintype.card α ≤ 10 vs 10 < Fintype.card α.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R2_H2_R2_H2_R1

open Classical SimpleGraph

def H1 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β), Fintype.card α ≤ 10 → (∃ a a', G.Adj a a') → (∃ b b', H.Adj b b') →
    4 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β), 10 < Fintype.card α → (∃ a a', G.Adj a a') → (∃ b b', H.Adj b b') →
    4 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R2_H2_R2.H2 := by
  intro h1 h2 α β _ _ _ _ G H
  by_cases h : Fintype.card α ≤ 10
  · exact h1 G H h
  · exact h2 G H (Nat.lt_of_not_ge h)

end OMA.R_VizingConjecture_vizing_conjecture_R2_H2_R2_H2_R1
