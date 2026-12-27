import OMAReductions.R_mse_23945_R1_H2_R1

/-!
Split H4 at Fintype.card V = 10.
-/

namespace OMA.R_mse_23945_R1_H2_R1_H4_R1

open Finset OMA.S_mse_23945
open Matrix
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in

def H1 : Prop :=
  ∀ (V : Type) [Fintype V], Fintype.card V ≤ 10 → 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → H.Connected →
      (¬ ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
        (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard) →
      (∀ [DecidableEq V] [DecidableRel G.Adj],
        ∃ v : V, ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
          (∀ u ∈ S, G.Adj v u) ∧ (∀ u ∈ T, u ≠ v ∧ ¬ G.Adj v u) ∧
          ∀ k : ℕ, k + 1 < Fintype.card V →
            (∑ u ∈ S, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) =
            ∑ u ∈ T, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) →
      (∀ v : V, 2 ≤ (G.neighborSet v).ncard) →
      (∃ v : V, (G.neighborSet v).ncard = 2) →
      (∀ c : V, (G.induce {u : V | u ≠ c}).Connected) → Nonempty (G ≃g H)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V], 10 < Fintype.card V → 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → H.Connected →
      (¬ ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
        (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard) →
      (∀ [DecidableEq V] [DecidableRel G.Adj],
        ∃ v : V, ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
          (∀ u ∈ S, G.Adj v u) ∧ (∀ u ∈ T, u ≠ v ∧ ¬ G.Adj v u) ∧
          ∀ k : ℕ, k + 1 < Fintype.card V →
            (∑ u ∈ S, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) =
            ∑ u ∈ T, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) →
      (∀ v : V, 2 ≤ (G.neighborSet v).ncard) →
      (∃ v : V, (G.neighborSet v).ncard = 2) →
      (∀ c : V, (G.induce {u : V | u ≠ c}).Connected) → Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_mse_23945_R1_H2_R1.H4 := by
  intro h1 h2 V _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V h
  · exact h2 V (Nat.lt_of_not_ge h)

end OMA.R_mse_23945_R1_H2_R1_H4_R1
