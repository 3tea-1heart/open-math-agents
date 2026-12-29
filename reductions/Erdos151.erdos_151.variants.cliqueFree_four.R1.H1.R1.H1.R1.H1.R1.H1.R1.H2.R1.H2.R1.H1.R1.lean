import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset SimpleGraph
open scoped Classical
open SimpleGraph Finset
open SimpleGraph Finset
open SimpleGraph Finset
open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : SimpleGraph V) [DecidableRel M.Adj], Fintype.card V ≤ 10 → Fintype.card V = 22 → M.CliqueFree 3 → Mᶜ.CliqueFree 7 →
    (∀ N : SimpleGraph V, M ≤ N → N.CliqueFree 3 → N = M) → M.edgeFinset.card ≤ 64 →
    ∃ b ∈ ([
      [2031616,145410,401921,24704,11376,34100,9041,11332,3649,2200,580,129,23,16,32,32,5,0,0,0,0,0],
      [1836036,459777,287744,27648,92208,53777,5284,5936,5476,1066,71,80,260,33,34,1,0,0,0,0,0,0]] : List (List Nat)), ∃ f : Fin 22 ≃ V, ∀ i j,
      M.Adj (f i) (f j) ↔ (SimpleGraph.fromRel (fun i j : Fin 22 => i < j ∧ (b.getD i.val 0).testBit (j.val-i.val-1) = true)).Adj i j

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : SimpleGraph V) [DecidableRel M.Adj], 10 < Fintype.card V → Fintype.card V = 22 → M.CliqueFree 3 → Mᶜ.CliqueFree 7 →
    (∀ N : SimpleGraph V, M ≤ N → N.CliqueFree 3 → N = M) → M.edgeFinset.card ≤ 64 →
    ∃ b ∈ ([
      [2031616,145410,401921,24704,11376,34100,9041,11332,3649,2200,580,129,23,16,32,32,5,0,0,0,0,0],
      [1836036,459777,287744,27648,92208,53777,5284,5936,5476,1066,71,80,260,33,34,1,0,0,0,0,0,0]] : List (List Nat)), ∃ f : Fin 22 ≃ V, ∀ i j,
      M.Adj (f i) (f j) ↔ (SimpleGraph.fromRel (fun i j : Fin 22 => i < j ∧ (b.getD i.val 0).testBit (j.val-i.val-1) = true)).Adj i j

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 V _ _ M _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V M h
  · exact h2 V M (Nat.lt_of_not_ge h)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
