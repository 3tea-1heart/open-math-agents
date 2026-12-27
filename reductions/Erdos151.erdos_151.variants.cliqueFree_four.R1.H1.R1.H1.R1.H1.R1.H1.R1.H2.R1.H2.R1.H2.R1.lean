import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical
open SimpleGraph Finset
open SimpleGraph Finset
open SimpleGraph Finset
open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : SimpleGraph V) [DecidableRel M.Adj], Fintype.card V ≤ 10 → Fintype.card V = 22 → M.CliqueFree 3 → Mᶜ.CliqueFree 7 →
    (∀ N : SimpleGraph V, M ≤ N → N.CliqueFree 3 → N = M) → M.edgeFinset.card = 65 →
    ∃ b ∈ ([
      [1785856,937984,295872,99024,43170,43154,16788,4297,4865,1600,24,48,85,21,4,1,0,0,1,0,0,0],
      [1884160,888832,329504,82784,35114,34986,20772,5201,321,80,1097,280,24,3,16,4,2,2,1,0,0,0],
      [1933312,864256,148620,82484,34831,33352,16528,10792,330,147,1312,25,162,7,16,8,2,1,1,0,0,0],
      [1728512,966656,266406,132619,37008,17441,1324,397,312,90,648,672,328,82,16,8,2,1,1,0,0,0],
      [1351681,368640,19526,6407,98376,12306,9364,4440,1571,2144,1108,200,337,84,1,0,1,0,4,1,0,0],
      [1359873,364544,6195,20642,20642,8515,2322,12804,6273,673,168,804,396,63,0,0,0,0,4,1,0,0]] : List (List Nat)), ∃ f : Fin 22 ≃ V, ∀ i j,
      M.Adj (f i) (f j) ↔ (SimpleGraph.fromRel (fun i j : Fin 22 => i < j ∧ (b.getD i.val 0).testBit (j.val-i.val-1) = true)).Adj i j

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : SimpleGraph V) [DecidableRel M.Adj], 10 < Fintype.card V → Fintype.card V = 22 → M.CliqueFree 3 → Mᶜ.CliqueFree 7 →
    (∀ N : SimpleGraph V, M ≤ N → N.CliqueFree 3 → N = M) → M.edgeFinset.card = 65 →
    ∃ b ∈ ([
      [1785856,937984,295872,99024,43170,43154,16788,4297,4865,1600,24,48,85,21,4,1,0,0,1,0,0,0],
      [1884160,888832,329504,82784,35114,34986,20772,5201,321,80,1097,280,24,3,16,4,2,2,1,0,0,0],
      [1933312,864256,148620,82484,34831,33352,16528,10792,330,147,1312,25,162,7,16,8,2,1,1,0,0,0],
      [1728512,966656,266406,132619,37008,17441,1324,397,312,90,648,672,328,82,16,8,2,1,1,0,0,0],
      [1351681,368640,19526,6407,98376,12306,9364,4440,1571,2144,1108,200,337,84,1,0,1,0,4,1,0,0],
      [1359873,364544,6195,20642,20642,8515,2322,12804,6273,673,168,804,396,63,0,0,0,0,4,1,0,0]] : List (List Nat)), ∃ f : Fin 22 ≃ V, ∀ i j,
      M.Adj (f i) (f j) ↔ (SimpleGraph.fromRel (fun i j : Fin 22 => i < j ∧ (b.getD i.val 0).testBit (j.val-i.val-1) = true)).Adj i j

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ M _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V M h
  · exact h2 V M (Nat.lt_of_not_ge h)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
