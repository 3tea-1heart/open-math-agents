import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
In a bipartite graph, a two-step walk ends on its starting side.
With no squares, distinct branches from one root give disjoint
sets of such endpoints. The branch count adapts my #389296.
Apply it on both sides of an edge incident to a vertex of degree
at least four to get at least nine plus seven vertices.
-/

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro V G _ _ _ small deg _ sq bip high
  obtain ⟨color, proper⟩ := bip
  obtain ⟨o, large⟩ := high
  obtain ⟨p, op⟩ := (G.degree_pos_iff_exists_adj o).mp (by omega)
  let side (v : V) := univ.filter (fun w => color w = color v)
  have lower (v : V) : 2 * G.degree v + 1 ≤ (side v).card := by
    let A := G.neighborFinset v
    let L (x : V) := (G.neighborFinset x).erase v
    have mem (x : V) : x ∈ A ↔ G.Adj v x := by simp [A]
    have dis : (A : Set V).PairwiseDisjoint L := by
      intro x hx y hy hxy
      apply Finset.disjoint_left.mpr
      intro t ht hu
      simp only [L, mem_erase, mem_neighborFinset] at ht hu
      exact sq t x v y ht.1 hxy ht.2.symm ((mem x).mp hx) hu.2.symm ((mem y).mp hy)
    have count : 2 * G.degree v ≤ (A.biUnion L).card := by
      rw [card_biUnion dis]
      calc
        _ = ∑ _ ∈ A, 2 := by simp [A,mul_comm]
        _ ≤ _ := by
          apply sum_le_sum
          intro x hx
          have e := (mem x).mp hx
          unfold L
          rw [card_erase_of_mem ((G.mem_neighborFinset x v).mpr e.symm),
            G.card_neighborFinset_eq_degree]
          have := deg x
          omega
    have sub : insert v (A.biUnion L) ⊆ side v := by
      intro t ht
      simp only [side, mem_filter, mem_univ, true_and]
      rcases mem_insert.mp ht with rfl | ht
      · rfl
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp ht
      have h1 := proper v x ((mem x).mp hx)
      have h2 := proper x t ((G.mem_neighborFinset x t).mp (mem_erase.mp h).2)
      cases ev : color v <;> cases ex : color x <;> cases et : color t <;> grind
    have cap := card_le_card sub
    rw [card_insert_of_notMem (by simp [L])] at cap
    exact (Nat.add_le_add_right count 1).trans cap
  have dis : Disjoint (side o) (side p) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    exact proper o p op ((mem_filter.mp ht).2.symm.trans (mem_filter.mp hu).2)
  have cap := card_le_univ (side o ∪ side p)
  rw [card_union_of_disjoint dis] at cap
  have := lower o
  have := lower p
  have := deg p
  omega
