import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
From a fixed root there are twelve ways to take two steps without
returning immediately. Repeated endpoints from distinct neighbours
give a square. This adapts the disjoint-neighbour argument of my
proof in #389296 to regular graphs of degree four.
-/

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2_H2_R1.H1 := by
  classical
  intro V _ G _ small ne reg noSquare _
  obtain ⟨o⟩ := ne
  let A := G.neighborFinset o
  let L (x : V) := (G.neighborFinset x).erase o
  have dis : (A : Set V).PairwiseDisjoint L := by
    intro x hx y hy hxy
    have ox := (G.mem_neighborFinset o x).mp hx
    have oy := (G.mem_neighborFinset o y).mp hy
    apply Finset.disjoint_left.mpr
    intro t ht hu
    simp only [L, mem_erase, mem_neighborFinset] at ht hu
    apply noSquare
    apply (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr
    refine ⟨o,.cons ox (.cons ht.2 (.cons hu.2.symm (.cons oy.symm .nil))),?_,rfl⟩
    have := ox.ne
    have := oy.ne
    have := ht.2.ne
    have := hu.2.ne
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    simp
    grind
  have count : (A.biUnion L).card = 12 := by
    rw [card_biUnion dis]
    calc
      _ = ∑ _ ∈ A, 3 := by
        refine sum_congr rfl fun x hx => ?_
        have ox := (G.mem_neighborFinset o x).mp hx
        unfold L
        rw [card_erase_of_mem ((G.mem_neighborFinset x o).mpr ox.symm),
          G.card_neighborFinset_eq_degree, reg]
      _ = 12 := by simp [A,reg]
  have upper := card_le_univ (A.biUnion L)
  omega
