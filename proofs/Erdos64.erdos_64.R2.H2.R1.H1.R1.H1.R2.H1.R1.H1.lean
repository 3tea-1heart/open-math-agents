import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
A Moore bound for regular graphs without triangles or squares. Each
branch contains the first neighbour and all its onward neighbours.
Triangles and squares are exactly what could make these branches
overlap. The square construction is adapted from my proof in #390208.
-/

open SimpleGraph Finset

private theorem mooreBound {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (d : ℕ) (reg : ∀ v, G.degree v = d)
    (noSquare : ¬ cycleGraph 4 ⊑ G) (noTri : ¬ cycleGraph 3 ⊑ G) :
    d * d + 1 ≤ Fintype.card V := by
  classical
  have independent {x y : V} (ox : G.Adj o x) (oy : G.Adj o y) (xy : G.Adj x y) :
      False := by
    apply noTri
    apply (cycleGraph_isContained_iff (by decide : 2 < 3)).mpr
    refine ⟨o,.cons ox (.cons xy (.cons oy.symm .nil)),?_,rfl⟩
    have := ox.ne
    have := oy.ne
    have := xy.ne
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    simp
    grind
  let A := G.neighborFinset o
  let L (x : V) := insert x ((G.neighborFinset x).erase o)
  have dis : (A : Set V).PairwiseDisjoint L := by
    intro x hx y hy hxy
    have ox := (G.mem_neighborFinset o x).mp hx
    have oy := (G.mem_neighborFinset o y).mp hy
    apply Finset.disjoint_left.mpr
    intro t ht hu
    simp only [L, mem_insert, mem_erase, mem_neighborFinset] at ht hu
    rcases ht with rfl | ht
    · exact hu.elim hxy fun h => independent oy ox h.2
    rcases hu with rfl | hu
    · exact independent ox oy ht.2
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
  have count : (A.biUnion L).card = d * d := by
    rw [card_biUnion dis]
    calc
      _ = ∑ _ ∈ A, d := by
        refine sum_congr rfl fun x hx => ?_
        have ox := (G.mem_neighborFinset o x).mp hx
        have pos := ox.degree_pos_right
        unfold L
        rw [card_insert_of_notMem (by simp), card_erase_of_mem
          ((G.mem_neighborFinset x o).mpr ox.symm), G.card_neighborFinset_eq_degree]
        rw [Nat.sub_add_cancel pos, reg]
      _ = d * d := by simp [A,reg]
  have outside : o ∉ A.biUnion L := by
    intro h
    obtain ⟨x,hx,ho⟩ := mem_biUnion.mp h
    exact ((G.mem_neighborFinset o x).mp hx).ne (by simpa [L] using ho)
  have upper := card_le_univ (insert o (A.biUnion L))
  rwa [card_insert_of_notMem outside, count] at upper

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro V _ G _ small ne reg noSquare noTri
  obtain ⟨o⟩ := ne
  have lower := mooreBound G o 4 reg noSquare noTri
  omega
