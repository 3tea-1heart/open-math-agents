import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Orient each induced edge from one exclusive neighborhood into the other. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ G hTF a c
  dsimp only
  let A := (G.neighborSet a).toFinset
  let C := (G.neighborSet c).toFinset
  let L := A ∪ C
  let pairEdge : V × V → Sym2 V := fun v => s(v.1, v.2)
  let edges := G.edgeFinset.filter fun e => e.toFinset ⊆ L
  have hA {x y : V} (hx : x ∈ A) (hy : y ∈ A) : ¬ G.Adj x y := by
    intro h
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF a)
      (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) h.ne h
  have hC {x y : V} (hx : x ∈ C) (hy : y ∈ C) : ¬ G.Adj x y := by
    intro h
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF c)
      (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) h.ne h
  have hSub : edges ⊆ ((A \ C) ×ˢ (C \ A)).image pairEdge := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨he, hxy⟩ := mem_filter.mp he
      have hAdj : G.Adj x y := G.mem_edgeFinset.mp he
      have hx : x ∈ L := hxy (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
      have hy : y ∈ L := hxy (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))
      have orient {u v : V} (hu : u ∈ A) (hv : v ∈ C) (h : G.Adj u v) :
          (u, v) ∈ (A \ C) ×ˢ (C \ A) :=
        mem_product.mpr ⟨mem_sdiff.mpr ⟨hu, fun huc => hC huc hv h⟩,
          mem_sdiff.mpr ⟨hv, fun hva => hA hu hva h⟩⟩
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact (hA hx hy hAdj).elim
      · exact mem_image.mpr ⟨(x, y), orient hx hy hAdj, rfl⟩
      · exact mem_image.mpr ⟨(y, x), orient hy hx hAdj.symm, Sym2.eq_swap⟩
      · exact (hC hx hy hAdj).elim
  have hCardA : #(A \ C) = #L - (G.neighborSet c).ncard := by
    rw [Set.ncard_eq_toFinset_card']
    change #(A \ C) = #L - #C
    rw [← union_sdiff_right A C]
    exact card_sdiff_of_subset (subset_union_right : C ⊆ L)
  have hCardC : #(C \ A) = #L - (G.neighborSet a).ncard := by
    rw [Set.ncard_eq_toFinset_card']
    change #(C \ A) = #L - #A
    rw [← union_sdiff_left A C]
    exact card_sdiff_of_subset (subset_union_left : A ⊆ L)
  change (G.induce (↑L : Set V)).edgeSet.ncard ≤ _
  rw [Set.ncard_eq_toFinset_card']
  change #(G.induce (↑L : Set V)).edgeFinset ≤ _
  rw [← G.card_filter_edgeFinset_toFinset_subset]
  calc
    #edges ≤ #(((A \ C) ×ˢ (C \ A)).image pairEdge) := card_le_card hSub
    _ ≤ #((A \ C) ×ˢ (C \ A)) := card_image_le
    _ = (#L - (G.neighborSet a).ncard) * (#L - (G.neighborSet c).ncard) := by
      rw [card_product, hCardA, hCardC, Nat.mul_comm]
