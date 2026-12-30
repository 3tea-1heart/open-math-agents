import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Join the inside set to the outside vertices that have no neighbors in it. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ hcap S T U hTS hUS hT hU
  let W := U.filter fun y => Disjoint T (S.filter (G.Adj y))
  have hWU : W ⊆ U := filter_subset _ _
  have hdis : Disjoint T W := disjoint_left.mpr fun x hx hxW =>
    (mem_compl.mp (hUS (hWU hxW))) (hTS hx)
  have cross (x y : V) (hx : x ∈ T) (hy : y ∈ W) : ¬G.Adj x y := by
    intro hxy
    exact disjoint_left.mp (mem_filter.mp hy).2 hx (mem_filter.mpr ⟨hTS hx, hxy.symm⟩)
  have hind : G.IsIndepSet (↑(T ∪ W) : Set V) := by
    intro x hx y hy hne
    rcases mem_union.mp (show x ∈ T ∪ W from hx) with hxT | hxW <;>
      rcases mem_union.mp (show y ∈ T ∪ W from hy) with hyT | hyW
    · exact hT hxT hyT hne
    · exact cross x y hxT hyW
    · exact fun hxy => cross y x hyT hxW hxy.symm
    · exact hU (hWU hxW) (hWU hyW) hne
  have h := hcap _ hind
  rwa [Set.ncard_coe_finset, card_union_of_disjoint hdis] at h
