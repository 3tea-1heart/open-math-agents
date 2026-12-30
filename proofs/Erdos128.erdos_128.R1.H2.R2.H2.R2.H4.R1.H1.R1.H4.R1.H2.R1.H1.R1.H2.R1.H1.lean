import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-! Count the choices in each pool that contain the endpoints assigned to it. -/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro V _ _ G A B C k l hAB hABC hCover
  classical
  dsimp only
  let P := B.powersetCard k
  let Q := C.powersetCard l
  have count (D B' : Finset V) (k' : ℕ) (hD : D ⊆ B') :
      (∑ U ∈ B'.powersetCard k', if D ⊆ U then 1 else 0) =
        if #D ≤ k' then (#B' - #D).choose (k' - #D) else 0 := by
    rw [← card_filter]
    split_ifs with h
    · exact card_filter_powersetCard_subset D B' k' hD h
    · apply card_eq_zero.mpr
      ext U
      simp only [mem_filter, notMem_empty, iff_false]
      intro ⟨hU, hDU⟩
      exact h ((card_le_card hDU).trans_eq (mem_powersetCard.mp hU).2)
  have hBC : Disjoint B C := hABC.mono_left subset_union_right
  change (∑ U ∈ P, ∑ W ∈ Q, _) = _
  calc
    (∑ U ∈ P, ∑ W ∈ Q, (G.induce (↑(A ∪ U ∪ W) : Set V)).edgeSet.ncard) =
        ∑ U ∈ P, ∑ W ∈ Q, ∑ e ∈ G.edgeFinset, if e.toFinset ⊆ A ∪ U ∪ W then 1 else 0 := by
      apply sum_congr rfl
      intro U _
      apply sum_congr rfl
      intro W _
      rw [← card_filter, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      exact (G.card_filter_edgeFinset_toFinset_subset (A ∪ U ∪ W)).symm
    _ = ∑ e ∈ G.edgeFinset, ∑ U ∈ P, ∑ W ∈ Q, if e.toFinset ⊆ A ∪ U ∪ W then 1 else 0 := by
      simp_rw [sum_comm (s := Q) (t := G.edgeFinset)]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e _
      let D := e.toFinset ∩ B
      let E := e.toFinset ∩ C
      have splitEndpoints (U W : Finset V) (hU : U ⊆ B) (hW : W ⊆ C) :
          e.toFinset ⊆ A ∪ U ∪ W ↔ D ⊆ U ∧ E ⊆ W := by
        constructor
        · intro hSub
          constructor
          · intro x hx
            obtain ⟨hxE, hxB⟩ := mem_inter.mp hx
            rcases mem_union.mp (hSub hxE) with hxAU | hxW
            · exact (mem_union.mp hxAU).resolve_left (fun hxA => disjoint_left.mp hAB hxA hxB)
            · exact (disjoint_left.mp hBC hxB (hW hxW)).elim
          · intro x hx
            obtain ⟨hxE, hxC⟩ := mem_inter.mp hx
            exact (mem_union.mp (hSub hxE)).resolve_left
              (fun hxAU => disjoint_left.mp hABC (union_subset_union_right hU hxAU) hxC)
        · rintro ⟨hDU, hEW⟩ x hx
          have hxCover : x ∈ A ∪ B ∪ C := by rw [hCover]; exact mem_univ x
          rcases mem_union.mp hxCover with hxAB | hxC
          · rcases mem_union.mp hxAB with hxA | hxB
            · exact mem_union_left _ (mem_union_left _ hxA)
            · exact mem_union_left _ (mem_union_right _ (hDU (mem_inter.mpr ⟨hx, hxB⟩)))
          · exact mem_union_right _ (hEW (mem_inter.mpr ⟨hx, hxC⟩))
      calc
        (∑ U ∈ P, ∑ W ∈ Q, if e.toFinset ⊆ A ∪ U ∪ W then 1 else 0) =
          ∑ U ∈ P, ∑ W ∈ Q, (if D ⊆ U then 1 else 0) * (if E ⊆ W then 1 else 0) := by
            apply sum_congr rfl
            intro U hU
            apply sum_congr rfl
            intro W hW
            have hSplit := splitEndpoints U W (mem_powersetCard.mp hU).1 (mem_powersetCard.mp hW).1
            simp only [hSplit]
            by_cases hDU : D ⊆ U <;> by_cases hEW : E ⊆ W <;> simp [hDU, hEW]
        _ = (∑ U ∈ P, if D ⊆ U then 1 else 0) * (∑ W ∈ Q, if E ⊆ W then 1 else 0) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro U _
          rw [mul_sum]
        _ = _ := by
          dsimp only [P, Q]
          rw [count D B k inter_subset_right, count E C l inter_subset_right]
