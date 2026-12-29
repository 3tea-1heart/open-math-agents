import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R1_H2_R1

section
open Erdos1087 Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R1_H2_R1_H2_R1.H1 := by
  intro P
  refine (card_le_card (t := (P ×ˢ _ ∪ _).image fun t : ℝ² × ℝ² × ℝ² × ℝ² => {t.1, t.2.1, t.2.2.1, t.2.2.2})
    fun S hS => ?_).trans (card_image_le.trans <| (card_union_le _ _).trans_eq <| congrArg (· + _) <| card_product _ _)
  have ⟨⟨sub, hc⟩, hr⟩ := And.imp_left mem_powersetCard.1 (mem_filter.1 hS)
  rw [HasRepeatedDistance, ← Sym2.card_image_offDiag] at hr
  obtain ⟨p, hp, q, hq, hpq, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hr
    (f := Sym2.lift ⟨dist, dist_comm⟩) (forall_mem_image.2 fun x hx => mem_image_of_mem _ hx)
  rw [← Sym2.filter_image_mk_not_isDiag, ← sym2_eq_image] at hp hq
  by_cases h : ∃ u ∈ p, u ∈ q
  · obtain ⟨u, hu, hu'⟩ := h
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.1 hu
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hu'
    simp at hp hq he
    have hvw : v ≠ w := fun h => hpq (h ▸ rfl)
    obtain ⟨t, ht, ht'⟩ := exists_mem_notMem_of_card_lt_card (s := {u, v, w}) (t := S)
      (card_le_three.trans_lt (by omega))
    simp at ht'
    exact mem_image.2 ⟨(t,u,v,w), mem_union_left _ (by simp [@sub _, *]),
      eq_of_subset_of_card_le (by simp [insert_subset_iff, *])
        (hc.trans_le (card_eq_four.2 ⟨t, u, v, w, ht'.1, ht'.2.1, ht'.2.2, hp.2, hq.2, hvw, rfl⟩).ge)⟩
  · induction p using Sym2.ind with | _ x y =>
    induction q using Sym2.ind with | _ z w =>
    simp at h hp hq he
    exact mem_image.2 ⟨(x,y,z,w), mem_union_right _ (by simp [@sub _, *]),
      eq_of_subset_of_card_le (by simp [insert_subset_iff, *])
        (hc.trans_le (card_eq_four.2 ⟨x, y, z, w, hp.2, h.1.1, h.1.2, h.2.1, h.2.2, hq.2, rfl⟩).ge)⟩

end
