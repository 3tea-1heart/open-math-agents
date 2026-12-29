import OMAReductions.R_mo_315114_R1_H1_R1

open OMA.S_mo_315114 Filter

theorem OMA.solution : OMA.R_mo_315114_R1_H1_R1.H1 := by
  intro G
  have hmono : Monotone (countSemiprimes G) := by
    intro a b hab
    classical
    unfold countSemiprimes
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab))
  refine ⟨hmono, fun hunb => tendsto_atTop_atTop.mpr fun M => ?_⟩
  obtain ⟨N, hN⟩ := hunb M
  exact ⟨N, fun K hNK => le_trans hN (hmono hNK)⟩
