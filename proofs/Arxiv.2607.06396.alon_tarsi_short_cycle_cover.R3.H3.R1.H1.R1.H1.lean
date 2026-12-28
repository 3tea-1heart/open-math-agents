import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H3_R1_H1_R1.H1 := by
  intro V _ _ G _ hV hbr _ hg
  apply Arxiv.«2607.06396».exists_cover_of_isAcyclic G _ hbr
  intro a p hp
  have h1 := hg a p hp
  have h2 := hp.support_nodup.length_le_card
  simp only [List.length_tail, SimpleGraph.Walk.length_support] at h2
  omega
