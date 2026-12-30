import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @damred

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: adm_ge_2100 (merged reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1) gives
-- 2100 <= r for r in S, against r <= 300.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r h
  refine ⟨0, ?_⟩
  intro n _ _ S hm hs hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
  exact absurd ((OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hm z).1 hz).1, hs z hz⟩) hp r hr).trans h) (by decide)
