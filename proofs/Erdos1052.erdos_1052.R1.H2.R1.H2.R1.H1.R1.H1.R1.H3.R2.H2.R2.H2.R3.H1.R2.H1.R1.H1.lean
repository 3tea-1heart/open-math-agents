import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3_H1_R2_H1_R1

-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H1.R1.lean#L143-L165 (via LTS Wiki)

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R3.H1.R2.H1.R1.H1: r <= 300 against the lower bound 2100 on every prime of the admissible set S
-- (adm_ge_2100 from the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3_H1_R2_H1_R1.H1 := by
  intro r h _
  refine ⟨0, ?_⟩
  intro n _ _ S hm hs hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
  exact absurd ((OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hm z).1 hz).1, hs z hz⟩) hp r hr).trans h) (by decide)
