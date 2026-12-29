import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @huurou, @Genbox
-- uses note #3259074
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390705 (同じ命題の別分岐での証明、@jmillertasirio)

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ M _ atMostTen exactlyTwentyTwo
  exact False.elim (by omega)
