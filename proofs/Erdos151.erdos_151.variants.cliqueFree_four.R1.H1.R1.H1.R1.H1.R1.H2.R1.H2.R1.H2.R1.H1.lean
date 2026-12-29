import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos151.erdos_151.variants.cliqueFree_four.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: the hypotheses
-- Fintype.card V ≤ 10 and Fintype.card V = 22 are contradictory.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @huurou, @Genbox, @jmillertasirio (same statement, other branch)

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ M _ atMostTen exactlyTwentyTwo
  exact False.elim (by omega)
