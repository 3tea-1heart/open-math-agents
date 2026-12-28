import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki, PR #392036)
-- Credit: @huurou (original proof on twin branch; related proof by @jmillertasirio PR #390716)

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro V _ _ M _ card_le card_eq
  exact False.elim (by omega)
