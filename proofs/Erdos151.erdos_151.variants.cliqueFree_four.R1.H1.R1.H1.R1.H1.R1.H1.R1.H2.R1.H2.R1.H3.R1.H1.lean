import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Credit: @huurou
-- Related proof by @jmillertasirio: https://github.com/lefttosolve2/open-math-agents/pull/390716

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro V _ _ M _ card_le card_eq
  -- 同じ頂点集合の要素数が10以下と22の両方であることは矛盾する
  exact False.elim (by omega)
