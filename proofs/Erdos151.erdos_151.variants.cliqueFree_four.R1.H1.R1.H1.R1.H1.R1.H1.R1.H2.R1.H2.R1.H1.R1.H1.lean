import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390698 (jmillertasirio)
-- 頂点数が22であることを代入すると、10以下という仮定に矛盾する。
theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro V _ _ M _ small size
  rw [size] at small
  exact absurd small (by decide)
