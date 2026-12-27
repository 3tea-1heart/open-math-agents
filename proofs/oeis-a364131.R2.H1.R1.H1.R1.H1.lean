import OMAReductions.R_oeis_a364131_R2_H1_R1_H1_R1

-- Source: https://oeis.org/A364131
-- Credit: Sudharsan Rajendiran

theorem OMA.solution : OMA.R_oeis_a364131_R2_H1_R1_H1_R1.H1 := by
  intro S h2 _ hp
  exact False.elim ((by decide : ¬ (17 : ℕ) ≤ 2) (hp 2 h2).2.1)

