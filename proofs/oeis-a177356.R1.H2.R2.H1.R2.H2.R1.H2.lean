import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R2_H2_R1

-- Credit: @ErwinTxp
-- The parent restricts the base to at most 256, below the splitting point.

theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H1_R2_H2_R1.H2 := by
  intro b n hb _ hmax
  exact (Nat.not_lt_of_ge (hmax.trans (by decide : 256 ≤ 300)) hb).elim
