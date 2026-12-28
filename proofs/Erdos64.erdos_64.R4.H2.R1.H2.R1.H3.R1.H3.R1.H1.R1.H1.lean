import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! In the small branch the assumed lower bound already rules out the graph. -/

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro V G _ _ upper _ _ _ _ _ _ _ _ _ _ _ _ _ _ lower
  exact absurd (lower.trans upper) (by decide)
