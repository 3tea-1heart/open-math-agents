import OMAReductions.R_Kourovka_8_8_kourovka_8_8b_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A noncommuting pair precludes the commutative case. -/

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8b_R1_H3_R1_H2_R1.H1 := by
  intro G _ hcomm _ hp
  obtain ⟨x, y, hxy⟩ := hp
  exact (hxy (hcomm x y)).elim
