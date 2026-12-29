import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The small-u branch misses the interval above 1811233322. -/
theorem OMA.solution : OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v small large
  exact (Nat.not_lt_of_ge (small.trans (by decide : 10 ≤ 1811233322)) large).elim
