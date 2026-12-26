import OMAReductions.R_mo_491563_R1_H1_R2_H1_R1

-- Step mo-491563.R1.H1.R2.H1.R1.H1: vacuous window: n <= 300 contradicts the lower bound 2187 on (a multiple of) n.

theorem OMA.solution : OMA.R_mo_491563_R1_H1_R2_H1_R1.H1 := by
  intro n b h0
  intros
  exfalso
  have hb : (300 : ℕ) < 2187 := by decide +kernel
  omega
