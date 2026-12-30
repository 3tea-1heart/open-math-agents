import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R1

-- Step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/442205fbb32724597a1ad2c02af95c27652b30dd/reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R1.H1.R1.lean

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R1.H1 := by
  intro V _ _ G s hmax _ _ _ _ _ _ hmin
  exact False.elim ((by decide : ¬ (46 : ℕ) ≤ 10) (hmin.trans hmax))
