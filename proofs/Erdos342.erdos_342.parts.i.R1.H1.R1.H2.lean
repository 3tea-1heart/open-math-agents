import OMAReductions.R_Erdos342_erdos_342_parts_i_R1_H1_R1

-- Credit: @bdolan02
-- Source: https://www.erdosproblems.com/342
-- This is only the upper branch of @walterreade's split (receipt 151904)
-- of @desenyon's phase condition. As in Erdos342.erdos_342.test.a0,
-- the defining first term rules out this branch.

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_i_R1_H1_R1.H2 := by
  intro a hlarge hu
  have first : a 0 = 1 := hu.1
  rw [first] at hlarge
  exact (Nat.not_lt_of_ge (by decide : 1 ≤ 300) hlarge).elim
