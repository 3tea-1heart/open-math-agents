import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos128.erdos_128.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R2.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @doncan-orozco

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ G hV n h12
  exfalso
  have h0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV)
  simp only [n, h0] at h12
  omega
