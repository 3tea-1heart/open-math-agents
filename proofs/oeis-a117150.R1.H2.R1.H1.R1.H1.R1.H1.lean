import OMAReductions.R_oeis_a117150_R1_H2_R1_H1_R1_H1_R1

/-! Credit: @Zihanbubu. Sources: https://oeis.org/A117150, https://oeis.org/A117149
The parent's step_bound proves this parity growth estimate. -/

theorem OMA.solution : OMA.R_oeis_a117150_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.R_oeis_a117150_R1_H2_R1_H1_R1_H1_R1.step_bound
