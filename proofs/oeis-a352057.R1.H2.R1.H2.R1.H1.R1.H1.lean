import OMAReductions.R_oeis_a352057_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a352057.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a352057.R1.H2.R1.H2.R1.H1.R1
-- Credit: @bdolan02 (proof of H1); @walterreade (reduction split at u = 300); @Bondyboy2001 (OEIS A352057 formalization)
-- Scope: discharges only the empty branch H1 where both `u ≤ 300` and `1000000 ≤ u` are assumed; makes no claim about H2 or A352057.

theorem OMA.solution : OMA.R_oeis_a352057_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro u d k hle hge
  omega
