import OMAReductions.R_oeis_a257312_R1

-- Original proof: @dogaozden (PR #219003). Shortened by @QX-410.
-- The propagation theorem of @survexman has precisely the type of H2.
theorem OMA.solution : OMA.R_oeis_a257312_R1.H2 :=
  OMA.R_oeis_a257312_R1.propagate
