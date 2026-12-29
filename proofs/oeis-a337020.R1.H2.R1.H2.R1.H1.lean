import OMAReductions.R_oeis_a337020_R1_H2_R1_H2_R1

-- Step oeis-a337020.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a337020.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156349

theorem OMA.solution : OMA.R_oeis_a337020_R1_H2_R1_H2_R1.H1 := by
  intro n k lo _ mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  omega
