import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1

-- Step oeis-a002450.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1
-- Credit: @bobcy2015

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1
  intro n hn1 hn2 hnodd hres
  have hmod : n % 131072 = n := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hres
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hres
  omega
