import OMAReductions.R_oeis_a137998_R1_H2_R1_H4_R1

theorem OMA.solution : OMA.R_oeis_a137998_R1_H2_R1_H4_R1.H1 := by
  intro n h1 h2 h3
  exfalso
  rw [Nat.mod_eq_of_lt (by omega)] at h3
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h3
  omega
