import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n _ hn hmem
  have hmod : n % 39366 = n := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
