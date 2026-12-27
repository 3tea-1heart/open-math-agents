import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H4_R1

-- Step Arxiv.2107.12475.CollatzLike.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction Arxiv.2107.12475.CollatzLike.R1.H2.R1.H2.R1.H1.R1.H4.R1
-- Credit: @SultanovIlnur
-- Vacuous window: for n <= 308 we have n % 39366 = n, and every listed residue is at least 19818,
-- so the membership hypothesis cannot hold.

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro n _ h2 h3 _
  rw [Nat.mod_eq_of_lt (by omega)] at h3
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h3
  omega
