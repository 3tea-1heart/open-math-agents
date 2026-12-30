import OMAReductions.R_oeis_a227864_R1_H2_R3_H2_R1

/-!
The prime must exceed 8192. The small branch also requires p at most 10.
-/

theorem OMA.solution : OMA.R_oeis_a227864_R1_H2_R3_H2_R1.H1 := by
  intro p small large
  omega
