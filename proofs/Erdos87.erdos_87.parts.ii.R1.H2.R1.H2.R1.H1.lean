import OMAReductions.R_Erdos87_erdos_87_parts_ii_R1_H2_R1_H2_R1

/-!
Proof of `Erdos87.erdos_87.parts.ii.R1.H2.R1.H2.R1.H1` using the lemma
`OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R1_H2_R1.bounded_gap` proved in the
reduction module.
-/

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R1_H2_R1.bounded_gap
