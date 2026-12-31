import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  repeat intro _
  exfalso
  first
  | omega
  | simp_all [Nat.odd_iff, Nat.even_iff]
  | (apply absurd (⟨1⟩ : Nonempty _) ‹_›)
  | simp_all
  | norm_num at *
