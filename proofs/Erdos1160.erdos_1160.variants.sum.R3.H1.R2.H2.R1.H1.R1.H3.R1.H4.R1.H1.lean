import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H3_R1_H4_R1

-- Step Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1: hypothesis H1 of reduction Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H1.R1.H3.R1.H4.R1
-- Credit: @yidakra
-- The hypotheses bound Nat.card S from below by 1000 and from above by 100, so the step holds vacuously.

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro S
  intros
  exfalso
  omega
