import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H3_R1

-- Step DescartesNumber.descartes_number_unique.R1.H2.R1.H3.R1.H3.R1.H1: vacuous window: m <= 300 contradicts the lower bound 1180059166946008616862681632688223081 on (a multiple of) m.

theorem OMA.solution : OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro m w h0
  intros
  exfalso
  have hb : (300 : ℕ) < 1180059166946008616862681632688223081 := by decide +kernel
  omega
