import OMAReductions.R_mo_171428_R1_H2_R1

open Set MeasureTheory Cardinal
open scoped Cardinal

theorem OMA.solution : OMA.R_mo_171428_R1_H2_R1.H1 := by
  intro H hpos
  by_contra hle
  push_neg at hle
  have hcnt : (H : Set ℝ).Countable := le_aleph0_iff_set_countable.mp hle
  exact hpos.ne' (dimH_countable hcnt)
