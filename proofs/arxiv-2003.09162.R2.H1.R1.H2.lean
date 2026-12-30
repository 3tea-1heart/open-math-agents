import OMAReductions.R_arxiv_2003_09162_R2_H1_R1

-- Step arxiv-2003.09162.R2.H1.R1.H2: hypothesis H2 of reduction arxiv-2003.09162.R2.H1.R1
-- Credit: @yidakra
-- The hypotheses bound n from below by 300 and from above by 12, so the step holds vacuously.

theorem OMA.solution : OMA.R_arxiv_2003_09162_R2_H1_R1.H2 := by
  intro n
  intros
  exfalso
  omega
