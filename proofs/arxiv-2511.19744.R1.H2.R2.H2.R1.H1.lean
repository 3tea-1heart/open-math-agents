import OMAReductions.R_arxiv_2511_19744_R1_H2_R2_H2_R1

-- Step arxiv-2511.19744.R1.H2.R2.H2.R1.H1: vacuous window: number <= 300 contradicts the lower bound 10 ^ 100 on (a multiple of) number.

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H2_R2_H2_R1.H1 := by
  intro number missing h0
  intros
  exfalso
  have hb : (300 : ℕ) < 10 ^ 100 := by decide +kernel
  omega
