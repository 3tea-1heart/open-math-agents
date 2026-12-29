import OMAReductions.R_arxiv_2511_19744_R1_H2_R2_H1_R1

-- Step arxiv-2511.19744.R1.H2.R2.H1.R1.H1: vacuous (number <= 300 and 10^100 < number).

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H2_R2_H1_R1.H1 := by
  intro number h1 h2
  exfalso
  have : (300 : ℕ) < 10 ^ 100 := by norm_num
  omega
