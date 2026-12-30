import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/13c0701d496846b34a721f075bfde1d82bd1dffd/reductions/BealConjecture.beal_conjecture.R3.H3.R2.H3.R1.H3.R1.H2.R1.H2.R1.lean
-- Source: https://en.wikipedia.org/wiki/Beal_conjecture
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro r hr x z c hp hbig
  have hbound : (300 : ℕ) < 10 ^ 9 := by decide
  omega
