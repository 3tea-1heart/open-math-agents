import OMAReductions.R_oeis_a067992_R2_H3_R1_H2_R1

-- Credit: @huurou
-- Credit: @yy5652-hash, the first equality in L3
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/31485e8e06122b2f695222d58c6207e141071158/proofs/oeis-a067992.R2.H1.lean#L84-L95

theorem OMA.solution : OMA.R_oeis_a067992_R2_H3_R1_H2_R1.H2 := by
  intro a _ _ _ _ hfirst _ hgreedy
  have hadmissible : OMA.S_oeis_a067992.Admissible a 1 1 := by
    intro j hj hjfirst
    omega
  exact False.elim ((hgreedy 1 (by decide)).2.2 1 (by decide) hfirst hadmissible)
