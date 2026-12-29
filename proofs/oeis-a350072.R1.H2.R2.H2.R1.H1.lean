import OMAReductions.R_oeis_a350072_R1_H2_R2_H2_R1

-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7be464f55f9c332651cc2986cd11db54558513ee/proofs/oeis-a350072.R1.H2.R2.H2.R1.H1.lean
-- The assumed residue of 2 is impossible. Eliminate the equality directly.
theorem OMA.solution : OMA.R_oeis_a350072_R1_H2_R2_H2_R1.H1 :=
  fun _ h _ f => nomatch (f 2 h).2.1
