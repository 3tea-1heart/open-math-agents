import OMAReductions.R_oeis_a069056_R3_H2_R1_H2_R1

-- The first two forced primes also appear in the accepted cardinality lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c1da4d74ffbe02265e9c75e2d4f42ca3b75487c5/proofs/oeis-a069056.R3.H2.R1.H1.lean#L11-L12

theorem OMA.solution : OMA.R_oeis_a069056_R3_H2_R1_H2_R1.H2 := by
  intro P h3 _ h2 _ closed
  have h7 : 7 ∈ P := closed 2 h2 7 (by decide) (by decide)
  exact h3 (closed 7 h7 3 (by decide) (by decide))
