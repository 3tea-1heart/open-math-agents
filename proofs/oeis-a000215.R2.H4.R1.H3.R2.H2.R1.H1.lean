import OMAReductions.R_oeis_a000215_R2_H4_R1_H3_R2_H2_R1

-- Step oeis-a000215.R2.H4.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a000215.R2.H4.R1.H3.R2.H2.R1
-- Credit: @SultanovIlnur
-- Finite check over the multiples of 16 up to 304. The only ones with x^4 - 1 dividing 2^x - 1
-- are 16 and 256, both powers of 2, which the hypotheses exclude; the rest are decided directly.

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H3_R2_H2_R1.H1 := by
  intro x h1 h2 h3 _ h5 _ _ _ _
  interval_cases x <;>
    first
      | omega
      | exact (h5 ⟨4, rfl⟩).elim
      | exact (h5 ⟨8, rfl⟩).elim
      | decide
