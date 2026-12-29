import OMAReductions.R_oeis_a269304_R3_H2_R1_H1_R1

-- Step oeis-a269304.R3.H2.R1.H1.R1.H1: for each m in [4, 304] with m % 4 = 2 and 3 ∣ m the orbits of m and m + 1 under step meet.
-- The merge indices i, j come from an offline run; each case is checked by decide +kernel.

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a269304_R3_H2_R1_H1_R1.H1 := by
  intro m h1 h2 h3 h4 _ _
  interval_cases m <;> first | omega | (refine ⟨1, 2, ?_⟩; decide +kernel) | (refine ⟨1, 1, ?_⟩; decide +kernel) | (refine ⟨3, 3, ?_⟩; decide +kernel) | (refine ⟨4, 2, ?_⟩; decide +kernel) | (refine ⟨1, 4, ?_⟩; decide +kernel) | (refine ⟨1, 3, ?_⟩; decide +kernel) | (refine ⟨1, 10, ?_⟩; decide +kernel) | (refine ⟨5, 1, ?_⟩; decide +kernel) | (refine ⟨3, 4, ?_⟩; decide +kernel) | (refine ⟨1, 5, ?_⟩; decide +kernel) | (refine ⟨6, 12, ?_⟩; decide +kernel) | (refine ⟨5, 2, ?_⟩; decide +kernel) | (refine ⟨11, 6, ?_⟩; decide +kernel) | (refine ⟨3, 2, ?_⟩; decide +kernel) | (refine ⟨2, 2, ?_⟩; decide +kernel) | (refine ⟨4, 8, ?_⟩; decide +kernel) | (refine ⟨7, 8, ?_⟩; decide +kernel)
