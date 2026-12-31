import OMAReductions.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- For each k try both allowed residue class pairs.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k _ _
  interval_cases k <;> first | (refine ⟨0, Or.inr ?_⟩; norm_num; done) | (refine ⟨1, Or.inr ?_⟩; norm_num; done) | (refine ⟨3, Or.inl ?_⟩; norm_num; done) | (refine ⟨3, Or.inr ?_⟩; norm_num; done) | (refine ⟨4, Or.inl ?_⟩; norm_num; done) | (refine ⟨5, Or.inr ?_⟩; norm_num; done) | (refine ⟨9, Or.inr ?_⟩; norm_num; done) | (refine ⟨4, Or.inr ?_⟩; norm_num; done) | (refine ⟨8, Or.inl ?_⟩; norm_num; done) | (refine ⟨10, Or.inr ?_⟩; norm_num; done) | (refine ⟨11, Or.inr ?_⟩; norm_num; done)
