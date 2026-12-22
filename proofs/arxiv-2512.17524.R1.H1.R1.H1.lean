import OMAReductions.R_arxiv_2512_17524_R1_H1_R1


theorem OMA.solution : OMA.R_arxiv_2512_17524_R1_H1_R1.H1 := by
  intro E hE
  have hlog : 0 < Real.log E := Real.log_pos hE
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨hlog, Real.sqrt_pos.mpr (by positivity)⟩
