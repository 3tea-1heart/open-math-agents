import OMAStatements.S_mo_216332

theorem OMA.solution : type_of% @OMA.S_mo_216332.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    unfold OMA.S_mo_216332.hyperellipticDim OMA.S_mo_216332.moduliDim
    omega
  · intro g hg
    unfold OMA.S_mo_216332.hyperellipticDim OMA.S_mo_216332.moduliDim
    omega
  · intro g hg
    unfold OMA.S_mo_216332.hyperellipticDim OMA.S_mo_216332.moduliDim
    omega
  · intro g hg
    unfold OMA.S_mo_216332.hyperellipticDim OMA.S_mo_216332.moduliDim
    omega
  · refine ⟨rfl, rfl, ?_⟩
    decide
