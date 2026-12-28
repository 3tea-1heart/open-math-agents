import OMAStatements.S_mo_418679

theorem OMA.solution : type_of% @OMA.S_mo_418679.main := by
  intro Sentence Valid Prov OmegaConj hImp ⟨φ, hV, hNP⟩ hOC
  exact hNP (hImp hOC φ hV)
