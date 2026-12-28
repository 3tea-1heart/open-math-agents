import OMAStatements.S_mo_467351

theorem OMA.solution : type_of% @OMA.S_mo_467351.main := by
  intro V E F hdeg heul hV
  refine ⟨V / 2, ?_, ?_, ?_, ?_⟩ <;> omega
