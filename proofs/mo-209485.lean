import OMAStatements.S_mo_209485

theorem OMA.solution : type_of% @OMA.S_mo_209485.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h p q
    simp [OMA.S_mo_209485.projBundleHodge, List.range, List.range.loop]
  · intro h
    simp [OMA.S_mo_209485.projBundleHodge, List.range, List.range.loop]
  · intro h
    simp [OMA.S_mo_209485.projBundleHodge, List.range, List.range.loop]
  · intro h r
    simp [OMA.S_mo_209485.projBundleHodge]
