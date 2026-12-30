import OMAStatements.S_mo_221812

theorem OMA.solution : type_of% @OMA.S_mo_221812.main := by
  intro M P π hproj
  obtain ⟨s, hs⟩ := hproj (fun p => p)
  exact ⟨s, hs, fun m => by rw [hs (π m)]⟩
