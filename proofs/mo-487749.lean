import OMAStatements.S_mo_487749

open OMA.S_mo_487749

theorem OMA.solution : type_of% @OMA.S_mo_487749.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0 h1 h2 χ h
    unfold defEuler at h
    omega
  · intro h0 h1 h2 χ h h2nn
    unfold defEuler at h
    omega
  · intro h0 h1 h2 χ h h0nn h2nn
    unfold defEuler at h
    omega
