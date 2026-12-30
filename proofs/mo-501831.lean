import OMAStatements.S_mo_501831

theorem OMA.solution : type_of% @OMA.S_mo_501831.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M N
    cases M; cases N
    simp [OMA.S_mo_501831.FilteredPhi1.tensor]
    omega
  · intro M N P
    cases M; cases N; cases P
    simp [OMA.S_mo_501831.FilteredPhi1.tensor]
    omega
  · intro M
    cases M
    simp [OMA.S_mo_501831.FilteredPhi1.tensor, OMA.S_mo_501831.FilteredPhi1.unit]
  · intro M
    cases M
    simp [OMA.S_mo_501831.FilteredPhi1.tensor, OMA.S_mo_501831.FilteredPhi1.dual,
      OMA.S_mo_501831.FilteredPhi1.unit]
    omega
  · rfl
  · intro M N hM hN
    simp only [OMA.S_mo_501831.IsWeaklyAdmissible, OMA.S_mo_501831.FilteredPhi1.tensor] at *
    omega
  · intro M hM
    simp only [OMA.S_mo_501831.IsWeaklyAdmissible, OMA.S_mo_501831.FilteredPhi1.dual] at *
    omega
  · intro M N
    simp only [OMA.S_mo_501831.defect, OMA.S_mo_501831.FilteredPhi1.tensor]
    omega
  · intro M
    simp only [OMA.S_mo_501831.IsWeaklyAdmissible, OMA.S_mo_501831.defect]
    omega
