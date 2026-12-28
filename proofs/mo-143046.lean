import OMAStatements.S_mo_143046

open OMA.S_mo_143046

theorem OMA.solution : type_of% @OMA.S_mo_143046.main := by
  refine ⟨?_, ?_, ⟨by unfold IsTriangulated; decide, by unfold eulerChar; decide⟩⟩
  · intro V E F g ht he
    unfold IsTriangulated at ht
    unfold eulerChar at he
    omega
  · intro V E F ht he
    unfold IsTriangulated at ht
    unfold eulerChar at he
    omega
