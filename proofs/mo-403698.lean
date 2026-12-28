import OMAStatements.S_mo_403698

theorem OMA.solution : type_of% @OMA.S_mo_403698.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro dGr dFlag
    exact Nat.add_comm dGr dFlag
  · intro dGr dFlag h
    unfold OMA.S_mo_403698.fiberDim
    omega
  · intro dGr
    exact Nat.add_zero dGr
