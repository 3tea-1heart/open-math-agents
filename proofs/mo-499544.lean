import OMAStatements.S_mo_499544

open OMA.S_mo_499544

theorem OMA.solution : type_of% @OMA.S_mo_499544.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D F M
    exact F.compat M
  · intro A B C D E F ss M
    exact congrArg ss (F.compat M)
  · intro D E ss x y h
    exact Eq.symm h
  · intro D E ss x y z hxy hyz
    exact Eq.trans hxy hyz
