import OMAStatements.S_mo_100695

open OMA.S_mo_100695

theorem OMA.solution : type_of% @OMA.S_mo_100695.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    unfold inLowRange
    omega
  · intro p q e x1 x2 h
    have h1 := congrArg e.inv h
    rw [e.left_inv, e.left_inv] at h1
    exact h1
  · intro p q e y
    exact ⟨e.inv y, e.right_inv y⟩
