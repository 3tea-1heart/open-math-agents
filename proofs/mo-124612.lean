import OMAStatements.S_mo_124612

-- Problem: mo-124612
-- Statement: statements/mo-124612.lean (declaration OMA.S_mo_124612.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t _
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id' t).const_mul (-b)).exp
    convert h using 1
    ring
  · intro ht
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    field_simp
