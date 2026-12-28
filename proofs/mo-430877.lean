import OMAStatements.S_mo_430877

-- Problem: mo-430877
-- Upstream: formal-conjectures statements/mo-430877.lean (declaration OMA.S_mo_430877.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. cos^2 + sin^2 = 1, so the speed is 1 and the length is 2 pi.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430877.main := by
  refine ⟨fun t => ⟨Real.cos_sq_add_sin_sq t, Real.hasDerivAt_cos t, Real.hasDerivAt_sin t⟩, ?_⟩
  simp only [neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  simp
