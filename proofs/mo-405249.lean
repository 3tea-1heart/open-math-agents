import OMAStatements.S_mo_405249

-- Problem: mo-405249
-- Upstream: formal-conjectures statements/mo-405249.lean (declaration OMA.S_mo_405249.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Chain rule for (x - c s)^2 in each variable.
-/

theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  refine ⟨?_, ?_, by ring, by ring⟩
  · exact ((((hasDerivAt_id' t).const_mul c).const_sub x).pow 2).congr_deriv
      (by first | ring | (simp; ring) | simp)
  · exact (((hasDerivAt_id' x).sub_const (c * t)).pow 2).congr_deriv
      (by first | ring | (simp; ring) | simp)
