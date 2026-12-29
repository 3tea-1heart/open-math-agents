import OMAStatements.S_mo_328600

-- Problem: mo-328600
-- Upstream: formal-conjectures statements/mo-328600.lean (declaration OMA.S_mo_328600.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det of a scalar 2x2 matrix; mul_eq_zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  refine ⟨by rw [Matrix.det_fin_two_of]; ring, fun hx => by rw [Matrix.det_fin_two_of]; simp [hx], ?_⟩
  simp only [mul_eq_zero]
  tauto
