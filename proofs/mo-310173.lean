import OMAStatements.S_mo_310173

-- Problem: mo-310173
-- Upstream: formal-conjectures statements/mo-310173.lean (declaration OMA.S_mo_310173.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Woodbury identity with C = 1 and V B in place of V.
-/

theorem OMA.solution : type_of% @OMA.S_mo_310173.main := by
  intro n k A B U V hA hU
  have h := Matrix.add_mul_mul_inv_eq_sub A U 1 (V * B) hA isUnit_one (by rwa [inv_one])
  simp only [inv_one, Matrix.mul_one, ← Matrix.mul_assoc] at h
  exact h
