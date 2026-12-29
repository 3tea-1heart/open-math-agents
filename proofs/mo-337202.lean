import OMAStatements.S_mo_337202

-- Problem: mo-337202
-- Upstream: formal-conjectures statements/mo-337202.lean (declaration OMA.S_mo_337202.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. c^2 d^2 = a^2 b^2 with c^2 = 1+a^2, d^2 = 1+b^2 gives 1+a^2+b^2 = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h1 h2 h3
  have e : (c * d) ^ 2 = (a * b) ^ 2 := by rw [show c * d = a * b by linarith]
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a * b)]
