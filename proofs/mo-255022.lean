import OMAStatements.S_mo_255022

-- Problem: Yang-Baxter equation for the asymmetric simple exclusion process (ASEP)
-- Upstream: formal-conjectures statements/mo-255022.lean:0 (declaration OMA.S_mo_255022.main)
-- Credit: @bufoproover (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_255022

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z hy hx
  constructor
  · unfold S
    rw [show q * y * x = q * x * y by ring]
    field_simp [hy, hx] <;> ring
  · ac_rfl
