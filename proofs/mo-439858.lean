import OMAStatements.S_mo_439858

-- Problem: mo-439858
-- Upstream: formal-conjectures statements/mo-439858.lean (declaration OMA.S_mo_439858.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Q = rename e P: rename along an injection is injective, and eval commutes with rename.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439858.main := by
  intro n D e f P hP h
  refine ⟨MvPolynomial.rename e P, fun h0 => hP ?_, fun z => ?_⟩
  · exact MvPolynomial.rename_injective e e.injective (by rw [h0, map_zero])
  · rw [MvPolynomial.eval_rename]
    exact h z
