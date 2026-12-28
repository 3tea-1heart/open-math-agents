import OMAStatements.S_mo_295630

-- Problem: epimorphism of fppf sheaves is an fppf morphism
-- Upstream: formal-conjectures statements/mo-295630.lean:0 (declaration OMA.S_mo_295630.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_295630.main := by
  refine ⟨fun z => rfl, ?_, ?_⟩
  · intro hflat
    have h := Module.Flat.isSMulRegular_of_isRegular (R := ℤ) (M := ℤ × ZMod 2) (r := (2 : ℤ))
      (isRegular_of_ne_zero two_ne_zero)
    have h2 : ((0 : ℤ), (1 : ZMod 2)) = 0 := h (by ext <;> simp <;> decide)
    have := congrArg Prod.snd h2
    exact absurd this (by decide)
  · intro R _ x y hx hx2 hy hy2
    refine ⟨by linear_combination hx + hy, by linear_combination hx2 + hy2 + y * hx,
      by linear_combination -hx, by linear_combination hx2 + hx⟩
