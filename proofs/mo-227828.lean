import OMAStatements.S_mo_227828

-- Problem: mo-227828
-- Statement: statements/mo-227828.lean (declaration OMA.S_mo_227828.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_227828.main := by
  intro μ ν _ s hs hμ
  exact ⟨sᶜ, hs.measurableSet.compl, hμ, by simpa using hs.measure_zero ν⟩
