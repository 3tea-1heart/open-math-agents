import OMAStatements.S_mo_208230

-- Problem: mo-208230
-- Statement: statements/mo-208230.lean (declaration OMA.S_mo_208230.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_208230.main := by
  intro α _ μ f s hm hd he
  calc μ s + μ s = μ s + μ (f ⁻¹' s) := by rw [he]
    _ = μ (s ∪ f ⁻¹' s) := (measure_union hd hm).symm
    _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
