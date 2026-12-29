import OMAStatements.S_mo_379520

-- Problem: mo-379520
-- Statement: statements/mo-379520.lean (declaration OMA.S_mo_379520.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩
    refine ⟨a, c, hac, ?_⟩
    rw [Finset.one_lt_card]
    refine ⟨b, ?_, d, ?_, hbd⟩
    · simp [h1, h2.symm]
    · simp [h4.symm, h3]
  · rintro ⟨a, c, hac, h⟩
    rw [Finset.one_lt_card] at h
    obtain ⟨b, hb, d, hd, hbd⟩ := h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    exact ⟨a, b, c, d, hb.1.ne, hac, hd.1.ne, hb.2.ne', hbd, hd.2.ne, hb.1, hb.2.symm, hd.2, hd.1.symm⟩
