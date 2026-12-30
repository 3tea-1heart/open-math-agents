import OMAStatements.S_mo_434831

-- Problem: mo-434831
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max (fun i : Fin 3 => |v i|)
    by_cases h : 0 ≤ v i
    · refine ⟨i, 1, Or.inl rfl, by simpa using h, by simpa [abs_of_nonneg h] using hv i, ?_⟩
      intro j; simpa [abs_of_nonneg h] using hi j
    · push_neg at h
      refine ⟨i, -1, Or.inr rfl, by linarith, by simpa [abs_of_neg h] using hv i, ?_⟩
      intro j; simpa [abs_of_neg h] using hi j
  · intro i j hi hj
    by_contra hne
    have h1 := hi j (Ne.symm hne)
    have h2 := hj i hne
    linarith
