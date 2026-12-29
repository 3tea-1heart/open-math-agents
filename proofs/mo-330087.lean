import OMAStatements.S_mo_330087

theorem OMA.solution : type_of% @OMA.S_mo_330087.main := by
  intro P le hrefl htrans
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U p q hqp hp r hrq
    exact hp r (htrans hrq hqp)
  · intro U hdown p hp q hqp
    exact ⟨q, hrefl q, hdown hqp hp⟩
  · intro U V hsub p hp q hqp
    obtain ⟨r, hrq, hUr⟩ := hp q hqp
    exact ⟨r, hrq, hsub r hUr⟩
  · intro U p
    constructor
    · intro hp q hqp
      obtain ⟨r, hrq, hcr⟩ := hp q hqp
      obtain ⟨s, hsr, hUs⟩ := hcr r (hrefl r)
      exact ⟨s, htrans hsr hrq, hUs⟩
    · intro hp q hqp
      exact ⟨q, hrefl q, fun r hrq => hp r (htrans hrq hqp)⟩
  · intro U V hU hV p
    constructor
    · intro hp
      exact ⟨fun q hqp => let ⟨r, hrq, h⟩ := hp q hqp; ⟨r, hrq, h.1⟩,
             fun q hqp => let ⟨r, hrq, h⟩ := hp q hqp; ⟨r, hrq, h.2⟩⟩
    · rintro ⟨hpU, hpV⟩ q hqp
      obtain ⟨r, hrq, hUr⟩ := hpU q hqp
      obtain ⟨s, hsr, hVs⟩ := hpV r (htrans hrq hqp)
      exact ⟨s, htrans hsr hrq, hU hsr hUr, hVs⟩
  · intro U p q hqp
    by_cases h : ∃ r, le r q ∧ U r
    · obtain ⟨r, hrq, hUr⟩ := h
      exact ⟨r, hrq, Or.inl hUr⟩
    · refine ⟨q, hrefl q, Or.inr ?_⟩
      intro r hrq hUr
      exact h ⟨r, hrq, hUr⟩
