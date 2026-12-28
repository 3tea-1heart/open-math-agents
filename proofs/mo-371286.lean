import OMAStatements.S_mo_371286

theorem OMA.solution : type_of% @OMA.S_mo_371286.main := by
  refine ⟨?_, ?_⟩
  · intro G K X gG gK act SubK h1 hmul hinv
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨gG.one, gK.one, h1, by rw [act.lact_one, act.ract_one]⟩
    · intro x y ⟨g, k, hk, hy⟩
      refine ⟨gG.inv g, gK.inv k, hinv k hk, ?_⟩
      rw [hy, act.comm, ← act.lact_mul, gG.mul_left_inv, act.lact_one,
        ← act.ract_mul, gK.mul_right_inv, act.ract_one]
    · intro x y z ⟨g₁, k₁, hk₁, hy⟩ ⟨g₂, k₂, hk₂, hz⟩
      refine ⟨gG.mul g₂ g₁, gK.mul k₁ k₂, hmul k₁ k₂ hk₁ hk₂, ?_⟩
      rw [hz, hy, act.comm, ← act.lact_mul, ← act.ract_mul]
  · intro G K X gG gK act SubK₁ SubK₂ hsub x y ⟨g, k, hk, hy⟩
    exact ⟨g, k, hsub k hk, hy⟩
