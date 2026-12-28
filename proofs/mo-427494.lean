import OMAStatements.S_mo_427494

theorem OMA.solution : type_of% @OMA.S_mo_427494.main := by
  intro V W gV gW φ hφ
  have h0 : φ gV.zero = gW.zero := by
    have h1 := hφ gV.zero gV.zero
    rw [gV.zero_add] at h1
    have h2 := congrArg (gW.add (gW.neg (φ gV.zero))) h1
    rw [gW.add_left_neg, ← gW.add_assoc, gW.add_left_neg, gW.zero_add] at h2
    exact h2.symm
  refine ⟨h0, ?_⟩
  intro v
  have h1 := hφ (gV.neg v) v
  rw [gV.add_left_neg, h0] at h1
  have h2 := congrArg (fun t => gW.add t (gW.neg (φ v))) h1
  rw [gW.zero_add, gW.add_assoc, gW.add_right_neg, gW.add_zero] at h2
  exact h2.symm
