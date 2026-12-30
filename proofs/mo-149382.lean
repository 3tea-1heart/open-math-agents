import OMAStatements.S_mo_149382

theorem OMA.solution : type_of% @OMA.S_mo_149382.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    exact Nat.pow_le_pow_right hd (by omega)
  · intro d L
    unfold OMA.S_mo_149382.factoringBound
    exact Nat.le_add_left _ _
  · intro d1 d2 L1 L2 hd hL
    unfold OMA.S_mo_149382.factoringBound
    exact Nat.add_le_add
      (Nat.pow_le_pow_left hd 6)
      (Nat.mul_le_mul (Nat.pow_le_pow_left hd 4) (Nat.pow_le_pow_left hL 2))
