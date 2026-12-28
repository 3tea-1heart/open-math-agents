import OMAStatements.S_mo_417753

theorem OMA.solution : type_of% @OMA.S_mo_417753.main := by
  intro C h
  have h1 : C.dim 0 = C.dim 0 * C.dim 0 := by
    have := C.gluing_bound 0 0
    simpa using this
  have hpos : 0 < C.dim 0 := Nat.pos_of_ne_zero h
  have hmul : C.dim 0 * 1 = C.dim 0 * C.dim 0 := by
    rw [Nat.mul_one]
    exact h1
  exact (Nat.eq_of_mul_eq_mul_left hpos hmul).symm
