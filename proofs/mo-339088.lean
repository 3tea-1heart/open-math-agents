import OMAStatements.S_mo_339088

theorem OMA.solution : type_of% @OMA.S_mo_339088.main := by
  intro a b
  have h : (a + b) * (a + b) - (a * a + b * b) = 2 * (a * b) := by
    have h1 : (a + b) * (a + b) = a * a + a * b + (b * a + b * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h2 : b * a = a * b := Int.mul_comm b a
    rw [h1, h2]
    omega
  rw [h, Int.mul_emod_right]
