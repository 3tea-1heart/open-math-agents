import OMAStatements.S_mo_339088

open OMA.S_mo_339088

theorem OMA.solution : type_of% @OMA.S_mo_339088.main := by
  intro a b
  have h : (a + b) * (a + b) - (a * a + b * b) = 2 * (a * b) := by
    rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_comm b a]
    omega
  rw [h]
  omega
