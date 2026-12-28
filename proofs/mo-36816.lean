import OMAStatements.S_mo_36816

open OMA.S_mo_36816

theorem OMA.solution : type_of% @OMA.S_mo_36816.main := by
  intro x y z
  refine ⟨rfl, ?_, ?_⟩
  · simp only [p1, p2, e1, e2]
    repeat rw [Int.add_mul]
    repeat rw [Int.mul_add]
    have h2 : ∀ a b : Int, 2 * (a * b) = a * b + a * b := by
      intro a b
      rw [show (2 : Int) = 1 + 1 by omega, Int.add_mul, Int.one_mul]
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, h2]
    omega
  · simp only [p1, p2, p3, e1, e2, e3]
    repeat rw [Int.add_mul]
    repeat rw [Int.mul_add]
    have h3 : ∀ a b c : Int, 3 * (a * (b * c)) = a * (b * c) + a * (b * c) + a * (b * c) := by
      intro a b c
      rw [show (3 : Int) = 1 + 1 + 1 by omega, Int.add_mul, Int.add_mul, Int.one_mul]
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, h3]
    omega
