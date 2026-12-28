import OMAStatements.S_mo_121953

open OMA.S_mo_121953

private theorem sol_mo_121953 : GL2DetMultiplicative := by
  intro a b c d e f g h
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  have h1 : a * (e * (c * f)) = a * (c * (e * f)) := by
    have := Int.mul_left_comm e c f; rw [this]
  have h2 : a * (f * (c * e)) = a * (c * (e * f)) := by
    have := Int.mul_left_comm f c e; rw [this, Int.mul_comm f e]
  have h3 : b * (g * (d * h)) = b * (d * (g * h)) := by
    have := Int.mul_left_comm g d h; rw [this]
  have h4 : b * (h * (d * g)) = b * (d * (g * h)) := by
    have := Int.mul_left_comm h d g; rw [this, Int.mul_comm h g]
  have h5 : a * (e * (d * h)) = a * (d * (e * h)) := by
    have := Int.mul_left_comm e d h; rw [this]
  have h6 : a * (f * (d * g)) = a * (d * (f * g)) := by
    have := Int.mul_left_comm f d g; rw [this]
  have h7 : b * (g * (c * f)) = b * (c * (f * g)) := by
    have := Int.mul_left_comm g c f; rw [this, Int.mul_comm g f]
  have h8 : b * (h * (c * e)) = b * (c * (e * h)) := by
    have := Int.mul_left_comm h c e; rw [this, Int.mul_comm h e]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_121953.main := by
  exact sol_mo_121953
