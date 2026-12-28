import OMAStatements.S_mo_294026

open OMA.S_mo_294026

theorem OMA.solution : type_of% @OMA.S_mo_294026.main := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1]
    simp only [altCharSum, ih]
    have he : (-1 : Int) ^ (2 * m) = 1 := by
      rw [Int.pow_mul]
      have h2 : (-1 : Int) ^ 2 = 1 := by decide
      rw [h2, Int.one_pow]
    have ho : (-1 : Int) ^ (2 * m + 1) = -1 := by
      rw [Int.pow_succ, he]
      omega
    rw [he, ho]
    omega
