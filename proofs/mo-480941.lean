import OMAStatements.S_mo_480941

open OMA.S_mo_480941

private theorem sol_mo_480941 : SimIterateAdd := by
  intro α step m n x
  induction m generalizing x with
  | zero =>
    simp [SimIterate]
  | succ k ih =>
    have : k + 1 + n = (k + n) + 1 := by omega
    rw [this]
    simp only [SimIterate]
    exact ih (step x)

theorem OMA.solution : type_of% @OMA.S_mo_480941.main := by
  exact sol_mo_480941
