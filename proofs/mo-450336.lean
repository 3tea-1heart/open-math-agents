import OMAStatements.S_mo_450336

open OMA.S_mo_450336

theorem OMA.solution : type_of% @OMA.S_mo_450336.main := by
  intro S hinj x y h0 n
  induction n with
  | zero => exact h0
  | succ k ih =>
    apply hinj k
    rw [x.2 k, y.2 k, ih]
