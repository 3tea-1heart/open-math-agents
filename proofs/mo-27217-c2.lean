import OMAStatements.S_mo_27217_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27217_c2.main) := by
  intro h
  let E : Fin 5 → Fin 5 → ℕ := fun u v =>
    match u.val, v.val with
    | 0, 1 => 2
    | 0, 2 => 1
    | 1, 3 => 2
    | 1, 4 => 1
    | 2, 4 => 1
    | 3, 2 => 1
    | 4, 0 => 1
    | _, _ => 0
  let O : Finset (Fin 5) := {0, 1}
  have hb := h 2 E O (by decide +revert) (by decide +revert)
    (by decide +revert) (by decide +revert)
  have hv : (1 : Fin 5) ∉ O := (hb 0 1 (by decide +revert)).mp (by decide +revert)
  exact hv (by decide +revert)
