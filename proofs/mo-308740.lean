import OMAStatements.S_mo_308740

open OMA.S_mo_308740

theorem OMA.solution : type_of% @OMA.S_mo_308740.main := by
  intro T add zero sum _ happ xs ys
  exact ⟨List.length_append, happ xs ys⟩
