import OMAStatements.S_mo_283095

open OMA.S_mo_283095

theorem OMA.solution : type_of% @OMA.S_mo_283095.main := by
  intro α C
  refine ⟨?_, ?_, ?_⟩
  · intro A B x hx
    exact ⟨C.mono _ A (fun _ h => h.1) x hx, C.mono _ B (fun _ h => h.2) x hx⟩
  · intro A B hAB hB x hx
    exact hB x (C.mono A B hAB x hx)
  · intro ι F hF x hx i
    exact hF i x (C.mono _ (F i) (fun _ h => h i) x hx)
