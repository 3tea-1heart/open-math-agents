import OMAStatements.S_mo_452404

open OMA.S_mo_452404

theorem OMA.solution : type_of% @OMA.S_mo_452404.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α le x y h
    exact ⟨h.2, h.1⟩
  · intro α le hrefl x h
    exact h.1 (hrefl x)
  · intro α le htrans x x' y ⟨hxx', hx'x⟩ ⟨hxy, hyx⟩
    constructor
    · intro hx'y
      exact hxy (htrans x x' y hxx' hx'y)
    · intro hyx'
      exact hyx (htrans y x' x hyx' hx'x)
