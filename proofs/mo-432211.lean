import OMAStatements.S_mo_432211

open OMA.S_mo_432211

theorem OMA.solution : type_of% @OMA.S_mo_432211.main := by
  intro X IsConv S T
  refine ⟨?_, ?_, ?_⟩
  · intro x hx C hSC _; exact hSC x hx
  · intro hST x hx C hTC hC
    exact hx C (fun y hy => hTC y (hST y hy)) hC
  · intro x
    constructor
    · intro hx C hSC hC
      exact hx C (fun y hy => hy C hSC hC) hC
    · intro hx C hHC _
      exact hHC x hx
