import OMAStatements.S_mo_405591

theorem OMA.solution : type_of% @OMA.S_mo_405591.main := by
  intro edges
  have aux : ∀ (l : List (Nat × Nat)) (acc : Nat),
      l.foldl (fun a _ => a + 2) acc = acc + 2 * l.length := by
    intro l
    induction l with
    | nil =>
      intro acc
      simp
    | cons _ tl ih =>
      intro acc
      simp [List.foldl_cons, ih]
      omega
  have h := aux edges 0
  omega
