import OMAStatements.S_mo_320124

-- For a positive n, n ≤ n³. A sum of three positive cubes equal to 3 forces each base to be 1.
theorem OMA.solution : type_of% @OMA.S_mo_320124.main := by
  refine ⟨3, by decide, Set.ncard_eq_one.2 ⟨(1, 1, 1), ?_⟩⟩
  ext ⟨a, b, c⟩
  simp [OMA.S_mo_320124.reps]
  grind [Nat.le_self_pow]
