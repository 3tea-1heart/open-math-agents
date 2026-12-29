import OMAStatements.S_mo_467044

theorem OMA.solution : type_of% @OMA.S_mo_467044.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨e, r⟩; simp [OMA.S_mo_467044.condProduct, OMA.S_mo_467044.condUnit]
  · intro ⟨e, r⟩; simp [OMA.S_mo_467044.condProduct, OMA.S_mo_467044.condUnit]
  · intro ⟨e1, r1⟩ ⟨e2, r2⟩
    simp [OMA.S_mo_467044.condProduct, Nat.add_comm, Nat.mul_comm]
  · intro ⟨e1, r1⟩ ⟨e2, r2⟩ ⟨e3, r3⟩
    simp [OMA.S_mo_467044.condProduct, Nat.add_assoc, Nat.mul_assoc]
