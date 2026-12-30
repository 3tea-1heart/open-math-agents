import OMAStatements.S_mo_393419

/-!
Proof of `mo-393419`: bilinearity / vanishing of `acampoExp`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_393419.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m; simp [OMA.S_mo_393419.acampoExp]
  · intro m; simp [OMA.S_mo_393419.acampoExp]
  · intro m1 m2 chi
    simp [OMA.S_mo_393419.acampoExp, Int.natCast_add, Int.add_mul]
  · intro m c1 c2
    simp [OMA.S_mo_393419.acampoExp, Int.mul_add]
