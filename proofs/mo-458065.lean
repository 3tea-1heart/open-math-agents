import OMAStatements.S_mo_458065

open OMA.S_mo_458065

theorem OMA.solution : type_of% @OMA.S_mo_458065.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E a1 a2 h
    have h1 := congrArg E.toA h
    rw [E.left_inv, E.left_inv] at h1
    exact h1
  · intro E b
    have h := E.preserves_ss (E.toA b)
    rw [E.right_inv b] at h
    exact h.symm
  · intro base X a
    rw [X.preserves_ext a, X.ext.preserves_ss (X.inclA a), X.comm a]
  · intro base X a1 a2 h
    have h1 := congrArg X.ext.toA h
    rw [X.ext.left_inv, X.ext.left_inv] at h1
    exact X.inclA_inj a1 a2 h1
