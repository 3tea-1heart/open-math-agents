import OMAStatements.S_mo_233533

-- The derivative of the ratio vanishes at the local maximum, which is the identity on ker S; a covector vanishing on ker S
-- lies in the range of the dual map of S.

theorem OMA.solution : type_of% @OMA.S_mo_233533.main := by
  intro V W _ _ _ _ S G H A B g h p d
  have s v (m : v ∈ S.ker) : G v = A / B * H v := by
    obtain ⟨rfl, rfl, a, b, m⟩ := d v m
    have := m.hasDerivAt_eq_zero (a.div b p.ne')
    field_simp at *
    linarith
  have ⟨x, e⟩ := S.range_dualMap_eq_dualAnnihilator_ker.ge ((Submodule.mem_dualAnnihilator (G - (A / B) • H)).2 fun v m => sub_eq_zero.2 (s v m))
  exact ⟨s, x, e.symm⟩
