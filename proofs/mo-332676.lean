import OMAStatements.S_mo_332676

open OMA.S_mo_332676

theorem OMA.solution : type_of% @OMA.S_mo_332676.main := by
  have hB (x y : V) : q (x+y) - q x -
      q y = x 0 * y 1 + x 1 * y 0 - 2 * x 2 * y 2 := by
    simp only [q, Pi.add_apply]; ring
  have hrad {W : Set V} {x : V} (hn : x ≠ 0) (hw : x ∈ W)
      (h0 : x 0 = 0 := by simp) (h1 : x 1 = 0 := by simp) (h2 : x 2 = 0 := by simp) :
      singularOn W x := by simp [singularOn, q, hn, hw, h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨hx, -, -, hy⟩
      have e0 := hy ![0, 1, 0, 0, 0] trivial
      have e1 := hy ![1, 0, 0, 0, 0] trivial
      have e2 := hy ![0, 0, 1, 0, 0] trivial
      simp [↓hB] at e0 e1 e2
      exact ⟨hx, e0, e1, e2⟩
    · rintro ⟨hx, h0, h1, h2⟩
      exact hrad hx trivial h0 h1 h2
  · intro h _
    by_cases h34 : h 3 = 0 ∧ h 4 = 0
    · refine ⟨![0, 0, 0, 1, 0], hrad ?_ ?_⟩
      · intro e; have := congrFun e 3; simp at this
      · show hyper h _ = 0
        simp [hyper, Fin.sum_univ_five, h34.1]
    · refine ⟨![0, 0, 0, h 4, -h 3], hrad ?_ ?_⟩
      · exact λ e ↦ h34 ⟨by simpa using congrFun e 4, by simpa using congrFun e 3⟩
      · show hyper h _ = 0
        simp [hyper, Fin.sum_univ_five]; ring
  · intro h h4
    refine ⟨![0, 0, 0, h 4, -h 3], ?_, ?_⟩
    · exact λ e ↦ h4 (by simpa using congrFun e 3)
    · intro x
      constructor
      · rintro ⟨hx, hxW, -, hy⟩
        have hxW' : hyper h x = 0 := hxW
        simp [hyper, Fin.sum_univ_five] at hxW'
        have aux (a b c : ℂ) := hy ![a,b,c,0,-((h 0*a + h 1*b + h 2*c)/h 4)]
          (by change hyper h _ = 0; simp [hyper, Fin.sum_univ_five]; field_simp; ring)
        simp only [hB] at aux
        have e0 := aux 0 1 0
        have e1 := aux 1 0 0
        have e2 := aux 0 0 1
        simp at e0 e1 e2
        rw [e0, e1, e2] at hxW'
        have hx4 : x 4 = -(h 3 * x 3) / h 4 := by
          field_simp; linear_combination hxW'
        have he : x = (x 3 / h 4) • ![0, 0, 0, h 4, -h 3] := by
          funext i
          fin_cases i <;> simp [e0, e1, e2, hx4] <;> field_simp
        exact ⟨_, λ h ↦ hx (he.trans (by rw [h, zero_smul])), he⟩
      · rintro ⟨c, hc, rfl⟩
        refine hrad ?_ ?_
        · intro e; have := congrFun e 3; simp at this; tauto
        · show hyper h _ = 0
          simp [hyper, Fin.sum_univ_five]; ring
