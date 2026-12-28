import OMAStatements.S_mo_149227

open OMA.S_mo_149227

theorem OMA.solution : type_of% @OMA.S_mo_149227.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f x y
    unfold cr2
    have h : x + y = y + x := by omega
    rw [h]
    omega
  · intro f x
    unfold cr2
    simp only [Int.add_zero]
    omega
  · intro f hadd x y
    unfold cr2
    have h0 : f 0 = 0 := by
      have e := hadd 0 0
      simp only [Int.add_zero] at e
      omega
    have e := hadd x y
    omega
