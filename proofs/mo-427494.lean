import OMAStatements.S_mo_427494

open OMA.S_mo_427494

theorem OMA.solution : type_of% @OMA.S_mo_427494.main := by
  intro V W gV gW φ hφ
  have hzero : φ gV.zero = gW.zero := by
    have hself : φ gV.zero = gW.add (φ gV.zero) (φ gV.zero) := by
      calc
        φ gV.zero = φ (gV.add gV.zero gV.zero) := by rw [gV.add_zero]
        _ = gW.add (φ gV.zero) (φ gV.zero) := hφ gV.zero gV.zero
    calc
      φ gV.zero = gW.add gW.zero (φ gV.zero) := (gW.zero_add _).symm
      _ = gW.add (gW.add (gW.neg (φ gV.zero)) (φ gV.zero)) (φ gV.zero) := by rw [gW.add_left_neg]
      _ = gW.add (gW.neg (φ gV.zero)) (gW.add (φ gV.zero) (φ gV.zero)) := gW.add_assoc _ _ _
      _ = gW.add (gW.neg (φ gV.zero)) (φ gV.zero) := by rw [← hself]
      _ = gW.zero := gW.add_left_neg _
  refine ⟨hzero, ?_⟩
  intro v
  have hsum : gW.add (φ (gV.neg v)) (φ v) = gW.zero := by
    rw [← hφ, gV.add_left_neg, hzero]
  calc
    φ (gV.neg v) = gW.add (φ (gV.neg v)) gW.zero := (gW.add_zero _).symm
    _ = gW.add (φ (gV.neg v)) (gW.add (φ v) (gW.neg (φ v))) := by rw [gW.add_right_neg]
    _ = gW.add (gW.add (φ (gV.neg v)) (φ v)) (gW.neg (φ v)) := (gW.add_assoc _ _ _).symm
    _ = gW.add gW.zero (gW.neg (φ v)) := by rw [hsum]
    _ = gW.neg (φ v) := gW.zero_add _
