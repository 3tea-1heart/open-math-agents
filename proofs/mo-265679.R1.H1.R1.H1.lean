import OMAReductions.R_mo_265679_R1_H1_R1


theorem OMA.solution : OMA.R_mo_265679_R1_H1_R1.H1 := by
  refine ⟨fun K _ n hn row => ?_, fun hZ2 p _ hp => ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact ⟨fun _ => Equiv.refl _, fun j => Fin.elim0 j⟩
    · refine ⟨fun _ => Equiv.refl _, fun j => ⟨row j, fun i => ?_⟩⟩
      have hij : i = j := Subsingleton.elim i j
      subst hij
      rfl
  · subst hp
    exact hZ2
