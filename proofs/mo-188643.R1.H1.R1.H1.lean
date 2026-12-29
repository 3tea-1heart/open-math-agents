import OMAReductions.R_mo_188643_R1_H1_R1


theorem OMA.solution : OMA.R_mo_188643_R1_H1_R1.H1 := by
  intro k Q _ hsub
  refine ⟨0, fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
    fun j => Fin.elim0 j, ⊤, 1, fun y => ⟨1, Subsingleton.elim 1 y⟩⟩
