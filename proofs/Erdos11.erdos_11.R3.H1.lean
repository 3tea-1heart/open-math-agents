import OMAReductions.R_Erdos11_erdos_11_R3

theorem OMA.solution : OMA.R_Erdos11_erdos_11_R3.H1 :=
  Filter.Eventually.of_forall fun n h2 hodd => by
    obtain ⟨k, rfl⟩ := hodd
    omega
