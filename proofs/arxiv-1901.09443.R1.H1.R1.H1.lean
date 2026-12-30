import OMAReductions.R_arxiv_1901_09443_R1_H1_R1


theorem OMA.solution : OMA.R_arxiv_1901_09443_R1_H1_R1.H1 :=
  ⟨fun _ _ hconn => hconn.toNonempty, fun _ _ _ _ _ _ _ _ _ => rfl⟩
