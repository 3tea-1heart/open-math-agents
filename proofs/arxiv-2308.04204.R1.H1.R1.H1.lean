import OMAReductions.R_arxiv_2308_04204_R1_H1_R1


theorem OMA.solution : OMA.R_arxiv_2308_04204_R1_H1_R1.H1 := by
  intro Base L _ hconnB _ hconnL p s hri
  refine ⟨hconnB.toNonempty, hconnL.toNonempty, fun b => ⟨s b, hri b⟩, fun x y hxy => ?_⟩
  have h := congrArg p hxy
  rwa [hri x, hri y] at h
