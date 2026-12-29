import OMAReductions.R_arxiv_2606_03176_R1_H1_R1


theorem OMA.solution : OMA.R_arxiv_2606_03176_R1_H1_R1.H1 := by
  intro n M _ _ hemp g₀ hg₀ hpl
  refine ⟨fun _ => g₀, ?_, fun _ _ => ⟨hg₀, hpl⟩, ?_, ?_⟩
  · intro a; exact hemp.elim a
  · intro a; exact hemp.elim a
  · intro _ _ a; exact hemp.elim a
