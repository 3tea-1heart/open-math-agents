import OMAReductions.R_arxiv_2007_01490_R1

-- Step arxiv-2007.01490.R1.H2: hypothesis H2 of reduction arxiv-2007.01490.R1
-- Credit: @leoderuelle

theorem OMA.solution : OMA.R_arxiv_2007_01490_R1.H2 := by
  intro X _ _ x hne
  exact False.elim (hne ⟨x⟩)
