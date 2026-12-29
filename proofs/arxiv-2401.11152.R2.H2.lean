import OMAReductions.R_arxiv_2401_11152_R2

-- Credit: @vika527
-- Reduction by @adavidzh.
-- This branch requires both an odd residue modulo two and an even dimension.
theorem OMA.solution : OMA.R_arxiv_2401_11152_R2.H2 := by
  intro d _ hOdd _ hEven
  exact (hOdd (Nat.even_iff.mp hEven)).elim
