import OMAReductions.R_arxiv_2003_09162_R2_H1_R1

/-!
# Proof of arxiv-2003.09162.R2.H1.R1.H2

Closes the empty upper branch `300 < n` and `n <= 12` by `omega`.
-/

namespace OMA.P_arxiv_2003_09162_R2_H1_R1_H2

theorem main : OMA.R_arxiv_2003_09162_R2_H1_R1.H2 := by
  intro n _ hgt _ _ _ hle
  omega

end OMA.P_arxiv_2003_09162_R2_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_2003_09162_R2_H1_R1.H2 :=
  OMA.P_arxiv_2003_09162_R2_H1_R1_H2.main
