import OMAReductions.R_arxiv_1809_10938_R1_H2_R1

/-!
# Proof of arxiv-1809.10938.R1.H2.R1.H1

Closes the empty lower branch `eta <= 0` and `0 < eta` by `linarith`.
-/

namespace OMA.P_arxiv_1809_10938_R1_H2_R1_H1

theorem main : OMA.R_arxiv_1809_10938_R1_H2_R1.H1 := by
  intro η hle hgt
  linarith

end OMA.P_arxiv_1809_10938_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_1809_10938_R1_H2_R1.H1 :=
  OMA.P_arxiv_1809_10938_R1_H2_R1_H1.main
