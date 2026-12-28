import OMAReductions.R_arxiv_2203_08178_R1_H2_R1

/-!
# Proof of arxiv-2203.08178.R1.H2.R1.H1

Closes the empty branch where `k` is both a field of characteristic zero and
finite (`CharZero` implies `Infinite`, contradicting `Finite k`).
-/

namespace OMA.P_arxiv_2203_08178_R1_H2_R1_H1

theorem main : OMA.R_arxiv_2203_08178_R1_H2_R1.H1 := by
  intro k _ _ _ _ hfin
  exact False.elim (not_finite k)

end OMA.P_arxiv_2203_08178_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2203_08178_R1_H2_R1.H1 :=
  OMA.P_arxiv_2203_08178_R1_H2_R1_H1.main
