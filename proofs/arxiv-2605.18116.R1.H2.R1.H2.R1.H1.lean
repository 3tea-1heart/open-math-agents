import OMAReductions.R_arxiv_2605_18116_R1_H2_R1_H2_R1

/-!
# Finite field of characteristic zero

A field of characteristic zero is infinite, so the hypothesis `Finite` is contradictory.
-/

theorem OMA.solution : OMA.R_arxiv_2605_18116_R1_H2_R1_H2_R1.H1 := by
  intro K L _ _ _ _ hfin
  have := hfin
  exact (not_finite K).elim
