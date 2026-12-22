import OMAReductions.R_oeis_a108519_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a108519_R1_H1_R1.H1 := by
  intro n hle hodd
  have hn : n = 1 := by omega
  subst hn
  refine ⟨11, by norm_num, ?_⟩
  have hval : (10 ^ 1).factorial - 11 = 3628789 := by decide
  rw [hval]
  norm_num
