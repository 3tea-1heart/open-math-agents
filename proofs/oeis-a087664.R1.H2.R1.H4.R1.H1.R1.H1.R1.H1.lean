import OMAReductions.R_oeis_a087664_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_oeis_a087664_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst n
  exact ⟨0, 2, by norm_num [OMA.S_oeis_a087664.b]⟩
