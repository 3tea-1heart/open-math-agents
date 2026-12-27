-- Credit: @hafidh561
-- Source: https://oeis.org/A118072

import OMAReductions.R_oeis_a118072_R1_H2_R1

-- Contradict the hypothesis at zero.

theorem OMA.solution : OMA.R_oeis_a118072_R1_H2_R1.H1 := by
  intro T hz _ hp
  exact ((hp 0 hz).1.ne_zero rfl).elim
