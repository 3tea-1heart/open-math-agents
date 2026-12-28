import OMAReductions.R_oeis_a227938_R1_H2_R1_H1_R1
import Mathlib

-- Step oeis-a227938.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a227938.R1.H2.R1.H1.R1
-- Credit: @yidakra
-- One witness serves every N ≤ 300: z = 302, since 6 * 302 - 1 = 1811 and 2 * 1811 + 1 = 3623 are prime.

theorem OMA.solution : OMA.R_oeis_a227938_R1_H2_R1_H1_R1.H1 := by
  intro N h
  exact ⟨302, by omega, by norm_num [OMA.S_oeis_a227938.IsSophieGermain]⟩
