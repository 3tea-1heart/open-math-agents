import OMAReductions.R_BetrothedNumbers_infinitely_many_betrothed_R1_H3_R1
import Mathlib

theorem OMA.solution :
    OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1_H3_R1.H1 := by
  intro N hN
  have hsA : ArithmeticFunction.sigma 1 3060 = 9828 := by decide +kernel
  have hsB : ArithmeticFunction.sigma 1 595 = 864 := by decide +kernel
  refine ⟨3060, 595, 29231, 332513, ?_⟩
  rw [hsA, hsB]
  exact ⟨by omega, by omega, by omega, by omega, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
