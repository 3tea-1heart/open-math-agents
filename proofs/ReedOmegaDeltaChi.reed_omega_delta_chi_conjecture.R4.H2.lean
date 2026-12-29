import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R4
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R4.H2 := by
  intro V G empty
  have h : G.chromaticNumber = 0 := G.chromaticNumber_eq_zero_iff.mpr (not_nonempty_iff.mp empty)
  dsimp only
  rw [h, mul_zero]
  exact bot_le
