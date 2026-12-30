import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R3_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The cardinality bounds alone exclude this case, before the degree split. -/

theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R3_H2_R1.H1 := by
  intro V W instV instW small large
  exact (by decide : ¬ (12 : ℕ) ≤ 10) (large.trans small) |>.elim
