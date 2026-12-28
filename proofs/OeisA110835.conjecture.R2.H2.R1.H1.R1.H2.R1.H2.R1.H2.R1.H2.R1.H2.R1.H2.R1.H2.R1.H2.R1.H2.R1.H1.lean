import OMAReductions.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The three primes and their preceding windows of length 71 cover the whole range. -/

theorem OMA.solution : OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x hlo hhi
  have hu : 41 ≤ x.sqrt := Nat.le_sqrt.mpr (by omega)
  have hv : 9 ≤ (2 * x.sqrt + 3).sqrt := Nat.le_sqrt.mpr (by omega)
  by_cases h : x < 1753
  · exact ⟨1753, by norm_num, h, by omega⟩
  by_cases g : x < 1811
  · exact ⟨1811, by norm_num, g, by omega⟩
  exact ⟨1871, by norm_num, by omega, by omega⟩
