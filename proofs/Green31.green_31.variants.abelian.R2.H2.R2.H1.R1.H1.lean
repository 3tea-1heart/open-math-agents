import OMAReductions.R_Green31_green_31_variants_abelian_R2_H2_R2_H1_R1
import Mathlib

/-! The small-cardinality branch contradicts the lower bound on the digit product. -/

theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R2_H2_R2_H1_R1.H1 := by
  intro G _ _ r d hcard hd _ hlarge
  have hp : 1 ≤ ∏ i : Fin r, (d i + 1) / 2 :=
    Finset.one_le_prod fun i _ => by have := hd i; omega
  omega
