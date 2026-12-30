import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2_H2_R1
import Mathlib

-- Credit: @sntntHb
-- Source: https://erdosproblems.com/10
theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2_H2_R1.H1 := by
  intro n _ _ _ hn
  subst n
  exact ⟨7, {1}, by decide, by decide, by decide⟩

