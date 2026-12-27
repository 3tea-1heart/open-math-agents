import OMAReductions.R_oeis_a339883_R3_H2_R1
-- Credit: @OreKouNeko
-- Source: https://oeis.org/A339883

open OMA.S_oeis_a339883
private lemma finiteStart : ∀ x ∈ Finset.range 301, IsStart x → x = 72 ∨ x = 216 := by
  unfold IsStart
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a339883_R3_H2_R1.H1 := by
  intro x hx hs _
  have hh := finiteStart x (Finset.mem_range.mpr (by omega)) hs
  rcases hh with rfl | rfl <;> decide
