import OMAReductions.R_oeis_a309132_R1_H2_R1_H3_R1

-- Source: https://oeis.org/A309132
-- Credit: @divmxnd0x

theorem OMA.solution : OMA.R_oeis_a309132_R1_H2_R1_H3_R1.H1 := by
  intro s h2 _ hp
  have h : Odd (2 : ℕ) := (hp 2 h2).2
  exact False.elim (by obtain ⟨k, hk⟩ := h; omega)

