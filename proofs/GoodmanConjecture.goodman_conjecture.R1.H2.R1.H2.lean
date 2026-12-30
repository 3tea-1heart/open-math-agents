import OMAReductions.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1

-- Credit: @qixingyiguan
-- Normalization excludes the strict branch of this particular split.
theorem OMA.solution : OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1.H2 := by
  intro f h p n _ _ hf _
  rw [hf.map_zero, norm_zero] at h
  exact False.elim (not_lt_of_ge zero_le_one h)
