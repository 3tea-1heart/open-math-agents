import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R3

-- Step Selfridge.selfridge_conjecture.R1.H2.R3.H3: hypothesis H3 of reduction Selfridge.selfridge_conjecture.R1.H2.R3
-- Credit: @benfavre
-- H3 := ∀ p : ℕ, 10000 < p → Even p → ¬ Selfridge.IsSelfridge p

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R3.H3 := by
  intro p hp hev hself
  exact Nat.not_even_iff_odd.mpr hself.1 hev

