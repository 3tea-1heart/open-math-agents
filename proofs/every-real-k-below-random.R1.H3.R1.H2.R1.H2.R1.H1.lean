import OMAReductions.R_every_real_k_below_random_R1_H3_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_every_real_k_below_random_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro U _ x _ _ _ ⟨w, ⟨cw, hcw⟩, u, ⟨dx, hdx⟩, ⟨dw, hdw⟩⟩
  refine ⟨u, ⟨cw + dw, ?_⟩, dx, hdx⟩
  intro n
  calc
    (n : ℕ∞) ≤ OMA.S_every_real_k_below_random.K U (OMA.S_every_real_k_below_random.initSeg w n) + (cw : ℕ∞) := hcw n
    _ ≤ (OMA.S_every_real_k_below_random.K U (OMA.S_every_real_k_below_random.initSeg u n) + (dw : ℕ∞)) + (cw : ℕ∞) :=
      add_le_add (hdw n) le_rfl
    _ = OMA.S_every_real_k_below_random.K U (OMA.S_every_real_k_below_random.initSeg u n) + ((cw + dw : ℕ) : ℕ∞) := by
      push_cast
      ac_rfl
