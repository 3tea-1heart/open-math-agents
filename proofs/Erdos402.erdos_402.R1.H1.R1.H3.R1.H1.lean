import OMAReductions.R_Erdos402_erdos_402_R1_H1_R1_H3_R1

-- Step Erdos402.erdos_402.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction Erdos402.erdos_402.R1.H1.R1.H3.R1
-- Credit: @benfavre
-- H1 := ∀ (B : Finset ℕ), 1 ∈ B → 0 ∉ B → B.gcd id = 1 → 65536 ≤ B.card →     (∃ z ∈ B, ¬ Squarefree z) →     (∀ z ∈ B, ∀ q : ℕ, q.Prime → q ∣ z → 2 * q < B.card) →     ∃ x ∈ B, ∃ y ∈ B, x.gcd y * B.card ≤ x

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H1_R1_H3_R1.H1 := by
  intro B h1 h0 _ _ _ _
  have hne : B.Nonempty := ⟨1, h1⟩
  refine ⟨B.max' hne, Finset.max'_mem B hne, 1, h1, ?_⟩
  rw [Nat.gcd_one_right, one_mul]
  have hsub : B ⊆ Finset.Icc 1 (B.max' hne) := fun z hz =>
    Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h => h0 (h ▸ hz), Finset.le_max' B z hz⟩
  calc B.card ≤ (Finset.Icc 1 (B.max' hne)).card := Finset.card_le_card hsub
    _ = B.max' hne := by rw [Nat.card_Icc]; omega

