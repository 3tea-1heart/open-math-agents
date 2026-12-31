import OMAReductions.R_Green14_W_3_15_R1_H2_R2_H1_R1

-- Credit: @yi908478-oss
-- The 14 disjoint intervals starting at 0,15,...,195 are all required.
-- Dividing their hits by 15 recovers the interval indices.
private theorem fourteen_blocks (S : Finset ℕ)
    (h : ∀ a d : ℕ, 0 < d → a + 14 * d ≤ 217 → ∃ t : Fin 15, a + t.val * d ∈ S) :
    14 ≤ S.card := by
  have sub : Finset.range 14 ⊆ S.image (fun n => n / 15) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨t, ht⟩ := h (15*i) 1 (by decide) (by omega)
    refine Finset.mem_image.mpr ⟨_, ht, ?_⟩
    have lt := t.isLt
    change (15*i + t.val*1) / 15 = i
    omega
  simpa using (Finset.card_le_card sub).trans Finset.card_image_le

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R2_H1_R1.H1 := by
  intro S hsmall _ hit _
  have h := fourteen_blocks S hit
  omega
