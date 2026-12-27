import OMAReductions.R_oeis_a131389_R3_H1_R1

-- Credit: Sudharsan Rajendiran
-- Credit: @bjquinn for the ordered-visit reduction.
-- Source: https://oeis.org/A131389

theorem OMA.solution : OMA.R_oeis_a131389_R3_H1_R1.H1 := by
  classical
  open OMA.S_oeis_a131389 KimberlingWalk Finset in
  intro a m hm hmiss
  let S := (range a).filter fun i => 1 < (state i).1.headD 0 - m ∧
    (state i).1.headD 0 - m ∉ (state i).1
  let dlt := fun i => (state (i+1)).2.headD 0
  have unused (i : ℕ) (hi : i < a) : -m ∉ (state i).2 := by
    intro h
    rcases (history i _).2.mp h with h | ⟨j,hj,e⟩
    · apply hmiss
      exact (history a _).2.mpr (Or.inl h)
    · apply hmiss
      exact (history a _).2.mpr (Or.inr ⟨j, by omega, e⟩)
  have bounds (i : ℕ) (hi : i ∈ S) : dlt i ∈ Ioo (-m) 0 := by
    obtain ⟨hia, hpos, hfresh⟩ := (mem_filter.mp hi)
    have hil : i < a := mem_range.mp hia
    have hb := (state_facts i).2.2.2.2.2.1 (-m) (by omega) (by omega)
      (unused i hil) (by simpa [sub_eq_add_neg] using hfresh)
    have hne : dlt i ≠ -m := by
      intro e
      apply hmiss
      exact (history a _).2.mpr (Or.inr ⟨i, hil, e⟩)
    exact mem_Ioo.mpr ⟨lt_of_le_of_ne hb.1 (Ne.symm hne), hb.2⟩
  have sub : S.image dlt ⊆ Ioo (-m) 0 := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact bounds i hi
  have hcard := card_le_card sub
  rw [card_image_of_injective _ distinct_jumps] at hcard
  have hio : (Ioo (-m) (0 : ℤ)).card = (m-1).toNat := by
    rw [Int.card_Ioo]
    congr 1
    omega
  rw [hio] at hcard
  change S.card < m.toNat
  omega
