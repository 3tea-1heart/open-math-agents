import OMAReductions.R_mo_291250_R1_H3_R1


theorem OMA.solution : OMA.R_mo_291250_R1_H3_R1.H1 := by
  rintro n M N hnt ⟨f, g, hfM, hgN, _, _, _⟩
  have hMne : M.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    have hN0 : N = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => hgN hy
    exact hnt 0 (by simp [hN0])
  have hNne : N.Nonempty := hMne.image f |>.mono (Set.image_subset_iff.mpr hfM)
  refine ⟨hMne, hNne, ?_⟩
  rintro ⟨rfl, rfl⟩
  apply hnt 0
  ext x
  simp
