import OMAReductions.R_mo_164335_R1_H1_R1


theorem OMA.solution : OMA.R_mo_164335_R1_H1_R1.H1 := by
  intro n G _ s hs hnot
  constructor
  · intro i j hij
    by_contra hne
    have hji : j ≠ i := fun h => hne h.symm
    let t : Fin n → G := fun k => s (i.succAbove k)
    apply hnot
    refine ⟨t, top_unique ?_⟩
    rw [← hs]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨m, rfl⟩
    by_cases hmi : m = i
    · subst hmi
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hji
      exact ⟨k, by dsimp [t]; rw [hk, hij]⟩
    · have hmi' : m ≠ i := hmi
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hmi'
      exact ⟨k, by dsimp [t]; rw [hk]⟩
  · intro i hi1
    let t : Fin n → G := fun k => s (i.succAbove k)
    apply hnot
    refine ⟨t, top_unique ?_⟩
    rw [← hs, Subgroup.closure_le]
    rintro _ ⟨m, rfl⟩
    by_cases hmi : m = i
    · subst hmi
      rw [hi1]
      exact Subgroup.one_mem _
    · have hmi' : m ≠ i := hmi
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hmi'
      exact Subgroup.subset_closure ⟨k, by dsimp [t]; rw [hk]⟩
