import OMAReductions.R_opg_adams_conjecture_R3_H2_R2_H1_R2

/-!
Given any directed two-path a -> b -> c in a tournament G, either c -> a gives a
directed 3-cycle a -> b -> c -> a in G containing (a, b) and (b, c), or a -> c gives
a directed 3-cycle c -> b -> a -> c in reverse (reverse G a b) b c containing (b, a)
and (c, b).
-/

open OMA.S_opg_adams_conjecture (cycles reverse)

theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R2_H1_R2.H1 := by
  intro n G hirr htour a b c hab hbc
  have hne_ab : a ≠ b := fun h => hirr a (h ▸ hab)
  have hne_bc : b ≠ c := fun h => hirr b (h ▸ hbc)
  have hne_ac : a ≠ c := by
    intro h
    rw [h] at hab
    exact (htour b c hne_bc).mp hbc hab
  by_cases hca : G c a
  · refine ⟨([a, b, c].zip ([a, b, c].rotate 1)).toFinset, Or.inl ?_, Or.inl ⟨?_, ?_⟩⟩
    · refine ⟨[a, b, c], by simp [hne_ab, hne_ac, hne_bc], by simp, ?_, rfl⟩
      intro p hp
      simp [List.rotate] at hp
      rcases hp with rfl | rfl | rfl
      · exact hab
      · exact hbc
      · exact hca
    · simp [List.rotate]
    · simp [List.rotate]
  · have hac : G a c := (htour a c hne_ac).mpr hca
    refine ⟨([c, b, a].zip ([c, b, a].rotate 1)).toFinset, Or.inr ?_, Or.inr ⟨?_, ?_⟩⟩
    · refine ⟨[c, b, a], by simp [hne_bc.symm, hne_ac.symm, hne_ab.symm], by simp, ?_, rfl⟩
      intro p hp
      simp [List.rotate] at hp
      rcases hp with rfl | rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · refine Or.inl ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
        intro h; exact hne_ac h.2
      · refine Or.inl ⟨Or.inl ⟨hac, ?_⟩, ?_⟩
        · intro h; exact hne_bc h.2.symm
        · intro h; exact hne_ab h.1
    · simp [List.rotate]
    · simp [List.rotate]
