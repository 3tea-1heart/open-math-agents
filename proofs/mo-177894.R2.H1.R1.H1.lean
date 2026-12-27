import OMAReductions.R_mo_177894_R2_H1_R1


theorem OMA.solution : OMA.R_mo_177894_R2_H1_R1.H1 := by
  intro n e ht A hprop hmod a b c hA hab hbc hca
  have hab' : a ≠ b := by rintro rfl; exact ht.1 a hab
  have hbc' : b ≠ c := by rintro rfl; exact ht.1 b hbc
  have hca' : c ≠ a := by rintro rfl; exact ht.1 c hca
  have hcard : A.card = 3 := by
    rw [hA, Finset.card_insert_of_notMem (by simp [hab', hca'.symm]),
      Finset.card_insert_of_notMem (by simp [hbc']), Finset.card_singleton]
  have hlt : A.card < (Finset.univ : Finset (Fin n)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, hprop⟩)
  rw [hcard, Finset.card_fin] at hlt
  refine ⟨hab', hbc', hca', hcard, by omega, fun z hz => ?_⟩
  have haA : a ∈ A := by simp [hA]
  by_cases hza : e z a
  · exact Or.inl fun u hu => (hmod z hz a haA u hu).mp hza
  · refine Or.inr fun u hu => ?_
    have hzu : ¬ e z u := fun h => hza ((hmod z hz u hu a haA).mp h)
    have huz_ne : u ≠ z := by rintro rfl; exact hz hu
    exact (ht.2 u z huz_ne).2 hzu
