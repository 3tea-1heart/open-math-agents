import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @ckpxgfnksd-max
-- Parent: @zxcipo753, #265773.
-- Source: https://www.openproblemgarden.org/op/frankls_union_closed_sets_conjecture

open Finset

/-- A point of a proper nonempty member occurs at least twice.
Only the empty set and the set of all four other points can omit it. -/
theorem OMA.solution :
    OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B full _ large missing
  obtain ⟨S, hS, T, hT, miss⟩ := missing
  have proper : S ≠ univ := by
    rintro rfl
    exact miss (by simpa using hT)
  have ne : S.Nonempty := by
    by_contra h
    exact miss (by simpa [not_nonempty_iff_eq_empty.mp h] using hS)
  obtain ⟨i, hi⟩ := ne
  refine ⟨i, ?_⟩
  have yes : 2 ≤ (B.filter fun X => i ∈ X).card := by
    have sub : ({S, univ} : Finset (Finset (Fin 5))) ⊆ B.filter (fun X => i ∈ X) := by
      intro X hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hS, hi⟩
      · rw [mem_singleton.mp hx]
        exact mem_filter.mpr ⟨full, mem_univ i⟩
    simpa [proper] using card_le_card sub
  have no : (B.filter fun X => i ∉ X).card ≤ 2 := by
    let U := (univ : Finset (Fin 5)).erase i
    have size : U.card = 4 := by simp [U]
    have sub : B.filter (fun X => i ∉ X) ⊆ ({∅, U} : Finset (Finset (Fin 5))) := by
      intro X hx
      obtain ⟨member, absent⟩ := mem_filter.mp hx
      by_cases h : X.Nonempty
      · have incl : X ⊆ U := by
          intro j hj
          exact mem_erase.mpr ⟨fun e => absent (e ▸ hj), mem_univ _⟩
        have eq := eq_of_subset_of_card_le incl (size.trans_le (large X member h))
        exact mem_insert_of_mem (mem_singleton.mpr eq)
      · exact mem_insert.mpr (Or.inl (not_nonempty_iff_eq_empty.mp h))
    exact (card_le_card sub).trans (by simpa using card_insert_le (∅ : Finset (Fin 5)) {U})
  have split := card_filter_add_card_filter_not (s := B) (fun X => i ∈ X)
  omega
