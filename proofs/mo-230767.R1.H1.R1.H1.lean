import OMAReductions.R_mo_230767_R1_H1_R1


theorem OMA.solution : OMA.R_mo_230767_R1_H1_R1.H1 := by
  classical
  intro K _ _ R S _ hS2 m hKm t ht
  have hR2 : 2 ≤ Nat.card R := Finite.one_lt_card
  have hS4 : 4 ≤ Nat.card S := by
    rw [hS2]
    nlinarith
  have hK2 : 2 ≤ Nat.card K := Finite.one_lt_card
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hKm
    omega
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [pow_one] at hKm
    have hbij : Function.Bijective (Subtype.val : S → K) :=
      (Nat.bijective_iff_injective_and_card (Subtype.val : S → K)).mpr
        ⟨Subtype.val_injective, hKm.symm⟩
    obtain ⟨s, hs⟩ := hbij.2 t
    exact ht (hs ▸ s.property)
  exact ⟨hR2, hS4, by omega⟩
