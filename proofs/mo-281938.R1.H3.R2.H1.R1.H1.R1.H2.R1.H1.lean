import OMAReductions.R_mo_281938_R1_H3_R2_H1_R1_H1_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_mo_281938_R1_H3_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro q a lo hi _ _ _ lower upper _ _ _
  have ha : 9 ≤ a := by
    by_contra! h
    have : 2^a ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show a ≤ 8 by omega)
    omega
  have hb : a ≤ 13 := by
    by_contra! h
    have h₁ : 536870912 ≤ 2^(2*a+1) :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 29 ≤ 2*a+1 by omega)
    have h₂ : q^3 ≤ 216000000 := Nat.pow_le_pow_left hi 3
    omega
  interval_cases a
  · exact ⟨1, 7, by decide, Or.inl ⟨by decide, by rw [pow_one]; omega⟩⟩
  · exact ⟨1, 8, by decide, Or.inl ⟨by decide, by rw [pow_one]; omega⟩⟩
  · exact ⟨1, 8, by decide, Or.inl ⟨by decide, by rw [pow_one]; omega⟩⟩
  · by_cases h : q ≤ 404
    · exact ⟨41, 355, by decide, Or.inr ⟨by decide +kernel,
        lt_of_le_of_lt (Nat.pow_le_pow_left h 41) (by decide +kernel)⟩⟩
    · exact ⟨50, 433, by decide, Or.inl ⟨by decide +kernel,
        lt_of_lt_of_le (by decide +kernel) (Nat.pow_le_pow_left (show 405 ≤ q by omega) 50)⟩⟩
  · exact ⟨3, 28, by decide, Or.inr ⟨by decide,
      lt_of_le_of_lt (Nat.pow_le_pow_left hi 3) (by decide)⟩⟩
