import OMAReductions.R_mo_268590_R1_H2_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_mo_268590_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N b lo hi hb len odd
  have pow : b ^ 8 ≤ N := (Nat.lt_digits_length_iff (by omega : 1 < b) N).mp len
  have base : b = 2 := by
    by_contra h
    have h3 : 6561 ≤ b ^ 8 := Nat.pow_le_pow_left (by omega : 3 ≤ b) 8
    omega
  subst b
  have lower : 5 < (Nat.digits 3 N).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 3) N).mpr (by omega)
  have upper : (Nat.digits 3 N).length ≤ 6 :=
    (Nat.digits_length_le_iff (by decide : 1 < 3) N).mpr (by omega)
  obtain ⟨t, ht⟩ : Odd (Nat.digits 3 N).length := odd 1 (by decide)
  omega
