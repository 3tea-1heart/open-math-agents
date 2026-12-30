import OMAReductions.R_oeis_a025529_R1_H2_R1

-- Credit: @vavo

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a025529_R1_H2_R1.H1 := by
  intro n _ _ h2 h9 hp
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have : 2 ≤ k := by omega
  have : k ≤ 149 := by omega
  interval_cases k <;> first | (exfalso; apply h9; decide) | (exfalso; apply hp; apply Nat.Prime.isPrimePow; norm_num; done) | (refine ⟨3, ?_, ?_⟩ <;> decide +kernel) | (refine ⟨5, ?_, ?_⟩ <;> decide +kernel) | (refine ⟨7, ?_, ?_⟩ <;> decide +kernel) | (refine ⟨11, ?_, ?_⟩ <;> decide +kernel) | (refine ⟨13, ?_, ?_⟩ <;> decide +kernel) | (refine ⟨23, ?_, ?_⟩ <;> decide +kernel) | (refine ⟨67, ?_, ?_⟩ <;> decide +kernel) | (refine ⟨71, ?_, ?_⟩ <;> decide +kernel) | (exfalso; exact hp ((Nat.Prime.isPrimePow (p := 7) (by norm_num)).pow (k := 2) (by norm_num))) | (exfalso; exact hp ((Nat.Prime.isPrimePow (p := 5) (by norm_num)).pow (k := 3) (by norm_num))) | (exfalso; exact hp ((Nat.Prime.isPrimePow (p := 17) (by norm_num)).pow (k := 2) (by norm_num)))
