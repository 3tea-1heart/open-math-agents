import OMAReductions.R_oeis_a185101_R1_H1_R1

-- Step oeis-a185101.R1.H1.R1.H1: each even m in [4, 304] is a + b or 2 + a + b with a < b odd noncomposites
-- (1 or a prime); the pair for each m was found by a computer search.

theorem OMA.solution : OMA.R_oeis_a185101_R1_H1_R1.H1 := by
  intro m h1 h2 h3
  obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
  have ht1 : 2 ≤ t := by omega
  have ht2 : t ≤ 152 := by omega
  interval_cases t
  · exact ⟨1, 3, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 3, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 5, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 7, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 11, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 11, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 13, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 17, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 17, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 19, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 23, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 23, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 23, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 29, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 29, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 31, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 31, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 37, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 37, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 41, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 41, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 43, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 47, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 47, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 47, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 53, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 53, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 53, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 59, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 59, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 61, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 61, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 67, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 67, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 71, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 71, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 73, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 73, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 79, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 79, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 83, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 83, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 83, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 89, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 89, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 89, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨5, 89, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 97, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 97, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 101, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 101, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 103, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 107, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 107, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 109, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 113, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 113, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 113, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨5, 113, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨7, 113, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨11, 113, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨11, 113, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 127, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 127, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 131, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 131, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 131, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 137, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 137, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 139, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 139, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨5, 139, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨7, 139, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 149, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 149, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 151, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 151, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 157, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 157, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 157, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 163, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 163, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 167, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 167, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 167, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 173, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 173, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 173, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 179, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 179, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 181, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 181, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨5, 181, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨7, 181, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 191, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 191, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 193, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 197, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 197, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 199, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 199, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨5, 199, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨7, 199, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨11, 197, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 211, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 211, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 211, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨5, 211, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨7, 211, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨11, 211, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 223, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 223, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 227, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 227, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 229, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 233, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 233, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 233, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 239, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 239, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 241, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 241, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨5, 241, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨7, 241, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 251, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 251, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 251, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 257, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 257, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 257, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 263, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 263, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 263, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 269, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 269, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 271, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 271, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 277, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 277, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 281, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 281, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 283, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 283, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨5, 283, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨7, 283, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨1, 293, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨1, 293, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨3, 293, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨5, 293, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨7, 293, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inr (by norm_num)⟩
  · exact ⟨11, 293, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), Or.inr (by norm_num), Or.inl (by norm_num)⟩
