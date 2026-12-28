import OMAReductions.R_oeis_a282542_R1_H2_R1_H1_R1

-- Step oeis-a282542.R1.H2.R1.H1.R1.H1: for each n = 8 s + 7 in (16384, 17384] an explicit representation
-- n = x^2 + y^2 + z^2 + w^2 with x + 3y + 5z a square and one of y, z, w an odd square (computer search).

theorem OMA.solution : OMA.R_oeis_a282542_R1_H2_R1_H1_R1.H1 := by
  intro n h1 h2 _ h4
  obtain ⟨s, rfl⟩ : ∃ s, n = 8 * s + 7 := ⟨n / 8, by omega⟩
  have hs1 : 2048 ≤ s := by omega
  have hs2 : s ≤ 2172 := by omega
  interval_cases s
  · exact ⟨2, 99, 5, 81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18, by norm_num⟩, Or.inr (Or.inr ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨1, 126, 21, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, Or.inr (Or.inr ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨1, 118, 9, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, Or.inr (Or.inl ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨3, 1, 23, 126, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨11, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨1, 41, 121, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨27, by norm_num⟩, Or.inr (Or.inl ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨1, 66, 25, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨3, 121, 42, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inl ⟨11, by decide, by norm_num⟩⟩
  · exact ⟨2, 1, 79, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨1, 81, 97, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨27, by norm_num⟩, Or.inl ⟨9, by decide, by norm_num⟩⟩
  · exact ⟨2, 63, 77, 81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inr (Or.inr ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨2, 119, 25, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨2, 91, 25, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨3, 1, 114, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨2, 1, 19, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨1, 1, 105, 74, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨23, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨1, 90, 81, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inl ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨1, 41, 121, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨27, by norm_num⟩, Or.inr (Or.inl ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨1, 110, 49, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inr (Or.inl ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨1, 18, 9, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨2, 23, 37, 121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16, by norm_num⟩, Or.inr (Or.inr ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨1, 105, 25, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨21, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨3, 49, 15, 118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨15, by norm_num⟩, Or.inl ⟨7, by decide, by norm_num⟩⟩
  · exact ⟨1, 73, 1, 106, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨15, by norm_num⟩, Or.inr (Or.inl ⟨1, by decide, by norm_num⟩)⟩
  · exact ⟨2, 3, 49, 119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16, by norm_num⟩, Or.inr (Or.inl ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨1, 25, 9, 126, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨11, by norm_num⟩, Or.inl ⟨5, by decide, by norm_num⟩⟩
  · exact ⟨2, 31, 1, 125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨1, by decide, by norm_num⟩)⟩
  · exact ⟨1, 33, 25, 122, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨15, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨1, 91, 42, 81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, Or.inr (Or.inr ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨11, 121, 22, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, Or.inl ⟨11, by decide, by norm_num⟩⟩
  · exact ⟨1, 35, 94, 81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inr (Or.inr ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨1, 15, 42, 121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16, by norm_num⟩, Or.inr (Or.inr ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨2, 43, 25, 119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨1, 26, 81, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, Or.inr (Or.inl ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨2, 3, 1, 129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨1, by decide, by norm_num⟩)⟩
  · exact ⟨2, 13, 43, 121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16, by norm_num⟩, Or.inr (Or.inr ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨3, 1, 50, 119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨2, 33, 95, 81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inr (Or.inr ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨1, 90, 81, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inl ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨2, 23, 121, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inl ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨3, 81, 23, 98, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨19, by norm_num⟩, Or.inl ⟨9, by decide, by norm_num⟩⟩
  · exact ⟨1, 110, 49, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inr (Or.inl ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨2, 33, 115, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inr ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨1, 15, 126, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inr ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨3, 129, 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, Or.inr (Or.inr ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨1, 10, 1, 129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨1, by decide, by norm_num⟩)⟩
  · exact ⟨3, 9, 119, 50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨25, by norm_num⟩, Or.inl ⟨3, by decide, by norm_num⟩⟩
  · exact ⟨1, 6, 9, 129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨1, 10, 45, 121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16, by norm_num⟩, Or.inr (Or.inr ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨2, 9, 7, 129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨3, by decide, by norm_num⟩⟩
  · exact ⟨2, 23, 25, 125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨1, 6, 25, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨6, 1, 11, 129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨1, 41, 121, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨27, by norm_num⟩, Or.inr (Or.inl ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨1, 118, 9, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, Or.inr (Or.inl ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨1, 10, 129, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inr ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨2, 91, 25, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨7, 73, 70, 81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inr (Or.inr ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨6, 25, 119, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inl ⟨5, by decide, by norm_num⟩⟩
  · exact ⟨2, 1, 79, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨1, 66, 25, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨1, 25, 57, 114, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨19, by norm_num⟩, Or.inl ⟨5, by decide, by norm_num⟩⟩
  · exact ⟨7, 9, 90, 93, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, Or.inl ⟨3, by decide, by norm_num⟩⟩
  · exact ⟨1, 121, 33, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨23, by norm_num⟩, Or.inl ⟨11, by decide, by norm_num⟩⟩
  · exact ⟨2, 123, 41, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inr (Or.inr ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨1, 1, 1, 130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨3, 49, 95, 74, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨25, by norm_num⟩, Or.inl ⟨7, by decide, by norm_num⟩⟩
  · exact ⟨5, 27, 98, 81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inr (Or.inr ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨2, 13, 127, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inr ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨2, 73, 71, 81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inr (Or.inr ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨1, 110, 69, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inr ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨5, 5, 1, 130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inl ⟨1, by decide, by norm_num⟩)⟩
  · exact ⟨7, 1, 3, 130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨1, 1, 33, 126, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨13, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨3, 1, 114, 63, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨1, 1, 9, 130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨1, 30, 117, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inr ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨1, 41, 121, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨27, by norm_num⟩, Or.inr (Or.inl ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨2, 1, 19, 129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨2, 9, 91, 93, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, Or.inl ⟨3, by decide, by norm_num⟩⟩
  · exact ⟨2, 23, 121, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inl ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨1, 65, 49, 102, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨21, by norm_num⟩, Or.inr (Or.inl ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨1, 26, 81, 99, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, Or.inr (Or.inl ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨1, 18, 9, 129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨2, 3, 49, 121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16, by norm_num⟩, Or.inr (Or.inl ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨1, 90, 81, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inl ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨5, 2, 49, 121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16, by norm_num⟩, Or.inr (Or.inl ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨1, 41, 81, 94, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨23, by norm_num⟩, Or.inr (Or.inl ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨1, 75, 70, 81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inr (Or.inr ⟨9, by decide, by norm_num⟩)⟩
  · exact ⟨2, 31, 1, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨1, by decide, by norm_num⟩)⟩
  · exact ⟨1, 110, 49, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inr (Or.inl ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨1, 1, 105, 78, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨23, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨2, 43, 25, 121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨1, 81, 97, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨27, by norm_num⟩, Or.inl ⟨9, by decide, by norm_num⟩⟩
  · exact ⟨3, 1, 15, 130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨3, 121, 42, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inl ⟨11, by decide, by norm_num⟩⟩
  · exact ⟨3, 1, 50, 121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨5, 78, 49, 93, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, Or.inr (Or.inl ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨1, 106, 1, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18, by norm_num⟩, Or.inr (Or.inl ⟨1, by decide, by norm_num⟩)⟩
  · exact ⟨1, 1, 57, 118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨17, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨3, 1, 87, 98, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨21, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨1, 25, 73, 106, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨21, by norm_num⟩, Or.inl ⟨5, by decide, by norm_num⟩⟩
  · exact ⟨2, 23, 121, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inl ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨1, 81, 57, 86, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨23, by norm_num⟩, Or.inl ⟨9, by decide, by norm_num⟩⟩
  · exact ⟨2, 131, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, Or.inr (Or.inl ⟨1, by decide, by norm_num⟩)⟩
  · exact ⟨1, 41, 121, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨27, by norm_num⟩, Or.inr (Or.inl ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨3, 1, 114, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨1, 26, 49, 119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18, by norm_num⟩, Or.inr (Or.inl ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨1, 46, 1, 123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inl ⟨1, by decide, by norm_num⟩)⟩
  · exact ⟨1, 118, 9, 57, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, Or.inr (Or.inl ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨1, 10, 1, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨1, by decide, by norm_num⟩)⟩
  · exact ⟨2, 1, 79, 105, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, Or.inl ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨1, 6, 9, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨2, 23, 25, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨2, 9, 7, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨3, by decide, by norm_num⟩⟩
  · exact ⟨1, 6, 25, 129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inl ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨1, 110, 49, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, Or.inr (Or.inl ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨2, 49, 35, 117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18, by norm_num⟩, Or.inl ⟨7, by decide, by norm_num⟩⟩
  · exact ⟨2, 51, 49, 111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, Or.inr (Or.inl ⟨7, by decide, by norm_num⟩)⟩
  · exact ⟨2, 131, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, Or.inr (Or.inl ⟨1, by decide, by norm_num⟩)⟩
  · exact ⟨2, 113, 67, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inr ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨3, 131, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨21, by norm_num⟩, Or.inr (Or.inl ⟨3, by decide, by norm_num⟩)⟩
  · exact ⟨5, 22, 121, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inl ⟨11, by decide, by norm_num⟩)⟩
  · exact ⟨1, 10, 129, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inr ⟨5, by decide, by norm_num⟩)⟩
  · exact ⟨3, 121, 15, 50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨21, by norm_num⟩, Or.inl ⟨11, by decide, by norm_num⟩⟩
  · exact ⟨2, 23, 121, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, Or.inr (Or.inl ⟨11, by decide, by norm_num⟩)⟩
