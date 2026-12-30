import OMAReductions.R_oeis_a002145_R4_H2_R1_H1_R1
-- Source: https://oeis.org/A002145
-- Credit: @ShoQo (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a002145_R4_H2_R1_H1_R1.H1 := by
  intro e hl hu _ hm
  let k := (e - 100010) / 12
  have hk : k ≤ 24 := by dsimp [k]; omega
  have he : e = 100010 + 12*k := by dsimp [k]; omega
  rw [he]
  interval_cases k
  · exact ⟨109, 99901, by norm_num⟩
  · exact ⟨61, 99961, by norm_num⟩
  · exact ⟨73, 99961, by norm_num⟩
  · exact ⟨229, 99817, by norm_num⟩
  · exact ⟨97, 99961, by norm_num⟩
  · exact ⟨13, 100057, by norm_num⟩
  · exact ⟨13, 100069, by norm_num⟩
  · exact ⟨37, 100057, by norm_num⟩
  · exact ⟨37, 100069, by norm_num⟩
  · exact ⟨61, 100057, by norm_num⟩
  · exact ⟨61, 100069, by norm_num⟩
  · exact ⟨13, 100129, by norm_num⟩
  · exact ⟨97, 100057, by norm_num⟩
  · exact ⟨13, 100153, by norm_num⟩
  · exact ⟨109, 100069, by norm_num⟩
  · exact ⟨37, 100153, by norm_num⟩
  · exact ⟨13, 100189, by norm_num⟩
  · exact ⟨61, 100153, by norm_num⟩
  · exact ⟨13, 100213, by norm_num⟩
  · exact ⟨109, 100129, by norm_num⟩
  · exact ⟨13, 100237, by norm_num⟩
  · exact ⟨73, 100189, by norm_num⟩
  · exact ⟨37, 100237, by norm_num⟩
  · exact ⟨73, 100213, by norm_num⟩
  · exact ⟨61, 100237, by norm_num⟩
