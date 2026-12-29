import OMAReductions.R_oeis_a002145_R4_H2_R1_H3_R1
-- Source: https://oeis.org/A002145
-- Credit: @ShoQo (statement)
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a002145_R4_H2_R1_H3_R1.H1 := by
  intro e hl hu _ hm
  let k := (e - 100006) / 12
  have hk : k ≤ 24 := by dsimp [k]; omega
  have he : e = 100006 + 12*k := by dsimp [k]; omega
  rw [he]
  interval_cases k
  · exact ⟨17, 99989, by norm_num⟩
  · exact ⟨29, 99989, by norm_num⟩
  · exact ⟨41, 99989, by norm_num⟩
  · exact ⟨53, 99989, by norm_num⟩
  · exact ⟨5, 100049, by norm_num⟩
  · exact ⟨17, 100049, by norm_num⟩
  · exact ⟨29, 100049, by norm_num⟩
  · exact ⟨41, 100049, by norm_num⟩
  · exact ⟨53, 100049, by norm_num⟩
  · exact ⟨5, 100109, by norm_num⟩
  · exact ⟨17, 100109, by norm_num⟩
  · exact ⟨29, 100109, by norm_num⟩
  · exact ⟨41, 100109, by norm_num⟩
  · exact ⟨53, 100109, by norm_num⟩
  · exact ⟨5, 100169, by norm_num⟩
  · exact ⟨17, 100169, by norm_num⟩
  · exact ⟨5, 100193, by norm_num⟩
  · exact ⟨17, 100193, by norm_num⟩
  · exact ⟨29, 100193, by norm_num⟩
  · exact ⟨41, 100193, by norm_num⟩
  · exact ⟨53, 100193, by norm_num⟩
  · exact ⟨89, 100169, by norm_num⟩
  · exact ⟨101, 100169, by norm_num⟩
  · exact ⟨89, 100193, by norm_num⟩
  · exact ⟨101, 100193, by norm_num⟩
