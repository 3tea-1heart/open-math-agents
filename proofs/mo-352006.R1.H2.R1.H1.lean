import OMAReductions.R_mo_352006_R1_H2_R1

-- Step mo-352006.R1.H2.R1.H1: for each prime q ≤ 300 with q % 12 = 11 an explicit u with q^2 - 4u and 16u^2 - q prime (computer search).

theorem OMA.solution : OMA.R_mo_352006_R1_H2_R1.H1 := by
  intro q h1 h2 h3
  interval_cases q
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨24, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨75, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
