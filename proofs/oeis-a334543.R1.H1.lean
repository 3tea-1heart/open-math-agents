import OMAReductions.R_oeis_a334543_R1

open OMA.S_oeis_a334543

theorem OMA.solution : OMA.R_oeis_a334543_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro g ⟨p, q, ⟨_, _, hp6, hq6, hlt, _⟩, rfl⟩
    exact ⟨by omega, ⟨(q - p) / 6, by omega⟩⟩
  · refine ⟨5, 11, ⟨by norm_num, by norm_num, rfl, rfl, by omega, ?_⟩, rfl⟩
    intro m h1 h2 _ hm6; omega
  · refine ⟨29, 41, ⟨by norm_num, by norm_num, rfl, rfl, by omega, ?_⟩, rfl⟩
    intro m h1 h2 hmp hm6
    have hm35 : m = 35 := by omega
    subst hm35; norm_num at hmp
  · refine ⟨149, 167, ⟨by norm_num, by norm_num, rfl, rfl, by omega, ?_⟩, rfl⟩
    intro m h1 h2 hmp hm6
    have hc : m = 155 ∨ m = 161 := by omega
    rcases hc with rfl | rfl <;> norm_num at hmp
