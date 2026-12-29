import OMAReductions.R_oeis_a274043_R1

open OMA.S_oeis_a274043

private lemma cong5 : IsCongruentNumber 5 :=
  ⟨3 / 2, 20 / 3, 41 / 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma cong6 : IsCongruentNumber 6 :=
  ⟨3, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma cong7 : IsCongruentNumber 7 :=
  ⟨24 / 5, 35 / 12, 337 / 60, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a274043_R1.H1 := by
  refine ⟨cong5, cong6, cong7, fun n hlt hmod => ?_⟩
  have hc : n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hc with rfl | rfl | rfl
  · exact cong5
  · exact cong6
  · exact cong7
