import OMAReductions.R_oeis_a218279_R1

private lemma twin_mod6 {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) :
    p = 3 ∨ (5 ≤ p ∧ p % 6 = 5) := by
  have hge2 : 2 ≤ p := hp.two_le
  by_cases hle3 : p ≤ 3
  · have hc : p = 2 ∨ p = 3 := by omega
    rcases hc with rfl | rfl
    · norm_num at hp2
    · exact Or.inl rfl
  · right
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hmod <;> omega
    have hne0 : p % 3 ≠ 0 := by
      intro h0
      have hd3 : 3 ∣ p := ⟨p / 3, by omega⟩
      have heq := (hp.dvd_iff_eq (by norm_num : 3 ≠ 1)).mp hd3
      omega
    have hne1 : p % 3 ≠ 1 := by
      intro h1
      have hd3 : 3 ∣ p + 2 := ⟨(p + 2) / 3, by omega⟩
      have heq := (hp2.dvd_iff_eq (by norm_num : 3 ≠ 1)).mp hd3
      omega
    exact ⟨by omega, by omega⟩

theorem OMA.solution : OMA.R_oeis_a218279_R1.H1 := by
  refine ⟨fun _ => twin_mod6, fun p hlt hp hp2 => ?_⟩
  rcases twin_mod6 hp hp2 with rfl | ⟨hp5, hm6⟩
  · exact ⟨2, by omega, by decide⟩
  · have hc : p = 5 ∨ p = 11 ∨ p = 17 ∨ p = 23 ∨ p = 29 ∨ p = 35 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · norm_num at hp2
    · exact ⟨3, by omega, by decide⟩
    · norm_num at hp
