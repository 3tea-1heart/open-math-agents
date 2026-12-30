import OMAReductions.R_oeis_a157950_R1

open OMA.S_oeis_a157950

theorem OMA.solution : OMA.R_oeis_a157950_R1.H1 := by
  refine ⟨fun p ⟨hp, hp8⟩ => ?_, fun hunb => ?_⟩
  · have hp2 : 2 ≤ p := hp.two_le
    have hnot16 : p ^ 8 % 17 ≠ 16 := by
      intro h16
      have hd17 : 17 ∣ p ^ 8 + 2 ^ 8 := ⟨(p ^ 8 + 256) / 17, by omega⟩
      have heq := (hp8.dvd_iff_eq (by norm_num : 17 ≠ 1)).mp hd17
      have hge : 256 ≤ p ^ 8 + 2 ^ 8 := by omega
      omega
    have hne2 : p ≠ 2 := by
      rintro rfl
      norm_num at hp8
    have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hne2)
    have hp13 : 13 ≤ p := by
      by_contra hlt
      have hc : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
          p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnot16 (by norm_num)
      · norm_num at hp
      · exact hnot16 (by norm_num)
      · norm_num at hp
      · exact hnot16 (by norm_num)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact hnot16 (by norm_num)
      · norm_num at hp
    exact ⟨hodd, hp13, hnot16⟩
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    obtain ⟨p, hgt, _, _, hp, hp8⟩ := hunb (max N 13) (le_max_right N 13)
    exact ⟨p, ⟨hp, hp8⟩, by omega⟩
