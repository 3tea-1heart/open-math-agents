import OMAReductions.R_oeis_a256835_R1

open OMA.S_oeis_a256835

theorem OMA.solution : OMA.R_oeis_a256835_R1.H1 := by
  refine ⟨fun n hp => ?_, ⟨?_, ?_⟩, fun hunb => ?_⟩
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hnot7 : ¬ 7 ∣ m := by
        rintro ⟨t, rfl⟩
        have hd7 : 7 ∣ (7 * t + 7 * t) ^ 2 + 2401 := ⟨28 * t ^ 2 + 343, by ring⟩
        have heq := (hp.dvd_iff_eq (by norm_num : 7 ≠ 1)).mp hd7
        nlinarith
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hc : m = 0 ∨ m = 1 := by omega
        rcases hc with rfl | rfl
        · have hd7 : 7 ∣ (0 + 0) ^ 2 + 2401 := ⟨343, by norm_num⟩
          have heq := (hp.dvd_iff_eq (by norm_num : 7 ≠ 1)).mp hd7
          norm_num at heq
        · have hd5 : 5 ∣ (1 + 1) ^ 2 + 2401 := ⟨481, by norm_num⟩
          have heq := (hp.dvd_iff_eq (by norm_num : 5 ≠ 1)).mp hd5
          norm_num at heq
      exact ⟨m, by ring, hnot7, hm2⟩
    · have hd2 : 2 ∣ (2 * m + 1) ^ 2 + 2401 := ⟨2 * m ^ 2 + 2 * m + 1201, by ring⟩
      have heq := (hp.dvd_iff_eq (by norm_num : 2 ≠ 1)).mp hd2
      nlinarith
  · exact ⟨by norm_num, 4, by norm_num⟩
  · exact ⟨by norm_num, 6, by norm_num⟩
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    obtain ⟨m, hgt, _, hp⟩ := hunb (max N 3) (le_max_right N 3)
    refine ⟨4 * m ^ 2 + 2401, ⟨hp, 2 * m, by ring⟩, ?_⟩
    have hN : N < m := lt_of_le_of_lt (le_max_left N 3) hgt
    nlinarith
