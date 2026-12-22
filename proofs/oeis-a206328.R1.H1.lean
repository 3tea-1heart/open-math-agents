import OMAReductions.R_oeis_a206328_R1

open OMA.S_oeis_a206328

private lemma mod10_law (n : ℕ) (hp1 : (n ^ 2 + 1).Prime) (hp2 : ((n + 2) ^ 2 + 1).Prime) :
    n = 2 ∨ n % 10 = 4 := by
  by_cases hn2 : n = 2
  · exact Or.inl hn2
  · right
    by_cases hn0 : n = 0
    · subst hn0; norm_num at hp1
    · obtain ⟨q, r, hr10, heq⟩ : ∃ q r : ℕ, r < 10 ∧ n = 10 * q + r :=
        ⟨n / 10, n % 10, Nat.mod_lt n (by omega), (Nat.div_add_mod n 10).symm⟩
      have hrem : n % 10 = r := by omega
      rw [hrem]
      subst heq
      have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
      rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hq1 : 1 ≤ q := by omega
        have hd5 : 5 ∣ (10 * q + 0 + 2) ^ 2 + 1 := ⟨20 * q ^ 2 + 8 * q + 1, by ring⟩
        have hexp : (10 * q + 0 + 2) ^ 2 + 1 = 100 * (q * q) + 40 * q + 5 := by ring
        rcases hp2.eq_one_or_self_of_dvd 5 hd5 with h | h <;> omega
      · have hd2 : 2 ∣ (10 * q + 1 + 2) ^ 2 + 1 := ⟨50 * q ^ 2 + 30 * q + 5, by ring⟩
        have hexp : (10 * q + 1 + 2) ^ 2 + 1 = 100 * (q * q) + 60 * q + 10 := by ring
        rcases hp2.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega
      · have hq1 : 1 ≤ q := by omega
        have hd5 : 5 ∣ (10 * q + 2) ^ 2 + 1 := ⟨20 * q ^ 2 + 8 * q + 1, by ring⟩
        have hexp : (10 * q + 2) ^ 2 + 1 = 100 * (q * q) + 40 * q + 5 := by ring
        rcases hp1.eq_one_or_self_of_dvd 5 hd5 with h | h <;> omega
      · have hd2 : 2 ∣ (10 * q + 3) ^ 2 + 1 := ⟨50 * q ^ 2 + 30 * q + 5, by ring⟩
        have hexp : (10 * q + 3) ^ 2 + 1 = 100 * (q * q) + 60 * q + 10 := by ring
        rcases hp1.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega
      · rfl
      · have hd2 : 2 ∣ (10 * q + 5) ^ 2 + 1 := ⟨50 * q ^ 2 + 50 * q + 13, by ring⟩
        have hexp : (10 * q + 5) ^ 2 + 1 = 100 * (q * q) + 100 * q + 26 := by ring
        rcases hp1.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega
      · have hd5 : 5 ∣ (10 * q + 6 + 2) ^ 2 + 1 := ⟨20 * q ^ 2 + 32 * q + 13, by ring⟩
        have hexp : (10 * q + 6 + 2) ^ 2 + 1 = 100 * (q * q) + 160 * q + 65 := by ring
        rcases hp2.eq_one_or_self_of_dvd 5 hd5 with h | h <;> omega
      · have hd2 : 2 ∣ (10 * q + 7) ^ 2 + 1 := ⟨50 * q ^ 2 + 70 * q + 25, by ring⟩
        have hexp : (10 * q + 7) ^ 2 + 1 = 100 * (q * q) + 140 * q + 50 := by ring
        rcases hp1.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega
      · have hd5 : 5 ∣ (10 * q + 8) ^ 2 + 1 := ⟨20 * q ^ 2 + 32 * q + 13, by ring⟩
        have hexp : (10 * q + 8) ^ 2 + 1 = 100 * (q * q) + 160 * q + 65 := by ring
        rcases hp1.eq_one_or_self_of_dvd 5 hd5 with h | h <;> omega
      · have hd2 : 2 ∣ (10 * q + 9) ^ 2 + 1 := ⟨50 * q ^ 2 + 90 * q + 41, by ring⟩
        have hexp : (10 * q + 9) ^ 2 + 1 = 100 * (q * q) + 180 * q + 82 := by ring
        rcases hp1.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a206328_R1.H1 := by
  refine ⟨mod10_law, fun p hp => ?_, fun hunb => Set.infinite_of_forall_exists_gt (fun N => ?_)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 2, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 4, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 14, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 24, by norm_num, by norm_num⟩
  · obtain ⟨k, hgt, hp1, hp2⟩ := hunb (max N 3) (Nat.le_max_right N 3)
    have hNk : N < k := lt_of_le_of_lt (Nat.le_max_left N 3) hgt
    have hge : k ≤ (10 * k + 4) ^ 2 := by nlinarith
    exact ⟨(10 * k + 4) ^ 2 + 1, ⟨hp1, 10 * k + 4, rfl, by convert hp2 using 2⟩, by omega⟩
