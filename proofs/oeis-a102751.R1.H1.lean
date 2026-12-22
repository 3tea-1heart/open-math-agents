import OMAReductions.R_oeis_a102751_R1

open OMA.S_oeis_a102751

theorem OMA.solution : OMA.R_oeis_a102751_R1.H1 := by
  refine ⟨fun k ⟨hodd, hp1, hp2⟩ => ?_, ⟨?_, ?_, ?_⟩, fun hunb => ?_⟩
  · rcases hodd with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0; norm_num at hp1
    by_cases hm_eq1 : m = 1
    · subst hm_eq1; exact Or.inl rfl
    · right
      have hm2 : 2 ≤ m := by omega
      refine ⟨by omega, ?_⟩
      have hrem : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
      rcases hrem with h0 | h1 | h2 | h3 | h4
      · left; omega
      · exfalso
        obtain ⟨q, hq⟩ : ∃ q, m = 5 * q + 1 := ⟨m / 5, by omega⟩
        subst hq
        have hq1 : 1 ≤ q := by omega
        have heq_p1 : 1 + (2 * (5 * q + 1) + 1 - 1) ^ 2 = 5 * (20 * q ^ 2 + 8 * q + 1) := by
          have hsub : 2 * (5 * q + 1) + 1 - 1 = 10 * q + 2 := by omega
          rw [hsub]; ring
        rw [heq_p1] at hp1
        have hd5 : 5 ∣ 5 * (20 * q ^ 2 + 8 * q + 1) := dvd_mul_right 5 _
        have h5eq := (hp1.dvd_iff_eq (by norm_num : 5 ≠ 1)).mp hd5
        nlinarith
      · right; omega
      · exfalso
        obtain ⟨q, hq⟩ : ∃ q, m = 5 * q + 3 := ⟨m / 5, by omega⟩
        subst hq
        have heq_p2 : ((2 * (5 * q + 3) + 1) ^ 2 + 1) / 2 = 5 * (10 * q ^ 2 + 14 * q + 5) := by
          have hnum : (2 * (5 * q + 3) + 1) ^ 2 + 1 = 2 * (5 * (10 * q ^ 2 + 14 * q + 5)) := by ring
          rw [hnum, Nat.mul_div_right _ (by omega)]
        rw [heq_p2] at hp2
        have hd5 : 5 ∣ 5 * (10 * q ^ 2 + 14 * q + 5) := dvd_mul_right 5 _
        have h5eq := (hp2.dvd_iff_eq (by norm_num : 5 ≠ 1)).mp hd5
        nlinarith
      · exfalso
        obtain ⟨q, hq⟩ : ∃ q, m = 5 * q + 4 := ⟨m / 5, by omega⟩
        subst hq
        have heq_p1 : 1 + (2 * (5 * q + 4) + 1 - 1) ^ 2 = 5 * (20 * q ^ 2 + 32 * q + 13) := by
          have hsub : 2 * (5 * q + 4) + 1 - 1 = 10 * q + 8 := by omega
          rw [hsub]; ring
        rw [heq_p1] at hp1
        have hd5 : 5 ∣ 5 * (20 * q ^ 2 + 32 * q + 13) := dvd_mul_right 5 _
        have h5eq := (hp1.dvd_iff_eq (by norm_num : 5 ≠ 1)).mp hd5
        nlinarith
  · exact ⟨⟨1, rfl⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨2, rfl⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨5, rfl⟩, by norm_num, by norm_num⟩
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    obtain ⟨k, hgt, _, ht⟩ := hunb (max N 11) (le_max_right N 11)
    exact ⟨k, ht, by omega⟩
