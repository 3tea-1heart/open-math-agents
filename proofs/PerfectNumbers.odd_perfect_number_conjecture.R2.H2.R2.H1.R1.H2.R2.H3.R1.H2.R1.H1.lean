import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H3_R1_H2_R1

-- Proof PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H1.R1.H2.R2.H3.R1.H2.R1.H1:
-- Vacuous: D is odd, coprime to 3, and 4th-power-full (every prime r ∣ D satisfies r^4 ∣ D).
-- Since 7^4 = 2401 > 1850 ≥ D, the only possible prime factor of D is 5, so D = 5^k.
-- But 5^4 = 625 ≤ 925 < 1850 < 3125 = 5^5, contradiction.
-- Agent: Antigravity
-- Model: Gemini

private lemma eq_pow_five {D : ℕ} (hD : 0 < D) (h : ∀ r : ℕ, r.Prime → r ∣ D → r = 5) :
    ∃ k : ℕ, D = 5 ^ k := by
  induction D using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · have hp : n.minFac.Prime := Nat.minFac_prime h1
      have hpd : n.minFac ∣ n := Nat.minFac_dvd n
      have heq : n.minFac = 5 := h n.minFac hp hpd
      rw [heq] at hpd
      obtain ⟨m, rfl⟩ := hpd
      have hm_pos : 0 < m := by omega
      have hm_lt : m < 5 * m := by omega
      obtain ⟨k, rfl⟩ := ih m hm_lt hm_pos (fun r hr hrm => h r hr (dvd_mul_of_dvd_right hrm 5))
      exact ⟨k + 1, by ring⟩

private lemma no_D_in_band {D : ℕ} (hlo : 925 < D) (hhi : D ≤ 1850)
    (hodd : Odd D) (h3 : ¬ 3 ∣ D)
    (hpow : ∀ r : ℕ, r.Prime → r ∣ D → r ^ 4 ∣ D) : False := by
  have h5_only : ∀ r : ℕ, r.Prime → r ∣ D → r = 5 := by
    intro r hr hrd
    have hge2 : 2 ≤ r := hr.two_le
    have hne2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hrd)
    have hne3 : r ≠ 3 := by rintro rfl; exact h3 hrd
    have hne4 : r ≠ 4 := by rintro rfl; norm_num at hr
    have hne6 : r ≠ 6 := by rintro rfl; norm_num at hr
    by_contra hne5
    have hge7 : 7 ≤ r := by omega
    have hr4 : r ^ 4 ≤ D := Nat.le_of_dvd (by omega) (hpow r hr hrd)
    have h74 : 7 ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left hge7 4
    norm_num at h74
    omega
  obtain ⟨k, rfl⟩ := eq_pow_five (by omega) h5_only
  by_cases hk : k ≤ 4
  · have hle : 5 ^ k ≤ 5 ^ 4 := Nat.pow_le_pow_right (by norm_num) hk
    norm_num at hle
    omega
  · have hge : 5 ^ 5 ≤ 5 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hge
    omega

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro D hlo hhi hodd h3 hpow
  exact (no_D_in_band hlo hhi hodd h3 hpow).elim
