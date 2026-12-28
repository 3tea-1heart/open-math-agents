import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Step Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2
-- Credit: @chrisneeley

private lemma zpow_ge_one {c : ℚ} (hc : 1 ≤ c) {n : ℤ} (hn : 0 ≤ n) : 1 ≤ c ^ n := by
  lift n to ℕ using hn
  rw [zpow_natCast]
  exact one_le_pow₀ hc

private lemma zpow_le_one {c : ℚ} (hc : 1 ≤ c) {n : ℤ} (hn : n ≤ 0) : c ^ n ≤ 1 := by
  have h1 : 1 ≤ c ^ (-n) := zpow_ge_one hc (by omega)
  rw [zpow_neg] at h1
  have hpos : 0 < c ^ n := zpow_pos (by linarith) n
  exact (one_le_inv₀ hpos).mp h1

private lemma zpow_ge_base {c : ℚ} (hc : 1 ≤ c) {n : ℤ} (hn : 1 ≤ n) : c ≤ c ^ n := by
  have h : c ^ (1 : ℤ) ≤ c ^ n := zpow_le_zpow_right₀ hc hn
  simpa using h

private lemma zpow_le_inv_base {c : ℚ} (hc : 1 ≤ c) {n : ℤ} (hn : n ≤ -1) : c ^ n ≤ c⁻¹ := by
  have h : c ^ n ≤ c ^ (-1 : ℤ) := zpow_le_zpow_right₀ hc hn
  simpa using h

theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro e x y hxlo hxhi hylo hyhi ⟨s, hs, d, p4, ⟨a, b, ha1, ha2, hb1, hb2, _, hd⟩, hno⟩
  have ha0 : a = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (4 : ℚ) ^ (a + 1) ≤ 1 := zpow_le_one (by norm_num) (by omega)
      nlinarith
    · have hge : (4 : ℚ) ≤ (4 : ℚ) ^ a := zpow_ge_base (by norm_num) (by omega)
      nlinarith
  have hb0 : b = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (3 : ℚ) ^ (b + 1) ≤ 1 := zpow_le_one (by norm_num) (by omega)
      nlinarith
    · have hge : (3 : ℚ) ≤ (3 : ℚ) ^ b := zpow_ge_base (by norm_num) (by omega)
      nlinarith
  subst ha0; subst hb0
  have hc3 : ¬ (2 * (4 : ℚ) ^ (0 : ℤ) * x ≤ 1 ∧ 2 * (3 : ℚ) ^ (0 : ℤ) * y ≤ 1) := by
    norm_num; intro _; linarith
  have hdrop : ¬ (e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * 1 ∧ 4 * 1 < (4 : ℚ) ^ i * x) ∧
      (∃ j : ℤ, 2 * (3 : ℚ) ^ j * y ≤ 1 ∧ 5 * 1 < 12 * (3 : ℚ) ^ j * y)) := by
    rintro ⟨_, _, j, hj1, hj2⟩
    by_cases hj : 0 ≤ j
    · have hge : (1 : ℚ) ≤ (3 : ℚ) ^ j := zpow_ge_one (by norm_num) hj
      nlinarith
    · have hle : (3 : ℚ) ^ j ≤ (3 : ℚ)⁻¹ := zpow_le_inv_base (by norm_num) (by omega)
      nlinarith
  have hd0 : d = 0 := by
    rw [if_neg hc3, if_neg hdrop] at hd
    omega
  subst hd0
  obtain ⟨_, _, _, _, ha_le, _, _⟩ := hs 1 0 (by omega) (by omega)
  obtain ⟨_, _, _, _, hb_le, _, _⟩ := hs 0 1 (by omega) (by omega)
  norm_num at ha_le hb_le
  have hlb : max (3 / 4 * (1 : ℚ))
      (max ((if (s (1, 0)).1 = (s (1, 0)).1 then (4 : ℚ) else 6) * (s (1, 0)).2)
           ((if (s (1, 0)).1 = (s (0, 1)).1 then (4 : ℚ) else 6) * (s (0, 1)).2)) ≤ 1 := by
    apply max_le (by norm_num)
    apply max_le
    · simp; linarith
    · split_ifs <;> linarith
  apply hno (s (1, 0)).1 1 hlb (le_refl 1)
  cases hq : (s (1, 0)).1
  · exact ⟨0, 0, by simp, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩
  · exact ⟨0, -1, by simp, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith, by norm_num; linarith⟩
