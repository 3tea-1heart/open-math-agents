import OMAReductions.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R2

-- Step HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1.R2.H2: hypothesis H2 of reduction HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1.R2
-- Credit: @benfavre

open Finset OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R2

private lemma sub_one_le_sq (n : ℕ) : n - 1 ≤ n ^ 2 := by
  calc n - 1 ≤ n := Nat.sub_le n 1
    _ ≤ n * n := Nat.le_mul_self n
    _ = n ^ 2 := (sq n).symm

theorem OMA.solution : OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R2.H2 := by
  intro m hm
  have hM_ge : 512 ≤ m ^ 3 := by
    have h1 : 8 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
    omega
  apply base_count _ (fun n => n ^ 2 - (n - 1)) (3 * m ^ 2)
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨hn_lo, hn_hi⟩, hpp, hnotp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨q, k, hq, hk_pos, hqk⟩ := hpp
    have hn_ge2 : 2 ≤ n := by omega
    have hk_ne1 : k ≠ 1 := by
      intro hk1
      rw [hk1, pow_one] at hqk
      exact hnotp (hqk ▸ hq)
    have hk_ne2 : k ≠ 2 := by
      intro hk2
      rw [hk2] at hqk
      have hlo : (n - 1) ^ 2 < n ^ 2 - (n - 1) := by
        have h1 : 1 ≤ n := by omega
        have h2 : n - 1 ≤ n ^ 2 := sub_one_le_sq n
        zify [h1, h2]
        nlinarith
      have hhi : n ^ 2 - (n - 1) < n ^ 2 := by omega
      rw [← hqk] at hlo hhi
      have hq_gt : n - 1 < q := by nlinarith
      have hq_lt : q < n := by nlinarith
      omega
    have hk_ge3 : 3 ≤ k := by omega
    have hq3_le : q ^ 3 ≤ n ^ 2 - (n - 1) := by
      rw [← hqk]
      exact Nat.pow_le_pow_right hq.pos hk_ge3
    have hlt_cube : n ^ 2 - (n - 1) < (3 * m ^ 2) ^ 3 := by
      have h1 : n ^ 2 - (n - 1) ≤ n ^ 2 := Nat.sub_le _ _
      have h2 : n ^ 2 < (3 * m ^ 3) ^ 2 := Nat.pow_lt_pow_left hn_hi (by omega)
      have h3 : (3 * m ^ 3) ^ 2 < (3 * m ^ 2) ^ 3 := by
        have hpos : 0 < m ^ 6 := Nat.pow_pos (by omega)
        have e1 : (3 * m ^ 3) ^ 2 = 9 * m ^ 6 := by ring
        have e2 : (3 * m ^ 2) ^ 3 = 27 * m ^ 6 := by ring
        omega
      omega
    have hq_lt : q < 3 * m ^ 2 := by
      by_contra hge
      push Not at hge
      have : (3 * m ^ 2) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hge 3
      omega
    exact ⟨q, hq, hq_lt, k, hqk⟩
  · intro x hx y hy hxy q a b hq hqa hqb
    rw [Finset.mem_filter, Finset.mem_Ico] at hx hy
    set M : ℕ := m ^ 3
    have hx_ge : 2 * M ≤ x := hx.1.1
    have hy_lt : y < 3 * M := hy.1.2
    have hx1 : 1 ≤ x := by omega
    have hy1 : 1 ≤ y := by omega
    have hx2 : x - 1 ≤ x ^ 2 := sub_one_le_sq x
    have hy2 : y - 1 ≤ y ^ 2 := sub_one_le_sq y
    have hodd : Odd (x ^ 2 - (x - 1)) := by
      rcases Nat.even_or_odd x with ⟨t, ht⟩ | ⟨t, ht⟩
      · have ht_le : t ≤ 2 * t ^ 2 := by
          calc t ≤ 2 * t := by omega
            _ ≤ 2 * (t * t) := Nat.mul_le_mul_left 2 (Nat.le_mul_self t)
            _ = 2 * t ^ 2 := by ring
        refine ⟨2 * t ^ 2 - t, ?_⟩
        zify [hx1, hx2, ht_le]
        rw [ht]
        push_cast
        ring
      · refine ⟨2 * t ^ 2 + t, ?_⟩
        zify [hx1, hx2]
        rw [ht]
        push_cast
        ring
    have hq_ne2 : q ≠ 2 := by
      intro hq2
      rw [hq2] at hqa
      rcases a with _ | a
      · simp at hqa
        have hgt1 : 1 < x ^ 2 - (x - 1) := by
          zify [hx1, hx2]
          nlinarith
        omega
      · have hev : Even (2 ^ (a + 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.succ_ne_zero a))
        rw [hqa] at hev
        exact (Nat.not_even_iff_odd.mpr hodd) hev
    have hq_ge3 : 3 ≤ q := by
      have := hq.two_le
      omega
    have hfx_lt_fy : x ^ 2 - (x - 1) < y ^ 2 - (y - 1) := by
      zify [hx1, hy1, hx2, hy2]
      nlinarith
    have ha_lt_b : a < b := by
      by_contra hle
      push Not at hle
      have : q ^ b ≤ q ^ a := Nat.pow_le_pow_right hq.pos hle
      omega
    have h3_mul : 3 * (x ^ 2 - (x - 1)) ≤ y ^ 2 - (y - 1) := by
      rw [← hqa, ← hqb]
      have hpow : q ^ (a + 1) ≤ q ^ b := Nat.pow_le_pow_right hq.pos ha_lt_b
      rw [pow_succ'] at hpow
      exact (Nat.mul_le_mul_right (q ^ a) hq_ge3).trans hpow
    have hfy_lt : y ^ 2 - (y - 1) < 3 * (x ^ 2 - (x - 1)) := by
      have hx_sq : (2 * M) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx_ge 2
      have hy_sq : y ^ 2 < (3 * M) ^ 2 := Nat.pow_lt_pow_left hy_lt (by omega)
      have hx_le : x < 3 * M := hx.1.2
      zify [hx1, hy1, hx2, hy2] at hx_sq hy_sq ⊢
      nlinarith
    omega
