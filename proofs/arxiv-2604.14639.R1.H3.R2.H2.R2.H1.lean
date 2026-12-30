import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2

-- Step arxiv-2604.14639.R1.H3.R2.H2.R2.H1: hypothesis H1 of reduction arxiv-2604.14639.R1.H3.R2.H2.R2
-- Credit: @Cameron-Lyons
-- H1 := ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m → m ≤ 4 →
--   ∃ r : ℕ, (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧
--     r ≤ (a * m + a + 2) / (2 * a + 1) + 1 ∧
--     ∀ s : ℕ, (a * m + a + 2) / (2 * a + 1) ≤ s + 1 →
--       s ≤ (a * m + a + 2) / (2 * a + 1) + 1 →
--       s ≠ r → x m l a s < x m l a r

section
open OMA.S_arxiv_2604_14639 OMA.R_arxiv_2604_14639_R1_H3_R2

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2.H1 := by
  intro l a m hl ha hm2 hm4
  have h01 : x m l a 0 < x m l a 1 := ascent l a m 0 hl ha (by nlinarith)
  have h0 : x m l a 0 = 1 := by simp [x]
  have hm : x m l a m = 1 := div_self (tail_D_pos _ (Nat.cast_pos.2 ha) l m).ne'
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (Nat.le_self_pow hl.ne' 2)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Nat.pow_lt_pow_left (show 2 < 3 by norm_num) hl.ne')
  have hs : (2 : ℝ) ^ l = 2 + u := mod_cast hu
  have ht : (3 : ℝ) ^ l = 2 ^ l + d + 1 := mod_cast hd
  obtain ⟨h21, h32⟩ : x 3 l a 2 < x 3 l a 1 ∧ x 4 l a 3 < x 4 l a 2 := by
    norm_num [x, Finset.sum_range_succ, Nat.choose, mul_pow, pow_right_comm _ _ l]
    rw [show (4 : ℝ) = 2 * 2 by norm_num, show (6 : ℝ) = 2 * 3 by norm_num]
    simp only [mul_pow, ht, hs]
    constructor <;> rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos] <;> ring_nf <;> positivity
  suffices ∃ r, (r = 1 ∨ r = 2) ∧ ∀ s ≤ m, s ≠ r → x m l a s < x m l a r by
    obtain ⟨r, _, h⟩ := this
    rw [Nat.div_eq_of_lt_le (k := (m + 1) / 2) (by interval_cases m <;> omega) (by interval_cases m <;> omega)]
    exact ⟨r, by omega, by omega, fun s _ _ => h s (by omega)⟩
  interval_cases m
  iterate 2
    refine ⟨1, by norm_num, fun s _ _ => ?_⟩
    interval_cases s <;> first | contradiction | linarith
  have h : x 4 l a 1 ≠ x 4 l a 2 := by
    obtain rfl | h := Nat.eq_or_lt_of_le ha
    · norm_num [x, Finset.sum_range_succ, Nat.choose]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      intro h
      norm_cast at h
      rw [show 6 = 2 * 3 from rfl, mul_pow] at h
      have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos l)
        (show 2 ^ l * (1 + 4 ^ l) = 2 ^ l * (2 * 3 ^ l) by linarith)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      simp only [pow_succ] at this
      omega
    · exact (ascent l a 4 1 hl ha (by omega)).ne
  obtain h | h := h.lt_or_gt
  on_goal 1 => refine ⟨2, by norm_num, fun s _ _ => ?_⟩
  on_goal 2 => refine ⟨1, by norm_num, fun s _ _ => ?_⟩
  all_goals interval_cases s <;> first | contradiction | linarith

end
