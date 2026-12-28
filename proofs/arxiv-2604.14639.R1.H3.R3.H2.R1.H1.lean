import OMAReductions.R_arxiv_2604_14639_R1_H3_R3_H2_R1

-- Step arxiv-2604.14639.R1.H3.R3.H2.R1.H1: hypothesis H1 of reduction arxiv-2604.14639.R1.H3.R3.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ l a m : ℕ, 0 < l → 0 < a → 4 ≤ m → m ≤ 4 →
--   ∃ r : ℕ, 0 < r ∧ r < m ∧
--     (∀ s : ℕ, 0 < s → s < m → s ≠ r → x m l a s < x m l a r) ∧
--     (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧
--     r ≤ (a * m + a + 2) / (2 * a + 1) + 1

section
open OMA.S_arxiv_2604_14639

-- With p = 2^l, q = 3^l, A = a^l: x_3 < x_2 always, and x_1 ≠ x_2.
private lemma key (p q A : ℝ) (hp : 2 ≤ p) (hpq : p < q) (hA : 0 < A)
    (hf : p * q * A * (1 + A) ≠ (1 + p ^ 2 * A) * (p - 1 + A)) :
    (1 + p ^ 2 * A + p * q * A ^ 2 + p ^ 2 * A ^ 3) / (1 + q * A + q * A ^ 2 + A ^ 3) <
        (1 + p ^ 2 * A + p * q * A ^ 2) / (1 + p * A + A ^ 2) ∧
      (1 + p ^ 2 * A) / (1 + A) ≠ (1 + p ^ 2 * A + p * q * A ^ 2) / (1 + p * A + A ^ 2) := by
  obtain ⟨e, he, rfl⟩ : ∃ e ≥ (0:ℝ), p = 2 + e := ⟨p - 2, by linarith, by ring⟩
  obtain ⟨d, hd, rfl⟩ : ∃ d > (0:ℝ), q = 2 + e + d := ⟨q - 2 - e, by linarith, by ring⟩
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
    ring_nf
    positivity
  · rw [Ne, div_eq_div_iff (by positivity) (by positivity)]
    exact fun h => hf (mul_left_cancel₀ hA.ne' (by linear_combination -h))

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R1.H1 := by
  intro l a m hl ha hm4 hm4'
  obtain rfl : m = 4 := by omega
  have hl0 : l ≠ 0 := by omega
  have h : x 4 l a 3 < x 4 l a 2 ∧ x 4 l a 1 ≠ x 4 l a 2 := by
    unfold x
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose, mul_pow, pow_right_comm (a : ℝ) _ l]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (6 : ℝ) = 2 * 3 by norm_num, pow_right_comm (2 : ℝ) 2,
      mul_pow]
    have hp : (2 : ℝ) ≤ 2 ^ l := le_self_pow₀ one_le_two hl0
    refine key _ _ _ hp (pow_lt_pow_left₀ (by norm_num) zero_le_two hl0) (by positivity) ?_
    rcases eq_or_lt_of_le (show 1 ≤ a by omega) with rfl | ha2
    · have h2 : 2 * 3 ^ l ≠ 1 + (2 ^ l) ^ 2 := by
        have : 2 ∣ (2 ^ l) ^ 2 := dvd_pow (dvd_pow_self 2 hl0) two_ne_zero
        omega
      rw [Nat.cast_one, one_pow]
      intro e
      apply h2
      have : (2 : ℝ) * 3 ^ l = 1 + (2 ^ l) ^ 2 :=
        mul_left_cancel₀ (show (2 : ℝ) ^ l ≠ 0 by positivity) (by linear_combination e)
      exact_mod_cast this
    · have hA := pow_le_pow_left₀ zero_le_two (show (2 : ℝ) ≤ a by exact_mod_cast ha2) l
      have h3 : ∀ n, 2 * 2 ^ n ≤ 3 ^ n + 1 := fun n => by
        induction n <;> simp [pow_succ] at *; omega
      have hq : (2 : ℝ) * 2 ^ l ≤ 3 ^ l + 1 := by exact_mod_cast h3 l
      apply ne_of_gt
      calc _ < (2 ^ l) ^ 2 * (1 + (a : ℝ) ^ l) * (2 ^ l - 1 + (a : ℝ) ^ l) := by
            apply mul_lt_mul_of_pos_right <;> nlinarith
        _ = 2 ^ l * (1 + (a : ℝ) ^ l) * (2 ^ l * (2 ^ l - 1 + (a : ℝ) ^ l)) := by ring
        _ ≤ 2 ^ l * (1 + (a : ℝ) ^ l) * (3 ^ l * (a : ℝ) ^ l) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ (a : ℝ) ^ l by positivity),
              mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 2 ^ l - 1 by linarith)]
        _ = _ := by ring
  have hc : (a * 4 + a + 2) / (2 * a + 1) = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rcases h.2.lt_or_gt with h12 | h12
  · exact ⟨2, by omega, by omega, fun s _ _ _ => by
      interval_cases s <;> first | contradiction | linarith [h.1], by omega, by omega⟩
  · exact ⟨1, by omega, by omega, fun s _ _ _ => by
      interval_cases s <;> first | contradiction | linarith [h.1], by omega, by omega⟩
end
