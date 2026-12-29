import OMAStatements.S_mse_3193902_c2

namespace OMA.P_mse_3193902_c2

/-- Digit sum with fuel, for kernel evaluation. -/
def ds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 10 + ds k (n / 10)

theorem ds_eq : ∀ k n : ℕ, n < 10 ^ k → ds k n = (Nat.digits 10 n).sum := by
  intro k
  induction k with
  | zero => intro n h; have : n = 0 := by simpa using h
            subst this; simp [ds]
  | succ k ih =>
    intro n h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := ih 0 (by positivity)
      simp [ds, this]
    · rw [Nat.digits_def' (by norm_num) hn, List.sum_cons, ds, ih]
      rw [pow_succ] at h
      omega

/-- Check all numbers `s, s+1, ..., s+n-1`. -/
def chk : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, s => (s ^ 105 % 9 != s % 9 || ds 380 (s ^ 105) != s) && chk n (s + 1)

theorem lt380 (a : ℕ) (h : a < 3400) : a ^ 105 < 10 ^ 380 :=
  lt_of_le_of_lt (Nat.pow_le_pow_left h.le 105) (by decide +kernel)

theorem chk_spec : ∀ n s a : ℕ, chk n s = true → s ≤ a → a < s + n → a < 3400 →
    (Nat.digits 10 (a ^ 105)).sum ≠ a := by
  intro n
  induction n with
  | zero => intro s a _ h1 h2 _; omega
  | succ n ih =>
    intro s a h h1 h2 h3
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · intro e
      rcases h.1 with h | h
      · apply h
        have := Nat.modEq_nine_digits_sum (s ^ 105)
        rw [e] at this
        exact this
      · exact h (by rw [ds_eq _ _ (lt380 s h3)]; exact e)
    · exact ih (s + 1) a h.2 h1 (by omega) h3

theorem c0 : chk 500 2 = true := by decide +kernel
theorem c1 : chk 500 502 = true := by decide +kernel
theorem c2 : chk 500 1002 = true := by decide +kernel
theorem c3 : chk 500 1502 = true := by decide +kernel
theorem c4 : chk 500 2002 = true := by decide +kernel
theorem c5 : chk 500 2502 = true := by decide +kernel
theorem c6 : chk 398 3002 = true := by decide +kernel

theorem big : ∀ a : ℕ, 3400 ≤ a → a ^ 945 < 10 ^ (a - 9) := by
  intro a h
  induction a, h using Nat.le_induction with
  | base => decide +kernel
  | succ a h ih =>
    have h1 : (a + 1) ^ 945 * 3400 ^ 945 ≤ a ^ 945 * 3401 ^ 945 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    have h2 : 3401 ^ 945 ≤ 10 * 3400 ^ 945 := by decide +kernel
    have h3 : (a + 1) ^ 945 ≤ a ^ 945 * 10 := by
      refine Nat.le_of_mul_le_mul_right (c := 3400 ^ 945) ?_ (by positivity)
      calc _ ≤ _ := h1
        _ ≤ a ^ 945 * (10 * 3400 ^ 945) := Nat.mul_le_mul_left _ h2
        _ = _ := by rw [mul_assoc]
    have e : a + 1 - 9 = (a - 9) + 1 := by omega
    rw [e, pow_succ 10 (a - 9)]
    exact lt_of_le_of_lt h3 (Nat.mul_lt_mul_of_pos_right ih (by norm_num))

theorem sum_le (n : ℕ) : (Nat.digits 10 n).sum ≤ 9 * (Nat.digits 10 n).length := by
  have := List.sum_le_card_nsmul (Nat.digits 10 n) 9
    (fun x hx => Nat.le_of_lt_succ (Nat.digits_lt_base (by norm_num) hx))
  simpa [mul_comm] using this

theorem no (a : ℕ) (ha : 1 < a) : (Nat.digits 10 (a ^ 105)).sum ≠ a := by
  intro e
  rcases lt_or_ge a 3400 with h | h
  · rcases lt_or_ge a 502 with h0 | h0
    · exact chk_spec _ _ a c0 (by omega) (by omega) h e
    rcases lt_or_ge a 1002 with h1 | h1
    · exact chk_spec _ _ a c1 (by omega) (by omega) h e
    rcases lt_or_ge a 1502 with h2 | h2
    · exact chk_spec _ _ a c2 (by omega) (by omega) h e
    rcases lt_or_ge a 2002 with h3 | h3
    · exact chk_spec _ _ a c3 (by omega) (by omega) h e
    rcases lt_or_ge a 2502 with h4 | h4
    · exact chk_spec _ _ a c4 (by omega) (by omega) h e
    rcases lt_or_ge a 3002 with h5 | h5
    · exact chk_spec _ _ a c5 (by omega) (by omega) h e
    rcases lt_or_ge a 3400 with h6 | h6
    · exact chk_spec _ _ a c6 (by omega) (by omega) h e
    omega
  · have h1 := sum_le (a ^ 105)
    have h0 : a ^ 105 ≠ 0 := by positivity
    have h2 := Nat.base_pow_length_digits_le' 8 (a ^ 105) h0
    rw [e] at h1
    set L := (Nat.digits 10 (a ^ 105)).length
    have h3 : 10 ^ (L - 1) ≤ a ^ 105 := by
      have : L = (L - 1) + 1 := by omega
      rw [this, pow_succ] at h2
      simp only [Nat.reduceAdd] at h2
      omega
    have h4 : (10 ^ (L - 1)) ^ 9 ≤ (a ^ 105) ^ 9 := Nat.pow_le_pow_left h3 9
    rw [← pow_mul, ← pow_mul] at h4
    have h5 : 10 ^ (a - 9) ≤ 10 ^ ((L - 1) * 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 := big a h
    simp only [Nat.reduceMul] at h4
    exact absurd (h5.trans h4) (not_le.mpr h6)

end OMA.P_mse_3193902_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3193902_c2.main) := by
  intro h
  obtain ⟨a, ha, e⟩ := h 105 (by norm_num)
  exact OMA.P_mse_3193902_c2.no a ha e
