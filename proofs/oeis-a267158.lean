import OMAStatements.S_oeis_a267158
open OMA.S_oeis_a267158 PowerSeries Finset

def V (s : ℕ) (j : ℤ) : Bool := if 0 ≤ j ∧ j < 13 then ([1, 8188, 11, 8174, 119, 8122, 475, 7934, 1799, 6906, 6939].getD s 0).testBit j.toNat else s % 2 = 1

def N (t : ℕ) := if t < 7 then t else 7 + (t + 1) % 4

lemma st (t : ℕ) : ∀ i j : ℤ, i + j = t → state 107 t i = V (N t) j := by
  induction t with
  | zero =>
    intro i j h
    by_cases k : 0 ≤ j ∧ j < 13
    · obtain ⟨k, l⟩ := k
      obtain rfl : i = -j := by omega
      interval_cases j <;> rfl
    · simp [state, V, N, k]
      omega
  | succ t g =>
    intro i j h
    rw [show N (t + 1) = if N t = 10 then 7 else N t + 1 by unfold N; split_ifs <;> omega]
    have l : N t < 11 := by unfold N; split_ifs <;> omega
    simp only [state, step]
    rw [g _ j (by omega), g _ (j - 1) (by omega), g _ (j - 2) (by omega)]
    generalize N t = s at *
    by_cases k : 0 ≤ j ∧ j < 15
    · obtain ⟨k, m⟩ := k
      interval_cases s <;> interval_cases j <;> rfl
    · unfold V
      repeat rw [if_neg (by omega)]
      interval_cases s <;> rfl

lemma e (n : ℕ) : a n = ∑ j ∈ range (2 * n + 1), (V (N n) j).toNat := by
  unfold a onCount
  exact sum_congr rfl fun j _ => by rw [st n _ j (by omega)]

lemma r (n : ℕ) (h : 7 ≤ n) : a (n + 4) = a n + 8 * (n % 2) := by
  rw [e, e, show N (n + 4) = N n by unfold N; split_ifs <;> omega, show 2 * (n + 4) + 1 = 2 * n + 1 + 8 by ring, sum_range_add]
  congr 1
  rw [sum_congr rfl fun x _ => by rw [V, if_neg (by omega)]]
  have : N n % 2 = n % 2 := by unfold N; split_ifs <;> omega
  rcases Nat.mod_two_eq_zero_or_one n with k | k <;> simp [this, k]

theorem OMA.solution : type_of% @OMA.S_oeis_a267158.main := by
  have q n (h : 12 < n) : (a n : ℤ) = a (n - 2) + a (n - 4) - a (n - 6) := by
    have := r (n-4) (by omega)
    have := r (n-6) (by omega)
    grind
  refine ⟨q, ?_⟩
  unfold A
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp), show ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2) : ℚ⟦X⟧) = 1 - X ^ 2 - X ^ 4 + X ^ 6 by ring]
  ext n
  simp [-map_ofNat, mul_add, mul_sub, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_one, show (2 : ℚ⟦X⟧) = C 2 from rfl, show (4 : ℚ⟦X⟧) = C 4 from rfl]
  by_cases h : n < 13
  · have v : ∀ n < 13, a n = [1, 1, 3, 5, 6, 8, 7, 13, 6, 15, 8, 21, 6].getD n 0 := fun n h => by rw [e]; interval_cases n <;> decide
    interval_cases n <;> norm_num [v]
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [Nat.add_comm 13 m]
    have := congrArg (Int.cast (R := ℚ)) (q (m + 13) (by omega))
    simp at this ⊢
    linarith
