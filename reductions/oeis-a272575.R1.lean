import OMAStatements.S_oeis_a272575

-- Reduction oeis-a272575.R1 of A272575: Perfect powers that are the sum of two Fibonacci numbers.
-- Credit: @djinyus
-- H1: Luca and Patel (arXiv:1706.10294), same parity. H2: Bugeaud, Mignotte and Siksek, one
-- Fibonacci number. H3: the open case, opposite parity with both indices positive.
-- Proved here: the whole range i, j <= 36 (703 pairs) and the ten listed values.

namespace OMA.R_oeis_a272575_R1

open OMA.S_oeis_a272575

def H1 : Prop := ∀ i j a b : ℕ, i % 2 = j % 2 → 2 ≤ b → 0 < Nat.fib i + Nat.fib j →
    a ^ b = Nat.fib i + Nat.fib j → i ≤ 36 ∧ j ≤ 36

def H2 : Prop := ∀ i a b : ℕ, 2 ≤ b → 0 < Nat.fib i → a ^ b = Nat.fib i → i ≤ 12

def H3 : Prop := ∀ i j a b : ℕ, i % 2 ≠ j % 2 → 1 ≤ i → 1 ≤ j → 2 ≤ b →
    a ^ b = Nat.fib i + Nat.fib j → i ≤ 36 ∧ j ≤ 36

theorem nb (p c x m : ℕ) (hp : p ≠ 0) (h1 : c ^ p < m) (h2 : m < (c + 1) ^ p) : x ^ p ≠ m := by
  intro h
  rw [← h] at h1 h2
  have h3 := (Nat.pow_lt_pow_iff_left hp).1 h1
  have h4 := (Nat.pow_lt_pow_iff_left hp).1 h2
  omega

theorem key (m c2 c3 c5 c7 c11 c13 c17 c19 c23 : ℕ)
    (h : 2 ≤ m ∧ m < 2 ^ 25 ∧ (c2 ^ 2 < m ∧ m < (c2 + 1) ^ 2) ∧ (c3 ^ 3 < m ∧ m < (c3 + 1) ^ 3) ∧
      (c5 ^ 5 < m ∧ m < (c5 + 1) ^ 5) ∧ (c7 ^ 7 < m ∧ m < (c7 + 1) ^ 7) ∧
      (c11 ^ 11 < m ∧ m < (c11 + 1) ^ 11) ∧ (c13 ^ 13 < m ∧ m < (c13 + 1) ^ 13) ∧
      (c17 ^ 17 < m ∧ m < (c17 + 1) ^ 17) ∧ (c19 ^ 19 < m ∧ m < (c19 + 1) ^ 19) ∧
      (c23 ^ 23 < m ∧ m < (c23 + 1) ^ 23)) :
    ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = m := by
  obtain ⟨hm, hlt, h2, h3, h5, h7, h11, h13, h17, h19, h23⟩ := h
  rintro ⟨a, b, hb, hab⟩
  have ha : 2 ≤ a := by
    by_contra hc
    have h1 : a ^ b ≤ 1 ^ b := Nat.pow_le_pow_left (by omega) b
    rw [one_pow] at h1
    omega
  have hb25 : b < 25 := by
    have h1 : 2 ^ b ≤ a ^ b := Nat.pow_le_pow_left ha b
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
  interval_cases b
  · exact nb 2 c2 a m (by norm_num) h2.1 h2.2 hab
  · exact nb 3 c3 a m (by norm_num) h3.1 h3.2 hab
  · exact nb 2 c2 (a ^ 2) m (by norm_num) h2.1 h2.2 (by rw [← pow_mul]; exact hab)
  · exact nb 5 c5 a m (by norm_num) h5.1 h5.2 hab
  · exact nb 2 c2 (a ^ 3) m (by norm_num) h2.1 h2.2 (by rw [← pow_mul]; exact hab)
  · exact nb 7 c7 a m (by norm_num) h7.1 h7.2 hab
  · exact nb 2 c2 (a ^ 4) m (by norm_num) h2.1 h2.2 (by rw [← pow_mul]; exact hab)
  · exact nb 3 c3 (a ^ 3) m (by norm_num) h3.1 h3.2 (by rw [← pow_mul]; exact hab)
  · exact nb 2 c2 (a ^ 5) m (by norm_num) h2.1 h2.2 (by rw [← pow_mul]; exact hab)
  · exact nb 11 c11 a m (by norm_num) h11.1 h11.2 hab
  · exact nb 2 c2 (a ^ 6) m (by norm_num) h2.1 h2.2 (by rw [← pow_mul]; exact hab)
  · exact nb 13 c13 a m (by norm_num) h13.1 h13.2 hab
  · exact nb 2 c2 (a ^ 7) m (by norm_num) h2.1 h2.2 (by rw [← pow_mul]; exact hab)
  · exact nb 3 c3 (a ^ 5) m (by norm_num) h3.1 h3.2 (by rw [← pow_mul]; exact hab)
  · exact nb 2 c2 (a ^ 8) m (by norm_num) h2.1 h2.2 (by rw [← pow_mul]; exact hab)
  · exact nb 17 c17 a m (by norm_num) h17.1 h17.2 hab
  · exact nb 2 c2 (a ^ 9) m (by norm_num) h2.1 h2.2 (by rw [← pow_mul]; exact hab)
  · exact nb 19 c19 a m (by norm_num) h19.1 h19.2 hab
  · exact nb 2 c2 (a ^ 10) m (by norm_num) h2.1 h2.2 (by rw [← pow_mul]; exact hab)
  · exact nb 3 c3 (a ^ 7) m (by norm_num) h3.1 h3.2 (by rw [← pow_mul]; exact hab)
  · exact nb 2 c2 (a ^ 11) m (by norm_num) h2.1 h2.2 (by rw [← pow_mul]; exact hab)
  · exact nb 23 c23 a m (by norm_num) h23.1 h23.2 hab
  · exact nb 2 c2 (a ^ 12) m (by norm_num) h2.1 h2.2 (by rw [← pow_mul]; exact hab)

theorem v0 : Nat.fib 0 = 0 := by norm_num
theorem v1 : Nat.fib 1 = 1 := by norm_num
theorem v2 : Nat.fib 2 = 1 := by norm_num
theorem v3 : Nat.fib 3 = 2 := by norm_num
theorem v4 : Nat.fib 4 = 3 := by norm_num
theorem v5 : Nat.fib 5 = 5 := by norm_num
theorem v6 : Nat.fib 6 = 8 := by norm_num
theorem v7 : Nat.fib 7 = 13 := by norm_num
theorem v8 : Nat.fib 8 = 21 := by norm_num
theorem v9 : Nat.fib 9 = 34 := by norm_num
theorem v10 : Nat.fib 10 = 55 := by norm_num
theorem v11 : Nat.fib 11 = 89 := by norm_num
theorem v12 : Nat.fib 12 = 144 := by norm_num
theorem v13 : Nat.fib 13 = 233 := by norm_num
theorem v14 : Nat.fib 14 = 377 := by norm_num
theorem v15 : Nat.fib 15 = 610 := by norm_num
theorem v16 : Nat.fib 16 = 987 := by norm_num
theorem v17 : Nat.fib 17 = 1597 := by norm_num
theorem v18 : Nat.fib 18 = 2584 := by norm_num
theorem v19 : Nat.fib 19 = 4181 := by norm_num
theorem v20 : Nat.fib 20 = 6765 := by norm_num
theorem v21 : Nat.fib 21 = 10946 := by norm_num
theorem v22 : Nat.fib 22 = 17711 := by norm_num
theorem v23 : Nat.fib 23 = 28657 := by norm_num
theorem v24 : Nat.fib 24 = 46368 := by norm_num
theorem v25 : Nat.fib 25 = 75025 := by norm_num
theorem v26 : Nat.fib 26 = 121393 := by norm_num
theorem v27 : Nat.fib 27 = 196418 := by norm_num
theorem v28 : Nat.fib 28 = 317811 := by norm_num
theorem v29 : Nat.fib 29 = 514229 := by norm_num
theorem v30 : Nat.fib 30 = 832040 := by norm_num
theorem v31 : Nat.fib 31 = 1346269 := by norm_num
theorem v32 : Nat.fib 32 = 2178309 := by norm_num
theorem v33 : Nat.fib 33 = 3524578 := by norm_num
theorem v34 : Nat.fib 34 = 5702887 := by norm_num
theorem v35 : Nat.fib 35 = 9227465 := by norm_num
theorem v36 : Nat.fib 36 = 14930352 := by norm_num

theorem n0_3 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 3 := by
  rw [v0, v3]
  exact key _ 1 1 1 1 1 1 1 1 1 (by norm_num)
theorem n0_4 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 4 := by
  rw [v0, v4]
  exact key _ 1 1 1 1 1 1 1 1 1 (by norm_num)
theorem n0_5 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 5 := by
  rw [v0, v5]
  exact key _ 2 1 1 1 1 1 1 1 1 (by norm_num)
theorem n0_7 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 7 := by
  rw [v0, v7]
  exact key _ 3 2 1 1 1 1 1 1 1 (by norm_num)
theorem n0_8 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 8 := by
  rw [v0, v8]
  exact key _ 4 2 1 1 1 1 1 1 1 (by norm_num)
theorem n0_9 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 9 := by
  rw [v0, v9]
  exact key _ 5 3 2 1 1 1 1 1 1 (by norm_num)
theorem n0_10 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 10 := by
  rw [v0, v10]
  exact key _ 7 3 2 1 1 1 1 1 1 (by norm_num)
theorem n0_11 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 11 := by
  rw [v0, v11]
  exact key _ 9 4 2 1 1 1 1 1 1 (by norm_num)
theorem n0_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 13 := by
  rw [v0, v13]
  exact key _ 15 6 2 2 1 1 1 1 1 (by norm_num)
theorem n0_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 14 := by
  rw [v0, v14]
  exact key _ 19 7 3 2 1 1 1 1 1 (by norm_num)
theorem n0_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 15 := by
  rw [v0, v15]
  exact key _ 24 8 3 2 1 1 1 1 1 (by norm_num)
theorem n0_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 16 := by
  rw [v0, v16]
  exact key _ 31 9 3 2 1 1 1 1 1 (by norm_num)
theorem n0_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 17 := by
  rw [v0, v17]
  exact key _ 39 11 4 2 1 1 1 1 1 (by norm_num)
theorem n0_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 18 := by
  rw [v0, v18]
  exact key _ 50 13 4 3 2 1 1 1 1 (by norm_num)
theorem n0_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 19 := by
  rw [v0, v19]
  exact key _ 64 16 5 3 2 1 1 1 1 (by norm_num)
theorem n0_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 20 := by
  rw [v0, v20]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n0_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 21 := by
  rw [v0, v21]
  exact key _ 104 22 6 3 2 2 1 1 1 (by norm_num)
theorem n0_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 22 := by
  rw [v0, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n0_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 23 := by
  rw [v0, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n0_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 24 := by
  rw [v0, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n0_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 25 := by
  rw [v0, v25]
  exact key _ 273 42 9 4 2 2 1 1 1 (by norm_num)
theorem n0_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 26 := by
  rw [v0, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n0_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 27 := by
  rw [v0, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n0_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 28 := by
  rw [v0, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n0_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 29 := by
  rw [v0, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n0_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 30 := by
  rw [v0, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n0_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 31 := by
  rw [v0, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n0_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 32 := by
  rw [v0, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n0_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 33 := by
  rw [v0, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n0_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 34 := by
  rw [v0, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n0_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 35 := by
  rw [v0, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n0_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 0 + Nat.fib 36 := by
  rw [v0, v36]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n1_1 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 1 := by
  rw [v1]
  exact key _ 1 1 1 1 1 1 1 1 1 (by norm_num)
theorem n1_2 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 2 := by
  rw [v1, v2]
  exact key _ 1 1 1 1 1 1 1 1 1 (by norm_num)
theorem n1_3 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 3 := by
  rw [v1, v3]
  exact key _ 1 1 1 1 1 1 1 1 1 (by norm_num)
theorem n1_5 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 5 := by
  rw [v1, v5]
  exact key _ 2 1 1 1 1 1 1 1 1 (by norm_num)
theorem n1_7 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 7 := by
  rw [v1, v7]
  exact key _ 3 2 1 1 1 1 1 1 1 (by norm_num)
theorem n1_8 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 8 := by
  rw [v1, v8]
  exact key _ 4 2 1 1 1 1 1 1 1 (by norm_num)
theorem n1_9 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 9 := by
  rw [v1, v9]
  exact key _ 5 3 2 1 1 1 1 1 1 (by norm_num)
theorem n1_10 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 10 := by
  rw [v1, v10]
  exact key _ 7 3 2 1 1 1 1 1 1 (by norm_num)
theorem n1_11 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 11 := by
  rw [v1, v11]
  exact key _ 9 4 2 1 1 1 1 1 1 (by norm_num)
theorem n1_12 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 12 := by
  rw [v1, v12]
  exact key _ 12 5 2 2 1 1 1 1 1 (by norm_num)
theorem n1_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 13 := by
  rw [v1, v13]
  exact key _ 15 6 2 2 1 1 1 1 1 (by norm_num)
theorem n1_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 14 := by
  rw [v1, v14]
  exact key _ 19 7 3 2 1 1 1 1 1 (by norm_num)
theorem n1_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 15 := by
  rw [v1, v15]
  exact key _ 24 8 3 2 1 1 1 1 1 (by norm_num)
theorem n1_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 16 := by
  rw [v1, v16]
  exact key _ 31 9 3 2 1 1 1 1 1 (by norm_num)
theorem n1_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 17 := by
  rw [v1, v17]
  exact key _ 39 11 4 2 1 1 1 1 1 (by norm_num)
theorem n1_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 18 := by
  rw [v1, v18]
  exact key _ 50 13 4 3 2 1 1 1 1 (by norm_num)
theorem n1_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 19 := by
  rw [v1, v19]
  exact key _ 64 16 5 3 2 1 1 1 1 (by norm_num)
theorem n1_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 20 := by
  rw [v1, v20]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n1_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 21 := by
  rw [v1, v21]
  exact key _ 104 22 6 3 2 2 1 1 1 (by norm_num)
theorem n1_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 22 := by
  rw [v1, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n1_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 23 := by
  rw [v1, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n1_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 24 := by
  rw [v1, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n1_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 25 := by
  rw [v1, v25]
  exact key _ 273 42 9 4 2 2 1 1 1 (by norm_num)
theorem n1_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 26 := by
  rw [v1, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n1_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 27 := by
  rw [v1, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n1_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 28 := by
  rw [v1, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n1_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 29 := by
  rw [v1, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n1_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 30 := by
  rw [v1, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n1_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 31 := by
  rw [v1, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n1_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 32 := by
  rw [v1, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n1_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 33 := by
  rw [v1, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n1_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 34 := by
  rw [v1, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n1_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 35 := by
  rw [v1, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n1_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 1 + Nat.fib 36 := by
  rw [v1, v36]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n2_2 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 2 := by
  rw [v2]
  exact key _ 1 1 1 1 1 1 1 1 1 (by norm_num)
theorem n2_3 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 3 := by
  rw [v2, v3]
  exact key _ 1 1 1 1 1 1 1 1 1 (by norm_num)
theorem n2_5 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 5 := by
  rw [v2, v5]
  exact key _ 2 1 1 1 1 1 1 1 1 (by norm_num)
theorem n2_7 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 7 := by
  rw [v2, v7]
  exact key _ 3 2 1 1 1 1 1 1 1 (by norm_num)
theorem n2_8 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 8 := by
  rw [v2, v8]
  exact key _ 4 2 1 1 1 1 1 1 1 (by norm_num)
theorem n2_9 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 9 := by
  rw [v2, v9]
  exact key _ 5 3 2 1 1 1 1 1 1 (by norm_num)
theorem n2_10 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 10 := by
  rw [v2, v10]
  exact key _ 7 3 2 1 1 1 1 1 1 (by norm_num)
theorem n2_11 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 11 := by
  rw [v2, v11]
  exact key _ 9 4 2 1 1 1 1 1 1 (by norm_num)
theorem n2_12 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 12 := by
  rw [v2, v12]
  exact key _ 12 5 2 2 1 1 1 1 1 (by norm_num)
theorem n2_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 13 := by
  rw [v2, v13]
  exact key _ 15 6 2 2 1 1 1 1 1 (by norm_num)
theorem n2_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 14 := by
  rw [v2, v14]
  exact key _ 19 7 3 2 1 1 1 1 1 (by norm_num)
theorem n2_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 15 := by
  rw [v2, v15]
  exact key _ 24 8 3 2 1 1 1 1 1 (by norm_num)
theorem n2_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 16 := by
  rw [v2, v16]
  exact key _ 31 9 3 2 1 1 1 1 1 (by norm_num)
theorem n2_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 17 := by
  rw [v2, v17]
  exact key _ 39 11 4 2 1 1 1 1 1 (by norm_num)
theorem n2_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 18 := by
  rw [v2, v18]
  exact key _ 50 13 4 3 2 1 1 1 1 (by norm_num)
theorem n2_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 19 := by
  rw [v2, v19]
  exact key _ 64 16 5 3 2 1 1 1 1 (by norm_num)
theorem n2_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 20 := by
  rw [v2, v20]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n2_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 21 := by
  rw [v2, v21]
  exact key _ 104 22 6 3 2 2 1 1 1 (by norm_num)
theorem n2_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 22 := by
  rw [v2, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n2_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 23 := by
  rw [v2, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n2_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 24 := by
  rw [v2, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n2_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 25 := by
  rw [v2, v25]
  exact key _ 273 42 9 4 2 2 1 1 1 (by norm_num)
theorem n2_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 26 := by
  rw [v2, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n2_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 27 := by
  rw [v2, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n2_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 28 := by
  rw [v2, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n2_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 29 := by
  rw [v2, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n2_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 30 := by
  rw [v2, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n2_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 31 := by
  rw [v2, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n2_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 32 := by
  rw [v2, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n2_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 33 := by
  rw [v2, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n2_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 34 := by
  rw [v2, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n2_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 35 := by
  rw [v2, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n2_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 2 + Nat.fib 36 := by
  rw [v2, v36]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n3_4 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 4 := by
  rw [v3, v4]
  exact key _ 2 1 1 1 1 1 1 1 1 (by norm_num)
theorem n3_5 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 5 := by
  rw [v3, v5]
  exact key _ 2 1 1 1 1 1 1 1 1 (by norm_num)
theorem n3_6 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 6 := by
  rw [v3, v6]
  exact key _ 3 2 1 1 1 1 1 1 1 (by norm_num)
theorem n3_7 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 7 := by
  rw [v3, v7]
  exact key _ 3 2 1 1 1 1 1 1 1 (by norm_num)
theorem n3_8 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 8 := by
  rw [v3, v8]
  exact key _ 4 2 1 1 1 1 1 1 1 (by norm_num)
theorem n3_10 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 10 := by
  rw [v3, v10]
  exact key _ 7 3 2 1 1 1 1 1 1 (by norm_num)
theorem n3_11 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 11 := by
  rw [v3, v11]
  exact key _ 9 4 2 1 1 1 1 1 1 (by norm_num)
theorem n3_12 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 12 := by
  rw [v3, v12]
  exact key _ 12 5 2 2 1 1 1 1 1 (by norm_num)
theorem n3_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 13 := by
  rw [v3, v13]
  exact key _ 15 6 2 2 1 1 1 1 1 (by norm_num)
theorem n3_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 14 := by
  rw [v3, v14]
  exact key _ 19 7 3 2 1 1 1 1 1 (by norm_num)
theorem n3_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 15 := by
  rw [v3, v15]
  exact key _ 24 8 3 2 1 1 1 1 1 (by norm_num)
theorem n3_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 16 := by
  rw [v3, v16]
  exact key _ 31 9 3 2 1 1 1 1 1 (by norm_num)
theorem n3_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 17 := by
  rw [v3, v17]
  exact key _ 39 11 4 2 1 1 1 1 1 (by norm_num)
theorem n3_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 18 := by
  rw [v3, v18]
  exact key _ 50 13 4 3 2 1 1 1 1 (by norm_num)
theorem n3_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 19 := by
  rw [v3, v19]
  exact key _ 64 16 5 3 2 1 1 1 1 (by norm_num)
theorem n3_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 20 := by
  rw [v3, v20]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n3_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 21 := by
  rw [v3, v21]
  exact key _ 104 22 6 3 2 2 1 1 1 (by norm_num)
theorem n3_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 22 := by
  rw [v3, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n3_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 23 := by
  rw [v3, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n3_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 24 := by
  rw [v3, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n3_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 25 := by
  rw [v3, v25]
  exact key _ 273 42 9 4 2 2 1 1 1 (by norm_num)
theorem n3_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 26 := by
  rw [v3, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n3_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 27 := by
  rw [v3, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n3_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 28 := by
  rw [v3, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n3_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 29 := by
  rw [v3, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n3_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 30 := by
  rw [v3, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n3_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 31 := by
  rw [v3, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n3_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 32 := by
  rw [v3, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n3_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 33 := by
  rw [v3, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n3_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 34 := by
  rw [v3, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n3_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 35 := by
  rw [v3, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n3_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 3 + Nat.fib 36 := by
  rw [v3, v36]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n4_4 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 4 := by
  rw [v4]
  exact key _ 2 1 1 1 1 1 1 1 1 (by norm_num)
theorem n4_6 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 6 := by
  rw [v4, v6]
  exact key _ 3 2 1 1 1 1 1 1 1 (by norm_num)
theorem n4_8 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 8 := by
  rw [v4, v8]
  exact key _ 4 2 1 1 1 1 1 1 1 (by norm_num)
theorem n4_9 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 9 := by
  rw [v4, v9]
  exact key _ 6 3 2 1 1 1 1 1 1 (by norm_num)
theorem n4_10 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 10 := by
  rw [v4, v10]
  exact key _ 7 3 2 1 1 1 1 1 1 (by norm_num)
theorem n4_11 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 11 := by
  rw [v4, v11]
  exact key _ 9 4 2 1 1 1 1 1 1 (by norm_num)
theorem n4_12 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 12 := by
  rw [v4, v12]
  exact key _ 12 5 2 2 1 1 1 1 1 (by norm_num)
theorem n4_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 13 := by
  rw [v4, v13]
  exact key _ 15 6 2 2 1 1 1 1 1 (by norm_num)
theorem n4_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 14 := by
  rw [v4, v14]
  exact key _ 19 7 3 2 1 1 1 1 1 (by norm_num)
theorem n4_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 15 := by
  rw [v4, v15]
  exact key _ 24 8 3 2 1 1 1 1 1 (by norm_num)
theorem n4_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 16 := by
  rw [v4, v16]
  exact key _ 31 9 3 2 1 1 1 1 1 (by norm_num)
theorem n4_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 18 := by
  rw [v4, v18]
  exact key _ 50 13 4 3 2 1 1 1 1 (by norm_num)
theorem n4_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 19 := by
  rw [v4, v19]
  exact key _ 64 16 5 3 2 1 1 1 1 (by norm_num)
theorem n4_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 20 := by
  rw [v4, v20]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n4_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 21 := by
  rw [v4, v21]
  exact key _ 104 22 6 3 2 2 1 1 1 (by norm_num)
theorem n4_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 22 := by
  rw [v4, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n4_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 23 := by
  rw [v4, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n4_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 24 := by
  rw [v4, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n4_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 25 := by
  rw [v4, v25]
  exact key _ 273 42 9 4 2 2 1 1 1 (by norm_num)
theorem n4_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 26 := by
  rw [v4, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n4_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 27 := by
  rw [v4, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n4_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 28 := by
  rw [v4, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n4_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 29 := by
  rw [v4, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n4_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 30 := by
  rw [v4, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n4_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 31 := by
  rw [v4, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n4_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 32 := by
  rw [v4, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n4_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 33 := by
  rw [v4, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n4_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 34 := by
  rw [v4, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n4_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 35 := by
  rw [v4, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n4_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 4 + Nat.fib 36 := by
  rw [v4, v36]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n5_5 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 5 := by
  rw [v5]
  exact key _ 3 2 1 1 1 1 1 1 1 (by norm_num)
theorem n5_6 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 6 := by
  rw [v5, v6]
  exact key _ 3 2 1 1 1 1 1 1 1 (by norm_num)
theorem n5_7 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 7 := by
  rw [v5, v7]
  exact key _ 4 2 1 1 1 1 1 1 1 (by norm_num)
theorem n5_8 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 8 := by
  rw [v5, v8]
  exact key _ 5 2 1 1 1 1 1 1 1 (by norm_num)
theorem n5_9 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 9 := by
  rw [v5, v9]
  exact key _ 6 3 2 1 1 1 1 1 1 (by norm_num)
theorem n5_10 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 10 := by
  rw [v5, v10]
  exact key _ 7 3 2 1 1 1 1 1 1 (by norm_num)
theorem n5_11 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 11 := by
  rw [v5, v11]
  exact key _ 9 4 2 1 1 1 1 1 1 (by norm_num)
theorem n5_12 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 12 := by
  rw [v5, v12]
  exact key _ 12 5 2 2 1 1 1 1 1 (by norm_num)
theorem n5_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 13 := by
  rw [v5, v13]
  exact key _ 15 6 2 2 1 1 1 1 1 (by norm_num)
theorem n5_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 14 := by
  rw [v5, v14]
  exact key _ 19 7 3 2 1 1 1 1 1 (by norm_num)
theorem n5_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 15 := by
  rw [v5, v15]
  exact key _ 24 8 3 2 1 1 1 1 1 (by norm_num)
theorem n5_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 16 := by
  rw [v5, v16]
  exact key _ 31 9 3 2 1 1 1 1 1 (by norm_num)
theorem n5_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 17 := by
  rw [v5, v17]
  exact key _ 40 11 4 2 1 1 1 1 1 (by norm_num)
theorem n5_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 18 := by
  rw [v5, v18]
  exact key _ 50 13 4 3 2 1 1 1 1 (by norm_num)
theorem n5_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 19 := by
  rw [v5, v19]
  exact key _ 64 16 5 3 2 1 1 1 1 (by norm_num)
theorem n5_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 20 := by
  rw [v5, v20]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n5_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 21 := by
  rw [v5, v21]
  exact key _ 104 22 6 3 2 2 1 1 1 (by norm_num)
theorem n5_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 22 := by
  rw [v5, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n5_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 23 := by
  rw [v5, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n5_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 24 := by
  rw [v5, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n5_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 25 := by
  rw [v5, v25]
  exact key _ 273 42 9 4 2 2 1 1 1 (by norm_num)
theorem n5_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 26 := by
  rw [v5, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n5_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 27 := by
  rw [v5, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n5_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 28 := by
  rw [v5, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n5_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 29 := by
  rw [v5, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n5_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 30 := by
  rw [v5, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n5_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 31 := by
  rw [v5, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n5_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 32 := by
  rw [v5, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n5_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 33 := by
  rw [v5, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n5_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 34 := by
  rw [v5, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n5_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 35 := by
  rw [v5, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n5_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 5 + Nat.fib 36 := by
  rw [v5, v36]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n6_7 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 7 := by
  rw [v6, v7]
  exact key _ 4 2 1 1 1 1 1 1 1 (by norm_num)
theorem n6_8 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 8 := by
  rw [v6, v8]
  exact key _ 5 3 1 1 1 1 1 1 1 (by norm_num)
theorem n6_9 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 9 := by
  rw [v6, v9]
  exact key _ 6 3 2 1 1 1 1 1 1 (by norm_num)
theorem n6_10 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 10 := by
  rw [v6, v10]
  exact key _ 7 3 2 1 1 1 1 1 1 (by norm_num)
theorem n6_11 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 11 := by
  rw [v6, v11]
  exact key _ 9 4 2 1 1 1 1 1 1 (by norm_num)
theorem n6_12 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 12 := by
  rw [v6, v12]
  exact key _ 12 5 2 2 1 1 1 1 1 (by norm_num)
theorem n6_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 13 := by
  rw [v6, v13]
  exact key _ 15 6 2 2 1 1 1 1 1 (by norm_num)
theorem n6_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 14 := by
  rw [v6, v14]
  exact key _ 19 7 3 2 1 1 1 1 1 (by norm_num)
theorem n6_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 15 := by
  rw [v6, v15]
  exact key _ 24 8 3 2 1 1 1 1 1 (by norm_num)
theorem n6_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 16 := by
  rw [v6, v16]
  exact key _ 31 9 3 2 1 1 1 1 1 (by norm_num)
theorem n6_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 17 := by
  rw [v6, v17]
  exact key _ 40 11 4 2 1 1 1 1 1 (by norm_num)
theorem n6_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 18 := by
  rw [v6, v18]
  exact key _ 50 13 4 3 2 1 1 1 1 (by norm_num)
theorem n6_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 19 := by
  rw [v6, v19]
  exact key _ 64 16 5 3 2 1 1 1 1 (by norm_num)
theorem n6_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 20 := by
  rw [v6, v20]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n6_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 21 := by
  rw [v6, v21]
  exact key _ 104 22 6 3 2 2 1 1 1 (by norm_num)
theorem n6_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 22 := by
  rw [v6, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n6_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 23 := by
  rw [v6, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n6_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 24 := by
  rw [v6, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n6_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 25 := by
  rw [v6, v25]
  exact key _ 273 42 9 4 2 2 1 1 1 (by norm_num)
theorem n6_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 26 := by
  rw [v6, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n6_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 27 := by
  rw [v6, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n6_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 28 := by
  rw [v6, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n6_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 29 := by
  rw [v6, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n6_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 30 := by
  rw [v6, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n6_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 31 := by
  rw [v6, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n6_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 32 := by
  rw [v6, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n6_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 33 := by
  rw [v6, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n6_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 34 := by
  rw [v6, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n6_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 35 := by
  rw [v6, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n6_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 6 + Nat.fib 36 := by
  rw [v6, v36]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n7_7 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 7 := by
  rw [v7]
  exact key _ 5 2 1 1 1 1 1 1 1 (by norm_num)
theorem n7_8 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 8 := by
  rw [v7, v8]
  exact key _ 5 3 2 1 1 1 1 1 1 (by norm_num)
theorem n7_9 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 9 := by
  rw [v7, v9]
  exact key _ 6 3 2 1 1 1 1 1 1 (by norm_num)
theorem n7_10 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 10 := by
  rw [v7, v10]
  exact key _ 8 4 2 1 1 1 1 1 1 (by norm_num)
theorem n7_11 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 11 := by
  rw [v7, v11]
  exact key _ 10 4 2 1 1 1 1 1 1 (by norm_num)
theorem n7_12 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 12 := by
  rw [v7, v12]
  exact key _ 12 5 2 2 1 1 1 1 1 (by norm_num)
theorem n7_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 13 := by
  rw [v7, v13]
  exact key _ 15 6 3 2 1 1 1 1 1 (by norm_num)
theorem n7_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 14 := by
  rw [v7, v14]
  exact key _ 19 7 3 2 1 1 1 1 1 (by norm_num)
theorem n7_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 15 := by
  rw [v7, v15]
  exact key _ 24 8 3 2 1 1 1 1 1 (by norm_num)
theorem n7_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 17 := by
  rw [v7, v17]
  exact key _ 40 11 4 2 1 1 1 1 1 (by norm_num)
theorem n7_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 18 := by
  rw [v7, v18]
  exact key _ 50 13 4 3 2 1 1 1 1 (by norm_num)
theorem n7_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 19 := by
  rw [v7, v19]
  exact key _ 64 16 5 3 2 1 1 1 1 (by norm_num)
theorem n7_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 20 := by
  rw [v7, v20]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n7_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 21 := by
  rw [v7, v21]
  exact key _ 104 22 6 3 2 2 1 1 1 (by norm_num)
theorem n7_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 22 := by
  rw [v7, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n7_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 23 := by
  rw [v7, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n7_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 24 := by
  rw [v7, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n7_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 25 := by
  rw [v7, v25]
  exact key _ 273 42 9 4 2 2 1 1 1 (by norm_num)
theorem n7_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 26 := by
  rw [v7, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n7_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 27 := by
  rw [v7, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n7_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 28 := by
  rw [v7, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n7_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 29 := by
  rw [v7, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n7_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 30 := by
  rw [v7, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n7_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 31 := by
  rw [v7, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n7_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 32 := by
  rw [v7, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n7_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 33 := by
  rw [v7, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n7_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 34 := by
  rw [v7, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n7_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 35 := by
  rw [v7, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n7_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 7 + Nat.fib 36 := by
  rw [v7, v36]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n8_8 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 8 := by
  rw [v8]
  exact key _ 6 3 2 1 1 1 1 1 1 (by norm_num)
theorem n8_9 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 9 := by
  rw [v8, v9]
  exact key _ 7 3 2 1 1 1 1 1 1 (by norm_num)
theorem n8_10 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 10 := by
  rw [v8, v10]
  exact key _ 8 4 2 1 1 1 1 1 1 (by norm_num)
theorem n8_11 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 11 := by
  rw [v8, v11]
  exact key _ 10 4 2 1 1 1 1 1 1 (by norm_num)
theorem n8_12 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 12 := by
  rw [v8, v12]
  exact key _ 12 5 2 2 1 1 1 1 1 (by norm_num)
theorem n8_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 13 := by
  rw [v8, v13]
  exact key _ 15 6 3 2 1 1 1 1 1 (by norm_num)
theorem n8_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 14 := by
  rw [v8, v14]
  exact key _ 19 7 3 2 1 1 1 1 1 (by norm_num)
theorem n8_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 15 := by
  rw [v8, v15]
  exact key _ 25 8 3 2 1 1 1 1 1 (by norm_num)
theorem n8_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 16 := by
  rw [v8, v16]
  exact key _ 31 10 3 2 1 1 1 1 1 (by norm_num)
theorem n8_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 17 := by
  rw [v8, v17]
  exact key _ 40 11 4 2 1 1 1 1 1 (by norm_num)
theorem n8_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 18 := by
  rw [v8, v18]
  exact key _ 51 13 4 3 2 1 1 1 1 (by norm_num)
theorem n8_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 19 := by
  rw [v8, v19]
  exact key _ 64 16 5 3 2 1 1 1 1 (by norm_num)
theorem n8_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 20 := by
  rw [v8, v20]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n8_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 21 := by
  rw [v8, v21]
  exact key _ 104 22 6 3 2 2 1 1 1 (by norm_num)
theorem n8_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 22 := by
  rw [v8, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n8_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 23 := by
  rw [v8, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n8_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 24 := by
  rw [v8, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n8_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 25 := by
  rw [v8, v25]
  exact key _ 273 42 9 4 2 2 1 1 1 (by norm_num)
theorem n8_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 26 := by
  rw [v8, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n8_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 27 := by
  rw [v8, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n8_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 28 := by
  rw [v8, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n8_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 29 := by
  rw [v8, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n8_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 30 := by
  rw [v8, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n8_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 31 := by
  rw [v8, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n8_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 32 := by
  rw [v8, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n8_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 33 := by
  rw [v8, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n8_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 34 := by
  rw [v8, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n8_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 35 := by
  rw [v8, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n8_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 8 + Nat.fib 36 := by
  rw [v8, v36]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n9_9 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 9 := by
  rw [v9]
  exact key _ 8 4 2 1 1 1 1 1 1 (by norm_num)
theorem n9_10 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 10 := by
  rw [v9, v10]
  exact key _ 9 4 2 1 1 1 1 1 1 (by norm_num)
theorem n9_11 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 11 := by
  rw [v9, v11]
  exact key _ 11 4 2 1 1 1 1 1 1 (by norm_num)
theorem n9_12 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 12 := by
  rw [v9, v12]
  exact key _ 13 5 2 2 1 1 1 1 1 (by norm_num)
theorem n9_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 13 := by
  rw [v9, v13]
  exact key _ 16 6 3 2 1 1 1 1 1 (by norm_num)
theorem n9_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 14 := by
  rw [v9, v14]
  exact key _ 20 7 3 2 1 1 1 1 1 (by norm_num)
theorem n9_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 15 := by
  rw [v9, v15]
  exact key _ 25 8 3 2 1 1 1 1 1 (by norm_num)
theorem n9_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 16 := by
  rw [v9, v16]
  exact key _ 31 10 3 2 1 1 1 1 1 (by norm_num)
theorem n9_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 17 := by
  rw [v9, v17]
  exact key _ 40 11 4 2 1 1 1 1 1 (by norm_num)
theorem n9_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 18 := by
  rw [v9, v18]
  exact key _ 51 13 4 3 2 1 1 1 1 (by norm_num)
theorem n9_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 19 := by
  rw [v9, v19]
  exact key _ 64 16 5 3 2 1 1 1 1 (by norm_num)
theorem n9_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 20 := by
  rw [v9, v20]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n9_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 21 := by
  rw [v9, v21]
  exact key _ 104 22 6 3 2 2 1 1 1 (by norm_num)
theorem n9_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 22 := by
  rw [v9, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n9_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 23 := by
  rw [v9, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n9_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 24 := by
  rw [v9, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n9_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 25 := by
  rw [v9, v25]
  exact key _ 273 42 9 4 2 2 1 1 1 (by norm_num)
theorem n9_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 26 := by
  rw [v9, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n9_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 27 := by
  rw [v9, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n9_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 28 := by
  rw [v9, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n9_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 29 := by
  rw [v9, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n9_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 30 := by
  rw [v9, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n9_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 31 := by
  rw [v9, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n9_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 32 := by
  rw [v9, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n9_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 33 := by
  rw [v9, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n9_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 34 := by
  rw [v9, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n9_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 35 := by
  rw [v9, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n9_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 9 + Nat.fib 36 := by
  rw [v9, v36]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n10_10 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 10 := by
  rw [v10]
  exact key _ 10 4 2 1 1 1 1 1 1 (by norm_num)
theorem n10_12 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 12 := by
  rw [v10, v12]
  exact key _ 14 5 2 2 1 1 1 1 1 (by norm_num)
theorem n10_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 13 := by
  rw [v10, v13]
  exact key _ 16 6 3 2 1 1 1 1 1 (by norm_num)
theorem n10_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 14 := by
  rw [v10, v14]
  exact key _ 20 7 3 2 1 1 1 1 1 (by norm_num)
theorem n10_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 15 := by
  rw [v10, v15]
  exact key _ 25 8 3 2 1 1 1 1 1 (by norm_num)
theorem n10_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 16 := by
  rw [v10, v16]
  exact key _ 32 10 4 2 1 1 1 1 1 (by norm_num)
theorem n10_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 17 := by
  rw [v10, v17]
  exact key _ 40 11 4 2 1 1 1 1 1 (by norm_num)
theorem n10_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 18 := by
  rw [v10, v18]
  exact key _ 51 13 4 3 2 1 1 1 1 (by norm_num)
theorem n10_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 19 := by
  rw [v10, v19]
  exact key _ 65 16 5 3 2 1 1 1 1 (by norm_num)
theorem n10_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 20 := by
  rw [v10, v20]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n10_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 21 := by
  rw [v10, v21]
  exact key _ 104 22 6 3 2 2 1 1 1 (by norm_num)
theorem n10_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 22 := by
  rw [v10, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n10_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 23 := by
  rw [v10, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n10_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 24 := by
  rw [v10, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n10_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 25 := by
  rw [v10, v25]
  exact key _ 274 42 9 4 2 2 1 1 1 (by norm_num)
theorem n10_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 26 := by
  rw [v10, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n10_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 27 := by
  rw [v10, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n10_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 28 := by
  rw [v10, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n10_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 29 := by
  rw [v10, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n10_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 30 := by
  rw [v10, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n10_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 31 := by
  rw [v10, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n10_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 32 := by
  rw [v10, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n10_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 33 := by
  rw [v10, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n10_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 34 := by
  rw [v10, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n10_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 35 := by
  rw [v10, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n10_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 10 + Nat.fib 36 := by
  rw [v10, v36]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n11_11 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 11 := by
  rw [v11]
  exact key _ 13 5 2 2 1 1 1 1 1 (by norm_num)
theorem n11_12 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 12 := by
  rw [v11, v12]
  exact key _ 15 6 2 2 1 1 1 1 1 (by norm_num)
theorem n11_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 13 := by
  rw [v11, v13]
  exact key _ 17 6 3 2 1 1 1 1 1 (by norm_num)
theorem n11_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 14 := by
  rw [v11, v14]
  exact key _ 21 7 3 2 1 1 1 1 1 (by norm_num)
theorem n11_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 15 := by
  rw [v11, v15]
  exact key _ 26 8 3 2 1 1 1 1 1 (by norm_num)
theorem n11_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 16 := by
  rw [v11, v16]
  exact key _ 32 10 4 2 1 1 1 1 1 (by norm_num)
theorem n11_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 17 := by
  rw [v11, v17]
  exact key _ 41 11 4 2 1 1 1 1 1 (by norm_num)
theorem n11_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 18 := by
  rw [v11, v18]
  exact key _ 51 13 4 3 2 1 1 1 1 (by norm_num)
theorem n11_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 19 := by
  rw [v11, v19]
  exact key _ 65 16 5 3 2 1 1 1 1 (by norm_num)
theorem n11_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 20 := by
  rw [v11, v20]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n11_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 21 := by
  rw [v11, v21]
  exact key _ 105 22 6 3 2 2 1 1 1 (by norm_num)
theorem n11_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 22 := by
  rw [v11, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n11_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 23 := by
  rw [v11, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n11_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 24 := by
  rw [v11, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n11_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 25 := by
  rw [v11, v25]
  exact key _ 274 42 9 4 2 2 1 1 1 (by norm_num)
theorem n11_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 26 := by
  rw [v11, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n11_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 27 := by
  rw [v11, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n11_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 28 := by
  rw [v11, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n11_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 29 := by
  rw [v11, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n11_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 30 := by
  rw [v11, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n11_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 31 := by
  rw [v11, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n11_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 32 := by
  rw [v11, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n11_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 33 := by
  rw [v11, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n11_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 34 := by
  rw [v11, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n11_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 35 := by
  rw [v11, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n11_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 11 + Nat.fib 36 := by
  rw [v11, v36]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n12_12 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 12 := by
  rw [v12]
  exact key _ 16 6 3 2 1 1 1 1 1 (by norm_num)
theorem n12_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 13 := by
  rw [v12, v13]
  exact key _ 19 7 3 2 1 1 1 1 1 (by norm_num)
theorem n12_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 14 := by
  rw [v12, v14]
  exact key _ 22 8 3 2 1 1 1 1 1 (by norm_num)
theorem n12_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 15 := by
  rw [v12, v15]
  exact key _ 27 9 3 2 1 1 1 1 1 (by norm_num)
theorem n12_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 16 := by
  rw [v12, v16]
  exact key _ 33 10 4 2 1 1 1 1 1 (by norm_num)
theorem n12_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 17 := by
  rw [v12, v17]
  exact key _ 41 12 4 2 1 1 1 1 1 (by norm_num)
theorem n12_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 18 := by
  rw [v12, v18]
  exact key _ 52 13 4 3 2 1 1 1 1 (by norm_num)
theorem n12_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 19 := by
  rw [v12, v19]
  exact key _ 65 16 5 3 2 1 1 1 1 (by norm_num)
theorem n12_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 20 := by
  rw [v12, v20]
  exact key _ 83 19 5 3 2 1 1 1 1 (by norm_num)
theorem n12_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 21 := by
  rw [v12, v21]
  exact key _ 105 22 6 3 2 2 1 1 1 (by norm_num)
theorem n12_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 22 := by
  rw [v12, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n12_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 23 := by
  rw [v12, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n12_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 24 := by
  rw [v12, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n12_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 25 := by
  rw [v12, v25]
  exact key _ 274 42 9 4 2 2 1 1 1 (by norm_num)
theorem n12_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 26 := by
  rw [v12, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n12_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 27 := by
  rw [v12, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n12_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 28 := by
  rw [v12, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n12_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 29 := by
  rw [v12, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n12_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 30 := by
  rw [v12, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n12_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 31 := by
  rw [v12, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n12_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 32 := by
  rw [v12, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n12_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 33 := by
  rw [v12, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n12_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 34 := by
  rw [v12, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n12_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 12 + Nat.fib 35 := by
  rw [v12, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n13_13 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 13 := by
  rw [v13]
  exact key _ 21 7 3 2 1 1 1 1 1 (by norm_num)
theorem n13_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 14 := by
  rw [v13, v14]
  exact key _ 24 8 3 2 1 1 1 1 1 (by norm_num)
theorem n13_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 15 := by
  rw [v13, v15]
  exact key _ 29 9 3 2 1 1 1 1 1 (by norm_num)
theorem n13_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 16 := by
  rw [v13, v16]
  exact key _ 34 10 4 2 1 1 1 1 1 (by norm_num)
theorem n13_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 17 := by
  rw [v13, v17]
  exact key _ 42 12 4 2 1 1 1 1 1 (by norm_num)
theorem n13_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 18 := by
  rw [v13, v18]
  exact key _ 53 14 4 3 2 1 1 1 1 (by norm_num)
theorem n13_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 19 := by
  rw [v13, v19]
  exact key _ 66 16 5 3 2 1 1 1 1 (by norm_num)
theorem n13_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 20 := by
  rw [v13, v20]
  exact key _ 83 19 5 3 2 1 1 1 1 (by norm_num)
theorem n13_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 21 := by
  rw [v13, v21]
  exact key _ 105 22 6 3 2 2 1 1 1 (by norm_num)
theorem n13_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 22 := by
  rw [v13, v22]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n13_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 23 := by
  rw [v13, v23]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n13_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 24 := by
  rw [v13, v24]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n13_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 25 := by
  rw [v13, v25]
  exact key _ 274 42 9 4 2 2 1 1 1 (by norm_num)
theorem n13_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 26 := by
  rw [v13, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n13_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 27 := by
  rw [v13, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n13_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 28 := by
  rw [v13, v28]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n13_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 29 := by
  rw [v13, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n13_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 30 := by
  rw [v13, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n13_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 31 := by
  rw [v13, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n13_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 32 := by
  rw [v13, v32]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n13_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 33 := by
  rw [v13, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n13_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 34 := by
  rw [v13, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n13_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 35 := by
  rw [v13, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n13_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 13 + Nat.fib 36 := by
  rw [v13, v36]
  exact key _ 3864 246 27 10 4 3 2 2 2 (by norm_num)
theorem n14_14 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 14 := by
  rw [v14]
  exact key _ 27 9 3 2 1 1 1 1 1 (by norm_num)
theorem n14_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 15 := by
  rw [v14, v15]
  exact key _ 31 9 3 2 1 1 1 1 1 (by norm_num)
theorem n14_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 16 := by
  rw [v14, v16]
  exact key _ 36 11 4 2 1 1 1 1 1 (by norm_num)
theorem n14_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 17 := by
  rw [v14, v17]
  exact key _ 44 12 4 2 1 1 1 1 1 (by norm_num)
theorem n14_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 18 := by
  rw [v14, v18]
  exact key _ 54 14 4 3 2 1 1 1 1 (by norm_num)
theorem n14_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 19 := by
  rw [v14, v19]
  exact key _ 67 16 5 3 2 1 1 1 1 (by norm_num)
theorem n14_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 20 := by
  rw [v14, v20]
  exact key _ 84 19 5 3 2 1 1 1 1 (by norm_num)
theorem n14_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 21 := by
  rw [v14, v21]
  exact key _ 106 22 6 3 2 2 1 1 1 (by norm_num)
theorem n14_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 22 := by
  rw [v14, v22]
  exact key _ 134 26 7 4 2 2 1 1 1 (by norm_num)
theorem n14_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 23 := by
  rw [v14, v23]
  exact key _ 170 30 7 4 2 2 1 1 1 (by norm_num)
theorem n14_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 24 := by
  rw [v14, v24]
  exact key _ 216 36 8 4 2 2 1 1 1 (by norm_num)
theorem n14_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 25 := by
  rw [v14, v25]
  exact key _ 274 42 9 4 2 2 1 1 1 (by norm_num)
theorem n14_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 26 := by
  rw [v14, v26]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n14_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 27 := by
  rw [v14, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n14_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 28 := by
  rw [v14, v28]
  exact key _ 564 68 12 6 3 2 2 1 1 (by norm_num)
theorem n14_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 29 := by
  rw [v14, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n14_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 30 := by
  rw [v14, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n14_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 31 := by
  rw [v14, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n14_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 32 := by
  rw [v14, v32]
  exact key _ 1476 129 18 8 3 3 2 2 1 (by norm_num)
theorem n14_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 33 := by
  rw [v14, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n14_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 34 := by
  rw [v14, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n14_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 35 := by
  rw [v14, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n14_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 14 + Nat.fib 36 := by
  rw [v14, v36]
  exact key _ 3864 246 27 10 4 3 2 2 2 (by norm_num)
theorem n15_15 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 15 := by
  rw [v15]
  exact key _ 34 10 4 2 1 1 1 1 1 (by norm_num)
theorem n15_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 16 := by
  rw [v15, v16]
  exact key _ 39 11 4 2 1 1 1 1 1 (by norm_num)
theorem n15_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 17 := by
  rw [v15, v17]
  exact key _ 46 13 4 3 2 1 1 1 1 (by norm_num)
theorem n15_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 18 := by
  rw [v15, v18]
  exact key _ 56 14 5 3 2 1 1 1 1 (by norm_num)
theorem n15_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 19 := by
  rw [v15, v19]
  exact key _ 69 16 5 3 2 1 1 1 1 (by norm_num)
theorem n15_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 20 := by
  rw [v15, v20]
  exact key _ 85 19 5 3 2 1 1 1 1 (by norm_num)
theorem n15_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 21 := by
  rw [v15, v21]
  exact key _ 107 22 6 3 2 2 1 1 1 (by norm_num)
theorem n15_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 22 := by
  rw [v15, v22]
  exact key _ 135 26 7 4 2 2 1 1 1 (by norm_num)
theorem n15_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 23 := by
  rw [v15, v23]
  exact key _ 171 30 7 4 2 2 1 1 1 (by norm_num)
theorem n15_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 24 := by
  rw [v15, v24]
  exact key _ 216 36 8 4 2 2 1 1 1 (by norm_num)
theorem n15_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 25 := by
  rw [v15, v25]
  exact key _ 275 42 9 4 2 2 1 1 1 (by norm_num)
theorem n15_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 26 := by
  rw [v15, v26]
  exact key _ 349 49 10 5 2 2 1 1 1 (by norm_num)
theorem n15_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 27 := by
  rw [v15, v27]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n15_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 28 := by
  rw [v15, v28]
  exact key _ 564 68 12 6 3 2 2 1 1 (by norm_num)
theorem n15_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 29 := by
  rw [v15, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n15_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 30 := by
  rw [v15, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n15_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 31 := by
  rw [v15, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n15_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 32 := by
  rw [v15, v32]
  exact key _ 1476 129 18 8 3 3 2 2 1 (by norm_num)
theorem n15_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 33 := by
  rw [v15, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n15_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 34 := by
  rw [v15, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n15_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 35 := by
  rw [v15, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n15_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 15 + Nat.fib 36 := by
  rw [v15, v36]
  exact key _ 3864 246 27 10 4 3 2 2 2 (by norm_num)
theorem n16_16 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 16 := by
  rw [v16]
  exact key _ 44 12 4 2 1 1 1 1 1 (by norm_num)
theorem n16_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 17 := by
  rw [v16, v17]
  exact key _ 50 13 4 3 2 1 1 1 1 (by norm_num)
theorem n16_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 18 := by
  rw [v16, v18]
  exact key _ 59 15 5 3 2 1 1 1 1 (by norm_num)
theorem n16_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 19 := by
  rw [v16, v19]
  exact key _ 71 17 5 3 2 1 1 1 1 (by norm_num)
theorem n16_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 20 := by
  rw [v16, v20]
  exact key _ 88 19 5 3 2 1 1 1 1 (by norm_num)
theorem n16_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 21 := by
  rw [v16, v21]
  exact key _ 109 22 6 3 2 2 1 1 1 (by norm_num)
theorem n16_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 22 := by
  rw [v16, v22]
  exact key _ 136 26 7 4 2 2 1 1 1 (by norm_num)
theorem n16_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 23 := by
  rw [v16, v23]
  exact key _ 172 30 7 4 2 2 1 1 1 (by norm_num)
theorem n16_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 24 := by
  rw [v16, v24]
  exact key _ 217 36 8 4 2 2 1 1 1 (by norm_num)
theorem n16_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 25 := by
  rw [v16, v25]
  exact key _ 275 42 9 4 2 2 1 1 1 (by norm_num)
theorem n16_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 26 := by
  rw [v16, v26]
  exact key _ 349 49 10 5 2 2 1 1 1 (by norm_num)
theorem n16_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 27 := by
  rw [v16, v27]
  exact key _ 444 58 11 5 3 2 2 1 1 (by norm_num)
theorem n16_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 28 := by
  rw [v16, v28]
  exact key _ 564 68 12 6 3 2 2 1 1 (by norm_num)
theorem n16_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 29 := by
  rw [v16, v29]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n16_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 30 := by
  rw [v16, v30]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n16_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 31 := by
  rw [v16, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n16_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 32 := by
  rw [v16, v32]
  exact key _ 1476 129 18 8 3 3 2 2 1 (by norm_num)
theorem n16_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 33 := by
  rw [v16, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n16_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 34 := by
  rw [v16, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n16_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 35 := by
  rw [v16, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n16_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 16 + Nat.fib 36 := by
  rw [v16, v36]
  exact key _ 3864 246 27 10 4 3 2 2 2 (by norm_num)
theorem n17_17 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 17 := by
  rw [v17]
  exact key _ 56 14 5 3 2 1 1 1 1 (by norm_num)
theorem n17_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 18 := by
  rw [v17, v18]
  exact key _ 64 16 5 3 2 1 1 1 1 (by norm_num)
theorem n17_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 19 := by
  rw [v17, v19]
  exact key _ 76 17 5 3 2 1 1 1 1 (by norm_num)
theorem n17_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 20 := by
  rw [v17, v20]
  exact key _ 91 20 6 3 2 2 1 1 1 (by norm_num)
theorem n17_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 21 := by
  rw [v17, v21]
  exact key _ 111 23 6 3 2 2 1 1 1 (by norm_num)
theorem n17_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 22 := by
  rw [v17, v22]
  exact key _ 138 26 7 4 2 2 1 1 1 (by norm_num)
theorem n17_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 23 := by
  rw [v17, v23]
  exact key _ 173 31 7 4 2 2 1 1 1 (by norm_num)
theorem n17_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 24 := by
  rw [v17, v24]
  exact key _ 219 36 8 4 2 2 1 1 1 (by norm_num)
theorem n17_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 25 := by
  rw [v17, v25]
  exact key _ 276 42 9 4 2 2 1 1 1 (by norm_num)
theorem n17_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 26 := by
  rw [v17, v26]
  exact key _ 350 49 10 5 2 2 1 1 1 (by norm_num)
theorem n17_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 27 := by
  rw [v17, v27]
  exact key _ 444 58 11 5 3 2 2 1 1 (by norm_num)
theorem n17_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 28 := by
  rw [v17, v28]
  exact key _ 565 68 12 6 3 2 2 1 1 (by norm_num)
theorem n17_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 29 := by
  rw [v17, v29]
  exact key _ 718 80 13 6 3 2 2 1 1 (by norm_num)
theorem n17_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 30 := by
  rw [v17, v30]
  exact key _ 913 94 15 7 3 2 2 2 1 (by norm_num)
theorem n17_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 31 := by
  rw [v17, v31]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n17_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 32 := by
  rw [v17, v32]
  exact key _ 1476 129 18 8 3 3 2 2 1 (by norm_num)
theorem n17_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 33 := by
  rw [v17, v33]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n17_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 34 := by
  rw [v17, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n17_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 35 := by
  rw [v17, v35]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n17_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 17 + Nat.fib 36 := by
  rw [v17, v36]
  exact key _ 3864 246 27 10 4 3 2 2 2 (by norm_num)
theorem n18_18 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 18 := by
  rw [v18]
  exact key _ 71 17 5 3 2 1 1 1 1 (by norm_num)
theorem n18_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 19 := by
  rw [v18, v19]
  exact key _ 82 18 5 3 2 1 1 1 1 (by norm_num)
theorem n18_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 20 := by
  rw [v18, v20]
  exact key _ 96 21 6 3 2 2 1 1 1 (by norm_num)
theorem n18_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 21 := by
  rw [v18, v21]
  exact key _ 116 23 6 3 2 2 1 1 1 (by norm_num)
theorem n18_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 22 := by
  rw [v18, v22]
  exact key _ 142 27 7 4 2 2 1 1 1 (by norm_num)
theorem n18_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 23 := by
  rw [v18, v23]
  exact key _ 176 31 7 4 2 2 1 1 1 (by norm_num)
theorem n18_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 24 := by
  rw [v18, v24]
  exact key _ 221 36 8 4 2 2 1 1 1 (by norm_num)
theorem n18_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 25 := by
  rw [v18, v25]
  exact key _ 278 42 9 4 2 2 1 1 1 (by norm_num)
theorem n18_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 26 := by
  rw [v18, v26]
  exact key _ 352 49 10 5 2 2 1 1 1 (by norm_num)
theorem n18_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 27 := by
  rw [v18, v27]
  exact key _ 446 58 11 5 3 2 2 1 1 (by norm_num)
theorem n18_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 28 := by
  rw [v18, v28]
  exact key _ 566 68 12 6 3 2 2 1 1 (by norm_num)
theorem n18_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 29 := by
  rw [v18, v29]
  exact key _ 718 80 13 6 3 2 2 1 1 (by norm_num)
theorem n18_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 30 := by
  rw [v18, v30]
  exact key _ 913 94 15 7 3 2 2 2 1 (by norm_num)
theorem n18_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 31 := by
  rw [v18, v31]
  exact key _ 1161 110 16 7 3 2 2 2 1 (by norm_num)
theorem n18_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 32 := by
  rw [v18, v32]
  exact key _ 1476 129 18 8 3 3 2 2 1 (by norm_num)
theorem n18_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 33 := by
  rw [v18, v33]
  exact key _ 1878 152 20 8 3 3 2 2 1 (by norm_num)
theorem n18_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 34 := by
  rw [v18, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n18_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 35 := by
  rw [v18, v35]
  exact key _ 3038 209 24 9 4 3 2 2 2 (by norm_num)
theorem n18_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 18 + Nat.fib 36 := by
  rw [v18, v36]
  exact key _ 3864 246 27 10 4 3 2 2 2 (by norm_num)
theorem n19_19 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 19 := by
  rw [v19]
  exact key _ 91 20 6 3 2 2 1 1 1 (by norm_num)
theorem n19_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 20 := by
  rw [v19, v20]
  exact key _ 104 22 6 3 2 2 1 1 1 (by norm_num)
theorem n19_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 21 := by
  rw [v19, v21]
  exact key _ 122 24 6 3 2 2 1 1 1 (by norm_num)
theorem n19_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 22 := by
  rw [v19, v22]
  exact key _ 147 27 7 4 2 2 1 1 1 (by norm_num)
theorem n19_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 23 := by
  rw [v19, v23]
  exact key _ 181 32 8 4 2 2 1 1 1 (by norm_num)
theorem n19_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 24 := by
  rw [v19, v24]
  exact key _ 224 36 8 4 2 2 1 1 1 (by norm_num)
theorem n19_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 25 := by
  rw [v19, v25]
  exact key _ 281 42 9 5 2 2 1 1 1 (by norm_num)
theorem n19_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 26 := by
  rw [v19, v26]
  exact key _ 354 50 10 5 2 2 1 1 1 (by norm_num)
theorem n19_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 27 := by
  rw [v19, v27]
  exact key _ 447 58 11 5 3 2 2 1 1 (by norm_num)
theorem n19_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 28 := by
  rw [v19, v28]
  exact key _ 567 68 12 6 3 2 2 1 1 (by norm_num)
theorem n19_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 29 := by
  rw [v19, v29]
  exact key _ 720 80 13 6 3 2 2 1 1 (by norm_num)
theorem n19_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 30 := by
  rw [v19, v30]
  exact key _ 914 94 15 7 3 2 2 2 1 (by norm_num)
theorem n19_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 31 := by
  rw [v19, v31]
  exact key _ 1162 110 16 7 3 2 2 2 1 (by norm_num)
theorem n19_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 32 := by
  rw [v19, v32]
  exact key _ 1477 129 18 8 3 3 2 2 1 (by norm_num)
theorem n19_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 33 := by
  rw [v19, v33]
  exact key _ 1878 152 20 8 3 3 2 2 1 (by norm_num)
theorem n19_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 34 := by
  rw [v19, v34]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n19_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 35 := by
  rw [v19, v35]
  exact key _ 3038 209 24 9 4 3 2 2 2 (by norm_num)
theorem n19_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 19 + Nat.fib 36 := by
  rw [v19, v36]
  exact key _ 3864 246 27 10 4 3 2 2 2 (by norm_num)
theorem n20_20 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 20 := by
  rw [v20]
  exact key _ 116 23 6 3 2 2 1 1 1 (by norm_num)
theorem n20_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 21 := by
  rw [v20, v21]
  exact key _ 133 26 7 4 2 2 1 1 1 (by norm_num)
theorem n20_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 22 := by
  rw [v20, v22]
  exact key _ 156 29 7 4 2 2 1 1 1 (by norm_num)
theorem n20_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 23 := by
  rw [v20, v23]
  exact key _ 188 32 8 4 2 2 1 1 1 (by norm_num)
theorem n20_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 24 := by
  rw [v20, v24]
  exact key _ 230 37 8 4 2 2 1 1 1 (by norm_num)
theorem n20_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 25 := by
  rw [v20, v25]
  exact key _ 285 43 9 5 2 2 1 1 1 (by norm_num)
theorem n20_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 26 := by
  rw [v20, v26]
  exact key _ 357 50 10 5 2 2 1 1 1 (by norm_num)
theorem n20_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 27 := by
  rw [v20, v27]
  exact key _ 450 58 11 5 3 2 2 1 1 (by norm_num)
theorem n20_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 28 := by
  rw [v20, v28]
  exact key _ 569 68 12 6 3 2 2 1 1 (by norm_num)
theorem n20_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 29 := by
  rw [v20, v29]
  exact key _ 721 80 13 6 3 2 2 1 1 (by norm_num)
theorem n20_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 30 := by
  rw [v20, v30]
  exact key _ 915 94 15 7 3 2 2 2 1 (by norm_num)
theorem n20_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 31 := by
  rw [v20, v31]
  exact key _ 1163 110 16 7 3 2 2 2 1 (by norm_num)
theorem n20_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 32 := by
  rw [v20, v32]
  exact key _ 1478 129 18 8 3 3 2 2 1 (by norm_num)
theorem n20_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 33 := by
  rw [v20, v33]
  exact key _ 1879 152 20 8 3 3 2 2 1 (by norm_num)
theorem n20_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 34 := by
  rw [v20, v34]
  exact key _ 2389 178 22 9 4 3 2 2 1 (by norm_num)
theorem n20_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 35 := by
  rw [v20, v35]
  exact key _ 3038 209 24 9 4 3 2 2 2 (by norm_num)
theorem n20_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 20 + Nat.fib 36 := by
  rw [v20, v36]
  exact key _ 3864 246 27 10 4 3 2 2 2 (by norm_num)
theorem n21_21 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 21 := by
  rw [v21]
  exact key _ 147 27 7 4 2 2 1 1 1 (by norm_num)
theorem n21_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 22 := by
  rw [v21, v22]
  exact key _ 169 30 7 4 2 2 1 1 1 (by norm_num)
theorem n21_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 23 := by
  rw [v21, v23]
  exact key _ 199 34 8 4 2 2 1 1 1 (by norm_num)
theorem n21_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 24 := by
  rw [v21, v24]
  exact key _ 239 38 8 4 2 2 1 1 1 (by norm_num)
theorem n21_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 25 := by
  rw [v21, v25]
  exact key _ 293 44 9 5 2 2 1 1 1 (by norm_num)
theorem n21_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 26 := by
  rw [v21, v26]
  exact key _ 363 50 10 5 2 2 2 1 1 (by norm_num)
theorem n21_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 27 := by
  rw [v21, v27]
  exact key _ 455 59 11 5 3 2 2 1 1 (by norm_num)
theorem n21_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 28 := by
  rw [v21, v28]
  exact key _ 573 69 12 6 3 2 2 1 1 (by norm_num)
theorem n21_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 29 := by
  rw [v21, v29]
  exact key _ 724 80 13 6 3 2 2 2 1 (by norm_num)
theorem n21_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 30 := by
  rw [v21, v30]
  exact key _ 918 94 15 7 3 2 2 2 1 (by norm_num)
theorem n21_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 31 := by
  rw [v21, v31]
  exact key _ 1164 110 16 7 3 2 2 2 1 (by norm_num)
theorem n21_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 32 := by
  rw [v21, v32]
  exact key _ 1479 129 18 8 3 3 2 2 1 (by norm_num)
theorem n21_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 33 := by
  rw [v21, v33]
  exact key _ 1880 152 20 8 3 3 2 2 1 (by norm_num)
theorem n21_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 34 := by
  rw [v21, v34]
  exact key _ 2390 178 22 9 4 3 2 2 1 (by norm_num)
theorem n21_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 35 := by
  rw [v21, v35]
  exact key _ 3039 209 24 9 4 3 2 2 2 (by norm_num)
theorem n21_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 21 + Nat.fib 36 := by
  rw [v21, v36]
  exact key _ 3865 246 27 10 4 3 2 2 2 (by norm_num)
theorem n22_22 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 22 := by
  rw [v22]
  exact key _ 188 32 8 4 2 2 1 1 1 (by norm_num)
theorem n22_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 23 := by
  rw [v22, v23]
  exact key _ 215 35 8 4 2 2 1 1 1 (by norm_num)
theorem n22_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 24 := by
  rw [v22, v24]
  exact key _ 253 40 9 4 2 2 1 1 1 (by norm_num)
theorem n22_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 25 := by
  rw [v22, v25]
  exact key _ 304 45 9 5 2 2 1 1 1 (by norm_num)
theorem n22_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 26 := by
  rw [v22, v26]
  exact key _ 372 51 10 5 2 2 2 1 1 (by norm_num)
theorem n22_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 27 := by
  rw [v22, v27]
  exact key _ 462 59 11 5 3 2 2 1 1 (by norm_num)
theorem n22_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 28 := by
  rw [v22, v28]
  exact key _ 579 69 12 6 3 2 2 1 1 (by norm_num)
theorem n22_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 29 := by
  rw [v22, v29]
  exact key _ 729 81 13 6 3 2 2 2 1 (by norm_num)
theorem n22_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 30 := by
  rw [v22, v30]
  exact key _ 921 94 15 7 3 2 2 2 1 (by norm_num)
theorem n22_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 31 := by
  rw [v22, v31]
  exact key _ 1167 110 16 7 3 2 2 2 1 (by norm_num)
theorem n22_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 32 := by
  rw [v22, v32]
  exact key _ 1481 129 18 8 3 3 2 2 1 (by norm_num)
theorem n22_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 33 := by
  rw [v22, v33]
  exact key _ 1882 152 20 8 3 3 2 2 1 (by norm_num)
theorem n22_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 34 := by
  rw [v22, v34]
  exact key _ 2391 178 22 9 4 3 2 2 1 (by norm_num)
theorem n22_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 35 := by
  rw [v22, v35]
  exact key _ 3040 209 24 9 4 3 2 2 2 (by norm_num)
theorem n22_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 22 + Nat.fib 36 := by
  rw [v22, v36]
  exact key _ 3866 246 27 10 4 3 2 2 2 (by norm_num)
theorem n23_23 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 23 := by
  rw [v23]
  exact key _ 239 38 8 4 2 2 1 1 1 (by norm_num)
theorem n23_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 24 := by
  rw [v23, v24]
  exact key _ 273 42 9 4 2 2 1 1 1 (by norm_num)
theorem n23_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 25 := by
  rw [v23, v25]
  exact key _ 321 46 10 5 2 2 1 1 1 (by norm_num)
theorem n23_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 26 := by
  rw [v23, v26]
  exact key _ 387 53 10 5 2 2 2 1 1 (by norm_num)
theorem n23_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 27 := by
  rw [v23, v27]
  exact key _ 474 60 11 5 3 2 2 1 1 (by norm_num)
theorem n23_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 28 := by
  rw [v23, v28]
  exact key _ 588 70 12 6 3 2 2 1 1 (by norm_num)
theorem n23_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 29 := by
  rw [v23, v29]
  exact key _ 736 81 14 6 3 2 2 2 1 (by norm_num)
theorem n23_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 30 := by
  rw [v23, v30]
  exact key _ 927 95 15 7 3 2 2 2 1 (by norm_num)
theorem n23_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 31 := by
  rw [v23, v31]
  exact key _ 1172 111 16 7 3 2 2 2 1 (by norm_num)
theorem n23_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 32 := by
  rw [v23, v32]
  exact key _ 1485 130 18 8 3 3 2 2 1 (by norm_num)
theorem n23_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 33 := by
  rw [v23, v33]
  exact key _ 1885 152 20 8 3 3 2 2 1 (by norm_num)
theorem n23_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 34 := by
  rw [v23, v34]
  exact key _ 2394 178 22 9 4 3 2 2 1 (by norm_num)
theorem n23_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 35 := by
  rw [v23, v35]
  exact key _ 3042 209 24 9 4 3 2 2 2 (by norm_num)
theorem n23_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 23 + Nat.fib 36 := by
  rw [v23, v36]
  exact key _ 3867 246 27 10 4 3 2 2 2 (by norm_num)
theorem n24_24 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 24 := by
  rw [v24]
  exact key _ 304 45 9 5 2 2 1 1 1 (by norm_num)
theorem n24_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 25 := by
  rw [v24, v25]
  exact key _ 348 49 10 5 2 2 1 1 1 (by norm_num)
theorem n24_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 26 := by
  rw [v24, v26]
  exact key _ 409 55 11 5 2 2 2 1 1 (by norm_num)
theorem n24_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 27 := by
  rw [v24, v27]
  exact key _ 492 62 11 5 3 2 2 1 1 (by norm_num)
theorem n24_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 28 := by
  rw [v24, v28]
  exact key _ 603 71 12 6 3 2 2 1 1 (by norm_num)
theorem n24_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 29 := by
  rw [v24, v29]
  exact key _ 748 82 14 6 3 2 2 2 1 (by norm_num)
theorem n24_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 30 := by
  rw [v24, v30]
  exact key _ 937 95 15 7 3 2 2 2 1 (by norm_num)
theorem n24_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 31 := by
  rw [v24, v31]
  exact key _ 1180 111 16 7 3 2 2 2 1 (by norm_num)
theorem n24_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 32 := by
  rw [v24, v32]
  exact key _ 1491 130 18 8 3 3 2 2 1 (by norm_num)
theorem n24_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 33 := by
  rw [v24, v33]
  exact key _ 1889 152 20 8 3 3 2 2 1 (by norm_num)
theorem n24_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 34 := by
  rw [v24, v34]
  exact key _ 2397 179 22 9 4 3 2 2 1 (by norm_num)
theorem n24_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 35 := by
  rw [v24, v35]
  exact key _ 3045 210 24 9 4 3 2 2 2 (by norm_num)
theorem n24_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 24 + Nat.fib 36 := by
  rw [v24, v36]
  exact key _ 3869 246 27 10 4 3 2 2 2 (by norm_num)
theorem n25_25 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 25 + Nat.fib 25 := by
  rw [v25]
  exact key _ 387 53 10 5 2 2 2 1 1 (by norm_num)
theorem n25_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 25 + Nat.fib 26 := by
  rw [v25, v26]
  exact key _ 443 58 11 5 3 2 2 1 1 (by norm_num)
theorem n25_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 25 + Nat.fib 27 := by
  rw [v25, v27]
  exact key _ 521 64 12 5 3 2 2 1 1 (by norm_num)
theorem n25_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 25 + Nat.fib 28 := by
  rw [v25, v28]
  exact key _ 626 73 13 6 3 2 2 1 1 (by norm_num)
theorem n25_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 25 + Nat.fib 29 := by
  rw [v25, v29]
  exact key _ 767 83 14 6 3 2 2 2 1 (by norm_num)
theorem n25_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 25 + Nat.fib 30 := by
  rw [v25, v30]
  exact key _ 952 96 15 7 3 2 2 2 1 (by norm_num)
theorem n25_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 25 + Nat.fib 31 := by
  rw [v25, v31]
  exact key _ 1192 112 17 7 3 2 2 2 1 (by norm_num)
theorem n25_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 25 + Nat.fib 32 := by
  rw [v25, v32]
  exact key _ 1501 131 18 8 3 3 2 2 1 (by norm_num)
theorem n25_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 25 + Nat.fib 33 := by
  rw [v25, v33]
  exact key _ 1897 153 20 8 3 3 2 2 1 (by norm_num)
theorem n25_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 25 + Nat.fib 34 := by
  rw [v25, v34]
  exact key _ 2403 179 22 9 4 3 2 2 1 (by norm_num)
theorem n25_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 25 + Nat.fib 35 := by
  rw [v25, v35]
  exact key _ 3049 210 24 9 4 3 2 2 2 (by norm_num)
theorem n25_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 25 + Nat.fib 36 := by
  rw [v25, v36]
  exact key _ 3873 246 27 10 4 3 2 2 2 (by norm_num)
theorem n26_26 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 26 + Nat.fib 26 := by
  rw [v26]
  exact key _ 492 62 11 5 3 2 2 1 1 (by norm_num)
theorem n26_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 26 + Nat.fib 27 := by
  rw [v26, v27]
  exact key _ 563 68 12 6 3 2 2 1 1 (by norm_num)
theorem n26_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 26 + Nat.fib 28 := by
  rw [v26, v28]
  exact key _ 662 76 13 6 3 2 2 1 1 (by norm_num)
theorem n26_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 26 + Nat.fib 29 := by
  rw [v26, v29]
  exact key _ 797 85 14 6 3 2 2 2 1 (by norm_num)
theorem n26_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 26 + Nat.fib 30 := by
  rw [v26, v30]
  exact key _ 976 98 15 7 3 2 2 2 1 (by norm_num)
theorem n26_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 26 + Nat.fib 31 := by
  rw [v26, v31]
  exact key _ 1211 113 17 7 3 2 2 2 1 (by norm_num)
theorem n26_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 26 + Nat.fib 32 := by
  rw [v26, v32]
  exact key _ 1516 131 18 8 3 3 2 2 1 (by norm_num)
theorem n26_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 26 + Nat.fib 33 := by
  rw [v26, v33]
  exact key _ 1909 153 20 8 3 3 2 2 1 (by norm_num)
theorem n26_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 26 + Nat.fib 34 := by
  rw [v26, v34]
  exact key _ 2413 179 22 9 4 3 2 2 1 (by norm_num)
theorem n26_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 26 + Nat.fib 35 := by
  rw [v26, v35]
  exact key _ 3057 210 24 9 4 3 2 2 2 (by norm_num)
theorem n26_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 26 + Nat.fib 36 := by
  rw [v26, v36]
  exact key _ 3879 246 27 10 4 3 2 2 2 (by norm_num)
theorem n27_27 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 27 + Nat.fib 27 := by
  rw [v27]
  exact key _ 626 73 13 6 3 2 2 1 1 (by norm_num)
theorem n27_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 27 + Nat.fib 28 := by
  rw [v27, v28]
  exact key _ 717 80 13 6 3 2 2 1 1 (by norm_num)
theorem n27_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 27 + Nat.fib 29 := by
  rw [v27, v29]
  exact key _ 842 89 14 6 3 2 2 2 1 (by norm_num)
theorem n27_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 27 + Nat.fib 30 := by
  rw [v27, v30]
  exact key _ 1014 100 15 7 3 2 2 2 1 (by norm_num)
theorem n27_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 27 + Nat.fib 31 := by
  rw [v27, v31]
  exact key _ 1242 115 17 7 3 2 2 2 1 (by norm_num)
theorem n27_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 27 + Nat.fib 32 := by
  rw [v27, v32]
  exact key _ 1541 133 18 8 3 3 2 2 1 (by norm_num)
theorem n27_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 27 + Nat.fib 33 := by
  rw [v27, v33]
  exact key _ 1928 154 20 8 3 3 2 2 1 (by norm_num)
theorem n27_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 27 + Nat.fib 34 := by
  rw [v27, v34]
  exact key _ 2428 180 22 9 4 3 2 2 1 (by norm_num)
theorem n27_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 27 + Nat.fib 35 := by
  rw [v27, v35]
  exact key _ 3069 211 24 9 4 3 2 2 2 (by norm_num)
theorem n27_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 27 + Nat.fib 36 := by
  rw [v27, v36]
  exact key _ 3889 247 27 10 4 3 2 2 2 (by norm_num)
theorem n28_28 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 28 + Nat.fib 28 := by
  rw [v28]
  exact key _ 797 85 14 6 3 2 2 2 1 (by norm_num)
theorem n28_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 28 + Nat.fib 29 := by
  rw [v28, v29]
  exact key _ 912 94 15 7 3 2 2 2 1 (by norm_num)
theorem n28_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 28 + Nat.fib 30 := by
  rw [v28, v30]
  exact key _ 1072 104 16 7 3 2 2 2 1 (by norm_num)
theorem n28_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 28 + Nat.fib 31 := by
  rw [v28, v31]
  exact key _ 1289 118 17 7 3 3 2 2 1 (by norm_num)
theorem n28_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 28 + Nat.fib 32 := by
  rw [v28, v32]
  exact key _ 1579 135 19 8 3 3 2 2 1 (by norm_num)
theorem n28_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 28 + Nat.fib 33 := by
  rw [v28, v33]
  exact key _ 1960 156 20 8 3 3 2 2 1 (by norm_num)
theorem n28_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 28 + Nat.fib 34 := by
  rw [v28, v34]
  exact key _ 2453 181 22 9 4 3 2 2 1 (by norm_num)
theorem n28_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 28 + Nat.fib 35 := by
  rw [v28, v35]
  exact key _ 3089 212 24 9 4 3 2 2 2 (by norm_num)
theorem n28_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 28 + Nat.fib 36 := by
  rw [v28, v36]
  exact key _ 3904 247 27 10 4 3 2 2 2 (by norm_num)
theorem n29_29 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 29 + Nat.fib 29 := by
  rw [v29]
  exact key _ 1014 100 15 7 3 2 2 2 1 (by norm_num)
theorem n29_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 29 + Nat.fib 30 := by
  rw [v29, v30]
  exact key _ 1160 110 16 7 3 2 2 2 1 (by norm_num)
theorem n29_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 29 + Nat.fib 31 := by
  rw [v29, v31]
  exact key _ 1364 122 17 7 3 3 2 2 1 (by norm_num)
theorem n29_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 29 + Nat.fib 32 := by
  rw [v29, v32]
  exact key _ 1640 139 19 8 3 3 2 2 1 (by norm_num)
theorem n29_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 29 + Nat.fib 33 := by
  rw [v29, v33]
  exact key _ 2009 159 20 8 3 3 2 2 1 (by norm_num)
theorem n29_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 29 + Nat.fib 34 := by
  rw [v29, v34]
  exact key _ 2493 183 22 9 4 3 2 2 1 (by norm_num)
theorem n29_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 29 + Nat.fib 35 := by
  rw [v29, v35]
  exact key _ 3121 213 24 9 4 3 2 2 2 (by norm_num)
theorem n29_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 29 + Nat.fib 36 := by
  rw [v29, v36]
  exact key _ 3929 249 27 10 4 3 2 2 2 (by norm_num)
theorem n30_30 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 30 + Nat.fib 30 := by
  rw [v30]
  exact key _ 1289 118 17 7 3 3 2 2 1 (by norm_num)
theorem n30_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 30 + Nat.fib 31 := by
  rw [v30, v31]
  exact key _ 1475 129 18 8 3 3 2 2 1 (by norm_num)
theorem n30_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 30 + Nat.fib 32 := by
  rw [v30, v32]
  exact key _ 1735 144 19 8 3 3 2 2 1 (by norm_num)
theorem n30_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 30 + Nat.fib 33 := by
  rw [v30, v33]
  exact key _ 2087 163 21 8 4 3 2 2 1 (by norm_num)
theorem n30_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 30 + Nat.fib 34 := by
  rw [v30, v34]
  exact key _ 2556 186 23 9 4 3 2 2 1 (by norm_num)
theorem n30_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 30 + Nat.fib 35 := by
  rw [v30, v35]
  exact key _ 3171 215 25 10 4 3 2 2 2 (by norm_num)
theorem n30_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 30 + Nat.fib 36 := by
  rw [v30, v36]
  exact key _ 3970 250 27 10 4 3 2 2 2 (by norm_num)
theorem n31_31 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 31 + Nat.fib 31 := by
  rw [v31]
  exact key _ 1640 139 19 8 3 3 2 2 1 (by norm_num)
theorem n31_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 31 + Nat.fib 32 := by
  rw [v31, v32]
  exact key _ 1877 152 20 8 3 3 2 2 1 (by norm_num)
theorem n31_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 31 + Nat.fib 33 := by
  rw [v31, v33]
  exact key _ 2206 169 21 9 4 3 2 2 1 (by norm_num)
theorem n31_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 31 + Nat.fib 34 := by
  rw [v31, v34]
  exact key _ 2655 191 23 9 4 3 2 2 1 (by norm_num)
theorem n31_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 31 + Nat.fib 35 := by
  rw [v31, v35]
  exact key _ 3251 219 25 10 4 3 2 2 2 (by norm_num)
theorem n31_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 31 + Nat.fib 36 := by
  rw [v31, v36]
  exact key _ 4034 253 27 10 4 3 2 2 2 (by norm_num)
theorem n32_32 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 32 + Nat.fib 32 := by
  rw [v32]
  exact key _ 2087 163 21 8 4 3 2 2 1 (by norm_num)
theorem n32_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 32 + Nat.fib 33 := by
  rw [v32, v33]
  exact key _ 2388 178 22 9 4 3 2 2 1 (by norm_num)
theorem n32_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 32 + Nat.fib 34 := by
  rw [v32, v34]
  exact key _ 2807 199 23 9 4 3 2 2 1 (by norm_num)
theorem n32_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 32 + Nat.fib 35 := by
  rw [v32, v35]
  exact key _ 3377 225 25 10 4 3 2 2 2 (by norm_num)
theorem n32_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 32 + Nat.fib 36 := by
  rw [v32, v36]
  exact key _ 4136 257 27 10 4 3 2 2 2 (by norm_num)
theorem n33_33 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 33 + Nat.fib 33 := by
  rw [v33]
  exact key _ 2655 191 23 9 4 3 2 2 1 (by norm_num)
theorem n33_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 33 + Nat.fib 34 := by
  rw [v33, v34]
  exact key _ 3037 209 24 9 4 3 2 2 2 (by norm_num)
theorem n33_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 33 + Nat.fib 35 := by
  rw [v33, v35]
  exact key _ 3571 233 26 10 4 3 2 2 2 (by norm_num)
theorem n33_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 33 + Nat.fib 36 := by
  rw [v33, v36]
  exact key _ 4295 264 28 10 4 3 2 2 2 (by norm_num)
theorem n34_34 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 34 + Nat.fib 34 := by
  rw [v34]
  exact key _ 3377 225 25 10 4 3 2 2 2 (by norm_num)
theorem n34_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 34 + Nat.fib 35 := by
  rw [v34, v35]
  exact key _ 3863 246 27 10 4 3 2 2 2 (by norm_num)
theorem n34_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 34 + Nat.fib 36 := by
  rw [v34, v36]
  exact key _ 4542 274 29 11 4 3 2 2 2 (by norm_num)
theorem n35_35 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 35 + Nat.fib 35 := by
  rw [v35]
  exact key _ 4295 264 28 10 4 3 2 2 2 (by norm_num)
theorem n35_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 35 + Nat.fib 36 := by
  rw [v35, v36]
  exact key _ 4915 289 29 11 4 3 2 2 2 (by norm_num)
theorem n36_36 : ¬ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = Nat.fib 36 + Nat.fib 36 := by
  rw [v36]
  exact key _ 5464 310 31 11 4 3 2 2 2 (by norm_num)

theorem row0 : ∀ j : ℕ, 0 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 0 + Nat.fib j) →
    Nat.fib 0 + Nat.fib j = 1 ∨ Nat.fib 0 + Nat.fib j = 4 ∨ Nat.fib 0 + Nat.fib j = 8 ∨ Nat.fib 0 + Nat.fib j = 9 ∨ Nat.fib 0 + Nat.fib j = 16 ∨ Nat.fib 0 + Nat.fib j = 36 ∨ Nat.fib 0 + Nat.fib j = 144 ∨ Nat.fib 0 + Nat.fib j = 1000 ∨ Nat.fib 0 + Nat.fib j = 1600 ∨ Nat.fib 0 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.1 (by rw [v0]; norm_num)
  · rw [v0, v1]; norm_num
  · rw [v0, v2]; norm_num
  · exact absurd h.2 n0_3
  · exact absurd h.2 n0_4
  · exact absurd h.2 n0_5
  · rw [v0, v6]; norm_num
  · exact absurd h.2 n0_7
  · exact absurd h.2 n0_8
  · exact absurd h.2 n0_9
  · exact absurd h.2 n0_10
  · exact absurd h.2 n0_11
  · rw [v0, v12]; norm_num
  · exact absurd h.2 n0_13
  · exact absurd h.2 n0_14
  · exact absurd h.2 n0_15
  · exact absurd h.2 n0_16
  · exact absurd h.2 n0_17
  · exact absurd h.2 n0_18
  · exact absurd h.2 n0_19
  · exact absurd h.2 n0_20
  · exact absurd h.2 n0_21
  · exact absurd h.2 n0_22
  · exact absurd h.2 n0_23
  · exact absurd h.2 n0_24
  · exact absurd h.2 n0_25
  · exact absurd h.2 n0_26
  · exact absurd h.2 n0_27
  · exact absurd h.2 n0_28
  · exact absurd h.2 n0_29
  · exact absurd h.2 n0_30
  · exact absurd h.2 n0_31
  · exact absurd h.2 n0_32
  · exact absurd h.2 n0_33
  · exact absurd h.2 n0_34
  · exact absurd h.2 n0_35
  · exact absurd h.2 n0_36
theorem row1 : ∀ j : ℕ, 1 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 1 + Nat.fib j) →
    Nat.fib 1 + Nat.fib j = 1 ∨ Nat.fib 1 + Nat.fib j = 4 ∨ Nat.fib 1 + Nat.fib j = 8 ∨ Nat.fib 1 + Nat.fib j = 9 ∨ Nat.fib 1 + Nat.fib j = 16 ∨ Nat.fib 1 + Nat.fib j = 36 ∨ Nat.fib 1 + Nat.fib j = 144 ∨ Nat.fib 1 + Nat.fib j = 1000 ∨ Nat.fib 1 + Nat.fib j = 1600 ∨ Nat.fib 1 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n1_1
  · exact absurd h.2 n1_2
  · exact absurd h.2 n1_3
  · rw [v1, v4]; norm_num
  · exact absurd h.2 n1_5
  · rw [v1, v6]; norm_num
  · exact absurd h.2 n1_7
  · exact absurd h.2 n1_8
  · exact absurd h.2 n1_9
  · exact absurd h.2 n1_10
  · exact absurd h.2 n1_11
  · exact absurd h.2 n1_12
  · exact absurd h.2 n1_13
  · exact absurd h.2 n1_14
  · exact absurd h.2 n1_15
  · exact absurd h.2 n1_16
  · exact absurd h.2 n1_17
  · exact absurd h.2 n1_18
  · exact absurd h.2 n1_19
  · exact absurd h.2 n1_20
  · exact absurd h.2 n1_21
  · exact absurd h.2 n1_22
  · exact absurd h.2 n1_23
  · exact absurd h.2 n1_24
  · exact absurd h.2 n1_25
  · exact absurd h.2 n1_26
  · exact absurd h.2 n1_27
  · exact absurd h.2 n1_28
  · exact absurd h.2 n1_29
  · exact absurd h.2 n1_30
  · exact absurd h.2 n1_31
  · exact absurd h.2 n1_32
  · exact absurd h.2 n1_33
  · exact absurd h.2 n1_34
  · exact absurd h.2 n1_35
  · exact absurd h.2 n1_36
theorem row2 : ∀ j : ℕ, 2 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 2 + Nat.fib j) →
    Nat.fib 2 + Nat.fib j = 1 ∨ Nat.fib 2 + Nat.fib j = 4 ∨ Nat.fib 2 + Nat.fib j = 8 ∨ Nat.fib 2 + Nat.fib j = 9 ∨ Nat.fib 2 + Nat.fib j = 16 ∨ Nat.fib 2 + Nat.fib j = 36 ∨ Nat.fib 2 + Nat.fib j = 144 ∨ Nat.fib 2 + Nat.fib j = 1000 ∨ Nat.fib 2 + Nat.fib j = 1600 ∨ Nat.fib 2 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n2_2
  · exact absurd h.2 n2_3
  · rw [v2, v4]; norm_num
  · exact absurd h.2 n2_5
  · rw [v2, v6]; norm_num
  · exact absurd h.2 n2_7
  · exact absurd h.2 n2_8
  · exact absurd h.2 n2_9
  · exact absurd h.2 n2_10
  · exact absurd h.2 n2_11
  · exact absurd h.2 n2_12
  · exact absurd h.2 n2_13
  · exact absurd h.2 n2_14
  · exact absurd h.2 n2_15
  · exact absurd h.2 n2_16
  · exact absurd h.2 n2_17
  · exact absurd h.2 n2_18
  · exact absurd h.2 n2_19
  · exact absurd h.2 n2_20
  · exact absurd h.2 n2_21
  · exact absurd h.2 n2_22
  · exact absurd h.2 n2_23
  · exact absurd h.2 n2_24
  · exact absurd h.2 n2_25
  · exact absurd h.2 n2_26
  · exact absurd h.2 n2_27
  · exact absurd h.2 n2_28
  · exact absurd h.2 n2_29
  · exact absurd h.2 n2_30
  · exact absurd h.2 n2_31
  · exact absurd h.2 n2_32
  · exact absurd h.2 n2_33
  · exact absurd h.2 n2_34
  · exact absurd h.2 n2_35
  · exact absurd h.2 n2_36
theorem row3 : ∀ j : ℕ, 3 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 3 + Nat.fib j) →
    Nat.fib 3 + Nat.fib j = 1 ∨ Nat.fib 3 + Nat.fib j = 4 ∨ Nat.fib 3 + Nat.fib j = 8 ∨ Nat.fib 3 + Nat.fib j = 9 ∨ Nat.fib 3 + Nat.fib j = 16 ∨ Nat.fib 3 + Nat.fib j = 36 ∨ Nat.fib 3 + Nat.fib j = 144 ∨ Nat.fib 3 + Nat.fib j = 1000 ∨ Nat.fib 3 + Nat.fib j = 1600 ∨ Nat.fib 3 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · rw [v3]; norm_num
  · exact absurd h.2 n3_4
  · exact absurd h.2 n3_5
  · exact absurd h.2 n3_6
  · exact absurd h.2 n3_7
  · exact absurd h.2 n3_8
  · rw [v3, v9]; norm_num
  · exact absurd h.2 n3_10
  · exact absurd h.2 n3_11
  · exact absurd h.2 n3_12
  · exact absurd h.2 n3_13
  · exact absurd h.2 n3_14
  · exact absurd h.2 n3_15
  · exact absurd h.2 n3_16
  · exact absurd h.2 n3_17
  · exact absurd h.2 n3_18
  · exact absurd h.2 n3_19
  · exact absurd h.2 n3_20
  · exact absurd h.2 n3_21
  · exact absurd h.2 n3_22
  · exact absurd h.2 n3_23
  · exact absurd h.2 n3_24
  · exact absurd h.2 n3_25
  · exact absurd h.2 n3_26
  · exact absurd h.2 n3_27
  · exact absurd h.2 n3_28
  · exact absurd h.2 n3_29
  · exact absurd h.2 n3_30
  · exact absurd h.2 n3_31
  · exact absurd h.2 n3_32
  · exact absurd h.2 n3_33
  · exact absurd h.2 n3_34
  · exact absurd h.2 n3_35
  · exact absurd h.2 n3_36
theorem row4 : ∀ j : ℕ, 4 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 4 + Nat.fib j) →
    Nat.fib 4 + Nat.fib j = 1 ∨ Nat.fib 4 + Nat.fib j = 4 ∨ Nat.fib 4 + Nat.fib j = 8 ∨ Nat.fib 4 + Nat.fib j = 9 ∨ Nat.fib 4 + Nat.fib j = 16 ∨ Nat.fib 4 + Nat.fib j = 36 ∨ Nat.fib 4 + Nat.fib j = 144 ∨ Nat.fib 4 + Nat.fib j = 1000 ∨ Nat.fib 4 + Nat.fib j = 1600 ∨ Nat.fib 4 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n4_4
  · rw [v4, v5]; norm_num
  · exact absurd h.2 n4_6
  · rw [v4, v7]; norm_num
  · exact absurd h.2 n4_8
  · exact absurd h.2 n4_9
  · exact absurd h.2 n4_10
  · exact absurd h.2 n4_11
  · exact absurd h.2 n4_12
  · exact absurd h.2 n4_13
  · exact absurd h.2 n4_14
  · exact absurd h.2 n4_15
  · exact absurd h.2 n4_16
  · rw [v4, v17]; norm_num
  · exact absurd h.2 n4_18
  · exact absurd h.2 n4_19
  · exact absurd h.2 n4_20
  · exact absurd h.2 n4_21
  · exact absurd h.2 n4_22
  · exact absurd h.2 n4_23
  · exact absurd h.2 n4_24
  · exact absurd h.2 n4_25
  · exact absurd h.2 n4_26
  · exact absurd h.2 n4_27
  · exact absurd h.2 n4_28
  · exact absurd h.2 n4_29
  · exact absurd h.2 n4_30
  · exact absurd h.2 n4_31
  · exact absurd h.2 n4_32
  · exact absurd h.2 n4_33
  · exact absurd h.2 n4_34
  · exact absurd h.2 n4_35
  · exact absurd h.2 n4_36
theorem row5 : ∀ j : ℕ, 5 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 5 + Nat.fib j) →
    Nat.fib 5 + Nat.fib j = 1 ∨ Nat.fib 5 + Nat.fib j = 4 ∨ Nat.fib 5 + Nat.fib j = 8 ∨ Nat.fib 5 + Nat.fib j = 9 ∨ Nat.fib 5 + Nat.fib j = 16 ∨ Nat.fib 5 + Nat.fib j = 36 ∨ Nat.fib 5 + Nat.fib j = 144 ∨ Nat.fib 5 + Nat.fib j = 1000 ∨ Nat.fib 5 + Nat.fib j = 1600 ∨ Nat.fib 5 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n5_5
  · exact absurd h.2 n5_6
  · exact absurd h.2 n5_7
  · exact absurd h.2 n5_8
  · exact absurd h.2 n5_9
  · exact absurd h.2 n5_10
  · exact absurd h.2 n5_11
  · exact absurd h.2 n5_12
  · exact absurd h.2 n5_13
  · exact absurd h.2 n5_14
  · exact absurd h.2 n5_15
  · exact absurd h.2 n5_16
  · exact absurd h.2 n5_17
  · exact absurd h.2 n5_18
  · exact absurd h.2 n5_19
  · exact absurd h.2 n5_20
  · exact absurd h.2 n5_21
  · exact absurd h.2 n5_22
  · exact absurd h.2 n5_23
  · exact absurd h.2 n5_24
  · exact absurd h.2 n5_25
  · exact absurd h.2 n5_26
  · exact absurd h.2 n5_27
  · exact absurd h.2 n5_28
  · exact absurd h.2 n5_29
  · exact absurd h.2 n5_30
  · exact absurd h.2 n5_31
  · exact absurd h.2 n5_32
  · exact absurd h.2 n5_33
  · exact absurd h.2 n5_34
  · exact absurd h.2 n5_35
  · exact absurd h.2 n5_36
theorem row6 : ∀ j : ℕ, 6 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 6 + Nat.fib j) →
    Nat.fib 6 + Nat.fib j = 1 ∨ Nat.fib 6 + Nat.fib j = 4 ∨ Nat.fib 6 + Nat.fib j = 8 ∨ Nat.fib 6 + Nat.fib j = 9 ∨ Nat.fib 6 + Nat.fib j = 16 ∨ Nat.fib 6 + Nat.fib j = 36 ∨ Nat.fib 6 + Nat.fib j = 144 ∨ Nat.fib 6 + Nat.fib j = 1000 ∨ Nat.fib 6 + Nat.fib j = 1600 ∨ Nat.fib 6 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · rw [v6]; norm_num
  · exact absurd h.2 n6_7
  · exact absurd h.2 n6_8
  · exact absurd h.2 n6_9
  · exact absurd h.2 n6_10
  · exact absurd h.2 n6_11
  · exact absurd h.2 n6_12
  · exact absurd h.2 n6_13
  · exact absurd h.2 n6_14
  · exact absurd h.2 n6_15
  · exact absurd h.2 n6_16
  · exact absurd h.2 n6_17
  · exact absurd h.2 n6_18
  · exact absurd h.2 n6_19
  · exact absurd h.2 n6_20
  · exact absurd h.2 n6_21
  · exact absurd h.2 n6_22
  · exact absurd h.2 n6_23
  · exact absurd h.2 n6_24
  · exact absurd h.2 n6_25
  · exact absurd h.2 n6_26
  · exact absurd h.2 n6_27
  · exact absurd h.2 n6_28
  · exact absurd h.2 n6_29
  · exact absurd h.2 n6_30
  · exact absurd h.2 n6_31
  · exact absurd h.2 n6_32
  · exact absurd h.2 n6_33
  · exact absurd h.2 n6_34
  · exact absurd h.2 n6_35
  · exact absurd h.2 n6_36
theorem row7 : ∀ j : ℕ, 7 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 7 + Nat.fib j) →
    Nat.fib 7 + Nat.fib j = 1 ∨ Nat.fib 7 + Nat.fib j = 4 ∨ Nat.fib 7 + Nat.fib j = 8 ∨ Nat.fib 7 + Nat.fib j = 9 ∨ Nat.fib 7 + Nat.fib j = 16 ∨ Nat.fib 7 + Nat.fib j = 36 ∨ Nat.fib 7 + Nat.fib j = 144 ∨ Nat.fib 7 + Nat.fib j = 1000 ∨ Nat.fib 7 + Nat.fib j = 1600 ∨ Nat.fib 7 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n7_7
  · exact absurd h.2 n7_8
  · exact absurd h.2 n7_9
  · exact absurd h.2 n7_10
  · exact absurd h.2 n7_11
  · exact absurd h.2 n7_12
  · exact absurd h.2 n7_13
  · exact absurd h.2 n7_14
  · exact absurd h.2 n7_15
  · rw [v7, v16]; norm_num
  · exact absurd h.2 n7_17
  · exact absurd h.2 n7_18
  · exact absurd h.2 n7_19
  · exact absurd h.2 n7_20
  · exact absurd h.2 n7_21
  · exact absurd h.2 n7_22
  · exact absurd h.2 n7_23
  · exact absurd h.2 n7_24
  · exact absurd h.2 n7_25
  · exact absurd h.2 n7_26
  · exact absurd h.2 n7_27
  · exact absurd h.2 n7_28
  · exact absurd h.2 n7_29
  · exact absurd h.2 n7_30
  · exact absurd h.2 n7_31
  · exact absurd h.2 n7_32
  · exact absurd h.2 n7_33
  · exact absurd h.2 n7_34
  · exact absurd h.2 n7_35
  · exact absurd h.2 n7_36
theorem row8 : ∀ j : ℕ, 8 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 8 + Nat.fib j) →
    Nat.fib 8 + Nat.fib j = 1 ∨ Nat.fib 8 + Nat.fib j = 4 ∨ Nat.fib 8 + Nat.fib j = 8 ∨ Nat.fib 8 + Nat.fib j = 9 ∨ Nat.fib 8 + Nat.fib j = 16 ∨ Nat.fib 8 + Nat.fib j = 36 ∨ Nat.fib 8 + Nat.fib j = 144 ∨ Nat.fib 8 + Nat.fib j = 1000 ∨ Nat.fib 8 + Nat.fib j = 1600 ∨ Nat.fib 8 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n8_8
  · exact absurd h.2 n8_9
  · exact absurd h.2 n8_10
  · exact absurd h.2 n8_11
  · exact absurd h.2 n8_12
  · exact absurd h.2 n8_13
  · exact absurd h.2 n8_14
  · exact absurd h.2 n8_15
  · exact absurd h.2 n8_16
  · exact absurd h.2 n8_17
  · exact absurd h.2 n8_18
  · exact absurd h.2 n8_19
  · exact absurd h.2 n8_20
  · exact absurd h.2 n8_21
  · exact absurd h.2 n8_22
  · exact absurd h.2 n8_23
  · exact absurd h.2 n8_24
  · exact absurd h.2 n8_25
  · exact absurd h.2 n8_26
  · exact absurd h.2 n8_27
  · exact absurd h.2 n8_28
  · exact absurd h.2 n8_29
  · exact absurd h.2 n8_30
  · exact absurd h.2 n8_31
  · exact absurd h.2 n8_32
  · exact absurd h.2 n8_33
  · exact absurd h.2 n8_34
  · exact absurd h.2 n8_35
  · exact absurd h.2 n8_36
theorem row9 : ∀ j : ℕ, 9 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 9 + Nat.fib j) →
    Nat.fib 9 + Nat.fib j = 1 ∨ Nat.fib 9 + Nat.fib j = 4 ∨ Nat.fib 9 + Nat.fib j = 8 ∨ Nat.fib 9 + Nat.fib j = 9 ∨ Nat.fib 9 + Nat.fib j = 16 ∨ Nat.fib 9 + Nat.fib j = 36 ∨ Nat.fib 9 + Nat.fib j = 144 ∨ Nat.fib 9 + Nat.fib j = 1000 ∨ Nat.fib 9 + Nat.fib j = 1600 ∨ Nat.fib 9 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n9_9
  · exact absurd h.2 n9_10
  · exact absurd h.2 n9_11
  · exact absurd h.2 n9_12
  · exact absurd h.2 n9_13
  · exact absurd h.2 n9_14
  · exact absurd h.2 n9_15
  · exact absurd h.2 n9_16
  · exact absurd h.2 n9_17
  · exact absurd h.2 n9_18
  · exact absurd h.2 n9_19
  · exact absurd h.2 n9_20
  · exact absurd h.2 n9_21
  · exact absurd h.2 n9_22
  · exact absurd h.2 n9_23
  · exact absurd h.2 n9_24
  · exact absurd h.2 n9_25
  · exact absurd h.2 n9_26
  · exact absurd h.2 n9_27
  · exact absurd h.2 n9_28
  · exact absurd h.2 n9_29
  · exact absurd h.2 n9_30
  · exact absurd h.2 n9_31
  · exact absurd h.2 n9_32
  · exact absurd h.2 n9_33
  · exact absurd h.2 n9_34
  · exact absurd h.2 n9_35
  · exact absurd h.2 n9_36
theorem row10 : ∀ j : ℕ, 10 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 10 + Nat.fib j) →
    Nat.fib 10 + Nat.fib j = 1 ∨ Nat.fib 10 + Nat.fib j = 4 ∨ Nat.fib 10 + Nat.fib j = 8 ∨ Nat.fib 10 + Nat.fib j = 9 ∨ Nat.fib 10 + Nat.fib j = 16 ∨ Nat.fib 10 + Nat.fib j = 36 ∨ Nat.fib 10 + Nat.fib j = 144 ∨ Nat.fib 10 + Nat.fib j = 1000 ∨ Nat.fib 10 + Nat.fib j = 1600 ∨ Nat.fib 10 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n10_10
  · rw [v10, v11]; norm_num
  · exact absurd h.2 n10_12
  · exact absurd h.2 n10_13
  · exact absurd h.2 n10_14
  · exact absurd h.2 n10_15
  · exact absurd h.2 n10_16
  · exact absurd h.2 n10_17
  · exact absurd h.2 n10_18
  · exact absurd h.2 n10_19
  · exact absurd h.2 n10_20
  · exact absurd h.2 n10_21
  · exact absurd h.2 n10_22
  · exact absurd h.2 n10_23
  · exact absurd h.2 n10_24
  · exact absurd h.2 n10_25
  · exact absurd h.2 n10_26
  · exact absurd h.2 n10_27
  · exact absurd h.2 n10_28
  · exact absurd h.2 n10_29
  · exact absurd h.2 n10_30
  · exact absurd h.2 n10_31
  · exact absurd h.2 n10_32
  · exact absurd h.2 n10_33
  · exact absurd h.2 n10_34
  · exact absurd h.2 n10_35
  · exact absurd h.2 n10_36
theorem row11 : ∀ j : ℕ, 11 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 11 + Nat.fib j) →
    Nat.fib 11 + Nat.fib j = 1 ∨ Nat.fib 11 + Nat.fib j = 4 ∨ Nat.fib 11 + Nat.fib j = 8 ∨ Nat.fib 11 + Nat.fib j = 9 ∨ Nat.fib 11 + Nat.fib j = 16 ∨ Nat.fib 11 + Nat.fib j = 36 ∨ Nat.fib 11 + Nat.fib j = 144 ∨ Nat.fib 11 + Nat.fib j = 1000 ∨ Nat.fib 11 + Nat.fib j = 1600 ∨ Nat.fib 11 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n11_11
  · exact absurd h.2 n11_12
  · exact absurd h.2 n11_13
  · exact absurd h.2 n11_14
  · exact absurd h.2 n11_15
  · exact absurd h.2 n11_16
  · exact absurd h.2 n11_17
  · exact absurd h.2 n11_18
  · exact absurd h.2 n11_19
  · exact absurd h.2 n11_20
  · exact absurd h.2 n11_21
  · exact absurd h.2 n11_22
  · exact absurd h.2 n11_23
  · exact absurd h.2 n11_24
  · exact absurd h.2 n11_25
  · exact absurd h.2 n11_26
  · exact absurd h.2 n11_27
  · exact absurd h.2 n11_28
  · exact absurd h.2 n11_29
  · exact absurd h.2 n11_30
  · exact absurd h.2 n11_31
  · exact absurd h.2 n11_32
  · exact absurd h.2 n11_33
  · exact absurd h.2 n11_34
  · exact absurd h.2 n11_35
  · exact absurd h.2 n11_36
theorem row12 : ∀ j : ℕ, 12 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 12 + Nat.fib j) →
    Nat.fib 12 + Nat.fib j = 1 ∨ Nat.fib 12 + Nat.fib j = 4 ∨ Nat.fib 12 + Nat.fib j = 8 ∨ Nat.fib 12 + Nat.fib j = 9 ∨ Nat.fib 12 + Nat.fib j = 16 ∨ Nat.fib 12 + Nat.fib j = 36 ∨ Nat.fib 12 + Nat.fib j = 144 ∨ Nat.fib 12 + Nat.fib j = 1000 ∨ Nat.fib 12 + Nat.fib j = 1600 ∨ Nat.fib 12 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n12_12
  · exact absurd h.2 n12_13
  · exact absurd h.2 n12_14
  · exact absurd h.2 n12_15
  · exact absurd h.2 n12_16
  · exact absurd h.2 n12_17
  · exact absurd h.2 n12_18
  · exact absurd h.2 n12_19
  · exact absurd h.2 n12_20
  · exact absurd h.2 n12_21
  · exact absurd h.2 n12_22
  · exact absurd h.2 n12_23
  · exact absurd h.2 n12_24
  · exact absurd h.2 n12_25
  · exact absurd h.2 n12_26
  · exact absurd h.2 n12_27
  · exact absurd h.2 n12_28
  · exact absurd h.2 n12_29
  · exact absurd h.2 n12_30
  · exact absurd h.2 n12_31
  · exact absurd h.2 n12_32
  · exact absurd h.2 n12_33
  · exact absurd h.2 n12_34
  · exact absurd h.2 n12_35
  · rw [v12, v36]; norm_num
theorem row13 : ∀ j : ℕ, 13 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 13 + Nat.fib j) →
    Nat.fib 13 + Nat.fib j = 1 ∨ Nat.fib 13 + Nat.fib j = 4 ∨ Nat.fib 13 + Nat.fib j = 8 ∨ Nat.fib 13 + Nat.fib j = 9 ∨ Nat.fib 13 + Nat.fib j = 16 ∨ Nat.fib 13 + Nat.fib j = 36 ∨ Nat.fib 13 + Nat.fib j = 144 ∨ Nat.fib 13 + Nat.fib j = 1000 ∨ Nat.fib 13 + Nat.fib j = 1600 ∨ Nat.fib 13 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n13_13
  · exact absurd h.2 n13_14
  · exact absurd h.2 n13_15
  · exact absurd h.2 n13_16
  · exact absurd h.2 n13_17
  · exact absurd h.2 n13_18
  · exact absurd h.2 n13_19
  · exact absurd h.2 n13_20
  · exact absurd h.2 n13_21
  · exact absurd h.2 n13_22
  · exact absurd h.2 n13_23
  · exact absurd h.2 n13_24
  · exact absurd h.2 n13_25
  · exact absurd h.2 n13_26
  · exact absurd h.2 n13_27
  · exact absurd h.2 n13_28
  · exact absurd h.2 n13_29
  · exact absurd h.2 n13_30
  · exact absurd h.2 n13_31
  · exact absurd h.2 n13_32
  · exact absurd h.2 n13_33
  · exact absurd h.2 n13_34
  · exact absurd h.2 n13_35
  · exact absurd h.2 n13_36
theorem row14 : ∀ j : ℕ, 14 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 14 + Nat.fib j) →
    Nat.fib 14 + Nat.fib j = 1 ∨ Nat.fib 14 + Nat.fib j = 4 ∨ Nat.fib 14 + Nat.fib j = 8 ∨ Nat.fib 14 + Nat.fib j = 9 ∨ Nat.fib 14 + Nat.fib j = 16 ∨ Nat.fib 14 + Nat.fib j = 36 ∨ Nat.fib 14 + Nat.fib j = 144 ∨ Nat.fib 14 + Nat.fib j = 1000 ∨ Nat.fib 14 + Nat.fib j = 1600 ∨ Nat.fib 14 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n14_14
  · exact absurd h.2 n14_15
  · exact absurd h.2 n14_16
  · exact absurd h.2 n14_17
  · exact absurd h.2 n14_18
  · exact absurd h.2 n14_19
  · exact absurd h.2 n14_20
  · exact absurd h.2 n14_21
  · exact absurd h.2 n14_22
  · exact absurd h.2 n14_23
  · exact absurd h.2 n14_24
  · exact absurd h.2 n14_25
  · exact absurd h.2 n14_26
  · exact absurd h.2 n14_27
  · exact absurd h.2 n14_28
  · exact absurd h.2 n14_29
  · exact absurd h.2 n14_30
  · exact absurd h.2 n14_31
  · exact absurd h.2 n14_32
  · exact absurd h.2 n14_33
  · exact absurd h.2 n14_34
  · exact absurd h.2 n14_35
  · exact absurd h.2 n14_36
theorem row15 : ∀ j : ℕ, 15 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 15 + Nat.fib j) →
    Nat.fib 15 + Nat.fib j = 1 ∨ Nat.fib 15 + Nat.fib j = 4 ∨ Nat.fib 15 + Nat.fib j = 8 ∨ Nat.fib 15 + Nat.fib j = 9 ∨ Nat.fib 15 + Nat.fib j = 16 ∨ Nat.fib 15 + Nat.fib j = 36 ∨ Nat.fib 15 + Nat.fib j = 144 ∨ Nat.fib 15 + Nat.fib j = 1000 ∨ Nat.fib 15 + Nat.fib j = 1600 ∨ Nat.fib 15 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n15_15
  · exact absurd h.2 n15_16
  · exact absurd h.2 n15_17
  · exact absurd h.2 n15_18
  · exact absurd h.2 n15_19
  · exact absurd h.2 n15_20
  · exact absurd h.2 n15_21
  · exact absurd h.2 n15_22
  · exact absurd h.2 n15_23
  · exact absurd h.2 n15_24
  · exact absurd h.2 n15_25
  · exact absurd h.2 n15_26
  · exact absurd h.2 n15_27
  · exact absurd h.2 n15_28
  · exact absurd h.2 n15_29
  · exact absurd h.2 n15_30
  · exact absurd h.2 n15_31
  · exact absurd h.2 n15_32
  · exact absurd h.2 n15_33
  · exact absurd h.2 n15_34
  · exact absurd h.2 n15_35
  · exact absurd h.2 n15_36
theorem row16 : ∀ j : ℕ, 16 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 16 + Nat.fib j) →
    Nat.fib 16 + Nat.fib j = 1 ∨ Nat.fib 16 + Nat.fib j = 4 ∨ Nat.fib 16 + Nat.fib j = 8 ∨ Nat.fib 16 + Nat.fib j = 9 ∨ Nat.fib 16 + Nat.fib j = 16 ∨ Nat.fib 16 + Nat.fib j = 36 ∨ Nat.fib 16 + Nat.fib j = 144 ∨ Nat.fib 16 + Nat.fib j = 1000 ∨ Nat.fib 16 + Nat.fib j = 1600 ∨ Nat.fib 16 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n16_16
  · exact absurd h.2 n16_17
  · exact absurd h.2 n16_18
  · exact absurd h.2 n16_19
  · exact absurd h.2 n16_20
  · exact absurd h.2 n16_21
  · exact absurd h.2 n16_22
  · exact absurd h.2 n16_23
  · exact absurd h.2 n16_24
  · exact absurd h.2 n16_25
  · exact absurd h.2 n16_26
  · exact absurd h.2 n16_27
  · exact absurd h.2 n16_28
  · exact absurd h.2 n16_29
  · exact absurd h.2 n16_30
  · exact absurd h.2 n16_31
  · exact absurd h.2 n16_32
  · exact absurd h.2 n16_33
  · exact absurd h.2 n16_34
  · exact absurd h.2 n16_35
  · exact absurd h.2 n16_36
theorem row17 : ∀ j : ℕ, 17 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 17 + Nat.fib j) →
    Nat.fib 17 + Nat.fib j = 1 ∨ Nat.fib 17 + Nat.fib j = 4 ∨ Nat.fib 17 + Nat.fib j = 8 ∨ Nat.fib 17 + Nat.fib j = 9 ∨ Nat.fib 17 + Nat.fib j = 16 ∨ Nat.fib 17 + Nat.fib j = 36 ∨ Nat.fib 17 + Nat.fib j = 144 ∨ Nat.fib 17 + Nat.fib j = 1000 ∨ Nat.fib 17 + Nat.fib j = 1600 ∨ Nat.fib 17 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n17_17
  · exact absurd h.2 n17_18
  · exact absurd h.2 n17_19
  · exact absurd h.2 n17_20
  · exact absurd h.2 n17_21
  · exact absurd h.2 n17_22
  · exact absurd h.2 n17_23
  · exact absurd h.2 n17_24
  · exact absurd h.2 n17_25
  · exact absurd h.2 n17_26
  · exact absurd h.2 n17_27
  · exact absurd h.2 n17_28
  · exact absurd h.2 n17_29
  · exact absurd h.2 n17_30
  · exact absurd h.2 n17_31
  · exact absurd h.2 n17_32
  · exact absurd h.2 n17_33
  · exact absurd h.2 n17_34
  · exact absurd h.2 n17_35
  · exact absurd h.2 n17_36
theorem row18 : ∀ j : ℕ, 18 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 18 + Nat.fib j) →
    Nat.fib 18 + Nat.fib j = 1 ∨ Nat.fib 18 + Nat.fib j = 4 ∨ Nat.fib 18 + Nat.fib j = 8 ∨ Nat.fib 18 + Nat.fib j = 9 ∨ Nat.fib 18 + Nat.fib j = 16 ∨ Nat.fib 18 + Nat.fib j = 36 ∨ Nat.fib 18 + Nat.fib j = 144 ∨ Nat.fib 18 + Nat.fib j = 1000 ∨ Nat.fib 18 + Nat.fib j = 1600 ∨ Nat.fib 18 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n18_18
  · exact absurd h.2 n18_19
  · exact absurd h.2 n18_20
  · exact absurd h.2 n18_21
  · exact absurd h.2 n18_22
  · exact absurd h.2 n18_23
  · exact absurd h.2 n18_24
  · exact absurd h.2 n18_25
  · exact absurd h.2 n18_26
  · exact absurd h.2 n18_27
  · exact absurd h.2 n18_28
  · exact absurd h.2 n18_29
  · exact absurd h.2 n18_30
  · exact absurd h.2 n18_31
  · exact absurd h.2 n18_32
  · exact absurd h.2 n18_33
  · exact absurd h.2 n18_34
  · exact absurd h.2 n18_35
  · exact absurd h.2 n18_36
theorem row19 : ∀ j : ℕ, 19 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 19 + Nat.fib j) →
    Nat.fib 19 + Nat.fib j = 1 ∨ Nat.fib 19 + Nat.fib j = 4 ∨ Nat.fib 19 + Nat.fib j = 8 ∨ Nat.fib 19 + Nat.fib j = 9 ∨ Nat.fib 19 + Nat.fib j = 16 ∨ Nat.fib 19 + Nat.fib j = 36 ∨ Nat.fib 19 + Nat.fib j = 144 ∨ Nat.fib 19 + Nat.fib j = 1000 ∨ Nat.fib 19 + Nat.fib j = 1600 ∨ Nat.fib 19 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n19_19
  · exact absurd h.2 n19_20
  · exact absurd h.2 n19_21
  · exact absurd h.2 n19_22
  · exact absurd h.2 n19_23
  · exact absurd h.2 n19_24
  · exact absurd h.2 n19_25
  · exact absurd h.2 n19_26
  · exact absurd h.2 n19_27
  · exact absurd h.2 n19_28
  · exact absurd h.2 n19_29
  · exact absurd h.2 n19_30
  · exact absurd h.2 n19_31
  · exact absurd h.2 n19_32
  · exact absurd h.2 n19_33
  · exact absurd h.2 n19_34
  · exact absurd h.2 n19_35
  · exact absurd h.2 n19_36
theorem row20 : ∀ j : ℕ, 20 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 20 + Nat.fib j) →
    Nat.fib 20 + Nat.fib j = 1 ∨ Nat.fib 20 + Nat.fib j = 4 ∨ Nat.fib 20 + Nat.fib j = 8 ∨ Nat.fib 20 + Nat.fib j = 9 ∨ Nat.fib 20 + Nat.fib j = 16 ∨ Nat.fib 20 + Nat.fib j = 36 ∨ Nat.fib 20 + Nat.fib j = 144 ∨ Nat.fib 20 + Nat.fib j = 1000 ∨ Nat.fib 20 + Nat.fib j = 1600 ∨ Nat.fib 20 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n20_20
  · exact absurd h.2 n20_21
  · exact absurd h.2 n20_22
  · exact absurd h.2 n20_23
  · exact absurd h.2 n20_24
  · exact absurd h.2 n20_25
  · exact absurd h.2 n20_26
  · exact absurd h.2 n20_27
  · exact absurd h.2 n20_28
  · exact absurd h.2 n20_29
  · exact absurd h.2 n20_30
  · exact absurd h.2 n20_31
  · exact absurd h.2 n20_32
  · exact absurd h.2 n20_33
  · exact absurd h.2 n20_34
  · exact absurd h.2 n20_35
  · exact absurd h.2 n20_36
theorem row21 : ∀ j : ℕ, 21 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 21 + Nat.fib j) →
    Nat.fib 21 + Nat.fib j = 1 ∨ Nat.fib 21 + Nat.fib j = 4 ∨ Nat.fib 21 + Nat.fib j = 8 ∨ Nat.fib 21 + Nat.fib j = 9 ∨ Nat.fib 21 + Nat.fib j = 16 ∨ Nat.fib 21 + Nat.fib j = 36 ∨ Nat.fib 21 + Nat.fib j = 144 ∨ Nat.fib 21 + Nat.fib j = 1000 ∨ Nat.fib 21 + Nat.fib j = 1600 ∨ Nat.fib 21 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n21_21
  · exact absurd h.2 n21_22
  · exact absurd h.2 n21_23
  · exact absurd h.2 n21_24
  · exact absurd h.2 n21_25
  · exact absurd h.2 n21_26
  · exact absurd h.2 n21_27
  · exact absurd h.2 n21_28
  · exact absurd h.2 n21_29
  · exact absurd h.2 n21_30
  · exact absurd h.2 n21_31
  · exact absurd h.2 n21_32
  · exact absurd h.2 n21_33
  · exact absurd h.2 n21_34
  · exact absurd h.2 n21_35
  · exact absurd h.2 n21_36
theorem row22 : ∀ j : ℕ, 22 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 22 + Nat.fib j) →
    Nat.fib 22 + Nat.fib j = 1 ∨ Nat.fib 22 + Nat.fib j = 4 ∨ Nat.fib 22 + Nat.fib j = 8 ∨ Nat.fib 22 + Nat.fib j = 9 ∨ Nat.fib 22 + Nat.fib j = 16 ∨ Nat.fib 22 + Nat.fib j = 36 ∨ Nat.fib 22 + Nat.fib j = 144 ∨ Nat.fib 22 + Nat.fib j = 1000 ∨ Nat.fib 22 + Nat.fib j = 1600 ∨ Nat.fib 22 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n22_22
  · exact absurd h.2 n22_23
  · exact absurd h.2 n22_24
  · exact absurd h.2 n22_25
  · exact absurd h.2 n22_26
  · exact absurd h.2 n22_27
  · exact absurd h.2 n22_28
  · exact absurd h.2 n22_29
  · exact absurd h.2 n22_30
  · exact absurd h.2 n22_31
  · exact absurd h.2 n22_32
  · exact absurd h.2 n22_33
  · exact absurd h.2 n22_34
  · exact absurd h.2 n22_35
  · exact absurd h.2 n22_36
theorem row23 : ∀ j : ℕ, 23 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 23 + Nat.fib j) →
    Nat.fib 23 + Nat.fib j = 1 ∨ Nat.fib 23 + Nat.fib j = 4 ∨ Nat.fib 23 + Nat.fib j = 8 ∨ Nat.fib 23 + Nat.fib j = 9 ∨ Nat.fib 23 + Nat.fib j = 16 ∨ Nat.fib 23 + Nat.fib j = 36 ∨ Nat.fib 23 + Nat.fib j = 144 ∨ Nat.fib 23 + Nat.fib j = 1000 ∨ Nat.fib 23 + Nat.fib j = 1600 ∨ Nat.fib 23 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n23_23
  · exact absurd h.2 n23_24
  · exact absurd h.2 n23_25
  · exact absurd h.2 n23_26
  · exact absurd h.2 n23_27
  · exact absurd h.2 n23_28
  · exact absurd h.2 n23_29
  · exact absurd h.2 n23_30
  · exact absurd h.2 n23_31
  · exact absurd h.2 n23_32
  · exact absurd h.2 n23_33
  · exact absurd h.2 n23_34
  · exact absurd h.2 n23_35
  · exact absurd h.2 n23_36
theorem row24 : ∀ j : ℕ, 24 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 24 + Nat.fib j) →
    Nat.fib 24 + Nat.fib j = 1 ∨ Nat.fib 24 + Nat.fib j = 4 ∨ Nat.fib 24 + Nat.fib j = 8 ∨ Nat.fib 24 + Nat.fib j = 9 ∨ Nat.fib 24 + Nat.fib j = 16 ∨ Nat.fib 24 + Nat.fib j = 36 ∨ Nat.fib 24 + Nat.fib j = 144 ∨ Nat.fib 24 + Nat.fib j = 1000 ∨ Nat.fib 24 + Nat.fib j = 1600 ∨ Nat.fib 24 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n24_24
  · exact absurd h.2 n24_25
  · exact absurd h.2 n24_26
  · exact absurd h.2 n24_27
  · exact absurd h.2 n24_28
  · exact absurd h.2 n24_29
  · exact absurd h.2 n24_30
  · exact absurd h.2 n24_31
  · exact absurd h.2 n24_32
  · exact absurd h.2 n24_33
  · exact absurd h.2 n24_34
  · exact absurd h.2 n24_35
  · exact absurd h.2 n24_36
theorem row25 : ∀ j : ℕ, 25 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 25 + Nat.fib j) →
    Nat.fib 25 + Nat.fib j = 1 ∨ Nat.fib 25 + Nat.fib j = 4 ∨ Nat.fib 25 + Nat.fib j = 8 ∨ Nat.fib 25 + Nat.fib j = 9 ∨ Nat.fib 25 + Nat.fib j = 16 ∨ Nat.fib 25 + Nat.fib j = 36 ∨ Nat.fib 25 + Nat.fib j = 144 ∨ Nat.fib 25 + Nat.fib j = 1000 ∨ Nat.fib 25 + Nat.fib j = 1600 ∨ Nat.fib 25 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n25_25
  · exact absurd h.2 n25_26
  · exact absurd h.2 n25_27
  · exact absurd h.2 n25_28
  · exact absurd h.2 n25_29
  · exact absurd h.2 n25_30
  · exact absurd h.2 n25_31
  · exact absurd h.2 n25_32
  · exact absurd h.2 n25_33
  · exact absurd h.2 n25_34
  · exact absurd h.2 n25_35
  · exact absurd h.2 n25_36
theorem row26 : ∀ j : ℕ, 26 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 26 + Nat.fib j) →
    Nat.fib 26 + Nat.fib j = 1 ∨ Nat.fib 26 + Nat.fib j = 4 ∨ Nat.fib 26 + Nat.fib j = 8 ∨ Nat.fib 26 + Nat.fib j = 9 ∨ Nat.fib 26 + Nat.fib j = 16 ∨ Nat.fib 26 + Nat.fib j = 36 ∨ Nat.fib 26 + Nat.fib j = 144 ∨ Nat.fib 26 + Nat.fib j = 1000 ∨ Nat.fib 26 + Nat.fib j = 1600 ∨ Nat.fib 26 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n26_26
  · exact absurd h.2 n26_27
  · exact absurd h.2 n26_28
  · exact absurd h.2 n26_29
  · exact absurd h.2 n26_30
  · exact absurd h.2 n26_31
  · exact absurd h.2 n26_32
  · exact absurd h.2 n26_33
  · exact absurd h.2 n26_34
  · exact absurd h.2 n26_35
  · exact absurd h.2 n26_36
theorem row27 : ∀ j : ℕ, 27 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 27 + Nat.fib j) →
    Nat.fib 27 + Nat.fib j = 1 ∨ Nat.fib 27 + Nat.fib j = 4 ∨ Nat.fib 27 + Nat.fib j = 8 ∨ Nat.fib 27 + Nat.fib j = 9 ∨ Nat.fib 27 + Nat.fib j = 16 ∨ Nat.fib 27 + Nat.fib j = 36 ∨ Nat.fib 27 + Nat.fib j = 144 ∨ Nat.fib 27 + Nat.fib j = 1000 ∨ Nat.fib 27 + Nat.fib j = 1600 ∨ Nat.fib 27 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n27_27
  · exact absurd h.2 n27_28
  · exact absurd h.2 n27_29
  · exact absurd h.2 n27_30
  · exact absurd h.2 n27_31
  · exact absurd h.2 n27_32
  · exact absurd h.2 n27_33
  · exact absurd h.2 n27_34
  · exact absurd h.2 n27_35
  · exact absurd h.2 n27_36
theorem row28 : ∀ j : ℕ, 28 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 28 + Nat.fib j) →
    Nat.fib 28 + Nat.fib j = 1 ∨ Nat.fib 28 + Nat.fib j = 4 ∨ Nat.fib 28 + Nat.fib j = 8 ∨ Nat.fib 28 + Nat.fib j = 9 ∨ Nat.fib 28 + Nat.fib j = 16 ∨ Nat.fib 28 + Nat.fib j = 36 ∨ Nat.fib 28 + Nat.fib j = 144 ∨ Nat.fib 28 + Nat.fib j = 1000 ∨ Nat.fib 28 + Nat.fib j = 1600 ∨ Nat.fib 28 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n28_28
  · exact absurd h.2 n28_29
  · exact absurd h.2 n28_30
  · exact absurd h.2 n28_31
  · exact absurd h.2 n28_32
  · exact absurd h.2 n28_33
  · exact absurd h.2 n28_34
  · exact absurd h.2 n28_35
  · exact absurd h.2 n28_36
theorem row29 : ∀ j : ℕ, 29 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 29 + Nat.fib j) →
    Nat.fib 29 + Nat.fib j = 1 ∨ Nat.fib 29 + Nat.fib j = 4 ∨ Nat.fib 29 + Nat.fib j = 8 ∨ Nat.fib 29 + Nat.fib j = 9 ∨ Nat.fib 29 + Nat.fib j = 16 ∨ Nat.fib 29 + Nat.fib j = 36 ∨ Nat.fib 29 + Nat.fib j = 144 ∨ Nat.fib 29 + Nat.fib j = 1000 ∨ Nat.fib 29 + Nat.fib j = 1600 ∨ Nat.fib 29 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n29_29
  · exact absurd h.2 n29_30
  · exact absurd h.2 n29_31
  · exact absurd h.2 n29_32
  · exact absurd h.2 n29_33
  · exact absurd h.2 n29_34
  · exact absurd h.2 n29_35
  · exact absurd h.2 n29_36
theorem row30 : ∀ j : ℕ, 30 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 30 + Nat.fib j) →
    Nat.fib 30 + Nat.fib j = 1 ∨ Nat.fib 30 + Nat.fib j = 4 ∨ Nat.fib 30 + Nat.fib j = 8 ∨ Nat.fib 30 + Nat.fib j = 9 ∨ Nat.fib 30 + Nat.fib j = 16 ∨ Nat.fib 30 + Nat.fib j = 36 ∨ Nat.fib 30 + Nat.fib j = 144 ∨ Nat.fib 30 + Nat.fib j = 1000 ∨ Nat.fib 30 + Nat.fib j = 1600 ∨ Nat.fib 30 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n30_30
  · exact absurd h.2 n30_31
  · exact absurd h.2 n30_32
  · exact absurd h.2 n30_33
  · exact absurd h.2 n30_34
  · exact absurd h.2 n30_35
  · exact absurd h.2 n30_36
theorem row31 : ∀ j : ℕ, 31 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 31 + Nat.fib j) →
    Nat.fib 31 + Nat.fib j = 1 ∨ Nat.fib 31 + Nat.fib j = 4 ∨ Nat.fib 31 + Nat.fib j = 8 ∨ Nat.fib 31 + Nat.fib j = 9 ∨ Nat.fib 31 + Nat.fib j = 16 ∨ Nat.fib 31 + Nat.fib j = 36 ∨ Nat.fib 31 + Nat.fib j = 144 ∨ Nat.fib 31 + Nat.fib j = 1000 ∨ Nat.fib 31 + Nat.fib j = 1600 ∨ Nat.fib 31 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n31_31
  · exact absurd h.2 n31_32
  · exact absurd h.2 n31_33
  · exact absurd h.2 n31_34
  · exact absurd h.2 n31_35
  · exact absurd h.2 n31_36
theorem row32 : ∀ j : ℕ, 32 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 32 + Nat.fib j) →
    Nat.fib 32 + Nat.fib j = 1 ∨ Nat.fib 32 + Nat.fib j = 4 ∨ Nat.fib 32 + Nat.fib j = 8 ∨ Nat.fib 32 + Nat.fib j = 9 ∨ Nat.fib 32 + Nat.fib j = 16 ∨ Nat.fib 32 + Nat.fib j = 36 ∨ Nat.fib 32 + Nat.fib j = 144 ∨ Nat.fib 32 + Nat.fib j = 1000 ∨ Nat.fib 32 + Nat.fib j = 1600 ∨ Nat.fib 32 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n32_32
  · exact absurd h.2 n32_33
  · exact absurd h.2 n32_34
  · exact absurd h.2 n32_35
  · exact absurd h.2 n32_36
theorem row33 : ∀ j : ℕ, 33 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 33 + Nat.fib j) →
    Nat.fib 33 + Nat.fib j = 1 ∨ Nat.fib 33 + Nat.fib j = 4 ∨ Nat.fib 33 + Nat.fib j = 8 ∨ Nat.fib 33 + Nat.fib j = 9 ∨ Nat.fib 33 + Nat.fib j = 16 ∨ Nat.fib 33 + Nat.fib j = 36 ∨ Nat.fib 33 + Nat.fib j = 144 ∨ Nat.fib 33 + Nat.fib j = 1000 ∨ Nat.fib 33 + Nat.fib j = 1600 ∨ Nat.fib 33 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n33_33
  · exact absurd h.2 n33_34
  · exact absurd h.2 n33_35
  · exact absurd h.2 n33_36
theorem row34 : ∀ j : ℕ, 34 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 34 + Nat.fib j) →
    Nat.fib 34 + Nat.fib j = 1 ∨ Nat.fib 34 + Nat.fib j = 4 ∨ Nat.fib 34 + Nat.fib j = 8 ∨ Nat.fib 34 + Nat.fib j = 9 ∨ Nat.fib 34 + Nat.fib j = 16 ∨ Nat.fib 34 + Nat.fib j = 36 ∨ Nat.fib 34 + Nat.fib j = 144 ∨ Nat.fib 34 + Nat.fib j = 1000 ∨ Nat.fib 34 + Nat.fib j = 1600 ∨ Nat.fib 34 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n34_34
  · exact absurd h.2 n34_35
  · exact absurd h.2 n34_36
theorem row35 : ∀ j : ℕ, 35 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 35 + Nat.fib j) →
    Nat.fib 35 + Nat.fib j = 1 ∨ Nat.fib 35 + Nat.fib j = 4 ∨ Nat.fib 35 + Nat.fib j = 8 ∨ Nat.fib 35 + Nat.fib j = 9 ∨ Nat.fib 35 + Nat.fib j = 16 ∨ Nat.fib 35 + Nat.fib j = 36 ∨ Nat.fib 35 + Nat.fib j = 144 ∨ Nat.fib 35 + Nat.fib j = 1000 ∨ Nat.fib 35 + Nat.fib j = 1600 ∨ Nat.fib 35 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n35_35
  · exact absurd h.2 n35_36
theorem row36 : ∀ j : ℕ, 36 ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib 36 + Nat.fib j) →
    Nat.fib 36 + Nat.fib j = 1 ∨ Nat.fib 36 + Nat.fib j = 4 ∨ Nat.fib 36 + Nat.fib j = 8 ∨ Nat.fib 36 + Nat.fib j = 9 ∨ Nat.fib 36 + Nat.fib j = 16 ∨ Nat.fib 36 + Nat.fib j = 36 ∨ Nat.fib 36 + Nat.fib j = 144 ∨ Nat.fib 36 + Nat.fib j = 1000 ∨ Nat.fib 36 + Nat.fib j = 1600 ∨ Nat.fib 36 + Nat.fib j = 14930496 := by
  intro j h1 h2 h
  interval_cases j
  · exact absurd h.2 n36_36

theorem fin : ∀ i j : ℕ, i ≤ j → j ≤ 36 → IsPerfectPower (Nat.fib i + Nat.fib j) →
    Nat.fib i + Nat.fib j = 1 ∨ Nat.fib i + Nat.fib j = 4 ∨ Nat.fib i + Nat.fib j = 8 ∨ Nat.fib i + Nat.fib j = 9 ∨ Nat.fib i + Nat.fib j = 16 ∨ Nat.fib i + Nat.fib j = 36 ∨ Nat.fib i + Nat.fib j = 144 ∨ Nat.fib i + Nat.fib j = 1000 ∨ Nat.fib i + Nat.fib j = 1600 ∨ Nat.fib i + Nat.fib j = 14930496 := by
  intro i j hij hj h
  have hi : i ≤ 36 := by omega
  interval_cases i
  · exact row0 j hij hj h
  · exact row1 j hij hj h
  · exact row2 j hij hj h
  · exact row3 j hij hj h
  · exact row4 j hij hj h
  · exact row5 j hij hj h
  · exact row6 j hij hj h
  · exact row7 j hij hj h
  · exact row8 j hij hj h
  · exact row9 j hij hj h
  · exact row10 j hij hj h
  · exact row11 j hij hj h
  · exact row12 j hij hj h
  · exact row13 j hij hj h
  · exact row14 j hij hj h
  · exact row15 j hij hj h
  · exact row16 j hij hj h
  · exact row17 j hij hj h
  · exact row18 j hij hj h
  · exact row19 j hij hj h
  · exact row20 j hij hj h
  · exact row21 j hij hj h
  · exact row22 j hij hj h
  · exact row23 j hij hj h
  · exact row24 j hij hj h
  · exact row25 j hij hj h
  · exact row26 j hij hj h
  · exact row27 j hij hj h
  · exact row28 j hij hj h
  · exact row29 j hij hj h
  · exact row30 j hij hj h
  · exact row31 j hij hj h
  · exact row32 j hij hj h
  · exact row33 j hij hj h
  · exact row34 j hij hj h
  · exact row35 j hij hj h
  · exact row36 j hij hj h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a272575.main := by
  intro h1 h2 h3
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpp, i, j, rfl⟩
    obtain ⟨hpos, a, b, hb, hab⟩ := hpp
    have hbd : i ≤ 36 ∧ j ≤ 36 := by
      by_cases hpar : i % 2 = j % 2
      · exact h1 i j a b hpar hb hpos hab
      · rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [Nat.fib_zero, Nat.zero_add] at hab hpos
          have := h2 j a b hb hpos hab
          omega
        · rcases Nat.eq_zero_or_pos j with rfl | hj
          · rw [Nat.fib_zero, Nat.add_zero] at hab hpos
            have := h2 i a b hb hpos hab
            omega
          · exact h3 i j a b hpar hi hj hb hab
    rcases Nat.le_total i j with hij | hij
    · exact fin i j hij hbd.2 ⟨hpos, a, b, hb, hab⟩
    · have hc : Nat.fib i + Nat.fib j = Nat.fib j + Nat.fib i := Nat.add_comm _ _
      rw [hc]
      exact fin j i hij hbd.1 ⟨by omega, a, b, hb, by omega⟩
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨by norm_num, 1, 2, by norm_num, by norm_num⟩, 1, 0, by rw [v1, v0]⟩
    · exact ⟨⟨by norm_num, 2, 2, by norm_num, by norm_num⟩, 3, 3, by rw [v3]⟩
    · exact ⟨⟨by norm_num, 2, 3, by norm_num, by norm_num⟩, 5, 4, by rw [v5, v4]⟩
    · exact ⟨⟨by norm_num, 3, 2, by norm_num, by norm_num⟩, 6, 1, by rw [v6, v1]⟩
    · exact ⟨⟨by norm_num, 4, 2, by norm_num, by norm_num⟩, 6, 6, by rw [v6]⟩
    · exact ⟨⟨by norm_num, 6, 2, by norm_num, by norm_num⟩, 9, 3, by rw [v9, v3]⟩
    · exact ⟨⟨by norm_num, 12, 2, by norm_num, by norm_num⟩, 11, 10, by rw [v11, v10]⟩
    · exact ⟨⟨by norm_num, 10, 3, by norm_num, by norm_num⟩, 16, 7, by rw [v16, v7]⟩
    · exact ⟨⟨by norm_num, 40, 2, by norm_num, by norm_num⟩, 17, 4, by rw [v17, v4]⟩
    · exact ⟨⟨by norm_num, 3864, 2, by norm_num, by norm_num⟩, 36, 12, by rw [v36, v12]⟩

end OMA.R_oeis_a272575_R1
