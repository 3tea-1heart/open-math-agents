import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H1_R1

-- Step AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R4.H1.R1.H1:
-- for each odd k in [5, 305] not divisible by 3 a lemma c<k> computes σ 1 (k ^ 2) from the factorization of
-- k ^ 2 (multiplicativity and the prime-power formula), after which both conclusions are numeric checks.

private theorem c5 : 4 ∣ ArithmeticFunction.sigma 1 (5 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (5 ^ 2) = 4 * 5 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (5 ^ 2) = 31 := by
    rw [show (5 : ℕ) ^ 2 = 5 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c7 : 4 ∣ ArithmeticFunction.sigma 1 (7 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (7 ^ 2) = 4 * 7 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (7 ^ 2) = 57 := by
    rw [show (7 : ℕ) ^ 2 = 7 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c11 : 4 ∣ ArithmeticFunction.sigma 1 (11 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (11 ^ 2) = 4 * 11 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (11 ^ 2) = 133 := by
    rw [show (11 : ℕ) ^ 2 = 11 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c13 : 4 ∣ ArithmeticFunction.sigma 1 (13 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (13 ^ 2) = 4 * 13 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (13 ^ 2) = 183 := by
    rw [show (13 : ℕ) ^ 2 = 13 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c17 : 4 ∣ ArithmeticFunction.sigma 1 (17 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (17 ^ 2) = 4 * 17 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (17 ^ 2) = 307 := by
    rw [show (17 : ℕ) ^ 2 = 17 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c19 : 4 ∣ ArithmeticFunction.sigma 1 (19 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (19 ^ 2) = 4 * 19 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (19 ^ 2) = 381 := by
    rw [show (19 : ℕ) ^ 2 = 19 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c23 : 4 ∣ ArithmeticFunction.sigma 1 (23 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (23 ^ 2) = 4 * 23 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (23 ^ 2) = 553 := by
    rw [show (23 : ℕ) ^ 2 = 23 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c25 : 4 ∣ ArithmeticFunction.sigma 1 (25 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (25 ^ 2) = 4 * 25 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (25 ^ 2) = 781 := by
    rw [show (25 : ℕ) ^ 2 = 5 ^ 4 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c29 : 4 ∣ ArithmeticFunction.sigma 1 (29 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (29 ^ 2) = 4 * 29 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (29 ^ 2) = 871 := by
    rw [show (29 : ℕ) ^ 2 = 29 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c31 : 4 ∣ ArithmeticFunction.sigma 1 (31 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (31 ^ 2) = 4 * 31 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (31 ^ 2) = 993 := by
    rw [show (31 : ℕ) ^ 2 = 31 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c35 : 4 ∣ ArithmeticFunction.sigma 1 (35 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (35 ^ 2) = 4 * 35 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (35 ^ 2) = 1767 := by
    rw [show (35 : ℕ) ^ 2 = 5 ^ 2 * 7 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c37 : 4 ∣ ArithmeticFunction.sigma 1 (37 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (37 ^ 2) = 4 * 37 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (37 ^ 2) = 1407 := by
    rw [show (37 : ℕ) ^ 2 = 37 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c41 : 4 ∣ ArithmeticFunction.sigma 1 (41 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (41 ^ 2) = 4 * 41 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (41 ^ 2) = 1723 := by
    rw [show (41 : ℕ) ^ 2 = 41 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c43 : 4 ∣ ArithmeticFunction.sigma 1 (43 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (43 ^ 2) = 4 * 43 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (43 ^ 2) = 1893 := by
    rw [show (43 : ℕ) ^ 2 = 43 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c47 : 4 ∣ ArithmeticFunction.sigma 1 (47 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (47 ^ 2) = 4 * 47 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (47 ^ 2) = 2257 := by
    rw [show (47 : ℕ) ^ 2 = 47 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c49 : 4 ∣ ArithmeticFunction.sigma 1 (49 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (49 ^ 2) = 4 * 49 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (49 ^ 2) = 2801 := by
    rw [show (49 : ℕ) ^ 2 = 7 ^ 4 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c53 : 4 ∣ ArithmeticFunction.sigma 1 (53 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (53 ^ 2) = 4 * 53 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (53 ^ 2) = 2863 := by
    rw [show (53 : ℕ) ^ 2 = 53 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c55 : 4 ∣ ArithmeticFunction.sigma 1 (55 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (55 ^ 2) = 4 * 55 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (55 ^ 2) = 4123 := by
    rw [show (55 : ℕ) ^ 2 = 5 ^ 2 * 11 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c59 : 4 ∣ ArithmeticFunction.sigma 1 (59 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (59 ^ 2) = 4 * 59 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (59 ^ 2) = 3541 := by
    rw [show (59 : ℕ) ^ 2 = 59 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c61 : 4 ∣ ArithmeticFunction.sigma 1 (61 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (61 ^ 2) = 4 * 61 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (61 ^ 2) = 3783 := by
    rw [show (61 : ℕ) ^ 2 = 61 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c65 : 4 ∣ ArithmeticFunction.sigma 1 (65 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (65 ^ 2) = 4 * 65 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (65 ^ 2) = 5673 := by
    rw [show (65 : ℕ) ^ 2 = 5 ^ 2 * 13 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c67 : 4 ∣ ArithmeticFunction.sigma 1 (67 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (67 ^ 2) = 4 * 67 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (67 ^ 2) = 4557 := by
    rw [show (67 : ℕ) ^ 2 = 67 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c71 : 4 ∣ ArithmeticFunction.sigma 1 (71 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (71 ^ 2) = 4 * 71 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (71 ^ 2) = 5113 := by
    rw [show (71 : ℕ) ^ 2 = 71 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c73 : 4 ∣ ArithmeticFunction.sigma 1 (73 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (73 ^ 2) = 4 * 73 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (73 ^ 2) = 5403 := by
    rw [show (73 : ℕ) ^ 2 = 73 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c77 : 4 ∣ ArithmeticFunction.sigma 1 (77 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (77 ^ 2) = 4 * 77 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (77 ^ 2) = 7581 := by
    rw [show (77 : ℕ) ^ 2 = 7 ^ 2 * 11 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c79 : 4 ∣ ArithmeticFunction.sigma 1 (79 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (79 ^ 2) = 4 * 79 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (79 ^ 2) = 6321 := by
    rw [show (79 : ℕ) ^ 2 = 79 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c83 : 4 ∣ ArithmeticFunction.sigma 1 (83 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (83 ^ 2) = 4 * 83 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (83 ^ 2) = 6973 := by
    rw [show (83 : ℕ) ^ 2 = 83 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c85 : 4 ∣ ArithmeticFunction.sigma 1 (85 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (85 ^ 2) = 4 * 85 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (85 ^ 2) = 9517 := by
    rw [show (85 : ℕ) ^ 2 = 5 ^ 2 * 17 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c89 : 4 ∣ ArithmeticFunction.sigma 1 (89 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (89 ^ 2) = 4 * 89 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (89 ^ 2) = 8011 := by
    rw [show (89 : ℕ) ^ 2 = 89 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c91 : 4 ∣ ArithmeticFunction.sigma 1 (91 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (91 ^ 2) = 4 * 91 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (91 ^ 2) = 10431 := by
    rw [show (91 : ℕ) ^ 2 = 7 ^ 2 * 13 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c95 : 4 ∣ ArithmeticFunction.sigma 1 (95 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (95 ^ 2) = 4 * 95 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (95 ^ 2) = 11811 := by
    rw [show (95 : ℕ) ^ 2 = 5 ^ 2 * 19 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c97 : 4 ∣ ArithmeticFunction.sigma 1 (97 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (97 ^ 2) = 4 * 97 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (97 ^ 2) = 9507 := by
    rw [show (97 : ℕ) ^ 2 = 97 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c101 : 4 ∣ ArithmeticFunction.sigma 1 (101 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (101 ^ 2) = 4 * 101 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (101 ^ 2) = 10303 := by
    rw [show (101 : ℕ) ^ 2 = 101 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c103 : 4 ∣ ArithmeticFunction.sigma 1 (103 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (103 ^ 2) = 4 * 103 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (103 ^ 2) = 10713 := by
    rw [show (103 : ℕ) ^ 2 = 103 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c107 : 4 ∣ ArithmeticFunction.sigma 1 (107 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (107 ^ 2) = 4 * 107 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (107 ^ 2) = 11557 := by
    rw [show (107 : ℕ) ^ 2 = 107 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c109 : 4 ∣ ArithmeticFunction.sigma 1 (109 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (109 ^ 2) = 4 * 109 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (109 ^ 2) = 11991 := by
    rw [show (109 : ℕ) ^ 2 = 109 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c113 : 4 ∣ ArithmeticFunction.sigma 1 (113 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (113 ^ 2) = 4 * 113 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (113 ^ 2) = 12883 := by
    rw [show (113 : ℕ) ^ 2 = 113 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c115 : 4 ∣ ArithmeticFunction.sigma 1 (115 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (115 ^ 2) = 4 * 115 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (115 ^ 2) = 17143 := by
    rw [show (115 : ℕ) ^ 2 = 5 ^ 2 * 23 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c119 : 4 ∣ ArithmeticFunction.sigma 1 (119 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (119 ^ 2) = 4 * 119 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (119 ^ 2) = 17499 := by
    rw [show (119 : ℕ) ^ 2 = 7 ^ 2 * 17 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c121 : 4 ∣ ArithmeticFunction.sigma 1 (121 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (121 ^ 2) = 4 * 121 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (121 ^ 2) = 16105 := by
    rw [show (121 : ℕ) ^ 2 = 11 ^ 4 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c125 : 4 ∣ ArithmeticFunction.sigma 1 (125 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (125 ^ 2) = 4 * 125 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (125 ^ 2) = 19531 := by
    rw [show (125 : ℕ) ^ 2 = 5 ^ 6 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c127 : 4 ∣ ArithmeticFunction.sigma 1 (127 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (127 ^ 2) = 4 * 127 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (127 ^ 2) = 16257 := by
    rw [show (127 : ℕ) ^ 2 = 127 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c131 : 4 ∣ ArithmeticFunction.sigma 1 (131 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (131 ^ 2) = 4 * 131 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (131 ^ 2) = 17293 := by
    rw [show (131 : ℕ) ^ 2 = 131 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c133 : 4 ∣ ArithmeticFunction.sigma 1 (133 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (133 ^ 2) = 4 * 133 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (133 ^ 2) = 21717 := by
    rw [show (133 : ℕ) ^ 2 = 7 ^ 2 * 19 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c137 : 4 ∣ ArithmeticFunction.sigma 1 (137 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (137 ^ 2) = 4 * 137 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (137 ^ 2) = 18907 := by
    rw [show (137 : ℕ) ^ 2 = 137 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c139 : 4 ∣ ArithmeticFunction.sigma 1 (139 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (139 ^ 2) = 4 * 139 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (139 ^ 2) = 19461 := by
    rw [show (139 : ℕ) ^ 2 = 139 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c143 : 4 ∣ ArithmeticFunction.sigma 1 (143 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (143 ^ 2) = 4 * 143 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (143 ^ 2) = 24339 := by
    rw [show (143 : ℕ) ^ 2 = 11 ^ 2 * 13 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c145 : 4 ∣ ArithmeticFunction.sigma 1 (145 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (145 ^ 2) = 4 * 145 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (145 ^ 2) = 27001 := by
    rw [show (145 : ℕ) ^ 2 = 5 ^ 2 * 29 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c149 : 4 ∣ ArithmeticFunction.sigma 1 (149 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (149 ^ 2) = 4 * 149 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (149 ^ 2) = 22351 := by
    rw [show (149 : ℕ) ^ 2 = 149 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c151 : 4 ∣ ArithmeticFunction.sigma 1 (151 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (151 ^ 2) = 4 * 151 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (151 ^ 2) = 22953 := by
    rw [show (151 : ℕ) ^ 2 = 151 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c155 : 4 ∣ ArithmeticFunction.sigma 1 (155 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (155 ^ 2) = 4 * 155 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (155 ^ 2) = 30783 := by
    rw [show (155 : ℕ) ^ 2 = 5 ^ 2 * 31 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c157 : 4 ∣ ArithmeticFunction.sigma 1 (157 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (157 ^ 2) = 4 * 157 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (157 ^ 2) = 24807 := by
    rw [show (157 : ℕ) ^ 2 = 157 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c161 : 4 ∣ ArithmeticFunction.sigma 1 (161 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (161 ^ 2) = 4 * 161 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (161 ^ 2) = 31521 := by
    rw [show (161 : ℕ) ^ 2 = 7 ^ 2 * 23 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c163 : 4 ∣ ArithmeticFunction.sigma 1 (163 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (163 ^ 2) = 4 * 163 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (163 ^ 2) = 26733 := by
    rw [show (163 : ℕ) ^ 2 = 163 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c167 : 4 ∣ ArithmeticFunction.sigma 1 (167 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (167 ^ 2) = 4 * 167 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (167 ^ 2) = 28057 := by
    rw [show (167 : ℕ) ^ 2 = 167 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c169 : 4 ∣ ArithmeticFunction.sigma 1 (169 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (169 ^ 2) = 4 * 169 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (169 ^ 2) = 30941 := by
    rw [show (169 : ℕ) ^ 2 = 13 ^ 4 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c173 : 4 ∣ ArithmeticFunction.sigma 1 (173 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (173 ^ 2) = 4 * 173 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (173 ^ 2) = 30103 := by
    rw [show (173 : ℕ) ^ 2 = 173 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c175 : 4 ∣ ArithmeticFunction.sigma 1 (175 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (175 ^ 2) = 4 * 175 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (175 ^ 2) = 44517 := by
    rw [show (175 : ℕ) ^ 2 = 5 ^ 4 * 7 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c179 : 4 ∣ ArithmeticFunction.sigma 1 (179 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (179 ^ 2) = 4 * 179 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (179 ^ 2) = 32221 := by
    rw [show (179 : ℕ) ^ 2 = 179 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c181 : 4 ∣ ArithmeticFunction.sigma 1 (181 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (181 ^ 2) = 4 * 181 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (181 ^ 2) = 32943 := by
    rw [show (181 : ℕ) ^ 2 = 181 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c185 : 4 ∣ ArithmeticFunction.sigma 1 (185 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (185 ^ 2) = 4 * 185 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (185 ^ 2) = 43617 := by
    rw [show (185 : ℕ) ^ 2 = 5 ^ 2 * 37 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c187 : 4 ∣ ArithmeticFunction.sigma 1 (187 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (187 ^ 2) = 4 * 187 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (187 ^ 2) = 40831 := by
    rw [show (187 : ℕ) ^ 2 = 11 ^ 2 * 17 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c191 : 4 ∣ ArithmeticFunction.sigma 1 (191 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (191 ^ 2) = 4 * 191 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (191 ^ 2) = 36673 := by
    rw [show (191 : ℕ) ^ 2 = 191 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c193 : 4 ∣ ArithmeticFunction.sigma 1 (193 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (193 ^ 2) = 4 * 193 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (193 ^ 2) = 37443 := by
    rw [show (193 : ℕ) ^ 2 = 193 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c197 : 4 ∣ ArithmeticFunction.sigma 1 (197 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (197 ^ 2) = 4 * 197 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (197 ^ 2) = 39007 := by
    rw [show (197 : ℕ) ^ 2 = 197 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c199 : 4 ∣ ArithmeticFunction.sigma 1 (199 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (199 ^ 2) = 4 * 199 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (199 ^ 2) = 39801 := by
    rw [show (199 : ℕ) ^ 2 = 199 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c203 : 4 ∣ ArithmeticFunction.sigma 1 (203 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (203 ^ 2) = 4 * 203 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (203 ^ 2) = 49647 := by
    rw [show (203 : ℕ) ^ 2 = 7 ^ 2 * 29 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c205 : 4 ∣ ArithmeticFunction.sigma 1 (205 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (205 ^ 2) = 4 * 205 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (205 ^ 2) = 53413 := by
    rw [show (205 : ℕ) ^ 2 = 5 ^ 2 * 41 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c209 : 4 ∣ ArithmeticFunction.sigma 1 (209 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (209 ^ 2) = 4 * 209 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (209 ^ 2) = 50673 := by
    rw [show (209 : ℕ) ^ 2 = 11 ^ 2 * 19 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c211 : 4 ∣ ArithmeticFunction.sigma 1 (211 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (211 ^ 2) = 4 * 211 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (211 ^ 2) = 44733 := by
    rw [show (211 : ℕ) ^ 2 = 211 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c215 : 4 ∣ ArithmeticFunction.sigma 1 (215 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (215 ^ 2) = 4 * 215 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (215 ^ 2) = 58683 := by
    rw [show (215 : ℕ) ^ 2 = 5 ^ 2 * 43 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c217 : 4 ∣ ArithmeticFunction.sigma 1 (217 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (217 ^ 2) = 4 * 217 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (217 ^ 2) = 56601 := by
    rw [show (217 : ℕ) ^ 2 = 7 ^ 2 * 31 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c221 : 4 ∣ ArithmeticFunction.sigma 1 (221 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (221 ^ 2) = 4 * 221 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (221 ^ 2) = 56181 := by
    rw [show (221 : ℕ) ^ 2 = 13 ^ 2 * 17 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c223 : 4 ∣ ArithmeticFunction.sigma 1 (223 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (223 ^ 2) = 4 * 223 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (223 ^ 2) = 49953 := by
    rw [show (223 : ℕ) ^ 2 = 223 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c227 : 4 ∣ ArithmeticFunction.sigma 1 (227 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (227 ^ 2) = 4 * 227 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (227 ^ 2) = 51757 := by
    rw [show (227 : ℕ) ^ 2 = 227 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c229 : 4 ∣ ArithmeticFunction.sigma 1 (229 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (229 ^ 2) = 4 * 229 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (229 ^ 2) = 52671 := by
    rw [show (229 : ℕ) ^ 2 = 229 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c233 : 4 ∣ ArithmeticFunction.sigma 1 (233 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (233 ^ 2) = 4 * 233 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (233 ^ 2) = 54523 := by
    rw [show (233 : ℕ) ^ 2 = 233 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c235 : 4 ∣ ArithmeticFunction.sigma 1 (235 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (235 ^ 2) = 4 * 235 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (235 ^ 2) = 69967 := by
    rw [show (235 : ℕ) ^ 2 = 5 ^ 2 * 47 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c239 : 4 ∣ ArithmeticFunction.sigma 1 (239 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (239 ^ 2) = 4 * 239 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (239 ^ 2) = 57361 := by
    rw [show (239 : ℕ) ^ 2 = 239 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c241 : 4 ∣ ArithmeticFunction.sigma 1 (241 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (241 ^ 2) = 4 * 241 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (241 ^ 2) = 58323 := by
    rw [show (241 : ℕ) ^ 2 = 241 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c245 : 4 ∣ ArithmeticFunction.sigma 1 (245 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (245 ^ 2) = 4 * 245 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (245 ^ 2) = 86831 := by
    rw [show (245 : ℕ) ^ 2 = 5 ^ 2 * 7 ^ 4 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c247 : 4 ∣ ArithmeticFunction.sigma 1 (247 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (247 ^ 2) = 4 * 247 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (247 ^ 2) = 69723 := by
    rw [show (247 : ℕ) ^ 2 = 13 ^ 2 * 19 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c251 : 4 ∣ ArithmeticFunction.sigma 1 (251 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (251 ^ 2) = 4 * 251 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (251 ^ 2) = 63253 := by
    rw [show (251 : ℕ) ^ 2 = 251 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c253 : 4 ∣ ArithmeticFunction.sigma 1 (253 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (253 ^ 2) = 4 * 253 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (253 ^ 2) = 73549 := by
    rw [show (253 : ℕ) ^ 2 = 11 ^ 2 * 23 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c257 : 4 ∣ ArithmeticFunction.sigma 1 (257 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (257 ^ 2) = 4 * 257 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (257 ^ 2) = 66307 := by
    rw [show (257 : ℕ) ^ 2 = 257 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c259 : 4 ∣ ArithmeticFunction.sigma 1 (259 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (259 ^ 2) = 4 * 259 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (259 ^ 2) = 80199 := by
    rw [show (259 : ℕ) ^ 2 = 7 ^ 2 * 37 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c263 : 4 ∣ ArithmeticFunction.sigma 1 (263 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (263 ^ 2) = 4 * 263 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (263 ^ 2) = 69433 := by
    rw [show (263 : ℕ) ^ 2 = 263 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c265 : 4 ∣ ArithmeticFunction.sigma 1 (265 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (265 ^ 2) = 4 * 265 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (265 ^ 2) = 88753 := by
    rw [show (265 : ℕ) ^ 2 = 5 ^ 2 * 53 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c269 : 4 ∣ ArithmeticFunction.sigma 1 (269 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (269 ^ 2) = 4 * 269 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (269 ^ 2) = 72631 := by
    rw [show (269 : ℕ) ^ 2 = 269 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c271 : 4 ∣ ArithmeticFunction.sigma 1 (271 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (271 ^ 2) = 4 * 271 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (271 ^ 2) = 73713 := by
    rw [show (271 : ℕ) ^ 2 = 271 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c275 : 4 ∣ ArithmeticFunction.sigma 1 (275 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (275 ^ 2) = 4 * 275 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (275 ^ 2) = 103873 := by
    rw [show (275 : ℕ) ^ 2 = 5 ^ 4 * 11 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c277 : 4 ∣ ArithmeticFunction.sigma 1 (277 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (277 ^ 2) = 4 * 277 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (277 ^ 2) = 77007 := by
    rw [show (277 : ℕ) ^ 2 = 277 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c281 : 4 ∣ ArithmeticFunction.sigma 1 (281 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (281 ^ 2) = 4 * 281 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (281 ^ 2) = 79243 := by
    rw [show (281 : ℕ) ^ 2 = 281 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c283 : 4 ∣ ArithmeticFunction.sigma 1 (283 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (283 ^ 2) = 4 * 283 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (283 ^ 2) = 80373 := by
    rw [show (283 : ℕ) ^ 2 = 283 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c287 : 4 ∣ ArithmeticFunction.sigma 1 (287 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (287 ^ 2) = 4 * 287 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (287 ^ 2) = 98211 := by
    rw [show (287 : ℕ) ^ 2 = 7 ^ 2 * 41 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c289 : 4 ∣ ArithmeticFunction.sigma 1 (289 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (289 ^ 2) = 4 * 289 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (289 ^ 2) = 88741 := by
    rw [show (289 : ℕ) ^ 2 = 17 ^ 4 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c293 : 4 ∣ ArithmeticFunction.sigma 1 (293 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (293 ^ 2) = 4 * 293 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (293 ^ 2) = 86143 := by
    rw [show (293 : ℕ) ^ 2 = 293 ^ 2 from by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c295 : 4 ∣ ArithmeticFunction.sigma 1 (295 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (295 ^ 2) = 4 * 295 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (295 ^ 2) = 109771 := by
    rw [show (295 : ℕ) ^ 2 = 5 ^ 2 * 59 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c299 : 4 ∣ ArithmeticFunction.sigma 1 (299 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (299 ^ 2) = 4 * 299 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (299 ^ 2) = 101199 := by
    rw [show (299 : ℕ) ^ 2 = 13 ^ 2 * 23 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c301 : 4 ∣ ArithmeticFunction.sigma 1 (301 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (301 ^ 2) = 4 * 301 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (301 ^ 2) = 107901 := by
    rw [show (301 : ℕ) ^ 2 = 7 ^ 2 * 43 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

private theorem c305 : 4 ∣ ArithmeticFunction.sigma 1 (305 ^ 2) - 1 → ¬ (1 + 3 * ArithmeticFunction.sigma 1 (305 ^ 2) = 4 * 305 ^ 2) := by
  have hs : ArithmeticFunction.sigma 1 (305 ^ 2) = 117273 := by
    rw [show (305 : ℕ) ^ 2 = 5 ^ 2 * 61 ^ 2 from by norm_num, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hs]
  norm_num

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H1_R1.H1 := by
  intro k h1 h2 h3 h4
  interval_cases k
  · exact c5
  · exact absurd h3 (by decide)
  · exact c7
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c11
  · exact absurd h3 (by decide)
  · exact c13
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c17
  · exact absurd h3 (by decide)
  · exact c19
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c23
  · exact absurd h3 (by decide)
  · exact c25
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c29
  · exact absurd h3 (by decide)
  · exact c31
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c35
  · exact absurd h3 (by decide)
  · exact c37
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c41
  · exact absurd h3 (by decide)
  · exact c43
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c47
  · exact absurd h3 (by decide)
  · exact c49
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c53
  · exact absurd h3 (by decide)
  · exact c55
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c59
  · exact absurd h3 (by decide)
  · exact c61
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c65
  · exact absurd h3 (by decide)
  · exact c67
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c71
  · exact absurd h3 (by decide)
  · exact c73
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c77
  · exact absurd h3 (by decide)
  · exact c79
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c83
  · exact absurd h3 (by decide)
  · exact c85
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c89
  · exact absurd h3 (by decide)
  · exact c91
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c95
  · exact absurd h3 (by decide)
  · exact c97
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c101
  · exact absurd h3 (by decide)
  · exact c103
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c107
  · exact absurd h3 (by decide)
  · exact c109
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c113
  · exact absurd h3 (by decide)
  · exact c115
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c119
  · exact absurd h3 (by decide)
  · exact c121
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c125
  · exact absurd h3 (by decide)
  · exact c127
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c131
  · exact absurd h3 (by decide)
  · exact c133
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c137
  · exact absurd h3 (by decide)
  · exact c139
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c143
  · exact absurd h3 (by decide)
  · exact c145
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c149
  · exact absurd h3 (by decide)
  · exact c151
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c155
  · exact absurd h3 (by decide)
  · exact c157
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c161
  · exact absurd h3 (by decide)
  · exact c163
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c167
  · exact absurd h3 (by decide)
  · exact c169
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c173
  · exact absurd h3 (by decide)
  · exact c175
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c179
  · exact absurd h3 (by decide)
  · exact c181
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c185
  · exact absurd h3 (by decide)
  · exact c187
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c191
  · exact absurd h3 (by decide)
  · exact c193
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c197
  · exact absurd h3 (by decide)
  · exact c199
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c203
  · exact absurd h3 (by decide)
  · exact c205
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c209
  · exact absurd h3 (by decide)
  · exact c211
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c215
  · exact absurd h3 (by decide)
  · exact c217
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c221
  · exact absurd h3 (by decide)
  · exact c223
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c227
  · exact absurd h3 (by decide)
  · exact c229
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c233
  · exact absurd h3 (by decide)
  · exact c235
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c239
  · exact absurd h3 (by decide)
  · exact c241
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c245
  · exact absurd h3 (by decide)
  · exact c247
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c251
  · exact absurd h3 (by decide)
  · exact c253
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c257
  · exact absurd h3 (by decide)
  · exact c259
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c263
  · exact absurd h3 (by decide)
  · exact c265
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c269
  · exact absurd h3 (by decide)
  · exact c271
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c275
  · exact absurd h3 (by decide)
  · exact c277
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c281
  · exact absurd h3 (by decide)
  · exact c283
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c287
  · exact absurd h3 (by decide)
  · exact c289
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c293
  · exact absurd h3 (by decide)
  · exact c295
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c299
  · exact absurd h3 (by decide)
  · exact c301
  · exact absurd h3 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h3 (by decide)
  · exact c305
