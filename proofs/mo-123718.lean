import OMAStatements.S_mo_123718

open OMA.S_mo_123718

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_123718.main := by
  have c a b (h : b ≠ 0) : Nat.Coprime (2 ^ a) (2 ^ b - 1) := .pow_left _ (Nat.coprime_two_left.2 (mersenne_odd.2 h))
  -- Euclid's theorem on perfect numbers
  have p n (hn : 1 ≤ n) (hp : Nat.Prime (2 ^ (2 * n - 1) - 1)) : Nat.Perfect (kmPrefactor n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change Nat.Prime (2 ^ (2 * k + 1) - 1) at hp
    change Nat.Perfect (2 ^ (2 * k) * (2 ^ (2 * k + 1) - 1))
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by have := hp.pos; positivity), (c _ _ (by simp)).sum_divisors_mul,
      hp.sum_divisors, Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl, Nat.div_one, Nat.sub_add_cancel Nat.one_le_two_pow]
    ring
  refine ⟨?_, ?_, ?_, fun n hn => ⟨.mul_right (.mul_right (pow_dvd_pow 2 (by omega : 2 ≤ _)) _) _, .mul_right (.mul_left dvd_rfl _) _, c _ _ (by omega),
    Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega : 2 ≤ _)) (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega : 3 ≤ _)) 1)⟩,
    p, p 2 (by simp) (by norm_num), p 3 (by simp) (by norm_num), p 4 (by simp) (by norm_num)⟩ <;>
  norm_num [bPOrder, kmPrefactor, jOrder, bernoulli, bernoulli'_def 5, bernoulli'_def 6, bernoulli'_def 7, bernoulli'_def 8,
    bernoulli'_def 9, bernoulli'_def 10, bernoulli'_def 11, bernoulli'_def 12, Finset.sum_range_succ, Nat.choose] <;> decide
