import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R2_H2_R1

-- Step Selfridge.selfridge_conjecture.R1.H2.R2.H2.R1.H1: every odd candidate in (10000, 11000] that is ±2 mod 5
-- and no prime power has a prime factor p (exponent 0) at which 2^gcd(p-1, c-1) is not 1 mod p, or p does not
-- divide fib(gcd(p^2-1, c+1)); the factor was found by a computer search and is checked by the kernel.
-- Residues 0, 1, 4 mod 5 contradict the hypothesis, and prime powers contradict ¬ IsPrimePow.

set_option maxRecDepth 8192 in
private theorem block0 (t : ℕ) (h1 : 5000 ≤ t) (h2 : t ≤ 5099) (h3 : ¬ IsPrimePow (2 * t + 1))
    (h5 : (2 * t + 1) ≡ 2 [MOD 5] ∨ (2 * t + 1) ≡ 3 [MOD 5]) :
    ∃ prime exponent : ℕ, prime.Prime ∧ prime ^ (exponent + 1) ∣ (2 * t + 1) ∧
      (¬ (2 ^ (Nat.gcd (prime - 1) ((2 * t + 1) - 1)) ≡ 1 [MOD prime ^ (exponent + 1)]) ∨
        ¬ prime ^ (exponent + 1) ∣ (Nat.gcd (prime ^ 2 - 1) ((2 * t + 1) + 1)).fib) := by
  interval_cases t
  · exact absurd h5 (by decide)
  · exact ⟨1429, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨17, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨13, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨37, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨79, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨17, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨1117, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨89, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨29, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨3359, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨3361, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨23, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨1123, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨3371, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨67, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨53, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨13, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨31, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨73, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨3389, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨3391, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨17, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨61, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)

set_option maxRecDepth 8192 in
private theorem block1 (t : ℕ) (h1 : 5100 ≤ t) (h2 : t ≤ 5199) (h3 : ¬ IsPrimePow (2 * t + 1))
    (h5 : (2 * t + 1) ≡ 2 [MOD 5] ∨ (2 * t + 1) ≡ 3 [MOD 5]) :
    ∃ prime exponent : ℕ, prime.Prime ∧ prime ^ (exponent + 1) ∣ (2 * t + 1) ∧
      (¬ (2 ^ (Nat.gcd (prime - 1) ((2 * t + 1) - 1)) ≡ 1 [MOD prime ^ (exponent + 1)]) ∨
        ¬ prime ^ (exponent + 1) ∣ (Nat.gcd (prime ^ 2 - 1) ((2 * t + 1) + 1)).fib) := by
  interval_cases t
  · exact absurd h5 (by decide)
  · exact ⟨19, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨59, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨1459, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨601, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨379, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨29, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨13, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨239, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨127, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨47, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨1471, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨19, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨31, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨23, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨3449, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨43, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨1153, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨3461, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨13, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨19, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨37, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)

set_option maxRecDepth 8192 in
private theorem block2 (t : ℕ) (h1 : 5200 ≤ t) (h2 : t ≤ 5299) (h3 : ¬ IsPrimePow (2 * t + 1))
    (h5 : (2 * t + 1) ≡ 2 [MOD 5] ∨ (2 * t + 1) ≡ 3 [MOD 5]) :
    ∃ prime exponent : ℕ, prime.Prime ∧ prime ^ (exponent + 1) ∣ (2 * t + 1) ∧
      (¬ (2 ^ (Nat.gcd (prime - 1) ((2 * t + 1) - 1)) ≡ 1 [MOD prime ^ (exponent + 1)]) ∨
        ¬ prime ^ (exponent + 1) ∣ (Nat.gcd (prime ^ 2 - 1) ((2 * t + 1) + 1)).fib) := by
  interval_cases t
  · exact absurd h5 (by decide)
  · exact ⟨101, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨3469, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨13, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨1489, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨59, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨31, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨1163, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨3491, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨3499, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨389, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨19, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨13, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨17, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨3511, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨41, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨13, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨53, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨61, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨17, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨97, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨19, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨3529, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)

set_option maxRecDepth 8192 in
private theorem block3 (t : ℕ) (h1 : 5300 ≤ t) (h2 : t ≤ 5399) (h3 : ¬ IsPrimePow (2 * t + 1))
    (h5 : (2 * t + 1) ≡ 2 [MOD 5] ∨ (2 * t + 1) ≡ 3 [MOD 5]) :
    ∃ prime exponent : ℕ, prime.Prime ∧ prime ^ (exponent + 1) ∣ (2 * t + 1) ∧
      (¬ (2 ^ (Nat.gcd (prime - 1) ((2 * t + 1) - 1)) ≡ 1 [MOD prime ^ (exponent + 1)]) ∨
        ¬ prime ^ (exponent + 1) ∣ (Nat.gcd (prime ^ 2 - 1) ((2 * t + 1) + 1)).fib) := by
  interval_cases t
  · exact absurd h5 (by decide)
  · exact ⟨23, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨3539, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨3541, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨31, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨29, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨53, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨13, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨3559, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨1187, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨17, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨19, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨43, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨3571, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨1531, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨17, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨1193, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨3581, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨31, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨47, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨37, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨829, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨41, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨43, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨59, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)

set_option maxRecDepth 8192 in
private theorem block4 (t : ℕ) (h1 : 5400 ≤ t) (h2 : t ≤ 5499) (h3 : ¬ IsPrimePow (2 * t + 1))
    (h5 : (2 * t + 1) ≡ 2 [MOD 5] ∨ (2 * t + 1) ≡ 3 [MOD 5]) :
    ∃ prime exponent : ℕ, prime.Prime ∧ prime ^ (exponent + 1) ∣ (2 * t + 1) ∧
      (¬ (2 ^ (Nat.gcd (prime - 1) ((2 * t + 1) - 1)) ≡ 1 [MOD prime ^ (exponent + 1)]) ∨
        ¬ prime ^ (exponent + 1) ∣ (Nat.gcd (prime ^ 2 - 1) ((2 * t + 1) + 1)).fib) := by
  interval_cases t
  · exact absurd h5 (by decide)
  · exact ⟨13, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨101, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨29, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨79, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨401, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨23, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨1549, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨17, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨83, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨73, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨19, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨3631, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨641, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨13, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨1213, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨223, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨29, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨31, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨41, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨1217, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨577, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact ⟨11, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨3659, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact absurd h5 (by decide)
  · exact (h3 (Nat.Prime.isPrimePow (by norm_num))).elim
  · exact absurd h5 (by decide)
  · exact ⟨7, 0, by norm_num, by norm_num, Or.inl (by decide +kernel)⟩
  · exact absurd h5 (by decide)

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro c h1 h2 h3 h4 h5 _
  obtain ⟨t, rfl⟩ := h4
  by_cases b0 : t ≤ 5099
  · exact block0 t (by omega) b0 h3 h5
  by_cases b1 : t ≤ 5199
  · exact block1 t (by omega) b1 h3 h5
  by_cases b2 : t ≤ 5299
  · exact block2 t (by omega) b2 h3 h5
  by_cases b3 : t ≤ 5399
  · exact block3 t (by omega) b3 h3 h5
  exact block4 t (by omega) (by omega) h3 h5
