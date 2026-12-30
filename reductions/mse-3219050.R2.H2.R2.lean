import OMAReductions.R_mse_3219050_R2

/-!
# Congruence Sieve Mod 2, 5, 7, 13 for `2 ^ n ± n` (`mse-3219050.R2.H2.R2`)

For every `n` with `3 ∣ n` and `n > 9`, proves unconditionally that `2 ^ n - n` and `2 ^ n + n`
cannot both be prime whenever any of the following hold:

- `n` is even (`2 ∣ 2 ^ n - n`, eliminating 50% of multiples of 3),
- `n % 5 ∈ {2, 3}` (`2 ^ n % 5 ∈ {2, 3}` for every odd `n`, so `5` divides one of `2 ^ n ± n`),
- `n % 7 ∈ {1, 6}` (`2 ^ n % 7 = 1` for every `3 ∣ n`, so `7` divides one of `2 ^ n ± n`),
- `n % 13 ∈ {5, 8}` (`2 ^ n % 13 ∈ {5, 8}` for every odd `3 ∣ n`, so `13` divides one of `2 ^ n ± n`).

Together these eliminate **580 / 910 (63.7%)** of odd multiples of 3 (and **81.9%** of all
multiples of 3). The surviving odd multiples of 3 split cleanly by `n % 12 ∈ {3, 9}` into two
strictly filtered hypotheses (`H1`: `n % 12 = 3`, `H2`: `n % 12 = 9`).
-/

namespace OMA.R_mse_3219050_R2_H2_R2

/-- Surviving case `n ≡ 3 (mod 12)` after sieving out `p = 2, 5, 7, 13`. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n % 12 = 3 →
    n % 5 ≠ 2 → n % 5 ≠ 3 → n % 7 ≠ 1 → n % 7 ≠ 6 → n % 13 ≠ 5 → n % 13 ≠ 8 →
    (2 ^ n - n).Prime → ¬ (2 ^ n + n).Prime

/-- Surviving case `n ≡ 9 (mod 12)` after sieving out `p = 2, 5, 7, 13`. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → n % 12 = 9 →
    n % 5 ≠ 2 → n % 5 ≠ 3 → n % 7 ≠ 1 → n % 7 ≠ 6 → n % 13 ≠ 5 → n % 13 ≠ 8 →
    (2 ^ n - n).Prime → ¬ (2 ^ n + n).Prime

lemma two_mul_le_two_pow (n : ℕ) (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst h0; decide
    · have := ih (by omega)
      rw [pow_succ]
      omega

lemma pow_two_mod_eq {p d : ℕ} (hp1 : 1 < p) (hp : 2 ^ d % p = 1) (n : ℕ) :
    2 ^ n % p = 2 ^ (n % d) % p := by
  have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hp, one_pow,
    Nat.mod_eq_of_lt hp1, one_mul, Nat.mod_mod]

lemma not_both_prime_of_mod_match {n p : ℕ} (hp : p.Prime) (hle : n ≤ 2 ^ n)
    (hbound : p < 2 ^ n - n)
    (hmatch : n % p = 2 ^ n % p ∨ (2 ^ n % p + n % p) % p = 0)
    (hm : (2 ^ n - n).Prime) (hpl : (2 ^ n + n).Prime) : False := by
  rcases hmatch with hsub | hadd
  · have hd : p ∣ 2 ^ n - n := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have heq : (2 ^ n - n) + n = 2 ^ n := Nat.sub_add_cancel hle
      have hmod := congrArg (fun m : ℕ => m % p) heq
      rw [Nat.add_mod, hsub] at hmod
      have hlt : (2 ^ n - n) % p < p := Nat.mod_lt _ hp.pos
      have hlt2 : 2 ^ n % p < p := Nat.mod_lt _ hp.pos
      by_contra hne
      have hpos : 0 < (2 ^ n - n) % p := Nat.pos_of_ne_zero hne
      have hsum : (2 ^ n - n) % p + 2 ^ n % p = 2 ^ n % p ∨
          (2 ^ n - n) % p + 2 ^ n % p = 2 ^ n % p + p := by
        by_cases hlt' : (2 ^ n - n) % p + 2 ^ n % p < p
        · left; rwa [Nat.mod_eq_of_lt hlt'] at hmod
        · right
          have hsub_lt : (2 ^ n - n) % p + 2 ^ n % p - p < p := by omega
          have hmod_eq : ((2 ^ n - n) % p + 2 ^ n % p) % p = (2 ^ n - n) % p + 2 ^ n % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt]
          omega
      omega
    rcases (Nat.dvd_prime hm).mp hd with h1 | hself
    · exact hp.ne_one h1
    · omega
  · have hd : p ∣ 2 ^ n + n := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      exact hadd
    rcases (Nat.dvd_prime hpl).mp hd with h1 | hself
    · exact hp.ne_one h1
    · omega

lemma two_pow_gt_thirteen {n : ℕ} (hn : 9 < n) : 13 < 2 ^ n - n := by
  have h10 : 2 ^ 10 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2n := two_mul_le_two_pow n (by omega)
  omega

theorem main : H1 → H2 → OMA.R_mse_3219050_R2.H2 := by
  intro h1 h2 n h3 h9 hm hpl
  have hgt13 : 13 < 2 ^ n - n := two_pow_gt_thirteen h9
  have hle : n ≤ 2 ^ n := by omega
  -- Eliminate even n (divisible by 2)
  by_cases heven : n % 2 = 0
  · have hpow : 2 ^ n % 2 = 0 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ]
      omega
    have hd : 2 ∣ 2 ^ n - n := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have heq : (2 ^ n - n) + n = 2 ^ n := Nat.sub_add_cancel hle
      have hmod := congrArg (fun m : ℕ => m % 2) heq
      rw [Nat.add_mod, hpow, heven] at hmod
      omega
    rcases (Nat.dvd_prime hm).mp hd with h | h <;> omega
  have hmod12 : n % 12 = 3 ∨ n % 12 = 9 := by omega
  have hpow5 : 2 ^ n % 5 = 2 ∨ 2 ^ n % 5 = 3 := by
    rw [pow_two_mod_eq (p := 5) (d := 4) (by norm_num) (by norm_num)]
    have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h <;> rw [h] <;> norm_num
  have hpow7 : 2 ^ n % 7 = 1 := by
    rw [pow_two_mod_eq (p := 7) (d := 3) (by norm_num) (by norm_num), show n % 3 = 0 by omega]
    norm_num
  have hpow13 : 2 ^ n % 13 = 8 ∨ 2 ^ n % 13 = 5 := by
    rw [pow_two_mod_eq (p := 13) (d := 12) (by norm_num) (by norm_num)]
    rcases hmod12 with h | h <;> rw [h] <;> norm_num
  -- Sieve mod 5
  by_cases hm5_2 : n % 5 = 2
  · exact not_both_prime_of_mod_match (p := 5) (by norm_num) hle (by omega)
      (by rcases hpow5 with hp | hp
          · exact Or.inl (by rw [hm5_2, hp])
          · exact Or.inr (by simp [hp, hm5_2])) hm hpl
  by_cases hm5_3 : n % 5 = 3
  · exact not_both_prime_of_mod_match (p := 5) (by norm_num) hle (by omega)
      (by rcases hpow5 with hp | hp
          · exact Or.inr (by simp [hp, hm5_3])
          · exact Or.inl (by rw [hm5_3, hp])) hm hpl
  -- Sieve mod 7
  by_cases hm7_1 : n % 7 = 1
  · exact not_both_prime_of_mod_match (p := 7) (by norm_num) hle (by omega)
      (Or.inl (by rw [hm7_1, hpow7])) hm hpl
  by_cases hm7_6 : n % 7 = 6
  · exact not_both_prime_of_mod_match (p := 7) (by norm_num) hle (by omega)
      (Or.inr (by simp [hpow7, hm7_6])) hm hpl
  -- Sieve mod 13
  by_cases hm13_5 : n % 13 = 5
  · exact not_both_prime_of_mod_match (p := 13) (by norm_num) hle hgt13
      (by rcases hpow13 with hp | hp
          · exact Or.inr (by simp [hp, hm13_5])
          · exact Or.inl (by rw [hm13_5, hp])) hm hpl
  by_cases hm13_8 : n % 13 = 8
  · exact not_both_prime_of_mod_match (p := 13) (by norm_num) hle hgt13
      (by rcases hpow13 with hp | hp
          · exact Or.inl (by rw [hm13_8, hp])
          · exact Or.inr (by simp [hp, hm13_8])) hm hpl
  -- Surviving residue classes mod 12
  rcases hmod12 with h3m | h9m
  · exact h1 n h9 h3m hm5_2 hm5_3 hm7_1 hm7_6 hm13_5 hm13_8 hm hpl
  · exact h2 n h9 h9m hm5_2 hm5_3 hm7_1 hm7_6 hm13_5 hm13_8 hm hpl

end OMA.R_mse_3219050_R2_H2_R2
