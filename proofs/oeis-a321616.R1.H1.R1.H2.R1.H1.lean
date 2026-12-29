import OMAReductions.R_oeis_a321616_R1_H1_R1_H2_R1

-- Step oeis-a321616.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a321616.R1.H1.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ p a : ℕ, 300 < p → p ≤ 600 → p.Prime → 6 ≤ a → Even a → ¬ IsSquare a → p = a ^ 2 + 1 →     ¬ ((a ^ p - 1) / (a - 1)).Prime

private lemma not_prime_repunit (a p q : ℕ)
    (ha : 2 ≤ a) (hp : 4 ≤ p) (hq1 : 1 < q)
    (hcop : Nat.Coprime q (a - 1))
    (hmod : (a : ZMod q) ^ p = 1)
    (hlt : q * (a - 1) < a ^ 4 - 1) :
    ¬ ((a ^ p - 1) / (a - 1)).Prime := by
  have hpos : 1 ≤ a ^ p := Nat.one_le_pow p a (by omega)
  have hdvd_num : q ∣ a ^ p - 1 := by
    have h1 : ((a ^ p - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one, hmod, sub_self]
    exact (ZMod.natCast_eq_zero_iff (a ^ p - 1) q).mp h1
  have hdiv : a - 1 ∣ a ^ p - 1 := by
    have hm : (a : ZMod (a - 1)) = 1 := by
      rw [show a = (a - 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    have h0 : ((a ^ p - 1 : ℕ) : ZMod (a - 1)) = 0 := by
      rw [Nat.cast_sub hpos, Nat.cast_pow, hm, one_pow, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff (a ^ p - 1) (a - 1)).mp h0
  have hmul : (a - 1) * ((a ^ p - 1) / (a - 1)) = a ^ p - 1 := Nat.mul_div_cancel' hdiv
  have hdvd : q ∣ (a ^ p - 1) / (a - 1) := by
    rw [← hmul] at hdvd_num
    exact hcop.dvd_of_dvd_mul_left hdvd_num
  have hlt' : q < (a ^ p - 1) / (a - 1) := by
    have hpow : a ^ 4 ≤ a ^ p := Nat.pow_le_pow_right (by omega) hp
    have : q * (a - 1) < (a - 1) * ((a ^ p - 1) / (a - 1)) := by omega
    nlinarith
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd q hdvd with hq | hq <;> omega

private lemma pow_mod_20 : (20 : ZMod 3209) ^ (20 ^ 2 + 1) = 1 := by
  have h2 : (20 : ZMod 3209) ^ 2 = 400 := by decide
  have h4 : (20 : ZMod 3209) ^ 4 = 2759 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; decide
  have h8 : (20 : ZMod 3209) ^ 8 = 333 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, h4]; decide
  have h16 : (20 : ZMod 3209) ^ 16 = 1783 := by rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, h8]; decide
  have h32 : (20 : ZMod 3209) ^ 32 = 2179 := by rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, h16]; decide
  have h64 : (20 : ZMod 3209) ^ 64 = 1930 := by rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, h32]; decide
  have h128 : (20 : ZMod 3209) ^ 128 = 2460 := by rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul, h64]; decide
  have h256 : (20 : ZMod 3209) ^ 256 = 2635 := by rw [show (256 : ℕ) = 128 * 2 by rfl, pow_mul, h128]; decide
  rw [show 20 ^ 2 + 1 = 256 + 128 + 16 + 1 by rfl, pow_add, pow_add, pow_add, pow_one, h256, h128, h16]
  decide

private lemma pow_mod_24 : (24 : ZMod 2309) ^ (24 ^ 2 + 1) = 1 := by
  have h2 : (24 : ZMod 2309) ^ 2 = 576 := by decide
  have h4 : (24 : ZMod 2309) ^ 4 = 1589 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; decide
  have h8 : (24 : ZMod 2309) ^ 8 = 1184 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, h4]; decide
  have h16 : (24 : ZMod 2309) ^ 16 = 293 := by rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, h8]; decide
  have h32 : (24 : ZMod 2309) ^ 32 = 416 := by rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, h16]; decide
  have h64 : (24 : ZMod 2309) ^ 64 = 2190 := by rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, h32]; decide
  have h128 : (24 : ZMod 2309) ^ 128 = 307 := by rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul, h64]; decide
  have h256 : (24 : ZMod 2309) ^ 256 = 1889 := by rw [show (256 : ℕ) = 128 * 2 by rfl, pow_mul, h128]; decide
  have h512 : (24 : ZMod 2309) ^ 512 = 916 := by rw [show (512 : ℕ) = 256 * 2 by rfl, pow_mul, h256]; decide
  rw [show 24 ^ 2 + 1 = 512 + 64 + 1 by rfl, pow_add, pow_add, pow_one, h512, h64]
  decide

theorem OMA.solution : OMA.R_oeis_a321616_R1_H1_R1_H2_R1.H1 := by
  intro p a hlo hhi hp _ heven _ hpeq
  have ha_lo : 18 ≤ a := by nlinarith
  have ha_hi : a ≤ 24 := by nlinarith
  obtain ⟨k, hk⟩ := heven
  have ha_cases : a = 18 ∨ a = 20 ∨ a = 22 ∨ a = 24 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl
  · subst hpeq
    have hd : 5 ∣ 18 ^ 2 + 1 := by omega
    rcases hp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  · subst hpeq
    exact not_prime_repunit 20 (20 ^ 2 + 1) 3209 (by omega) (by omega) (by omega)
      (by decide) pow_mod_20 (by omega)
  · subst hpeq
    have hd : 5 ∣ 22 ^ 2 + 1 := by omega
    rcases hp.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  · subst hpeq
    exact not_prime_repunit 24 (24 ^ 2 + 1) 2309 (by omega) (by omega) (by omega)
      (by decide) pow_mod_24 (by omega)

