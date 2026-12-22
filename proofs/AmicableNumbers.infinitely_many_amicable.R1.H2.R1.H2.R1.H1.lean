import OMAReductions.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1_H2_R1
import Mathlib

open scoped ArithmeticFunction.sigma

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  omega

private lemma sigma_mul2 {a b : ℕ} (hc : a.Coprime b) : σ 1 (a * b) = σ 1 a * σ 1 b :=
  (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc

private lemma sigma_mul3 {a b c : ℕ} (hc1 : a.Coprime (b * c)) (hc2 : b.Coprime c) :
    σ 1 (a * (b * c)) = σ 1 a * (σ 1 b * σ 1 c) := by
  rw [sigma_mul2 hc1, sigma_mul2 hc2]

theorem OMA.solution :
    OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1_H2_R1.H1 := by
  intro N _ hle
  have h128 : σ 1 128 = 255 := by decide +kernel
  have hp191 : Nat.Prime 191 := by norm_num
  have hp383 : Nat.Prime 383 := by norm_num
  have hp73727 : Nat.Prime 73727 := by norm_num
  have hc1 : Nat.Coprime 128 (191 * 383) := by
    simpa using Nat.Coprime.pow_left 7 (by norm_num : Nat.Coprime 2 (191 * 383))
  have hc2 : Nat.Coprime 191 383 := by norm_num
  have hc3 : Nat.Coprime 128 73727 := by
    simpa using Nat.Coprime.pow_left 7 (by norm_num : Nat.Coprime 2 73727)
  have ha_sig : σ 1 (128 * (191 * 383)) = 9363584 + 9437056 := by
    rw [sigma_mul3 hc1 hc2, h128, sigma_one_prime hp191, sigma_one_prime hp383]
  have hb_sig : σ 1 (128 * 73727) = 9363584 + 9437056 := by
    rw [sigma_mul2 hc3, h128, sigma_one_prime hp73727]
  have ha_val : 128 * (191 * 383) = 9363584 := by norm_num
  have hb_val : 128 * 73727 = 9437056 := by norm_num
  rw [ha_val] at ha_sig
  rw [hb_val] at hb_sig
  exact ⟨9363584, 9437056, hle, by omega, ha_sig, hb_sig⟩
