import OMAReductions.R_OeisA1157_conjecture_R3
import Mathlib

-- Reduction OeisA1157.conjecture.R3.H1.R2
-- Credit: @TheBeems
-- Every odd residue modulo eight is its own inverse. A tie forces
-- equal divisor counts modulo eight for even exponents, and equal
-- divisor sums modulo eight for odd exponents.
-- Use the parent reduction by @julianibarz for fractional parts
-- and the ratio bounds credited there to JamesSlash.

namespace OMA.R_OeisA1157_conjecture_R3_H1_R2

open ArithmeticFunction Finset

theorem oddSq {n : ℕ} (ho : Odd n) : (n : ZMod 8) ^ 2 = 1 := by
  obtain ⟨t, rfl⟩ := ho
  push_cast
  exact (show ∀ x : ZMod 8, (2 * x + 1) ^ 2 = 1 by decide) t

theorem weighted (k n : ℕ) (ho : Odd n) :
    (sigma k n : ZMod 8) * (n : ZMod 8) ^ k =
      ∑ d ∈ n.divisors, (d : ZMod 8) ^ k := by
  rw [sigma_eq_sum_div, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro d hd
  have dvd := Nat.dvd_of_mem_divisors hd
  have fac : ((n / d : ℕ) : ZMod 8) * d = (n : ZMod 8) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel dvd]
  have hq : Odd (n / d) := ho.of_dvd_nat ⟨d, (Nat.div_mul_cancel dvd).symm⟩
  rw [Nat.cast_pow, ← mul_pow]
  have step : ((n / d : ℕ) : ZMod 8) * n = (d : ZMod 8) := by
    calc
      _ = ((n / d : ℕ) : ZMod 8) ^ 2 * d := by rw [pow_two, mul_assoc, fac]
      _ = _ := by rw [oddSq hq, one_mul]
  rw [step]

def H1 : Prop :=
  ∀ k n m : ℕ, 2 ≤ k → Even k → 0 < n → 0 < m → n ≠ m → Odd n → Odd m →
    (n.divisors.card : ZMod 8) = (m.divisors.card : ZMod 8) →
    sigma k n * m ^ k ≠ sigma k m * n ^ k

def H2 : Prop :=
  ∀ k n m : ℕ, 2 ≤ k → Odd k → 0 < n → 0 < m → n ≠ m → Odd n → Odd m →
    (∑ d ∈ n.divisors, (d : ZMod 8)) = (∑ d ∈ m.divisors, (d : ZMod 8)) →
    sigma k n * m ^ k ≠ sigma k m * n ^ k

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R3.H1 := by
  intro heven hodd k hk n m hn hm hne on' om eq
  obtain ⟨a,b⟩ := OMA.R_OeisA1157_conjecture_R3.ratio_bounds k n hk hn
  obtain ⟨c,d⟩ := OMA.R_OeisA1157_conjecture_R3.ratio_bounds k m hk hm
  rw [OMA.R_OeisA1157_conjecture_R3.fract_eq_self_sub_one a b,
      OMA.R_OeisA1157_conjecture_R3.fract_eq_self_sub_one c d] at eq
  have cross : sigma k n * m ^ k = sigma k m * n ^ k := by
    have e := (div_eq_div_iff (by positivity) (by positivity)).mp (sub_left_inj.mp eq)
    exact_mod_cast e
  have me : (sigma k n : ZMod 8) * (m : ZMod 8) ^ k =
      (sigma k m : ZMod 8) * (n : ZMod 8) ^ k := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ZMod 8) cross
  have same : (∑ i ∈ n.divisors, (i : ZMod 8) ^ k) =
      ∑ i ∈ m.divisors, (i : ZMod 8) ^ k := by
    rw [← weighted k n on', ← weighted k m om]
    have inv (x : ℕ) (h : Odd x) : (x : ZMod 8) ^ k * (x : ZMod 8) ^ k = 1 := by
      rw [← mul_pow, ← pow_two, oddSq h, one_pow]
    calc
      _ = ((sigma k n : ZMod 8) * (m : ZMod 8) ^ k) *
          ((m : ZMod 8) ^ k * (n : ZMod 8) ^ k) := by
        linear_combination -((sigma k n : ZMod 8) * (n : ZMod 8) ^ k) * inv m om
      _ = _ := by
        rw [me]
        linear_combination ((sigma k m : ZMod 8) * (m : ZMod 8) ^ k) * inv n on'
  rcases Nat.even_or_odd k with h | h
  · refine heven k n m hk h hn hm hne on' om ?_ cross
    have count (x : ℕ) (hx : Odd x) :
        (∑ i ∈ x.divisors, (i : ZMod 8) ^ k) = (x.divisors.card : ZMod 8) := by
      calc
        _ = ∑ _i ∈ x.divisors, (1 : ZMod 8) := by
          apply sum_congr rfl
          intro i hi
          obtain ⟨t, ht⟩ := h
          rw [ht, ← two_mul, pow_mul, oddSq (hx.of_dvd_nat (Nat.dvd_of_mem_divisors hi)), one_pow]
        _ = _ := by simp
    rwa [count n on', count m om] at same
  · refine hodd k n m hk h hn hm hne on' om ?_ cross
    have total (x : ℕ) (hx : Odd x) :
        (∑ i ∈ x.divisors, (i : ZMod 8) ^ k) = ∑ i ∈ x.divisors, (i : ZMod 8) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨t, ht⟩ := h
      rw [ht, pow_succ, pow_mul, oddSq (hx.of_dvd_nat (Nat.dvd_of_mem_divisors hi)),
        one_pow, one_mul]
    rwa [total n on', total m om] at same

end OMA.R_OeisA1157_conjecture_R3_H1_R2
