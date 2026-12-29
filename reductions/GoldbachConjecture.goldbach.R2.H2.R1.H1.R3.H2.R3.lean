import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3
import Mathlib

-- Use a uniform bound for the harmonic Moebius sum and a large-argument Chebyshev estimate.

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R3

def H1 : Prop :=
  ∀ n : ℕ, 11815 ≤ n → n ≤ 600000 →
    |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03

def H2 : Prop :=
  ∀ x : ℝ, 600000 ≤ x →
    |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)| ≤ 0.0009 ∧
    (Real.exp 32 ≤ x → |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)| ≤ 0.0000136)

def H3 : Prop :=
  ∀ x : ℝ, Real.exp 2048 ≤ x →
    |Chebyshev.psi x - x| ≤ x * (0.0000022 * (2048 / Real.log x)^6)

def H4 : Prop :=
  (∀ x : ℝ, 600000 ≤ x →
    |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)| ≤ 0.0009 ∧
    (Real.exp 32 ≤ x → |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)| ≤ 0.0000136)) →
  (∀ x : ℝ, Real.exp 2048 ≤ x →
    |Chebyshev.psi x - x| ≤ x * (0.0000022 * (2048 / Real.log x)^6)) →
  ∀ x : ℝ, Real.exp 2100 ≤ x →
    |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)| * Real.log x ≤ 0.03

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H2 := by
  intro short globalBound primes large x hx
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos (by linarith : 1 < x)
  rw [le_div_iff₀ hl]
  by_cases hu : x < 600000
  · have hn : 11815 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hm := (Nat.floor_lt hx0.le).mpr (show x < (600000:ℕ) by exact_mod_cast hu)
    have hb := short ⌊x⌋₊ hn hm.le
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hx0
      (Nat.lt_floor_add_one x).le) (abs_nonneg _)) hb
  have h := globalBound x (le_of_not_gt hu)
  by_cases h32 : x < Real.exp 32
  · have hlog := (Real.log_lt_iff_lt_exp hx0).mpr h32
    exact le_trans (mul_le_mul h.1 hlog.le hl.le (by norm_num)) (by norm_num)
  by_cases h21 : x < Real.exp 2100
  · have hlog := (Real.log_lt_iff_lt_exp hx0).mpr h21
    exact le_trans (mul_le_mul (h.2 (le_of_not_gt h32)) hlog.le hl.le (by norm_num)) (by norm_num)
  exact large globalBound primes x (le_of_not_gt h21)

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R3
