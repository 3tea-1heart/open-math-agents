import OMAReductions.R_oeis_a341684_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a341684_R1_H2_R1_H1_R1_H2_R1
open Finset Filter Classical OMA.S_oeis_a341684

-- R_k = 2 C_{k+1} - C_k.  Iteration loses only a linear factor
-- because the doubling in the shift estimate cancels the averaging.
private theorem iterateBound (C : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (base : C 0 = x^2)
    (shift : ∀ k : ℕ, 2*C (k+1) - C k ≤ 2*(2*C (k+2) - C (k+1)) + 4*x)
    (k : ℕ) :
    C k ≤ 1 / (2:ℝ)^k * x^2 + (k : ℝ) * (2*C (k+1) - C k + 4*x) := by
  induction k with
  | zero => simp [base]
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hs := mul_le_mul_of_nonneg_left (shift k)
      (show 0 ≤ (k : ℝ) + 1 by positivity)
    rw [← div_div]
    linarith only [hs, ih, hx]

-- On moving the starts from [0,n) to [1,n+1), at most 4n signed
-- terms change. Split each shifted prefix by its preceding bit and
-- use (a+b)^2 ≤ 2(a^2+b^2) on the two next-bit imbalances.
def H1 : Prop :=
  let C := fun k n : ℕ => ∑ i ∈ range n, (((range n).filter fun j =>
    ∀ r : Fin k, digit (j + r.val) = digit (i + r.val)).card : ℝ)
  ∀ k n : ℕ, 2*C (k+1) n - C k n ≤
    2*(2*C (k+2) n - C (k+1) n) + 4*(n : ℝ)

-- Only the longest next-bit imbalance needs an asymptotic estimate.
def H2 : Prop :=
  let C := fun k n : ℕ => ∑ i ∈ range n, (((range n).filter fun j =>
    ∀ r : Fin k, digit (j + r.val) = digit (i + r.val)).card : ℝ)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    2*C 300 n - C 299 n ≤ ε * (n : ℝ)^2

theorem main : H1 → H2 → OMA.R_oeis_a341684_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 ε he
  let C := fun k n : ℕ => ∑ i ∈ range n, (((range n).filter fun j =>
    ∀ r : Fin k, digit (j + r.val) = digit (i + r.val)).card : ℝ)
  obtain ⟨M,hM⟩ := exists_nat_gt (1200 / ε)
  filter_upwards [h2 (ε / 300) (by positivity), eventually_ge_atTop M] with n hn hm
  change 2*C 300 n - C 299 n ≤ ε / 300 * (n : ℝ)^2 at hn
  change C 300 n ≤ (1 / (2:ℝ)^300 + ε) * (n : ℝ)^2
  have hbase : C 0 n = (n : ℝ)^2 := by
    simp [C, nsmul_eq_mul, pow_two]
  have hi := iterateBound (fun k => C k n) n (by positivity) hbase (fun k => h1 k n) 299
  have hlarge : 1200 < (n : ℝ) * ε :=
    (div_lt_iff₀ he).mp (hM.trans_le (by exact_mod_cast hm))
  have err := mul_le_mul_of_nonneg_left hlarge.le (Nat.cast_nonneg (α := ℝ) n)
  change C 299 n ≤ 1 / (2:ℝ)^299 * (n:ℝ)^2 +
    ((299 : ℕ) : ℝ) * (2*C 300 n - C 299 n + 4*(n:ℝ)) at hi
  rw [Nat.cast_ofNat] at hi
  rw [show (2:ℝ)^300 = (2:ℝ)^299 * 2 from pow_succ _ 299, ← div_div]
  linarith only [hi, hn, err]

end OMA.R_oeis_a341684_R1_H2_R1_H1_R1_H2_R1
