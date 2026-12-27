import OMAReductions.R_oeis_a118738_R1_H2_R1
import Mathlib

/-!
# Quadratic cost of local digit imbalances in powers of five
Credit: @Zihanbubu. Source: https://oeis.org/A118738, M. F. Hasler's conjecture.

A block of binary digits has imbalance (#zeros - #ones). The open
estimate requests a bounded cost per digit for the sum of squares of
block imbalances, uniformly in the fixed block scale. The blocks may be
chosen adaptively. No independence or limiting frequency of individual
block patterns is required. The other hypothesis is a finite inequality
for arbitrary lists, independent of the number whose digits are used.
-/

namespace OMA.R_oeis_a118738_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ (B : List (List ℕ)) (t : ℝ),
    2*t*((B.flatten.length : ℝ) - 2*B.flatten.sum) ≤
      (B.length : ℝ)*t^2 + (B.map fun b => ((b.length : ℝ) - 2*b.sum)^2).sum

def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
    ∃ B : List (List ℕ), B.flatten = Nat.digits 2 (5^n) ∧
      (∀ b ∈ B, b.length ≤ k) ∧ k * B.length ≤ 4*n ∧
      (B.map fun b => ((b.length : ℝ) - 2*b.sum)^2).sum ≤ 4*(n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a118738_R1_H2_R1.H2 := by
  intro bound cost ε _ he
  let t : ℝ := 2 / ε
  have ht : 0 < t := by unfold t; positivity
  have hte : t * ε = 2 := div_mul_cancel₀ _ he.ne'
  obtain ⟨k, hk⟩ := exists_nat_gt (t^2)
  have kp : 0 < k := by exact_mod_cast (lt_of_le_of_lt (sq_nonneg t) hk)
  filter_upwards [cost k kp, eventually_gt_atTop (0 : ℕ)] with n hb hn
  obtain ⟨B, hB, _, hcount, hcost⟩ := hb
  have hc : (B.length : ℝ)*t^2 ≤ 4*n := by
    calc
      _ ≤ (B.length : ℝ)*k := mul_le_mul_of_nonneg_left hk.le (by positivity)
      _ ≤ 4*n := by rw [mul_comm]; exact_mod_cast hcount
  have hy := bound B t
  rw [hB] at hy
  have hl : (n : ℝ) * Real.logb 2 5 < ((Nat.digits 2 (5^n)).length : ℝ) := by
    rw [Nat.length_digits 2 _ (by decide) (by positivity), Nat.cast_add, Nat.cast_one,
      ← Real.natFloor_logb_natCast]
    have hx := Nat.lt_floor_add_one (Real.logb ((2 : ℕ) : ℝ) (((5 : ℕ)^n : ℕ) : ℝ))
    push_cast at hx ⊢
    rw [Real.logb_pow] at hx ⊢
    exact hx
  have hl4 : Real.logb 2 5 = 2 * Real.logb 4 5 := by
    unfold Real.logb
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    ring_nf
  rw [hl4] at hl
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
  unfold OMA.S_oeis_a118738.a
  apply le_of_mul_le_mul_left _ ht
  linarith only [hy, hc, hcost, mul_lt_mul_of_pos_left hl ht, congrArg (fun z : ℝ => z*n) hte]

end OMA.R_oeis_a118738_R1_H2_R1_H2_R1
