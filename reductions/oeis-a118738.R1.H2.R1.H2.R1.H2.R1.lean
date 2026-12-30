import OMAReductions.R_oeis_a118738_R1_H2_R1_H2_R1
import Mathlib

/-!
# Sliding windows and partitions for the binary digits of powers of five

Reduction oeis-a118738.R1.H2.R1.H2.R1.H2.R1 of the block bound.
Credit: @Kevinzhou123160
Source: https://oeis.org/A118738 and the parent reduction in PR 386038.

Each starting position contributes one window, truncated at the end.
The first hypothesis is a finite statement about arbitrary binary words.
The second asks for one of two explicit bounds on the digits of 5^n.
It involves no search over partitions. This is a sufficient criterion.
-/

namespace OMA.R_oeis_a118738_R1_H2_R1_H2_R1_H2_R1

open Filter Finset

/-- The finite partition lemma. Singletons and pairs suffice at the two
smallest scales. At larger scales one can average over starting offsets.
For the absolute moment one can further cut when the imbalance first
reaches a threshold, mixing adjacent integer thresholds. -/
def H1 : Prop :=
  ∀ k n : ℕ, 0 < k → 32 * k^3 ≤ n → ∀ w : List ℕ, (∀ x ∈ w, x ≤ 1) →
    2 * n ≤ w.length → 3 * w.length ≤ 8 * n →
    let D : ℕ → ℝ := fun i =>
      (((w.drop i).take k).length : ℝ) - 2 * ((w.drop i).take k).sum
    (k ≤ 2 ∨
      (∑ i ∈ range w.length, |D i|)^2 ≤ 4 * (n : ℝ) * k * (4 * n - w.length) + n^2 ∨
      (∑ i ∈ range w.length, (D i)^2) + (k : ℝ)^3 ≤ 4 * (n : ℝ) * k) →
    ∃ B : List (List ℕ), B.flatten = w ∧
      (∀ b ∈ B, b.length ≤ k) ∧ k * B.length ≤ 4 * n ∧
      (B.map fun b => ((b.length : ℝ) - 2 * b.sum)^2).sum ≤ 4 * (n : ℝ)

/-- The arithmetic estimate for all sufficiently large exponents at each
fixed scale. Either moment estimate may be used at each exponent. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ n : ℕ in atTop,
    let w := Nat.digits 2 (5^n)
    let D : ℕ → ℝ := fun i =>
      (((w.drop i).take k).length : ℝ) - 2 * ((w.drop i).take k).sum
    (∑ i ∈ range w.length, |D i|)^2 ≤ 4 * (n : ℝ) * k * (4 * n - w.length) + n^2 ∨
    (∑ i ∈ range w.length, (D i)^2) + (k : ℝ)^3 ≤ 4 * (n : ℝ) * k

lemma digit_length_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 * n ≤ (Nat.digits 2 (5^n)).length ∧
    3 * (Nat.digits 2 (5^n)).length ≤ 8 * n := by
  rw [Nat.length_digits 2 _ (by decide) (by positivity)]
  have lo : 2 ^ (2 * n) ≤ 5 ^ n := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have lower := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (by positivity : 5^n ≠ 0)).mpr lo
  have h := Nat.pow_log_le_self 2 (show 5^n ≠ 0 by positivity)
  have hi : 2 ^ (Nat.log 2 (5^n) * 3) < 2 ^ (7 * n) := by
    rw [pow_mul, pow_mul]
    calc
      _ ≤ (5^n)^3 := Nat.pow_le_pow_left h _
      _ = (5^3)^n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ < _ := Nat.pow_lt_pow_left (by decide) (by omega)
  have upper : Nat.log 2 (5^n) * 3 < 7 * n := by
    by_contra! h'
    exact not_lt_of_ge (Nat.pow_le_pow_right (by decide) h') hi
  omega

theorem main : H1 → H2 → OMA.R_oeis_a118738_R1_H2_R1_H2_R1.H2 := by
  intro partition windows k hk
  have binary : ∀ (n : ℕ) (x : ℕ), x ∈ Nat.digits 2 (5^n) → x ≤ 1 := by
    intro n x hx
    exact Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 2) hx)
  by_cases small : k ≤ 2
  · filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop (32 * k^3)] with n hn hn'
    obtain ⟨lo, hi⟩ := digit_length_bounds hn
    exact partition k n hk hn' _ (binary n) lo hi (Or.inl small)
  filter_upwards [windows k (by omega), eventually_ge_atTop (2 : ℕ),
    eventually_ge_atTop (32 * k^3)] with n h hn hn'
  obtain ⟨lo, hi⟩ := digit_length_bounds hn
  exact partition k n hk hn' _ (binary n) lo hi (Or.inr h)

end OMA.R_oeis_a118738_R1_H2_R1_H2_R1_H2_R1
