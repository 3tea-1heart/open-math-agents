import OMAReductions.R_oeis_a370394_R1_H1_R1
import Mathlib

-- Reduction oeis-a370394.R1.H1.R1.H3.R2
-- Credit: @TheBeems
-- Track the parity of each input before applying f. The strict
-- inequality (15003 / 1000)^2 < 3^5 allows a fixed additive excess.
namespace OMA.R_oeis_a370394_R1_H1_R1_H3_R2
open OMA.S_oeis_a370394 Finset

private theorem factor (x : ℕ) (hx : 1000 ≤ x) :
    (3 : ℝ) * (f x : ℝ) ≤
      (15003 / 1000 : ℝ) ^ (x % 2) * (x : ℝ) := by
  unfold f
  split_ifs with h
  · rw [h, pow_one]
    push_cast
    have hh : (1000 : ℝ) ≤ x := by exact_mod_cast hx
    linarith
  · rw [show x % 2 = 0 by omega, pow_zero, one_mul]
    exact_mod_cast (show 3 * (x / 3) ≤ x by omega)

private theorem envelope (n : ℕ) (hn : 1000 ≤ n)
    (h : ∀ j : ℕ, n ≤ f^[j] n) (k : ℕ) :
    (3 : ℝ) ^ k * (f^[k] n : ℝ) ≤
      (15003 / 1000 : ℝ) ^ (∑ i ∈ range k, (f^[i] n) % 2) * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ (3 : ℝ), pow_add (15003 / 1000 : ℝ), Function.iterate_succ_apply']
    calc
      _ = (3 : ℝ)^k * (3 * (f (f^[k] n) : ℝ)) := by ring
      _ ≤ (3 : ℝ)^k * ((15003 / 1000 : ℝ) ^ ((f^[k] n) % 2) * (f^[k] n : ℝ)) :=
        mul_le_mul_of_nonneg_left (factor _ (hn.trans (h k))) (by positivity)
      _ = (3 : ℝ)^k * (f^[k] n : ℝ) * (15003 / 1000 : ℝ) ^ ((f^[k] n) % 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right ih
        (show (0 : ℝ) ≤ (15003 / 1000 : ℝ) ^ ((f^[k] n) % 2) by positivity)).trans_eq
          (mul_right_comm _ _ _)

-- Only a subsequence is needed. The excess may depend on the starting value.
def H1 : Prop :=
  ∀ n : ℕ, n % 4374 = 4275 → ∃ C : ℕ, ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
    5 * (∑ i ∈ range k, (f^[i] n) % 2) ≤ 2 * k + C

-- A geometric comparison independent of the dynamics.
def H2 : Prop :=
  ∀ C : ℕ, ∃ B : ℕ, ∀ k : ℕ, B ≤ k →
    (15003 / 1000 : ℝ) ^ (2 * k + C) < ((3 : ℝ) ^ k) ^ 5

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H1_R1.H3 := by
  intro parity growth n hn
  by_contra! h
  have big : 1000 ≤ n := by omega
  obtain ⟨C, visits⟩ := parity n hn
  obtain ⟨B, large⟩ := growth C
  obtain ⟨k, hk, sparse⟩ := visits B
  let o := ∑ i ∈ range k, (f^[i] n) % 2
  have lower : (3 : ℝ) ^ k ≤ (15003 / 1000 : ℝ) ^ o := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega))
    exact le_trans (mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ (f^[k] n : ℝ)
      by exact_mod_cast h k) (by positivity)) (envelope n big h k)
  apply (not_le_of_gt (large k hk))
  calc
    _ ≤ ((15003 / 1000 : ℝ) ^ o) ^ 5 := pow_le_pow_left₀ (by positivity) lower 5
    _ = (15003 / 1000 : ℝ) ^ (5 * o) := by rw [← pow_mul, Nat.mul_comm o]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) sparse

end OMA.R_oeis_a370394_R1_H1_R1_H3_R2
