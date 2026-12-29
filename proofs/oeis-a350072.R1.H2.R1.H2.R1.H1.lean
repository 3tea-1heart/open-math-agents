import OMAReductions.R_oeis_a350072_R1_H2_R1_H2_R1
import Mathlib

/-!
A cofactor c > m ≥ 17 both cuts down the possible largest prime and
increases the required product ratio. A 3/2-gap estimate on just the
resulting interval suffices, via a chain of 22 prime endpoints.
-/

-- Credit: @qwe75983 with OpenAI Codex
-- Adapted from my prime interval argument for the sibling step in PR #387103.

namespace OMA.P_oeis_a350072_R1_H2_R1_H2_R1_H1

open Finset OMA.S_oeis_a350072
open OMA.R_oeis_a350072_R1 (next_le next_spec)

def chain : ℕ → List ℕ → Bool
  | x, [] => decide (4 ^ 10 ≤ 18 * x)
  | x, q :: qs => decide (2 ≤ q ∧ 2 * q ≤ 3 * x) &&
      (List.range' 2 (Nat.sqrt q - 1)).all (fun d => q % d != 0) && chain q qs

lemma gap {p : ℕ} (lo : 17 ≤ p) (hi : 18 * p < 4 ^ 10) :
    2 * nextPrime p ≤ 3 * p := by
  suffices ∀ xs x, chain x xs = true → x ≤ p → 2 * nextPrime p ≤ 3 * p from
    this [23, 31, 43, 61, 89, 131, 193, 283, 421, 631, 941, 1409, 2113, 3169,
      4751, 7121, 10667, 15991, 23981, 35969, 53951, 80923] 17 (by decide +kernel) lo
  intro xs
  induction xs with
  | nil =>
    intro x h hx
    simp only [chain, decide_eq_true_eq] at h
    omega
  | cons q qs ih =>
    intro x h hx
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hq, hratio⟩, hd⟩, hs⟩ := h
    by_cases hp : p < q
    · have prime : q.Prime := by
        refine Nat.prime_def_le_sqrt.mpr ⟨hq, ?_⟩
        intro d hd2 hdq hdiv
        have hn := List.all_eq_true.mp hd d (List.mem_range'_1.mpr (by omega))
        simp [Nat.mod_eq_zero_of_dvd hdiv] at hn
      have := next_le hp prime
      omega
    · exact ih q hs (by omega)

lemma product_bound (S : Finset ℕ) (bounds : ∀ p ∈ S, 17 ≤ p ∧ 18 * p < 4 ^ 10) :
    4 ^ S.card * (∏ p ∈ S, nextPrime p ^ 2) ≤ 9 ^ S.card * ∏ p ∈ S, (p^2+p+1) := by
  calc
    _ = ∏ p ∈ S, 4 * nextPrime p ^ 2 := by rw [prod_mul_distrib, prod_const]
    _ ≤ ∏ p ∈ S, 9 * (p^2+p+1) := by
      apply Finset.prod_le_prod'
      intro p hp
      obtain ⟨lo, hi⟩ := bounds p hp
      nlinarith [Nat.pow_le_pow_left (gap lo hi) 2]
    _ = _ := by rw [prod_mul_distrib, prod_const]

end OMA.P_oeis_a350072_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a350072_R1_H2_R1_H2_R1_H1
open OMA.S_oeis_a350072
open OMA.R_oeis_a350072_R1 (next_spec)

theorem OMA.solution : OMA.R_oeis_a350072_R1_H2_R1_H2_R1.H1 := by
  intro S hc m M c _ _ hm _ hr _ _ lo hmc hi heq
  have h18 : 18 ≤ c := by omega
  have hk : 307 * 18 ≤ nextPrime M * c :=
    Nat.mul_le_mul ((by nlinarith : 307 ≤ m ^ 2 + m + 1).trans lo) h18
  have hmax : 18 * M < 4 ^ 10 := by
    have h := Nat.mul_lt_mul_of_pos_right (next_spec M).1 (by omega : 0 < c)
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left M h18)
      (h.trans_le (hi.trans (Nat.pow_le_pow_right (by decide) hc)))
  have h := product_bound S (fun p hp =>
    ⟨hm.trans (hr p hp).1, lt_of_le_of_lt (Nat.mul_le_mul_left 18 (hr p hp).2.1) hmax⟩)
  rw [heq, ← mul_assoc, mul_right_comm (4 ^ S.card)] at h
  have pos : 0 < ∏ p ∈ S, (p^2+p+1) := Finset.prod_pos (by intros; omega)
  have limit (n : ℕ) (hn : n ≤ 10) : 9 ^ n < 4 ^ n * (307 * 18) := by
    interval_cases n <;> decide
  exact (not_le_of_gt ((limit _ hc).trans_le (Nat.mul_le_mul_left _ hk)))
    (Nat.le_of_mul_le_mul_right h pos)
