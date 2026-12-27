import OMAReductions.R_oeis_a350072_R1_H2_R1_H1_R1
import Mathlib

/-!
A short chain of primes covers [17, 4^10). For p between two consecutive
endpoints, the upper endpoint bounds nextPrime p by 9p/7. This improves
the factor 4 in the product bound to 5/3 at each element of the support.
The prime certificates are checked by trial division in the kernel.
-/

-- Credit: @qwe75983 with OpenAI Codex

namespace OMA.P_oeis_a350072_R1_H2_R1_H1_R1_H1

open Finset OMA.S_oeis_a350072
open OMA.R_oeis_a350072_R1 (next_le)

def covers : ℕ → List ℕ → Bool
  | x, [] => decide (4 ^ 10 ≤ x)
  | x, q :: qs =>
    decide (2 ≤ q ∧ 7 * q ≤ 9 * x) &&
      (List.range' 2 (Nat.sqrt q - 1)).all (fun d => q % d != 0) &&
      covers q qs

lemma covers_bound {xs : List ℕ} {x p : ℕ} (h : covers x xs = true)
    (lo : x ≤ p) (hi : p < 4 ^ 10) : 7 * nextPrime p ≤ 9 * p := by
  induction xs generalizing x with
  | nil =>
    simp only [covers, decide_eq_true_eq] at h
    omega
  | cons q qs ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hq, hratio⟩, hd⟩, hs⟩ := h
    by_cases hp : p < q
    · have prime : q.Prime := by
        refine Nat.prime_def_le_sqrt.mpr ⟨hq, ?_⟩
        intro d hd2 hdq hdiv
        have hn := List.all_eq_true.mp hd d (List.mem_range'_1.mpr (by omega))
        simp [Nat.mod_eq_zero_of_dvd hdiv] at hn
      have := next_le hp prime
      omega
    · exact ih hs (by omega)

lemma short_gap {p : ℕ} (lo : 17 ≤ p) (hi : p < 4 ^ 10) :
    7 * nextPrime p ≤ 9 * p := by
  have h : covers 17 [
      19, 23, 29, 37, 47, 59, 73, 89, 113, 139, 173, 211, 271, 347, 443,
      569, 727, 929, 1193, 1531, 1951, 2503, 3217, 4133, 5309, 6823, 8761,
      11261, 14461, 18587, 23893, 30713, 39461, 50723, 65213, 83843, 107791,
      138587, 178183, 229081, 294529, 378671, 486839, 625927, 804761, 1034659,
      1330253] = true := by decide +kernel
  exact covers_bound h lo hi

lemma small_support {S : Finset ℕ} (hc : S.card ≤ 10)
    (bounds : ∀ p ∈ S, 17 ≤ p ∧ p < 4 ^ 10) {k : ℕ} (hk : 307 ≤ k) :
    (∏ p ∈ S, nextPrime p ^ 2) < (∏ p ∈ S, (p^2+p+1)) * k := by
  have h : 3 ^ S.card * (∏ p ∈ S, nextPrime p ^ 2) ≤
      5 ^ S.card * ∏ p ∈ S, (p^2+p+1) := by
    calc
      _ = ∏ p ∈ S, 3 * nextPrime p ^ 2 := by rw [prod_mul_distrib, prod_const]
      _ ≤ ∏ p ∈ S, 5 * (p^2+p+1) := by
        apply Finset.prod_le_prod'
        intro p hp
        obtain ⟨lo, hi⟩ := bounds p hp
        nlinarith [Nat.pow_le_pow_left (short_gap lo hi) 2]
      _ = _ := by rw [prod_mul_distrib, prod_const]
  have power (n : ℕ) (hn : n ≤ 10) : 5 ^ n < 3 ^ n * 307 := by
    interval_cases n <;> decide
  have scale : 5 ^ S.card < 3 ^ S.card * k :=
    (power _ hc).trans_le (Nat.mul_le_mul_left _ hk)
  have pos : 0 < ∏ p ∈ S, (p^2+p+1) := Finset.prod_pos (by intros; omega)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (3 ^ S.card))
  exact lt_of_le_of_lt h (by
    rw [← mul_assoc, mul_right_comm (3 ^ S.card)]
    exact Nat.mul_lt_mul_of_pos_right scale pos)

end OMA.P_oeis_a350072_R1_H2_R1_H1_R1_H1

open OMA.P_oeis_a350072_R1_H2_R1_H1_R1_H1
open OMA.R_oeis_a350072_R1 (next_spec)

theorem OMA.solution : OMA.R_oeis_a350072_R1_H2_R1_H1_R1.H1 := by
  intro S hc m M _ _ hm _ hr _ _ lo hi
  apply ne_of_lt
  apply small_support hc
  · intro p hp
    obtain ⟨h₁, h₂, _⟩ := hr p hp
    exact ⟨hm.trans h₁, lt_of_le_of_lt h₂
      ((next_spec M).1.trans_le (hi.trans (Nat.pow_le_pow_right (by decide) hc)))⟩
  · exact le_trans (by nlinarith : 307 ≤ m ^ 2 + m + 1) lo
