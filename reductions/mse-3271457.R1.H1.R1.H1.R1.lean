import OMAReductions.R_mse_3271457_R1_H1_R1
import Mathlib

/-!
# Cutting the forward direction to the even indices, at the index 500

The parent step says that a prime value of `primePowerSum n` forces `n` to be 2, 4 or 24.
`main` proves two parts of it outright:

* odd `n`: the sum is even and at least 4, so it is not prime;
* even `n` with 6 up to 22: the sum has an explicit proper divisor.

What is left is the even indices above 24. `H1` is the finite part, 24 < n and n at most 500:
every one of these numbers has a small factor or fails a Fermat test to base 3.
`H2` is the tail. It is the open core of the question: heuristically the expected number of
further primes is finite and small, but no covering or algebraic factorisation is known.
A Fermat test found no probable prime at the even indices from 502 to 1088.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_3271457_R1_H1_R1_H1_R1

open OMA.S_mse_3271457
open scoped BigOperators

/-- The finite range: no even index above 24 and up to 500 gives a prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 24 < n → n ≤ 500 → Even n → ¬ (primePowerSum n).Prime

/-- The tail: no even index above 500 gives a prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 < n → Even n → ¬ (primePowerSum n).Prime

theorem pps_succ (k : ℕ) : primePowerSum (k + 1) =
    primePowerSum k + Nat.nth Nat.Prime k ^ Nat.nth Nat.Prime k := by
  simp [primePowerSum, Finset.sum_range_succ]

theorem nth_odd (k : ℕ) (hk : 1 ≤ k) : Nat.nth Nat.Prime k % 2 = 1 := by
  have h : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime k :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at h
  exact (Nat.prime_nth_prime k).eq_two_or_odd.resolve_left (by omega)

theorem pps_parity (k : ℕ) : primePowerSum (k + 1) % 2 = k % 2 ∧ 4 ≤ primePowerSum (k + 1) := by
  induction k with
  | zero => simp [primePowerSum, Nat.nth_prime_zero_eq_two]
  | succ k ih =>
    rw [pps_succ]
    have h : (Nat.nth Nat.Prime (k + 1) ^ Nat.nth Nat.Prime (k + 1)) % 2 = 1 := by
      simp [Nat.pow_mod, nth_odd (k + 1) (by omega)]
    omega

theorem countOK : ∀ i, i < 24 →
    (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89] : List ℕ).getD i 0).Prime ∧ Nat.count Nat.Prime (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89] : List ℕ).getD i 0) = i := by
  decide +kernel

theorem pps_eq (n : ℕ) (hn : n ≤ 24) :
    primePowerSum n = ∑ i ∈ Finset.range n, (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89] : List ℕ).getD i 0) ^ (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89] : List ℕ).getD i 0) := by
  unfold primePowerSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < 24 := by
    have := Finset.mem_range.mp hi
    omega
  obtain ⟨h1, h2⟩ := countOK i hi'
  have e : Nat.nth Nat.Prime i = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89] : List ℕ).getD i 0 := by
    conv_lhs => rw [← h2]
    exact Nat.nth_count h1
  simp only [e]

theorem not_prime_of_factor {s d : ℕ} (h : s % d = 0 ∧ 1 < d ∧ d < s) : ¬ s.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h.1) with h1 | h1 <;> omega

theorem kill (n d : ℕ) (hn : n ≤ 24)
    (h : (∑ i ∈ Finset.range n, (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89] : List ℕ).getD i 0) ^ (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89] : List ℕ).getD i 0)) % d = 0 ∧ 1 < d ∧
      d < ∑ i ∈ Finset.range n, (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89] : List ℕ).getD i 0) ^ (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89] : List ℕ).getD i 0)) : ¬ (primePowerSum n).Prime := by
  rw [pps_eq n hn]
  exact not_prime_of_factor h

theorem main : H1 → H2 → OMA.R_mse_3271457_R1_H1_R1.H1 := by
  intro h1 h2 n hn hp
  rcases Nat.even_or_odd n with he | ho
  · rcases Nat.lt_or_ge 500 n with h | h
    · exact absurd hp (h2 n h he)
    · rcases Nat.lt_or_ge 24 n with h' | h'
      · exact absurd hp (h1 n h' h he)
      · have hc : n = 2 ∨ n = 4 ∨ n = 24 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨
            n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 22 := by
          obtain ⟨m, rfl⟩ := he
          omega
        rcases hc with h | h | h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd hp (kill 6 7 (by norm_num) (by decide +kernel))
        · exact absurd hp (kill 8 13 (by norm_num) (by decide +kernel))
        · exact absurd hp (kill 10 5 (by norm_num) (by decide +kernel))
        · exact absurd hp (kill 12 2351 (by norm_num) (by decide +kernel))
        · exact absurd hp (kill 14 14091809 (by norm_num) (by decide +kernel))
        · exact absurd hp (kill 16 229 (by norm_num) (by decide +kernel))
        · exact absurd hp (kill 18 7 (by norm_num) (by decide +kernel))
        · exact absurd hp (kill 20 29 (by norm_num) (by decide +kernel))
        · exact absurd hp (kill 22 191 (by norm_num) (by decide +kernel))
  · obtain ⟨m, rfl⟩ := ho
    have h := pps_parity (2 * m)
    rcases hp.eq_two_or_odd with h' | h' <;> omega

end OMA.R_mse_3271457_R1_H1_R1_H1_R1
