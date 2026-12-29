import OMAReductions.R_oeis_a362463_R1
import Mathlib

/-!
# Dyadic interior certificates for the Gilbreath upper bound

Credit: @Zihanbubu. Source: https://oeis.org/A362463, reduction R1 by @kkvirani.
One short interval of values in one row can control an entire range of
later column-two entries. The interval need not start at zero.
Only primes from the third column onward enter the oscillation condition.
The prime parity computation and the passage from dyadic scales to every
row are included in the reduction.
-/

namespace OMA.R_oeis_a362463_R1_H1_R1

open OMA.S_oeis_a362463

def H1 : Prop :=
  ∀ x : ℕ → ℕ → ℕ,
    (∀ t j, x (t+1) j = Int.natAbs ((x t (j+1) : ℤ) - (x t j : ℤ))) →
    ∀ r n j a : ℕ, r < n →
      (∀ i, j ≤ i → i ≤ j + (n-r) → a ≤ x r i ∧ x r i ≤ a + 2) →
      x n j ≤ 2

def H2 : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    ∃ r a : ℕ, 1 ≤ r ∧ r < 2^q ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ 2^(q+1) + 1 → a ≤ row r j ∧ row r j ≤ a + 2

theorem main : H1 → H2 → OMA.R_oeis_a362463_R1.H1 := by
  intro cone band
  have even (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : 2 ≤ j) : row k j % 2 = 0 := by
    have odd (i : ℕ) (hi : 2 ≤ i) : row 0 i % 2 = 1 := by
      obtain _ | i := i
      · omega
      simp only [row, p]
      have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime
        (show 0 < i by omega)
      rw [Nat.nth_prime_zero_eq_two] at h
      exact (Nat.prime_nth_prime i).eq_two_or_odd.resolve_left (ne_of_gt h)
    induction k, hk using Nat.le_induction generalizing j with
    | base =>
      have h := odd j hj
      have h' := odd (j+1) (by omega)
      rw [row]
      omega
    | succ k hk ih =>
      have h := ih j hj
      have h' := ih (j+1) (by omega)
      rw [row]
      omega
  have interior (k : ℕ) (hk : 1 ≤ k) : row k 2 ≤ 2 := by
    by_cases h : k = 1
    · subst k
      simp [row, p, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
    let q := Nat.log 2 k
    have lo : 2^q ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hi : k < 2^(q+1) := Nat.lt_pow_succ_log_self (by decide) k
    have hq : 1 ≤ q := by
      by_contra! e
      have : q = 0 := by omega
      rw [this] at hi
      norm_num at hi
      omega
    obtain ⟨r, a, hr, hr', he⟩ := band q hq
    apply cone row (fun t j => by rw [row]) r k 2 a (by omega)
    intro i hi' hi''
    exact he i hi' (by omega)
  intro k hk
  suffices row k 1 = 1 by omega
  induction k, hk using Nat.le_induction with
  | base => simp [row, p, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  | succ k hk ih =>
    have h := even k hk 2 le_rfl
    have h' := interior k hk
    rw [row, ih]
    change Int.natAbs ((row k 2 : ℤ) - 1) = 1
    omega

end OMA.R_oeis_a362463_R1_H1_R1
