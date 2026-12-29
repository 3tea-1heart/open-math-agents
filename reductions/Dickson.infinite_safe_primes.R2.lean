import FormalConjectures.Wikipedia.Dickson
import Mathlib

/-!
# A parity sieve for prime pairs of the form p and 2p + 1

Use the forms 6m - 1 and 12m - 1. Sieve each form up to its own cube root.
On the surviving set a composite value has exactly two prime factors counted
with multiplicity. Thus the two factor-count signs have just four possible
joint outcomes, and their first and mixed moments recover the number of
prime pairs exactly.

The three estimates below remain hypotheses. The mass estimate is needed
only along unbounded scales. The moment bounds allow errors of square-root
size in the unfavorable direction and impose no bound in the other direction.
-/

namespace OMA.R_Dickson_infinite_safe_primes_R2

open Finset Filter

/-- A lower bound for the number passing both sieves. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧
    let S := (Ioc X (2 * X)).filter fun m =>
      6 * m - 1 < (6 * m - 1).minFac ^ 3 ∧
      12 * m - 1 < (12 * m - 1).minFac ^ 3
    4 * X.sqrt ≤ S.card

/-- A one-sided bound for the sum of the two marginal parity biases. -/
def H2 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let S := (Ioc X (2 * X)).filter fun m =>
      6 * m - 1 < (6 * m - 1).minFac ^ 3 ∧
      12 * m - 1 < (12 * m - 1).minFac ^ 3
    let parity := fun n : ℕ => (-1 : ℤ) ^ n.primeFactorsList.length
    (∑ m ∈ S, (parity (6 * m - 1) + parity (12 * m - 1))) ≤
      2 * (X.sqrt : ℤ)

/-- A lower bound for the two-point parity correlation on the sifted set. -/
def H3 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let S := (Ioc X (2 * X)).filter fun m =>
      6 * m - 1 < (6 * m - 1).minFac ^ 3 ∧
      12 * m - 1 < (12 * m - 1).minFac ^ 3
    let parity := fun n : ℕ => (-1 : ℤ) ^ n.primeFactorsList.length
    (-(X.sqrt : ℤ)) ≤ ∑ m ∈ S, parity (6 * m - 1) * parity (12 * m - 1)

lemma parity_of_rough {n : ℕ} (hn : 1 < n) (hr : n < n.minFac ^ 3) :
    (-1 : ℤ) ^ n.primeFactorsList.length = if n.Prime then -1 else 1 := by
  by_cases hp : n.Prime
  · simp [hp, Nat.primeFactorsList_prime hp]
  rw [if_neg hp]
  let p := n.minFac
  have pp : p.Prime := Nat.minFac_prime hn.ne'
  obtain ⟨q, eq⟩ := Nat.minFac_dvd n
  have eq' : n = p * q := eq
  have hq : 1 < q := by
    by_contra! h
    interval_cases q
    · simp at eq'
      omega
    · rw [mul_one] at eq'
      exact hp (eq'.symm ▸ pp)
  have pq : q.Prime := by
    by_contra h
    have hd : q.minFac ∣ n := (Nat.minFac_dvd q).trans ⟨p, by rw [eq', mul_comm]⟩
    have hle : p ≤ q.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime hq.ne').two_le hd
    have hsq : p ^ 2 ≤ q :=
      (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) h)
    exact (not_le_of_gt hr) (calc
      p ^ 3 = p * p ^ 2 := by ring
      _ ≤ p * q := Nat.mul_le_mul_left p hsq
      _ = n := eq'.symm)
  have hlen := (Nat.perm_primeFactorsList_mul pp.ne_zero pq.ne_zero).length_eq
  rw [← eq', Nat.primeFactorsList_prime pp, Nat.primeFactorsList_prime pq] at hlen
  rw [hlen]
  norm_num

/-- The constant and the three nonconstant sign products give the exact count. -/
theorem count_identity (X : ℕ) :
    let S := (Ioc X (2 * X)).filter fun m =>
      6 * m - 1 < (6 * m - 1).minFac ^ 3 ∧
      12 * m - 1 < (12 * m - 1).minFac ^ 3
    let parity := fun n : ℕ => (-1 : ℤ) ^ n.primeFactorsList.length
    4 * ((S.filter fun m =>
        (6 * m - 1).Prime ∧ (12 * m - 1).Prime).card : ℤ) =
      S.card -
      (∑ m ∈ S, (parity (6 * m - 1) + parity (12 * m - 1))) +
      ∑ m ∈ S, parity (6 * m - 1) * parity (12 * m - 1) := by
  intro S parity
  have hpoint (m : ℕ) (hm : m ∈ S) :
      4 * (if (6 * m - 1).Prime ∧ (12 * m - 1).Prime then (1 : ℤ) else 0) =
        1 - (parity (6 * m - 1) + parity (12 * m - 1)) +
          parity (6 * m - 1) * parity (12 * m - 1) := by
    obtain ⟨hi, h, h'⟩ := mem_filter.mp hm
    have hpos := (mem_Ioc.mp hi).1
    unfold parity
    rw [parity_of_rough (by omega) h, parity_of_rough (by omega) h']
    by_cases ha : (6 * m - 1).Prime <;> by_cases hb : (12 * m - 1).Prime <;>
      norm_num [ha, hb]
  have hs := sum_congr (rfl : S = S) hpoint
  simpa only [← mul_sum, sum_boole, sum_add_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul, mul_one] using hs

theorem main : H1 → H2 → H3 → type_of% @Dickson.infinite_safe_primes := by
  intro hmass hbias hcorr
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hbias.and hcorr)
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨X, hX, hsize⟩ := hmass (M + B + 1)
  obtain ⟨hs, hc⟩ := hM X (by omega)
  have hroot : 1 ≤ X.sqrt := Nat.le_sqrt.mpr (by omega)
  have hcount := count_identity X
  dsimp only at hcount hs hc hsize
  let S := (Ioc X (2 * X)).filter fun m =>
      6 * m - 1 < (6 * m - 1).minFac ^ 3 ∧
      12 * m - 1 < (12 * m - 1).minFac ^ 3
  have hbound : (X.sqrt : ℤ) ≤ 4 * ((S.filter fun m =>
      (6 * m - 1).Prime ∧ (12 * m - 1).Prime).card : ℤ) := by unfold S; omega
  have hpos : 0 < (S.filter fun m =>
      (6 * m - 1).Prime ∧ (12 * m - 1).Prime).card := by omega
  obtain ⟨m, hm⟩ := card_pos.mp hpos
  obtain ⟨hm', hp, hq⟩ := mem_filter.mp hm
  have hmx := (mem_Ioc.mp (mem_filter.mp hm').1).1
  refine ⟨6 * m - 1, ⟨Nat.prime_iff.mp hp, Nat.prime_iff.mp ?_⟩, by omega⟩
  rwa [show 2 * (6 * m - 1) + 1 = 12 * m - 1 by omega]

end OMA.R_Dickson_infinite_safe_primes_R2
