import OMAReductions.R_mo_275054_R1_H3_R1
import Mathlib

-- Reduction mo-275054.R1.H3.R1.H1.R1 of step mo-275054.R1.H3.R1.H1
-- Credit: @bigdegenenergy

/-!
Reduction of the solvable prime-support bound to prime-minimal large-prime groups

We reduce the logarithmic bound on the prime support of a finite solvable group with bounded
element orders (`OMA.R_mo_275054_R1_H3_R1.H1`) to three steps:

* `H1` (proved in this run): every finite solvable group `G` contains a prime-minimal
  (sigma-reduced) subgroup `H` whose prime divisors all exceed `|pi(H)|` and which retains
  at least `(|pi(G)| - 2) / 2` prime divisors.
* `H2` (proved in this run): the first three derived quotients `G / G'`, `G' / G''`,
  `G'' / G'''` contribute at most `3 * m` prime divisors when every element order has at
  most `m` distinct prime divisors.
* `H3` (the single open step, core of Keller 1995 Theorem 7(a)): for a prime-minimal
  finite solvable group `G` whose prime divisors all exceed `|pi(G)|`, the prime support
  of the third derived subgroup `G'''` is bounded linearly in the maximum number of prime
  divisors of an element order.

Why `H3` is strictly easier than the target:
1. It removes all real numbers, `Real.log`, and the `n > 8` / `orderOf g <= n` interface,
   giving a purely natural-number statement in terms of `m = max omega(orderOf g)`.
2. It restricts `G` to prime-minimal (sigma-reduced) solvable groups, where every Sylow
   subgroup is elementary abelian and isomorphic to a chief factor and every normal
   subgroup is a complemented Hall subgroup.
3. It eliminates all small primes `p <= |pi(G)|`, enabling subspace-covering arguments
   and forcing every Sylow subgroup of `G'''` to have rank strictly exceeding `|pi(G)|`.
4. It closes the first three derived layers `G / G'''` unconditionally.
-/

namespace OMA.R_mo_275054_R1_H3_R1_H1_R1

open OMA.R_mo_275054_R1_H3_R1

/-- Step 1: Every finite solvable group contains a prime-minimal (sigma-reduced) subgroup
whose prime divisors all exceed its prime-support size and which keeps nearly half the primes. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    ∃ H : Subgroup G,
      (∀ L : Subgroup H, (Nat.card L).primeFactors = (Nat.card H).primeFactors → L = ⊤) ∧
      (∀ p ∈ (Nat.card H).primeFactors, (Nat.card H).primeFactors.card < p) ∧
      (Nat.card G).primeFactors.card ≤ 2 * (Nat.card H).primeFactors.card + 2

/-- Step 2: The first three derived quotients contribute at most `3 * m` prime divisors. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∀ m : ℕ, (∀ g : G, (orderOf g).primeFactors.card ≤ m) →
      (Nat.card G).primeFactors.card ≤ 3 * m + (Nat.card (derivedSeries G 3)).primeFactors.card

/-- Step 3 (open): Core of Keller's linear bound (Theorem 7(a), J. Algebra 178, 1995) for
prime-minimal solvable groups whose prime divisors all exceed the prime-support size. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    (∀ L : Subgroup G, (Nat.card L).primeFactors = (Nat.card G).primeFactors → L = ⊤) →
    (∀ p ∈ (Nat.card G).primeFactors, (Nat.card G).primeFactors.card < p) →
    ∀ m : ℕ, (∀ g : G, (orderOf g).primeFactors.card ≤ m) →
      (Nat.card (derivedSeries G 3)).primeFactors.card ≤ C * m

private lemma two_pow_primeFactors_card_le {k : ℕ} (hk : k ≠ 0) :
    2 ^ k.primeFactors.card ≤ k := by
  have h1 : 2 ^ k.primeFactors.card = ∏ _p ∈ k.primeFactors, (2 : ℕ) := by
    simp
  have h2 : ∏ _p ∈ k.primeFactors, (2 : ℕ) ≤ ∏ p ∈ k.primeFactors, p :=
    Finset.prod_le_prod' fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
  have h3 : ∏ p ∈ k.primeFactors, p ∣ k := Nat.prod_primeFactors_dvd k
  exact (h1.trans_le h2).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h3)

private lemma primeFactors_card_le_log2 {k n : ℕ} (hk : k ≠ 0) (hkn : k ≤ n) :
    k.primeFactors.card ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) ((two_pow_primeFactors_card_le hk).trans hkn)

private lemma natLog2_mul_log2_le_log {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
  have hpow : (2 : ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hpowR : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n := by positivity
  have hle := Real.log_le_log hpos hpowR
  simpa [Real.log_pow] using hle

theorem main : H1 → H2 → H3 → OMA.R_mo_275054_R1_H3_R1.H1 := by
  rintro h1 h2 ⟨C, h3⟩
  refine ⟨((2 * C + 8 : ℕ) : ℝ) / Real.log 2, by positivity, ?_⟩
  intro n hn G _ _ hsol hord
  obtain ⟨H, hmin, hbig, hGcard⟩ := h1 G hsol
  have hm : ∀ x : H, (orderOf x).primeFactors.card ≤ Nat.log 2 n := by
    intro x
    have hx : orderOf x = orderOf (H.subtype x) :=
      (orderOf_injective H.subtype H.subtype_injective x).symm
    rw [hx]
    exact primeFactors_card_le_log2 (orderOf_pos _).ne' (hord (H.subtype x))
  have hH2 := h2 H (Nat.log 2 n) hm
  have hHsol : Group.IsSolvable H := inferInstance
  have hH3 := h3 H hHsol hmin hbig (Nat.log 2 n) hm
  have hlog_ge : 1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  have hcard_nat : (Nat.card G).primeFactors.card ≤ (2 * C + 8) * Nat.log 2 n := by
    have h1 : (Nat.card H).primeFactors.card ≤ (3 + C) * Nat.log 2 n := by
      calc (Nat.card H).primeFactors.card
          ≤ 3 * Nat.log 2 n + (Nat.card (derivedSeries H 3)).primeFactors.card := hH2
        _ ≤ 3 * Nat.log 2 n + C * Nat.log 2 n := Nat.add_le_add_left hH3 _
        _ = (3 + C) * Nat.log 2 n := by ring
    calc (Nat.card G).primeFactors.card
        ≤ 2 * (Nat.card H).primeFactors.card + 2 := hGcard
      _ ≤ 2 * ((3 + C) * Nat.log 2 n) + 2 * Nat.log 2 n := by omega
      _ = (2 * C + 8) * Nat.log 2 n := by ring
  have hcard_real : ((Nat.card G).primeFactors.card : ℝ) ≤
      ((2 * C + 8 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) := by
    exact_mod_cast hcard_nat
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    exact natLog2_mul_log2_le_log (by omega)
  calc
    ((Nat.card G).primeFactors.card : ℝ)
        ≤ ((2 * C + 8 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) := hcard_real
    _ ≤ ((2 * C + 8 : ℕ) : ℝ) * (Real.log n / Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
    _ = (((2 * C + 8 : ℕ) : ℝ) / Real.log 2) * Real.log n := by ring

end OMA.R_mo_275054_R1_H3_R1_H1_R1
