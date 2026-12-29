import OMAReductions.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1_H1_R1

open Finset

-- Cancel subsets paired by toggling one small prime. Composite exponents
-- from 16 onwards have such a prime via their least prime divisor.
def H1 : Prop :=
  let cut (s : Finset ℕ) : ℕ := s.sup fun q => Nat.log 2 (q ^ 4)
  let secondCut (s : Finset ℕ) : ℕ :=
    max (s.sup fun q => Nat.log 2 (q ^ 2))
      (s.sup fun q => s.sup fun r =>
        if q = r then 0 else min (Nat.log 2 (q ^ 4)) (Nat.log 2 (r ^ 4)))
  let term (p : ℕ) (s : Finset ℕ) : ℤ :=
    (-1 : ℤ) ^ s.card *
      ((if cut s < p then 1 else 0) + (if secondCut s < p then 20 else 0))
  let score (p : ℕ) : ℤ :=
    ∑ d ∈ (mersenne p).divisors with Squarefree d, term p d.primeFactors
  let small (p : ℕ) := (mersenne p).primeFactors.filter fun q => q * q ≤ mersenne p
  ∀ p : ℕ, 16 ≤ p →
  score p = if p.Prime ∧ p % 2 = 1 ∧ 0 < mersenne p ∧
      ∀ q ∈ (mersenne p).primeFactors, mersenne p < q ^ 4
    then 21 - 20 * ((small p).card : ℤ) else 0

-- Sum the resulting periodic indicators exactly.
def H2 : Prop :=
  let cut (s : Finset ℕ) : ℕ := s.sup fun q => Nat.log 2 (q ^ 4)
  let secondCut (s : Finset ℕ) : ℕ :=
    max (s.sup fun q => Nat.log 2 (q ^ 2))
      (s.sup fun q => s.sup fun r =>
        if q = r then 0 else min (Nat.log 2 (q ^ 4)) (Nat.log 2 (r ^ 4)))
  let term (p : ℕ) (s : Finset ℕ) : ℤ :=
    (-1 : ℤ) ^ s.card *
      ((if cut s < p then 1 else 0) + (if secondCut s < p then 20 else 0))
  let score (p : ℕ) : ℤ :=
    ∑ d ∈ (mersenne p).divisors with Squarefree d, term p d.primeFactors
  let window (N d t : ℕ) : ℕ :=
    let k := orderOf (2 : ZMod d)
    2 * N / k - max N t / k
  let balance (N : ℕ) : ℤ :=
    ∑ d ∈ Icc 1 (4 ^ N) with Squarefree d,
      (-1 : ℤ) ^ d.primeFactors.card *
        ((window N d (cut d.primeFactors) : ℤ) + 20 * window N d (secondCut d.primeFactors))
  ∀ N : ℕ, (∑ p ∈ Ioc N (2 * N), score p) = balance N

-- The remaining estimate is linear in individual moduli. It has no
-- primality test on exponents, no sifted set and no joint divisibility
-- conditions. Only two floor differences per squarefree modulus remain.
def H3 : Prop :=
  let cut (s : Finset ℕ) : ℕ := s.sup fun q => Nat.log 2 (q ^ 4)
  let secondCut (s : Finset ℕ) : ℕ :=
    max (s.sup fun q => Nat.log 2 (q ^ 2))
      (s.sup fun q => s.sup fun r =>
        if q = r then 0 else min (Nat.log 2 (q ^ 4)) (Nat.log 2 (r ^ 4)))
  let window (N d t : ℕ) : ℕ :=
    let k := orderOf (2 : ZMod d)
    2 * N / k - max N t / k
  let balance (N : ℕ) : ℤ :=
    ∑ d ∈ Icc 1 (4 ^ N) with Squarefree d,
      (-1 : ℤ) ^ d.primeFactors.card *
        ((window N d (cut d.primeFactors) : ℤ) + 20 * window N d (secondCut d.primeFactors))
  ∃ B : ℕ, ∀ N ≥ B, 0 ≤ balance N

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1.H1 := by
  let cut (s : Finset ℕ) : ℕ := s.sup fun q => Nat.log 2 (q ^ 4)
  let secondCut (s : Finset ℕ) : ℕ :=
    max (s.sup fun q => Nat.log 2 (q ^ 2))
      (s.sup fun q => s.sup fun r =>
        if q = r then 0 else min (Nat.log 2 (q ^ 4)) (Nat.log 2 (r ^ 4)))
  let term (p : ℕ) (s : Finset ℕ) : ℤ :=
    (-1 : ℤ) ^ s.card *
      ((if cut s < p then 1 else 0) + (if secondCut s < p then 20 else 0))
  let score (p : ℕ) : ℤ :=
    ∑ d ∈ (mersenne p).divisors with Squarefree d, term p d.primeFactors
  let block (N : ℕ) := (Ioc N (2 * N)).filter fun p =>
    p.Prime ∧ p % 2 = 1 ∧ 0 < mersenne p ∧
    ∀ q ∈ (mersenne p).primeFactors, mersenne p < q ^ 4
  let small (p : ℕ) := (mersenne p).primeFactors.filter fun q => q * q ≤ mersenne p
  let window (N d t : ℕ) : ℕ :=
    let k := orderOf (2 : ZMod d)
    2 * N / k - max N t / k
  let balance (N : ℕ) : ℤ :=
    ∑ d ∈ Icc 1 (4 ^ N) with Squarefree d,
      (-1 : ℤ) ^ d.primeFactors.card *
        ((window N d (cut d.primeFactors) : ℤ) + 20 * window N d (secondCut d.primeFactors))
  rintro h₁ h₂ ⟨B,h₃⟩
  refine ⟨max B 16, ?_⟩
  intro N hN
  have h := h₃ N (by omega)
  change 0 ≤ balance N at h
  change ∀ n : ℕ, (∑ p ∈ Ioc n (2 * n), score p) = balance n at h₂
  rw [← h₂ N] at h
  have eq : (∑ p ∈ Ioc N (2 * N), score p) =
      ∑ p ∈ block N, (21 - 20 * ((small p).card : ℤ)) := by
    unfold block
    rw [sum_filter]
    exact sum_congr rfl fun p hp => h₁ p (by have := (mem_Ioc.mp hp).1; omega)
  rw [eq, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  change 20 * (∑ p ∈ block N, (small p).card.choose 1) ≤ 21 * (block N).card
  simp only [Nat.choose_one_right]
  have hh : (20 : ℤ) * (∑ p ∈ block N, ((small p).card : ℤ)) ≤
      21 * ((block N).card : ℤ) := by omega
  exact_mod_cast hh

end OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1_H1_R1
