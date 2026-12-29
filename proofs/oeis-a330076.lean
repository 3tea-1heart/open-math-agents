import OMAStatements.S_oeis_a330076

/- oeis-a330076 (29 root pts + 28 escrow = 57 pts family). Root assembly of reduction R1:
proofs/oeis-a330076.R1.H1.lean (mjkang-estrella) and proofs/oeis-a330076.R1.H2.lean (huurou),
joined through reductions/oeis-a330076.R1.lean (eltociear). All three included verbatim below
except: each file's first import line is dropped, the trailing CRLF of the H2 file is normalized
to LF, and the two step files' final theorems are renamed `oeis_a330076_H1` /
`oeis_a330076_H2` so that this file's single root theorem is the only one of its kind. The
final theorem applies the reduction's main to the two renamed step proofs. -/


-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a330076.R1: the complete list of k with H k greater than d k split into its two inclusions

A330076 lists the `k` for which `H k > d k`, where `d k` is the number of divisors of `k` and
`H k` is the sum of `1 / (b - a)` over all pairs `a < b` of divisors of `k`. Erdős and Nicolas
conjectured that the sequence is finite with only the 14 terms listed by Amiram Eldar, and the
statement writes that as an equality between the set of such `k` and the 14-element finset
`{12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040}`.

The equality splits into its two inclusions:

* `H1` (nothing missing): every positive `k` with `H k > d k` is one of the fourteen. This
  ranges over all `k`; `H` sums over the divisor pairs, so this is the quantitative half about
  how large `H` can be relative to the divisor count — the open one.
* `H2` (the fourteen witnesses): each listed `k` is positive and satisfies the strict
  inequality. This is a finite rational computation on the divisors of the listed numbers.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a330076_R1

open OMA.S_oeis_a330076

/-- Every k with H k greater than d k is in the list: the exhaustive half. -/
def H1 : Prop :=
  {k : ℕ | 0 < k ∧ H k > ((k.divisors.card : ℕ) : ℚ)} ⊆ (({12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040} : Finset ℕ) : Set ℕ)

/-- Each of the fourteen listed k satisfies the inequality: the finite half. -/
def H2 : Prop :=
  (({12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040} : Finset ℕ) : Set ℕ) ⊆ {k : ℕ | 0 < k ∧ H k > ((k.divisors.card : ℕ) : ℚ)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330076.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a330076_R1


/-!
# Reciprocal gaps between divisors

For every positive n with H(n) > d(n), n is one of the fourteen listed numbers.
The sum takes every pair of positive divisors a < b once.

-- Credit: P. Erdős and J.-L. Nicolas, On functions connected with prime
divisors of an integer (1989), p. 390. OEIS entry by Amiram Eldar.
-- Source: https://oeis.org/A330076
-- Credit: @JeremyDevs for the Lean statement and @eltociear for the reduction.
-- Credit: The Omega Institute for the proof, formalization, induction,
analytic and arithmetic estimates, and residue trees in trureturing.
-- Source: https://github.com/the-omega-institute/trureturing/tree/223a89cf0e74d7d425c5144ed40ce11f8b7b16ca/D5/S3/Arith/Divisors/ErdosNicolas
SPDX-License-Identifier: Apache-2.0. See the repository LICENSE.

-- Credit: @mjkang-estrella for the adaptation, new exponent grid and
certificate proofs, and the translation to this statement.

This file modifies and combines the named modules from the cited source
for this version of Lean. In particular, strong induction now only needs
base witnesses at the fourteen exceptions. The new grid below handles the
main exponent box and both classes of lifts. The residue argument and its
finite data are adapted from the cited proof.
-/

-- Basic
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

def pairSum (S : Finset ℕ) : ℚ :=
  ∑ d ∈ S, ∑ e ∈ S, if d < e then ((e - d : ℕ) : ℚ)⁻¹ else 0

def hHat (n : ℕ) : ℚ := pairSum n.divisors

def exceptions : Finset ℕ :=
  {12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040}

def Good (n : ℕ) : Prop :=
  if n ∈ exceptions then
    (n.divisors.card : ℚ) < hHat n ∧ 7 * hHat n < 8 * (n.divisors.card : ℚ)
  else hHat n < (n.divisors.card : ℚ)

def ErdosNicolasClaim : Prop :=
  ∀ n : ℕ, 5040 < n → hHat n < (n.divisors.card : ℚ)

theorem pairSum_mul_image (p : ℕ) (S : Finset ℕ) :
    pairSum (S.image (p * ·)) = pairSum S / (p : ℚ) := by
  by_cases hp0 : p = 0
  · subst p
    simp only [pairSum, zero_mul, Nat.cast_zero, div_zero]
    apply sum_eq_zero
    intro x hx
    obtain ⟨d, _, rfl⟩ := mem_image.mp hx
    apply sum_eq_zero
    intro y hy
    obtain ⟨e, _, rfl⟩ := mem_image.mp hy
    simp
  have hp : 0 < p := Nat.pos_of_ne_zero hp0
  have hinj : Function.Injective (p * ·) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left hp h
  unfold pairSum
  simp only [sum_image hinj.injOn]
  simp_rw [Nat.mul_lt_mul_left hp, ← Nat.mul_sub_left_distrib, Nat.cast_mul,
    mul_inv_rev]
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro d _
  rw [sum_mul]
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp [mul_comm]

theorem sum_inv_dist (S : Finset ℕ) :
    (∑ d ∈ S, ∑ e ∈ S, ((Nat.dist d e : ℕ) : ℚ)⁻¹) = 2 * pairSum S := by
  have hpoint (d e : ℕ) : ((Nat.dist d e : ℕ) : ℚ)⁻¹ =
      (if d < e then ((e - d : ℕ) : ℚ)⁻¹ else 0) +
      (if e < d then ((d - e : ℕ) : ℚ)⁻¹ else 0) := by
    rcases lt_trichotomy d e with h | rfl | h
    · simp [h, Nat.not_lt.mpr h.le, Nat.dist_eq_sub_of_le h.le]
    · simp [Nat.dist_self]
    · simp [h, Nat.not_lt.mpr h.le, Nat.dist_eq_sub_of_le_right h.le]
  simp_rw [hpoint, sum_add_distrib]
  have hswap : (∑ d ∈ S, ∑ e ∈ S,
      if e < d then ((d - e : ℕ) : ℚ)⁻¹ else 0) = pairSum S := by
    rw [sum_comm]
    rfl
  change pairSum S + _ = _
  rw [hswap]
  ring

private theorem exponent_le_pow {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : k + 1 ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hpos : 1 ≤ p ^ k := Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero _ (by omega : p ≠ 0))
    nlinarith

private theorem prime_row_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ i ∈ range (k + 1), ((p ^ (k + 1) - p ^ i : ℕ) : ℚ)⁻¹) ≤ 1 := by
  have hpow : 0 < p ^ k := pow_pos hp.pos _
  have hgap (i : ℕ) (hi : i ∈ range (k + 1)) :
      p ^ k ≤ p ^ (k + 1) - p ^ i := by
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hpi := Nat.pow_le_pow_right hp.pos hi'
    have hp2 := hp.two_le
    have hmul : p ^ k + p ^ i ≤ p ^ (k + 1) := by
      rw [pow_succ]
      nlinarith
    omega
  calc
    _ ≤ ∑ _i ∈ range (k + 1), ((p ^ k : ℕ) : ℚ)⁻¹ := by
      apply sum_le_sum
      intro i hi
      exact inv_anti₀ (by exact_mod_cast hpow) (by exact_mod_cast hgap i hi)
    _ = ((k + 1 : ℕ) : ℚ) / ((p ^ k : ℕ) : ℚ) := by simp [div_eq_mul_inv]
    _ ≤ 1 := by
      apply (div_le_one (by exact_mod_cast hpow)).mpr
      exact_mod_cast exponent_le_pow hp.two_le k

theorem hHat_prime_pow_le {p : ℕ} (hp : p.Prime) (a : ℕ) : hHat (p ^ a) ≤ a := by
  unfold hHat pairSum
  simp only [Nat.sum_divisors_prime_pow hp]
  rw [sum_comm]
  have hrow (j : ℕ) (hj : j ∈ range (a + 1)) :
      (∑ i ∈ range (a + 1),
        if p ^ i < p ^ j then ((p ^ j - p ^ i : ℕ) : ℚ)⁻¹ else 0) =
      ∑ i ∈ range j, ((p ^ j - p ^ i : ℕ) : ℚ)⁻¹ := by
    calc
      _ = ∑ i ∈ range j,
          if p ^ i < p ^ j then ((p ^ j - p ^ i : ℕ) : ℚ)⁻¹ else 0 := by
        symm
        apply sum_subset (range_mono (Nat.le_of_lt (mem_range.mp hj)))
        intro i _ hi
        have hij : ¬ i < j := by simpa only [mem_range] using hi
        simp only [Nat.pow_lt_pow_iff_right hp.one_lt, hij, ↓reduceIte]
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        have hij : i < j := mem_range.mp hi
        simp only [(Nat.pow_lt_pow_iff_right hp.one_lt).mpr hij, ↓reduceIte]
  rw [show (∑ j ∈ range (a + 1), ∑ i ∈ range (a + 1),
      if p ^ i < p ^ j then ((p ^ j - p ^ i : ℕ) : ℚ)⁻¹ else 0) =
      ∑ j ∈ range (a + 1), ∑ i ∈ range j,
        ((p ^ j - p ^ i : ℕ) : ℚ)⁻¹ from sum_congr rfl hrow]
  clear hrow
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have h := prime_row_bound hp a
    rw [Nat.cast_add, Nat.cast_one]
    linarith

end D5.S3.Arith.ErdosNicolas
end

-- PairChecker
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def pairNat (c : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  (ds.map fun x => (ds.map fun y => if x < y then c (y - x) else 0).sum).sum

def pairRat (ds : List ℕ) : ℚ :=
  (ds.map fun x => (ds.map fun y =>
    if x < y then ((y - x : ℕ) : ℚ)⁻¹ else 0).sum).sum

def pairUpper (Q : ℕ) (ds : List ℕ) : ℕ := pairNat (ceilDiv Q) ds

def pairLower (Q : ℕ) (ds : List ℕ) : ℕ := pairNat (Q / ·) ds

private theorem ceilDiv_mul_ge (a b : ℕ) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hdiv := Nat.mod_add_div (a + b - 1) b
  unfold ceilDiv
  rw [Nat.mul_comm b] at hdiv
  omega

private theorem floor_reciprocal_le (Q g : ℕ) (hg : 0 < g) :
    (Q / g : ℕ) ≤ (Q : ℚ) * (g : ℚ)⁻¹ := by
  have h := Nat.div_mul_le_self Q g
  have h' : ((Q / g : ℕ) : ℚ) * g ≤ Q := by exact_mod_cast h
  exact (le_div_iff₀ (by exact_mod_cast hg)).mpr h'

theorem reciprocal_le_ceil (Q g : ℕ) :
    (Q : ℚ) * (g : ℚ)⁻¹ ≤ ceilDiv Q g := by
  by_cases hg : g = 0
  · simp [hg, ceilDiv]
  have hg : 0 < g := Nat.pos_of_ne_zero hg
  have h' : (Q : ℚ) ≤ (ceilDiv Q g : ℚ) * g := by
    exact_mod_cast ceilDiv_mul_ge Q g hg
  exact (div_le_iff₀ (by exact_mod_cast hg)).mpr h'

private theorem sum_cast (xs : List ℕ) :
    ((xs.sum : ℕ) : ℚ) = (xs.map (Nat.cast : ℕ → ℚ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sum_scale (xs : List ℚ) (Q : ℚ) :
    Q * xs.sum = (xs.map (Q * ·)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private theorem sum_compare (xs : List ℕ) (f g : ℕ → ℚ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem sum_list_finset (xs : List ℕ) (hx : xs.Nodup) (f : ℕ → ℚ) :
    (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp hx
    simp [List.toFinset_cons, h.1, ih h.2]

theorem pairRat_eq_pairSum (ds : List ℕ) (hd : ds.Nodup) :
    pairRat ds = pairSum ds.toFinset := by
  unfold pairRat pairSum
  rw [sum_list_finset ds hd]
  exact Finset.sum_congr rfl fun x _ => sum_list_finset ds hd _

private theorem pair_rounding_bounds (Q : ℕ) (ds : List ℕ) :
    (pairLower Q ds : ℚ) ≤ Q * pairRat ds ∧
      (Q : ℚ) * pairRat ds ≤ pairUpper Q ds := by
  have point (x y : ℕ) :
      ((if x < y then Q / (y - x) else 0 : ℕ) : ℚ) ≤
        (Q : ℚ) * (if x < y then ((y - x : ℕ) : ℚ)⁻¹ else 0) ∧
      (Q : ℚ) * (if x < y then ((y - x : ℕ) : ℚ)⁻¹ else 0) ≤
        ((if x < y then ceilDiv Q (y - x) else 0 : ℕ) : ℚ) := by
    split_ifs with h
    · exact ⟨floor_reciprocal_le Q _ (Nat.sub_pos_of_lt h),
        reciprocal_le_ceil Q _⟩
    · simp
  unfold pairLower pairUpper pairNat pairRat
  simp only [sum_cast, List.map_map, Function.comp_def, sum_scale]
  constructor
  · apply sum_compare
    intro x _
    exact sum_compare ds _ _ fun y _ => (point x y).1
  · apply sum_compare
    intro x _
    exact sum_compare ds _ _ fun y _ => (point x y).2

theorem hHat_lt_of_pairUpper {n Q t : ℕ} {ds : List ℕ}
    (hQ : 0 < Q) (hd : ds.Nodup) (he : ds.toFinset = n.divisors)
    (ht : n.divisors.card = t) (h : pairUpper Q ds < Q * t) : hHat n < (n.divisors.card : ℚ) := by
  have hb := (pair_rounding_bounds Q ds).2
  rw [pairRat_eq_pairSum ds hd, he] at hb
  have hh : (pairUpper Q ds : ℚ) < (Q : ℚ) * t := by exact_mod_cast h
  rw [ht]
  change hHat n < (t : ℚ)
  have hq : (0 : ℚ) < Q := by exact_mod_cast hQ
  change (Q : ℚ) * hHat n ≤ _ at hb
  nlinarith

theorem exceptional_of_pairBounds {n Q t : ℕ} {ds : List ℕ}
    (hQ : 0 < Q) (hd : ds.Nodup) (he : ds.toFinset = n.divisors)
    (ht : n.divisors.card = t) (hlo : Q * t < pairLower Q ds)
    (hhi : 7 * pairUpper Q ds < 8 * Q * t) :
    (n.divisors.card : ℚ) < hHat n ∧ 7 * hHat n < 8 * (n.divisors.card : ℚ) := by
  obtain ⟨hl, hu⟩ := pair_rounding_bounds Q ds
  rw [pairRat_eq_pairSum ds hd, he] at hl hu
  change (pairLower Q ds : ℚ) ≤ (Q : ℚ) * hHat n at hl
  change (Q : ℚ) * hHat n ≤ (pairUpper Q ds : ℚ) at hu
  have hlo' : (Q : ℚ) * t < pairLower Q ds := by exact_mod_cast hlo
  have hhi' : (7 : ℚ) * pairUpper Q ds < 8 * Q * t := by exact_mod_cast hhi
  have hq : (0 : ℚ) < Q := by exact_mod_cast hQ
  rw [ht]
  constructor <;> nlinarith

end D5.S3.Arith.ErdosNicolas
end

-- DivisorBlocks
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

theorem prime_power_mul_div {p a m : ℕ} (hp : 0 < p) (ha : 0 < a) :
    (p ^ a * m) / p = p ^ (a - 1) * m := by
  have hpow : p ^ a * m = p * (p ^ (a - 1) * m) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]
  rw [hpow, Nat.mul_div_right _ hp]

theorem prime_power_divisors_partition {p a m : ℕ} (hp : p.Prime)
    (ha : 0 < a) :
    (p ^ a * m).divisors =
      m.divisors ∪ (p ^ (a - 1) * m).divisors.image (p * ·) := by
  by_cases hm : m = 0
  · simp [hm]
  have hn : p ^ a * m ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm
  have hq : p ^ (a - 1) * m ≠ 0 :=
    Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm
  have hpow : p ^ a * m = p * (p ^ (a - 1) * m) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]
  ext d
  simp only [mem_union, mem_image, Nat.mem_divisors]
  constructor
  · intro hd
    by_cases hpd : p ∣ d
    · right
      obtain ⟨e, rfl⟩ := hpd
      refine ⟨e, ⟨?_, hq⟩, rfl⟩
      rw [hpow] at hd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd.1
    · left
      refine ⟨?_, hm⟩
      exact (hp.coprime_pow_of_not_dvd hpd).dvd_of_dvd_mul_left hd.1
  · rintro (⟨hd, _⟩ | ⟨e, ⟨he, _⟩, rfl⟩)
    · exact ⟨hd.trans (dvd_mul_left m (p ^ a)), hn⟩
    · refine ⟨?_, hn⟩
      rw [hpow]
      exact Nat.mul_dvd_mul_left p he

theorem prime_power_divisor_blocks_disjoint {p a m : ℕ} (hpm : ¬p ∣ m) :
    Disjoint m.divisors ((p ^ (a - 1) * m).divisors.image (p * ·)) := by
  apply Finset.disjoint_left.mpr
  intro d hd hb
  obtain ⟨e, _, rfl⟩ := mem_image.mp hb
  exact hpm ((dvd_mul_right p e).trans (Nat.dvd_of_mem_divisors hd))

theorem card_divisors_prime_power_mul {p m : ℕ} (hp : p.Prime)
    (hpm : ¬p ∣ m) (a : ℕ) :
    (p ^ a * m).divisors.card = (a + 1) * m.divisors.card := by
  rw [(hp.coprime_pow_of_not_dvd hpm).symm.card_divisors_mul,
    Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem prime_power_divisor_block_card {p a m : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hpm : ¬p ∣ m) :
    ((p ^ (a - 1) * m).divisors.image (p * ·)).card = a * m.divisors.card := by
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
    card_divisors_prime_power_mul hp hpm, Nat.sub_add_cancel ha]

end D5.S3.Arith.ErdosNicolas
end

-- DivisorChecker
section
namespace D5.S3.Arith.ErdosNicolas

def checkPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all
    (fun d => decide (d < 2) || decide (p % d ≠ 0))

theorem checkPrime_iff (p : ℕ) : checkPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.mem_range]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    intro d hd hds hdiv
    have ht := h d (by omega)
    rcases ht with ht | ht
    · omega
    · exact ht (Nat.mod_eq_zero_of_dvd hdiv)
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    intro d hd
    by_cases hsmall : d < 2
    · exact Or.inl hsmall
    · exact Or.inr (fun hz => h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz))

def certificatePrimeDecidable (p : ℕ) : Decidable p.Prime :=
  decidable_of_iff' (checkPrime p = true) (checkPrime_iff p).symm

def factorValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, a) :: fs => p ^ a * factorValue fs

def factorTau : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, a) :: fs => (a + 1) * factorTau fs

def checkFactors : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, _) :: fs =>
      @decide p.Prime (certificatePrimeDecidable p) &&
        decide (¬p ∣ factorValue fs) && checkFactors fs

theorem checkFactors_sound {fs : List (ℕ × ℕ)} (h : checkFactors fs = true) :
    0 < factorValue fs ∧ (factorValue fs).divisors.card = factorTau fs := by
  induction fs with
  | nil => simp [factorValue, factorTau]
  | cons v fs ih =>
    rcases v with ⟨p, a⟩
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hm, ht⟩ := ih h.2
    constructor
    · exact Nat.mul_pos (pow_pos h.1.1.pos _) hm
    · change (p ^ a * factorValue fs).divisors.card = (a + 1) * factorTau fs
      rw [card_divisors_prime_power_mul h.1.1 h.1.2, ← ht]

def checkIncreasing : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: ds => Nat.blt a b && checkIncreasing (b :: ds)

private theorem checkIncreasing_iff (ds : List ℕ) :
    checkIncreasing ds = true ↔ ds.IsChain (· < ·) := by
  induction ds with
  | nil => simp [checkIncreasing]
  | cons a ds ih =>
    cases ds with
    | nil => simp [checkIncreasing]
    | cons b ds =>
      change ((Nat.blt a b && checkIncreasing (b :: ds)) = true) ↔ _
      simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, ih,
        List.isChain_cons_cons]

def checkDivisors (n : ℕ) (fs : List (ℕ × ℕ)) (ds : List ℕ) : Bool :=
  checkFactors fs && decide (factorValue fs = n) &&
    checkIncreasing ds &&
    ds.all (fun d => decide (0 < d ∧ d ∣ n)) &&
    decide (ds.length = factorTau fs)

theorem checkDivisors_sound {n : ℕ} {fs : List (ℕ × ℕ)} {ds : List ℕ}
    (h : checkDivisors n fs ds = true) :
    ds.Pairwise (· < ·) ∧ ds.toFinset = n.divisors ∧ n.divisors.card = ds.length := by
  simp only [checkDivisors, Bool.and_eq_true, decide_eq_true_eq, checkIncreasing_iff,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hf, hn⟩, hs⟩, hd⟩, hl⟩ := h
  obtain ⟨hnpos, ht⟩ := checkFactors_sound hf
  rw [hn] at hnpos ht
  have hsorted : ds.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hs
  have hsub : ds.toFinset ⊆ n.divisors := by
    intro d hdmem
    exact Nat.mem_divisors.mpr ⟨(hd d (List.mem_toFinset.mp hdmem)).2, hnpos.ne'⟩
  have hcard : ds.toFinset.card = n.divisors.card := by
    rw [List.toFinset_card_of_nodup hsorted.nodup]
    exact hl.trans ht.symm
  exact ⟨hsorted, Finset.eq_of_subset_of_card_le hsub hcard.ge, ht.trans hl.symm⟩

end D5.S3.Arith.ErdosNicolas
end

-- FiniteChecker
section
namespace D5.S3.Arith.ErdosNicolas

structure NumberCertificate where
  number : ℕ
  factors : List (ℕ × ℕ)
  divisors : List ℕ

def checkGood (Q : ℕ) (c : NumberCertificate) : Bool :=
  decide (0 < Q) && checkDivisors c.number c.factors c.divisors &&
    if c.number ∈ exceptions then
      decide (Q * c.divisors.length < pairLower Q c.divisors ∧
        7 * pairUpper Q c.divisors < 8 * Q * c.divisors.length)
    else decide (pairUpper Q c.divisors < Q * c.divisors.length)

theorem checkGood_sound {Q : ℕ} {c : NumberCertificate} (h : checkGood Q c = true) :
    Good c.number := by
  unfold checkGood at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hQ', hd⟩, hbound⟩ := h
  obtain ⟨hs, he, ht⟩ := checkDivisors_sound hd
  unfold Good
  split_ifs with hn
  · rw [if_pos hn] at hbound
    obtain ⟨hl, hu⟩ := of_decide_eq_true hbound
    exact exceptional_of_pairBounds hQ' hs.nodup he ht hl hu
  · rw [if_neg hn] at hbound
    exact hHat_lt_of_pairUpper hQ' hs.nodup he ht (of_decide_eq_true hbound)

def checkGoodBlock (Q : ℕ) : ℕ → List NumberCertificate → Bool
  | _, [] => true
  | start, c :: cs =>
      decide (c.number = start) && checkGood Q c && checkGoodBlock Q (start + 1) cs

theorem checkGoodBlock_append (Q start : ℕ) (xs ys : List NumberCertificate) :
    checkGoodBlock Q start (xs ++ ys) =
      (checkGoodBlock Q start xs && checkGoodBlock Q (start + xs.length) ys) := by
  induction xs generalizing start with
  | nil => simp [checkGoodBlock]
  | cons c xs ih =>
    simp [checkGoodBlock, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Bool.and_assoc]

theorem checkGoodBlock_sound {Q start : ℕ} {cs : List NumberCertificate}
    (h : checkGoodBlock Q start cs = true) :
    ∀ n, start ≤ n → n < start + cs.length → Good n := by
  induction cs generalizing start with
  | nil => intro n hn hlast; simp only [List.length_nil, Nat.add_zero] at hlast; omega
  | cons c cs ih =>
    simp only [checkGoodBlock, Bool.and_eq_true, decide_eq_true_eq] at h
    intro n hn hlast
    by_cases he : n = start
    · subst n
      rw [← h.1.1]
      exact checkGood_sound h.1.2
    · apply ih h.2 n <;> simp only [List.length_cons] at hlast <;> omega

private theorem checkGoodList_sound {Q : ℕ} {cs : List NumberCertificate}
    (h : cs.all (checkGood Q) = true) :
    ∀ c ∈ cs, Good c.number := by
  intro c hc
  exact checkGood_sound ((List.all_eq_true.mp h) c hc)

def certifiedValues (cs : List NumberCertificate) : Finset ℕ :=
  (cs.map NumberCertificate.number).toFinset

theorem good_of_mem_certifiedValues {Q n : ℕ} {cs : List NumberCertificate}
    (h : cs.all (checkGood Q) = true) (hn : n ∈ certifiedValues cs) : Good n := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  exact checkGoodList_sound h c hc

end D5.S3.Arith.ErdosNicolas
end

-- TentKernel
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

def K (L r : ℕ) : ℚ :=
  if r ≤ L then 2 / L - r / (L : ℚ) ^ 2 else (r : ℚ)⁻¹

def w (L g : ℕ) : ℚ := ((L - g : ℕ) : ℚ) ^ 2 / ((L : ℚ) ^ 2 * g)

@[simp] theorem K_zero (L : ℕ) : K L 0 = 2 / L := by simp [K]

theorem K_of_le {L r : ℕ} (h : r ≤ L) :
    K L r = 2 / L - r / (L : ℚ) ^ 2 := by simp [K, h]

private theorem K_of_ge {L r : ℕ} (hL : 0 < L) (h : L ≤ r) :
    K L r = (r : ℚ)⁻¹ := by
  by_cases he : r ≤ L
  · have hr : r = L := le_antisymm he h
    subst r
    rw [K_of_le le_rfl]
    have hn : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
    ring
  · simp [K, he]

private theorem K_nonneg (L r : ℕ) : 0 ≤ K L r := by
  by_cases hL0 : L = 0
  · subst L
    by_cases hr : r = 0
    · subst r
      norm_num [K]
    · simp [K, hr, inv_nonneg.mpr (show (0 : ℚ) ≤ r by positivity)]
  have hL : 0 < L := Nat.pos_of_ne_zero hL0
  by_cases hr : r ≤ L
  · rw [K_of_le hr]
    have hLq : (0 : ℚ) < L := by exact_mod_cast hL
    have hrq : (r : ℚ) ≤ L := by exact_mod_cast hr
    apply (sub_nonneg.mpr ?_)
    apply (div_le_iff₀ (sq_pos_of_pos hLq)).mpr
    field_simp
    nlinarith
  · simp only [K, if_neg hr]
    positivity

theorem w_nonneg (L g : ℕ) : 0 ≤ w L g := by unfold w; positivity

theorem inv_eq_K_add_w {L g : ℕ} (hg : 0 < g) :
    (g : ℚ)⁻¹ = K L g + w L g := by
  by_cases hL0 : L = 0
  · subst L
    simp [K, w, Nat.not_le.mpr hg]
  have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL0
  have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  by_cases h : g ≤ L
  · rw [K_of_le h, w, Nat.cast_sub h]
    field_simp
    ring
  · simp [K, h, w, Nat.sub_eq_zero_of_le (le_of_not_ge h)]

theorem K_le_inv {L g : ℕ} (hg : 0 < g) :
    K L g ≤ (g : ℚ)⁻¹ := by
  rw [inv_eq_K_add_w hg]
  exact le_add_of_nonneg_right (w_nonneg L g)

def secondDifference (f : ℕ → ℚ) (s : ℕ) : ℚ :=
  if s = 0 then 0 else f (s - 1) - 2 * f s + f (s + 1)

private theorem finite_tent_expansion (f : ℕ → ℚ) {M r : ℕ} (hr : r ≤ M) :
    f r = f M + (M - r : ℕ) * (f M - f (M + 1)) +
      ∑ s ∈ range (M + 1), (s - r : ℕ) * secondDifference f s := by
  induction M with
  | zero =>
      have : r = 0 := by omega
      subst r
      simp
  | succ M ih =>
      by_cases he : r = M + 1
      · subst r
        have hz : ∀ s ∈ range (M + 1 + 1), (s - (M + 1) : ℕ) = 0 := by
          intro s hs
          simp only [mem_range] at hs
          omega
        have hzsum : (∑ s ∈ range (M + 1 + 1),
            ((s - (M + 1) : ℕ) : ℚ) * secondDifference f s) = 0 := by
          apply sum_eq_zero
          intro s hs
          rw [hz s hs]
          simp
        rw [hzsum]
        simp
      · have hrM : r ≤ M := by omega
        have hc : ((M + 1 - r : ℕ) : ℚ) = (M - r : ℕ) + 1 := by
          rw [show M + 1 - r = (M - r) + 1 by omega]
          push_cast
          rfl
        have hd : secondDifference f (M + 1) =
            f M - 2 * f (M + 1) + f (M + 1 + 1) := by
          simp [secondDifference]
        rw [sum_range_succ, hd, hc]
        have hi := ih hrM
        linear_combination hi

private theorem K_decreasing {L : ℕ} (hL : 0 < L) (s : ℕ) :
    K L (s + 1) ≤ K L s := by
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  by_cases hs : s + 1 ≤ L
  · rw [K_of_le hs, K_of_le (by omega : s ≤ L)]
    push_cast
    have he : 2 / (L : ℚ) - ((s : ℚ) + 1) / (L : ℚ) ^ 2 =
        2 / (L : ℚ) - (s : ℚ) / (L : ℚ) ^ 2 - 1 / (L : ℚ) ^ 2 := by ring
    rw [he]
    exact sub_le_self _ (by positivity)
  · rw [K_of_ge hL (by omega : L ≤ s + 1), K_of_ge hL (by omega : L ≤ s)]
    apply inv_anti₀ (by exact_mod_cast (by omega : 0 < s))
    exact_mod_cast (Nat.le_succ s)

private theorem K_secondDifference_nonneg {L : ℕ} (hL : 0 < L) (s : ℕ) :
    0 ≤ secondDifference (K L) s := by
  by_cases hs0 : s = 0
  · simp [secondDifference, hs0]
  simp only [secondDifference, if_neg hs0]
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hs : 0 < s := by omega
  have hsq : (0 : ℚ) < s := by exact_mod_cast hs
  have hsq1 : (0 : ℚ) < s + 1 := by positivity
  have hcast : ((s - 1 : ℕ) : ℚ) = s - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s)]
    norm_num
  rcases lt_trichotomy s L with h | h | h
  · rw [K_of_le (by omega : s - 1 ≤ L), K_of_le h.le,
      K_of_le (by omega : s + 1 ≤ L), hcast]
    push_cast
    ring_nf
    exact le_rfl
  · subst s
    rw [K_of_le (by omega : L - 1 ≤ L), K_of_ge hL le_rfl,
      K_of_ge hL (by omega : L ≤ L + 1), hcast]
    push_cast
    have he : 2 / (L : ℚ) - ((L : ℚ) - 1) / (L : ℚ) ^ 2 -
        2 * (L : ℚ)⁻¹ + ((L : ℚ) + 1)⁻¹ =
        1 / ((L : ℚ) ^ 2 * (L + 1)) := by field_simp; ring
    rw [he]
    positivity
  · have hs1 : (0 : ℚ) < s - 1 := by
      have hsq2 : (1 : ℚ) < s := by exact_mod_cast (by omega : 1 < s)
      linarith
    rw [K_of_ge hL (by omega : L ≤ s - 1), K_of_ge hL h.le,
      K_of_ge hL (by omega : L ≤ s + 1), hcast]
    push_cast
    have he : ((s : ℚ) - 1)⁻¹ - 2 * (s : ℚ)⁻¹ + ((s : ℚ) + 1)⁻¹ =
        2 / (((s : ℚ) - 1) * s * (s + 1)) := by
      field_simp
      ring
    rw [he]
    positivity

private theorem overlap_card (s : ℕ) (x y : ℤ) :
    ((Ico x (x + s) ∩ Ico y (y + s)).card : ℚ) =
      ((s - (x - y).natAbs : ℕ) : ℚ) := by
  rw [Ico_inter_Ico, Int.card_Ico]
  congr 1
  have habs := Int.natCast_natAbs (x - y)
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left (by omega : x + (s : ℤ) ≤ y + s)]
    rw [abs_of_nonpos (by omega : x - y ≤ 0)] at habs
    omega
  · rw [max_eq_left h, min_eq_right (by omega : y + (s : ℤ) ≤ x + s)]
    rw [abs_of_nonneg (by omega : 0 ≤ x - y)] at habs
    omega

private theorem tent_psd {ι : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ) (s : ℕ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * ((s - (x i - x j).natAbs : ℕ) : ℚ) := by
  classical
  let I : ι → Finset ℤ := fun i => Ico (x i) (x i + s)
  let U := S.biUnion I
  let v : ι → ℤ → ℚ := fun i u => if u ∈ I i then c i else 0
  have he : ∀ i ∈ S, ∀ j ∈ S,
      c i * c j * ((s - (x i - x j).natAbs : ℕ) : ℚ) =
        ∑ u ∈ U, v i u * v j u := by
    intro i hi j hj
    have hf : U.filter (fun u => u ∈ I i ∧ u ∈ I j) = I i ∩ I j := by
      ext u
      simp only [mem_filter, mem_inter]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨mem_biUnion.mpr ⟨i, hi, h.1⟩, h⟩
    calc
      _ = ∑ u ∈ U.filter (fun u => u ∈ I i ∧ u ∈ I j), c i * c j := by
        rw [hf, sum_const]
        simp only [nsmul_eq_mul]
        rw [show ((I i ∩ I j).card : ℚ) =
          ((s - (x i - x j).natAbs : ℕ) : ℚ) from overlap_card s (x i) (x j)]
        ring
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro u hu
        by_cases hiu : u ∈ I i <;> by_cases hju : u ∈ I j <;> simp [v, hiu, hju]
  have hgram : (∑ i ∈ S, ∑ j ∈ S,
      c i * c j * ((s - (x i - x j).natAbs : ℕ) : ℚ)) =
      ∑ u ∈ U, (∑ i ∈ S, v i u) ^ 2 := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, ∑ u ∈ U, v i u * v j u := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        exact he i hi j hj
      _ = ∑ i ∈ S, ∑ u ∈ U, ∑ j ∈ S, v i u * v j u := by
        apply sum_congr rfl
        intro i hi
        rw [sum_comm]
      _ = ∑ u ∈ U, ∑ i ∈ S, ∑ j ∈ S, v i u * v j u := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro u hu
        simp_rw [← mul_sum]
        rw [← sum_mul, pow_two]
  rw [hgram]
  exact sum_nonneg (fun u hu => sq_nonneg _)

private def quadratic {ι : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ)
    (f : ℕ → ℚ) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S, c i * c j * f (x i - x j).natAbs

private theorem quadratic_add {ι : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ)
    (f g : ℕ → ℚ) :
    quadratic S x c (fun r => f r + g r) = quadratic S x c f + quadratic S x c g := by
  simp [quadratic, mul_add, sum_add_distrib]

private theorem quadratic_scale {ι : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ)
    (a : ℚ) (f : ℕ → ℚ) :
    quadratic S x c (fun r => a * f r) = a * quadratic S x c f := by
  unfold quadratic
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, a * (c i * c j * f (x i - x j).natAbs) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      ring
    _ = _ := by simp_rw [← mul_sum]

private theorem quadratic_sum {ι κ : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ)
    (T : Finset κ) (f : κ → ℕ → ℚ) :
    quadratic S x c (fun r => ∑ k ∈ T, f k r) = ∑ k ∈ T, quadratic S x c (f k) := by
  unfold quadratic
  simp_rw [mul_sum]
  calc
    _ = ∑ i ∈ S, ∑ k ∈ T, ∑ j ∈ S,
        c i * c j * f k (x i - x j).natAbs := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _ = _ := sum_comm

private theorem quadratic_const {ι : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ)
    (a : ℚ) : quadratic S x c (fun _ => a) = a * (∑ i ∈ S, c i) ^ 2 := by
  have he : quadratic S x c (fun _ => a) = a * quadratic S x c (fun _ => 1) := by
    simpa using quadratic_scale S x c a (fun _ => 1)
  rw [he]
  unfold quadratic
  simp only [mul_one]
  simp_rw [← mul_sum, ← sum_mul]
  ring

theorem kernel_psd {ι : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ)
    {L : ℕ} (hL : 0 < L) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * K L (x i - x j).natAbs := by
  classical
  let M := ∑ i ∈ S, ∑ j ∈ S, (x i - x j).natAbs
  have hbound : ∀ i ∈ S, ∀ j ∈ S, (x i - x j).natAbs ≤ M := by
    intro i hi j hj
    have h₁ : (x i - x j).natAbs ≤ ∑ k ∈ S, (x i - x k).natAbs :=
      single_le_sum (f := fun k => (x i - x k).natAbs)
        (fun _ _ => Nat.zero_le _) hj
    have h₂ : (∑ k ∈ S, (x i - x k).natAbs) ≤ M := by
      dsimp [M]
      exact single_le_sum (f := fun k => ∑ j ∈ S, (x k - x j).natAbs)
        (fun _ _ => Nat.zero_le _) hi
    exact h₁.trans h₂
  change 0 ≤ quadratic S x c (K L)
  have he : quadratic S x c (K L) = quadratic S x c (fun r =>
      K L M + ((M - r : ℕ) : ℚ) * (K L M - K L (M + 1)) +
        ∑ s ∈ range (M + 1), ((s - r : ℕ) : ℚ) * secondDifference (K L) s) := by
    unfold quadratic
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    exact congrArg (fun z : ℚ => c i * c j * z)
      (finite_tent_expansion (K L) (hbound i hi j hj))
  rw [he, quadratic_add, quadratic_add, quadratic_const, quadratic_sum]
  apply add_nonneg
  · apply add_nonneg
    · exact mul_nonneg (K_nonneg L M) (sq_nonneg _)
    · have heq : quadratic S x c (fun r =>
          ((M - r : ℕ) : ℚ) * (K L M - K L (M + 1))) =
          (K L M - K L (M + 1)) *
            quadratic S x c (fun r => ((M - r : ℕ) : ℚ)) := by
        simpa only [mul_comm] using
          quadratic_scale S x c (K L M - K L (M + 1))
            (fun r => ((M - r : ℕ) : ℚ))
      rw [heq]
      exact mul_nonneg (sub_nonneg.mpr (K_decreasing hL M)) (tent_psd S x c M)
  · apply sum_nonneg
    intro s hs
    have heq : quadratic S x c (fun r =>
        ((s - r : ℕ) : ℚ) * secondDifference (K L) s) =
        secondDifference (K L) s *
          quadratic S x c (fun r => ((s - r : ℕ) : ℚ)) := by
      simpa only [mul_comm] using quadratic_scale S x c
        (secondDifference (K L) s) (fun r => ((s - r : ℕ) : ℚ))
    rw [heq]
    exact mul_nonneg (K_secondDifference_nonneg hL s) (tent_psd S x c s)

def energy (L : ℕ) (A B : Finset ℕ) : ℚ :=
  ∑ x ∈ A, ∑ y ∈ B, K L (Nat.dist x y)

theorem energy_nonneg (L : ℕ) (A B : Finset ℕ) :
    0 ≤ energy L A B := by
  exact sum_nonneg (fun x hx => sum_nonneg (fun y hy => K_nonneg L _))

private theorem energy_symm (L : ℕ) (A B : Finset ℕ) : energy L A B = energy L B A := by
  unfold energy
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro x hx
  rw [Nat.dist_comm]

theorem int_distance (x y : ℕ) : ((x : ℤ) - (y : ℤ)).natAbs = Nat.dist x y := by
  rcases le_total x y with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h, Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h, Nat.dist_eq_sub_of_le_right h]

theorem energy_sq_le {L : ℕ} (hL : 0 < L) (A B : Finset ℕ) :
    energy L A B ^ 2 ≤ energy L A A * energy L B B := by
  classical
  have hquad : ∀ u : ℚ,
      0 ≤ energy L A A * (u * u) + 2 * energy L A B * u + energy L B B := by
    intro u
    have hp := kernel_psd (A.disjSum B)
      (Sum.elim (fun x : ℕ => (x : ℤ)) (fun x : ℕ => (x : ℤ)))
      (Sum.elim (fun _ : ℕ => u) (fun _ : ℕ => (1 : ℚ))) hL
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, int_distance] at hp
    have heq : (∑ i ∈ A, ((∑ j ∈ A, u * u * K L (Nat.dist i j)) +
          ∑ j ∈ B, u * 1 * K L (Nat.dist i j))) +
        (∑ i ∈ B, ((∑ j ∈ A, 1 * u * K L (Nat.dist i j)) +
          ∑ j ∈ B, 1 * 1 * K L (Nat.dist i j))) =
        energy L A A * (u * u) + 2 * energy L A B * u + energy L B B := by
      simp only [sum_add_distrib, one_mul, mul_one]
      simp_rw [← mul_sum]
      change (u * u * energy L A A + u * energy L A B) +
        (u * energy L B A + energy L B B) = _
      rw [energy_symm L B A]
      ring
    rw [heq] at hp
    exact hp
  have hd := discrim_le_zero hquad
  dsimp [discrim] at hd
  nlinarith

end D5.S3.Arith.ErdosNicolas
end

-- KernelCriterion
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

def criterionGap (a : ℕ) (p bA bB F : ℚ) : ℚ :=
  a + 1 - bA - a * bB / p - F

def KernelTest (a : ℕ) (p L bA bB F : ℚ) : Prop :=
  0 < criterionGap a p bA bB F ∧
    4 * a * (bA + 1 / L) * (bB / p + 1 / L) < (criterionGap a p bA bB F) ^ 2

private theorem kernel_criterion_algebra {a : ℕ} {p L bA bB F H C t : ℚ}
    (ht : 0 < t) (h : KernelTest a p L bA bB F)
    (hH : H ≤ bA * t + bB * a * t / p + C + F * t)
    (hC : C ^ 2 ≤ 4 * a * t ^ 2 * (bA + 1 / L) * (bB / p + 1 / L)) :
    H < ((a : ℚ) + 1) * t := by
  rcases h with ⟨hR, hsq⟩
  have htR : 0 < t * criterionGap a p bA bB F := mul_pos ht hR
  have hh := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos ht)
  have hC' : C ^ 2 < (t * criterionGap a p bA bB F) ^ 2 := by
    nlinarith only [hC, hh]
  have hlt : C < t * criterionGap a p bA bB F := by
    by_contra hn
    have he := mul_self_le_mul_self htR.le (le_of_not_gt hn)
    nlinarith only [hC', he]
  calc
    H ≤ bA * t + bB * a * t / p + C + F * t := hH
    _ < bA * t + bB * a * t / p + t * criterionGap a p bA bB F + F * t :=
      by linarith only [hlt]
    _ = ((a : ℚ) + 1) * t := by unfold criterionGap; ring

def crossInv (A B : Finset ℕ) : ℚ :=
  ∑ x ∈ A, ∑ y ∈ B, ((Nat.dist x y : ℕ) : ℚ)⁻¹

def crossResidual (L : ℕ) (A B : Finset ℕ) : ℚ :=
  ∑ x ∈ A, ∑ y ∈ B, w L (Nat.dist x y)

private theorem crossInv_symm (A B : Finset ℕ) : crossInv A B = crossInv B A := by
  unfold crossInv
  rw [sum_comm]
  simp_rw [Nat.dist_comm]

private theorem pairSum_union {A B : Finset ℕ} (hAB : Disjoint A B) :
    pairSum (A ∪ B) = pairSum A + pairSum B + crossInv A B := by
  have hfull : crossInv (A ∪ B) (A ∪ B) =
      crossInv A A + crossInv A B + crossInv B A + crossInv B B := by
    unfold crossInv
    rw [sum_union hAB]
    simp_rw [sum_union hAB, sum_add_distrib]
    ring
  have h := sum_inv_dist (A ∪ B)
  have hA := sum_inv_dist A
  have hB := sum_inv_dist B
  change crossInv (A ∪ B) (A ∪ B) = _ at h
  change crossInv A A = _ at hA
  change crossInv B B = _ at hB
  rw [hfull, crossInv_symm B A, hA, hB] at h
  linarith

private theorem crossInv_eq_energy_add_residual {L : ℕ}
    {A B : Finset ℕ} (hAB : Disjoint A B) :
    crossInv A B = energy L A B + crossResidual L A B := by
  unfold crossInv energy crossResidual
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  have hxy : x ≠ y := by
    intro he
    subst y
    exact (disjoint_left.mp hAB hx) hy
  exact inv_eq_K_add_w (Nat.dist_pos_of_ne hxy)

private theorem energy_self_le (L : ℕ) (A : Finset ℕ) :
    energy L A A ≤ 2 * (pairSum A + (A.card : ℚ) / L) := by
  have hpoint (x y : ℕ) : K L (Nat.dist x y) ≤
      ((Nat.dist x y : ℕ) : ℚ)⁻¹ + if x = y then 2 / (L : ℚ) else 0 := by
    by_cases hxy : x = y
    · subst y
      simp
    · simp only [if_neg hxy, add_zero]
      exact K_le_inv (Nat.dist_pos_of_ne hxy)
  calc
    energy L A A ≤ ∑ x ∈ A, ∑ y ∈ A,
        (((Nat.dist x y : ℕ) : ℚ)⁻¹ + if x = y then 2 / (L : ℚ) else 0) := by
      exact sum_le_sum fun x _ => sum_le_sum fun y _ => hpoint x y
    _ = 2 * (pairSum A + (A.card : ℚ) / L) := by
      simp_rw [sum_add_distrib]
      rw [sum_inv_dist]
      have hd : (∑ x ∈ A, ∑ y ∈ A, if x = y then 2 / (L : ℚ) else 0) =
          (A.card : ℚ) * (2 / L) := by
        calc
          _ = ∑ _x ∈ A, 2 / (L : ℚ) := by
            apply sum_congr rfl
            intro x hx
            simp [hx]
          _ = _ := by simp
      rw [hd]
      ring

theorem kernel_criterion_blocks {a L : ℕ} {A B : Finset ℕ} {p bA bB F : ℚ}
    (hL : 0 < L) (hAB : Disjoint A B) (ht : 0 < A.card)
    (hcard : B.card ≤ a * A.card)
    (hA : pairSum A ≤ bA * A.card)
    (hB : pairSum B ≤ bB * a * A.card / p)
    (hF : crossResidual L A B ≤ F * A.card)
    (hTest : KernelTest a p L bA bB F) :
    pairSum (A ∪ B) < ((a : ℚ) + 1) * A.card := by
  have hEA : energy L A A ≤ 2 * (A.card : ℚ) * (bA + 1 / L) := by
    calc
      _ ≤ 2 * (pairSum A + (A.card : ℚ) / L) := energy_self_le L A
      _ ≤ 2 * (bA * A.card + (A.card : ℚ) / L) := by linarith only [hA]
      _ = _ := by ring
  have hc : (B.card : ℚ) ≤ (a : ℚ) * A.card := by exact_mod_cast hcard
  have hEB : energy L B B ≤ 2 * a * (A.card : ℚ) * (bB / p + 1 / L) := by
    have h := energy_self_le L B
    have hcL := div_le_div_of_nonneg_right hc
      (show (0 : ℚ) ≤ L by positivity)
    calc
      _ ≤ 2 * (pairSum B + (a : ℚ) * A.card / L) := by linarith only [h, hcL]
      _ ≤ 2 * (bB * a * A.card / p + (a : ℚ) * A.card / L) :=
        by linarith only [hB]
      _ = _ := by ring
  have hEA0 := energy_nonneg L A A
  have hEB0 := energy_nonneg L B B
  have hC : energy L A B ^ 2 ≤
      4 * a * (A.card : ℚ) ^ 2 * (bA + 1 / L) * (bB / p + 1 / L) := by
    calc
      _ ≤ energy L A A * energy L B B := energy_sq_le hL A B
      _ ≤ (2 * (A.card : ℚ) * (bA + 1 / L)) *
          (2 * a * (A.card : ℚ) * (bB / p + 1 / L)) :=
        mul_le_mul hEA hEB hEB0 (hEA0.trans hEA)
      _ = _ := by ring
  apply kernel_criterion_algebra (by exact_mod_cast ht) hTest _ hC
  rw [pairSum_union hAB, crossInv_eq_energy_add_residual hAB]
  linarith only [hA, hB, hF]

theorem kernel_criterion_prime_power {p a m L : ℕ} {bA bB F : ℚ}
    (hp : p.Prime) (hpm : ¬p ∣ m) (hL : 0 < L)
    (hA : hHat m ≤ bA * m.divisors.card)
    (hB : hHat ((p ^ a * m) / p) ≤ bB * a * m.divisors.card)
    (hF : crossResidual L m.divisors
      (((p ^ a * m) / p).divisors.image (p * ·)) ≤ F * m.divisors.card)
    (hTest : KernelTest a p L bA bB F) :
    hHat (p ^ a * m) < ((p ^ a * m).divisors.card : ℚ) := by
  have hm : m ≠ 0 := fun h => hpm (h ▸ dvd_zero p)
  have ht : 0 < m.divisors.card := card_pos.mpr
    ⟨1, Nat.one_mem_divisors.mpr hm⟩
  by_cases ha0 : a = 0
  · subst a
    have htq : (0 : ℚ) < m.divisors.card := by exact_mod_cast ht
    have hres : 0 ≤ crossResidual L m.divisors
        (((p ^ 0 * m) / p).divisors.image (p * ·)) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => w_nonneg _ _
    have hF0 : 0 ≤ F := (mul_nonneg_iff_of_pos_right htq).mp (hres.trans hF)
    have hgap := hTest.1
    simp only [criterionGap, Nat.cast_zero, zero_add, mul_zero, zero_mul,
      zero_div, sub_zero] at hgap
    have hba : bA < 1 := by linarith only [hgap, hF0]
    simpa only [pow_zero, one_mul] using hA.trans_lt
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hba htq)
  have ha : 0 < a := Nat.pos_of_ne_zero ha0
  have hAB := prime_power_divisor_blocks_disjoint (a := a) hpm
  have hcard := prime_power_divisor_block_card hp ha hpm
  rw [prime_power_mul_div hp.pos ha] at hB hF
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hB' : pairSum ((p ^ (a - 1) * m).divisors.image (p * ·)) ≤
      bB * a * m.divisors.card / (p : ℚ) := by
    rw [pairSum_mul_image p]
    exact div_le_div_of_nonneg_right hB hpq.le
  have h := kernel_criterion_blocks hL hAB ht hcard.le hA hB' hF hTest
  rw [← prime_power_divisors_partition hp ha] at h
  unfold hHat
  rw [card_divisors_prime_power_mul hp hpm]
  push_cast
  exact h

end D5.S3.Arith.ErdosNicolas
end

-- Residual
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

noncomputable def f (p L r : ℕ) : ℚ :=
  ∑ k ∈ Icc (-(L : ℤ)) (L : ℤ), w L (((p : ℤ) * k - (r : ℤ)).natAbs)

theorem w_eq_zero_iff {L g : ℕ} : w L g = 0 ↔ g = 0 ∨ L ≤ g := by
  simp [w, div_eq_zero_iff, Nat.sub_eq_zero_iff_le]
  omega

private theorem lattice_identity {p x y : ℕ} (hy : p ∣ y) :
    (p : ℤ) * (((y / p : ℕ) : ℤ) - ((x / p : ℕ) : ℤ)) - (x % p : ℕ) =
      (y : ℤ) - (x : ℤ) := by
  have hy' : p * (y / p) = y := Nat.mul_div_cancel' hy
  have hx := Nat.mod_add_div x p
  have hyq : (p : ℤ) * (y / p : ℕ) = (y : ℤ) := by exact_mod_cast hy'
  have hxq : ((x % p : ℕ) : ℤ) + (p : ℤ) * (x / p : ℕ) = (x : ℤ) := by
    exact_mod_cast hx
  nlinarith only [hyq, hxq]

private theorem lattice_injective {p x : ℕ} {B : Finset ℕ}
    (hB : ∀ y ∈ B, p ∣ y) :
    Set.InjOn (fun y : ℕ => ((y / p : ℕ) : ℤ) - (x / p : ℕ)) B := by
  intro y hy z hz he
  have hy' := Nat.mul_div_cancel' (hB y hy)
  have hz' := Nat.mul_div_cancel' (hB z hz)
  have heZ : ((y / p : ℕ) : ℤ) = ((z / p : ℕ) : ℤ) := by
    linarith only [he]
  have he' : y / p = z / p := by exact_mod_cast heZ
  rw [he'] at hy'
  omega

private theorem lattice_mem {p L x y : ℕ} (hp : 0 < p) (hy : p ∣ y)
    (hg : Nat.dist x y < L) :
    ((y / p : ℕ) : ℤ) - (x / p : ℕ) ∈ Icc (-(L : ℤ)) (L : ℤ) := by
  let k : ℤ := ((y / p : ℕ) : ℤ) - (x / p : ℕ)
  have he : (p : ℤ) * k - ((x % p : ℕ) : ℤ) = (y : ℤ) - (x : ℤ) :=
    lattice_identity hy
  have hr : ((x % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast Nat.mod_lt x hp
  have hr0 : (0 : ℤ) ≤ (x % p : ℕ) := by positivity
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hL : (1 : ℤ) ≤ L := by omega
  have hg' : -((L : ℤ)) < (y : ℤ) - (x : ℤ) ∧
      (y : ℤ) - (x : ℤ) < (L : ℤ) := by
    unfold Nat.dist at hg
    omega
  simp only [mem_Icc]
  change -(L : ℤ) ≤ k ∧ k ≤ (L : ℤ)
  constructor
  · by_contra hk
    have hk' : k ≤ -(L : ℤ) - 1 := by omega
    have hmul := mul_nonneg (by omega : 0 ≤ (p : ℤ) - 1)
      (by omega : 0 ≤ -k)
    nlinarith
  · by_contra hk
    have hk' : (L : ℤ) + 1 ≤ k := by omega
    have hmul := mul_nonneg (by omega : 0 ≤ (p : ℤ) - 1)
      (by omega : 0 ≤ k - 1)
    nlinarith

private theorem residual_row_le {p L x : ℕ} (hp : 0 < p) (B : Finset ℕ)
    (hB : ∀ y ∈ B, p ∣ y) :
    (∑ y ∈ B, w L (Nat.dist x y)) ≤ f p L (x % p) := by
  let S := B.filter fun y => Nat.dist x y < L
  let k : ℕ → ℤ := fun y => ((y / p : ℕ) : ℤ) - (x / p : ℕ)
  have hinj : Set.InjOn k S := (lattice_injective (x := x) hB).mono
    (by intro y hy; exact (mem_filter.mp hy).1)
  have hsub : S.image k ⊆ Icc (-(L : ℤ)) (L : ℤ) := by
    intro z hz
    rcases mem_image.mp hz with ⟨y, hy, rfl⟩
    exact lattice_mem hp (hB y (mem_filter.mp hy).1) (mem_filter.mp hy).2
  have hzero : (∑ y ∈ B, w L (Nat.dist x y)) =
      ∑ y ∈ S, w L (Nat.dist x y) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro y hyB hy
    exact w_eq_zero_iff.mpr (Or.inr (by simpa [S, hyB] using hy))
  rw [hzero]
  calc
    _ = ∑ y ∈ S, w L (((p : ℤ) * k y - ((x % p : ℕ) : ℤ)).natAbs) := by
      apply sum_congr rfl
      intro y hy
      change w L (Nat.dist x y) = w L (((p : ℤ) *
        (((y / p : ℕ) : ℤ) - ((x / p : ℕ) : ℤ)) - ((x % p : ℕ) : ℤ)).natAbs)
      rw [lattice_identity (x := x) (hB y (mem_filter.mp hy).1), int_distance, Nat.dist_comm y x]
    _ = ∑ z ∈ S.image k, w L (((p : ℤ) * z - ((x % p : ℕ) : ℤ)).natAbs) :=
      (sum_image (f := fun z => w L (((p : ℤ) * z -
        ((x % p : ℕ) : ℤ)).natAbs)) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (by intro z _ _; exact w_nonneg L _)

private theorem crossResidual_le_sum_f {p L : ℕ} (hp : 0 < p) (A B : Finset ℕ)
    (hB : ∀ y ∈ B, p ∣ y) :
    crossResidual L A B ≤ ∑ x ∈ A, f p L (x % p) := by
  exact sum_le_sum fun x _ => residual_row_le hp B hB

private theorem w_natAbs_eq_zero {L : ℕ} {z : ℤ}
    (h : (L : ℤ) ≤ z ∨ z ≤ -(L : ℤ)) : w L z.natAbs = 0 := by
  apply w_eq_zero_iff.mpr ∘ Or.inr
  have hz : (L : ℤ) ≤ (z.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases h with h | h
    · exact h.trans (le_abs_self z)
    · have := neg_le_abs z
      omega
  exact_mod_cast hz

private theorem f_eq_two_terms_of_window {p L r : ℕ} (hL : L ≤ p + min r (p - r)) (hrp : r ≤ p) :
    f p L r = w L r + w L (p - r) := by
  by_cases hL0 : L = 0
  · subst L
    simp [f, w]
  have hmin : min r (p - r) ≤ r := min_le_left _ _
  have hp : (0 : ℤ) < p := by omega
  have hr' : (0 : ℤ) ≤ r := by positivity
  have hrp' : (r : ℤ) ≤ p := by exact_mod_cast hrp
  have hleft : L ≤ p + r := hL.trans (Nat.add_le_add_left (min_le_left _ _) p)
  have hright : L ≤ 2 * p - r := by
    have := hL.trans (Nat.add_le_add_left (min_le_right r (p - r)) p)
    omega
  have hleft' : (L : ℤ) ≤ (p : ℤ) + r := by exact_mod_cast hleft
  have hright' : (L : ℤ) ≤ 2 * (p : ℤ) - r := by
    have : L + r ≤ 2 * p := by omega
    have : (L : ℤ) + r ≤ 2 * (p : ℤ) := by exact_mod_cast this
    linarith
  have hsub : ({0, 1} : Finset ℤ) ⊆ Icc (-(L : ℤ)) (L : ℤ) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp only [mem_Icc] <;> omega
  have he : f p L r = ∑ k ∈ ({0, 1} : Finset ℤ),
      w L (((p : ℤ) * k - (r : ℤ)).natAbs) := by
    symm
    apply sum_subset hsub
    intro k _ hk
    apply w_natAbs_eq_zero
    have hk' : k ≠ 0 ∧ k ≠ 1 := by simpa using hk
    by_cases hk0 : k < 0
    · right
      have := mul_nonneg hp.le (by omega : 0 ≤ -k - 1)
      nlinarith
    · left
      have := mul_nonneg hp.le (by omega : 0 ≤ k - 2)
      nlinarith
  rw [he]
  have habs : ((p : ℤ) - (r : ℤ)).natAbs = p - r := by
    rw [Int.natAbs_natCast_sub_natCast_of_ge hrp]
  simp [habs]

theorem f_eq_two_terms {p L r : ℕ} (hrp : r ≤ p) :
    f p L r = w L r + w L (p - r) ↔ p = 0 ∨ L ≤ p + min r (p - r) := by
  by_cases hp : p = 0
  · subst p
    have hr : r = 0 := by omega
    subst r
    simp [f, w]
  constructor
  · intro he
    by_contra h
    have hL : p + min r (p - r) < L := by omega
    have hL0 : 0 < L := by omega
    have hsub : ({0, 1} : Finset ℤ) ⊆ Icc (-(L : ℤ)) (L : ℤ) := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp only [mem_Icc] <;> omega
    have hwpos (g : ℕ) (hg : 0 < g) (hgL : g < L) : 0 < w L g := by
      unfold w
      have : 0 < L - g := Nat.sub_pos_of_lt hgL
      positivity
    have hstrict (k : ℤ) (hk : k ∈ Icc (-(L : ℤ)) (L : ℤ))
        (hk' : k ∉ ({0, 1} : Finset ℤ))
        (hkw : 0 < w L (((p : ℤ) * k - (r : ℤ)).natAbs)) : False := by
      have hlt := sum_lt_sum_of_subset hsub hk hk' hkw
        (fun j _ _ => w_nonneg L (((p : ℤ) * j - (r : ℤ)).natAbs))
      have habs : ((p : ℤ) - (r : ℤ)).natAbs = p - r :=
        Int.natAbs_natCast_sub_natCast_of_ge hrp
      simp only [sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
        sum_singleton, mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast,
        mul_one, habs] at hlt
      change w L r + w L (p - r) < f p L r at hlt
      linarith
    by_cases hleft : p + r < L
    · apply hstrict (-1) (by simp only [mem_Icc]; omega) (by decide)
      have habs : ((p : ℤ) * -1 - (r : ℤ)).natAbs = p + r := by
        rw [show (p : ℤ) * -1 - (r : ℤ) = -((p + r : ℕ) : ℤ) by push_cast; ring]
        simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [habs]
      exact hwpos (p + r) (by omega) hleft
    · apply hstrict 2 (by simp only [mem_Icc]; omega) (by decide)
      have hd : 2 * p - r < L := by omega
      have habs : ((p : ℤ) * 2 - (r : ℤ)).natAbs = 2 * p - r := by
        rw [show (p : ℤ) * 2 = ((2 * p : ℕ) : ℤ) by push_cast; ring]
        exact Int.natAbs_natCast_sub_natCast_of_ge (by omega)
      rw [habs]
      exact hwpos (2 * p - r) (by omega) hd
  · rintro (h | h)
    · exact False.elim (hp h)
    · exact f_eq_two_terms_of_window h hrp

theorem f_eq_four_terms {p r : ℕ} (hrp : r ≤ p) :
    f p (2 * p) r = w (2 * p) r + w (2 * p) (p - r) +
      w (2 * p) (p + r) + w (2 * p) (2 * p - r) := by
  by_cases hp0 : p = 0
  · subst p
    have : r = 0 := by omega
    subst r
    simp [f, w]
  have hp : (0 : ℤ) < p := by omega
  have hr' : (0 : ℤ) ≤ r := by positivity
  have hrp' : (r : ℤ) ≤ p := by exact_mod_cast hrp
  have hsub : ({-1, 0, 1, 2} : Finset ℤ) ⊆
      Icc (-((2 * p : ℕ) : ℤ)) ((2 * p : ℕ) : ℤ) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp only [mem_Icc] <;> push_cast <;> omega
  have he : f p (2 * p) r = ∑ k ∈ ({-1, 0, 1, 2} : Finset ℤ),
      w (2 * p) (((p : ℤ) * k - (r : ℤ)).natAbs) := by
    symm
    apply sum_subset hsub
    intro k _ hk
    apply w_natAbs_eq_zero
    have hk' : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 := by simpa using hk
    push_cast
    by_cases hk0 : k < 0
    · right
      have := mul_nonneg hp.le (by omega : 0 ≤ -k - 2)
      nlinarith
    · left
      have := mul_nonneg hp.le (by omega : 0 ≤ k - 3)
      nlinarith
  rw [he]
  have habs₁ : ((p : ℤ) - (r : ℤ)).natAbs = p - r :=
    Int.natAbs_natCast_sub_natCast_of_ge hrp
  have habs₂ : ((p : ℤ) * 2 - (r : ℤ)).natAbs = 2 * p - r := by
    rw [show (p : ℤ) * 2 = ((2 * p : ℕ) : ℤ) by push_cast; ring]
    exact Int.natAbs_natCast_sub_natCast_of_ge (by omega)
  have habs₃ : ((p : ℤ) * -1 - (r : ℤ)).natAbs = p + r := by
    calc
      _ = (-((p + r : ℕ) : ℤ)).natAbs := by congr 1; push_cast; ring
      _ = _ := by rw [Int.natAbs_neg, Int.natAbs_natCast]
  rw [sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
    sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
    sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), sum_singleton]
  rw [habs₃]
  simp only [mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast,
    mul_one, habs₁, habs₂]
  ring

theorem kernel_criterion_residue_average {p a m L : ℕ} {bA bB F : ℚ}
    (hp : p.Prime) (hpm : ¬p ∣ m) (hL : 0 < L)
    (hA : hHat m ≤ bA * m.divisors.card)
    (hB : hHat ((p ^ a * m) / p) ≤ bB * a * m.divisors.card)
    (hF : (∑ d ∈ m.divisors, f p L (d % p)) / (m.divisors.card : ℚ) ≤ F)
    (hTest : KernelTest a p L bA bB F) :
    hHat (p ^ a * m) < ((p ^ a * m).divisors.card : ℚ) := by
  apply kernel_criterion_prime_power hp hpm hL hA hB _ hTest
  have hm : m ≠ 0 := fun h => hpm (h ▸ dvd_zero p)
  have ht : (0 : ℚ) < m.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
  calc
    _ ≤ ∑ d ∈ m.divisors, f p L (d % p) := crossResidual_le_sum_f hp.pos _ _
      (by intro y hy; rcases mem_image.mp hy with ⟨z, _, rfl⟩; exact dvd_mul_right p z)
    _ ≤ F * m.divisors.card := (div_le_iff₀ ht).mp hF

end D5.S3.Arith.ErdosNicolas
end

-- Cutoffs
section
namespace D5.S3.Arith.ErdosNicolas

private theorem linear_test_mono {a₀ a c d X : ℚ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hd : 0 ≤ d)
    (hR : 0 < a₀ * c - d) (hsq : a₀ * X < (a₀ * c - d) ^ 2) :
    0 < a * c - d ∧ a * X < (a * c - d) ^ 2 := by
  have ha' : 0 < a := lt_of_lt_of_le ha₀ ha
  have hc : 0 < c := by nlinarith
  have hR' : 0 < a * c - d := by nlinarith
  by_cases hX : 0 ≤ X
  swap
  · exact ⟨hR', lt_of_lt_of_le (mul_neg_of_pos_of_neg ha' (lt_of_not_ge hX))
      (sq_nonneg _)⟩
  have hscale : a * (a₀ * c - d) ≤ a₀ * (a * c - d) := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr ha)]
  have hscale0 : 0 ≤ a * (a₀ * c - d) := mul_nonneg ha'.le hR.le
  have hs := mul_self_le_mul_self hscale0 hscale
  have ht := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos ha')
  have hu : a₀ ^ 2 * (a * X) ≤ a ^ 2 * (a₀ * X) := by
    have h := mul_nonneg (mul_nonneg (mul_nonneg ha₀.le ha'.le) hX)
      (sub_nonneg.mpr ha)
    nlinarith only [h]
  refine ⟨hR', ?_⟩
  have hv : a₀ ^ 2 * (a * X) < a₀ ^ 2 * (a * c - d) ^ 2 := by
    nlinarith only [hu, ht, hs]
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos ha₀)).mp (by nlinarith only [hv])

theorem kernelTest_exponent_mono {a₀ a : ℕ} {p L b F : ℚ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hd : 0 ≤ b + F - 1)
    (h : KernelTest a₀ p L b b F) : KernelTest a p L b b F := by
  have he : ∀ k : ℕ,
      criterionGap k p b b F = (k : ℚ) * (1 - b / p) - (b + F - 1) := by
    intro k
    unfold criterionGap
    ring
  rcases h with ⟨hR, hsq⟩
  rw [he] at hR hsq
  have h' := linear_test_mono (a₀ := (a₀ : ℚ)) (a := (a : ℚ))
    (c := 1 - b / p) (d := b + F - 1)
    (X := 4 * ((b + 1 / L) * (b / p + 1 / L)))
    (by exact_mod_cast ha₀) (by exact_mod_cast ha) hd hR
    (by nlinarith only [hsq])
  constructor
  · simpa only [he] using h'.1
  · rw [he]
    nlinarith only [h'.2]

private theorem kernelTest_prime_mono {a : ℕ} {p₀ p L b F : ℚ}
    (hp₀ : 0 < p₀) (hpp : p₀ ≤ p) (hL : 0 < L) (hb : 0 ≤ b)
    (h : KernelTest a p₀ L b b F) : KernelTest a p L b b F := by
  have hp : 0 < p := hp₀.trans_le hpp
  have hdiv : b / p ≤ b / p₀ := div_le_div_of_nonneg_left hb hp₀ hpp
  have hgap : criterionGap a p₀ b b F ≤ criterionGap a p b b F := by
    unfold criterionGap
    have hmul : (a : ℚ) * b / p ≤ (a : ℚ) * b / p₀ := by
      simpa only [mul_div_assoc] using
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg a : (0 : ℚ) ≤ a)
    linarith
  have hR : 0 < criterionGap a p b b F := lt_of_lt_of_le h.1 hgap
  constructor
  · exact hR
  · calc
      4 * a * (b + 1 / L) * (b / p + 1 / L) ≤
          4 * a * (b + 1 / L) * (b / p₀ + 1 / L) := by
        have hsum : b / p + 1 / L ≤ b / p₀ + 1 / L := by linarith only [hdiv]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ < (criterionGap a p₀ b b F) ^ 2 := h.2
      _ ≤ (criterionGap a p b b F) ^ 2 := by
        exact pow_le_pow_left₀ h.1.le hgap 2

def firstExponent (p : ℕ) : ℕ :=
  if p = 2 then 28 else if p = 3 then 11 else if p = 5 then 6 else
  if p = 7 then 4 else if p < 29 then 3 else 2

def firstLength (p : ℕ) : ℕ :=
  if p = 2 then 8 else if p = 3 then 6 else if p = 5 then 5 else
  if p = 7 then 8 else if p = 11 then 11 else if p = 13 then 8 else
  if p < 29 then 6 else 27

def firstResidual (p : ℕ) : ℚ :=
  if p = 2 then 389 / 210 else if p = 3 then 19 / 20 else
  if p = 5 then 13 / 20 else if p = 7 then 149 / 192 else
  if p = 11 then 91 / 110 else if p = 13 then 49 / 64 else
  if p < 29 then 25 / 36 else 676 / 729

def secondExponent (p : ℕ) : ℕ :=
  if p = 2 then 18 else if p = 3 then 8 else if p = 5 then 5 else
  if p = 7 then 4 else if p < 17 then 3 else 2

def secondLength (p : ℕ) : ℕ :=
  if p = 2 then 7 else if p = 3 then 6 else if p = 5 then 4 else
  if p = 7 then 4 else if p < 17 then 5 else if p = 17 then 18 else 14

def secondResidual (p : ℕ) : ℚ :=
  if p = 2 then 1264 / 735 else if p = 3 then 19 / 20 else
  if p = 5 then 9 / 16 else if p = 7 then 9 / 16 else
  if p < 17 then 16 / 25 else if p = 17 then 1157 / 1296 else 169 / 196

theorem first_cutoff_test {p : ℕ} (hp : p.Prime) :
    KernelTest (firstExponent p) p (firstLength p) (8 / 7) (8 / 7)
      (firstResidual p) := by
  by_cases h29p : 29 ≤ p
  · simp only [firstExponent, firstLength, firstResidual, if_neg (by omega : p ≠ 2),
      if_neg (by omega : p ≠ 3), if_neg (by omega : p ≠ 5),
      if_neg (by omega : p ≠ 7), if_neg (by omega : p ≠ 11),
      if_neg (by omega : p ≠ 13), if_neg (by omega : ¬p < 29)]
    exact kernelTest_prime_mono (by norm_num) (by exact_mod_cast h29p)
      (by norm_num) (by norm_num)
      (by norm_num [KernelTest, criterionGap] :
        KernelTest 2 29 27 (8 / 7) (8 / 7) (676 / 729))
  · have hp28 : p ≤ 28 := by omega
    interval_cases p <;> norm_num at hp <;>
      norm_num [firstExponent, firstLength, firstResidual, KernelTest, criterionGap]

theorem second_cutoff_test {p : ℕ} (hp : p.Prime) :
    KernelTest (secondExponent p) p (secondLength p) 1 1 (secondResidual p) := by
  by_cases h19p : 19 ≤ p
  · simp only [secondExponent, secondLength, secondResidual,
      if_neg (by omega : p ≠ 2), if_neg (by omega : p ≠ 3),
      if_neg (by omega : p ≠ 5), if_neg (by omega : p ≠ 7),
      if_neg (by omega : ¬p < 17), if_neg (by omega : p ≠ 17)]
    exact kernelTest_prime_mono (by norm_num) (by exact_mod_cast h19p)
      (by norm_num) (by norm_num)
      (by norm_num [KernelTest, criterionGap] : KernelTest 2 19 14 1 1 (169 / 196))
  · have hp18 : p ≤ 18 := by omega
    interval_cases p <;> norm_num at hp <;>
      norm_num [secondExponent, secondLength, secondResidual, KernelTest, criterionGap]

theorem first_cutoff_exponent {p a : ℕ} (hp : p.Prime)
    (ha : firstExponent p ≤ a) :
    KernelTest a p (firstLength p) (8 / 7) (8 / 7) (firstResidual p) := by
  have ha₀ : 0 < firstExponent p := by
    unfold firstExponent
    split_ifs <;> norm_num
  have hL : (0 : ℚ) < firstLength p := by
    unfold firstLength
    split_ifs <;> norm_num
  have hF : (0 : ℚ) ≤ 8 / 7 + firstResidual p - 1 := by
    unfold firstResidual
    split_ifs <;> norm_num
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  exact kernelTest_exponent_mono ha₀ ha hF (first_cutoff_test hp)

theorem second_cutoff_exponent {p a : ℕ} (hp : p.Prime)
    (ha : secondExponent p ≤ a) :
    KernelTest a p (secondLength p) 1 1 (secondResidual p) := by
  have ha₀ : 0 < secondExponent p := by
    unfold secondExponent
    split_ifs <;> norm_num
  have hL : (0 : ℚ) < secondLength p := by
    unfold secondLength
    split_ifs <;> norm_num
  have hF : (0 : ℚ) ≤ 1 + secondResidual p - 1 := by
    unfold secondResidual
    split_ifs <;> norm_num
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  exact kernelTest_exponent_mono ha₀ ha hF (second_cutoff_test hp)

private theorem cutoff107_margin {p : ℚ} (hp : p ≠ 0) :
    (criterionGap 1 p 1 1 (3 / 4)) ^ 2 -
        4 * (1 + 1 / (2 * p)) * (1 / p + 1 / (2 * p)) =
      (p ^ 2 - 104 * p - 32) / (16 * p ^ 2) := by
  unfold criterionGap
  norm_num
  field_simp [hp]
  <;> ring

private theorem cutoff677_margin {p : ℚ} (hp : p ≠ 0) :
    (criterionGap 1 p (8 / 7) (8 / 7) (3 / 4)) ^ 2 -
        4 * (8 / 7 + 1 / (2 * p)) * (8 / (7 * p) + 1 / (2 * p)) =
      (9 * p ^ 2 - 6080 * p - 1552) / (784 * p ^ 2) := by
  unfold criterionGap
  norm_num
  field_simp [hp]
  <;> ring

theorem largest_prime_test_one {p a : ℕ} (hp : 105 ≤ p) (ha : 1 ≤ a) :
    KernelTest a p (2 * p) 1 1 (3 / 4) := by
  have hpq : (105 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := by linarith
  have hpoly : (0 : ℚ) < (p : ℚ) ^ 2 - 104 * p - 32 := by
    nlinarith [sq_nonneg ((p : ℚ) - 105)]
  have hbase : KernelTest 1 (p : ℚ) (2 * p) 1 1 (3 / 4) := by
    constructor
    · unfold criterionGap
      norm_num
      have hdiv : 1 / (p : ℚ) < 1 / 4 := by
        rw [div_lt_div_iff₀ hp0 (by norm_num : (0 : ℚ) < 4)]
        linarith
      simp only [one_div] at hdiv
      linarith
    · have he := cutoff107_margin hp0.ne'
      have hpositive : (0 : ℚ) <
          ((p : ℚ) ^ 2 - 104 * p - 32) / (16 * (p : ℚ) ^ 2) :=
        div_pos hpoly (by positivity)
      linarith
  exact kernelTest_exponent_mono (by norm_num) ha (by norm_num)
    hbase

theorem largest_prime_test_eight_sevenths {p a : ℕ}
    (hp : 676 ≤ p) (ha : 1 ≤ a) :
    KernelTest a p (2 * p) (8 / 7) (8 / 7) (3 / 4) := by
  have hpq : (676 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := by linarith
  have hpoly : (0 : ℚ) < 9 * (p : ℚ) ^ 2 - 6080 * p - 1552 := by
    nlinarith [sq_nonneg ((p : ℚ) - 676)]
  have hbase : KernelTest 1 (p : ℚ) (2 * p) (8 / 7) (8 / 7) (3 / 4) := by
    constructor
    · unfold criterionGap
      norm_num
      have hdiv : (8 / 7 : ℚ) / p < 3 / 28 := by
        rw [div_lt_iff₀ hp0]
        linarith
      linarith
    · have he := cutoff677_margin hp0.ne'
      have hpositive : (0 : ℚ) <
          (9 * (p : ℚ) ^ 2 - 6080 * p - 1552) / (784 * (p : ℚ) ^ 2) :=
        div_pos hpoly (by positivity)
      have hrewrite : (8 / 7 : ℚ) / p = 8 / (7 * (p : ℚ)) := by ring
      rw [hrewrite]
      linarith
  exact kernelTest_exponent_mono (by norm_num) ha (by norm_num)
    hbase

private theorem w_chord {L g : ℕ} (hL : 1 ≤ L) (hg : 1 ≤ g) :
    w L g ≤ ((L - g : ℕ) : ℚ) * (L - 1 : ℕ) / (L : ℚ) ^ 2 := by
  by_cases hgL : L ≤ g
  · simp [w, Nat.sub_eq_zero_of_le hgL]
  · have hgL' : g ≤ L := by omega
    have hLq : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
    have hgq : (0 : ℚ) < g := by exact_mod_cast (show 0 < g by omega)
    have h1g : (1 : ℚ) ≤ g := by exact_mod_cast hg
    have hgLq : (g : ℚ) ≤ L := by exact_mod_cast hgL'
    unfold w
    rw [Nat.cast_sub hgL', Nat.cast_sub hL]
    push_cast
    rw [mul_comm ((L : ℚ) ^ 2) (g : ℚ), ← div_div]
    apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hLq)).mpr
    rw [div_le_iff₀ hgq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hgLq) (sub_nonneg.mpr h1g)]

private theorem w_reflection_endpoint {p L r : ℕ} (hL : 1 ≤ L) (hp : L + 1 ≤ p)
    (hr : 1 ≤ r) (hrp : r < p) :
    w L r + w L (p - r) ≤ w L 1 := by
  have hpr : 1 ≤ p - r := by omega
  have hsum : (L - r) + (L - (p - r)) ≤ L - 1 := by omega
  have hsumq : ((L - r : ℕ) : ℚ) + ((L - (p - r) : ℕ) : ℚ) ≤
      ((L - 1 : ℕ) : ℚ) := by exact_mod_cast hsum
  have hbound := add_le_add (w_chord hL hr) (w_chord hL hpr)
  calc
    w L r + w L (p - r) ≤
        (((L - r : ℕ) : ℚ) + ((L - (p - r) : ℕ) : ℚ)) *
          (L - 1 : ℕ) / (L : ℚ) ^ 2 := by
      rw [add_mul, add_div]
      exact hbound
    _ ≤ ((L - 1 : ℕ) : ℚ) ^ 2 / (L : ℚ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right hsumq
        (Nat.cast_nonneg (L - 1) : (0 : ℚ) ≤ (L - 1 : ℕ))]
    _ = w L 1 := by simp [w, sq]

private theorem f_max_of_lt {p L : ℕ} (hL : 1 ≤ L) (hp : L + 1 ≤ p) :
    (∀ r : ℕ, 0 < r → r < p → f p L r ≤ w L 1) ∧ f p L 1 = w L 1 := by
  constructor
  · intro r hr hrp
    rw [(f_eq_two_terms hrp.le).2 (Or.inr (by omega))]
    exact w_reflection_endpoint hL hp hr hrp
  · rw [(f_eq_two_terms (by omega)).2 (Or.inr (by omega))]
    rw [w_eq_zero_iff.mpr (Or.inr (by omega : L ≤ p - 1))]
    simp

private theorem first_row_2 :
    (∀ r : ℕ, 0 < r → r < 2 → f 2 8 r ≤ (389 / 210 : ℚ)) ∧
      f 2 8 1 = (389 / 210 : ℚ) := by
  constructor
  · intro r hr hrp
    interval_cases r <;>
      decide +kernel
  · decide +kernel

private theorem first_row_3 :
    (∀ r : ℕ, 0 < r → r < 3 → f 3 6 r ≤ (19 / 20 : ℚ)) ∧
      f 3 6 1 = (19 / 20 : ℚ) := by
  constructor
  · intro r hr hrp
    interval_cases r <;>
      decide +kernel
  · decide +kernel

private theorem first_row_5 :
    (∀ r : ℕ, 0 < r → r < 5 → f 5 5 r ≤ (13 / 20 : ℚ)) ∧
      f 5 5 1 = (13 / 20 : ℚ) := by
  constructor
  · intro r hr hrp
    rw [(f_eq_two_terms hrp.le).2 (Or.inr (by omega))]
    interval_cases r <;> norm_num [w]
  · rw [(f_eq_two_terms (by norm_num)).2 (Or.inr (by omega))]
    norm_num [w]

private theorem first_row_7 :
    (∀ r : ℕ, 0 < r → r < 7 → f 7 8 r ≤ (149 / 192 : ℚ)) ∧
      f 7 8 1 = (149 / 192 : ℚ) := by
  constructor
  · intro r hr hrp
    interval_cases r <;>
      decide +kernel
  · decide +kernel

private theorem first_row_11 :
    (∀ r : ℕ, 0 < r → r < 11 → f 11 11 r ≤ (91 / 110 : ℚ)) ∧
      f 11 11 1 = (91 / 110 : ℚ) := by
  constructor
  · intro r hr hrp
    rw [(f_eq_two_terms hrp.le).2 (Or.inr (by omega))]
    interval_cases r <;> norm_num [w]
  · rw [(f_eq_two_terms (by norm_num)).2 (Or.inr (by omega))]
    norm_num [w]

private theorem first_row_13 :
    (∀ r : ℕ, 0 < r → r < 13 → f 13 8 r ≤ (49 / 64 : ℚ)) ∧
      f 13 8 1 = (49 / 64 : ℚ) := by
  constructor
  · intro r hr hrp
    rw [(f_eq_two_terms hrp.le).2 (Or.inr (by omega))]
    interval_cases r <;> norm_num [w]
  · rw [(f_eq_two_terms (by norm_num)).2 (Or.inr (by omega))]
    norm_num [w]

theorem first_residual_max {p : ℕ} (hp : p.Prime) :
    (∀ r : ℕ, 0 < r → r < p → f p (firstLength p) r ≤ firstResidual p) ∧
      f p (firstLength p) 1 = firstResidual p := by
  by_cases h29p : 29 ≤ p
  · have hlen : firstLength p = 27 := by
      simp [firstLength, show p ≠ 2 by omega, show p ≠ 3 by omega,
        show p ≠ 5 by omega, show p ≠ 7 by omega, show p ≠ 11 by omega,
        show p ≠ 13 by omega, show ¬p < 29 by omega]
    have hres : firstResidual p = 676 / 729 := by
      simp [firstResidual, show p ≠ 2 by omega, show p ≠ 3 by omega,
        show p ≠ 5 by omega, show p ≠ 7 by omega, show p ≠ 11 by omega,
        show p ≠ 13 by omega, show ¬p < 29 by omega]
    rw [hlen, hres]
    have he : w 27 1 = (676 / 729 : ℚ) := by norm_num [w]
    simpa only [he] using f_max_of_lt (p := p) (L := 27) (by norm_num) (by omega)
  · by_cases h17p : 17 ≤ p
    · have hlen : firstLength p = 6 := by
        simp [firstLength, show p ≠ 2 by omega, show p ≠ 3 by omega,
          show p ≠ 5 by omega, show p ≠ 7 by omega, show p ≠ 11 by omega,
          show p ≠ 13 by omega, show p < 29 by omega]
      have hres : firstResidual p = 25 / 36 := by
        simp [firstResidual, show p ≠ 2 by omega, show p ≠ 3 by omega,
          show p ≠ 5 by omega, show p ≠ 7 by omega, show p ≠ 11 by omega,
          show p ≠ 13 by omega, show p < 29 by omega]
      rw [hlen, hres]
      have he : w 6 1 = (25 / 36 : ℚ) := by norm_num [w]
      simpa only [he] using f_max_of_lt (p := p) (L := 6) (by norm_num) (by omega)
    · have hp16 : p ≤ 16 := by omega
      interval_cases p <;> norm_num at hp
      all_goals first
        | simpa [firstLength, firstResidual] using first_row_2
        | simpa [firstLength, firstResidual] using first_row_3
        | simpa [firstLength, firstResidual] using first_row_5
        | simpa [firstLength, firstResidual] using first_row_7
        | simpa [firstLength, firstResidual] using first_row_11
        | simpa [firstLength, firstResidual] using first_row_13

theorem second_residual_max {p : ℕ} (hp : p.Prime) :
    (∀ r : ℕ, 0 < r → r < p → f p (secondLength p) r ≤ secondResidual p) ∧
      f p (secondLength p) 1 = secondResidual p := by
  by_cases h19p : 19 ≤ p
  · have hlen : secondLength p = 14 := by
      simp [secondLength, show p ≠ 2 by omega, show p ≠ 3 by omega,
        show p ≠ 5 by omega, show p ≠ 7 by omega, show ¬p < 17 by omega,
        show p ≠ 17 by omega]
    have hres : secondResidual p = 169 / 196 := by
      simp [secondResidual, show p ≠ 2 by omega, show p ≠ 3 by omega,
        show p ≠ 5 by omega, show p ≠ 7 by omega, show ¬p < 17 by omega,
        show p ≠ 17 by omega]
    rw [hlen, hres]
    have he : w 14 1 = (169 / 196 : ℚ) := by norm_num [w]
    simpa only [he] using f_max_of_lt (p := p) (L := 14) (by norm_num) (by omega)
  · have hp18 : p ≤ 18 := by omega
    interval_cases p <;> norm_num at hp
    all_goals
      constructor
      · intro r hr hrp
        interval_cases r <;>
          decide +kernel
      · decide +kernel

theorem divisor_residue_average_le {p L m : ℕ} {F : ℚ}
    (hp : 0 < p) (hm : 0 < m) (hpm : ¬p ∣ m)
    (hF : ∀ r : ℕ, 0 < r → r < p → f p L r ≤ F) :
    (∑ d ∈ m.divisors, f p L (d % p)) / (m.divisors.card : ℚ) ≤ F := by
  have ht : (0 : ℚ) < m.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  apply (div_le_iff₀ ht).mpr
  calc
    (∑ d ∈ m.divisors, f p L (d % p)) ≤ ∑ _d ∈ m.divisors, F := by
      apply Finset.sum_le_sum
      intro d hd
      apply hF (d % p) _ (Nat.mod_lt _ hp)
      apply Nat.pos_of_ne_zero
      intro hz
      exact hpm ((Nat.dvd_of_mod_eq_zero hz).trans (Nat.dvd_of_mem_divisors hd))
    _ = F * m.divisors.card := by simp [mul_comm]

end D5.S3.Arith.ErdosNicolas
end

-- ChainBound
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

private theorem chain_sum_le (u : ℕ → ℚ) (c : ℚ) {h : ℕ}
    (h₂ : ∀ i, i + 1 < h → u i + u (i + 1) ≤ 2 * c)
    (h₃ : ∀ i, i + 2 < h → u i + u (i + 1) + u (i + 2) ≤ 3 * c)
    (hh : 2 ≤ h) :
    ∑ i ∈ range h, u i ≤ (h : ℚ) * c := by
  induction h using Nat.strong_induction_on generalizing u with
  | h h ih =>
    by_cases he₂ : h = 2
    · subst h
      simpa [sum_range_succ] using h₂ 0 (by omega)
    by_cases he₃ : h = 3
    · subst h
      simpa [sum_range_succ, add_assoc] using h₃ 0 (by omega)
    have hh₄ : 4 ≤ h := by omega
    have hrec := ih (h - 2) (by omega) (fun i => u (2 + i))
      (fun i hi => by simpa [Nat.add_assoc] using h₂ (2 + i) (by omega))
      (fun i hi => by simpa [Nat.add_assoc] using h₃ (2 + i) (by omega)) (by omega)
    have heq : h = 2 + (h - 2) := by omega
    rw [heq, sum_range_add]
    have hcast : ((h - 2 : ℕ) : ℚ) = (h : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ h)]
      norm_num
    have hfirst : (∑ i ∈ range 2, u i) ≤ 2 * c := by
      simpa [sum_range_succ] using h₂ 0 (by omega)
    have hshift : (∑ i ∈ range (h - 2), u (2 + i)) ≤
        ((h : ℚ) - 2) * c := by simpa [hcast] using hrec
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [hcast]
    linarith

private theorem sum_divisors_prime_power_mul (q a m : ℕ) (hq : q.Prime) (hqm : ¬q ∣ m)
    (φ : ℕ → ℚ) :
    (∑ d ∈ (q ^ a * m).divisors, φ d) =
      ∑ d ∈ m.divisors, ∑ i ∈ range (a + 1), φ (q ^ i * d) := by
  induction a generalizing φ with
  | zero => simp
  | succ a ih =>
    rw [prime_power_divisors_partition hq (Nat.succ_pos a),
      sum_union (prime_power_divisor_blocks_disjoint hqm)]
    simp only [Nat.succ_sub_one, sum_image
      (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hq.pos h)]
    rw [ih (fun d => φ (q * d))]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    conv_rhs => rw [sum_range_succ']
    simp only [pow_zero, one_mul]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_succ']
    congr 1
    ring

private theorem divisor_chain_average {q n : ℕ} (hq : q.Prime) (hqn : q ∣ n)
    (φ : ℕ → ℚ) (c : ℚ)
    (h₂ : ∀ r, q * r ∣ n → φ r + φ (q * r) ≤ 2 * c)
    (h₃ : ∀ r, q ^ 2 * r ∣ n → φ r + φ (q * r) + φ (q ^ 2 * r) ≤ 3 * c) :
    (∑ d ∈ n.divisors, φ d) ≤ c * (n.divisors.card : ℚ) := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨a, m, hqm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.ne_one
  have ha : 0 < a := by
    by_contra h
    have heq : a = 0 := by omega
    simp only [heq, pow_zero, one_mul] at hqn
    exact hqm hqn
  rw [sum_divisors_prime_power_mul q a m hq hqm]
  calc
    _ ≤ ∑ d ∈ m.divisors, ((a + 1 : ℕ) : ℚ) * c := by
      apply sum_le_sum
      intro d hd
      have hdiv (i : ℕ) (hi : i ≤ a) : q ^ i * d ∣ q ^ a * m :=
        Nat.mul_dvd_mul (pow_dvd_pow q hi) (Nat.dvd_of_mem_divisors hd)
      apply chain_sum_le (fun i => φ (q ^ i * d)) c
      · intro i hi
        simpa [pow_succ', mul_assoc] using h₂ (q ^ i * d) (by
          simpa [pow_succ', mul_assoc] using hdiv (i + 1) (by omega))
      · intro i hi
        simpa [pow_add, pow_succ', mul_assoc] using h₃ (q ^ i * d) (by
          simpa [pow_add, mul_assoc, mul_left_comm] using hdiv (i + 2) (by omega))
      · omega
    _ = c * ((q ^ a * m).divisors.card : ℚ) := by
      simp only [sum_const, nsmul_eq_mul]
      rw [card_divisors_prime_power_mul hq hqm]
      push_cast
      ring

theorem divisor_chain_average_coprime {p q n : ℕ}
    (hq : n ≠ 0 → q = 1 ∨ q.Prime) (hqn : q ∣ n) (hpn : n ≠ 0 → ¬p ∣ n) (φ : ℕ → ℚ) (c : ℚ)
    (h₂ : ∀ r, q * r ∈ n.divisors → ¬p ∣ r → φ r + φ (q * r) ≤ 2 * c)
    (h₃ : ∀ r, q ^ 2 * r ∈ n.divisors → ¬p ∣ r → φ r + φ (q * r) + φ (q ^ 2 * r) ≤ 3 * c) :
    (∑ d ∈ n.divisors, φ d) ≤ c * (n.divisors.card : ℚ) := by
  by_cases hn : n = 0
  · simp [hn]
  have hpn' := hpn hn
  rcases hq hn with rfl | hq
  · calc
      _ ≤ ∑ _d ∈ n.divisors, c := by
        apply sum_le_sum
        intro d hd
        have he := h₂ d (by simpa using hd)
          (fun h => hpn' (h.trans (Nat.dvd_of_mem_divisors hd)))
        simp only [one_mul] at he
        linarith
      _ = _ := by simp [mul_comm]
  · apply divisor_chain_average hq hqn φ c
    · intro r hr
      exact h₂ r (Nat.mem_divisors.mpr ⟨hr, hn⟩)
        (fun h => hpn' (h.trans ((dvd_mul_left r q).trans hr)))
    · intro r hr
      exact h₃ r (Nat.mem_divisors.mpr ⟨hr, hn⟩)
        (fun h => hpn' (h.trans ((dvd_mul_left r (q ^ 2)).trans hr)))

private theorem chain_sum_lt (u : ℕ → ℚ) (c : ℚ) {h : ℕ}
    (h₂ : ∀ i, i + 1 < h → u i + u (i + 1) < 2 * c)
    (h₃ : ∀ i, i + 2 < h → u i + u (i + 1) + u (i + 2) < 3 * c)
    (hh : 2 ≤ h) :
    ∑ i ∈ range h, u i < (h : ℚ) * c := by
  induction h using Nat.strong_induction_on generalizing u with
  | h h ih =>
    by_cases he₂ : h = 2
    · subst h
      simpa [sum_range_succ] using h₂ 0 (by omega)
    by_cases he₃ : h = 3
    · subst h
      simpa [sum_range_succ, add_assoc] using h₃ 0 (by omega)
    have hh₄ : 4 ≤ h := by omega
    have hrec := ih (h - 2) (by omega) (fun i => u (2 + i))
      (fun i hi => by simpa [Nat.add_assoc] using h₂ (2 + i) (by omega))
      (fun i hi => by simpa [Nat.add_assoc] using h₃ (2 + i) (by omega)) (by omega)
    have heq : h = 2 + (h - 2) := by omega
    rw [heq, sum_range_add]
    have hcast : ((h - 2 : ℕ) : ℚ) = (h : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ h)]
      norm_num
    have hfirst : (∑ i ∈ range 2, u i) < 2 * c := by
      simpa [sum_range_succ] using h₂ 0 (by omega)
    have hshift : (∑ i ∈ range (h - 2), u (2 + i)) <
        ((h : ℚ) - 2) * c := by simpa [hcast] using hrec
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [hcast]
    linarith

theorem divisor_chain_average_lt {q n : ℕ} (hq : q = 1 ∨ q.Prime) (hqn : q ∣ n) (hn : n ≠ 0)
    (φ : ℕ → ℚ) (c : ℚ)
    (h₂ : ∀ r, q * r ∣ n → φ r + φ (q * r) < 2 * c)
    (h₃ : ∀ r, q ^ 2 * r ∣ n → φ r + φ (q * r) + φ (q ^ 2 * r) < 3 * c) :
    (∑ d ∈ n.divisors, φ d) < c * (n.divisors.card : ℚ) := by
  rcases hq with rfl | hq
  · calc
      _ < ∑ _d ∈ n.divisors, c := by
        apply sum_lt_sum_of_nonempty ⟨1, Nat.one_mem_divisors.mpr hn⟩
        intro d hd
        have he := h₂ d (by simpa using Nat.dvd_of_mem_divisors hd)
        simp only [one_mul] at he
        linarith
      _ = _ := by simp [mul_comm]
  ·
    obtain ⟨a, m, hqm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.ne_one
    have ha : 0 < a := by
      by_contra h
      have heq : a = 0 := by omega
      simp only [heq, pow_zero, one_mul] at hqn
      exact hqm hqn
    rw [sum_divisors_prime_power_mul q a m hq hqm]
    calc
      _ < ∑ d ∈ m.divisors, ((a + 1 : ℕ) : ℚ) * c := by
        apply sum_lt_sum_of_nonempty
          ⟨1, Nat.one_mem_divisors.mpr (by
            intro hm
            simp [hm] at hn)⟩
        intro d hd
        have hdiv (i : ℕ) (hi : i ≤ a) : q ^ i * d ∣ q ^ a * m :=
          Nat.mul_dvd_mul (pow_dvd_pow q hi) (Nat.dvd_of_mem_divisors hd)
        apply chain_sum_lt (fun i => φ (q ^ i * d)) c
        · intro i hi
          simpa [pow_succ', mul_assoc] using h₂ (q ^ i * d) (by
            simpa [pow_succ', mul_assoc] using hdiv (i + 1) (by omega))
        · intro i hi
          simpa [pow_add, pow_succ', mul_assoc] using h₃ (q ^ i * d) (by
            simpa [pow_add, mul_assoc, mul_left_comm] using hdiv (i + 2) (by omega))
        · omega
      _ = c * ((q ^ a * m).divisors.card : ℚ) := by
        simp only [sum_const, nsmul_eq_mul]
        rw [card_divisors_prime_power_mul hq hqm]
        push_cast
        ring

end D5.S3.Arith.ErdosNicolas
end

-- ResidueChains
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

def residueProfile (p r : ℚ) : ℚ :=
  1 / r + 1 / (p - r) + 1 / (p + r) + 1 / (2 * p - r) - 3 / p

theorem residueProfile_symm (p r : ℚ) :
    residueProfile p (p - r) = residueProfile p r := by
  unfold residueProfile
  have h₁ : p - (p - r) = r := by ring
  have h₂ : p + (p - r) = 2 * p - r := by ring
  have h₃ : 2 * p - (p - r) = p + r := by ring
  rw [h₁, h₂, h₃]
  ring

private theorem reciprocal_pair_antitone {a p r s : ℚ} (ha : 0 ≤ a)
    (hr : 0 < r) (hrs : r ≤ s) (hs : r + s ≤ p) :
    1 / (a + s) + 1 / (a + p - s) ≤
      1 / (a + r) + 1 / (a + p - r) := by
  have hsr : 0 < s := lt_of_lt_of_le hr hrs
  have hp : 0 < p := by linarith
  have har : 0 < a + r := by linarith
  have has : 0 < a + s := by linarith
  have hapr : 0 < a + p - r := by linarith
  have haps : 0 < a + p - s := by linarith
  have heq (x : ℚ) (hx : 0 < a + x) (hpx : 0 < a + p - x) :
      1 / (a + x) + 1 / (a + p - x) =
        (2 * a + p) / ((a + x) * (a + p - x)) := by
    field_simp
    ring
  rw [heq s has haps, heq r har hapr]
  apply (div_le_div_iff₀ (mul_pos has haps) (mul_pos har hapr)).mpr
  have hprod : 0 ≤ (s - r) * (p - r - s) := by
    exact mul_nonneg (sub_nonneg.mpr hrs) (by linarith)
  have hcoef : 0 ≤ 2 * a + p := by linarith
  nlinarith [mul_nonneg hcoef hprod]

theorem residueProfile_antitone {p r s : ℚ} (hr : 0 < r)
    (hrs : r ≤ s) (hs : r + s ≤ p) :
    residueProfile p s ≤ residueProfile p r ∧
      (residueProfile p s = residueProfile p r ↔ r = s ∨ r + s = p) := by
  have hp : 0 ≤ p := by linarith
  have h₁ := reciprocal_pair_antitone (a := 0) (by norm_num) hr hrs hs
  have h₂ := reciprocal_pair_antitone hp hr hrs hs
  simp only [zero_add] at h₁
  have heq : p + p = 2 * p := by ring
  rw [heq] at h₂
  have hle : residueProfile p s ≤ residueProfile p r := by
    unfold residueProfile
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro he
    by_contra h
    have hrs' : r < s := lt_of_le_of_ne hrs (by tauto)
    have hs' : r + s < p := lt_of_le_of_ne hs (by tauto)
    have hsp : 0 < p - s := by linarith
    have hrp : 0 < p - r := by linarith
    have hs0 : 0 < s := by linarith
    have hid : (1 / r + 1 / (p - r) - (1 / s + 1 / (p - s))) *
        (r * (p - r) * s * (p - s)) = p * (s - r) * (p - r - s) := by
      field_simp
      ring
    have hpos : 0 < p * (s - r) * (p - r - s) :=
      mul_pos (mul_pos (by linarith) (sub_pos.mpr hrs')) (by linarith)
    have hdpos : 0 < r * (p - r) * s * (p - s) := by positivity
    have hlt : 1 / s + 1 / (p - s) < 1 / r + 1 / (p - r) := by
      nlinarith only [hid, hpos, hdpos]
    unfold residueProfile at he
    linarith
  · rintro (rfl | he)
    · rfl
    · have he' : s = p - r := by linarith
      rw [he', residueProfile_symm]

private theorem profile_gap {p r : ℚ} (hp : p ≠ 0)
    (hpr : p - r ≠ 0) (hplus : p + r ≠ 0) (hdouble : 2 * p - r ≠ 0) :
    1 / r - residueProfile p r =
      (p ^ 3 - r * p ^ 2 - 5 * r ^ 2 * p + 3 * r ^ 3) /
        (p * (p - r) * (p + r) * (2 * p - r)) := by
  have hc : 1 / r - residueProfile p r =
      3 / p - 1 / (p - r) - 1 / (p + r) - 1 / (2 * p - r) := by
    unfold residueProfile
    ring
  rw [hc]
  have hd : p * 2 - r ≠ 0 := by simpa [mul_comm] using hdouble
  field_simp [hp, hpr, hplus, hdouble, hd]
  ring

theorem residueProfile_small {p r : ℚ}
    (hD : p * (p - r) * (p + r) * (2 * p - r) ≠ 0) :
    (residueProfile p r ≤ 1 / r ↔
      0 ≤ (p ^ 3 - r * p ^ 2 - 5 * r ^ 2 * p + 3 * r ^ 3) *
        (p * (p - r) * (p + r) * (2 * p - r))) ∧
    (residueProfile p r < 1 / r ↔
      0 < (p ^ 3 - r * p ^ 2 - 5 * r ^ 2 * p + 3 * r ^ 3) *
        (p * (p - r) * (p + r) * (2 * p - r))) := by
  have hn := hD
  have hd := (mul_ne_zero_iff.mp hn).2
  have hn' := (mul_ne_zero_iff.mp hn).1
  have hplus := (mul_ne_zero_iff.mp hn').2
  have hn'' := (mul_ne_zero_iff.mp hn').1
  have hpr := (mul_ne_zero_iff.mp hn'').2
  have hp := (mul_ne_zero_iff.mp hn'').1
  have he : 1 / r - residueProfile p r =
      ((p ^ 3 - r * p ^ 2 - 5 * r ^ 2 * p + 3 * r ^ 3) *
        (p * (p - r) * (p + r) * (2 * p - r))) /
        (p * (p - r) * (p + r) * (2 * p - r)) ^ 2 := by
    rw [profile_gap hp hpr hplus hd]
    field_simp <;> ring
  have hsq := sq_pos_of_ne_zero hD
  constructor
  · rw [← sub_nonneg, he, le_div_iff₀ hsq, zero_mul]
  · rw [← sub_pos, he, lt_div_iff₀ hsq, zero_mul]

private theorem f_two_periods_eq_profile_interior {p r : ℕ} (hr : 0 < r) (hrp : r < p) :
    f p (2 * p) r = residueProfile p r := by
  have hp : 0 < p := by omega
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr
  have hrpq : (r : ℚ) < p := by exact_mod_cast hrp
  have hp0 : (p : ℚ) ≠ 0 := hpq.ne'
  have hr0 : (r : ℚ) ≠ 0 := hrq.ne'
  have hw (g : ℕ) (hg : 0 < g) (hgl : g ≤ 2 * p) :
      w (2 * p) g = 1 / (g : ℚ) - 2 / ((2 * p : ℕ) : ℚ) +
        (g : ℚ) / ((2 * p : ℕ) : ℚ) ^ 2 := by
    have he := inv_eq_K_add_w (L := 2 * p) hg
    rw [K_of_le hgl] at he
    rw [one_div]
    linarith
  rw [f_eq_four_terms hrp.le, hw r hr (by omega),
    hw (p - r) (by omega) (by omega), hw (p + r) (by omega) (by omega),
    hw (2 * p - r) (by omega) (by omega)]
  unfold residueProfile
  rw [Nat.cast_sub hrp.le, Nat.cast_sub (by omega : r ≤ 2 * p)]
  push_cast
  have hpr : (p : ℚ) - r ≠ 0 := by linarith
  have hplus : (p : ℚ) + r ≠ 0 := by linarith
  have hd : 2 * (p : ℚ) - r ≠ 0 := by linarith
  field_simp
  ring

private theorem residue_zero_weight (p : ℕ) :
    f p (2 * p) 0 = 1 / (2 * (p : ℚ)) := by
  rw [f_eq_four_terms (Nat.zero_le p)]
  by_cases hp : p = 0
  · simp [hp, w]
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  simp only [w, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, mul_zero, div_zero,
    zero_add, add_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [show 2 * p - p = p by omega]
  push_cast
  field_simp
  ring

theorem f_two_periods_eq_profile {p r : ℕ} (hrp : r ≤ p) :
    f p (2 * p) r = residueProfile p r +
      if r = 0 ∨ r = p then 1 / (p : ℚ) else 0 := by
  by_cases hp : p = 0
  · subst p
    have : r = 0 := by omega
    subst r
    norm_num [f, w, residueProfile]
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hzero : residueProfile p 0 + 1 / (p : ℚ) = 1 / (2 * (p : ℚ)) := by
    unfold residueProfile
    field_simp
    ring
  by_cases hr : r = 0
  · subst r
    simp only [true_or, if_true, Nat.cast_zero]
    rw [residue_zero_weight, hzero]
  by_cases he : r = p
  · subst r
    have hf : f p (2 * p) p = f p (2 * p) 0 := by
      rw [f_eq_four_terms le_rfl, f_eq_four_terms (Nat.zero_le p)]
      simp [w, Nat.mul_succ, two_mul, add_comm, add_left_comm]
    rw [hf, residue_zero_weight]
    simp only [or_true, if_true]
    have heq := residueProfile_symm (p : ℚ) 0
    simp only [sub_zero] at heq
    rw [heq]
    exact hzero.symm
  · simp only [hr, he, or_self, if_false, add_zero]
    exact f_two_periods_eq_profile_interior (by omega) (by omega)

private theorem profile_le_small {p r k : ℚ} (hp : 7 ≤ p)
    (hk : k = 1 ∨ k = 2 ∨ k = 4) (hp₄ : k = 4 → 41 / 4 ≤ p) (hkr : k ≤ r) (hkp : k ≤ p - r) :
    residueProfile p r < 1 / k := by
  have hkpos : 0 < k := by rcases hk with rfl | rfl | rfl <;> norm_num
  have hsmall : residueProfile p k < 1 / k := by
    have hp0 : 0 < p := by linarith
    have hpk : 0 < p - k := by
      rcases hk with rfl | rfl | rfl <;> linarith
    have hplus : 0 < p + k := by linarith
    have hd : 0 < 2 * p - k := by linarith
    apply (residueProfile_small (by positivity)).2.mpr
    apply mul_pos _ (by positivity)
    rcases hk with rfl | rfl | rfl
    · obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hp
      ring_nf
      positivity
    · obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hp
      ring_nf
      positivity
    · obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le (hp₄ rfl)
      ring_nf
      positivity
  by_cases hhalf : 2 * r ≤ p
  · exact (residueProfile_antitone hkpos hkr (by linarith)).1.trans_lt hsmall
  · rw [← residueProfile_symm p r]
    exact (residueProfile_antitone hkpos hkp (by linarith)).1.trans_lt hsmall

private def signedOne {p : ℕ} (x : ZMod p) : Prop := x = 1 ∨ x = -1

private theorem val_eq_neg_of_sub {p : ℕ} [NeZero p] {x : ZMod p} {j : ℕ}
    (h : p - x.val = j) : x = -(j : ZMod p) := by
  have hv : x.val < p := ZMod.val_lt x
  have heq : x.val + j = p := by omega
  have hz : x + (j : ZMod p) = 0 := by
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add, heq]
    simp
  exact eq_neg_of_add_eq_zero_left hz

private theorem weight_le_one {p : ℕ} (hp : 7 ≤ p) [NeZero p]
    {x : ZMod p} : f p (2 * p) x.val < 1 := by
  by_cases hx : x = 0
  · subst x
    rw [ZMod.val_zero, residue_zero_weight]
    have hpq : (7 : ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (0 : ℚ) < p := by linarith
    apply (div_lt_iff₀ (by positivity)).2
    norm_num
    linarith
  have hv : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx)
  have hvp : x.val < p := ZMod.val_lt x
  rw [f_two_periods_eq_profile hvp.le, if_neg (by omega), add_zero]
  have he := profile_le_small (p := (p : ℚ)) (r := (x.val : ℚ))
    (k := 1) (by
      exact_mod_cast hp) (Or.inl rfl) (by norm_num)
    (by exact_mod_cast hv) (by
      rw [← Nat.cast_sub hvp.le]
      exact_mod_cast (by omega : 1 ≤ p - x.val))
  simpa using he

private theorem weight_le_half {p : ℕ} (hp : 7 ≤ p) [NeZero p]
    {x : ZMod p} (hx₁ : ¬signedOne x) :
    f p (2 * p) x.val < 1 / 2 := by
  by_cases hx : x = 0
  · subst x
    rw [ZMod.val_zero, residue_zero_weight]
    have hpq : (7 : ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (0 : ℚ) < p := by linarith
    apply (div_lt_iff₀ (by positivity)).2
    norm_num
    linarith
  have hv : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx)
  have hvp : x.val < p := ZMod.val_lt x
  have hv₁ : x.val ≠ 1 := by
    intro h
    apply hx₁
    left
    rw [← ZMod.natCast_zmod_val x, h]
    simp
  have hv₂ : p - x.val ≠ 1 := by
    intro h
    apply hx₁
    right
    simpa only [Nat.cast_one] using val_eq_neg_of_sub h
  rw [f_two_periods_eq_profile hvp.le, if_neg (by omega), add_zero]
  apply profile_le_small (by
      exact_mod_cast hp) (Or.inr (Or.inl rfl)) (by norm_num)
  · exact_mod_cast (by omega : 2 ≤ x.val)
  · rw [← Nat.cast_sub hvp.le]
    exact_mod_cast (by omega : 2 ≤ p - x.val)

private theorem weight_le_quarter {p : ℕ} (hp : 11 ≤ p) [NeZero p]
    {x : ZMod p}
    (hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → x ≠ (j : ZMod p) ∧ x ≠ -(j : ZMod p)) :
    f p (2 * p) x.val < 1 / 4 := by
  by_cases hx : x = 0
  · subst x
    rw [ZMod.val_zero, residue_zero_weight]
    have hpq : (11 : ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (0 : ℚ) < p := by linarith
    apply (div_lt_iff₀ (by positivity)).2
    norm_num
    linarith
  have hv : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx)
  have hvp : x.val < p := ZMod.val_lt x
  have hlow : 4 ≤ x.val := by
    by_contra h
    have hle : x.val ≤ 3 := by omega
    exact (hsmall x.val hv hle).1 (ZMod.natCast_zmod_val x).symm
  have hhigh : 4 ≤ p - x.val := by
    by_contra h
    have hpos : 1 ≤ p - x.val := by omega
    have hle : p - x.val ≤ 3 := by omega
    exact (hsmall (p - x.val) hpos hle).2 (val_eq_neg_of_sub rfl)
  rw [f_two_periods_eq_profile hvp.le, if_neg (by omega), add_zero]
  apply profile_le_small (by
      have : (11 : ℚ) ≤ p := by exact_mod_cast hp
      linarith) (Or.inr (Or.inr rfl)) (by
        intro _
        have : (11 : ℚ) ≤ p := by exact_mod_cast hp
        linarith)
  · exact_mod_cast hlow
  · rw [← Nat.cast_sub hvp.le]
    exact_mod_cast hhigh

private theorem not_adjacent_ones {p : ℕ} {q x : ZMod p}
    (hq : ¬signedOne q) (hx : signedOne x) : ¬signedOne (q * x) := by
  rcases hx with rfl | rfl
  · simpa [signedOne] using hq
  · intro h
    rcases h with h | h
    · apply hq
      right
      simpa using congrArg Neg.neg h
    · apply hq
      left
      simpa using congrArg Neg.neg h

private theorem middle_not_small {p : ℕ} (hp : 11 ≤ p) [NeZero p]
    {q x : ZMod p} (hq : ¬signedOne q) (hx : signedOne x)
    (hlast : signedOne (q * (q * x))) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → q * x ≠ (j : ZMod p) ∧ q * x ≠ -(j : ZMod p) := by
  have hnot (j : ℕ) (hj : j = 3 ∨ j = 5 ∨ j = 8 ∨ j = 10) :
      (j : ZMod p) ≠ 0 := by
    have hjpos : 0 < j := by rcases hj with rfl | rfl | rfl | rfl <;> omega
    have hjp : j < p := by rcases hj with rfl | rfl | rfl | rfl <;> omega
    simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using
      (show ¬p ∣ j from fun hd => (Nat.le_of_dvd hjpos hd).not_gt hjp)
  have hs : (q * x) ^ 2 = (1 : ZMod p) ∨ (q * x) ^ 2 = -1 := by
    have heq : (q * x) ^ 2 = (q * (q * x)) * x := by ring
    rcases hx with hx | hx <;> rcases hlast with hl | hl
    · left
      calc
        _ = (q * (q * x)) * x := heq
        _ = 1 := by rw [hl, hx]; norm_num
    · right
      calc
        _ = (q * (q * x)) * x := heq
        _ = -1 := by rw [hl, hx]; norm_num
    · right
      calc
        _ = (q * (q * x)) * x := heq
        _ = -1 := by rw [hl, hx]; norm_num
    · left
      calc
        _ = (q * (q * x)) * x := heq
        _ = 1 := by rw [hl, hx]; norm_num
  intro j hj hj₃
  have hjcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hjcases with rfl | rfl | rfl
  · simpa only [Nat.cast_one] using not_or.mp (not_adjacent_ones hq hx)
  all_goals
    constructor <;> intro he <;>
      rcases hs with hs | hs <;> rw [he] at hs <;> norm_num at hs
    all_goals
      first
      | exact hnot 3 (by omega) (by linear_combination hs)
      | exact hnot 5 (by omega) (by linear_combination hs)
      | exact hnot 8 (by omega) (by linear_combination hs)
      | exact hnot 10 (by omega) (by linear_combination hs)

private theorem residue_pair_bound {p : ℕ} (hp : 7 ≤ p) [NeZero p]
    {q x : ZMod p} (hq : q ≠ 1 ∧ q ≠ -1) :
    f p (2 * p) x.val + f p (2 * p) (q * x).val < 3 / 2 := by
  have hq' : ¬signedOne q := not_or.mpr hq
  by_cases hx₁ : signedOne x
  · have h₁ := weight_le_one hp (x := x)
    have h₂ := weight_le_half hp (not_adjacent_ones hq' hx₁)
    linarith
  · have h₁ := weight_le_half hp hx₁
    have h₂ := weight_le_one hp (x := q * x)
    linarith

private theorem residue_triple_bound {p : ℕ} (hp : 11 ≤ p) [NeZero p]
    {q x : ZMod p} (hq : q ≠ 1 ∧ q ≠ -1) :
    f p (2 * p) x.val + f p (2 * p) (q * x).val +
      f p (2 * p) (q * (q * x)).val < 9 / 4 := by
  have hp₇ : 7 ≤ p := by omega
  have hq' : ¬signedOne q := not_or.mpr hq
  have h₁ := weight_le_one hp₇ (x := x)
  have h₂ := weight_le_one hp₇ (x := q * x)
  have h₃ := weight_le_one hp₇ (x := q * (q * x))
  by_cases hx₁ : signedOne x
  · have hmid := not_adjacent_ones hq' hx₁
    by_cases hx₃ : signedOne (q * (q * x))
    · have hm := weight_le_quarter hp (middle_not_small hp hq' hx₁ hx₃)
      linarith
    · have hm := weight_le_half hp₇ hmid
      have hl := weight_le_half hp₇ hx₃
      linarith
  · have hfirst := weight_le_half hp₇ hx₁
    by_cases hx₂ : signedOne (q * x)
    · have hl := weight_le_half hp₇ (not_adjacent_ones hq' hx₂)
      linarith
    · have hm := weight_le_half hp₇ hx₂
      linarith

private theorem residue_orbit_bounds {p : ℕ} (hp : 2 ≤ p) (hp₄ : p ≠ 4) (hp₅ : p ≠ 5) :
    ∀ q x : ZMod p, q ≠ 1 ∧ q ≠ -1 →
      f p (2 * p) x.val + f p (2 * p) (q * x).val < 3 / 2 ∧
      f p (2 * p) x.val + f p (2 * p) (q * x).val +
        f p (2 * p) (q * (q * x)).val < 9 / 4 := by
  by_cases hlarge : 11 ≤ p
  · let : NeZero p := ⟨by omega⟩
    intro q x hq
    exact ⟨residue_pair_bound (by omega) hq, residue_triple_bound hlarge hq⟩
  have hsmall : p = 2 ∨ p = 3 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem signedOne_of_prime_factors {p n : ℕ} (hn : n ≠ 0)
    (h : ∀ q, q.Prime → q ∣ n → signedOne (q : ZMod p)) :
    signedOne (n : ZMod p) := by
  induction n using Nat.recOnMul with
  | zero => exact False.elim (hn rfl)
  | one => simp [signedOne]
  | prime q hq => exact h q hq dvd_rfl
  | mul a b ha hb =>
    have ha' := ha (mul_ne_zero_iff.mp hn).1
      (fun q hq hd => h q hq (hd.trans (dvd_mul_right a b)))
    have hb' := hb (mul_ne_zero_iff.mp hn).2
      (fun q hq hd => h q hq (hd.trans (dvd_mul_left b a)))
    rw [Nat.cast_mul]
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;>
      simp [signedOne, ha', hb']

private theorem residue_average_from_divisor {p q m : ℕ} (hp : 2 ≤ p)
    (hp₄ : p ≠ 4) (hp₅ : p ≠ 5) (hqm : q ∣ m) (hm : m ≠ 0)
    (hqmod : (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1) :
    (∑ d ∈ m.divisors, f p (2 * p) (d % p)) < (3 / 4 : ℚ) * m.divisors.card := by
  let : NeZero p := ⟨by omega⟩
  have hq0 : q ≠ 0 := fun h => hm (by simpa [h] using hqm)
  have hex : ∃ s, s.Prime ∧ s ∣ q ∧ ¬signedOne (s : ZMod p) := by
    by_contra! h
    exact (not_or.mpr hqmod) (signedOne_of_prime_factors hq0 h)
  obtain ⟨s, hs, hsq, hsmod⟩ := hex
  apply divisor_chain_average_lt (Or.inr hs) (hsq.trans hqm) hm
    (fun d => f p (2 * p) (d % p)) (3 / 4)
  · intro r _
    have he := (residue_orbit_bounds hp hp₄ hp₅ (s : ZMod p) (r : ZMod p)
      (not_or.mp hsmod)).1
    norm_num only [← Nat.cast_mul, ZMod.val_natCast] at he ⊢
    exact he
  · intro r _
    have he := (residue_orbit_bounds hp hp₄ hp₅ (s : ZMod p) (r : ZMod p)
      (not_or.mp hsmod)).2
    have hmul : s * (s * r) = s ^ 2 * r := by ring
    norm_num only [← Nat.cast_mul, ZMod.val_natCast, hmul] at he ⊢
    exact he

private theorem profile_one_gt_three_quarters {p : ℕ} (hp : 2 ≤ p) :
    (3 / 4 : ℚ) < residueProfile p 1 := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hminus : (p : ℚ) - 1 ≠ 0 := by linarith
  have hplus : (p : ℚ) + 1 ≠ 0 := by positivity
  have hdouble : 2 * (p : ℚ) - 1 ≠ 0 := by linarith
  have hid : (residueProfile p 1 - 3 / 4) *
      (4 * (p : ℚ) * (p - 1) * (p + 1) * (2 * p - 1)) =
      2 * (p : ℚ) ^ 4 - 5 * p ^ 3 + 2 * p ^ 2 + 21 * p - 12 := by
    unfold residueProfile
    have hd' : (p : ℚ) * 2 - 1 ≠ 0 := by linarith
    field_simp [hp0, hminus, hplus, hdouble, hd']
    ring
  have hpoly : 0 < 2 * (p : ℚ) ^ 4 - 5 * p ^ 3 + 2 * p ^ 2 + 21 * p - 12 := by
    obtain ⟨t, ht, heq⟩ := exists_nonneg_add_of_le hpq
    rw [← heq]
    ring_nf
    positivity
  have hD : 0 < 4 * (p : ℚ) * (p - 1) * (p + 1) * (2 * p - 1) := by
    apply mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by positivity))
      (by linarith)
  have hprod : 0 < (residueProfile p 1 - 3 / 4) *
      (4 * (p : ℚ) * (p - 1) * (p + 1) * (2 * p - 1)) := by
    rw [hid]
    exact hpoly
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hD).mp hprod)

private theorem weight_signedOne {p : ℕ} (hp : 2 ≤ p) {x : ZMod p}
    (hx : signedOne x) : f p (2 * p) x.val = residueProfile p 1 := by
  rcases hx with rfl | rfl
  · rw [ZMod.val_one'' (by omega)]
    exact f_two_periods_eq_profile_interior (by omega) (by omega)
  · have hv : (-1 : ZMod p).val = p - 1 := by
      cases p with
      | zero => omega
      | succ n => simpa using ZMod.val_neg_one n
    rw [hv, f_two_periods_eq_profile_interior (by omega)
      (by omega), Nat.cast_sub (by omega)]
    norm_num only [Nat.cast_one]
    exact residueProfile_symm (p : ℚ) 1

theorem residue_average_three_quarters {p m : ℕ} (hp : 2 ≤ p)
    (hp₄ : p ≠ 4) (hp₅ : p ≠ 5) :
    ((∑ d ∈ m.divisors, f p (2 * p) (d % p)) < (3 / 4 : ℚ) * m.divisors.card ↔
      ∃ q ∈ m.divisors, (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1) ∧
    ((∑ d ∈ m.divisors, f p (2 * p) (d % p)) = (3 / 4 : ℚ) * m.divisors.card ↔
      m = 0) ∧
    ((∑ d ∈ m.divisors, f p (2 * p) (d % p)) ≤ (3 / 4 : ℚ) * m.divisors.card ↔
      m = 0 ∨ ∃ q ∈ m.divisors, (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1) := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hE : ∃ q ∈ m.divisors, (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1
  · obtain ⟨q, hq, hqmod⟩ := hE
    have hlt := residue_average_from_divisor hp hp₄ hp₅ (Nat.dvd_of_mem_divisors hq)
      (Nat.mem_divisors.mp hq).2 hqmod
    exact ⟨iff_of_true hlt ⟨q, hq, hqmod⟩, iff_of_false (ne_of_lt hlt) hm,
      iff_of_true hlt.le (Or.inr ⟨q, hq, hqmod⟩)⟩
  · have heq : (∑ d ∈ m.divisors, f p (2 * p) (d % p)) =
        (m.divisors.card : ℚ) * residueProfile p 1 := by
      calc
        _ = ∑ _d ∈ m.divisors, residueProfile p 1 := by
          apply sum_congr rfl
          intro d hd
          have hx : signedOne (d : ZMod p) := by
            by_cases hd1 : (d : ZMod p) = 1
            · exact Or.inl hd1
            · exact Or.inr (by
                by_contra hdneg
                exact hE ⟨d, hd, hd1, hdneg⟩)
          simpa only [ZMod.val_natCast] using weight_signedOne hp hx
        _ = _ := by simp
    have ht : (0 : ℚ) < m.divisors.card := by
      exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
    have hmul := mul_lt_mul_of_pos_right (profile_one_gt_three_quarters hp) ht
    have hgt : (3 / 4 : ℚ) * m.divisors.card <
        ∑ d ∈ m.divisors, f p (2 * p) (d % p) := by
      rw [heq]
      nlinarith
    exact ⟨iff_of_false (not_lt_of_ge hgt.le) hE,
      iff_of_false (Ne.symm (ne_of_lt hgt)) hm,
      iff_of_false (not_le_of_gt hgt) (not_or.mpr ⟨hm, hE⟩)⟩

end D5.S3.Arith.ErdosNicolas
end

-- SmallChains
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

def smallChainExponent (p : ℕ) : ℕ := if p = 5 then 4 else if p = 7 then 3 else 2

def smallChainLength (p : ℕ) : ℕ :=
  if p = 5 then 10 else if p = 7 then 7 else if p = 11 then 22 else 13

def smallChainResidual (p : ℕ) : ℚ :=
  if p = 5 then 5939 / 7560 else if p = 7 then 53 / 105 else
  if p = 11 then 64123 / 90090 else 2081 / 3432

private def shortProfile (p L r : ℕ) : ℚ :=
  w L r + w L (p - r) + if p < L then w L (p + r) + w L (2 * p - r) else 0

private theorem shortProfile_eq {p L r : ℕ} (hL : L = p ∨ L = 2 * p)
    (hr : 0 < r) (hrp : r < p) : shortProfile p L r = f p L r := by
  rcases hL with rfl | rfl
  · simp only [shortProfile, lt_self_iff_false, ite_false, add_zero]
    exact ((f_eq_two_terms hrp.le).2 (Or.inr (by omega))).symm
  · have hp : p < 2 * p := by omega
    simp only [shortProfile, hp, ite_true]
    rw [f_eq_four_terms hrp.le]
    ring

private def ShortChainTable (p L : ℕ) (c : ℚ) : Prop :=
  ∀ r q : Fin p, 0 < r.val → 1 < q.val → q.val < p - 1 →
    shortProfile p L r.val + shortProfile p L (r.val * q.val % p) ≤ 2 * c ∧
    shortProfile p L r.val + shortProfile p L (r.val * q.val % p) +
      shortProfile p L (r.val * q.val ^ 2 % p) ≤ 3 * c

private def chainDenominator (p : ℕ) : ℕ :=
  if p = 5 then 7560 else if p = 7 then 420 else
  if p = 11 then 232792560 else 360360

private def chainNumerator (p : ℕ) : ℕ :=
  if p = 5 then 5939 else if p = 7 then 212 else
  if p = 11 then 165693832 else 218505

private def scaledProfile (p r : ℕ) : ℕ :=
  if p = 5 then [756, 7014, 3789, 3789, 7014].getD r 0 else
  if p = 7 then [0, 310, 114, 65, 65, 114, 310].getD r 0 else
  if p = 11 then
    [10581480, 223067676, 108319988, 72087990, 56417764, 50111607,
      50111607, 56417764, 72087990, 108319988, 223067676].getD r 0 else
    [0, 307230, 129780, 72996, 46970, 33957, 28380, 28380,
      33957, 46970, 72996, 129780, 307230].getD r 0

private theorem scaledProfile_eq {p r : ℕ}
    (hp : p ∈ ({5, 7, 11, 13} : Finset ℕ)) (hrp : r < p) :
    shortProfile p (smallChainLength p) r =
      (scaledProfile p r : ℚ) / chainDenominator p := by
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> interval_cases r <;>
    norm_num [shortProfile, smallChainLength, w, scaledProfile, chainDenominator,
      List.getD]

private def ShortIntegerTable (p : ℕ) : Prop :=
  ∀ r q : Fin p, 0 < r.val → 1 < q.val → q.val < p - 1 →
    scaledProfile p r.val + scaledProfile p (r.val * q.val % p) ≤
        2 * chainNumerator p ∧
      scaledProfile p r.val + scaledProfile p (r.val * q.val % p) +
          scaledProfile p (r.val * q.val ^ 2 % p) ≤ 3 * chainNumerator p

private theorem short_table_five : ShortIntegerTable 5 := by
  unfold ShortIntegerTable
  decide

private theorem short_table_seven : ShortIntegerTable 7 := by
  unfold ShortIntegerTable
  decide

private theorem short_table_eleven : ShortIntegerTable 11 := by
  unfold ShortIntegerTable
  decide

private theorem short_table_thirteen : ShortIntegerTable 13 := by
  unfold ShortIntegerTable
  decide

private theorem small_chain_integer_table {p : ℕ}
    (hp : p ∈ ({5, 7, 11, 13} : Finset ℕ)) : ShortIntegerTable p := by
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact short_table_five
  · exact short_table_seven
  · exact short_table_eleven
  · exact short_table_thirteen

private theorem small_chain_table {p : ℕ} (hp : p ∈ ({5, 7, 11, 13} : Finset ℕ)) :
    ShortChainTable p (smallChainLength p) (smallChainResidual p) := by
  have hden : (0 : ℚ) < chainDenominator p := by
    unfold chainDenominator
    split_ifs <;> norm_num
  have hpn : 0 < p := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hc : smallChainResidual p =
      (chainNumerator p : ℚ) / chainDenominator p := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [smallChainResidual, chainNumerator, chainDenominator]
  intro r q hr hq hqtop
  have ht := small_chain_integer_table hp r q hr hq hqtop
  rw [scaledProfile_eq hp r.isLt, scaledProfile_eq hp (Nat.mod_lt _ hpn),
    scaledProfile_eq hp (Nat.mod_lt _ hpn), hc]
  constructor
  · have h : (scaledProfile p r.val : ℚ) +
        scaledProfile p (r.val * q.val % p) ≤ 2 * chainNumerator p := by
      exact_mod_cast ht.1
    simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right h hden.le
  · have h : (scaledProfile p r.val : ℚ) +
        scaledProfile p (r.val * q.val % p) + scaledProfile p (r.val * q.val ^ 2 % p) ≤
          3 * chainNumerator p := by exact_mod_cast ht.2
    simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right h hden.le

theorem small_chain_test {p a : ℕ} (hp : p ∈ ({5, 7, 11, 13} : Finset ℕ))
    (ha : smallChainExponent p ≤ a) :
    KernelTest a p (smallChainLength p) 1 1 (smallChainResidual p) := by
  have hbase : KernelTest (smallChainExponent p) p (smallChainLength p)
      1 1 (smallChainResidual p) := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [smallChainExponent, smallChainLength, smallChainResidual,
        KernelTest, criterionGap]
  have he : 0 < smallChainExponent p := by
    unfold smallChainExponent
    split_ifs <;> norm_num
  have hL : (0 : ℚ) < smallChainLength p := by
    unfold smallChainLength
    split_ifs <;> norm_num
  have hF : 0 ≤ (1 : ℚ) + smallChainResidual p - 1 := by
    unfold smallChainResidual
    split_ifs <;> norm_num
  have hpn : 0 < p := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hpq : (0 : ℚ) < p := by exact_mod_cast hpn
  exact kernelTest_exponent_mono he ha hF hbase

theorem small_chain_average {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hps : p ∈ ({5, 7, 11, 13} : Finset ℕ)) (hqm : q ∣ m) (hpm : ¬p ∣ m)
    (hq₁ : q % p ≠ 1) (hqMinus : q % p ≠ p - 1) :
    (∑ d ∈ m.divisors, f p (smallChainLength p) (d % p)) ≤
      smallChainResidual p * (m.divisors.card : ℚ) := by
  have hqr : 0 < q % p := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hpm ((Nat.dvd_of_mod_eq_zero hz).trans hqm)
  have hqhi : q % p < p := Nat.mod_lt _ hp.pos
  have hqlo : 1 < q % p := by omega
  have hqtop : q % p < p - 1 := by omega
  have hL : smallChainLength p = p ∨ smallChainLength p = 2 * p := by
    simp only [mem_insert, mem_singleton] at hps
    rcases hps with rfl | rfl | rfl | rfl <;> norm_num [smallChainLength]
  have ht := small_chain_table hps
  have hbound (r : ℕ) (hr : ¬p ∣ r) :
      f p (smallChainLength p) (r % p) +
          f p (smallChainLength p) ((q * r) % p) ≤ 2 * smallChainResidual p ∧
      f p (smallChainLength p) (r % p) +
          f p (smallChainLength p) ((q * r) % p) +
          f p (smallChainLength p) ((q ^ 2 * r) % p) ≤ 3 * smallChainResidual p := by
    have hrlo : 0 < r % p := by
      apply Nat.pos_of_ne_zero
      exact fun hz => hr (Nat.dvd_of_mod_eq_zero hz)
    have hrhi : r % p < p := Nat.mod_lt _ hp.pos
    have hpq : ¬p ∣ q := fun h => hpm (h.trans hqm)
    have hr₂ : ¬p ∣ q * r := hp.not_dvd_mul hpq hr
    have hr₃ : ¬p ∣ q ^ 2 * r :=
      hp.not_dvd_mul (fun h => hpq (hp.dvd_of_dvd_pow h)) hr
    have hr₂lo : 0 < (q * r) % p := Nat.pos_of_ne_zero
      (fun hz => hr₂ (Nat.dvd_of_mod_eq_zero hz))
    have hr₃lo : 0 < (q ^ 2 * r) % p := Nat.pos_of_ne_zero
      (fun hz => hr₃ (Nat.dvd_of_mod_eq_zero hz))
    have he₂ : r % p * (q % p) % p = (q * r) % p := by
      rw [← Nat.mul_mod, Nat.mul_comm]
    have he₃ : r % p * (q % p) ^ 2 % p = (q ^ 2 * r) % p := by
      simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, Nat.mul_comm]
    have hh := ht ⟨r % p, hrhi⟩ ⟨q % p, hqhi⟩ hrlo hqlo hqtop
    change shortProfile p (smallChainLength p) (r % p) +
        shortProfile p (smallChainLength p) (r % p * (q % p) % p) ≤ _ ∧
      shortProfile p (smallChainLength p) (r % p) +
          shortProfile p (smallChainLength p) (r % p * (q % p) % p) +
          shortProfile p (smallChainLength p) (r % p * (q % p) ^ 2 % p) ≤ _ at hh
    rw [he₂, he₃, shortProfile_eq hL hrlo hrhi,
      shortProfile_eq hL hr₂lo (Nat.mod_lt _ hp.pos),
      shortProfile_eq hL hr₃lo (Nat.mod_lt _ hp.pos)] at hh
    exact hh
  exact divisor_chain_average_coprime (fun _ => Or.inr hq) hqm (fun _ => hpm)
    (fun r => f p (smallChainLength p) (r % p)) (smallChainResidual p)
    (fun r _ hr => (hbound r hr).1) (fun r _ hr => (hbound r hr).2)

end D5.S3.Arith.ErdosNicolas
end

-- Classification
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

theorem good_implies_claim (h : ∀ n : ℕ, 0 < n → Good n) : ErdosNicolasClaim := by
  intro n hn
  have hnE : n ∉ exceptions := by
    simp only [exceptions, mem_insert, mem_singleton] at *
    omega
  simpa only [Good, hnE, ↓reduceIte] using h n (by omega)

def smallPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17}

def largePrimes (N : ℕ) : Finset ℕ := (Ico 19 N).filter Nat.Prime

theorem mem_largePrimes {p N : ℕ} :
    p ∈ largePrimes N ↔ (19 ≤ p ∧ p < N) ∧ p.Prime := by
  simp only [largePrimes, mem_filter, mem_Ico]

def primeFreePart (n p : ℕ) : ℕ := n / p ^ n.factorization p

def HasExceptionalInput (n : ℕ) : Prop :=
  ∃ p ∈ n.primeFactors, n / p ∈ exceptions ∨ primeFreePart n p ∈ exceptions

def smallLifts : Finset ℕ :=
  smallPrimes.biUnion fun p =>
    (exceptions.image (p * ·)) ∪
      (exceptions.filter fun e => ¬p ∣ e).biUnion fun e =>
        (Ico 1 (firstExponent p)).image fun a => p ^ a * e

def largeLiftExponents (p : ℕ) : Finset ℕ := Icc 1 (if p < 29 then 2 else 1)

def largeLiftTriples : Set (ℕ × ℕ × ℕ) :=
  {v | v.1 ∈ exceptions ∧ v.2.1 ∈ largePrimes 674 ∧ v.2.2 ∈ largeLiftExponents v.2.1}

def largeLiftValue (v : ℕ × ℕ × ℕ) : ℕ := v.2.1 ^ v.2.2 * v.1

def boxPrimes : Fin 7 → ℕ := ![2, 3, 5, 7, 11, 13, 17]

def mainCaps : Fin 7 → ℕ := ![17, 7, 3, 2, 1, 1, 1]

def mainBox : Finset (Fin 7 → ℕ) :=
  Fintype.piFinset fun i => range (mainCaps i + 1)

def mainBoxValue (v : Fin 7 → ℕ) : ℕ := ∏ i, boxPrimes i ^ v i

def residueCap (q : ℕ) : ℕ :=
  if q = 2 then 17 else if q = 3 then 7 else if q = 5 then 4 else
  if q = 7 then 3 else if q = 11 then 2 else if q = 13 then 2 else 1

def residueBox (p : ℕ) : Finset (Fin p → ℕ) :=
  Fintype.piFinset fun q => range ((if q.val.Prime then residueCap q.val else 0) + 1)

def residueBoxValue (p : ℕ) (v : Fin p → ℕ) : ℕ := p * ∏ q, q.val ^ v q

def extraValues : Finset ℕ := {625, 6875, 343, 4459, 121, 169}

def BaseOK : Prop := ∀ n ∈ exceptions, Good n

def SmallLiftsOK : Prop := ∀ n ∈ smallLifts, Good n

def LargeLiftsOK : Prop :=
  ∀ v ∈ largeLiftTriples, hHat (largeLiftValue v) < ((largeLiftValue v).divisors.card : ℚ)

def ResidueTreeOK : Prop :=
  ∀ p ∈ largePrimes 107, ∀ v ∈ residueBox p,
    hHat (residueBoxValue p v / p) ≤ ((residueBoxValue p v / p).divisors.card : ℚ) →
    hHat (residueBoxValue p v) < ((residueBoxValue p v).divisors.card : ℚ)

def MainBoxOK : Prop := ∀ v ∈ mainBox, Good (mainBoxValue v)

def ExtraOK : Prop := ∀ n ∈ extraValues, Good n

private theorem good_uniform_bound {n : ℕ} (h : Good n) :
    hHat n ≤ (8 / 7 : ℚ) * n.divisors.card := by
  unfold Good at h
  split_ifs at h with hn
  · linarith [h.2]
  · have ht : (0 : ℚ) ≤ n.divisors.card := Nat.cast_nonneg _
    linarith

private theorem good_nonexception_bound {n : ℕ} (h : Good n) (hn : n ∉ exceptions) :
    hHat n ≤ (n.divisors.card : ℚ) := by
  exact (by simpa only [Good, hn, ↓reduceIte] using h :
    hHat n < (n.divisors.card : ℚ)).le

private theorem nonexceptional_inputs {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (h : ¬HasExceptionalInput n) :
    n / p ∉ exceptions ∧ primeFreePart n p ∉ exceptions := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
  constructor
  · intro he
    exact h ⟨p, hmem, Or.inl he⟩
  · intro he
    exact h ⟨p, hmem, Or.inr he⟩

private theorem induction_inputs_lt {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) :
    0 < n / p ∧ n / p < n ∧ 0 < primeFreePart n p ∧ primeFreePart n p < n := by
  have ha := hp.factorization_pos_of_dvd hn.ne' hpn
  have hm : 0 < primeFreePart n p := Nat.ordCompl_pos p hn.ne'
  have hpow : 1 < p ^ n.factorization p := one_lt_pow₀ hp.one_lt (by omega)
  exact ⟨Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos, Nat.div_lt_self hn hp.one_lt,
    hm, Nat.div_lt_self hn hpow⟩

private theorem induction_input_bounds {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (ih : ∀ k < n, 0 < k → Good k) (h : ¬HasExceptionalInput n) :
    hHat (primeFreePart n p) ≤ ((primeFreePart n p).divisors.card : ℚ) ∧
      hHat (n / p) ≤ ((n / p).divisors.card : ℚ) := by
  obtain ⟨hpos, hlt, hmpos, hmlt⟩ := induction_inputs_lt hn hp hpn
  obtain ⟨he, hem⟩ := nonexceptional_inputs hn hp hpn h
  exact ⟨good_nonexception_bound (ih _ hmlt hmpos) hem,
    good_nonexception_bound (ih _ hlt hpos) he⟩

private theorem prime_lt_nineteen {p : ℕ} (hp : p.Prime) (h : p < 19) :
    p ∈ smallPrimes := by
  interval_cases p <;> norm_num [smallPrimes] at *

private theorem prime_lt_677_le_673 {p : ℕ} (hp : p.Prime) (h : p < 677) :
    p ≤ 673 := by
  by_contra hh
  have hlow : 674 ≤ p := by omega
  interval_cases p <;> norm_num at hp

private theorem large_lift_exponent_mem {p a : ℕ} (hp : 19 ≤ p)
    (ha : 0 < a) (hcut : a < firstExponent p) : a ∈ largeLiftExponents p := by
  simp only [largeLiftExponents, mem_Icc]
  unfold firstExponent at hcut
  split_ifs at hcut <;> split_ifs <;> omega

private theorem exceptional_lift_coverage {n : ℕ} (hn : 0 < n)
    (hprime : ∀ p ∈ n.primeFactors, p < 677)
    (hexp : ∀ p ∈ n.primeFactors, n.factorization p < firstExponent p)
    (h : HasExceptionalInput n) :
    n ∈ smallLifts ∨ ∃ v ∈ largeLiftTriples, n = largeLiftValue v := by
  obtain ⟨p, hpn, he | he⟩ := h
  all_goals have hp := (Nat.mem_primeFactors.mp hpn).1
  all_goals have hpd := (Nat.mem_primeFactors.mp hpn).2.1
  · have hnval : n = p * (n / p) := (Nat.mul_div_cancel' hpd).symm
    by_cases hps : p < 19
    · left
      apply mem_biUnion.mpr
      refine ⟨p, prime_lt_nineteen hp hps, mem_union_left _ ?_⟩
      exact mem_image.mpr ⟨n / p, he, hnval.symm⟩
    · right
      refine ⟨(n / p, p, 1), ?_, ?_⟩
      · change n / p ∈ exceptions ∧ p ∈ largePrimes 674 ∧ 1 ∈ largeLiftExponents p
        refine ⟨he, mem_largePrimes.mpr ⟨⟨by omega, ?_⟩, hp⟩, ?_⟩
        · exact Nat.lt_succ_of_le (prime_lt_677_le_673 hp (hprime p hpn))
        · unfold largeLiftExponents
          split_ifs <;> simp
      · simpa only [largeLiftValue, pow_one] using hnval
  · have hm : ¬p ∣ primeFreePart n p := Nat.not_dvd_ordCompl hp hn.ne'
    have hnval : n = p ^ n.factorization p * primeFreePart n p :=
      (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    have ha : 0 < n.factorization p := hp.factorization_pos_of_dvd hn.ne' hpd
    by_cases hps : p < 19
    · left
      apply mem_biUnion.mpr
      refine ⟨p, prime_lt_nineteen hp hps, mem_union_right _ ?_⟩
      apply mem_biUnion.mpr
      refine ⟨primeFreePart n p, mem_filter.mpr ⟨he, hm⟩, ?_⟩
      exact mem_image.mpr ⟨n.factorization p, mem_Ico.mpr ⟨ha, hexp p hpn⟩,
        hnval.symm⟩
    · right
      refine ⟨(primeFreePart n p, p, n.factorization p), ?_, hnval⟩
      change primeFreePart n p ∈ exceptions ∧ p ∈ largePrimes 674 ∧ n.factorization p ∈ largeLiftExponents p
      exact ⟨he, mem_largePrimes.mpr ⟨⟨by omega,
        Nat.lt_succ_of_le (prime_lt_677_le_673 hp (hprime p hpn))⟩, hp⟩,
        large_lift_exponent_mem (by omega) ha (hexp p hpn)⟩

def BelowSecondCutoffs (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, n.factorization p < secondExponent p

def SmallChainSurvivor (n : ℕ) : Prop :=
  ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), smallChainExponent p ≤ n.factorization p →
    ∀ q ∈ n.primeFactors, q = p ∨ q % p = 1 ∨ q % p = p - 1

private theorem factorization_zero_of_not_mem {n p : ℕ} (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  apply Finsupp.notMem_support_iff.mp
  simpa only [Nat.support_factorization] using hp

private theorem small_factorization_bound {n : ℕ} (h : BelowSecondCutoffs n) (p : ℕ) :
    n.factorization p < secondExponent p := by
  by_cases hp : p ∈ n.primeFactors
  · exact h p hp
  · rw [factorization_zero_of_not_mem hp]
    unfold secondExponent
    split_ifs <;> omega

private theorem small_factorization_reconstruction {n : ℕ} (hn : 0 < n)
    (hprime : ∀ p ∈ n.primeFactors, p ≤ 17) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 * 5 ^ n.factorization 5 *
      7 ^ n.factorization 7 * 11 ^ n.factorization 11 * 13 ^ n.factorization 13 *
      17 ^ n.factorization 17 := by
  have hs : n.primeFactors ⊆ smallPrimes := by
    intro p hp
    exact prime_lt_nineteen (Nat.prime_of_mem_primeFactors hp) (by
      have := hprime p hp
      omega)
  have he : (∏ p ∈ n.primeFactors, p ^ n.factorization p) =
      ∏ p ∈ smallPrimes, p ^ n.factorization p := by
    apply prod_subset hs
    intro p _ hp
    rw [factorization_zero_of_not_mem hp, pow_zero]
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at he
  simpa [smallPrimes, mul_assoc] using he

private theorem chain_forces_zero {n p q : ℕ} (h : SmallChainSurvivor n)
    (hp : p ∈ ({5, 7, 11, 13} : Finset ℕ)) (ha : smallChainExponent p ≤ n.factorization p)
    (hq : ¬(q = p ∨ q % p = 1 ∨ q % p = p - 1)) : n.factorization q = 0 := by
  apply factorization_zero_of_not_mem
  intro hmem
  exact hq (h p hp ha q hmem)

private theorem small_survivor_coverage {n : ℕ} (hn : 0 < n)
    (hprime : ∀ p ∈ n.primeFactors, p ≤ 17) (hcut : BelowSecondCutoffs n)
    (hchain : SmallChainSurvivor n) :
    (∃ v ∈ mainBox, n = mainBoxValue v) ∨ n ∈ extraValues := by
  have h2 := small_factorization_bound hcut 2
  have h3 := small_factorization_bound hcut 3
  have h5 := small_factorization_bound hcut 5
  have h7 := small_factorization_bound hcut 7
  have h11 := small_factorization_bound hcut 11
  have h13 := small_factorization_bound hcut 13
  have h17 := small_factorization_bound hcut 17
  change n.factorization 2 < 18 at h2
  change n.factorization 3 < 8 at h3
  change n.factorization 5 < 5 at h5
  change n.factorization 7 < 4 at h7
  change n.factorization 11 < 3 at h11
  change n.factorization 13 < 3 at h13
  change n.factorization 17 < 2 at h17
  have hnprod := small_factorization_reconstruction hn hprime
  by_cases he11 : 2 ≤ n.factorization 11
  · have hz (q : ℕ) (hq : q ∈ ({2, 3, 5, 7, 13, 17} : Finset ℕ)) :
        n.factorization q = 0 := by
      apply chain_forces_zero hchain (p := 11) (by simp) (by
        simpa [smallChainExponent] using he11)
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : n.factorization 11 = 2 := by omega
    right
    simp only [hz 2 (by simp), hz 3 (by simp), hz 5 (by simp), hz 7 (by simp),
      hz 13 (by simp), hz 17 (by simp), he] at hnprod
    norm_num at hnprod
    simp [extraValues, hnprod]
  by_cases he13 : 2 ≤ n.factorization 13
  · have hz (q : ℕ) (hq : q ∈ ({2, 3, 5, 7, 11, 17} : Finset ℕ)) :
        n.factorization q = 0 := by
      apply chain_forces_zero hchain (p := 13) (by simp) (by
        simpa [smallChainExponent] using he13)
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : n.factorization 13 = 2 := by omega
    right
    simp only [hz 2 (by simp), hz 3 (by simp), hz 5 (by simp), hz 7 (by simp),
      hz 11 (by simp), hz 17 (by simp), he] at hnprod
    norm_num at hnprod
    simp [extraValues, hnprod]
  by_cases he5 : 4 ≤ n.factorization 5
  · have hz (q : ℕ) (hq : q ∈ ({2, 3, 7, 13, 17} : Finset ℕ)) :
        n.factorization q = 0 := by
      apply chain_forces_zero hchain (p := 5) (by simp) (by
        simpa [smallChainExponent] using he5)
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : n.factorization 5 = 4 := by omega
    right
    simp only [hz 2 (by simp), hz 3 (by simp), hz 7 (by simp),
      hz 13 (by simp), hz 17 (by simp), he] at hnprod
    have h11' : n.factorization 11 = 0 ∨ n.factorization 11 = 1 := by omega
    rcases h11' with he | he
    all_goals
      rw [he] at hnprod
      norm_num at hnprod
      simp [extraValues, hnprod]
  by_cases he7 : 3 ≤ n.factorization 7
  · have hz (q : ℕ) (hq : q ∈ ({2, 3, 5, 11, 17} : Finset ℕ)) :
        n.factorization q = 0 := by
      apply chain_forces_zero hchain (p := 7) (by simp) (by
        simpa [smallChainExponent] using he7)
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : n.factorization 7 = 3 := by omega
    right
    simp only [hz 2 (by simp), hz 3 (by simp), hz 5 (by simp),
      hz 11 (by simp), hz 17 (by simp), he] at hnprod
    have h13' : n.factorization 13 = 0 ∨ n.factorization 13 = 1 := by omega
    rcases h13' with he | he
    all_goals
      rw [he] at hnprod
      norm_num at hnprod
      simp [extraValues, hnprod]
  · left
    let v : Fin 7 → ℕ := fun i => n.factorization (boxPrimes i)
    refine ⟨v, ?_, ?_⟩
    · simp only [mainBox, Fintype.mem_piFinset, mem_range]
      intro i
      fin_cases i <;> simp [v, boxPrimes, mainCaps] <;> omega
    · simpa [mainBoxValue, Fin.prod_univ_seven, v, boxPrimes, mul_assoc] using hnprod

private theorem residueCap_succ {q : ℕ} (hq : q.Prime) :
    residueCap q + 1 = secondExponent q := by
  by_cases h17 : 17 ≤ q
  · unfold residueCap secondExponent
    split_ifs <;> omega
  · have h16 : q ≤ 16 := by omega
    interval_cases q <;> norm_num at hq
    all_goals norm_num [residueCap, secondExponent]

private theorem residue_box_representation {n p : ℕ} (hn : 0 < n)
    (hp : p ∈ n.primeFactors) (hmax : ∀ q ∈ n.primeFactors, q ≤ p)
    (he : n.factorization p = 1) (hcut : BelowSecondCutoffs n) :
    ∃ v ∈ residueBox p, n = residueBoxValue p v := by
  let v : Fin p → ℕ := fun q => n.factorization q.val
  have hsubset : n.primeFactors.erase p ⊆ range p := by
    intro q hq
    obtain ⟨hne, hq⟩ := mem_erase.mp hq
    exact mem_range.mpr (lt_of_le_of_ne (hmax q hq) hne)
  have hprod : (∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q) =
      ∏ q ∈ range p, q ^ n.factorization q := by
    apply prod_subset hsubset
    intro q hq hnot
    have hne : q ≠ p := by
      have hlt := mem_range.mp hq
      omega
    rw [factorization_zero_of_not_mem (by
      intro hm
      exact hnot (mem_erase.mpr ⟨hne, hm⟩)), pow_zero]
  have heq := mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) hp
  rw [he, pow_one, hprod, ← Nat.prod_primeFactors_pow_factorization hn.ne',
    Finset.prod_range] at heq
  refine ⟨v, ?_, heq.symm⟩
  simp only [residueBox, Fintype.mem_piFinset, mem_range]
  intro q
  change n.factorization q.val < (if q.val.Prime then residueCap q.val else 0) + 1
  by_cases hq : q.val.Prime
  · rw [if_pos hq]
    have h := small_factorization_bound hcut q.val
    simpa only [residueCap_succ hq] using h
  · rw [if_neg hq, Nat.factorization_eq_zero_of_not_prime _ hq]
    omega

private theorem ordinary_survivor_coverage {n : ℕ} (hn : 0 < n)
    (hprime : ∀ p ∈ n.primeFactors, p < 107) (hcut : BelowSecondCutoffs n)
    (hchain : SmallChainSurvivor n) :
    (∃ v ∈ mainBox, n = mainBoxValue v) ∨ n ∈ extraValues ∨
      ∃ p ∈ largePrimes 107, ∃ v ∈ residueBox p, n = residueBoxValue p v := by
  by_cases hlarge : ∃ p ∈ n.primeFactors, 19 ≤ p
  · obtain ⟨q, hq, hq19⟩ := hlarge
    have hne : n.primeFactors.Nonempty := ⟨q, hq⟩
    let p := n.primeFactors.max' hne
    have hp : p ∈ n.primeFactors := max'_mem _ _
    have hmax : ∀ q ∈ n.primeFactors, q ≤ p := fun q hq => le_max' _ q hq
    have hp19 : 19 ≤ p := hq19.trans (hmax q hq)
    have hpexp := hcut p hp
    have hppos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    have he : n.factorization p = 1 := by
      unfold secondExponent at hpexp
      split_ifs at hpexp <;> omega
    obtain ⟨v, hv, hnv⟩ := residue_box_representation hn hp hmax he hcut
    right
    right
    refine ⟨p, mem_largePrimes.mpr ⟨⟨hp19, hprime p hp⟩,
      Nat.prime_of_mem_primeFactors hp⟩, v, hv, hnv⟩
  · have hs : ∀ p ∈ n.primeFactors, p ≤ 17 := by
      intro p hp
      have hl : p < 19 := by
        by_contra hh
        exact hlarge ⟨p, hp, by omega⟩
      have hm := prime_lt_nineteen (Nat.prime_of_mem_primeFactors hp) hl
      simp only [smallPrimes, mem_insert, mem_singleton] at hm
      omega
    exact (small_survivor_coverage hn hs hcut hchain).imp_right Or.inl

private theorem prime_factor_induction_step {n p L : ℕ} {bA bB F : ℚ}
    (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) (hL : 0 < L)
    (hA : hHat (primeFreePart n p) ≤ bA * (primeFreePart n p).divisors.card)
    (hB : hHat (n / p) ≤ bB * (n / p).divisors.card)
    (hF : (∑ d ∈ (primeFreePart n p).divisors, f p L (d % p)) /
      ((primeFreePart n p).divisors.card : ℚ) ≤ F)
    (hTest : KernelTest (n.factorization p) p L bA bB F) :
    hHat n < (n.divisors.card : ℚ) := by
  have ha := hp.factorization_pos_of_dvd hn.ne' hpn
  have hpm : ¬p ∣ primeFreePart n p := Nat.not_dvd_ordCompl hp hn.ne'
  have hnval : n = p ^ n.factorization p * primeFreePart n p :=
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have htau : (n / p).divisors.card = n.factorization p * (primeFreePart n p).divisors.card := by
    conv_lhs => rw [hnval]
    rw [prime_power_mul_div hp.pos ha]
    rw [card_divisors_prime_power_mul hp hpm]
    congr 1
    omega
  have hB' : hHat ((p ^ n.factorization p * primeFreePart n p) / p) ≤
      bB * n.factorization p * (primeFreePart n p).divisors.card := by
    rw [← hnval]
    simpa only [htau, Nat.cast_mul, mul_assoc] using hB
  have hres := kernel_criterion_residue_average hp hpm hL hA hB' hF hTest
  simpa only [← hnval] using hres

private theorem first_exponent_closes {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (ih : ∀ k < n, 0 < k → Good k) (ha : firstExponent p ≤ n.factorization p) :
    hHat n < (n.divisors.card : ℚ) := by
  obtain ⟨hpos, hlt, hmpos, hmlt⟩ := induction_inputs_lt hn hp hpn
  apply prime_factor_induction_step hn hp hpn (L := firstLength p)
    (bA := 8 / 7) (bB := 8 / 7) (F := firstResidual p)
  · unfold firstLength
    split_ifs <;> norm_num
  · exact good_uniform_bound (ih _ hmlt hmpos)
  · exact good_uniform_bound (ih _ hlt hpos)
  · exact divisor_residue_average_le hp.pos hmpos (Nat.not_dvd_ordCompl hp hn.ne')
      (first_residual_max hp).1
  · exact first_cutoff_exponent hp ha

private theorem second_exponent_closes {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (ih : ∀ k < n, 0 < k → Good k) (hno : ¬HasExceptionalInput n)
    (ha : secondExponent p ≤ n.factorization p) : hHat n < (n.divisors.card : ℚ) := by
  obtain ⟨hA, hB⟩ := induction_input_bounds hn hp hpn ih hno
  have hmpos : 0 < primeFreePart n p := Nat.ordCompl_pos p hn.ne'
  apply prime_factor_induction_step hn hp hpn (L := secondLength p)
    (bA := 1) (bB := 1) (F := secondResidual p)
  · unfold secondLength
    split_ifs <;> norm_num
  · simpa using hA
  · simpa using hB
  · exact divisor_residue_average_le hp.pos hmpos (Nat.not_dvd_ordCompl hp hn.ne')
      (second_residual_max hp).1
  · exact second_cutoff_exponent hp ha

theorem prime_below_residue_ne_signed_one {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp₅ : 5 ≤ p) (hqp : q < p) :
    (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1 := by
  constructor
  · intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqp, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < p)] at hv
    have := hq.two_le
    omega
  · intro he
    have hd : p ∣ q + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [he]
      ring
    have hle : p ≤ q + 1 := Nat.le_of_dvd (by omega) hd
    have heqp : q + 1 = p := by omega
    have hpodd := hp.eq_two_or_odd
    have hqodd := hq.eq_two_or_odd
    omega

private theorem largest_prime_induction_step {n p : ℕ} {b : ℚ} (hn : 0 < n)
    (hp : p.Prime) (hpn : p ∣ n) (hp11 : 11 ≤ p)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ p)
    (hA : hHat (primeFreePart n p) ≤ b * (primeFreePart n p).divisors.card)
    (hB : hHat (n / p) ≤ b * (n / p).divisors.card)
    (hTest : KernelTest (n.factorization p) p (2 * p) b b (3 / 4)) :
    hHat n < (n.divisors.card : ℚ) := by
  by_cases hm : primeFreePart n p = 1
  · have hnval := Nat.ordProj_mul_ordCompl_eq_self n p
    change p ^ n.factorization p * primeFreePart n p = n at hnval
    rw [hm, mul_one] at hnval
    rw [← hnval]
    have hb := hHat_prime_pow_le hp (n.factorization p)
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    push_cast
    linarith only [hb]
  · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm
    have hpm : ¬p ∣ primeFreePart n p := Nat.not_dvd_ordCompl hp hn.ne'
    have hqn : q ∣ n := hqm.trans (Nat.ordCompl_dvd n p)
    have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
    have hqp : q < p := lt_of_le_of_ne (hmax q hqmem) (by
      intro h
      subst q
      exact hpm hqm)
    have hmpos : 0 < primeFreePart n p := Nat.ordCompl_pos p hn.ne'
    have hsum := (residue_average_three_quarters hp.two_le (by omega) (by omega)).1.mpr
      ⟨q, Nat.mem_divisors.mpr ⟨hqm, hmpos.ne'⟩,
        prime_below_residue_ne_signed_one hp hq (by omega) hqp⟩
    have ht : (0 : ℚ) < (primeFreePart n p).divisors.card := by
      exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hmpos.ne'⟩
    exact prime_factor_induction_step hn hp hpn (by have := hp.pos; omega)
      hA hB ((div_le_iff₀ ht).mpr hsum.le) (by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hTest)

private theorem first_largest_prime_closes {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hmax : ∀ q ∈ n.primeFactors, q ≤ p) (hp677 : 677 ≤ p)
    (ih : ∀ k < n, 0 < k → Good k) : hHat n < (n.divisors.card : ℚ) := by
  obtain ⟨hpos, hlt, hmpos, hmlt⟩ := induction_inputs_lt hn hp hpn
  exact largest_prime_induction_step hn hp hpn (by omega) hmax
    (good_uniform_bound (ih _ hmlt hmpos)) (good_uniform_bound (ih _ hlt hpos))
    (largest_prime_test_eight_sevenths (by omega : 676 ≤ p)
      (hp.factorization_pos_of_dvd hn.ne' hpn))

private theorem second_largest_prime_closes {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hmax : ∀ q ∈ n.primeFactors, q ≤ p) (hp107 : 107 ≤ p)
    (ih : ∀ k < n, 0 < k → Good k) (hno : ¬HasExceptionalInput n) :
    hHat n < (n.divisors.card : ℚ) := by
  obtain ⟨hA, hB⟩ := induction_input_bounds hn hp hpn ih hno
  exact largest_prime_induction_step hn hp hpn (by omega) hmax
    (by simpa using hA) (by simpa using hB)
    (largest_prime_test_one (by omega : 105 ≤ p) (hp.factorization_pos_of_dvd hn.ne' hpn))

private theorem small_chain_closes {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (hq : q.Prime) (hqn : q ∣ n) (hqp : q ≠ p)
    (hps : p ∈ ({5, 7, 11, 13} : Finset ℕ))
    (ha : smallChainExponent p ≤ n.factorization p)
    (hq1 : q % p ≠ 1) (hqm1 : q % p ≠ p - 1)
    (ih : ∀ k < n, 0 < k → Good k) (hno : ¬HasExceptionalInput n) :
    hHat n < (n.divisors.card : ℚ) := by
  obtain ⟨hA, hB⟩ := induction_input_bounds hn hp hpn ih hno
  have hpm : ¬p ∣ primeFreePart n p := Nat.not_dvd_ordCompl hp hn.ne'
  have hpq : ¬p ∣ q := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
  have hqm : q ∣ primeFreePart n p := Nat.dvd_ordCompl_of_dvd_not_dvd hqn hpq
  have hsum := small_chain_average hp hq hps hqm hpm hq1 hqm1
  have hmpos : 0 < primeFreePart n p := Nat.ordCompl_pos p hn.ne'
  have ht : (0 : ℚ) < (primeFreePart n p).divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hmpos.ne'⟩
  apply prime_factor_induction_step hn hp hpn (L := smallChainLength p)
    (bA := 1) (bB := 1) (F := smallChainResidual p)
  · unfold smallChainLength
    split_ifs <;> norm_num
  · simpa using hA
  · simpa using hB
  · exact (div_le_iff₀ ht).mpr hsum
  · exact small_chain_test hps ha

private theorem outside_exceptions_of_gt {n : ℕ} (hn : 5040 < n) : n ∉ exceptions := by
  simp only [exceptions, mem_insert, mem_singleton]
  omega

private theorem finite_survivor_good (hsmall : SmallLiftsOK) (hlarge : LargeLiftsOK)
    (htree : ResidueTreeOK) (hbox : MainBoxOK) (hextra : ExtraOK)
    {n : ℕ} (hn : 0 < n) (hnE : n ∉ exceptions) (ih : ∀ k < n, 0 < k → Good k)
    (hprime : ∀ p ∈ n.primeFactors, p < 677)
    (hexp : ∀ p ∈ n.primeFactors, n.factorization p < firstExponent p)
    (hordinary : ¬HasExceptionalInput n →
      (∀ p ∈ n.primeFactors, p < 107) ∧ BelowSecondCutoffs n ∧ SmallChainSurvivor n) :
    Good n := by
  unfold LargeLiftsOK at hlarge
  by_cases he : HasExceptionalInput n
  · obtain hs | ⟨v, hv, hnv⟩ := exceptional_lift_coverage (by omega) hprime hexp he
    · exact hsmall n hs
    · have h : hHat (largeLiftValue v) < ((largeLiftValue v).divisors.card : ℚ) := hlarge v hv
      simpa only [Good, hnE, ↓reduceIte, ← hnv] using h
  · obtain ⟨hprime', hexp', hchain⟩ := hordinary he
    obtain ⟨v, hv, hnv⟩ | hs | ⟨p, hp, v, hv, hnv⟩ :=
      ordinary_survivor_coverage (by omega) hprime' hexp' hchain
    · simpa only [← hnv] using hbox v hv
    · exact hextra n hs
    · have h := htree p hp v hv
      rw [← hnv] at h
      have hpn : p ∣ n := by
        rw [hnv]
        exact dvd_mul_right _ _
      have hp' : p.Prime := (mem_largePrimes.mp hp).2
      have hB := (induction_input_bounds (by omega) hp' hpn ih he).2
      simpa only [Good, hnE, ↓reduceIte] using h hB

private theorem largest_prime_above {n q : ℕ} (hq : q ∈ n.primeFactors) :
    ∃ p ∈ n.primeFactors, q ≤ p ∧ ∀ r ∈ n.primeFactors, r ≤ p := by
  have hne : n.primeFactors.Nonempty := ⟨q, hq⟩
  exact ⟨n.primeFactors.max' hne, max'_mem _ _, le_max' _ _ hq,
    fun r hr => le_max' _ _ hr⟩

theorem good_of_finite_certificates (hbase : BaseOK) (hsmall : SmallLiftsOK)
    (hlarge : LargeLiftsOK) (htree : ResidueTreeOK) (hbox : MainBoxOK) (hextra : ExtraOK) :
    ∀ n : ℕ, 0 < n → Good n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hnE : n ∈ exceptions
    · exact hbase n hnE
    by_contra hng
    have hfail : ¬hHat n < (n.divisors.card : ℚ) := by
      simpa only [Good, hnE, ↓reduceIte] using hng
    apply hng
    apply finite_survivor_good hsmall hlarge htree hbox hextra hn hnE ih
    · intro q hq
      by_contra hqbig
      obtain ⟨p, hp, hqp, hmax⟩ := largest_prime_above hq
      exact hfail (first_largest_prime_closes hn (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp) hmax (by omega) ih)
    · intro p hp
      by_contra ha
      exact hfail (first_exponent_closes hn (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp) ih (by omega))
    · intro hno
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        by_contra hqbig
        obtain ⟨p, hp, hqp, hmax⟩ := largest_prime_above hq
        exact hfail (second_largest_prime_closes hn (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp) hmax (by omega) ih hno)
      · intro p hp
        by_contra ha
        exact hfail (second_exponent_closes hn (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp) ih hno (by omega))
      · intro p hps ha q hq
        by_contra hbad
        simp only [not_or] at hbad
        have hp : p.Prime := by
          simp only [mem_insert, mem_singleton] at hps
          rcases hps with rfl | rfl | rfl | rfl <;> norm_num
        have ha0 : 0 < smallChainExponent p := by
          unfold smallChainExponent
          split_ifs <;> norm_num
        have hpn : p ∣ n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
        exact hfail (small_chain_closes hn hp hpn (Nat.prime_of_mem_primeFactors hq)
          (Nat.dvd_of_mem_primeFactors hq) hbad.1 hps ha hbad.2.1 hbad.2.2 ih hno)

theorem erdos_nicolas_of_finite_certificates (hbase : BaseOK) (hsmall : SmallLiftsOK)
    (hlarge : LargeLiftsOK) (htree : ResidueTreeOK) (hbox : MainBoxOK) (hextra : ExtraOK) :
    ErdosNicolasClaim :=
  good_implies_claim (good_of_finite_certificates hbase hsmall hlarge htree hbox hextra)

end D5.S3.Arith.ErdosNicolas
end

-- ResidueChecker
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

def residueKernelCheck (p ell Q T M : ℕ) : Bool :=
  decide (0 < p ∧ 0 < ell ∧ 0 < Q ∧ 0 < T ∧ M < (p - 1) * Q * T ∧
    4 * (ell * p + 1) * (ell + 1) * Q ^ 2 * T ^ 2 <
      ell ^ 2 * ((p - 1) * Q * T - M) ^ 2)

private theorem residueKernelCheck_sound {p ell Q T M : ℕ}
    (h : residueKernelCheck p ell Q T M = true) :
    KernelTest 1 p (ell * p) 1 1 ((M : ℚ) / (p * Q * T)) := by
  obtain ⟨hp, he, hQ, hT, hM, hs⟩ := of_decide_eq_true h
  have hp₁ : 1 ≤ p := hp
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have heq : (0 : ℚ) < ell := by exact_mod_cast he
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hTq : (0 : ℚ) < T := by exact_mod_cast hT
  have hp0 := ne_of_gt hpq
  have he0 := ne_of_gt heq
  have hQ0 := ne_of_gt hQq
  have hT0 := ne_of_gt hTq
  let z := (p - 1) * Q * T - M
  have hz : (z : ℚ) = ((p : ℚ) - 1) * Q * T - M := by
    dsimp [z]
    rw [Nat.cast_sub hM.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp₁]
    simp
  have hzpos : (0 : ℚ) < z := by
    exact_mod_cast Nat.sub_pos_of_lt hM
  have hsq : 4 * ((ell : ℚ) * p + 1) * (ell + 1) * Q ^ 2 * T ^ 2 <
      (ell : ℚ) ^ 2 * (z : ℚ) ^ 2 := by
    exact_mod_cast hs
  have hgap : criterionGap 1 p 1 1 ((M : ℚ) / (p * Q * T)) =
      (z : ℚ) / (p * Q * T) := by
    rw [hz]
    unfold criterionGap
    push_cast
    field_simp
    <;> ring
  unfold KernelTest
  rw [hgap]
  constructor
  · exact div_pos hzpos (by positivity)
  · have hid :
        4 * (1 + 1 / ((ell : ℚ) * p)) * (1 / p + 1 / ((ell : ℚ) * p)) =
        (4 * ((ell : ℚ) * p + 1) * (ell + 1) * Q ^ 2 * T ^ 2) /
          ((ell : ℚ) ^ 2 * ((p : ℚ) * Q * T) ^ 2) := by
      field_simp
      <;> ring
    norm_num only [Nat.cast_one, one_mul, Nat.cast_mul]
    rw [hid, div_pow]
    have hden : (0 : ℚ) < (ell : ℚ) ^ 2 * ((p : ℚ) * Q * T) ^ 2 := by
      positivity
    apply (div_lt_div_iff₀ hden (by positivity :
      (0 : ℚ) < ((p : ℚ) * Q * T) ^ 2)).mpr
    nlinarith only [mul_lt_mul_of_pos_right hsq
      (by positivity : (0 : ℚ) < ((p : ℚ) * Q * T) ^ 2)]

def liftKernelCheck (a p ell D A B Q T M : ℕ) : Bool :=
  let C := A * p * Q * T + a * B * Q * T + D * M
  let S := (a + 1) * D * p * Q * T
  decide (0 < p ∧ 0 < ell ∧ 0 < D ∧ 0 < Q ∧ 0 < T ∧ C < S ∧
    4 * a * (A * ell * p + D) * (B * ell + D) * Q ^ 2 * T ^ 2 <
      ell ^ 2 * (S - C) ^ 2)

private theorem liftKernelCheck_sound {a p ell D A B Q T M : ℕ}
    (h : liftKernelCheck a p ell D A B Q T M = true) :
    KernelTest a p (ell * p) ((A : ℚ) / D) ((B : ℚ) / D)
      ((M : ℚ) / (p * Q * T)) := by
  obtain ⟨hp, he, hD, hQ, hT, hM, hs⟩ := of_decide_eq_true h
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have heq : (0 : ℚ) < ell := by exact_mod_cast he
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hTq : (0 : ℚ) < T := by exact_mod_cast hT
  have hp0 := ne_of_gt hpq
  have he0 := ne_of_gt heq
  have hD0 := ne_of_gt hDq
  have hQ0 := ne_of_gt hQq
  have hT0 := ne_of_gt hTq
  let z := (a + 1) * D * p * Q * T -
    (A * p * Q * T + a * B * Q * T + D * M)
  have hz : (z : ℚ) = ((a : ℚ) + 1) * D * p * Q * T -
      ((A : ℚ) * p * Q * T + a * B * Q * T + D * M) := by
    dsimp [z]
    rw [Nat.cast_sub hM.le]
    push_cast
    ring
  have hzpos : (0 : ℚ) < z := by
    exact_mod_cast Nat.sub_pos_of_lt hM
  have hsq :
      4 * (a : ℚ) * ((A : ℚ) * ell * p + D) * ((B : ℚ) * ell + D) *
          Q ^ 2 * T ^ 2 < (ell : ℚ) ^ 2 * (z : ℚ) ^ 2 := by
    exact_mod_cast hs
  have hgap :
      criterionGap a p ((A : ℚ) / D) ((B : ℚ) / D)
          ((M : ℚ) / (p * Q * T)) = (z : ℚ) / (D * p * Q * T) := by
    rw [hz]
    unfold criterionGap
    field_simp
    <;> ring
  unfold KernelTest
  rw [hgap]
  constructor
  · exact div_pos hzpos (by positivity)
  · have hid :
        4 * (a : ℚ) * ((A : ℚ) / D + 1 / ((ell : ℚ) * p)) *
            ((B : ℚ) / D / p + 1 / ((ell : ℚ) * p)) =
        (4 * (a : ℚ) * ((A : ℚ) * ell * p + D) * ((B : ℚ) * ell + D) *
          Q ^ 2 * T ^ 2) /
          ((ell : ℚ) ^ 2 * ((D : ℚ) * p * Q * T) ^ 2) := by
      field_simp
      <;> ring
    norm_num only [Nat.cast_mul]
    rw [hid, div_pow]
    have hden : (0 : ℚ) < (ell : ℚ) ^ 2 * ((D : ℚ) * p * Q * T) ^ 2 := by
      positivity
    apply (div_lt_div_iff₀ hden (by positivity :
      (0 : ℚ) < ((D : ℚ) * p * Q * T) ^ 2)).mpr
    nlinarith only [mul_lt_mul_of_pos_right hsq
      (by positivity : (0 : ℚ) < ((D : ℚ) * p * Q * T) ^ 2)]

def residueSum (p : ℕ) (B : ℕ → ℕ) (ds : List ℕ) (r : ℕ) : ℕ :=
  (ds.map fun d => B (r * d % p)).sum

def residueProducts (ds es : List ℕ) : List ℕ :=
  es.flatMap fun e => ds.map (e * ·)

private theorem residueSum_products (p : ℕ) (B : ℕ → ℕ) (ds es : List ℕ) (r : ℕ) :
    residueSum p B (residueProducts ds es) r =
      (es.map fun e => residueSum p B ds (r * e % p)).sum := by
  induction es with
  | nil => simp [residueSum, residueProducts]
  | cons e es ih =>
    simp only [residueSum, residueProducts, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def] at *
    rw [ih]
    congr 1
    congr 1
    apply List.map_congr_left
    intro d hd
    congr 1
    simp only [← Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

private theorem residueSum_products_le {p M : ℕ} (hp : 0 < p) (B : ℕ → ℕ)
    (ds es : List ℕ) (hM : ∀ r < p, residueSum p B ds r ≤ M) (r : ℕ) :
    residueSum p B (residueProducts ds es) r ≤ es.length * M := by
  rw [residueSum_products]
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h := hM (r * e % p) (Nat.mod_lt _ hp)
    nlinarith

def residueVectorCheck (p : ℕ) (B : ℕ → ℕ) (ds : List ℕ) (M : ℕ) : Bool :=
  (List.range p).all fun r => decide (residueSum p B ds r ≤ M)

private theorem residueVectorCheck_sound {p M : ℕ} {B : ℕ → ℕ} {ds : List ℕ}
    (h : residueVectorCheck p B ds M = true) :
    ∀ r < p, residueSum p B ds r ≤ M := by
  intro r hr
  have hh := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  exact of_decide_eq_true hh

private theorem residue_average_of_integer_bound {p L Q m M : ℕ} {B : ℕ → ℕ}
    (hp : 0 < p) (hQ : 0 < Q) (hm : 0 < m)
    (hB : ∀ d ∈ m.divisors, (p * Q : ℕ) * f p L (d % p) ≤ (B (d % p) : ℚ))
    (hM : ∑ d ∈ m.divisors, B (d % p) ≤ M) :
    (∑ d ∈ m.divisors, f p L (d % p)) / (m.divisors.card : ℚ) ≤
      (M : ℚ) / (p * Q * m.divisors.card) := by
  have ht : (0 : ℚ) < m.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  have hden : (0 : ℚ) < p * Q := by positivity
  have hs : (p * Q : ℕ) * (∑ d ∈ m.divisors, f p L (d % p)) ≤ (M : ℚ) := by
    calc
      _ = ∑ d ∈ m.divisors, (p * Q : ℕ) * f p L (d % p) := by rw [mul_sum]
      _ ≤ ∑ d ∈ m.divisors, (B (d % p) : ℚ) := sum_le_sum hB
      _ = ((∑ d ∈ m.divisors, B (d % p) : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ M := by exact_mod_cast hM
  apply (div_le_iff₀ ht).mpr
  have hbound : (∑ d ∈ m.divisors, f p L (d % p)) ≤ (M : ℚ) / (p * Q) := by
    apply (le_div_iff₀ hden).mpr
    simpa only [Nat.cast_mul, mul_comm] using hs
  calc
    _ ≤ (M : ℚ) / (p * Q) := hbound
    _ = (M : ℚ) / (p * Q * m.divisors.card) * m.divisors.card := by field_simp

theorem residue_integer_closes {p ell Q m M : ℕ} {B : ℕ → ℕ}
    (hp : p.Prime) (hpm : ¬p ∣ m)
    (hcheck : residueKernelCheck p ell Q (m.divisors.card) M = true)
    (hB : ∀ d ∈ m.divisors,
      (p * Q : ℕ) * f p (ell * p) (d % p) ≤ (B (d % p) : ℚ))
    (hM : ∑ d ∈ m.divisors, B (d % p) ≤ M)
    (hA : hHat m ≤ (m.divisors.card : ℚ)) :
    hHat (p * m) < ((p * m).divisors.card : ℚ) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro hzero
    exact hpm (hzero ▸ dvd_zero p))
  obtain ⟨_, he, hQ, _, _, _⟩ := of_decide_eq_true hcheck
  have hF := residue_average_of_integer_bound hp.pos hQ hm hB hM
  have ht : KernelTest 1 p ((ell * p : ℕ) : ℚ) 1 1
      ((M : ℚ) / (p * Q * m.divisors.card)) := by
    simpa only [Nat.cast_mul] using residueKernelCheck_sound hcheck
  have hB' : hHat ((p ^ 1 * m) / p) ≤ (1 : ℚ) * 1 * m.divisors.card := by
    simpa only [pow_one, Nat.mul_div_right _ hp.pos, one_mul] using hA
  have hh := kernel_criterion_residue_average (bA := 1) (bB := 1)
    hp hpm
    (mul_pos he hp.pos) (by simpa using hA) hB' hF ht
  simpa using hh

private theorem lift_integer_closes {a p ell D A B Q m M : ℕ} {V : ℕ → ℕ}
    (hp : p.Prime) (hm : 0 < m) (hpm : ¬p ∣ m)
    (hcheck : liftKernelCheck a p ell D A B Q (m.divisors.card) M = true)
    (hV : ∀ d ∈ m.divisors,
      (p * Q : ℕ) * f p (ell * p) (d % p) ≤ (V (d % p) : ℚ))
    (hM : ∑ d ∈ m.divisors, V (d % p) ≤ M)
    (hA : hHat m ≤ ((A : ℚ) / D) * m.divisors.card)
    (hB : hHat ((p ^ a * m) / p) ≤ ((B : ℚ) / D) * a * m.divisors.card) :
    hHat (p ^ a * m) < ((p ^ a * m).divisors.card : ℚ) := by
  obtain ⟨_, he, _, hQ, _, _, _⟩ := of_decide_eq_true hcheck
  have hF := residue_average_of_integer_bound hp.pos hQ hm hV hM
  have ht : KernelTest a p ((ell * p : ℕ) : ℚ) ((A : ℚ) / D) ((B : ℚ) / D)
      ((M : ℚ) / (p * Q * m.divisors.card)) := by
    simpa only [Nat.cast_mul] using liftKernelCheck_sound hcheck
  exact kernel_criterion_residue_average hp hpm (mul_pos he hp.pos) hA hB hF ht

private theorem residue_sum_list_finset (ds : List ℕ) (hd : ds.Nodup)
    (g : ℕ → ℕ) : (ds.map g).sum = ∑ d ∈ ds.toFinset, g d := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hh := List.nodup_cons.mp hd
    simp [List.toFinset_cons, hh.1, ih hh.2]

private theorem residue_prefix_integer_bound {p M m : ℕ} {B : ℕ → ℕ}
    (hp : 0 < p) (ds es : List ℕ)
    (hd : (residueProducts ds es).Nodup)
    (he : (residueProducts ds es).toFinset = m.divisors)
    (hcheck : residueVectorCheck p B ds M = true) :
    ∑ d ∈ m.divisors, B (d % p) ≤ es.length * M := by
  have h := residueSum_products_le hp B ds es (residueVectorCheck_sound hcheck) 1
  have heq : residueSum p B (residueProducts ds es) 1 =
      ∑ d ∈ m.divisors, B (d % p) := by
    simp only [residueSum, one_mul]
    rw [residue_sum_list_finset _ hd, he]
  rwa [heq] at h

private theorem residue_prefix_average {p L Q M m : ℕ} {B : ℕ → ℕ}
    (hp : 0 < p) (hQ : 0 < Q) (hm : 0 < m) (ds es : List ℕ)
    (hds : 0 < ds.length) (hes : 0 < es.length)
    (hd : (residueProducts ds es).Nodup)
    (he : (residueProducts ds es).toFinset = m.divisors)
    (ht : m.divisors.card = ds.length * es.length)
    (hcheck : residueVectorCheck p B ds M = true)
    (hB : ∀ d ∈ m.divisors, (p * Q : ℕ) * f p L (d % p) ≤ (B (d % p) : ℚ)) :
    (∑ d ∈ m.divisors, f p L (d % p)) / (m.divisors.card : ℚ) ≤
      (M : ℚ) / (p * Q * ds.length) := by
  have hnum := residue_prefix_integer_bound hp ds es hd he hcheck
  have h := residue_average_of_integer_bound hp hQ hm hB hnum
  apply h.trans_eq
  rw [ht]
  push_cast
  have hdsq : (ds.length : ℚ) ≠ 0 := by exact_mod_cast hds.ne'
  have hesq : (es.length : ℚ) ≠ 0 := by exact_mod_cast hes.ne'
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hQq : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  field_simp
  <;> ring

theorem residue_prefix_closes {p ell Q M m : ℕ} {B : ℕ → ℕ}
    (hp : p.Prime) (hpm : ¬p ∣ m) (ds es : List ℕ)
    (hd : (residueProducts ds es).Nodup)
    (he : (residueProducts ds es).toFinset = m.divisors)
    (hvector : residueVectorCheck p B ds M = true)
    (hkernel : residueKernelCheck p ell Q ds.length M = true)
    (hB : ∀ d ∈ m.divisors,
      (p * Q : ℕ) * f p (ell * p) (d % p) ≤ (B (d % p) : ℚ))
    (hA : hHat m ≤ (m.divisors.card : ℚ)) :
    hHat (p * m) < ((p * m).divisors.card : ℚ) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro hzero
    exact hpm (hzero ▸ dvd_zero p))
  obtain ⟨_, hell, hQ, hds, _, _⟩ := of_decide_eq_true hkernel
  have ht : m.divisors.card = ds.length * es.length := by
    rw [← he, List.toFinset_card_of_nodup hd]
    simp [residueProducts, Nat.mul_comm]
  have hcard : 0 < m.divisors.card :=
    card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  have hes : 0 < es.length := by rw [ht] at hcard; nlinarith
  have hF := residue_prefix_average hp.pos hQ hm ds es hds hes hd he ht hvector hB
  have htest : KernelTest 1 p ((ell * p : ℕ) : ℚ) 1 1
      ((M : ℚ) / (p * Q * ds.length)) := by
    simpa only [Nat.cast_mul] using residueKernelCheck_sound hkernel
  have hB' : hHat ((p ^ 1 * m) / p) ≤ (1 : ℚ) * 1 * m.divisors.card := by
    simpa only [pow_one, Nat.mul_div_right _ hp.pos, one_mul] using hA
  have hh := kernel_criterion_residue_average (bA := 1) (bB := 1)
    hp hpm
    (mul_pos hell hp.pos) (by simpa using hA) hB' hF htest
  simpa using hh

end D5.S3.Arith.ErdosNicolas
end

-- ResidueTree
section
namespace D5.S3.Arith.ErdosNicolas

def checkPrefixCover (terminals : List (List ℕ)) (pre : List ℕ) : List ℕ → Bool
  | [] => terminals.contains pre
  | cap :: caps =>
      match terminals.contains pre with
      | true => true
      | false =>
          (List.range (cap + 1)).all fun e => checkPrefixCover terminals (pre ++ [e]) caps

theorem checkPrefixCover_of_children (terminals : List (List ℕ)) (pre : List ℕ)
    (cap : ℕ) (caps : List ℕ)
    (hchildren : (List.range (cap + 1)).all
      (fun e => checkPrefixCover terminals (pre ++ [e]) caps) = true) :
    checkPrefixCover terminals pre (cap :: caps) = true := by
  cases hc : terminals.contains pre with
  | false => simpa only [checkPrefixCover, hc] using hchildren
  | true => simp only [checkPrefixCover, hc]

theorem checkPrefixCover_sound {terminals : List (List ℕ)} {pre caps : List ℕ}
    (h : checkPrefixCover terminals pre caps = true) :
    ∀ exps : List ℕ, List.Forall₂ (· ≤ ·) exps caps →
      ∃ terminal ∈ terminals, terminal.IsPrefix (pre ++ exps) := by
  induction caps generalizing pre with
  | nil =>
    intro exps hexps
    have he : exps = [] := by simpa using hexps
    subst exps
    have hp : pre ∈ terminals := List.contains_iff_mem.mp h
    exact ⟨pre, hp, ⟨[], by simp⟩⟩
  | cons cap caps ih =>
    intro exps hexps
    by_cases hp : pre ∈ terminals
    · exact ⟨pre, hp, ⟨exps, rfl⟩⟩
    · have hcontains : terminals.contains pre = false := by
        cases hc : terminals.contains pre with
        | false => rfl
        | true => exact False.elim (hp (List.contains_iff_mem.mp hc))
      simp only [checkPrefixCover, hcontains, List.all_eq_true] at h
      cases exps with
      | nil => cases hexps
      | cons e es =>
        have he : e ≤ cap := (List.forall₂_cons.mp hexps).1
        have hes := (List.forall₂_cons.mp hexps).2
        have hc := h e (List.mem_range.mpr (by omega))
        obtain ⟨terminal, ht, hprefix⟩ := ih hc es hes
        refine ⟨terminal, ht, ?_⟩
        simpa only [List.append_assoc, List.singleton_append] using hprefix

end D5.S3.Arith.ErdosNicolas
end

-- ResidueDomain
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

private theorem prime_not_dvd_factorValue {p : ℕ} (hp : p.Prime) (fs : List (ℕ × ℕ))
    (hfs : ∀ v ∈ fs, v.1.Prime ∧ p ≠ v.1) : ¬p ∣ factorValue fs := by
  induction fs with
  | nil => simpa [factorValue] using hp.not_dvd_one
  | cons v fs ih =>
    rcases v with ⟨q, a⟩
    have hq := hfs (q, a) (by simp)
    intro hd
    rcases hp.dvd_mul.mp hd with hpow | htail
    · exact hq.2 ((Nat.prime_dvd_prime_iff_eq hp hq.1).mp (hp.dvd_of_dvd_pow hpow))
    · exact ih (fun v hv => hfs v (by simp [hv])) htail

private theorem checkFactors_of_primes {fs : List (ℕ × ℕ)}
    (hn : (fs.map Prod.fst).Nodup) (hp : ∀ v ∈ fs, v.1.Prime) :
    checkFactors fs = true := by
  induction fs with
  | nil => rfl
  | cons v fs ih =>
    have hn' := List.nodup_cons.mp hn
    have hpv := hp v (by simp)
    have hfree : ¬v.1 ∣ factorValue fs := by
      apply prime_not_dvd_factorValue hpv fs
      intro w hw
      refine ⟨hp w (by simp [hw]), ?_⟩
      intro he
      exact hn'.1 (List.mem_map.mpr ⟨w, hw, he.symm⟩)
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hpv, hfree⟩, ih hn'.2 (fun w hw => hp w (by simp [hw]))⟩

def residuePrimeCoords (p : ℕ) : List (Fin p) :=
  (List.finRange p).filter fun q => q.val.Prime

def residueExponents (p : ℕ) (v : Fin p → ℕ) : List ℕ :=
  (residuePrimeCoords p).map v

def residueCaps (p : ℕ) : List ℕ :=
  (residuePrimeCoords p).map fun q => residueCap q.val

def residueFactorData (p : ℕ) (v : Fin p → ℕ) : List (ℕ × ℕ) :=
  (residuePrimeCoords p).map fun q => (q.val, v q)

private theorem residue_coord_prime {p : ℕ} {q : Fin p}
    (hq : q ∈ residuePrimeCoords p) : q.val.Prime := by
  exact of_decide_eq_true (List.mem_filter.mp hq).2

private theorem residue_coords_nodup (p : ℕ) : (residuePrimeCoords p).Nodup :=
  (List.nodup_finRange p).filter _

theorem residueExponents_bounded {p : ℕ} {v : Fin p → ℕ} (hv : v ∈ residueBox p) :
    List.Forall₂ (· ≤ ·) (residueExponents p v) (residueCaps p) := by
  have hb : ∀ q ∈ residuePrimeCoords p, v q ≤ residueCap q.val := by
    intro q hq
    have hh := (Fintype.mem_piFinset.mp hv) q
    have hp := residue_coord_prime hq
    simpa only [if_pos hp, mem_range, Nat.lt_add_one_iff] using hh
  unfold residueExponents residueCaps
  revert hb
  induction residuePrimeCoords p with
  | nil => intro _; exact List.Forall₂.nil
  | cons q qs ih =>
    intro hb
    exact List.Forall₂.cons (hb q (by simp)) (ih (fun r hr => hb r (by simp [hr])))

private theorem factorValue_map {α : Type*} (xs : List α) (p a : α → ℕ) :
    factorValue (xs.map fun x => (p x, a x)) = (xs.map fun x => p x ^ a x).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [factorValue, ih]

private theorem prod_list_finset {α : Type*} [DecidableEq α]
    (xs : List α) (hx : xs.Nodup) (g : α → ℕ) :
    (xs.map g).prod = ∏ x ∈ xs.toFinset, g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := List.nodup_cons.mp hx
    simp [List.toFinset_cons, hh.1, ih hh.2]

private theorem residueFactorData_value {p : ℕ} {v : Fin p → ℕ} (hv : v ∈ residueBox p) :
    factorValue (residueFactorData p v) = ∏ q, q.val ^ v q := by
  rw [residueFactorData, factorValue_map,
    prod_list_finset _ (residue_coords_nodup p)]
  have he : (residuePrimeCoords p).toFinset = univ.filter fun q : Fin p => q.val.Prime := by
    ext q
    simp [residuePrimeCoords]
  rw [he]
  apply prod_subset (filter_subset _ _)
  intro q hq hnot
  have hprime : ¬q.val.Prime := by simpa using hnot
  have hb := (Fintype.mem_piFinset.mp hv) q
  have hz : v q = 0 := by
    simpa only [if_neg hprime, zero_add, mem_range, Nat.lt_one_iff] using hb
  simp [hz]

theorem residueFactorData_checked (p : ℕ) (v : Fin p → ℕ) :
    checkFactors (residueFactorData p v) = true := by
  apply checkFactors_of_primes
  · simp only [residueFactorData, List.map_map, Function.comp_def]
    apply (residue_coords_nodup p).map
    exact Fin.val_injective
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    exact residue_coord_prime hq

theorem residueFactorData_primeFree {p : ℕ} (hp : p.Prime) (v : Fin p → ℕ) :
    ¬p ∣ factorValue (residueFactorData p v) := by
  apply prime_not_dvd_factorValue hp
  intro w hw
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
  exact ⟨residue_coord_prime hq, by have := q.isLt; omega⟩

private theorem residueBoxValue_factorData {p : ℕ} {v : Fin p → ℕ} (hv : v ∈ residueBox p) :
    residueBoxValue p v = p * factorValue (residueFactorData p v) := by
  rw [residueBoxValue, residueFactorData_value hv]

theorem residueBox_step_of_factorData {p : ℕ} (hp : p.Prime)
    (h : ∀ v ∈ residueBox p,
      hHat (factorValue (residueFactorData p v)) ≤
          ((factorValue (residueFactorData p v)).divisors.card : ℚ) →
      hHat (p * factorValue (residueFactorData p v)) <
          ((p * factorValue (residueFactorData p v)).divisors.card : ℚ)) :
    ∀ v ∈ residueBox p,
      hHat (residueBoxValue p v / p) ≤ ((residueBoxValue p v / p).divisors.card : ℚ) →
      hHat (residueBoxValue p v) < ((residueBoxValue p v).divisors.card : ℚ) := by
  intro v hv hinput
  rw [residueBoxValue_factorData hv, Nat.mul_div_right _ hp.pos] at hinput
  rw [residueBoxValue_factorData hv]
  exact h v hv hinput

end D5.S3.Arith.ErdosNicolas
end

-- ResidueProfile
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

private theorem w_expand {L g : ℕ} (hg : 0 < g) (hLg : g ≤ L) :
    w L g = (g : ℚ)⁻¹ - 2 / L + (g : ℚ) / (L : ℚ) ^ 2 := by
  have hL : (L : ℚ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [w, Nat.cast_sub hLg]
  field_simp
  <;> ring

private theorem f_one_period_eq_profile {p r : ℕ} (hr : 0 < r) (hrp : r < p) :
    f p p r = (r : ℚ)⁻¹ + ((p - r : ℕ) : ℚ)⁻¹ - 3 / p := by
  rw [(f_eq_two_terms hrp.le).2 (Or.inr (by omega)), w_expand hr hrp.le,
    w_expand (by omega : 0 < p - r) (by omega : p - r ≤ p)]
  rw [Nat.cast_sub hrp.le]
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  field_simp
  <;> ring

private theorem w_zero_outside {L : ℕ} {z : ℤ}
    (h : (L : ℤ) ≤ z ∨ z ≤ -(L : ℤ)) : w L z.natAbs = 0 := by
  apply w_eq_zero_iff.mpr ∘ Or.inr
  have hz : (L : ℤ) ≤ (z.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases h with h | h
    · exact h.trans (le_abs_self z)
    · have := neg_le_abs z
      omega
  exact_mod_cast hz

private theorem f_eq_six_terms {p r : ℕ} (hr : 0 < r) (hrp : r < p) :
    f p (3 * p) r =
      w (3 * p) (2 * p + r) + w (3 * p) (p + r) + w (3 * p) r +
      w (3 * p) (p - r) + w (3 * p) (2 * p - r) + w (3 * p) (3 * p - r) := by
  have hp : (0 : ℤ) < p := by omega
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hrp' : (r : ℤ) < p := by exact_mod_cast hrp
  have hsub : ({-2, -1, 0, 1, 2, 3} : Finset ℤ) ⊆
      Icc (-((3 * p : ℕ) : ℤ)) ((3 * p : ℕ) : ℤ) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mem_Icc] <;> push_cast <;> omega
  have he : f p (3 * p) r = ∑ k ∈ ({-2, -1, 0, 1, 2, 3} : Finset ℤ),
      w (3 * p) (((p : ℤ) * k - (r : ℤ)).natAbs) := by
    symm
    apply sum_subset hsub
    intro k _ hk
    apply w_zero_outside
    have hk' : k ≠ -2 ∧ k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 := by
      simpa using hk
    push_cast
    by_cases hk0 : k < 0
    · right
      have := mul_nonneg hp.le (by omega : 0 ≤ -k - 3)
      nlinarith
    · left
      have := mul_nonneg hp.le (by omega : 0 ≤ k - 4)
      nlinarith
  have habsneg (a : ℕ) :
      ((p : ℤ) * -(a : ℤ) - (r : ℤ)).natAbs = a * p + r := by
    have hz : (p : ℤ) * -(a : ℤ) - (r : ℤ) = -((a * p + r : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hz, Int.natAbs_neg, Int.natAbs_natCast]
  have habspos (a : ℕ) (ha : 1 ≤ a) :
      ((p : ℤ) * (a : ℤ) - (r : ℤ)).natAbs = a * p - r := by
    rw [show (p : ℤ) * (a : ℤ) = ((a * p : ℕ) : ℤ) by push_cast; ring]
    apply Int.natAbs_natCast_sub_natCast_of_ge
    have := Nat.mul_le_mul_right p ha
    omega
  rw [he]
  rw [sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2, 3} : Finset ℤ)),
    sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2, 3} : Finset ℤ)),
    sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
    sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
    sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)), sum_singleton]
  rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num,
    show (-1 : ℤ) = -(1 : ℕ) by norm_num,
    habsneg 2, habsneg 1]
  simp only [mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, one_mul]
  have hp1 : ((p : ℤ) * 1 - (r : ℤ)).natAbs = p - r := by
    simpa using habspos 1 (by decide)
  have hp2 : ((p : ℤ) * 2 - (r : ℤ)).natAbs = 2 * p - r := by
    simpa using habspos 2 (by decide)
  have hp3 : ((p : ℤ) * 3 - (r : ℤ)).natAbs = 3 * p - r := by
    simpa using habspos 3 (by decide)
  rw [hp1, hp2, hp3]
  ring

private theorem f_three_periods_eq_profile {p r : ℕ} (hr : 0 < r) (hrp : r < p) :
    f p (3 * p) r =
      (r : ℚ)⁻¹ + ((p - r : ℕ) : ℚ)⁻¹ + ((p + r : ℕ) : ℚ)⁻¹ +
      ((2 * p - r : ℕ) : ℚ)⁻¹ + ((2 * p + r : ℕ) : ℚ)⁻¹ +
      ((3 * p - r : ℕ) : ℚ)⁻¹ - 3 / p := by
  rw [f_eq_six_terms hr hrp]
  rw [w_expand (by omega : 0 < 2 * p + r) (by omega : 2 * p + r ≤ 3 * p),
    w_expand (by omega : 0 < p + r) (by omega : p + r ≤ 3 * p),
    w_expand hr (by omega : r ≤ 3 * p),
    w_expand (by omega : 0 < p - r) (by omega : p - r ≤ 3 * p),
    w_expand (by omega : 0 < 2 * p - r) (by omega : 2 * p - r ≤ 3 * p),
    w_expand (by omega : 0 < 3 * p - r) (by omega : 3 * p - r ≤ 3 * p)]
  rw [Nat.cast_sub hrp.le, Nat.cast_sub (by omega : r ≤ 2 * p),
    Nat.cast_sub (by omega : r ≤ 3 * p)]
  push_cast
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  field_simp
  <;> ring

def residueGaps (p ell r : ℕ) : List ℕ :=
  if ell = 1 then [r, p - r] else
  if ell = 2 then [r, p - r, p + r, 2 * p - r] else
  [r, p - r, p + r, 2 * p - r, 2 * p + r, 3 * p - r]

private theorem f_eq_residueGaps {p ell r : ℕ} (hell : ell = 1 ∨ ell = 2 ∨ ell = 3)
    (hr : 0 < r) (hrp : r < p) :
    f p (ell * p) r =
      ((residueGaps p ell r).map fun g : ℕ => (g : ℚ)⁻¹).sum - 3 / p := by
  rcases hell with rfl | rfl | rfl
  · simpa [residueGaps] using f_one_period_eq_profile hr hrp
  · rw [f_two_periods_eq_profile hrp.le, if_neg (by omega), add_zero]
    simp only [residueGaps, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold residueProfile
    rw [Nat.cast_sub hrp.le, Nat.cast_sub (by omega : r ≤ 2 * p)]
    push_cast
    ring
  · simpa [residueGaps, add_assoc] using f_three_periods_eq_profile hr hrp

private theorem residueGaps_pos {p ell r g : ℕ} (hr : 0 < r) (hrp : r < p)
    (hg : g ∈ residueGaps p ell r) : 0 < g := by
  unfold residueGaps at hg
  split_ifs at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  all_goals rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

def roundedResidueNumerator (p ell Q r : ℕ) : ℕ :=
  p * ((residueGaps p ell r).map (ceilDiv Q)).sum - 3 * Q

private theorem list_reciprocal_le (Q : ℕ) (ds : List ℕ)
    (hds : ∀ g ∈ ds, 0 < g) :
    (Q : ℚ) * (ds.map fun g : ℕ => (g : ℚ)⁻¹).sum ≤
      ((ds.map (ceilDiv Q)).sum : ℕ) := by
  induction ds with
  | nil => simp
  | cons g ds ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    have hg := reciprocal_le_ceil Q g
    have ht := ih (by intro d hd; exact hds d (by simp [hd]))
    linarith

theorem roundedResidueNumerator_sound {p ell Q r : ℕ}
    (hell : ell = 1 ∨ ell = 2 ∨ ell = 3) (hr : 0 < r) (hrp : r < p) :
    (p * Q : ℕ) * f p (ell * p) r ≤ (roundedResidueNumerator p ell Q r : ℚ) := by
  let U := ((residueGaps p ell r).map (ceilDiv Q)).sum
  let S := ((residueGaps p ell r).map fun g : ℕ => (g : ℚ)⁻¹).sum
  have hceil : (Q : ℚ) * S ≤ U :=
    list_reciprocal_le Q _ (fun g hg => residueGaps_pos hr hrp hg)
  have hp : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hnonneg : 0 ≤ f p (ell * p) r := by
    exact sum_nonneg fun k hk => w_nonneg _ _
  have heq : f p (ell * p) r = S - 3 / p := f_eq_residueGaps hell hr hrp
  have hmul : (p * Q : ℕ) * f p (ell * p) r ≤ (p : ℚ) * U - 3 * Q := by
    calc
      _ = (p : ℚ) * ((Q : ℚ) * S) - 3 * Q := by
        rw [heq]
        push_cast
        field_simp
        <;> ring
      _ ≤ (p : ℚ) * U - 3 * Q := by
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left hceil hp.le) _
  have hsub : 3 * Q ≤ p * U := by
    have hz : (0 : ℚ) ≤ (p : ℚ) * U - 3 * Q :=
      (mul_nonneg (by positivity) hnonneg).trans hmul
    exact_mod_cast (by linarith : (3 : ℚ) * Q ≤ (p : ℚ) * U)
  change (p * Q : ℕ) * f p (ell * p) r ≤ ((p * U - 3 * Q : ℕ) : ℚ)
  rw [Nat.cast_sub hsub]
  push_cast
  simpa only [Nat.cast_mul] using hmul

end D5.S3.Arith.ErdosNicolas
end

-- FactorDivisors
section
namespace D5.S3.Arith.ErdosNicolas

open scoped Pointwise

def factorDivisors : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, a) :: fs =>
      (List.range (a + 1)).flatMap fun i => (factorDivisors fs).map (p ^ i * ·)

theorem factorDivisors_length (fs : List (ℕ × ℕ)) :
    (factorDivisors fs).length = factorTau fs := by
  induction fs with
  | nil => simp [factorDivisors, factorTau]
  | cons v fs ih =>
    rcases v with ⟨p, a⟩
    simp [factorDivisors, factorTau, List.length_flatMap, List.map_const', ih]

theorem factorDivisors_toFinset {fs : List (ℕ × ℕ)} (h : checkFactors fs = true) :
    (factorDivisors fs).toFinset = (factorValue fs).divisors := by
  induction fs with
  | nil => simp [factorDivisors, factorValue]
  | cons v fs ih =>
    rcases v with ⟨p, a⟩
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    change ((List.range (a + 1)).flatMap fun i =>
      (factorDivisors fs).map (p ^ i * ·)).toFinset =
      (p ^ a * factorValue fs).divisors
    rw [Nat.divisors_mul]
    ext d
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map,
      Finset.mem_mul]
    constructor
    · rintro ⟨i, hi, e, he, rfl⟩
      refine ⟨p ^ i, (Nat.mem_divisors_prime_pow h.1.1 a).mpr ⟨i, by omega, rfl⟩,
        e, ?_, rfl⟩
      rw [← ih h.2]
      exact List.mem_toFinset.mpr he
    · rintro ⟨x, hx, e, he, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow h.1.1 a).mp hx
      refine ⟨i, by omega, e, ?_, rfl⟩
      apply List.mem_toFinset.mp
      rwa [ih h.2]

theorem factorDivisors_nodup {fs : List (ℕ × ℕ)} (h : checkFactors fs = true) :
    (factorDivisors fs).Nodup := by
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (factorDivisors fs).toFinset.card = (factorDivisors fs).length
  rw [factorDivisors_toFinset h, factorDivisors_length]
  exact (checkFactors_sound h).2

private theorem factorValue_append (fs gs : List (ℕ × ℕ)) :
    factorValue (fs ++ gs) = factorValue fs * factorValue gs := by
  induction fs with
  | nil => simp [factorValue]
  | cons v fs ih => rcases v with ⟨p, a⟩; simp [factorValue, ih, mul_assoc]

theorem factorTau_append (fs gs : List (ℕ × ℕ)) :
    factorTau (fs ++ gs) = factorTau fs * factorTau gs := by
  induction fs with
  | nil => simp [factorTau]
  | cons v fs ih => rcases v with ⟨p, a⟩; simp [factorTau, ih, mul_assoc]

theorem checkFactors_append {fs gs : List (ℕ × ℕ)}
    (h : checkFactors (fs ++ gs) = true) :
    checkFactors fs = true ∧ checkFactors gs = true := by
  induction fs with
  | nil => exact ⟨rfl, h⟩
  | cons v fs ih =>
    rcases v with ⟨p, a⟩
    simp only [List.cons_append, checkFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hf, hg⟩ := ih h.2
    refine ⟨?_, hg⟩
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨h.1.1, ?_⟩, hf⟩
    intro hd
    apply h.1.2
    rw [factorValue_append]
    exact dvd_mul_of_dvd_left hd _

theorem factorDivisors_products_sound {fs gs : List (ℕ × ℕ)}
    (h : checkFactors (fs ++ gs) = true) :
    let ds := (factorDivisors gs).flatMap fun e => (factorDivisors fs).map (e * ·)
    ds.Nodup ∧ ds.toFinset = (factorValue (fs ++ gs)).divisors ∧
      ds.length = factorTau (fs ++ gs) := by
  obtain ⟨hf, hg⟩ := checkFactors_append h
  dsimp only
  have he : ((factorDivisors gs).flatMap fun e =>
      (factorDivisors fs).map (e * ·)).toFinset = (factorValue (fs ++ gs)).divisors := by
    rw [factorValue_append, Nat.divisors_mul]
    ext d
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_mul]
    constructor
    · rintro ⟨e, he, x, hx, hd⟩
      have hx' : x ∈ (factorValue fs).divisors := by
        rw [← factorDivisors_toFinset hf]
        exact List.mem_toFinset.mpr hx
      have he' : e ∈ (factorValue gs).divisors := by
        rw [← factorDivisors_toFinset hg]
        exact List.mem_toFinset.mpr he
      exact ⟨x, hx', e, he', by simpa only [mul_comm] using hd⟩
    · rintro ⟨x, hx, e, he, hd⟩
      have hx' : x ∈ factorDivisors fs := by
        apply List.mem_toFinset.mp
        rwa [factorDivisors_toFinset hf]
      have he' : e ∈ factorDivisors gs := by
        apply List.mem_toFinset.mp
        rwa [factorDivisors_toFinset hg]
      exact ⟨e, he', x, hx', by simpa only [mul_comm] using hd⟩
  have hl : ((factorDivisors gs).flatMap fun e =>
      (factorDivisors fs).map (e * ·)).length = factorTau (fs ++ gs) := by
    simp [List.length_flatMap, List.map_const', factorDivisors_length,
      factorTau_append, mul_comm]
  refine ⟨?_, he, hl⟩
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change ((factorDivisors gs).flatMap fun e =>
    (factorDivisors fs).map (e * ·)).toFinset.card =
      ((factorDivisors gs).flatMap fun e => (factorDivisors fs).map (e * ·)).length
  rw [he, hl]
  exact (checkFactors_sound h).2

end D5.S3.Arith.ErdosNicolas
end

-- ResidueTreeChecker
section
namespace D5.S3.Arith.ErdosNicolas

open Finset

def residuePrefixFactors (p : ℕ) (pre : List ℕ) : List (ℕ × ℕ) :=
  ((residuePrimeCoords p).map Fin.val).zip pre

private theorem take_zip_append (qs pre suffix : List ℕ) :
    (qs.zip (pre ++ suffix)).take pre.length = qs.zip pre := by
  induction pre generalizing qs with
  | nil => simp
  | cons e pre ih => cases qs <;> simp [ih]

private theorem residuePrefixFactors_eq_take {p : ℕ} {v : Fin p → ℕ} {pre : List ℕ}
    (hpre : pre.IsPrefix (residueExponents p v)) :
    residuePrefixFactors p pre = (residueFactorData p v).take pre.length := by
  obtain ⟨suffix, hs⟩ := hpre
  have hzip : residueFactorData p v =
      ((residuePrimeCoords p).map Fin.val).zip (residueExponents p v) := by
    simp only [residueFactorData, residueExponents, List.zip_map']
  rw [hzip, ← hs, take_zip_append]
  rfl

private theorem sum_factor_divisors (fs : List (ℕ × ℕ)) (hf : checkFactors fs = true)
    (g : ℕ → ℕ) : (List.map g (factorDivisors fs)).sum =
      ∑ d ∈ (factorValue fs).divisors, g d := by
  have hd := factorDivisors_nodup hf
  have he := factorDivisors_toFinset hf
  rw [← he]
  clear he
  generalize factorDivisors fs = ds at *
  revert hd
  induction ds with
  | nil => intro _; simp
  | cons d ds ih =>
    intro hd
    have hh := List.nodup_cons.mp hd
    simp [List.toFinset_cons, hh.1, ih hh.2]

private theorem residue_factor_prefix_closes {p ell Q M : ℕ} {B : ℕ → ℕ}
    (hp : p.Prime) (fs gs : List (ℕ × ℕ)) (hf : checkFactors (fs ++ gs) = true)
    (hpm : ¬p ∣ factorValue (fs ++ gs))
    (hvector : residueVectorCheck p B (factorDivisors fs) M = true)
    (hkernel : residueKernelCheck p ell Q (factorDivisors fs).length M = true)
    (hB : ∀ d ∈ (factorValue (fs ++ gs)).divisors,
      (p * Q : ℕ) * f p (ell * p) (d % p) ≤ (B (d % p) : ℚ))
    (hA : hHat (factorValue (fs ++ gs)) ≤ ((factorValue (fs ++ gs)).divisors.card : ℚ)) :
    hHat (p * factorValue (fs ++ gs)) < ((p * factorValue (fs ++ gs)).divisors.card : ℚ) := by
  obtain ⟨hd, he, _⟩ := factorDivisors_products_sound hf
  exact residue_prefix_closes hp hpm _ _ hd he hvector hkernel hB hA

inductive ResidueLeafKind where
  | initialSegment
  | kernel
  | direct
  deriving DecidableEq

structure ResidueTerminal where
  exponents : List ℕ
  kind : ResidueLeafKind
  bound : ℕ

def checkResidueTerminal (p ell Q : ℕ) (B : ℕ → ℕ) (c : ResidueTerminal) : Bool :=
  let fs := residuePrefixFactors p c.exponents
  let ds := factorDivisors fs
  match c.kind with
  | .initialSegment => residueVectorCheck p B ds c.bound &&
      residueKernelCheck p ell Q ds.length c.bound
  | .kernel => decide (c.exponents.length = (residuePrimeCoords p).length) &&
      decide (residueSum p B ds 1 ≤ c.bound) &&
      residueKernelCheck p ell Q ds.length c.bound
  | .direct =>
      let full := factorDivisors ((p, 1) :: fs)
      decide (c.exponents.length = (residuePrimeCoords p).length) &&
        decide (pairUpper Q full < Q * full.length)

def checkResidueInitial (p ell Q : ℕ) (B : ℕ → ℕ) : Bool :=
  (List.range p).all fun r => decide (r = 0 ∨ roundedResidueNumerator p ell Q r ≤ B r)

def checkResidueTree (p ell Q : ℕ) (B : ℕ → ℕ) (cs : List ResidueTerminal) : Bool :=
  decide (p.Prime ∧ (ell = 1 ∨ ell = 2 ∨ ell = 3) ∧ 0 < Q) &&
    checkResidueInitial p ell Q B &&
    checkPrefixCover (cs.map ResidueTerminal.exponents) [] (residueCaps p) &&
    cs.all (checkResidueTerminal p ell Q B)

private theorem checkResidueInitial_sound {p ell Q : ℕ} {B : ℕ → ℕ}
    (hell : ell = 1 ∨ ell = 2 ∨ ell = 3)
    (h : checkResidueInitial p ell Q B = true) {r : ℕ} (hr : 0 < r) (hrp : r < p) :
    (p * Q : ℕ) * f p (ell * p) r ≤ (B r : ℚ) := by
  have hh := List.all_eq_true.mp h r (List.mem_range.mpr hrp)
  have hb : roundedResidueNumerator p ell Q r ≤ B r := by
    rcases of_decide_eq_true hh with hz | hb
    · omega
    · exact hb
  exact (roundedResidueNumerator_sound hell hr hrp).trans (by exact_mod_cast hb)

private theorem checkResidueTerminal_sound {p ell Q : ℕ} {B : ℕ → ℕ} {c : ResidueTerminal}
    (hp : p.Prime) (hQ : 0 < Q)
    (hB : ∀ r, 0 < r → r < p → (p * Q : ℕ) * f p (ell * p) r ≤ (B r : ℚ))
    (hc : checkResidueTerminal p ell Q B c = true)
    {v : Fin p → ℕ} (hv : v ∈ residueBox p)
    (hpre : c.exponents.IsPrefix (residueExponents p v))
    (hA : hHat (factorValue (residueFactorData p v)) ≤
      ((factorValue (residueFactorData p v)).divisors.card : ℚ)) :
    hHat (p * factorValue (residueFactorData p v)) <
      ((p * factorValue (residueFactorData p v)).divisors.card : ℚ) := by
  let fs := residueFactorData p v
  let pre := fs.take c.exponents.length
  let suffix := fs.drop c.exponents.length
  have hfs : checkFactors fs = true := residueFactorData_checked p v
  have hm := (checkFactors_sound hfs).1
  have hfree : ¬p ∣ factorValue fs := residueFactorData_primeFree hp v
  have hsplit : pre ++ suffix = fs := List.take_append_drop _ _
  have hpref : residuePrefixFactors p c.exponents = pre := residuePrefixFactors_eq_take hpre
  have hdivB : ∀ d ∈ (factorValue fs).divisors,
      (p * Q : ℕ) * f p (ell * p) (d % p) ≤ (B (d % p) : ℚ) := by
    intro d hd
    have hnd : ¬p ∣ d := fun hh => hfree (hh.trans (Nat.mem_divisors.mp hd).1)
    have hr : 0 < d % p := Nat.pos_of_ne_zero fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
    exact hB _ hr (Nat.mod_lt _ hp.pos)
  have hfull (hlen : c.exponents.length = (residuePrimeCoords p).length) : pre = fs := by
    apply List.take_of_length_le
    simp only [fs, residueFactorData, List.length_map]
    omega
  cases hk : c.kind with
  | «initialSegment» =>
    simp only [checkResidueTerminal, hk, hpref, Bool.and_eq_true] at hc
    have hh := residue_factor_prefix_closes hp pre suffix
      (by simpa only [hsplit] using hfs) (by simpa only [hsplit] using hfree)
      hc.1 hc.2 (by simpa only [hsplit] using hdivB) (by simpa only [hsplit] using hA)
    simpa only [hsplit] using hh
  | kernel =>
    simp only [checkResidueTerminal, hk, hpref, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hpf := hfull hc.1.1
    rw [hpf] at hc
    have hsum : ∑ d ∈ (factorValue fs).divisors, B (d % p) ≤ c.bound := by
      have hh := hc.1.2
      simp only [residueSum, one_mul] at hh
      rwa [sum_factor_divisors fs hfs (fun d => B (d % p))] at hh
    have hker : residueKernelCheck p ell Q ((factorValue fs).divisors.card) c.bound = true := by
      simpa only [factorDivisors_length, (checkFactors_sound hfs).2] using hc.2
    exact residue_integer_closes hp hfree hker hdivB hsum hA
  | direct =>
    simp only [checkResidueTerminal, hk, hpref, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hpf := hfull hc.1
    rw [hpf] at hc
    have hff : checkFactors ((p, 1) :: fs) = true := by
      simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hp, hfree⟩, hfs⟩
    have hcount : (factorValue ((p, 1) :: fs)).divisors.card =
        (factorDivisors ((p, 1) :: fs)).length := by
      rw [(checkFactors_sound hff).2, factorDivisors_length]
    have hh := hHat_lt_of_pairUpper hQ (factorDivisors_nodup hff)
      (factorDivisors_toFinset hff) hcount hc.2
    simpa only [factorValue, pow_one] using hh

theorem checkResidueTree_sound {p ell Q : ℕ} {B : ℕ → ℕ} {cs : List ResidueTerminal}
    (h : checkResidueTree p ell Q B cs = true) :
    ∀ v ∈ residueBox p,
      hHat (residueBoxValue p v / p) ≤ ((residueBoxValue p v / p).divisors.card : ℚ) →
      hHat (residueBoxValue p v) < ((residueBoxValue p v).divisors.card : ℚ) := by
  simp only [checkResidueTree, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, hell, hQ⟩, hinit⟩, hcover⟩, hterminals⟩ := h
  apply residueBox_step_of_factorData hp
  intro v hv hA
  obtain ⟨pre, hpre, hprefix⟩ := checkPrefixCover_sound hcover
    (residueExponents p v) (residueExponents_bounded hv)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hpre
  apply checkResidueTerminal_sound hp hQ
    (fun r hr hrp => checkResidueInitial_sound hell hinit hr hrp)
    (List.all_eq_true.mp hterminals c hc) hv ?_ hA
  simpa only [List.nil_append] using hprefix

end D5.S3.Arith.ErdosNicolas
end

/- Each grid cell bounds the sum for a different integer. Vary the
exponent e of a new prime p along one axis. In the double sum for p^e m,
the pairs where both divisors contain p contribute the previous cell
divided by p. The remaining pairs have at least one exponent zero. In
that border, moving from e to e+1 adds just two sums on the smaller grid.
The recurrence holds even with different multipliers on the two divisors.
Using the positive part of the gap and the rational inverse of zero makes
the orientation test automatic. -/

namespace D5.S3.Arith.ErdosNicolas.Grid
open Finset

def entry (x y : ℕ) : ℚ := ((y - x : ℕ) : ℚ)⁻¹

def addDivs (ps : List (ℕ × ℕ)) (f : ℕ → ℚ) : ℚ :=
  ((factorDivisors ps).map f).sum

theorem expand (p e : ℕ) (ps : List (ℕ × ℕ)) (f : ℕ → ℚ) :
    addDivs ((p,e)::ps) f =
    ∑ i ∈ range (e+1), addDivs ps (fun t => f (p^i * t)) := by
  have aux (L : List ℕ) :
      (((L.flatMap fun i => (factorDivisors ps).map (p^i * ·)).map f).sum) =
      (L.map fun i => addDivs ps (fun t => f (p^i * t))).sum := by
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
        List.sum_cons, List.map_map, Function.comp_def]
      rfl
  change (((factorDivisors ((p,e)::ps)).map f).sum) = _
  rw [factorDivisors, aux, ← List.sum_toFinset _ List.nodup_range]
  rw [show (List.range (e+1)).toFinset = range (e+1) by ext i; simp]

theorem addDivs_eq {ps : List (ℕ × ℕ)} (hf : checkFactors ps = true) (f : ℕ → ℚ) :
    addDivs ps f = ∑ d ∈ (factorValue ps).divisors, f d := by
  rw [addDivs, ← factorDivisors_toFinset hf]
  exact (List.sum_toFinset f (factorDivisors_nodup hf)).symm

theorem addDivs_comm (ps : List (ℕ × ℕ)) (I : Finset ℕ) (f : ℕ → ℕ → ℚ) :
    addDivs ps (fun d => ∑ i ∈ I, f d i) =
    ∑ i ∈ I, addDivs ps (fun d => f d i) := by
  unfold addDivs
  induction factorDivisors ps with
  | nil => simp
  | cons d ds ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem addDivs_div (ps : List (ℕ × ℕ)) (f : ℕ → ℚ) (c : ℚ) :
    addDivs ps (fun d => f d / c) = addDivs ps f / c := by
  unfold addDivs
  induction factorDivisors ps with
  | nil => simp
  | cons d ds ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

def mass (ps : List (ℕ × ℕ)) (x y : ℕ) : ℚ :=
  addDivs ps (fun a => addDivs ps (fun b => entry (x*a) (y*b)))

theorem mass_eq {ps : List (ℕ × ℕ)} (hf : checkFactors ps = true) :
    mass ps 1 1 = hHat (factorValue ps) := by
  unfold mass hHat pairSum
  simp only [addDivs_eq hf, one_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold entry
  split
  · rfl
  · rename_i h
    rw [Nat.sub_eq_zero_of_le (not_lt.mp h)]
    simp

theorem mass_scale (ps : List (ℕ × ℕ)) (x y p : ℕ) :
    mass ps (x*p) (y*p) = mass ps x y / p := by
  have h (a b : ℕ) : entry (x*p*a) (y*p*b) = entry (x*a) (y*b) / p := by
    unfold entry
    rw [mul_right_comm x p a, mul_right_comm y p b, ← Nat.sub_mul,
      Nat.cast_mul, mul_inv_rev, div_eq_mul_inv, mul_comm]
  simp only [mass, h, addDivs_div]

theorem mass_cons (ps : List (ℕ × ℕ)) (x y p e : ℕ) :
    mass ((p,e)::ps) x y =
    ∑ i ∈ range (e+1), ∑ j ∈ range (e+1), mass ps (x*p^i) (y*p^j) := by
  simp only [mass, expand, addDivs_comm, mul_assoc]
  rw [sum_comm]

def border (ps : List (ℕ × ℕ)) (x y p e : ℕ) : ℚ :=
  mass ps x y + (∑ i ∈ range e, mass ps (x*p^(i+1)) y) +
    ∑ i ∈ range e, mass ps x (y*p^(i+1))

theorem border_succ (ps : List (ℕ × ℕ)) (x y p e : ℕ) :
    border ps x y p (e+1) = border ps x y p e + mass ps (x*p^(e+1)) y +
      mass ps x (y*p^(e+1)) := by
  unfold border
  rw [sum_range_succ, sum_range_succ (fun i => mass ps x (y * p ^ (i + 1)))]
  ring

theorem mass_zero (ps : List (ℕ × ℕ)) (x y p : ℕ) :
    mass ((p,0)::ps) x y = mass ps x y := by simp [mass_cons]

theorem mass_next (ps : List (ℕ × ℕ)) (x y p e : ℕ) :
    mass ((p,e+1)::ps) x y =
      border ps x y p (e+1) + mass ((p,e)::ps) x y / p := by
  rw [mass_cons, mass_cons, sum_range_succ']
  simp only [sum_range_succ' (fun j => mass ps _ (y * p ^ j)) (e+1),
    pow_zero, mul_one, Finset.sum_add_distrib]
  have h (i j : ℕ) : mass ps (x * p^(i+1)) (y * p^(j+1)) =
      mass ps (x*p^i) (y*p^j) / p := by
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc, mass_scale]
  simp only [h, border, Finset.sum_div]
  ring

end D5.S3.Arith.ErdosNicolas.Grid

namespace D5.S3.Arith.ErdosNicolas.Grid

def scale : ℕ := 100000000

def rowPlus : List ℕ → List ℕ → List ℕ → List ℕ
  | a :: u, b :: v, c :: w => (a + b + c) :: rowPlus u v w
  | _, _, _ => []

def rowScale (p : ℕ) : List ℕ → List ℕ → List ℕ
  | a :: u, b :: v => (a + (b + (p - 1)) / p) :: rowScale p u v
  | _, _ => []

def grow (p : ℕ) (f : ℕ → ℕ → List ℕ) (x y : ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, _ => []
  | n+1, s, a, b =>
    let a' := rowPlus a (f (x*s) y) (f x (y*s))
    let b' := rowScale p a' b
    b' ++ grow p f x y n (s*p) a' b'

def sums : List (ℕ × ℕ) → ℕ → ℕ → List ℕ
  | [], x, y => [(scale + ((y - x) - 1)) / (y - x)]
  | (p,n) :: ps, x, y =>
    let a := sums ps x y
    a ++ grow p (sums ps) x y n p a a

def targets : List (ℕ × ℕ) → ℕ → ℕ → List ℕ
  | [], n, t => [if n ≤ 5040 ∧ n ∈ exceptions then scale * t * 2 else scale * t]
  | (p,e) :: ps, n, t =>
    (List.range (e + 1)).flatMap fun j => targets ps (n*p^j) (t*(j+1))

def check : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.blt a b && check as bs
  | _, _ => false

def accepted (ps : List (ℕ × ℕ)) : Bool := check (sums ps 1 1) (targets ps 1 1)

inductive Inside : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → Prop
  | nil : Inside [] [] 0
  | cons {p cap j ps vs i} (hj : j ≤ cap) (h : Inside ps vs i) :
      Inside ((p,cap)::ps) ((p,j)::vs) (j * factorTau ps + i)

theorem Inside.lt {ps vs i} (h : Inside ps vs i) : i < factorTau ps := by
  induction h with
  | nil => exact Nat.zero_lt_one
  | @cons p cap j ps vs i hj h ih =>
    rw [factorTau]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ hj))
    rw [Nat.succ_mul]
    omega

theorem Inside.dvd {ps vs i} (h : Inside ps vs i) :
    factorValue vs ∣ factorValue ps := by
  induction h with
  | nil => exact dvd_refl _
  | cons hj h ih =>
    simp only [factorValue]
    exact mul_dvd_mul (pow_dvd_pow _ hj) ih

theorem Inside.checked {ps vs i} (h : Inside ps vs i) (hf : checkFactors ps = true) :
    checkFactors vs = true := by
  induction h with
  | nil => rfl
  | cons hj h ih =>
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
    exact ⟨⟨hf.1.1,fun h' => hf.1.2 (dvd_trans h' h.dvd)⟩,ih hf.2⟩

theorem rounded (b d : ℕ) : (b : ℚ) / d ≤ (((b + (d - 1)) / d : ℕ) : ℚ) := by
  by_cases h : d = 0
  · simp [h]
  have hd : 0 < d := by omega
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have he := Nat.mod_add_div (b + (d - 1)) d
  have hm := Nat.mod_lt (b + (d - 1)) hd
  have hh : b ≤ (b + (d - 1)) / d * d := by rw [mul_comm]; omega
  exact_mod_cast hh

def Upper (u : List ℕ) (i : ℕ) (q : ℚ) : Prop :=
  ∃ a, u[i]? = some a ∧ scale * q ≤ (a : ℚ)

theorem plusAt {i a b c : ℕ} {u v w : List ℕ} (ha : u[i]? = some a) (hb : v[i]? = some b)
    (hc : w[i]? = some c) : (rowPlus u v w)[i]? = some (a+b+c) := by
  induction i generalizing u v w with
  | zero => cases u <;> cases v <;> cases w <;> simp_all [rowPlus]
  | succ i ih =>
    cases u <;> cases v <;> cases w <;> simp only [List.getElem?_nil, List.getElem?_cons_succ,
      rowPlus, reduceCtorEq] at *
    all_goals first | contradiction | exact ih ha hb hc

theorem scaleAt {i a b : ℕ} {u v : List ℕ} (p : ℕ) (ha : u[i]? = some a)
    (hb : v[i]? = some b) :
    (rowScale p u v)[i]? = some (a + (b+(p-1))/p) := by
  induction i generalizing u v with
  | zero => cases u <;> cases v <;> simp_all [rowScale]
  | succ i ih =>
    cases u <;> cases v <;> simp only [List.getElem?_nil, List.getElem?_cons_succ,
      rowScale, reduceCtorEq] at *
    all_goals first | contradiction | exact ih ha hb

theorem Upper.plus {i a b c u v w} (ha : Upper u i a) (hb : Upper v i b)
    (hc : Upper w i c) : Upper (rowPlus u v w) i (a+b+c) := by
  obtain ⟨m,hm,am⟩ := ha
  obtain ⟨n,hn,bn⟩ := hb
  obtain ⟨r,hr,cr⟩ := hc
  refine ⟨_,plusAt hm hn hr,?_⟩
  push_cast
  simp only [mul_add]
  exact add_le_add (add_le_add am bn) cr

theorem Upper.combine {i a b u v} (p : ℕ) (ha : Upper u i a) (hb : Upper v i b) :
    Upper (rowScale p u v) i (a+b/p) := by
  obtain ⟨m,hm,am⟩ := ha
  obtain ⟨n,hn,bn⟩ := hb
  refine ⟨_,scaleAt p hm hn,?_⟩
  rw [Nat.cast_add, mul_add, ← mul_div_assoc]
  exact add_le_add am ((div_le_div_of_nonneg_right bn (Nat.cast_nonneg p)).trans (rounded n p))

theorem Upper.left {i a u} (v : List ℕ) (h : Upper u i a) : Upper (u ++ v) i a := by
  obtain ⟨m,hm,am⟩ := h
  exact ⟨m, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm).choose).trans hm, am⟩

theorem Upper.right {i a v} (u : List ℕ) (h : Upper v i a) :
    Upper (u ++ v) (u.length+i) a := by
  unfold Upper at *
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact h

theorem lenPlus (u v w : List ℕ) (h : v.length = u.length) (h' : w.length = u.length) :
    (rowPlus u v w).length = u.length := by
  induction u generalizing v w with
  | nil => simp [rowPlus]
  | cons x xs ih =>
    cases v <;> cases w <;> simp_all [rowPlus]

theorem lenScale (p : ℕ) (u v : List ℕ) (h : v.length = u.length) :
    (rowScale p u v).length = u.length := by
  induction u generalizing v with
  | nil => simp [rowScale]
  | cons x xs ih => cases v <;> simp_all [rowScale]

theorem lenGrow {p l : ℕ} {f : ℕ → ℕ → List ℕ} (hf : ∀ u v, (f u v).length = l)
    (x y k s : ℕ) (a b : List ℕ) (ha : a.length = l) (hb : b.length = l) :
    (grow p f x y k s a b).length = k*l := by
  induction k generalizing s a b with
  | zero => simp [grow]
  | succ k ih =>
    have ht : (rowPlus a (f (x*s) y) (f x (y*s))).length = l :=
      (lenPlus _ _ _ (by rw [hf,ha]) (by rw [hf,ha])).trans ha
    have hu := (lenScale p _ b (hb.trans ht.symm)).trans ht
    rw [grow, List.length_append, ih _ _ _ ht hu, hu, Nat.succ_mul, Nat.add_comm]

theorem sums_length (ps : List (ℕ × ℕ)) (x y : ℕ) : (sums ps x y).length = factorTau ps := by
  induction ps generalizing x y with
  | nil => rfl
  | cons v ps ih =>
    obtain ⟨p,k⟩ := v
    rw [sums,List.length_append,lenGrow ih _ _ _ _ _ _ (ih _ _) (ih _ _),ih,
      factorTau,Nat.succ_mul,Nat.add_comm]

end D5.S3.Arith.ErdosNicolas.Grid

namespace D5.S3.Arith.ErdosNicolas.Grid

theorem sweep {ps vs i} (h : Inside ps vs i) (f : ∀ x y, Upper (sums ps x y) i (mass vs x y))
    (x y p k e : ℕ) (a b : List ℕ) (ha : a.length = factorTau ps) (hb : b.length = factorTau ps)
    (ua : Upper a i (border vs x y p e)) (ub : Upper b i (mass ((p,e)::vs) x y))
    (d : ℕ) (hd : d ≤ k) :
    Upper (b ++ grow p (sums ps) x y k (p^(e+1)) a b)
      (d * factorTau ps + i) (mass ((p,e+d)::vs) x y) := by
  induction k generalizing e a b d with
  | zero =>
    obtain rfl : d = 0 := by omega
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    exact ub.left _
  | succ k ih =>
    cases d with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      exact ub.left _
    | succ d =>
      let a' := rowPlus a (sums ps (x*p^(e+1)) y) (sums ps x (y*p^(e+1)))
      let b' := rowScale p a' b
      have ha' : a'.length = factorTau ps :=
        (lenPlus _ _ _ ((sums_length _ _ _).trans ha.symm)
          ((sums_length _ _ _).trans ha.symm)).trans ha
      have hb' : b'.length = factorTau ps :=
        (lenScale p a' b (hb.trans ha'.symm)).trans ha'
      have ua' : Upper a' i (border vs x y p (e+1)) := by
        rw [border_succ]
        exact ua.plus (f _ _) (f _ _)
      have ub' : Upper b' i (mass ((p,e+1)::vs) x y) := by
        rw [mass_next]
        exact ua'.combine p ub
      have hh := (ih (e+1) a' b' ha' hb' ua' ub' d (by omega)).right b
      rw [hb, pow_succ p (e+1)] at hh
      rw [grow, Nat.succ_mul, show e+d.succ=e+1+d by omega,
        show d*factorTau ps + factorTau ps + i = factorTau ps + (d*factorTau ps+i) by omega]
      exact hh

theorem sums_upper {ps vs i} (h : Inside ps vs i) (x y : ℕ) :
    Upper (sums ps x y) i (mass vs x y) := by
  induction h generalizing x y with
  | nil =>
    refine ⟨(scale + ((y - x) - 1)) / (y - x), rfl, ?_⟩
    simp only [mass, addDivs, factorDivisors, List.map_singleton, List.sum_singleton, mul_one,
      entry, ← div_eq_mul_inv]
    exact rounded _ _
  | @cons p k j ps vs i hj h ih =>
    have ua : Upper (sums ps x y) i (border vs x y p 0) := by
      simpa only [border, Finset.range_zero, Finset.sum_empty, add_zero] using ih x y
    have ub : Upper (sums ps x y) i (mass ((p,0)::vs) x y) := by
      rw [mass_zero]
      exact ih x y
    rw [sums]
    simpa only [Nat.zero_add, pow_one] using
      (sweep h ih x y p k 0 _ _ (sums_length _ _ _) (sums_length _ _ _) ua ub j hj)

theorem range_flat_length {f : ℕ → List ℕ} {l : ℕ} (hf : ∀ i, (f i).length = l) (k : ℕ) :
    ((List.range k).flatMap f).length = k*l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, hf,
      Nat.succ_mul]

theorem range_flat_get {f : ℕ → List ℕ} {l : ℕ} (hf : ∀ i, (f i).length = l) (k j i : ℕ)
    (hj : j ≤ k) (hi : i < l) :
    ((List.range (k+1)).flatMap f)[j*l+i]? = (f j)[i]? := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases eq_or_lt_of_le hj with rfl|h
    · rw [List.getElem?_append_right, range_flat_length hf, Nat.add_sub_cancel_left]
      rw [range_flat_length hf]; omega
    · rw [List.getElem?_append_left, ih (by omega)]
      rw [range_flat_length hf]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ h)
      rw [Nat.succ_mul]
      omega

theorem targets_length (ps : List (ℕ × ℕ)) (n t : ℕ) :
    (targets ps n t).length = factorTau ps := by
  induction ps generalizing n t with
  | nil => rfl
  | cons v ps ih =>
    obtain ⟨p,e⟩ := v
    rw [targets, factorTau]
    exact range_flat_length (fun _ => ih _ _) _

theorem targets_get {ps vs i} (h : Inside ps vs i) (n t : ℕ)
    (hne : n * factorValue vs ∉ exceptions) :
    (targets ps n t)[i]? = some (scale * (t * factorTau vs)) := by
  induction h generalizing n t with
  | nil =>
    simp only [factorValue, mul_one] at hne
    simp [targets, hne, factorTau]
  | @cons p k j ps vs i hj h ih =>
    rw [targets, range_flat_get (fun _ => targets_length _ _ _) _ _ _ hj h.lt, ih]
    · simp only [factorTau, mul_assoc]
    · simpa only [factorValue, mul_assoc] using hne

theorem check_lt {u v : List ℕ} {i a b : ℕ} (h : check u v = true)
    (hu : u[i]? = some a) (hv : v[i]? = some b) : a < b := by
  induction i generalizing u v with
  | zero =>
    cases u <;> cases v <;> simp_all [check]
  | succ i ih =>
    cases u <;> cases v <;> simp only [check, Bool.and_eq_true, List.getElem?_nil,
      List.getElem?_cons_succ, reduceCtorEq] at *
    all_goals first | contradiction | exact ih h.2 hu hv

theorem strict {ps vs i} (ha : accepted ps = true) (hf : checkFactors ps = true)
    (h : Inside ps vs i) (hne : factorValue vs ∉ exceptions) :
    hHat (factorValue vs) < ((factorValue vs).divisors.card : ℚ) := by
  have hv := h.checked hf
  rw [← mass_eq hv, (checkFactors_sound hv).2]
  obtain ⟨a,hia,ha'⟩ := sums_upper h 1 1
  have hl := check_lt ha hia (targets_get h 1 1 (by simpa only [one_mul] using hne))
  rw [Nat.one_mul] at hl
  have hl' : (a : ℚ) < (scale : ℚ) * factorTau vs := by exact_mod_cast hl
  exact lt_of_mul_lt_mul_left (ha'.trans_lt hl') (Nat.cast_nonneg _)

end D5.S3.Arith.ErdosNicolas.Grid

namespace D5.S3.Arith.ErdosNicolas.Grid

theorem factors_of_mem {ps : List (ℕ × ℕ)} {n : ℕ} (hn : n ∈ factorDivisors ps) :
    ∃ vs i, Inside ps vs i ∧ factorValue vs = n := by
  induction ps generalizing n with
  | nil =>
    simp only [factorDivisors,List.mem_singleton] at hn
    exact ⟨_,_,Inside.nil,hn.symm⟩
  | cons v ps ih =>
    obtain ⟨p,a⟩ := v
    rw [factorDivisors] at hn
    obtain ⟨j,hj,hn⟩ := List.mem_flatMap.mp hn
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn
    obtain ⟨vs,i,h,rfl⟩ := ih hm
    exact ⟨_,_,Inside.cons (Nat.le_of_lt_succ (List.mem_range.mp hj)) h,rfl⟩

def tested (ps : List (ℕ × ℕ)) : Bool := checkFactors ps && accepted ps

theorem strict_of_dvd {ps : List (ℕ × ℕ)} {n : ℕ} (ha : tested ps = true)
    (hd : n ∣ factorValue ps) (hne : n ∉ exceptions) :
    hHat n < (n.divisors.card : ℚ) := by
  simp only [tested, Bool.and_eq_true] at ha
  obtain ⟨hf,hc⟩ := ha
  have hn : n ∈ (factorValue ps).divisors :=
    Nat.mem_divisors.mpr ⟨hd,(checkFactors_sound hf).1.ne'⟩
  rw [← factorDivisors_toFinset hf, List.mem_toFinset] at hn
  obtain ⟨vs,i,h,rfl⟩ := factors_of_mem hn
  exact strict hc hf h hne

theorem good_of_dvd (hb : BaseOK) {ps : List (ℕ × ℕ)} {n : ℕ}
    (ha : tested ps = true) (hd : n ∣ factorValue ps) : Good n := by
  by_cases h : n ∈ exceptions
  · exact hb _ h
  rw [Good, if_neg h]
  exact strict_of_dvd ha hd h

end D5.S3.Arith.ErdosNicolas.Grid

namespace D5.S3.Arith.ErdosNicolas.Data.Base
open D5.S3.Arith.ErdosNicolas
open Grid

def witness : List NumberCertificate :=
  [⟨12,[(2,2),(3,1)],[1,2,3,4,6,12]⟩,
   ⟨24,[(2,3),(3,1)],[1,2,3,4,6,8,12,24]⟩,
   ⟨60,[(2,2),(3,1),(5,1)],[1,2,3,4,5,6,10,12,15,20,30,60]⟩,
   ⟨120,[(2,3),(3,1),(5,1)],[1,2,3,4,5,6,8,10,12,15,20,24,30,40,60,120]⟩,
   ⟨180,[(2,2),(3,2),(5,1)],[1,2,3,4,5,6,9,10,12,15,18,20,30,36,45,60,90,180]⟩,
   ⟨240,[(2,4),(3,1),(5,1)],[1,2,3,4,5,6,8,10,12,15,16,20,24,30,40,48,60,80,120,240]⟩,
   ⟨360,[(2,3),(3,2),(5,1)],[1,2,3,4,5,6,8,9,10,12,15,18,20,24,30,36,40,45,60,72,90,120,180,360]⟩,
   ⟨420,[(2,2),(3,1),(5,1),(7,1)],[1,2,3,4,5,6,7,10,12,14,15,20,21,28,30,35,42,60,70,84,105,140,210,420]⟩,
   ⟨720,[(2,4),(3,2),(5,1)],[1,2,3,4,5,6,8,9,10,12,15,16,18,20,24,30,36,40,45,48,60,72,80,90,120,144,180,240,360,720]⟩,
   ⟨840,[(2,3),(3,1),(5,1),(7,1)],[1,2,3,4,5,6,7,8,10,12,14,15,20,21,24,28,30,35,40,42,56,60,70,84,105,120,140,168,210,280,420,840]⟩,
   ⟨1260,[(2,2),(3,2),(5,1),(7,1)],[1,2,3,4,5,6,7,9,10,12,14,15,18,20,21,28,30,35,36,42,45,60,63,70,84,90,105,126,140,180,210,252,315,420,630,1260]⟩,
   ⟨1680,[(2,4),(3,1),(5,1),(7,1)],[1,2,3,4,5,6,7,8,10,12,14,15,16,20,21,24,28,30,35,40,42,48,56,60,70,80,84,105,112,120,140,168,210,240,280,336,420,560,840,1680]⟩,
   ⟨2520,[(2,3),(3,2),(5,1),(7,1)],[1,2,3,4,5,6,7,8,9,10,12,14,15,18,20,21,24,28,30,35,36,40,42,45,56,60,63,70,72,84,90,105,120,126,140,168,180,210,252,280,315,360,420,504,630,840,1260,2520]⟩,
   ⟨5040,[(2,4),(3,2),(5,1),(7,1)],[1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,21,24,28,30,35,36,40,42,45,48,56,60,63,70,72,80,84,90,105,112,120,126,140,144,168,180,210,240,252,280,315,336,360,420,504,560,630,720,840,1008,1260,1680,2520,5040]⟩]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem witnesses : witness.all (checkGood 4294967296) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem covered : ∀ n ∈ exceptions, n ∈ certifiedValues witness := by decide +kernel

theorem base_ok : BaseOK := fun n hn => good_of_mem_certifiedValues witnesses (covered n hn)

end D5.S3.Arith.ErdosNicolas.Data.Base

namespace D5.S3.Arith.ErdosNicolas.Data.Extra
open D5.S3.Arith.ErdosNicolas
open Grid

def witness : List NumberCertificate :=
  [⟨625,[(5,4)],[1,5,25,125,625]⟩,
   ⟨6875,[(5,4),(11,1)],[1,5,11,25,55,125,275,625,1375,6875]⟩,
   ⟨343,[(7,3)],[1,7,49,343]⟩,
   ⟨4459,[(7,3),(13,1)],[1,7,13,49,91,343,637,4459]⟩,
   ⟨121,[(11,2)],[1,11,121]⟩,
   ⟨169,[(13,2)],[1,13,169]⟩]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem witnesses : witness.all (checkGood 4294967296) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem covered : ∀ n ∈ extraValues, n ∈ certifiedValues witness := by decide +kernel

theorem extra_ok : ExtraOK := fun n hn => good_of_mem_certifiedValues witnesses (covered n hn)

end D5.S3.Arith.ErdosNicolas.Data.Extra

namespace D5.S3.Arith.ErdosNicolas.Data.SmallLifts
open D5.S3.Arith.ErdosNicolas
open Grid

def boxes : List (List (ℕ × ℕ)) :=
  [[(2,5),(3,2),(5,1),(7,1)],
   [(3,3),(2,4),(5,1),(7,1)],
   [(5,5),(2,4),(3,2),(7,1)],
   [(7,3),(2,4),(3,2),(5,1)],
   [(11,2),(2,4),(3,2),(5,1),(7,1)],
   [(13,2),(2,4),(3,2),(5,1),(7,1)],
   [(17,2),(2,4),(3,2),(5,1),(7,1)]]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem boxes_tested : boxes.all tested = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem contained : ∀ n ∈ smallLifts, ∃ ps ∈ boxes, n ∣ factorValue ps := by decide +kernel

theorem small_ok (hb : BaseOK) : SmallLiftsOK := by
  intro n hn
  obtain ⟨ps,hps,hd⟩ := contained n hn
  exact good_of_dvd hb (List.all_eq_true.mp boxes_tested ps hps) hd

end D5.S3.Arith.ErdosNicolas.Data.SmallLifts

namespace D5.S3.Arith.ErdosNicolas.Data.LargeLifts
open D5.S3.Arith.ErdosNicolas
open Grid

def tower (p : ℕ) : List (ℕ × ℕ) :=
  (p, if p < 29 then 2 else 1) :: [(2,4),(3,2),(5,1),(7,1)]

def approve (p : ℕ) : Bool := tested (tower p)

def batch0 : List ℕ := [19,23,29,31,37,41,43,47,53,59]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem tested_batch0 : batch0.all approve = true := by decide +kernel

def batch1 : List ℕ := [61,67,71,73,79,83,89,97,101,103]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem tested_batch1 : batch1.all approve = true := by decide +kernel

def batch2 : List ℕ := [107,109,113,127,131,137,139,149,151,157]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem tested_batch2 : batch2.all approve = true := by decide +kernel

def batch3 : List ℕ := [163,167,173,179,181,191,193,197,199,211]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem tested_batch3 : batch3.all approve = true := by decide +kernel

def batch4 : List ℕ := [223,227,229,233,239,241,251,257,263,269]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem tested_batch4 : batch4.all approve = true := by decide +kernel

def batch5 : List ℕ := [271,277,281,283,293,307,311,313,317,331]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem tested_batch5 : batch5.all approve = true := by decide +kernel

def batch6 : List ℕ := [337,347,349,353,359,367,373,379,383,389]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem tested_batch6 : batch6.all approve = true := by decide +kernel

def batch7 : List ℕ := [397,401,409,419,421,431,433,439,443,449]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem tested_batch7 : batch7.all approve = true := by decide +kernel

def batch8 : List ℕ := [457,461,463,467,479,487,491,499,503,509]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem tested_batch8 : batch8.all approve = true := by decide +kernel

def batch9 : List ℕ := [521,523,541,547,557,563,569,571,577,587]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem tested_batch9 : batch9.all approve = true := by decide +kernel

def batch10 : List ℕ := [593,599,601,607,613,617,619,631,641,643]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem tested_batch10 : batch10.all approve = true := by decide +kernel

def batch11 : List ℕ := [647,653,659,661,673]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem tested_batch11 : batch11.all approve = true := by decide +kernel

def batches : List ℕ := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11

theorem all_towers : batches.all approve = true := by
  simp only [batches, List.all_append,
    tested_batch0, tested_batch1, tested_batch2, tested_batch3, tested_batch4, tested_batch5, tested_batch6, tested_batch7, tested_batch8, tested_batch9, tested_batch10, tested_batch11, Bool.and_self]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem prime_coverage : ∀ p ∈ largePrimes 674, p ∈ batches := by decide +kernel

theorem divides_exception {e : ℕ} (he : e ∈ exceptions) : e ∣ 5040 := by
  have cover : ∀ n ∈ exceptions, n ∣ 5040 := by decide +kernel
  exact cover e he

theorem large_bound {e p a : ℕ} (he : e ∈ exceptions) (hp : p ∈ largePrimes 674)
    (ha : a ∈ largeLiftExponents p) :
    hHat (p^a*e) < ((p^a*e).divisors.card : ℚ) := by
  have ht : tested (tower p) = true :=
    List.all_eq_true.mp all_towers p (prime_coverage p hp)
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
  apply strict_of_dvd ht
  · change p^a*e ∣ p^(if p < 29 then 2 else 1)*5040
    exact mul_dvd_mul (pow_dvd_pow _ ha₂) (divides_exception he)
  · intro hn
    have hpd : p ∣ 5040 := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) e)
      (divides_exception hn)
    have hmem : p ∈ Nat.primeFactors 5040 :=
      Nat.mem_primeFactors.mpr ⟨(mem_largePrimes.mp hp).2,hpd,by decide⟩
    have h : ∀ q ∈ Nat.primeFactors 5040, q < 19 := by decide +kernel
    exact Nat.not_lt_of_le (mem_largePrimes.mp hp).1.1 (h p hmem)

theorem large_ok : LargeLiftsOK := by
  rintro ⟨e,p,a⟩ ⟨he,hp,ha⟩
  exact large_bound he hp ha

end D5.S3.Arith.ErdosNicolas.Data.LargeLifts

/- Tail grids for a power of two on either side. Each natural number packs
24 successive upper bounds in base 10^12, least significant first.
Lean checks each decoded row against the recurrence before its use. -/

namespace D5.S3.Arith.ErdosNicolas.Grid

def unpack : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,n => n % 1000000000000 :: unpack k (n/1000000000000)

def tailCaps : List (ℕ × ℕ) := [(3,7),(5,3),(7,2),(11,1),(13,1),(17,1)]

def equalRows : List ℕ → List ℕ → Bool
  | [],[] => true
  | a::aa,b::bb => Nat.beq a b && equalRows aa bb
  | _,_ => false

theorem equalRows_eq {a b} (h : equalRows a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [equalRows]
  | cons x xs ih =>
    cases b <;> simp_all [equalRows]
    exact ih h.2

def vector0 : List ℕ := List.flatMap (unpack 24)
  [283870401000173296311000121295257000067577245000117369420000055702764000045286649000021130954000249476101000151607230000101728419000055926181000099203914000045250309000035637376000016666667000130239888000070564367000034610720000010000000000041008847000008333334000006250000000000000000,
  667652230000424957707000353632817000229637268000336914422000198184263000175489135000117625546000557750286000353489952000288139617000185097592000281547998000165807257000147839827000101512607000254258689000154429302000105046777000057791247000106889291000050985578000043494400000025000000,
  848544698000530420704000464906306000292455284000438036467000257534593000236121553000153025793000706886573000438683849000379146526000234352560000365703225000214016104000198338069000129373970000325021971000195185943000147057762000079402774000148778076000072645183000068090896000034166667,
  938008956000572616706000520530633000312743254000491499107000277994635000272396848000163475366000781974642000473094054000425037552000249626570000410156879000229904864000228381215000136829777000352933710000212045495000160196920000085554819000161288669000078800026000074837094000036806453,
  818301957000483108484000441986804000237350410000431213202000222135799000255336769000123482433000629866424000392286336000331627530000203122612000320983843000185745004000178650089000109365081000310701025000192953271000139891836000083503789000142699616000077588845000070417369000050000000,
  1981490347001230003812001156844989000692677226001100527779000648023658000648274156000367969529001613673198001025744505000937181838000589807137000896777572000560304426000520101304000328064237000808853498000497032878000439083610000254701469000440586474000264362059000246784709000150476192,
  2662556251001673632652001549526234000948571665001403207966000841313976000830360907000481104475002184197090001401654694001258528365000804042749001152060935000722495900000672457917000420309003001044311232000625176636000566805621000325996434000562891724000334741644000317051095000182023793,
  2915654212001822995719001692123448001022747071001527418444000903524364000910677622000515946755002379882544001511629366001371195716000860203134001251305970000769112946000735292588000443897751001120033465000667873978000604244062000345339775000598525046000353940004000336384733000190495637,
  1358833471000811773518000743391817000444205935000748033605000396556941000427144525000233853858001079563994000674647919000582050178000387011664000581345187000337351818000314994993000206163171000510678226000334523329000260344715000172661825000234639630000139997624000118199682000079166667,
  3120310463001970043198001800304764001130265716001789684545001083502777001016039703000610084058002556344900001642569730001463305547000955250411001459140131000921373380000806623182000522348966001240203396000783784834000706719348000434059757000670317216000418021320000380790766000234574317,
  4136300468002611823185002367880008001498137736002274133250001375794943001289217448000778595469003402372371002182254671001921292357001261398967001863129746001164112347001027500617000658037947001602496743000970250214000892875827000541269021000868860271000522403782000482869230000286233205,
  4520833385002843411632002573270566001609336657002472305118001482289937001403413117000831087527003704588705002357810665002083538109001346854688002024109431001247557774001115930758000694318384001736460477001047005705000954110792000573934798000940873341000563185402000514437591000300130300,
  1686312752000971650025000951214351000541698636000906288412000483333099000515268817000286061718001353093020000808668524000755331134000469621745000710885047000409530493000384553618000248356721000616662426000402964609000324286101000213164813000289597722000172371135000148417859000092735043,
  3816441648002350048118002204362789001348123084002167207341001298787701001213849818000733078700003137637106001957780865001796535281001133271555001769497490001097398996000963269241000619001913001471609034000933956311000841642853000517346749000791182849000492621839000451046796000272514134,
  5083096891003163409308002926904783001832490885002812386921001702973697001592982258000985746905004199778839002647929776002389340347001544503890002313775900001439596085001278404676000832333796001960975987001212485233001112871903000694713155001080234337000665511342000619729244000382237344,
  5556132114003453263384003183980534001978672379003063088344001844994051001738145774001060573104004574014683002870930647002594008809001658936153002519380649001553941299001393536803000888391502002135419979001317919952001197736732000745290395001179765629000726589835000668066244000409265016,
  1873327108001084497019001070560622000612205904000989176783000532985173000556815555000309814943001506395309000901849599000852252988000527453907000776947224000448853076000415635888000265377841000663576525000432445752000351596775000229570378000313650842000186074106000161449290000098507835,
  4215215823002575599270002449249773001479723186002381043231001411048585001331378620000787452421003471709991002144165595002000384723001239657249001948332078001187674460001059499759000659192525001611134311001006445910000928573568000554535280000875299162000529285932000505016340000288224055,
  5599770740003464025864003245533942002013162289003101376992001862657473001760015691001073368355004633920262002898783413002656660849001694377939002557428002001571245771001418252933000902810875002158824325001322725266001239048210000759278760001205615163000729325107000703778992000419499824,
  6188643803003790690526003595116511002184116280003380088852002022988394001922232069001159801737005113963745003152743222002947501813001830066356002787013462001701636592001548324318000969314283002408495931001442722067001387090864000819333491001320002186000800673391000761837463000453626519,
  1954975899001129345174001118430763000639140964001027971995000552910241000574079020000319288728001573868227000938276180000890881647000549012726000808428592000464275331000428434526000272006357000689651522000444843855000364032617000235958151000327739646000191553223000166697324000100845323,
  4448253660002725802530002606116225001585851075002529398159001509704941001430828616000858849569003613954995002218704538002082229598001280846005002024567455001223303486001097116130000674943777001674539499001036133597000963961623000569242725000913009463000543825279000525368825000294459106,
  5902152076003662743126003449256116002154115709003294585431001993102621001890877624001168641713004824777515003005160380002769148376001756865099002662499895001625194730001474083820000931029681002250035865001371085263001292810395000787089431001260425878000754976569000735544311000433511280,
  6541655621004010747706003837142371002339047272003590656102002165857214002063592984001262779040005348382880003275368009003093276208001902838419002905092402001764631250001611512314001002687134002528493751001498577305001464410491000852158107001381753069000831185624000798102875000470973510,
  1989652319001148247238001137957061000649586712001044985753000561570695000581718442000322936998001599809907000952207809000905351794000556903442000820465362000470115548000433396929000274530955000699791503000449659896000368865071000238389007000333127667000193677744000168740633000101761849,
  4550199493002791644824002666389590001624435786002587227362001546522047001468159608000883890398003679364266002255831413002114338423001296417942002054547748001237082537001111926900000680956641001706970531001054658065000977725673000574878602000927326228000549398613000532873580000296867858,
  6034499178003749089492003528283986002205784326003370392282002042018410001940308000001202409187004912377288003056499682002813829407001780571869002704395445001646131407001496152150000941662951002295132563001398207820001313806467000797579123001281517903000764762592000747437732000438698308,
  6696612264004107756559003931397281002397104730003674658329002220556224002118107137001300291587005454633018003335136477003151079551001931406818002953326565001789952850001637364057001016028077002584641544001529221295001493972376000864766806001405809958000842996599000811870620000477476272,
  2003411700001155364219001145308957000653435291001051541345000564823941000584635720000324313902001610135649000957389987000910736826000559763842000825076769000472289888000435275622000275477175000704005360000451483898000370692095000239299311000335138075000194484699000169518946000102113104,
  4589993967002815724132002688609930001638326867002609467106001559724459001481488408000892628601003704504245002269487180002126347113001302170605002065896648001242233489001117419176000683212847001719411982001061378431000982864405000576998275000932656564000551494640000535609990000297780647,
  6088416573003782784905003558233504002224955701003401133987002061009839001958256982001214331721004947918287003077119065002831106571001789688319002721577682001655073302001504458812000945602030002312422267001408125913001321656682000801455857001289397561000768401722000751776851000440598099,
  6762094803004146327729003969257816002418971265003711193934002242263814002139964504001313696227005500049003003359683417003175368487001942597930002975440481001801017793001649024048001021037330002608151908001540788185001506705357000869558737001416735838000847572976000818530206000479875686]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct0 : sums tailCaps 1 1 = vector0 := by
  apply equalRows_eq
  decide +kernel

def vector1 : List ℕ := List.flatMap (unpack 24)
  [184864803000075271211000113433976000045595055000109058094000043271271000080068645000024984803000142094113000056263376000088195297000035849930000083918226000033051670000062983554000020000000000034916012000022592390000019577976000011111112000017261780000009090910000006666667000000000000,
  711632807000360456000000500256313000236817600000398249173000158489922000279732044000075196106000618736660000323176188000440988898000216211165000342192931000138387566000239322947000065125543000281734625000220757179000193796509000151583766000117865414000081727165000058784655000033333334,
  918320613000496657973000654334942000338262281000487812816000204001631000340387386000101428034000804271199000448562327000582139750000311558333000420602806000179048161000292795393000088788543000381171878000303962631000271016576000218121016000144723420000101246290000074048241000044347828,
  978657527000536669930000696605228000366793320000516983217000221182282000360456542000112500714000852074463000479610010000616308753000334143064000442177287000190687942000307031599000095465746000406557327000323994116000289881377000233359093000153505111000107097381000079107799000047363736,
  729546143000483034194000496209991000358412690000500997645000342908625000378914525000272955593000633666696000426822226000433365886000320959841000438624746000305466953000333032909000246215540000288515833000212283123000182527379000147131533000191635012000136801940000125902970000100000000,
  1975991286001177543365001311365378000858946008001198744929000734160545000866386476000533054404001722846913001043536600001153977372000769985606001046229819000644855373000757930986000472593976000724622977000538297499000474293004000376285499000394819612000272531777000231041338000172136754,
  2668935607001456828012001739229044001061969309001641685310000863976593001127121512000618284848002244135007001289406898001545904252000954746911001353915507000754633917000997494887000547389715001023250763000676058252000715417158000482989325000567783886000315933904000368301775000198994230,
  3003881385001557251863001975259483001120886614001769526649000913465645001202594197000646640135002525383583001370783906001762169174001002651578001443793150000792370042001060483596000567843479001215584233000716267709000877307126000510188967000616294473000330900865000404307257000206558171,
  1121220542000787098884000781115374000594510373000684780219000479019527000510737769000377557735000869435221000595432732000588159895000442228951000594634836000421779547000448080262000339586597000407802671000297655752000258112049000209087019000270218090000195626466000181436708000147619049,
  2928763990001866674498001840138348001260190285001724812157001124667763001138124362000728362094002412057533001517298187001497622453001015317433001489776130000972070477000994104288000643948090000981058293000708538686000621209806000482038456000541208998000366639732000321282390000237873000,
  3924690172002300463332002425362935001547961444002377784766001352649985001507548156000865815559003162196851001891004033002026381459001270612304001953768221001164946153001333150880000765006944001398754192000899418747000946074745000624015134000796713888000439075846000519982371000285782161,
  4392468436002450590646002746882123001632709254002562631765001430138357001612933472000908523701003552544816002010890710002317754440001337404235002086511247001225605557001422002602000797285929001660881859000955298446001163349895000660867886000867076024000462558457000571686139000299039881,
  1467709391001076927352000933312736000719189601000898458200000661093135000573171157000426556242001149804248000830167814000691533283000525206673000792084908000592600261000502670297000383508780000597197450000463942075000311082125000254441468000408556902000319828867000204402068000167492065,
  3827195838002487964719002358205182001584002020002130503306001447995213001276690077000823161105003176078014002045271688001923993539001276073411001851453297001263726945001112943357000725497459001392063719001060190303000824648942000655470754000749012539000541025325000368214396000271219315,
  5147457548003146489540003064365265001933430293003001973546001838688617001696065576000983612253004198887957002615023429002559481514001585725670002496487439001597756306001496071604000866192065001889384112001302752445001205159039000833086845001043706814000631850576000590709829000327781141,
  5717303801003357110470003435804789002038956624003241911331001955849933001817165510001034214409004676368273002786597385002895146222001670060460002675022668001692677034001598407718000905055068002190126837001376249139001451427137000881738376001127350047000662548583000650390605000344701973,
  1611491028001184997151001000701641000767344504000984471325000728357056000600712237000446294808001267473018000918362653000740819983000558644544000870331784000655377715000526952560000401265692000676083894000525112910000338712180000272747918000462381409000364506192000215597860000175382227,
  4201731034002733503863002581795599001717832171002310286014001581247955001352562148000873262986003488920267002252808071002105376113001384141096002004329113001381910380001173616764000767874749001557153069001188395598000910771555000719311732000830548844000605248438000390218467000285510332,
  5680305243003504537985003363769602002114392821003279236351002045399521001808159130001057458952004645394201002920667263002806743673001735149736002730094262001779746499001587597996000929215849002094881677001455776446001319612913000914007278001145036806000707061217000625186218000348613569,
  6305034670003745480099003761578167002233745447003550563965002180963853001939414370001114507291005170272084003118037756003165374420001831240915002935475151001890425465001698469337000973572077002418174576001537192184001578255397000967891689001240125871000741350108000688594723000367496755,
  1700183350001231469800001055896251000789208031001044755519000755920006000635606515000454621402001338489251000953765148000783148798000572634448000922514834000679646118000556735690000408154419000704988619000547128099000349533054000279792657000481917114000380337996000220271826000178427219,
  4505559398002835017924002703694002001773204273002415435202001634995622001413419423000893591666003757183310002334809025002203454855001426240809002093147827001428101600001224088594000784481134001721748542001236362600000944975606000743162042000863251019000629341512000400708970000291283556,
  6070685854003648756425003516928215002188229498003421907122002125891457001884370401001086952239004989040391003038940555002931140606001792724609002849751993001848910027001651053053000953696968002296242633001513623957001364889608000944515565001185944288000735791691000640884992000357220788,
  6723092613003902528982003926141976002313664950003705915789002268748692002020289088001146809616005538008120003246969777003299386717001893745022003065870779001965774084001765822004001000416302002632675293001598568432001628334398001000498180001285527072000771601792000705839997000376892091,
  1735473240001248889355001076275361000797477482001068173720000766086602000648224825000457900469001367058318000967110015000798866033000578026983000942707638000688465833000567404988000410767329000716454739000555210329000353930672000282444877000489279031000385916200000222127414000179579768,
  4617872916002873509745002749018751001794251177002456899932001655464249001436243004000901847643003855084739002365338836002239440560001441881146002127545526001445102705001242530575000790789764001779985219001253944665000958026636000751862721000875868611000638120256000404955529000293539560,
  6218935968003705775667003575233994002217319285003479255387002157856837001913331717001098975803005118258476003085357358002978021191001815123115002897328620001875873246001674611420000963186317002370413619001536948879001382666793000956268745001203069036000747652456000647133741000360613030,
  6885059327003966106660003990428901002345588030003770544259002304786206002052366896001160206556005678563748003299022162003350705369001918482005003119124013001996319726001791433071001011066225002713299954001624531723001648394005001013360413001305597553000785113709000713039003000380795219,
  1749507582001256143344001083962409000800633867001076880651000769891109000652924992000459155595001378013680000972562274000804564946000580056912000949895429000691636013000571189538000411743158000720718413000558127324000355618584000283429227000491954560000387874683000222843541000180009718,
  4660195832002889160896002766383019001802167982002472598443001663211218001444888602000905000928003891250104002377595858002252976382001447676900002140173052001451354248001249278415000793145661001800792881001260423428000963174116000755005671000880552821000641286727000406608472000294401564,
  6275178141003728395181003598047526002228273531003501018248002169792003001924389541001103564253005166459276003103506881002996173364001823461751002914982372001885737910001683367855000966750742002397539869001545637824001390060342000960577983001209618239000751997419000649612959000361915253,
  6947228806003991772152004016034921002358035880003795464625002318613046002064983605001165677154005731596368003319701415003370966939001928018131003139217587002007786840001801272812001015342480002742974479001634246512001656764694001018130415001313280002000790099223000715924898000382332024]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct1 : sums tailCaps 2 1 = vector1 := by
  apply equalRows_eq
  decide +kernel

def vector2 : List ℕ := List.flatMap (unpack 24)
  [460168867000367548526000243283567000190859619000309041007000262692666000143103878000126148668000421305122000335787600000227594072000179162708000283853571000241748021000136742050000121978023000202172765000145103018000148471750000113852815000137625624000111692308000108912657000100000000,
  745457916000569753341000412456166000317903649000498156823000401729122000259246500000218033310000655022442000506782120000367016862000290152102000440331538000362767343000233759908000204965764000286878799000202837672000204636072000155544377000189830009000151533682000146499888000131111112,
  1122803632000877468671000597495093000464785933000808402980000665729759000413376656000343180221000882019848000683734567000426318200000322162857000623584868000510957827000275600261000226507790000450414347000332686961000237293576000168855289000327387537000264556547000170437402000139374152,
  1227414612000952614837000647827126000501202770000885821871000723637996000448404437000369718113000950321730000730538735000449144752000334222249000671417103000544588478000287200926000231743874000493416903000361738195000247315613000172410376000360143959000288046340000176102856000141428367,
  1192541366000850334987000668878874000432479845000543698220000432431862000255439229000206034529001059829115000752302232000607743100000389969964000485692120000391414985000236861488000197024442000433834934000234301243000336363295000180423556000219891353000176108069000170609254000153333334,
  2178717092001580106735001226846662000837674244001071572970000825515959000613823956000485205098001929106588001410859766001099091544000759406734000947322226000749249440000554885475000458126851000921809081000608830078000620304742000392600099000470924616000378844952000365245221000316548807,
  2922585867002171091980001601039979001124134748001596922483001259842746000890335045000704320168002438027265001802602774001282797009000875398826001286409042001017885595000669940126000530552045001265353894000883124194000721994348000454003041000709546358000574392710000431237153000354711794,
  3134975886002323574252001709159772001202313534001733087374001359260279000955930344000753237002002587544068001906848094001344982885000914096176001375783653001079553767000699806616000547536836001353730166000944523393000749383586000468706159000768129054000615913016000446846511000363418238,
  1969740065001138361596001145362049000588610298000947591901000568097734000461525879000274904032001662901847001006841333001042508182000528034019000766165223000512768943000429969098000258653515000705174381000325252372000544604108000231516554000395291330000230226369000301731030000176993465,
  3538426632002268250956002096135902001268708804001835778490001216915163001088297296000760580293003040845488002035039382001892741812001153550027001540155294001109708614000996700132000714640830001524363466000956703987001068188290000627885407000875104675000613624766000688433276000494236100,
  4529855591003022967941002621551268001652479845002512701630001752851380001461009167001045102342003749475738002559508520002196117591001343050830001998628247001459176708001186344530000835712590001982952051001317057178001235298430000734706418001185957395000865700324000799923806000567025954,
  4962713599003358867305002908417685001883862565002823095375002002792745001672874053001224037420004086111983002820431088002411138831001512754821002235973509001649495466001341542312000964118886002105497858001401716895001281686963000761621498001265153838000921277733000827284712000583341255,
  2314812026001279249746001365542370000674082385001142616109000646240005000579255515000324236390001917051181001108596837001221451127000583123017000893082458000562153318000519571397000283745787000831498309000364004414000638071486000253100090000477561480000252879412000364533539000186766968,
  4158848793002590919239002498292255001477230213002198579840001407640176001326595602000897017697003524263157002295184748002227212697001316434776001804746340001257604406001189617029000816651809001784666170001091164409001254428727000716203161001046840986000701551135000822857292000558141915,
  5285347891003433551905003108197551001915746527002954087499001997421189001749515484001217083782004343512995002892025912002599024423001549510453002326364025001651071762001419221344000966002989002302955331001493885104001457976060000848264963001395504700000982344213000959679958000650902275,
  5816926667003843026091003469569272002206613291003339182804002305381753002020220450001445119535004763495365003215503900002877405920001770037314002626954510001890926795001624664068001136601582002443207325001590214990001514719850000882042478001485348106001045301513000993647244000671902754,
  2470656292001356236021001458914537000715764834001227105575000685157010000631823519000349021144002026149193001158649566001291533498000606581269000945482370000583532569000554890340000293553152000884140019000385068654000671935076000261690588000507600012000261817972000386851346000190645921,
  4459276564002757131725002673449186001571717629002363630184001494359264001428225992000954944952003752164526002420444331002364638267001384602101001923132586001318992973001265823367000854274753001903516882001155488958001328643945000752722804001117355275000736598348000872722997000580949749,
  5651250789003641012363003320411545002033414433003156207425002107950204001872366476001289198934004624603140003050883522002766027305001636017814002474647122001731744452001512276210001014840222002448470338001576255088001547777055000895455455001482229011001028897256001019716471000681298526,
  6229267554004084455344003714845623002350001625003574709175002441239672002168754614001538121853005083865782003403643523003072592072001878951703002803695454001993652382001739779758001203795846002601745530001682230284001612840621000935674409001580453322001098341698001059791934000707346406,
  2533166316001387656150001493952080000731219279001258864385000699657314000650845105000358027809002071689610001180263536001318058679000615474956000965838813000591729742000567738391000297296089000907823057000395480254000685079428000265008255000519240039000265246787000394734256000192145092,
  4587713517002830646680002742634224001608632049002432940178001532823267001466389618000976645645003849280415002475206999002418254022001410871620001971971935001345185164001293683361000867967286001952427840001182106403001356688905000766008561001143872008000749386048000890446344000589048856,
  5814151342003735789069003409282328002081900930003246271614002159065836001922306704001317758262004750004046003122969735002835863077001671626531002540421756001768071701001549833653001033958865002511636976001611435236001584488909000913502905001517641446001046785492001043025002000692210318,
  6434020332004213576453003836915196002426742706003698338376002520888669002246539475001591138764005246775111003507159534003173046654001941187080002900031022002056310176001803418508001246114857002689141806001738593607001670064179000972059200001636196600001134381254001101035598000734561679,
  2558087840001400089432001508015235000737227848001270945544000705251998000657901573000361272208002089294956001188453434001328304852000618786423000973340949000594805500000572360513000298700893000916390212000399281864000689789370000266264364000523446726000266538122000397507998000192713450,
  4643548740002863002064002773546106001625382743002460287614001547815711001480849017000984473228003890927020002499011826002441773337001422923986001991150699001355322803001304047254000872910159001971152169001191978656001367030181000770799960001153769327000754007451000896708280000591913464,
  5888441905003778654188003451183790002104152845003283418978002179467502001942751799001328622180004804725606003154129281002867298322001687731250002567312021001782143614001564862041001040928541002537009211001624617944001599075509000920096948001531859617001053323772001052197270000696104271,
  6530211584004274389808003893116048002460730406003748020969002551616754002277192029001610723807005317343723003551278093003217363951001968221156002938148695002079739936001827874014001261227992002724666530001760441926001693232626000986152396001657645882001147140264001116509019000743984049,
  2567650002001404612496001513343661000739408879001275472453000707293616000660429239000362433771002096147043001191437864001332206056000620004791000976205665000595943925000574012678000299221463000919542975000400657427000691466177000266733014000524954630000267017885000398481089000192925771,
  4670838367002874874235002785645873001631461720002476091133001553321993001486560659000987275896003912020010002507548616002450487249001427218527002003237470001358976213001307772828000874683474001982769830001195533602001370739335000772517213001161676885000755666570000898912391000592923237,
  5924874581003795273938003468114751002112808257003304636453002187501835001951259566001332932985004832258808003165725229002879120052001693608773002583407950001787328154001570368669001043447592002552188252001629545569001604336272000922482676001542209662001055688910001055438103000697487475,
  6575570546004297832850003915618670002473793480003774385344002563488261002289464452001618115693005351503777003567864031003234087397001978108439002958762578002088313343001836747813001266534733002744074771001768721212001701743696000991290485001670881136001151750347001121983153000747239840]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct2 : sums tailCaps 1 2 = vector2 := by
  apply equalRows_eq
  decide +kernel

def vector3 : List ℕ := List.flatMap (unpack 24)
  [166711363000113730281000114189166000082353239000084243182000057815586000052751691000040317462000123153599000081244962000081553584000054060034000070025355000049745277000044954895000033333334000042694141000028225256000024064110000014285715000020509561000011111112000007692308000000000000,
  609927423000385872725000303989617000243507808000263295079000210354547000199966189000172257337000532414489000329665718000253191200000201027885000235259802000192451624000182714467000157511523000330298487000194301713000150953121000128194553000145322581000122664988000116347691000100000000,
  757361402000465278107000365619004000286009667000322359814000250415371000244418788000204934911000662819001000399622239000306827894000238638330000287619425000229033256000223402635000188374135000401961194000237006537000184397537000156540131000177802469000150415496000143358316000124761905,
  804817331000492601938000389623953000301427176000342983343000263593992000258400058000213757558000701458067000420789681000325456113000250139959000305212432000240429606000235990700000196636907000423448806000249632650000195519609000164418334000188812787000158287173000151437037000130540733,
  502618149000347205730000253496313000151202173000304466204000221167305000114584693000063881310000420548035000287307758000196015526000104417037000271637890000200941381000097022683000050326799000228639620000154553651000074912540000022495896000160713650000117671959000032384071000000000000,
  1548857041000959411961000854414080000542802306000899481893000613646863000590527915000374140815001356419540000836877913000724812455000454329203000799954869000557944638000521723799000332801727000695487808000433067136000282498105000195620369000379852113000304445613000196303195000142424244,
  1922029613001163222490001058924970000662161359001105661058000736038921000741475353000460754896001683063837001014517566000903006610000558089478000980819585000666509200000656016851000410666645000852859373000523269507000367372910000251319618000466453214000363624442000260369043000186359058,
  2053988486001241917375001127942442000703713834001181951255000784396338000784882059000486343519001793302931001078563984000959493046000590968599001046195740000708000200000693963296000433227293000900154303000549173185000394260765000267064120000492718958000380191072000278362175000197402449,
  720028899000501685424000361564727000222560387000444762096000326651563000173853593000104859420000600703655000416100329000282694079000158445550000388360252000290947530000143240471000080543346000332717870000226768678000121675379000048103437000235535393000175615660000062462271000020000000,
  2219268873001408423937001302468941000841746730001237454754000831313126000795787456000494530144001943689869001235184999001120264467000718827465001085876747000745755876000693211195000432011203001023319405000672317066000495982574000354934020000505515294000399225221000254678767000183004683,
  2760115573001717262093001619056799001029975316001527537939001003930099001000106861000608953485002415439861001503039604001395400649000881011394001336375217000895012750000870563986000530596851001259876702000813538012000634224457000444049666000624953299000478560629000336357664000235070761,
  2949516902001831903345001721818586001092209532001635077205001071642079001060184213000643888462002573851965001597128105001480432295000931217605001427749132000952586902000921995796000560543231001329877320000853216852000675916714000468774302000661635347000501430737000360139715000249429869,
  836925898000573170379000424478491000255592865000517573473000370495192000212192314000124270044000697542497000475348491000334012062000183965056000449206782000328292521000174911692000096125015000381488379000260247194000144849508000061723665000267476288000199900688000077311700000031014494,
  2560291499001619618366001518191214000977939501001426701365000940218841000911292218000561755083002240525544001421039140001309150291000839530430001248363503000840219906000792561739000490523923001189750401000788176702000597850573000432084436000586336905000454553720000297623621000216797963,
  3198034923001990370617001894210244001203815943001768610262001145228998001144671339000693464124002787800576001735408103001632221673001031301632001538445293001012757456000994066868000602965360001466547306000955473459000760933681000537572133000725251934000545552603000389831400000274907223,
  3430092483002132795011002024812360001284334319001903317746001230827284001222852005000740353168002979178787001852389739001738890117001097259270001650576591001085416899001059532452000643684512001555549886001009036075000816182896000572897914000774250514000577977876000422816010000296950139,
  923438316000612474849000465854363000275134258000562623748000394239386000238763098000134635538000773895662000508601886000369660484000199883581000488603616000348917616000198385513000104867549000431251831000280057152000165729576000070495950000291901224000212937905000091401749000035984694,
  2757279292001724747260001626302803001041332505001527693244000997147339000971658175000592096107002412479310001511594999001403483472000895184087001334980397000888530301000845369554000516928469001290963512000840864109000651110179000465354605000633200227000481360313000325291645000231509555,
  3577223666002249789798002029659603001283292501002018487385001332900426001218601227000730934630003129952427001971432120001748751717001099656876001766323355001185798071001058181054000634986652001703387725001127571464000825653647000577199256000888571020000677144036000423026424000292112381,
  3858577148002431808709002174527030001373311611002191906235001451020344001306127148000784075820003365474032002125049963001866696844001173737907001913662623001289049947001131008183000681192992001824512863001208626600000886672065000616611175000964178786000733212793000459672568000316822283,
  967894643000636252234000485819820000285958633000583630643000406423359000251860293000141312397000809219788000526150067000384862815000207003726000504919867000357603658000208041129000108783956000450729722000288412422000174459510000074416475000301808103000218289498000097137116000038059838,
  2855504703001782256602001679483578001075455572001573566980001023946108000999505433000608089030002494083240001558297436001447790006000923164049001371988824000909059101000867392248000528665899001336147175000866359435000676766988000482698063000652930646000492198901000336439338000237446521,
  3878244576002364266779002221552918001326492421002240884337001405995424001367599587000751182239003391920578002070910333001913452541001134788664001960957106001249845471001185594994000649882447001797126376001195247659000857476979000598550882000948653516000723911741000436994020000299719247,
  4206437903002561745751002398152063001420961076002453523258001535915482001482079090000806917967003668539542002238549334002058643510001212621620002142909622001364021374001281604422000698265869001930473732001286491703000921345873000640004032001033783508000788259675000475177443000325489179,
  986775416000646842496000494509772000290662402000592676725000411609720000257475418000144074334000824335828000534199732000391513460000210178788000511960526000361330261000212204872000110409328000458725075000292363925000177891851000076032252000305626225000220380173000099354309000038889485,
  2897317261001806843945001701896615001089117199001593974663001035602298001011630066000614544560002527983860001577961169001465953135000934249040001387806336000917704638000876709800000533375865001354405522000877051981000686776311000489272999000660964539000496615148000340994866000239759538,
  3997226336002413861794002298061246001348095182002327954178001438006395001426877450000763344345003494025632002113279824001978468503001152513058002035952872001277200755001235883971000659403232001832553525001220623579000870042530000606756896000970613869000740597390000442784476000302792588,
  4344301267002618637880002487669092001445721829002556163296001573515356001552342059000821373233003787167015002287462242002134850879001233075400002231613683001396467783001341376164000709787255001971028161001316031844000935514608000649441537001059660898000808247435000482012421000329394381,
  998196540000654448892000501667140000295774047000596345720000413653949000259661210000145159831000830324095000537368708000394220781000211474522000514801725000362808746000213829277000111056325000461880625000293914507000179273709000076671640000307141382000221176755000100191760000039211843,
  2919170964001821077962001715281253001098474026001602496225001040547326001016414478000617127114002541806481001585981931001473176920000938621629001394376201000921378393000880333436000535201166001361563357000881121805000690621791000491710938000664155056000498331716000342756566000240640810,
  4046597607002437516377002330487560001360671701002359596907001450218269001447894741000768029704003531963426002129652428002002039227001159458071002063017176001287513854001253614273000662994933001846209981001229946010000875194448000609920066000978917468000746604534000445249427000303989940,
  4400892915002645340176002524993697001459708934002593444769001587866658001577261430000826941992003831333084002306499064002162592221001241219704002263609151001408698545001362475432000714153719001986695170001326915161000941386098000653121224001069454142000815463646000484950135000330941190]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct3 : sums tailCaps 4 1 = vector3 := by
  apply equalRows_eq
  decide +kernel

def vector4 : List ℕ := List.flatMap (unpack 24)
  [189471478000126461965000105110695000060953579000127169355000093542446000066173013000043521137000118557495000081505547000081430027000057167446000079464681000056419518000056904245000041798943000066005124000049644316000048185239000038689220000046481102000037858222000036786657000033333334,
  450126729000248453709000250030385000128878351000301479254000164607860000149368671000073555877000347296881000183685591000210946831000117983790000234047922000114520164000132808472000068933330000212862243000100398119000125932031000066300528000151678016000067897360000084932367000045263159,
  608763534000361894961000350469231000202979598000413186091000244554334000216564895000122791453000484165418000280422812000297538984000181453076000330351168000181867388000190333373000110066275000263144392000124449302000153717693000079402466000183212830000079923103000099220290000048659226,
  667967343000390757058000379453487000221407825000453929283000263967921000233237037000134770431000530122951000303242348000318125771000195736063000363841966000196794151000203165491000118753314000275963054000130514445000160491881000082464159000190735943000082764795000102508871000049538841,
  823135123000542482121000484817636000381937516000497228175000304556345000262777989000214423857000700137649000464545375000435824601000364628364000417658248000245379173000241299489000205612071000496875699000335453568000306168226000273796278000296241840000170646128000166587972000153535356,
  1576532394001005700827000855014409000606970610000996622050000605844279000470436795000334634231001242162930000758498162000750633928000558267052000761261762000411701616000423113687000308567069000836326556000500683080000500524606000385793087000523505962000264286857000282548875000213122955,
  1923427565001242473070001053844952000745745459001229180544000766604108000596367343000423324646001515896675000939407386000917419803000675550958000941832022000529208753000529364462000381819742000950740109000561233496000564951086000422682798000592415137000295363185000316429832000227752655,
  2071191444001327415358001134042431000797572169001312252765000809743886000631390755000445149215001633641066001007579468000981303004000719112080001007160742000560032734000556731916000397704274001003598395000596996123000597365743000445532684000613906561000305979535000325636030000231213717,
  1140144888000726223415000683543730000515451451000691912188000401022992000378164178000285717775000980406303000629744865000613461154000489784112000590286383000330511843000344835106000272591595000672111176000449927867000411340940000362392489000398231132000224873229000220002029000196459839,
  2320692607001516292699001322453318000951976406001509808475000954573131000788581546000571798442001856937615001174914460001158440498000866384705001181997107000687877569000703191370000519835560001135814560000695896069000673364099000519981042000709009464000371114835000379691018000285380169,
  2965201222001993221326001747387148001281578820001854432990001197556507000986699690000716887180002393571867001570968400001533274806001162870703001452975359000871444591000871467373000642786331001419328436000900485070000875271514000680013958000814669518000426339346000435583866000316744822,
  3200250984002144280398001890095021001383271330001972868132001264836462001042641579000753911880002584735140001695450750001651524783001250764808001544859031000919649766000914942654000670196811001517859036000974226628000942897606000733410020000847197508000443942164000450626879000323890342,
  1440751479000958753844000907869447000702384765000913927794000574694145000547351090000428443743001242944225000833485301000809586582000654793183000783788634000481192196000492074959000397108746000752325115000502656312000459090023000399941629000442835150000249079308000242388694000211702580,
  2965124871002028195846001802797453001353240562001893735609001254003289001065913868000799896397002305192688001514962204001482778672001128773051001504897259000936782617000943093021000716810824001281939763000786736563000758747856000578287709000794035246000418356223000423718566000311743806,
  3765094349002627635534002346224072001780288006002295921498001538286139001301686290000973291727002957198860001999998675001945586822001496873308001822514734001153822279001143397209000864512642001634538296001045588493001014764108000783549323000918703226000485734245000491281493000351567176,
  4054726787002817364411002524707886001907553345002436737830001618590513001371426789001018161335003191645555002154296475002091511198001603852511001932627945001212079599001198369169000898169482001760349677001138500540001099695208000848815400000960556542000507495129000511885493000360735754,
  1578938193001066046852000990191026000768430564000995250927000636198862000607252714000478029650001362077420000926081022000880226900000711893484000853449121000533435936000543109460000439327860000783836068000522157437000477035041000413143309000459930974000257826707000250522618000217093092,
  3250352149002246734862001985452544001499186839002045469969001364472664001170227980000882690474002508910976001665773974001606448395001223155089001628244178001026348278001030756435000785910121001342377544000822943631000792750269000600142021000827887889000436357422000440486479000321278450,
  4128877532002907564433002585189697001972415222002480518123001672788377001428728704001074055843003221716314002198065316002112863299001626850008001973005551001263704839001250911230000949710558001732265522001112205181001076591953000829127207000966392442000514262411000518256565000369618780,
  4446670540003116911275002781806838002112387877002634375364001760921854001507104983001124215336003478984326002368088625002273351703001743823493002094013829001328445473001313359252000987947792001871516099001215079739001170334138000900940904001013894876000539548035000542798119000381344836,
  1634449451001107101591001022843459000793186358001027115815000658678042000629145071000494923762001407914989000960926970000907159209000732989629000879238307000552196650000561065536000453636925000796060371000529465919000483717979000417769632000466288705000260965608000253453738000218992916,
  3374588288002336337819002059469861001552444557002112638805001411797412001209813340000911333544002600456497001730232029001657721591001257863797001682414021001065317198001063112849000809513141001377104446000843320260000809268380000607973879000847806063000448781816000447642430000324704244,
  4288213932003021745521002681449753002042497507002564032344001730869680001477563318001109395962003340462237002281789687002181466204001674552168002040652741001311866195001291176088000979235697001783236505001144957994001104010964000845324903000993225954000531815660000529462311000376022191,
  4622928898003241550431002887488135002189258900002726116461001824580464001561182710001163289643003611717504002460494874002349735717001797106062002168658225001381412306001358197931001020769024001928756251001252348752001201765100000919996300001043777668000559172106000556002824000389136460,
  1662069567001121533898001040575206000801779249001039199440000666495638000636750746000500675508001431636497000972963875000922569846000740193895000888993224000558620446000567218691000458485098000807039368000532065334000491369959000419386706000469212741000262085940000254503615000219660497,
  3430607380002369394407002094244252001571934473002138403914001428791523001224161231000921571430002642865918001753230487001683271745001269975138001702535840001078813205001074370024000817569551001397530891000850561562000821525171000610764979000855649071000453101612000450203403000325928556,
  4359144115003064930122002725345094002068580891002596634450001752280978001495546274001122156306003394414455002312648407002214070920001691642387002066270536001329010725001305404682000989372257001810414996001157012823001120711057000851276977001003894500000538122510000533578463000378284621,
  4701782108003289552365002935994757002218383059002762407752001848398429001581404528001177503162003672296049002495361908002386210797001816695347002197402905001400611513001374358649001032157098001959002047001266299799001220470064000927104084001055870146000566361334000561006183000391906847,
  1672295899001126951259001046799548000804731566001043822125000669465585000639459290000502632729001439942859000977156014000927862910000742652463000892392214000560818149000569325275000460127297000810831343000532985758000493973733000419950690000470239905000262484026000254877807000219894457,
  3452221891002381597527002107232404001578659084002148751186001435013556001229864253000925080297002658887243001761453310001692801214001274149922001710266833001083447933001078774634000820317804001404906144000853254336000825803878000611755309000858435637000454600756000451115313000326364105,
  4386916472003080897740002741893861002077679810002609777537001760157327001502748603001126597767003415209957002323747154002226331548001697574299002076203656001334955385001310993812000992848671001820301505001161428080001126574056000853354316001007726853000540317006000535041368000379081333,
  4733317897003307794771002954822894002228991873002777238516001857337685001589623300001182607454003695949514002508110349002400150660001823650247002208690832001407420570001380781283001036161604001970129509001271478069001227120632000929630973001060288529000568907354000562815432000392887592]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct4 : sums tailCaps 1 4 = vector4 := by
  apply equalRows_eq
  decide +kernel

def vector5 : List ℕ := List.flatMap (unpack 24)
  [173385380000114478055000066872518000043280906000053478132000027427870000016658484000002439025000158957485000104265843000061410781000039544515000047997050000024061963000013599315000000000000000092346071000058456360000047973993000033333334000033611768000020000000000011111112000000000000,
  282188822000191445104000116852548000075877751000112218333000068036064000044844007000018692688000234199613000154152120000092343318000056893390000086306309000048163585000026609435000003703704000119963722000075465152000062026523000042127661000044233956000025754386000014632037000000000000,
  341181683000224530620000147472652000093419269000149732055000087128496000065380487000029552675000278324823000178801536000114015538000070436498000114614953000063053428000040106507000011765938000142338181000087559899000073327382000050678172000059278804000033555564000021804405000005882353,
  492342555000359610313000161950729000103573317000167753843000099902393000072799029000034523398000410044750000297048034000125938695000079303266000130049271000074483401000045741200000015919804000158063436000099383967000079699560000056096532000068540997000040859995000024191093000007913525,
  313199657000194478073000139870380000081719882000115771183000059551168000050007100000016762669000260052954000164521484000110336241000068024282000086973793000045923176000030274190000007692308000137653723000086846437000071531947000048444446000051396012000029892474000017140398000000000000,
  719681934000498473987000289831828000176181836000387479349000270142061000139137554000070846860000587842744000406192820000223490909000135170649000305940937000214162579000091828754000040617412000237846289000142863321000130397577000080417382000101935494000056568553000048561248000014285715,
  1041353680000748527208000503897503000352609426000635708664000468024586000312095064000216975610000870538251000630791732000417060038000300426691000527830477000395650014000249745125000179074731000414215599000288294409000272788938000207107438000247144222000180506132000171260653000126478534,
  1302025601000976069942000564171621000400573278000704956988000522993191000354398374000251959777001098637580000831314301000470741282000344609703000589670374000446111083000288147478000212066904000468432439000332599088000309410631000239213898000287139864000214764290000198888719000151319280,
  574507475000407058094000341704814000251431489000291088358000207608045000191729471000140172617000494423912000361515926000293537749000227903792000248790561000186319516000162806860000126360308000291418621000220911496000199276247000163671295000175827786000141799705000125722169000100000000,
  1299876557000955482627000706937119000513291021000701282863000516330635000349054786000239952166000995291210000720710157000501659263000353536204000585914967000440345378000285116923000200009023000463723914000322387122000312307806000230257056000277925692000201554247000199328447000141750323,
  1889417258001322976877001138156622000777416897001149605009000787473492000687480789000440693107001388736677001029863871000774642502000581904094000890855701000688982222000504254416000390281068000707206479000522227746000509835728000403470084000477710552000371177138000369034976000294381335,
  2236066102001597439323001254796879000849933140001269180711000862837324000769816522000490303785001666543994001267717114000854952736000644838959000978304482000758021974000561082529000437045393000782719090000582771254000562374304000448238454000533238755000418112030000409024085000329801865,
  712162503000493234204000425691217000317913739000389108957000266758767000250678751000188139175000617441756000440255264000368026359000290210312000338724050000242080500000216357808000172483833000374933582000273398147000249455813000208167893000244617546000185061679000167710579000138596492,
  1596496980001154516071000894950414000655919725000871268316000624261733000442028061000311309450001218933809000862675164000632793437000450025008000734603588000535837978000365262374000263964166000593411382000399591127000391561993000290952247000374622809000261486851000257653674000191341718,
  2301086294001577788644001414152426000959883839001397516868000926265712000840220046000532814044001670986919001213789073000945024849000707922923001076128993000811612676000607761681000472713299000871118939000624800884000614148078000483678370000597982521000449394757000444701811000357970060,
  2686172873001873998877001554433256001043714168001539354012001011683210000937913400000588420043001972608820001468783382001037855514000779330361001175865296000889159099000671915484000524529498000956806910000692571238000673668453000533620267000660090329000501302354000489262233000397050472,
  774260304000532687214000463768500000347804471000432744076000294029616000278217465000210522666000671551032000475679164000400995903000317719841000377656591000267293057000240692071000193602791000406005662000292968738000268180877000224607741000269482670000201053270000183230208000152831853,
  1742047499001255371092000987137710000727032278000959507364000684902834000495391519000354206583001324896421000932435936000694095356000495739926000803670138000582325884000404238558000295762881000649412850000433936471000425446682000316504157000413863356000286697382000282233898000212206935,
  2496568509001704266933001542734852001048713867001518459061001001842025000917670154000585873022001804268847001301745709001023582476000765673230001161315902000869531373000656408447000512005209000942015255000669538221000658130887000516732074000646909613000481659190000475978872000384143611,
  2902038635002012960217001693839599001138091365001673166296001094570013001022408624000644715932002120172771001566824603001122707706000841061358001269716540000953212656000724295446000566235370001034859321000742485910000720895549000568757164000714098036000537426668000522600343000424582380,
  802242467000549839664000480995020000360025429000451273829000305425527000289904786000219165901000696217906000491123417000416128539000328953799000394312196000277818322000251134891000201722594000420296915000301621212000276749291000231234593000280143984000207593227000189812816000158002505,
  1808165903001299946657001026563026000755323723000997047800000709670029000518077499000370906007001375212945000965122299000721926341000514812502000833629407000601741036000421556715000308474559000675786516000450409368000440565843000327159720000430796083000297300342000292849866000220248108,
  2589044290001764944975001599139836001086752914001572078409001035728858000952131548000609052126001872389313001347383531001061571873000792298345001201304246000896536381000680483302000530183248000979121562000694486915000679845149000532700124000670259780000497385490000491552831000396428408,
  3005056106002079974050001756177976001179190965001733288030001132032069001060895068000669800152002196275331001617639187001164797110000869980633001314570173000983256759000751167686000585961979001076403162000770302518000745060233000586048959000740478931000555047427000539997877000437818091,
  947156611000682865157000489309093000366074317000579894315000424462404000294742569000222700107000822495832000607273646000423058501000334166683000506684446000381905660000255193126000204755923000425939846000305060080000280158360000233763340000284246271000210093140000192330585000159864753,
  1998922143001469753727001047088384000768284929001160795635000857511035000529869451000377804592001539265440001111197049000737514674000523967039000975871154000730083739000430972453000313575409000689661963000457824695000449222104000331672822000440161872000301923908000299038619000223267570,
  2796290361001946289364001626962159001103676589001747607350001191875160000968947856000618511718002049066864001503143749001081970918000804587661001352507974001032015548000693120047000537462599000997842016000705308445000691611463000539343360000682688115000504096913000500079577000401097012,
  3218416942002265424113001787092502001197858631001912897614001290920397001079726953000680350878002377446998001776489648001187177984000883332798001468691238001120775357000765002588000593855679001097010546000782238872000757933679000593221949000754134385000562480515000549280653000442851685,
  996980696000727890398000492825117000368428506000623618184000464480627000296703512000224049307000865910237000646545066000425985035000336154041000544864737000416853534000256807455000205872946000428609631000306476187000281610542000234708123000286021099000211027395000193269882000160531395,
  2066123976001528277061001056119721000773791952001217441975000907973909000534993237000380904859001596525967001161021195000744101090000527568658001024585960000773417252000434677940000315535969000695641857000460862764000452731831000333431684000444017650000303719704000301359445000224384859,
  2870554461002009298225001639543945001110947253001808822768001245542023000976205067000622810239002111682107001556642600001091001490000809529451001404637209001078019061000698186288000540375585001005684541000709626158000696301555000541905883000687709600000506681080000503271181000402829154,
  3295875705002330502664001801157326001205960729001975835421001345768704001087873465000685190237002442572692001831649134001197246940000888837038001522091105001167682591000770643618000597122809001106012028000787345352000763163417000596076824000759721428000565418884000552835298000444803131]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct5 : sums tailCaps 8 1 = vector5 := by
  apply equalRows_eq
  decide +kernel

def vector6 : List ℕ := List.flatMap (unpack 24)
  [213766994000181513093000175088857000153673273000172208367000150710768000147304263000133237469000181678815000156096152000151016160000133818167000149054272000131836403000129385415000118144714000028586897000021576291000020801610000016733843000020134330000016355491000015866793000014285715,
  553394658000427493469000449973803000360633913000293731205000241537815000236332026000208066380000486563465000376559084000399808359000319436673000258850495000215938106000212020806000188148812000150377089000085598218000112365083000064122341000083040464000063191854000062307666000053040295,
  661645198000497599752000531203467000413166322000335097287000271091873000263802976000228922139000580229071000436306868000471734926000364926188000293537233000240763465000236331993000206539355000192738449000105258995000142996576000076310116000099860181000074939354000073604685000061293724,
  702708267000514982477000562335718000425233903000358010712000278562400000281684131000233822882000614958213000450170867000499066989000374737003000313164356000246399122000252205192000210446858000213373341000109778681000159601411000078967078000113563072000077505667000085168601000063044511,
  465025941000344120977000353021297000266316691000349511915000264415140000280392842000215878489000406542681000302091360000311344485000235562613000309101637000234892645000250225209000193720324000125938710000082978234000086744524000058122065000085667700000058430614000062219073000043395447,
  1340870510000899321924000950807975000611617792000838148356000551682928000565481870000346431048001187578677000802562213000840278259000540503228000750180142000503222483000505044745000314042995000463477385000321721268000253015435000155339309000303748748000240328834000143919334000108743985,
  1619940878001072143495001134216571000715222613000980325307000636789598000645197113000385403210001427578805000950476076000998065379000627085500000871737256000576615561000572924580000346253414000581652724000397255512000317166607000188072048000363335627000285248079000166434439000123158270,
  1724374908001126976443001205297150000749840809001044300339000667201925000688463082000403291749001509947429000990105074001053442256000649887499000920866138000596338479000604969482000355634291000625716740000415376361000345983875000195925356000390894512000295347497000183985087000126308240,
  633481312000454604921000445606759000324743724000443344229000320998706000341780906000254118239000551544278000396791230000389262650000283427399000387706698000281307407000301148115000224386783000201484682000131813324000119482804000076486222000120552343000076826949000081848486000054507142,
  1911922282001194647848001204111173000755986514001117564877000723007812000722581549000426389945001699411677001063075208001057305368000662968866000993932245000654031224000638730526000380973975000762485794000469430277000331225853000205556638000419485491000326594619000183066301000133998920,
  2324879212001432804951001447800905000892981499001322240915000845049084000835969528000481102144002057420627001267364692001266128053000777237688001169361220000759412596000734944251000425857147000947942796000578404654000418215426000252366370000506736160000391469323000216039593000154229350,
  2594585437001517894397001540672701000940140709001410947596000890626956000892559596000506066614002282280297001331312691001337803418000808446806001237554231000790094516000776290903000439201323001015472898000610041213000454417809000263801883000542427510000406236295000237274924000158710241,
  727222213000512975066000497992325000355550442000492389172000352137613000371732363000272851448000626604333000443503515000432440700000307801341000426407387000304789609000325804086000239133426000239586355000154507968000138396954000085284265000136326529000085286895000090331287000058676158,
  2319401433001343337374001461292823000832701316001378965240000809537458000917175147000471663963002066254715001189024947001292437523000727443107001232272409000727160997000819741146000419272987001014556499000540140965000488281202000235524862000584545214000368039121000308230919000151234294,
  2841585137001632265716001774817551001001063745001656019143000965963092001084885939000548852873002522214394001436952634001564194130000868564901001473133825000862432057000965624922000483644594001254236037000665238151000609292453000290468161000707213468000442938997000367988211000176193946,
  3185613117001737464656001889362686001059583340001766469411001023219403001156687396000581284114002811836919001517694795001654436504000908898554001560064876000902643791001020123361000502954266001339210433000704456527000655550073000305300782000752900421000461437649000396610497000182881959,
  805426568000569978919000541250363000385006834000528939903000378262957000385364579000279970780000684904185000484354607000470166699000333235110000448875734000318531269000337004082000244403671000277915027000183070172000162665161000102842290000148997374000092790508000095308279000060220390,
  2526162626001444316675001586694711000884664147001498855357000860534726000992058020000489184876002239969805001266146202001405743362000772257535001329930644000761081561000888135820000433401046001131896254000590362952000563517097000263763027000649704003000388119607000353115580000157351286,
  3101809673001757141360001935496076001067447899001811728348001032316394001186486668000575729819002742871727001534345039001708976157000925829785001602483091000909430519001058139751000505937549001394535031000724096206000699107551000323576882000786949663000468129958000423564085000184937832,
  3477777709001872955340002062569005001132579578001933052396001095134540001265929087000611687633003060137911001624019497001810054337000971729682001698690856000954203702001119282287000528183244001487987848000767939785000750777912000341244608000836950299000488571803000455336709000192872904,
  838463640000591595051000558649630000396304680000545357831000388367156000391220815000283196126000708569161000499243060000483943559000342240371000459063092000323574424000341131565000246278217000291450774000192948448000171078367000108807522000153528681000095402884000097076693000060786601,
  2612318650001487164502001638348822000908306017001549569837000883524089001022682486000499419050002310496907001298549831001450239269000791715881001370603588000776619172000914877924000441096662001174653010000608815353000590478549000273954773000672968151000395442415000368570503000159513907,
  3217875659001817148270002008424269001103720795001877480810001062065582001227702165000590181198002838961886001581288307001771715720000956091359001656073070000930569716001094053123000517143074001446650910000746024267000731690789000335702480000816036465000477428596000442819613000188044684,
  3608763631001939729157002142499013001173296213002004187667001127983798001310505021000627888704003168973792001676692308001878752257001005804616001756787694000977889555001158052333000540855607001544269429000792342656000785777245000354772042000868263724000499100291000475897684000196596652,
  851492711000599427064000565492910000400231341000551817828000391889663000393832473000284331255000718134963000504683926000489371806000345327936000463246960000325340242000343039266000246942283000296653450000196563268000174093037000110833381000155214351000096310652000097702529000060992488,
  2645442080001503376389001657668407000916845513001568385557000891750502001034031216000503056400002337186632001310549694001466430377000798451677001385430621000782037579000924557009000443756085001190113224000615472190000599831683000277442039000681043876000397972256000373809630000160275953,
  3263633884001840450869002035915269001117047140001902818519001073337772001243060807000595506311002875985686001598883344001794734639000966807153001676179618000938214123001107147260000521173879001466225747000754124648000743218704000339952699000826573994000480720383000449412465000189144186,
  3661329348001966422658002173289085001188831235002032552605001141046775001327664953000634350085003211819728001697153622001904613299001018453164001779475901000987028405001172731551000545896282001566346696000801941827000798705166000359968912000880341938000503272496000483386748000198292993,
  856502365000602245971000567963104000401631052000554145688000393141452000394767971000284729598000721733024000506576609000491254296000346385666000464711732000325957028000343702888000247176707000298451503000197795127000175124415000111521144000155802400000096625557000097923253000061066833,
  2658182268001509485814001664678129000919987712001575240011000894721892001037992572000504316851002347223435001314951861001472176388000800877559001390737134000783980325000927888970000444673937001195505193000617784274000603032157000278634421000683813948000398845115000375585100000160543690,
  3291868217001859263568002055455832001130863959001912516120001077762780001248537486000597369348002900257015001615073763001812306037000979419436001683779256000941233850001111762185000522566178001482258642000765512749000755422755000349108275000830552647000482105730000451737756000189531962,
  3694469844001988603462002196157818001205297787002043657966001146255516001333968778000636649345003240486510001716412691001925253508001033555300001788252220000990687405001178055094000547662967001585138737000815594103000813073886000371006268000884951367000505025308000486050281000198887030]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct6 : sums tailCaps 1 8 = vector6 := by
  apply equalRows_eq
  decide +kernel

def vector7 : List ℕ := List.flatMap (unpack 24)
  [160247331000012873619000136762229000005370530000133974596000004948247000120767059000003030304000150147785000007447214000129549252000001639345000127074487000001333334000115256589000000000000000121741801000000787402000109675706000000000000000108180113000000000000000100000000000000000000,
  242358567000049291369000185769279000018479796000192796180000028823653000156722293000010088085000218418461000034473286000172254969000010910248000177460461000018919082000148273794000005263158000157425272000007662935000136950204000002564103000134338809000002040817000121449276000000000000,
  331168831000079479437000254282223000038108522000225914834000049871458000179476311000025226304000300026613000060502086000236862724000028410492000207249476000037672367000169621254000019643135000220861605000025052280000189671273000015584239000155211978000014738419000137748338000011111112,
  364837183000098925380000280930230000053490894000245277154000065325001000195025426000038261790000329896929000077241025000260953553000041889703000224235555000051257420000183545412000031376347000235616216000029915322000201551088000019262685000160679303000018328094000142026965000014250767,
  540885485000193251469000345850091000153600752000451132606000148110164000297351131000127660908000375036748000060574866000214426214000034640059000307501003000030999875000179818937000020000000000181732380000013422559000156482445000005882353000152653252000004347827000136190477000000000000,
  906907080000323336234000595658012000225482373000609760541000222299063000381756112000165218729000667630826000147147974000411384190000074744988000422948511000070905930000235126911000032141140000272519210000053945009000215761921000025434484000201819340000014379496000168482054000000000000,
  1105151475000394841767000740105742000269962449000680737851000264184634000425603351000194240858000837476952000202301335000536864177000107956001000480145682000103370269000270984080000055260076000375325043000090281368000294492177000048434470000235944811000035062330000193091944000016509732,
  1179148169000433932820000794876832000298118216000720540665000291689972000455181549000215862288000901024716000234968634000584529227000131611055000513985867000126828337000296509061000074035540000404441587000102920542000315896643000056789875000248362307000042980481000202077124000022612177,
  716055301000286961087000429396325000208141725000593180460000223503591000363531380000171871349000490221901000106278632000253698308000049486030000398175409000064436126000206960553000028794327000209498468000020090566000176542240000009047958000170661438000006787203000148983897000000000000,
  1228481218000478385281000773241404000315158607000817075290000331455838000477541502000225835513000901014536000238720601000524268139000113143336000561671039000126013005000279888014000047928996000338708932000086270503000259617369000043737412000237397722000026272487000190190053000003448276,
  1503612964000595015073000963332254000383614553000926060352000400222932000540281860000268602070001133096159000329407802000685253678000163165401000648140106000178771355000328347569000079622821000471228282000142719515000353799733000075325754000285876578000057959557000219519056000022925673,
  1606377296000652014565001033801690000420575235000980150308000436980341000578037311000295609163001220547165000376862267000745433062000193438305000693329086000209444991000359977747000102229378000512520090000163686269000380437709000086585566000303492825000069269561000230731280000030339512,
  815014664000347231297000488317272000249569688000658232016000262272732000398545823000197920427000564458959000146898251000294509914000075087428000444485186000088193386000228198009000042693416000239561196000035423391000198725858000020376388000189270473000017689047000163099774000009090910,
  1428620607000586785355000882004128000382168926000924624791000398237922000534092104000266829425001061288645000318105999000605442401000158502115000641740704000171418746000317340259000072686079000404253292000115326611000295051188000063611899000266410245000043674768000210445239000016347131,
  1750822773000726962048001095271854000462560004001058084068000480456313000608557878000316713926001328982333000427101439000785120548000217323885000745133637000234623618000374801102000109315844000554681552000180255917000398047605000099142524000323155592000080088733000244093291000037497199,
  1872345091000794992747001175915228000505438314001120902854000522287218000650840256000346412781001431119936000483430407000853474783000252254092000796702177000269177565000410008376000133909602000602631865000204824544000427749751000111758849000343492974000092890860000256721626000045514630,
  866975855000372876033000522818726000267138768000685074974000278341489000413130892000208625807000604128864000164191450000320179586000086268111000463903972000098710044000237843396000049266178000252728449000042839120000208350033000025945141000197628161000023076234000169507503000013659676,
  1671295066000771357719001074834625000538257965001103627737000551785116000681954891000400242486001282024481000487624471000782773410000303476761000807312349000314687394000455992423000198427739000558488781000247507900000427127973000182341724000394900348000160178010000326237977000122749974,
  2045717356000950778472001327447534000650309995001276210108000665713386000787759154000476964523001596357831000632916532000999092283000392067660000946163916000407797656000543024007000260527758000741737823000339935867000557225921000241565467000478226459000220223039000383008441000164620329,
  2184076614001031155468001420199374000702427262001348992238000715214733000837345515000512560552001713260412000700384582001078370711000435450720001006539084000449356269000584946580000290571611000799381785000372400482000594316463000260397333000504748656000238259076000400587194000176881396,
  894396151000389417072000538601756000276556967000699867967000288802392000419719238000213655366000626729644000177466524000332628597000093300481000475829356000107049774000242588803000052783268000263659672000050705022000213782773000029812145000204063445000028235339000172134157000015623127,
  1772773551000845401226001150601014000596323191001173937873000610852089000736028670000447707242001370414994000555339824000848808984000357173890000871257298000369650601000505560625000242893620000619515450000299286372000475048835000225233797000443298073000203937107000366297924000159443123,
  2168381524001039699469001418539869000719728243001361537058000736516883000853257975000533838482001702773203000714183427001078571898000456328031001023422936000473698551000603092364000313843739000814866335000401523737000614813310000292696640000536097823000272243751000431032664000208393746,
  2315532730001126067262001516299212000775373459001438716406000789017413000905630838000571559300001827092221000786933156001162084972000502866582001087566885000517919257000647464677000345783835000876496613000437029126000654724774000313824426000564967857000292194743000450366848000222107355,
  905695932000396213469000545073940000280385457000706037788000292979136000422620808000215705534000636040749000182952079000337861078000096273396000480897694000110462074000244822058000054297654000268319762000053945397000216229749000031447478000206846935000030308592000173385112000016417863,
  1813337753000873510119001179093385000617761548001201508371000632604758000756119946000464962652001405727386000580782469000873643999000376893647000896265839000389784697000523911213000258977449000643102335000317699734000492266866000240188828000461433621000219185198000380333433000172024117,
  2218349570001074215236001453526544000745953113001395401492000762974283000877927063000554842479001746071300000745339199001109046678000480415482001053984776000498168364000625617065000333442791000843624421000423780085000635871142000310817047000558109800000290657586000448126171000223686211,
  2369305152001163044281001553468159000803057455001474530796000816713657000931540632000593437638001873510774000820206695001194339818000528236677001119735187000543471378000671023560000366162744000906907561000460468464000676888932000332812955000587942637000311345015000468138098000237955375,
  910937987000399216589000548229378000282067768000709116426000294810241000424269998000216577267000640337841000185352797000340406811000097559183000483413301000111924374000246106014000054909824000270154567000055204690000217222727000032096726000207950120000031103333000173905780000016728837,
  1832649429000886870317001190760522000625760608001212665446000640846681000763998577000471107109001420126488000590473340000883702676000384105127000906130455000397179110000531003133000264610863000651848869000324348200000498547639000245451381000468025734000224553999000385329839000176329677,
  2242214357001090578973001467819372000755776757001409218459000773021401000887550915000562357445001763853970000757219171001121350989000489257112001066147203000507183200000634289375000340355748000854353606000431868519000643594423000317238682000566155339000297185905000454250610000228966551,
  2395739107001181214068001569363212000814126805001489880083000827920536000942304960000601901134001893439072000833631019001208064538000538233179001133265172000553561853000680743196000373976720000918956691000469637887000685647632000340133465000596969043000318720138000475080028000243970218]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct7 : sums tailCaps 16 1 = vector7 := by
  apply equalRows_eq
  decide +kernel

def vector8 : List ℕ := List.flatMap (unpack 24)
  [128676247000103948647000060478361000050334481000075340861000065180663000025591954000021610832000119395460000097525517000055042345000046588961000069928054000061364833000022690090000019631061000080272255000068041502000030930107000027844157000044742780000040995914000007427828000006666667,
  265188264000205628627000158087207000124484388000133314075000104092090000061457763000044198419000230029248000184211968000133636619000110174187000115692798000094505624000049163119000037876876000122430788000100220391000055363528000046859082000071398719000062429898000021914766000018356734,
  441727337000360581722000307473524000258024797000157258135000119604698000073932351000051074505000381657787000318625871000262258140000226305136000134927802000107416100000058555975000043252077000135955466000109341246000062821794000051877534000079243576000067810683000025758189000020945374,
  488114576000398429034000342283416000287697754000166269022000124771890000077862012000052777448000421782281000351565215000292276704000252114466000142350045000111699413000061514117000044441610000144406431000114877127000067403544000054951406000083085273000070199710000027313486000021513128,
  243452246000183394198000126393346000095081672000141593183000112793316000059177024000044585352000214721346000164723152000110389281000084834254000127383009000104316276000052803085000041052535000137513486000111537345000061899026000051308728000079965707000068742032000024021640000018708858,
  669895304000513002490000445061864000355020981000412067179000323011962000263250758000212631302000590937140000463546382000393816361000323445438000371760644000300208620000238112485000198650331000360790847000292767499000230930453000196528309000254123875000215870556000160831312000140302303,
  1002253613000793557557000706285574000581516394000515665874000399800362000326411665000259414018000880565080000710048969000622147410000523222845000462710488000369066424000293814635000241242995000426367130000342209130000277713217000233877521000301026904000253104007000195437946000169638281,
  1091574408000863774755000769225390000632982027000546711478000420915179000343015997000270276057000955818743000769708182000675951054000567908755000487787494000386300045000307481162000250541146000448739714000357928892000291990593000244502160000314179198000262646302000203695427000175638923,
  479889883000374717280000201016095000146244600000203743330000155912956000099249344000072928180000434690406000344859125000176182947000130169195000182579403000143330207000088939971000067118868000297198839000249381081000097414234000076891398000114081876000095447769000046627898000037707937,
  1096882447000844845192000637179018000494262446000584979407000448048342000387990603000306542466000974832998000769963048000560534362000449337512000521778287000413873611000347887415000286276915000623487042000513011135000327849217000272423245000349911780000292589226000232427944000201199805,
  1515790560001186486449000953223946000760597120000732136710000553669959000479588662000372110837001338664252001069646220000836066175000684277843000650066104000508256481000428380312000346047851000723035063000585012910000395256792000323873769000417138661000343730296000282740258000241628232,
  1651273385001282069614001039502648000829709974000793570319000589525184000510115591000393599074001454932486001151439210000910313217000744869302000702659243000538571183000454556387000365260533000771543330000612920797000421148567000343614449000450432354000362163301000300059896000255194113,
  580588220000452620533000234752123000167635947000239484247000180479921000118025920000084694866000525759156000416544687000205116919000148630799000213371682000164780909000105180045000077517656000355227865000297916131000111705933000086601786000127823758000105408509000055071732000044272983,
  1295832962000990503302000731078298000556913986000676224300000509299482000445805273000344518597001145875256000900247745000638420436000504781122000597354503000467997006000395263898000320540405000727932195000597643269000370395172000304398610000390713946000323575754000260834527000223944699,
  1783511917001367082543001094161996000844163322000867362993000633127634000568785827000419842497001569878992001229584105000955327038000757367959000764562555000577820811000503547158000388247174000865385527000684755645000464359609000363880977000485356693000383809554000331986383000269036410,
  1945738131001475605773001195585336000921711389000947150839000676629119000609447524000446280065001709529759001322325301001042716283000825229600000833510638000614660527000538598249000411737947000929594784000718942976000498745535000387826187000530781076000406589571000355931777000285695468,
  628583125000488276732000254129588000180931605000260575240000194467329000129741175000092718839000568205184000448647452000221519293000159984609000231264649000176764844000115045179000084386584000378349390000316506204000118561319000091060294000134200702000109683199000058574395000046538552,
  1388474952001055054741000776624102000587181667000721737250000538474375000473269357000362971962001224787692000956910014000675921040000530831234000634853259000493008347000417434987000336467689000770788236000630268681000388201486000316854079000407908109000335358073000271409097000231711891,
  1907188151001448577371001160420238000884809265000932117780000671541442000609760986000443925021001673851206001298956697001009248081000790675500000817402132000609298569000536260371000407632706000923521840000724020716000492241148000379691461000512912695000399280033000350147006000278774945,
  2083595789001565312023001269082638000966617001001021754819000720487208000655256460000473024749001823953444001396978773001102568432000861916175000893349112000649264869000575262907000433196348000994255560000761045819000530177485000405426901000563107459000423905360000376743829000296686570,
  651561640000501341222000265985176000185893722000272878449000199632734000138128262000095668490000588561952000460067637000231870460000163999263000242007227000180969334000122460152000086735072000390653603000322873831000124764933000092602663000140189338000111163588000063244814000047319469,
  1439270166001087726056000807185922000605650006000745530277000550356722000488715917000369950562001268041125000984713132000701833376000546370982000654764103000502665746000430524564000342233680000791590644000641908822000399317942000321298080000418705362000339544533000279292896000234362727,
  1975276606001491954476001202878455000910412886000964676742000688010113000631259395000453788070001731476220001335347416001044996797000811814101000844441281000622386204000554248287000415460650000951865881000739335392000508247293000386080406000528393087000405502843000361480348000282753963,
  2159009075001613324377001315843235000995049652001058918085000739738021000679341148000484508877001887316061001436772732001141947880000885409623000923873300000664238461000595437074000442371581001025620945000777817276000547900209000412716179000580650654000431045081000389295195000301301022,
  662919043000508558261000272655031000189836935000279667314000203545431000143018486000098499854000596268356000464411573000235771647000165579124000245961370000182550681000125058532000087537505000395000075000325100939000126916775000093135503000142260475000111675529000064819791000047588350,
  1465838421001103632374000822050859000615482752000760251686000557470364000496702268000374562006001288118490000996032260000712255757000552667837000664933703000506534543000435282699000344202751000800283947000647036678000404053732000323486622000422959350000341305952000282122972000235266922,
  2010837465001513448868001222510889000923074937000984764239000698190164000641641120000459541197001759019608001351190260001059290249000820286017000859005932000628650107000560870504000418191353000963566466000746018469000514897953000389101888000534415712000408054377000365532767000284112222,
  2198695879001637569745001337481966001009004784001081794492000751754036000690906781000490980120001918191939001454770863001157918721000894949016000940663505000671900765000603043378000445684259001038638151000785202666000555328516000416185338000587545703000434033315000393874749000302960774,
  668519526000512203082000275103288000191188705000282092187000204883714000144678760000099453623000600518892000467029155000237249703000166120011000247398559000183091880000125938514000087811518000397743338000326846854000127771510000093319353000143038044000111852333000065350839000047680835,
  1477403905001110652591000827535714000618925773000765637600000559995232000499546497000376180833001297106049001001328184000716041647000554826234000668596463000507877620000436915682000344874796000804802027000649977222000405821056000324231111000424504191000341907876000283080873000235575182,
  2026228929001522886102001230069517000927778156000992356862000702035539000645572379000461757607001771163093001358455378001064751019000823426620000864460247000631030861000563345898000419289054000969309238000749624011000517400947000390177472000536631850000408961020000366927825000284575612,
  2215913127001648199853001345919076001014260547001090519301000756321662000695335542000493500789001931832697001462991437001164109782000898543190000947026285000674835167000605925721000447025448001045012794000789150292000558148719000417432302000590119245000435104352000395460905000303528309]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct8 : sums tailCaps 1 16 = vector8 := by
  apply equalRows_eq
  decide +kernel

def vector9 : List ℕ := List.flatMap (unpack 24)
  [21111091000014495808000012320598000009154036000012497873000008437179000007666848000005882353000009164885000005374966000004422499000002222223000003703155000001694916000001149426000000000000000002267573000000900901000000645162000000000000000000529101000000000000000000000000000000000000,
  99592382000074993476000073422796000058738291000068970695000055692444000052604076000045623547000076664466000056783878000056930920000044282539000051620864000041630949000039007386000033333334000020511189000009215558000011250543000004347827000007607953000003030304000001886793000000000000,
  144448396000093976288000096248453000072520411000100763320000067803865000066611863000054454811000113687404000072798362000073690146000055941400000077367289000051795987000048141711000040699302000039130484000011722217000015476338000005628916000020788441000003977662000002518605000000000000,
  160810816000102631347000104594822000077242324000111979196000073923689000071565833000057623871000124938042000078631864000079677658000060116785000085089776000055649955000051811407000043519999000044982754000013823909000017875508000007132616000024923207000005387891000003831267000001075269,
  232666903000169116358000179163107000130343658000050130641000029516383000022762448000008712704000206868611000152399584000160954532000117751192000035568987000019001358000012203126000000000000000145754970000126857477000113772134000100000000000022458016000014285715000005263158000000000000,
  410038287000296397279000309579420000227735932000146111268000101918242000093670479000064253824000357542363000260156874000272616848000200986470000115018000000079012602000070768326000045814310000204382884000165134554000152184964000126548983000037707885000021796761000009279945000000000000,
  503590533000342190629000359581719000259760797000201612274000126822066000120016011000081039181000435629401000298675775000311441630000228063297000160345510000100093984000089514661000060036044000245598302000178419707000166997651000135629241000060457469000026801233000013269358000002325582,
  548875092000371799878000387524761000280091678000226511616000142830023000134076115000091586750000472151495000323236808000335013776000246816084000179681121000112515890000101340992000069780334000268094992000193510567000181279002000147638855000071589934000033543358000019673838000007964213,
  325668613000236427213000246472224000178480583000075778049000046594156000033224952000013587290000285359333000209714506000221014043000161636956000053266209000029715722000020344012000003225807000198147043000171813456000154023609000134825872000031954450000020224091000007843991000000000000,
  576538102000413807056000418094247000306217429000206354157000141417406000125195170000084935205000493027921000355072547000368186309000271511851000161716409000108514645000097180420000062990171000287766021000232172636000211951116000177681340000062387781000037928868000021017289000007692308,
  853156061000620910251000616356992000473165903000417482624000306837439000281547053000221558288000729558518000533402904000535957793000416358370000342987309000252623800000229381543000182112071000345698858000255434769000234027756000191748713000095299144000049321004000029120112000012849681,
  945594661000689650428000681533341000525440913000479262031000354293172000325776950000258464123000806646480000591898931000591944171000463226906000394335228000292493665000267607896000215085867000376608418000276751404000253636931000208067054000110764845000059168709000038149374000020512244,
  371590197000264801783000274709949000197575071000090815239000054581854000038492728000016017547000324479502000233753489000245958153000178810375000064859966000035160019000024456671000004938019000220424448000187573265000169050321000146811855000038046488000022517030000008938462000000000000,
  665486962000470140564000472101919000343176690000243941341000164669320000144462818000098092097000566721944000400948255000415430572000304388355000192092203000126593215000113374604000074147167000327284962000258280351000237775479000197036178000076828236000045309570000026617393000011227285,
  1013239147000736847167000725384042000558316904000512640790000380171696000347592139000276682543000864144297000630373518000630607791000490895517000423106307000314061202000286043009000229615520000394690676000286526692000264570144000213645380000115276737000059733922000037318813000017678284,
  1138368948000833277233000817079535000633812767000600677321000450582349000413887120000333319237000969391516000712819103000709600261000558003802000497176893000373839911000343445602000279769503000430059737000310728539000286925614000231839960000133012371000070997119000047616540000026115344,
  400369612000279940272000294273310000207677170000105934893000061112768000048212529000019440664000349470997000246995214000263418136000188047359000077819293000040596297000033024970000008028036000231883790000195818196000177013268000153149943000042894149000025577090000011538502000002040817,
  719928071000501946388000508788360000364929626000271733715000178955313000162622563000106909526000611920480000426977069000446971955000323228221000215497711000138420779000129187882000082029563000348472564000273290096000252559123000208637776000085614213000050944514000031546986000015122689,
  1097947614000792847818000784984431000599094633000562478919000412677640000383120920000300234137000935027365000676926274000681699900000525986956000465346474000341460812000316677589000250062164000422335642000305795454000283188993000227873609000126994564000067070645000043577009000022190325,
  1236053690000899723821000886776570000683096939000660154473000491197603000457261169000363661670001051236634000768301156000769360168000600426822000547669625000408194063000380819274000306055465000460039050000331553746000306987127000247071413000145784282000078965612000054411548000030932544,
  420003102000293652901000309255896000218573185000119271363000070686467000058695173000027224951000366296261000258894093000276499935000197687814000089311728000048877208000042234141000014922755000236651343000199281776000180357362000155817523000045177609000027139481000012931392000003195024,
  754917773000526000688000533984223000383398187000294356704000194733384000179470252000119533596000641255486000447513221000468819910000339460397000234774633000152165733000144090424000093345835000359578835000281279769000260229710000214740573000091471842000055027054000035365895000018279229,
  1146936655000826699389000820624893000625039880000594084682000435666265000406805295000318577778000976260855000705721877000712594405000548597467000492197713000361334233000337441618000266280686000437731404000315895860000293801549000235278509000134422627000072131965000048235281000025845787,
  1291628098000937636938000927532106000712220544000696466154000517202682000484742418000384454912001098089540000800523454000804735993000625751094000578571231000430623178000404920903000324370815000477611345000342340495000319271000000254903260000154527604000084326969000060098453000034751697,
  429464758000299899760000315960736000223044250000125461083000074766564000063318784000030238258000374608056000264394010000282456729000201670826000094776428000052459469000046366342000017602705000239983639000201289157000182552821000157141006000047062854000028144865000014096232000003723232,
  774296228000537725998000547469380000391717652000305235040000201769899000186953565000124593046000656940818000457056233000480086855000346296235000243901220000158281069000150741496000097861852000365892992000285337904000264445906000217563494000095125930000057232296000037736949000019707002,
  1172832107000842690303000838643127000636358350000608541405000445402209000416816714000325679511000997232026000718677833000727578201000557803310000504286999000369728557000346249384000272539094000445995614000320970056000299195118000238632284000138816819000074758912000050986056000027491789,
  1323112296000955426520000950142676000724858649000712826799000528151990000496207661000392510953001124123120000814962126000823956159000636045080000592285983000440042197000414997976000331443001000489110674000347758912000327433941000258445996000159464733000087093647000063226340000036463744,
  433538057000302570958000318748069000224929247000128128211000076517286000065247765000031524861000377923074000266556890000284771178000203197584000096924554000053851903000047943270000018606545000241400650000202149527000183476902000157691449000047882662000028589955000014597204000003945706,
  784103522000544238995000553338841000395517530000311148611000205946833000190183233000126824808000664937946000462438297000484878849000349318343000248816613000161859160000153428018000099677651000369938506000288317125000266456301000218948092000097692439000059110667000038737344000020297117,
  1185728096000851259230000846465592000641430929000616273159000450916154000421147491000328743794001007809546000725775919000733995208000561857242000510753073000374469267000349877581000275069161000451177542000324689838000301793398000240347661000141969795000077069741000052215480000028242135,
  1338464248000965065736000959639675000730448795000721663084000534455335000501111166000395936050001136884756000822954197000831902548000640527884000599690105000445453614000419119709000334280705000495488251000351685705000331004950000260260913000162876118000089514315000064605750000037253969]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct9 : sums tailCaps 32 1 = vector9 := by
  apply equalRows_eq
  decide +kernel

def vector10 : List ℕ := List.flatMap (unpack 24)
  [113454978000029549835000052350796000016894373000067375181000017189618000018458282000008900208000082398645000026970991000029657847000015442341000060400265000015804055000017138704000008135068000027309928000015793037000017046219000008565869000017337103000008978068000010266391000003225807,
  182762034000066692842000084829227000033232187000102973842000033314649000035517826000018068845000137194099000058437039000053082813000028710519000090375957000029220218000031646699000015913249000050193307000032835720000028234738000016021732000028379531000016411282000017828775000008203604,
  233014779000104598318000115756794000057694947000134323744000057480244000058694527000037605590000181404148000092806325000080608622000051318718000118808827000051404134000053516343000034584932000080345772000058689682000048516810000033677776000048449890000033809764000034927570000023610035,
  248835189000115962363000125692777000065203044000143555073000064270710000065130719000042824259000194598608000102442168000088842889000057613812000126911358000057481152000059381663000039386567000087988142000064850829000053434033000037704137000053214943000037687040000038639049000026716328,
  235067007000106128949000109137497000053932306000148117119000070660081000048916212000031676691000179137546000091618934000071247276000046170561000129116263000061076851000042496814000026806680000050838652000030475220000031934212000017889032000032127515000018345034000019966169000008801984,
  421102398000217433983000211316913000112973781000260155869000135111041000112252897000068787207000327441447000180467549000147945033000089692473000219734695000110014689000091734176000052632560000122565240000075263572000075308310000041569659000075426996000042620276000050116143000024166197,
  538583440000294042541000283684721000158393332000335464584000185532135000162925982000103098965000420221370000242983766000206868892000129498210000280995264000150181599000136462197000083439505000177583670000117918920000111792434000070223192000111805983000070949068000079056919000048029141,
  598435538000320207919000308270453000172447068000376821412000202187244000177091706000112141839000471483787000264250125000226537305000140928530000317807182000163973677000148676513000091283129000211104342000130835490000121640034000076794480000137931791000079745082000085963056000052868426,
  305733404000148660583000146368725000076763264000193632821000098917418000070806539000046216482000236604635000127977756000100479903000065746722000167719675000085452738000060520695000039268323000072755118000043830663000045462693000026804079000045876824000027160923000028748290000015356970,
  588959038000310314441000314762043000165826627000369198712000193923055000177399556000100296344000466150342000255951383000231944150000130989312000311089562000156801124000144939974000075802064000192873456000107363992000124032711000060797459000122833221000062551469000083796587000036207676,
  762437449000422509797000426292899000235316599000472055209000259523648000246022511000143309098000604484521000347490778000324064810000191753002000394093937000207905947000204550401000113292040000275282604000168394296000181274108000103346319000171238964000096906014000121220348000063814871,
  847575672000460833482000463093630000256636602000529064435000282479348000265895135000155489459000677368304000378680897000353881873000209224156000444446447000226597027000221366314000123495234000322853746000187186298000196897871000113575255000206818646000108567040000130828932000070058236,
  495733872000313007707000194328862000112744979000243909431000136236627000108089240000075385524000413436109000286038847000140616919000099358596000210486250000120095749000092379597000067052616000214847962000173823683000074603267000052155803000074850419000052146286000053293124000037657840,
  980965420000645300705000401115735000223495073000455302375000251561601000239534909000142869427000818607116000563053362000302918226000181152111000383530644000207970245000197387710000114279285000382596603000271979341000172245026000095713253000170157692000097174952000122349658000065252002,
  1212157688000802816597000532070247000304876371000573156076000325789079000317852851000191146647001006166941000693745767000411210870000252035372000478684011000265821234000265115247000156059671000482668489000346078511000239237006000144790980000225382211000135429150000164551064000095343392,
  1316477546000853720598000575453451000329899737000637764828000352061503000341190718000205129195001095617016000735758633000446440691000272540938000535532479000287165723000284783270000167694168000537984173000369326254000257688243000156835598000264992120000148636561000175658933000102463421,
  565653276000371153395000213783249000126621257000264026911000150501538000122550217000086110511000476907414000341076073000156213948000111983025000226835431000132964691000104202368000077101655000264334781000218083939000085141794000061059740000085251325000060856557000061772690000045130060,
  1140939936000778466629000439014046000247889680000505246761000287589795000265784682000160110508000961632968000684764468000333673808000202145422000426526896000240563979000219132191000129699502000463035873000339977784000192232440000109438283000199224385000119779223000137755272000076291955,
  1399903295000957293422000579557797000335414918000634112598000369248034000349140856000211405961001172824889000834050415000449943236000278229863000530851288000304801498000291083906000173972601000572689722000421284016000263481508000161274649000259606783000161721397000182248151000107654976,
  1518207569001018545413000630303791000366016693000706967366000401416275000377938319000229657238001270898737000881757077000488233297000300455380000591644761000328222802000312496857000186469416000632183742000446962328000283571143000174233834000301649434000176135942000194322168000115222302,
  593564513000393515644000222370327000132552735000272463055000156156108000127969725000089805958000502092059000361984420000163288609000117348994000233793058000138015929000108613531000080480745000283412751000234539752000090065676000064973232000089761853000064365739000064958703000047633662,
  1210290106000830205116000460083728000260321307000528313866000301732649000276077305000166483206001023005865000731232657000351201402000212593408000446052364000252934238000227329560000135024240000495669429000364925424000202927349000115247605000210359421000128128688000143395075000080002816,
  1482190635001017726288000605875041000350927224000662689306000386545639000361811240000219168002001245155384000887985263000471837228000291249362000554916895000319827785000301182187000180414063000609819724000449090607000276461447000168298521000272985264000171574586000188907496000111986268,
  1606764171001083401436000659906498000383918552000739123851000421185043000392796140000239099211001347414420000938364013000511805650000314452763000617682792000344331611000323422518000193364511000671353079000475976827000297444683000181759523000316162651000186627441000201416879000119781795,
  603760694000401377893000225744772000134764624000275686070000158259150000129975297000091171937000511028516000369145143000165926611000119216688000236311724000139766615000110137182000081616909000289881887000240071198000091745852000066287085000091300734000065544704000066029790000048472483,
  1236662650000848838157000469212951000265252182000537976445000307179552000280881541000169092803001046012100000747725888000358664925000216595157000454072916000257530686000231098149000137078439000507213614000373618189000206766640000117303505000214301801000131008043000145347052000081250061,
  1515960902001041704402000619235090000358902515000676682823000395068250000369514489000223991267001274584980000909232647000483051356000298040266000566709788000327201006000307551138000184534823000624901575000460546557000282798399000172339960000279386520000176509382000192720515000114854439,
  1643598906001109526529000675027920000393196484000755031480000431032621000401745900000244889660001379076329000961096745000524168795000322033786000630765746000352521521000330540573000198024026000687629000000488278378000304487526000186329764000323343514000192130379000205722727000123043774,
  608144030000404704736000227490555000135932049000277063121000159134064000130729010000091632254000514815809000372137887000167303266000120207397000237404238000140495151000110713686000081998900000292148910000241963593000092338862000066728155000091840695000065940771000066389848000048753519,
  1247313438000856030840000473355327000267472716000541900992000309256737000282848877000169992345001055194321000754012787000362033419000218389287000457325436000259253351000232665376000137771019000511522390000376586990000208302184000117996293000215861255000131975220000146192601000081669240,
  1529560781001050880382000625056357000362244815000682299307000398264155000372615417000225675049001286228356000917236735000487837124000300840939000571369811000329912647000310083036000185949880000630535264000464478493000285244314000173713844000281839100000178177957000194236708000115815816,
  1658596164001119659709000681699736000397154902000761458827000434779661000405383703000246979409001391737334000969769004000529521966000325225585000635998796000355602871000333423896000199695622000693820557000492587687000307276747000187949509000326154316000194056137000207476281000124193400]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct10 : sums tailCaps 1 32 = vector10 := by
  apply equalRows_eq
  decide +kernel

def vector11 : List ℕ := List.flatMap (unpack 24)
  [132138435000016111032000013763665000009001737000107871676000004407326000002207963000000000000000019217878000013877808000011137745000007692308000006674978000003703704000001818182000000000000000002952928000001265823000000813009000000000000000000636943000000000000000000000000000000000000,
  306772053000149407516000025178295000012255461000260838928000122850101000009208447000000552487000166027064000142660361000020290608000009542297000135709326000118985915000007812321000000000000000126312919000110763508000006285228000000000000000111870953000100000000000004761905000000000000,
  347857687000179592174000031140091000014935491000294949122000148498362000012886152000001778720000199241769000170867157000024390046000011490471000163607050000143495665000010315980000000900901000152575781000133619892000008205365000000473934000134840065000120383142000005991295000000000000,
  364728322000192544426000036462768000018635828000307694569000158710912000015960668000004088379000213651653000182793022000028993440000014848787000174560371000153040660000013052852000003077925000161163037000140567502000011039761000002433376000141690460000126289282000008021472000001639345,
  188956754000025642812000023118524000014353590000151749594000007999618000004806772000001204820000034494013000020141324000017086999000010855214000014466586000005416741000002765540000000000000000008446389000001961737000001285220000000000000000004464479000000000000000000000000000000000000,
  455126378000222576718000057889856000029627897000370811385000173059445000023747270000007005717000252122065000202715507000040966746000017843720000196904793000163178197000017015787000002439025000179057971000151069155000010827266000000990100000155303471000134096693000006872768000000000000,
  545714513000291259809000092317720000055200765000435250818000222130154000043107518000020601093000321474980000259566717000064285818000034784003000250986942000209327949000033589067000014734564000231096455000195633606000026515048000013073616000198514466000172078748000018754100000009090910,
  592859818000320223633000119310770000069252015000458250532000240084245000051144132000026681033000361433569000284385391000087563561000046177395000270769186000225893723000040766977000020409070000255143372000208370926000041229088000018436459000210750056000182551358000023917470000013416430,
  223298919000038864987000032961277000019953108000173666080000013485904000007776990000001871679000051396642000029742398000024773988000015333806000021629920000008276540000004464741000000000000000018000994000007410720000005755344000002857143000009000081000001886793000001123596000000000000,
  543470243000266957234000091757277000044628174000427452328000197821184000039374190000010803574000311254500000237475188000066834475000027844961000231212330000182259052000028059257000003650441000209946395000172062574000019921074000004980725000174308618000147918348000009067359000000000000,
  661022321000352674144000142808168000080335751000507139100000256836694000067244215000029759675000401102940000307044744000102466221000051682629000297914473000237148794000051773310000020599907000274589140000225286142000042977593000021813853000225661514000192584419000025257057000012742333,
  726966881000390034710000183445928000099581556000539657802000279111232000081593508000038039062000457516215000338811619000137914757000067250174000326259305000257547544000064756292000028214063000309044105000241254113000065752617000028960743000243550880000205287723000034488673000018181719,
  252322583000046338754000050611564000023628095000195046480000017047403000020969626000003087680000071159549000035144638000039288179000018239524000035686724000010531344000015290199000000800000000022665671000010095693000007996058000004238709000011170459000002864157000001751293000000000000,
  608805667000294613578000125250743000054723782000472308871000215258262000062282181000015145077000361079771000260084831000094012650000035412280000265048874000196807570000046844200000006737413000229646019000185698532000026728128000008432820000187580460000157745424000012358237000001408451,
  742679534000390556045000185699806000096178438000561280805000280290800000095093161000037025853000463982244000337883617000136971934000063594298000339616888000257038891000074784686000026263854000300675390000243308776000053147697000027379826000243183512000205801523000030627353000015813283,
  818015304000432496852000232812634000118287767000598945902000305190293000112891317000046786734000528082009000373042238000177700756000081107843000372115957000279344425000090503040000034802621000339682045000260789267000079202179000035300619000263671544000219554929000041673052000021743231,
  275561669000060475284000065712694000033043778000211207479000026231922000033139863000010588570000090618338000048125769000052963151000027138950000049047390000019031400000026432459000007988165000034385447000020132078000015903890000011237263000018979575000009625900000008265062000005882353,
  650910950000320432009000149858703000069517010000500110013000231948225000080433283000025984449000396249586000283041464000115482970000048616575000288401411000212056501000063178595000016848300000249533902000202001121000038311692000017946979000201171343000169215731000021440417000009230015,
  797775872000421694054000214968292000113887760000597573511000299911756000115800132000049482558000510076045000365180552000162148208000079063273000370320067000274866612000093320782000037794591000324437957000261857581000066561762000038099532000259182928000218896120000040902438000024533953,
  878605403000466039000000264982331000137380187000638456242000326093983000135230557000060011528000578664718000402104233000205144599000097471382000405393447000298047151000110260573000046776840000365555629000280175996000093908710000046400835000280787577000233120645000052674958000030706350,
  290783622000071446868000072347220000037203065000222764462000034651514000038327844000013816996000099176976000053820572000058897126000031062992000054844777000022811547000031109107000011083777000039397386000024308332000019347018000014217892000022360795000012513760000011052430000008401798,
  677430221000338278949000162458879000076667090000518954450000244853737000089280698000030828008000413657103000293869010000126571777000055048390000299802217000219093490000071121798000021371995000259461152000209147237000044574417000022236192000207950562000174196144000026117636000012594476,
  832709946000444581634000231501501000123823768000622350925000316336758000127221728000056183655000534212704000379869798000176525656000087814001000386445324000284576750000103471210000043911580000336457268000270168334000073963628000043016067000267237014000224624973000046262184000028254476,
  916457275000490542691000283074678000148204441000665038951000343515920000147597822000067269874000605109641000417972989000220758506000106859654000422893826000308435921000121134839000053273243000378553646000288913117000101880231000051496572000289336875000239055132000058341060000034522261,
  302833107000081112912000080677488000043986204000227566178000038184227000040762654000015500263000108664721000061495850000066743250000037591885000057596255000024709436000033291481000012663225000045962042000030236178000024949597000019388053000023700515000013648948000012148886000009391989,
  696222357000352613914000175027306000086326375000527435261000250861470000093773632000033751967000428614357000305271719000138048175000064003995000305341802000222783681000074979768000023904449000269319577000217447092000052483504000029024554000210921802000176405331000028214968000014168840,
  855370969000461261870000246127561000134892663000633358707000323815793000132939248000059923286000552291759000393108146000189717310000097941353000393983331000289376203000108339166000047111779000347488064000279196293000082589598000050277732000270801758000227183735000048682466000030013534,
  947505611000514619880000304934928000165808627000676905150000351484050000153747378000071242041000631174238000438299849000240914575000123301950000431101352000313589822000126331649000056629759000396130033000303899400000116367155000064136373000293202496000241772540000060907652000036327416,
  307699005000084756444000083940890000046490360000229679314000039608138000041835297000016190298000112562425000064438740000069770453000039990307000058981811000025568394000034260984000013307606000048534256000032437163000027056891000021234426000024390188000014155399000012657933000009769156,
  704096819000358288161000180108479000090023094000531183674000253341128000095771777000034988329000434964185000309855875000142613615000067402624000307998644000224432620000076711486000024979323000273288317000220655957000055520420000031518214000212313818000177377143000029166217000014812914,
  865318631000468176219000252360249000139365743000638505466000327087777000135708151000061672067000560305662000398713688000195202079000102012005000397744199000291670790000110678826000048637991000352294808000282949593000086116582000053145054000272721150000228484709000049950186000030905800,
  960534067000524176799000313732113000172555723000682525805000355038196000156757753000073134370000642041738000446388584000248831633000129558379000435208395000316080409000128855777000058268349000403231695000309713273000121910313000068846615000295298872000243174609000062270112000037272738]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct11 : sums tailCaps 64 1 = vector11 := by
  apply equalRows_eq
  decide +kernel

def vector12 : List ℕ := List.flatMap (unpack 24)
  [32167330000022175227000020346041000014784617000020187678000014640883000014539466000010805705000019322076000011362197000011365065000006848410000011302049000006830564000006889638000003792160000010597231000006597690000006650072000003760644000006626693000003790525000003900330000001587302,
  77459244000055318844000053304644000040602888000038907670000027321158000027012618000020325508000058211018000039759868000039976052000029304741000026079729000016468136000016424441000010884064000033415190000024205141000024136946000018309969000012507973000007182216000007247690000003913159,
  106539489000070213152000072635353000050973713000057107299000035218535000038781712000025734977000083399554000052779193000056929143000038522204000041744595000023242553000026571212000015612436000043633029000031788062000031642724000024301156000017520771000010880984000010859237000007004973,
  115481940000074655072000078391626000053850858000062568410000037563391000042412925000027247627000090731718000056393014000061771406000040984148000046262725000025171773000029590632000016896294000046350800000033715042000033506589000025699400000018849488000011789127000011711891000007635838,
  123785847000062499464000079646345000033711662000056737391000034358219000038706265000021282983000100782888000044354066000064291677000021222648000041989318000022067932000026578662000010693412000064567810000023178743000045053356000011342046000025634442000012102687000015877127000004279309,
  233387442000133624915000151946193000081674568000108623030000067154340000069510655000041221936000191693274000104002474000125980449000062519678000081862245000047413209000050660293000026141480000116234143000056794996000082883682000036688571000044022309000022703880000027207896000010808345,
  318303549000188671567000196427327000108624158000151413512000090814436000097596430000058037855000266337419000153235131000164425734000086016376000118096335000067500800000074690107000040746511000153219562000084867974000097754116000046909765000055226585000029850034000034339170000016298600,
  349538634000209646595000213153260000119524962000167838726000100822359000108977038000065476360000293380074000171634267000178843263000095583176000132116845000076151381000084497764000047314223000165417009000093838291000103641205000051239607000060483461000033408098000037727050000018922532,
  313506360000221772160000242166395000172341056000207005707000168740163000172318382000142093276000263549240000179828044000203853404000139146868000172660068000138805293000142915308000115698857000088029690000032328656000061394365000016379040000035439644000017331226000022260456000007168741,
  501386957000351569033000370844422000265355114000314235573000245163103000244603768000197154487000421316667000290030029000314063434000219563581000260166375000202067177000203192779000162027197000164868238000082008206000115685585000053026420000069089133000037957836000043829952000021291825,
  624801573000434625884000437056984000307994783000378980535000284425440000287968477000225446946000529085228000363523505000371049631000256507610000314934746000235266143000240532247000186635317000217465169000121135112000136913520000067108837000086542080000048704467000054784572000029071447,
  671007572000465725331000462517902000324698152000403231314000299749803000304690420000236785422000568027578000390118829000392290097000270658266000335184674000248357917000254796387000196617357000234826288000133709972000145320409000073194592000094331007000053918596000059822342000032893345,
  389598227000283621847000303810358000223996504000265072075000219280600000221286441000186014919000329155901000232805721000257052008000183421352000223312304000182934553000185733677000154159556000101747510000039607687000071040863000021280825000042707332000022234022000027467331000010892492,
  620143342000444627767000463558403000341038021000397435791000314182931000311818390000255493335000523786908000370327112000394477906000285203075000332272048000262171168000261794942000213151324000195290604000101416629000137464926000067417865000083424301000047521688000053700597000028509959,
  769877206000546605035000546416327000396002726000473752743000361438478000362689992000289080806000654007843000460024685000465818105000332798503000396355090000301693215000305148469000241865366000260624172000150523077000166589112000087675167000104820713000060666573000066727840000037369919,
  826675528000585323242000577716888000416830694000503325221000380630845000382056636000302278571000701852694000493134343000491895755000350405482000421040923000318108699000321535993000253366696000283027698000167108525000177476834000095709244000115048694000067743419000072572941000041729972,
  423143645000306950065000327344260000242832112000289660747000237302949000238529375000201067146000358362442000252672798000277291052000199507347000244960328000198580104000200707616000167296393000110707383000042454486000075140652000023117402000048331055000024043045000029343179000012153036,
  678379434000485709940000503697881000372528316000437284458000343285890000339457219000278756055000573504640000405145131000428915396000312452553000366468036000286944054000285644786000233475779000212673861000109753098000147024954000073328905000093151797000051678784000057816544000031380736,
  843147277000596778015000596532162000433241457000520410194000394934695000394738170000315155134000715120603000502468352000507589114000364936433000436058062000329901717000332592607000264379437000284315867000163080842000180082455000096090281000117066012000066085110000072237899000040775886,
  911867157000645052714000631113486000456026011000552890204000416131251000415556350000329292773000767467730000538671740000536157182000384163387000463147838000347993590000350153123000276629990000309127851000181322140000192254750000104941852000128515832000073955432000078577052000045382889,
  438665634000316445066000338514927000250301432000299212799000244217137000245106946000206699081000370036048000260575202000285283398000205702864000253284019000204564277000206395437000172177846000114411524000043863758000076904368000023960550000050549482000024829690000030100433000012579648,
  711192702000504410459000523435879000386433934000458507195000356002595000351532914000288901285000600160030000420987909000444043955000324369311000385234958000297910051000296159789000242405571000225518270000115066487000152324848000077040546000101872590000054725634000060757615000033651802,
  883642326000619636316000620681133000449758418000545637759000409730726000408948847000326714286000747858623000521781270000525991603000379044443000458258165000342559533000344900192000274478317000300813158000170393289000187194761000101039557000127803391000069946725000076027192000043567281,
  957549582000671593371000657019365000473486306000579887925000431864343000430670117000341323312000802692109000559399906000555896126000399029040000486847974000361432925000363212395000287114122000326886529000189392962000199987871000110293017000139989097000078210671000082662772000048344414,
  445934341000321037442000342762665000252883069000304098705000247737082000247701892000208625425000375863235000264529788000288384543000207802551000257655746000207698763000208634635000173809899000117203827000045414606000077814967000024246277000052634173000026067397000030635946000012723996,
  726173749000512988444000531573182000391441372000468382656000361917653000356575994000292433190000612325560000428220984000450256729000328591114000393998135000303099796000300508135000245460118000231850513000118237823000154565464000078324819000106470259000056946533000062104370000034413970,
  902150923000630184040000630820535000455930035000557415004000416692340000415014114000330891336000762817485000530645400000533725755000384251508000468650952000348625658000350115485000278083044000308712083000174472772000190248132000102880909000133310953000072618618000077803438000044620535,
  978290368000683610281000668059177000480117084000592505551000439293283000437180973000345757961000818898331000568935856000564340641000404612643000497954726000367893992000368802908000290936402000335334906000193806112000203322327000112318179000145822125000081070176000084587171000049493829,
  448755960000322830427000344401338000253908815000305962728000249063277000248706757000209375412000377970060000265942991000289497475000208542499000259180017000208774609000209402925000174355552000118177733000045949274000078132033000024343080000053340702000026481506000030815966000012772827,
  734864144000518929710000537343508000395772963000474608964000366476519000360763982000295906683000619405359000433164168000454871731000332199242000399317020000306964734000304023723000248369022000234363826000119458613000155544062000078831673000108140100000057741214000062587669000034669742,
  912920802000637488672000637980876000461230519000564899089000422137679000420054107000335034144000771605241000536737753000539473887000388687948000475045530000353244214000354357798000281565958000311883505000176042288000191588148000103597011000135322940000073581178000078442052000044974281,
  990093054000691613622000675728107000485724490000600457520000445039576000442514818000350102441000828340313000575429501000570500719000409307726000504742754000372769323000373291339000294593133000338757678000195525130000204802495000113121779000147977815000082119856000085298104000049897742]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct12 : sums tailCaps 1 64 = vector12 := by
  apply equalRows_eq
  decide +kernel

def vector13 : List ℕ := List.flatMap (unpack 24)
  [13737764000008376904000002491840000000243310000001701486000000196464000000141844000000000000000012623350000007733596000002021722000000000000000001299352000000000000000000000000000000000000000010100562000006666667000001694916000000000000000001075269000000000000000000000000000000000000,
  25384332000012704249000008854855000001708023000005226966000001538416000001862821000000854701000020754613000010525175000005942445000000389106000002832475000000305811000000214133000000000000000012610313000008170359000002157816000000000000000001392678000000000000000000000000000000000000,
  35663183000018864345000014594445000005615510000011283993000005173691000005314834000003548412000029332388000015736975000010642905000003621116000007812768000003285010000002929704000002127660000015075110000009786472000003359990000000680273000002374766000000507615000000336701000000000000,
  40233963000021570838000016733941000006948702000013462039000006351784000006370165000004256824000033266752000018076498000012415689000004724506000009628300000004247427000003759941000002687061000016699971000010735396000003883737000000896521000002916400000000675939000000454118000000000000,
  31919364000021496885000012693298000007887934000010878694000007169491000006525843000005263158000020929754000012685916000004598368000000970874000003254730000000689656000000436682000000000000000014334616000009221116000002490835000000000000000001620608000000000000000000000000000000000000,
  199610871000160803534000150349298000129232463000029337154000014080944000011877157000007620137000164089170000132044678000121646576000104870032000016604875000004430386000002243703000000000000000029484011000016183006000007093740000002702703000009027413000001492538000000787402000000000000,
  251910527000198748174000188702772000159110814000046428116000022140609000020922248000011890201000209002331000164502318000154597469000130376811000030974748000010809086000009636388000003088770000038632609000019653301000012432059000004293748000014604659000002585930000003920027000000000000,
  271419089000211583366000200621723000167017310000054010590000025561311000025385288000013742833000223470927000174266274000163908707000137129477000036493474000013591746000012579782000004591427000043079706000021980838000014635799000005286475000016891931000003431325000005115443000000404859,
  53129132000027164786000022947775000011008126000020173513000010021134000013779952000007337033000037662540000015050794000011593440000001471491000009510353000001064260000005259717000000000000000026182565000010158881000007184088000000000000000006163816000000000000000004000000000000000000,
  289422608000217796976000214313309000175871953000051416046000020783559000026033060000010917971000235473134000177691369000171293488000142720941000030087510000007388750000009529976000000534760000048833776000019659996000014620297000003876084000017291108000002208870000006006856000000000000,
  365426353000272484506000270415520000219058662000077533392000033841525000041072082000018515393000298506747000222997161000217613973000178428747000050252928000016715744000020312503000005298165000063195700000025421985000023300011000006992473000026118741000004687269000011381473000001030928,
  394522049000291901163000288647116000231391788000089296125000039725317000048359678000021962236000320080528000237762700000231729909000188794204000058691059000021359451000025078399000007950315000070430892000029415013000027193887000009054394000029811448000006322636000013412466000001877227,
  66092264000033295367000030002016000014937175000027088290000013656032000018663299000009985546000048387171000019558775000017106576000004154243000014921832000003510007000008980863000001639345000031860794000011624689000009724930000000591716000008495511000000448431000005635449000000000000,
  350400064000263048881000260826022000213741270000083725980000044764549000051981144000031285707000288125973000217792658000211591611000176634489000058096756000029124082000032080773000019129160000076055740000039456934000035069780000020635380000037611414000018431845000023281411000014285715,
  452433265000329548408000337612417000265692359000127224138000063685864000081917789000043695057000373352155000273202498000275534552000219813494000093042662000043428152000055591530000028036824000097619777000050745515000048657326000027628648000051212888000024687510000032652267000018700245,
  489201412000352916572000361335929000280597925000143798627000071545961000092994753000048538732000401120873000291132779000294214994000232369484000105380198000049666246000063481828000031869140000107201380000056418664000054068374000030807793000056311741000027343221000035729326000020332481,
  73129475000036991960000033419809000016771775000031398844000016090863000020994308000011154752000053949219000022411894000019773779000005463150000018183916000005344874000010772355000002413585000034169097000012381104000010804653000000920017000009479062000000706017000006260663000000000000,
  377771115000282415583000279615675000228171616000098728129000055217598000062554145000038915877000311279251000234827763000227697394000189527986000070683504000038501679000041088629000026050169000087480464000047613365000043263438000027194436000045541574000024619615000029668407000019408631,
  490866376000354584478000364502959000283918276000149325527000077060030000098070549000053341849000405745516000294946226000298391199000235838845000111539072000055212675000069225803000036594209000112522826000061570907000058972910000035872408000061299228000032606366000040539824000025075946,
  531638460000380339095000390924337000300361269000168100201000085964057000110635183000058785459000436737271000314795833000319266381000249667502000125639084000062273320000078298739000040894589000123253650000068023321000065035139000039525728000067078485000035719944000044023025000027005148,
  81979670000043753871000036751655000019091843000037731375000021272504000023007400000012637168000061662034000028326074000022713744000007500801000023673528000009884344000012552017000003729028000036724235000013892248000012477977000002017362000011004426000001761328000007414767000000869566,
  396629448000296685233000289608666000235819583000110872539000064714355000068368449000043367685000327470567000247385465000236352370000196413526000081136555000046985703000046129327000030150817000093810919000052081451000047790480000030723387000049826637000027990700000033063171000022251747,
  514662481000371395190000377891707000293160157000164615117000087960199000106181360000058685160000426059407000309607695000309885937000244047029000124623142000064865662000076183711000041428459000120449647000067103378000064498646000040075137000066585060000036664339000044650626000028406655,
  557295676000398208387000405482004000310252024000184416237000097344723000119366141000064385086000458568792000330311477000331714572000258410854000139561019000072308791000085753287000045930133000131761087000073876698000070867532000043916318000072710318000039959810000048319620000030452151,
  85933284000046549195000038424107000020228650000040477719000023331009000023989950000013350646000064998097000030703429000024129630000008466769000026022967000011678407000013421206000004377770000037907344000014645852000013277215000002577333000011746359000002302986000007983800000001325812,
  406588884000304094490000295622386000240469332000117593714000069915040000072299198000046530042000336137306000253983722000241687406000200664089000087085053000051737463000049710518000033149344000098112101000055406246000051093440000033450251000053029858000030646823000035713956000024551150,
  527519598000380507583000385960127000299023771000173048990000094109037000111366189000062522032000437003567000317498591000316820207000249189861000132033332000070449764000080853943000045021217000125749875000071162251000068500814000043331093000070480348000039846279000047830347000031111177,
  571123871000407893422000414173287000316489154000193375754000103775656000124879214000068391866000470245177000338626221000339119379000263830491000147386396000078116519000090686057000049662451000137362795000078125010000075051528000047298209000076798882000043264139000051621677000033245055,
  100496463000048145411000050930864000020949710000053261575000024427640000035074801000013741960000079073088000032115929000036310192000009104594000038437193000012660741000024262154000004733572000049474595000015317789000023667989000002949524000022055196000002730581000017318512000001526462,
  426448153000307753954000312376834000242719945000134365527000072324040000086723174000047897553000355028736000257250222000257841034000202702408000103248003000053931374000063719065000034418861000113140135000057152447000064474159000034678063000066298170000031923321000047664529000025449796,
  549276806000384990832000404154348000301851719000191005933000096936891000126716928000064163427000457497538000321412440000334211817000251671802000149259621000073006389000095707181000046527379000141686146000073216040000082614763000044770775000084425192000041334833000060348519000032163419,
  593463847000412660261000432759208000319495573000211659304000106732296000140451284000070102092000491215759000342760885000356837269000266450632000164890232000080776313000105730755000051223687000153555357000080278764000089346403000048800184000090912861000044809685000064264386000034330834]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct13 : sums tailCaps 128 1 = vector13 := by
  apply equalRows_eq
  decide +kernel

def vector14 : List ℕ := List.flatMap (unpack 24)
  [32915189000013357360000023682660000007198335000024239784000007979096000017516325000003269932000027068315000010380243000019436281000005218500000019992265000005926862000014305887000001838067000004833995000003073914000003044964000001784759000003012443000001777671000001780599000000787402,
  96796627000063862275000040006769000015246288000075014884000048695490000027564873000006803271000048462261000021754701000032862711000011226177000033655989000012266059000023094358000004681495000015724528000008921317000009627429000004813682000009758228000004996380000005704605000001914387,
  116197555000077920813000047523362000019431498000088635771000059061610000031654974000008896178000057422771000026751999000038626357000014255180000039009322000015328091000026623209000006546072000020249428000011694227000012497796000006619211000012612575000006814138000007630237000003141918,
  170664488000127682128000094855026000063135146000136582401000103370653000073927402000048276607000108594147000073694746000084627010000056879107000084338268000057346322000067971968000045158219000063631369000051945441000051868276000043435542000051527457000043153574000043371484000036727009,
  65362018000030271317000042333988000015420684000043464660000016467597000029309378000007455774000052598976000022879260000035226194000011958722000036173849000012932863000024256304000005012471000015552737000009077367000009238053000004952825000009307139000004986329000005130170000002110967,
  185944808000118038890000083801345000038164588000127831809000082618341000054489859000021114075000108815396000054265762000067828767000029513623000067675920000030848976000045418908000015896692000041889268000021603115000023517283000011622892000022503428000011892560000012981814000005183739,
  234811309000152487954000107269795000053140575000157140610000105005545000066455520000029110581000140354297000074718382000086751980000041830575000084521829000042579641000055716449000023009387000058831172000032430082000033165008000018026311000032151653000019039236000018517741000009341516,
  315385678000223960966000175191986000114490252000225377841000166995023000125534481000083423568000214947552000141623769000151919857000101351640000148431096000101140898000113004442000076108846000120004405000088328411000087586499000068474567000085925807000068968315000067264049000055020288,
  103475063000058835390000059184870000026509766000067220005000034146321000037520448000012039133000085784913000048304785000049657988000021727803000057351723000029175391000031011891000008881227000036196625000026408693000016602530000010635651000022640301000016300234000007367815000003479373,
  262626068000170462096000118664028000060105272000175757735000116046562000073357048000032566319000170574858000096071030000096634453000047951113000105960062000057070312000060733234000025120365000078277953000047293893000037768279000021436547000045080531000028447690000018685820000008854034,
  330382073000217255579000151386463000080896586000216260028000146187795000090263959000043779525000217287901000126328317000123201963000065178454000131712059000074869955000075160609000034962700000102821020000062781587000051288018000030336140000059159677000038541814000026219680000014442762,
  425398019000298836719000228521346000149720880000295093655000215757146000156221734000103905703000304642929000202366680000196773289000131707717000205117055000140391066000138828609000093588113000171697511000125060220000111706319000086003829000118792910000093547141000079678069000064347921,
  124595704000073077802000070493364000033425667000078896739000042343500000042374153000014967671000102193182000059522006000058206772000026831169000067057593000036405223000035063958000011483637000045406272000033804316000020626834000013745683000028604029000021261328000009270002000004954552,
  305837477000198012764000140572363000073148886000199970770000131998233000083992156000038826937000203787332000116722399000113644806000057810315000124854209000069441200000069590052000030412062000096662722000059631896000046010602000026805280000056159041000036068380000022832464000011498218,
  385568817000252166652000179263433000097705075000247733340000166567286000104262882000052112432000260232954000152848965000145114361000078119522000156478224000090712211000086806277000041941907000125300691000077609618000061667021000036989778000072541795000047568105000031456431000017706092,
  487971563000338313256000261096382000169720688000331290923000239297252000173137356000114518703000353918276000232827547000222775894000147472423000234023454000159043490000153101163000102656948000197425844000142398891000124468373000094585570000134512441000104453432000086692892000069084994,
  167513767000106740384000106058875000061788160000086868436000048190971000047006067000018608980000139723237000088828016000089453448000051582273000074148105000041785561000039289348000014927473000055936054000039381259000027910347000017199859000033621610000025290313000012225057000007583585,
  367682051000245301936000189241509000111386232000216109417000143650103000093573049000046205284000256833766000157047760000156057967000090965612000138385805000079283425000078080467000037094808000112514582000068003649000056375015000031830396000063942199000041768173000027279611000015134852,
  455689001000304259593000233186954000139037852000268457413000180610366000116613398000060853343000320174193000197123737000192067580000113878409000173872856000102472912000097731993000049757881000144142597000087246299000074013454000042710115000082233515000053998747000037190313000021714812,
  562232857000392883196000317776292000212761433000354329762000254774116000186937305000124227196000417383967000279205820000272117698000184699962000253413789000172037181000165305323000111321418000217953965000153058109000138051018000101038855000145279787000111600006000093241201000073634225,
  183174516000118591360000118777375000071616894000090355705000050495977000049132856000020025585000153251350000099064667000100531751000060124257000077141956000043848971000041151872000016235911000059748682000041430122000030504617000018444107000035442630000026710610000013268622000008463145,
  392693344000263580707000208395984000125710761000223942155000148755166000098344744000049264615000278265920000172687997000172729845000103423074000144967938000083613438000082239598000039835285000119704672000072216990000061078221000034432929000067432095000044275555000029220603000016606673,
  488777257000328798387000255647446000155620144000282022833000190267108000123232604000065087099000348342446000217982755000211112812000127818415000185216474000110549610000103031501000053064126000155808792000095068715000079865786000045948156000089159924000059340881000039685017000023399106,
  598048661000419320413000341607207000230241754000369682948000265742204000194306864000128980712000447808628000301633551000292224692000199297679000266228616000181191687000171143173000114970763000230993363000161905101000144464714000104624199000153191941000117721290000096054972000075525980,
  190299172000124085024000124169691000075852866000092608681000052164925000050682658000021203918000159402733000103834593000105235753000063809450000079091878000045318312000042497817000017273312000061446664000042399090000031609977000019008472000036245833000027293304000013687858000008757404,
  404435767000272236960000216504660000131829763000228239953000151697873000101079034000051208051000288316046000180131819000179732579000108704416000148581758000086090061000084569107000041499890000123162088000074342309000063008901000035498637000068937328000045258413000029965839000017099854,
  505344581000341368570000265132016000162653451000288511552000194895403000126731473000067522420000362631065000228899627000219124592000133727227000190630886000114399413000105858473000055000711000162348891000099815581000082285276000047284904000091911462000061324656000040667280000024004996,
  616152931000433001233000351712699000237657007000376937853000270897571000198154622000131632495000463411113000313509838000300723888000205493701000272267695000185469656000174230683000117058440000238407232000167322779000147150998000106111179000156353052000120001200000097191428000076217033,
  192892946000126033741000126052933000077310697000093435393000052763646000051237559000021622428000161603927000105495282000106847183000065052678000079777654000045820429000042955872000017619932000062055905000042729971000031984688000019197376000036519039000027488307000013828364000008855848,
  409143993000275644616000219502544000134027953000230127594000153007386000102138796000051941517000292250411000182983616000182263968000110558063000150110085000087140173000085442945000042100339000124462661000075116923000063704883000035876358000069483750000045604193000030227581000017265108,
  512074089000346370673000268812221000165331513000291415064000196969576000128207433000068554277000368316653000233154910000222183844000135944954000193000114000116085429000107047248000055819398000164888943000101620174000083277958000047868851000093026808000062117208000041117778000024307010,
  623737890000438657246000355864535000240695581000380371117000273383088000199970579000132939650000469825114000318328597000304173648000208010374000275081037000187503921000175703076000118107739000241301440000169394859000148271616000106777644000157647520000120924156000097724080000076574874]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct14 : sums tailCaps 1 128 = vector14 := by
  apply equalRows_eq
  decide +kernel

def vector15 : List ℕ := List.flatMap (unpack 24)
  [1630969000000835086000000682972000000353357000000562536000000262468000000173311000000000000000000543909000000134229000000094967000000000000000000077460000000000000000000000000000000000000000000045978000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  10439035000003232943000006416104000001350966000002422028000000923405000000570683000000000000000007562129000001814143000004889051000000775194000001465219000000502513000000294986000000000000000000668240000000217865000000147276000000000000000000117786000000000000000000000000000000000000,
  23753038000012703492000015888513000007861561000005648111000002915613000001494646000000103200000019753935000010647868000013750583000007005188000004367919000002308862000001067010000000000000000009353102000007540614000006417627000005263158000002332084000001449276000000591716000000000000,
  29218551000015205926000018739995000009531550000007214630000003663502000002363597000000325509000024479488000012867848000016268160000008540232000005658677000002936587000001760759000000161551000011370612000009186769000007829016000006405156000002913562000001812179000000763565000000000000,
  16209711000009817692000004589168000000544619000011327205000007133071000002945671000000000000000011311634000007722286000001793525000000000000000007829894000005882353000000990100000000000000000001368814000000578035000000327869000000000000000000245701000000000000000000000000000000000000,
  34795871000016432006000014926088000002605739000017265249000009909433000004433860000000208769000025354164000012121203000009596298000001144827000011882089000007819014000001646838000000000000000003791120000001037068000001227846000000000000000000781317000000000000000000000000000000000000,
  58099330000031822220000030026999000012617530000024764327000014221336000006755712000001061046000045155551000025493448000022767471000010184682000017824051000011121686000003291507000000371748000016425158000011220615000010055039000007193291000004089529000002071451000000887091000000000000,
  70923944000039036875000037324655000017717012000030815207000018051112000010523715000003618452000056024656000031826086000029139597000014766803000022821859000014426604000006524760000002598678000021371682000015024642000013334872000009858429000006366605000003626455000002115655000000840337,
  24952767000014242071000007312595000001481342000016696730000010226648000004596169000000540541000017329792000010814119000002824627000000228833000011315127000008020758000001442834000000000000000002842906000000867708000000507237000000000000000000385306000000000000000000000000000000000000,
  71701763000043985212000023392539000007050941000027808182000016532969000009022020000002915365000056696128000036405873000014873582000003900985000019289018000012669709000004283455000001694916000022817219000016510609000002589875000000418411000001756513000000303952000000196464000000000000,
  106402346000067499439000042210333000019213658000038500391000022457523000012801745000004532560000086335180000057006448000030889370000014644768000027629911000017135682000006945957000002605380000041770628000031757103000012677664000008383829000005872751000002681054000001249326000000000000,
  124109665000078023082000051778381000025909557000046837106000027780220000017995151000008148236000101314654000066226194000039149181000020607300000034445667000021671415000011373169000005748370000048982713000037280532000016833237000011716218000008968419000004783964000002970737000001235525,
  35407125000021517196000012488990000004802745000020704151000012641089000005861755000000814443000025318633000016351393000007138185000003147424000014487839000009982001000002190548000000000000000008072346000004766974000003707782000002439025000002094409000001052632000000492611000000000000,
  97923714000063768769000035067861000015162976000037734809000023322832000014464985000006437210000075817410000050595082000022213708000008616825000025029865000016110561000006345087000002405026000035214722000026436105000006982985000003566079000004224832000001735141000000902130000000000000,
  139053764000091669904000056978943000029230668000051253524000030892152000020041630000009120815000110422481000074537883000040313186000020529526000035228616000021498196000010066417000003819226000057012924000043913683000017995697000012177017000009036278000004538336000002301380000000238664,
  162531320000106865033000068197641000037090696000063576372000039575035000026122701000013366525000130560293000088018998000049902379000027438373000045645985000029127353000015167543000007436498000067883558000052690486000022786479000016026033000014793019000009053205000004280998000001685713,
  40640266000025160861000015244103000006631484000023047997000014190630000006818671000001300155000029198190000019036379000009362381000004667763000016262499000011139479000002892854000000321544000010296993000006382032000005045409000003409515000002898700000001528981000000746022000000000000,
  120246024000079766314000050265586000025800189000044894733000027500287000019103268000008951777000094023383000063327823000034713786000017076125000030305483000018800528000009658303000003833377000043458638000031099875000011717823000005560249000007386796000003105503000003001035000000671141,
  168400894000111715758000077293841000042597833000062044393000036609301000027520637000012745572000133425645000090633997000056053697000031212484000042439371000025363969000014745493000006090486000067089455000049633806000023732524000014610066000012939261000006269009000004933426000001180119,
  195049697000129094891000090035123000051326498000076367611000046668523000034403059000017379563000156120983000106067617000066722754000038850024000054423337000034244954000020322949000010025849000079491292000059603863000028959930000018701669000019748047000011657908000007111284000002745960,
  43729805000027209162000016687195000007532521000024346900000014942774000007327078000001549734000031685626000020671063000010545176000005416251000017294717000011716933000003275970000000497931000011697577000007296967000005641506000003774385000003357471000001722212000000856299000000000000,
  131156286000087125479000056990518000030405990000049027543000029764860000021418726000010312892000102956903000069227790000040194213000020712091000033520333000020424682000011411433000004761366000047410623000033400713000013743927000006467795000008911510000003775582000003882028000000999131,
  182687384000120902412000086371113000048396016000067885187000039645748000031050838000014631678000144808281000098032168000063142438000035803229000046712567000027589530000017177504000007421335000071964685000052463183000026275701000015755131000014894562000007151144000006100450000001636255,
  210789312000139240709000099827734000057523044000083039932000050259157000038277597000019440159000168659335000114283740000074319076000043749541000059344591000036957464000022971998000011494873000085012075000062915683000031705623000019953394000022108142000012857306000008373604000003252622,
  45692634000028463277000017820512000008218613000025425233000015583682000007962123000001905261000033361967000021744264000011538156000006028139000018230087000012275104000003834519000000818978000012581664000007913322000006145487000004139528000003802992000002025147000001125152000000211417,
  137191158000091324949000060461114000032730357000052085342000031755522000022955510000011227285000108103400000072801123000043130623000022654357000036120648000022110621000012686617000005503206000049840771000035090461000014982777000007232702000010169913000004646730000004496070000001391670,
  190464782000126145365000090922927000051321969000071891357000042151290000033121532000015794195000151300283000102483462000066863589000038233737000049984890000029694223000018775098000008344749000075011439000054577222000027845839000016717816000016463835000008220461000006857606000002091434,
  219285503000144949332000104733881000060664824000087470934000053041314000040527521000020706376000175706866000119105198000078279714000046326965000062931198000039276907000024668948000012476338000088354098000065247531000033382403000020977788000023853504000014060284000009174464000003729729,
  47323523000029539534000018687290000008867549000026264838000016208836000008575315000002381873000034779089000022668917000012289816000006597990000018956592000012821358000004373897000001244989000013155217000008197063000006388937000004321939000004024544000002185446000001272313000000333677,
  140982636000093934192000062627831000034313228000053971040000033119314000024151899000012124235000111379136000075037649000045005063000024022083000037754154000023300795000013727883000006289366000051301006000035948628000015712792000007708545000010873326000005154655000004914974000001704280,
  195121810000129284688000093631926000053222209000074229606000043783760000034586518000016841496000155264373000105163203000069158637000039864784000051957815000031105965000020003851000009250889000076801562000055644080000028766014000017301386000017328396000008834696000007362843000002452757,
  224295730000148299142000107633558000062665984000090013548000054790964000042098901000021804405000179949631000121951049000080716314000048029701000065061197000040779081000025971165000013414563000090295449000066402594000034377187000021591092000024811065000014727920000009722087000004104295]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct15 : sums tailCaps 256 1 = vector15 := by
  apply equalRows_eq
  decide +kernel

def vector16 : List ℕ := List.flatMap (unpack 24)
  [14487556000005973340000006690323000002913776000008303519000002932092000003030312000001470039000012756428000004856816000005573148000002150507000007179066000002176627000002275912000000905622000007936055000002373773000002914414000000871496000004302234000000863904000000856621000000392157,
  37369408000022948549000023205032000016004775000025038640000015909493000015950786000012183787000021933868000009920635000010448905000004735801000012376012000004767251000004919141000002229593000013061485000004942961000005623253000002184711000007288389000002188533000002224150000000947183,
  46963913000029823206000029655725000021149460000031793765000020975284000020939623000016368393000027981393000013871182000014084422000007429108000016315461000007424658000007541546000004316030000015250654000006186490000006869396000002989562000008569154000002983627000003012267000001506717,
  52271864000033838996000032834506000023646259000035360610000023832787000023056168000018180829000032271862000017067645000016562767000009339441000019131716000009655233000009127516000005672863000017255689000007558709000008260393000004027272000009890134000004002681000004008433000002385109,
  35800629000020131748000020282046000012616867000017686611000008355344000007685845000004360302000028487199000014873839000015731359000009203756000013606541000005222376000005349223000002439666000014415486000005401631000006122506000002363338000007964634000002351318000002350334000001048512,
  222298715000056512306000178747920000036597979000174500157000031966862000145713674000021336479000191344437000033424573000154709242000017960677000151206091000013822462000126648730000006188641000147727319000015806554000122093975000006466528000123470444000006994294000105394746000002544033,
  272786546000071567849000218095968000046648224000213691869000041877354000178677771000028617931000234142893000043795508000188986824000024315539000185377312000020106831000155514367000010445778000178401266000020448742000147853362000009056397000149092211000009681210000127784133000004149095,
  290655894000080073267000230542029000051738506000225539233000046972988000187293068000031683691000249513029000050704848000199929620000028357068000195766446000024173625000163144994000012826818000187583040000023212571000155286246000010975098000155938617000011585781000133586449000005651777,
  51917847000029507345000030553050000018384612000025560110000012755357000012079678000006611498000041664602000022291455000024180152000013773509000019955390000008521486000008908066000004087294000020707104000008706670000009724031000004069780000011771172000004126432000004363070000001715578,
  302270020000076795664000241385256000048590587000234273438000042469954000194652282000027064278000263147668000048823588000211908396000026613353000205854267000021188726000172118518000009773840000199576503000023466868000165219519000010190333000166545377000010962524000142416488000004219047,
  380250444000105971990000298553669000065920686000295011413000063264162000242068799000039756705000330163313000071365773000262588132000039352346000259609462000036951647000214512034000018874044000245159986000033838553000203613928000017289597000204703854000018142459000175808846000009598580,
  408168670000119909375000317760141000074198753000313350572000071584122000254951876000044449647000353765874000082433119000279131832000045670302000275831284000043841027000226115863000022706939000259095179000038464542000214858998000020513243000215198676000021367627000184621899000012043918,
  63613006000036573286000037465266000023156613000032599582000017009563000016260244000009698988000051415843000028103060000029953852000017754610000025852971000012038659000012462197000006717854000024036775000010537692000011628633000005182424000013723094000005249896000005550152000002389086,
  344979763000094759326000269819320000058165951000265293405000054157261000215949300000033089676000300908162000063655670000237531134000034413680000233719809000030856264000191692988000014705230000220774264000028524538000182129103000013257001000183302555000014081876000156523121000006242397,
  435955392000130921295000334662160000078898937000335667417000080085055000269122158000048167659000379172603000092151488000295067042000050097415000296038235000051052351000239313759000025911412000272725301000041442051000225416809000022230834000226471147000023117966000193927551000013113651,
  468725300000147517686000356960009000088691597000357145829000090034842000283988548000053707557000406626931000105168368000314041550000057424591000314892627000059223156000252587928000030369493000288815302000046897319000238262046000026006312000238539550000026897948000203959676000015937900,
  70531869000040641900000041750774000025826277000036898190000019506625000019079818000011484540000056985078000031504283000033416450000020084250000029329972000014212105000014721088000008317241000026323525000012015540000013110623000006223774000015188544000006280959000006584521000003189840,
  365480628000104763167000282874217000063502953000279611040000060625365000225348255000036388495000318592026000072109077000248943268000038969188000246253568000036428556000199994764000017548242000230495962000032247869000189277070000015493109000190542708000016492636000162122281000007697542,
  463317134000145153448000351874937000086616014000354066729000088840655000280829113000052477844000402702165000104190198000310076626000056681504000312116887000058556732000249643240000029600736000285361618000046559648000234600630000025374762000235767253000026414909000201007015000015127773,
  498582334000163264794000375716340000097282629000376955765000099566361000296554777000058415328000432113210000118330134000330239757000064610545000332101293000067300211000263589562000034314647000302442046000052474778000248099023000029408679000248476448000030451084000211491735000018098697,
  85033375000053148572000053995774000036743899000048995157000030200001000029680441000021115444000070693486000043513248000045122306000030668902000040895610000024584335000024927383000017709814000037112624000021785478000022626655000015004876000024601821000014944549000015101851000011150674,
  388167953000122288782000300977037000077858557000297912251000075107930000240530936000048671499000339666328000088626410000266029358000052698932000263515733000050280875000214499249000029426652000246162772000044897185000202738001000026538364000203896087000027441544000173938439000017513654,
  489531872000164932139000372207250000102403899000374543222000104709048000297400348000065594945000426821667000122655226000329115615000071666064000331292877000073622406000265392227000042221430000302734341000060198487000249262012000037145442000250321996000038077461000213737803000025475555,
  527578974000183811961000398242427000113530230000399557625000115861101000314888416000071783207000458585793000137396644000351140270000079940455000353099219000082702064000280853565000047123735000320356430000066408544000263108936000041360779000263372636000042293323000224468228000028569212,
  91535082000057784447000059107622000040598306000054035197000033976445000034039430000024443596000075864044000047773061000049263432000034362454000044970736000028194107000028466599000020935972000040862007000025141014000025884116000017980996000027814289000017872046000017969699000013804822,
  398943287000129235786000308988537000083320307000305778745000080477518000247023519000053147364000348534313000094926839000272693120000057849880000270049385000055342596000219911708000033721523000252352128000049500382000207776799000030485905000208844801000031341867000178251375000020968468,
  502223265000173079890000381419653000108649046000383485272000110762993000304616795000070515079000437308484000129981201000336799234000077501809000338746108000079282302000271429141000046912554000309730756000065223854000254825915000041400024000255785806000042279284000218445496000029162233,
  541428031000192352124000408323211000120012246000409318834000122123424000322766383000076830641000470036615000145030461000359553332000085961783000361247105000088530002000287455106000051916485000327609896000071567529000268831283000045698013000268990524000046577065000229285628000032311470,
  94252377000059679730000061118499000042087214000055968967000035354999000035562229000025563262000078094476000049519606000050927071000035781938000046556696000029503150000029703535000022011768000042466207000026530102000027191681000019132411000029030314000018935907000018972218000014689717,
  403544597000132230420000312200650000085503003000308960957000082607442000249393294000054733090000352316128000097571392000275333406000059832059000272651796000057265752000221828316000035168898000254878911000051381546000209741107000032001884000210684984000032754993000179750472000022120503,
  507944409000176727085000385222256000111170431000387289602000113211102000307368406000072296866000441869466000133072825000339874217000079769249000341821145000081472717000273612476000048524987000312654753000067296866000257012998000043054272000257893113000043825111000220105626000030415530,
  547739328000196254075000412492576000122658309000413505333000124706808000325781394000078676423000475067207000148314570000362925530000088330170000364639137000090835077000289851107000053580082000330715731000073745405000271099827000047403931000271203548000048188906000230992341000033591625]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct16 : sums tailCaps 1 256 = vector16 := by
  apply equalRows_eq
  decide +kernel

def vector17 : List ℕ := List.flatMap (unpack 24)
  [6202478000005110444000004416373000003703704000001302665000000800000000000311527000000000000000000522670000000204499000000125471000000000000000000096619000000000000000000000000000000000000000000052111000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  10526918000006846539000007191432000004490254000003341098000000997412000001778146000000000000000003273630000000830640000001751672000000000000000001620013000000000000000001204820000000000000000001031271000000492611000000236407000000000000000000168635000000000000000000000000000000000000,
  12225794000007599337000008222476000004889166000004145856000001259252000002271299000000140253000004317714000001135355000002318359000000070772000002105416000000056722000001486385000000000000000001310965000000623782000000307711000000000000000000222311000000000000000000000000000000000000,
  14005898000008723436000009424527000005683516000005004810000001786167000002803194000000500958000005553908000001861919000003116697000000528857000002777401000000476631000001912203000000275483000001712249000000878581000000516672000000115875000000398636000000089848000000061997000000000000,
  23623983000007058400000008463521000005028770000013068327000001138147000000465698000000000000000014232105000000312811000002528941000000000000000010000815000000000000000000000000000000000000000003116222000000000000000002040817000000000000000000662252000000000000000000000000000000000000,
  35052294000010946727000013890790000006862028000019220430000002104269000003042228000000448431000021797993000001782514000005568096000000155521000014324501000000117234000001684982000000000000000005215173000000718052000002807802000000000000000001055227000000000000000000000000000000000000,
  51740803000024059530000026950247000017873760000031997162000012528541000013418054000009547948000035483325000012648264000016403236000009313800000024962978000008898332000010452076000007692308000006727687000001543715000003513748000000319489000001561547000000215983000000131062000000000000,
  59763375000029993628000031768753000021389221000037439472000016781356000016438264000011892869000042147727000017577287000020245445000012021357000029693773000012651178000013007403000009645408000009275652000003302160000004288273000000565565000003303817000001525495000000426775000000000000,
  33035763000010036462000010930459000006124920000017863548000001642284000000735852000000000000000020773105000001458483000004216711000000552487000013924594000000325733000000178891000000000000000004444725000000129033000002806488000000000000000000950708000000000000000000000000000000000000,
  51072696000017465179000018302870000008588974000028022449000004667020000004294996000000656975000033446928000005530104000008554692000000904211000021572167000002140661000002532078000000000000000009167485000002459321000004211255000000000000000003318713000001369864000000395257000000000000,
  76957980000035648975000038210643000023419065000046408157000019051636000018774955000012871755000055021754000020645670000025380610000013287326000036958788000014315292000014782164000010350485000013439272000003927131000006802748000000476929000004543436000001973258000000679244000000000000,
  88842901000044018106000045315887000028297230000054307495000025088937000023104551000016176891000064906834000027621023000031148516000017088735000043726660000019606558000018413076000013081625000017516296000006514152000008344275000000962988000007150159000003935175000001252812000000163133,
  37693050000011804336000012161458000006704874000019812073000002007871000001003326000000123305000024114249000002364096000004983584000000800467000015392171000000485725000000275546000000000000000005262956000000201904000003083752000000000000000001065192000000000000000000000000000000000000,
  60533627000021444464000021903654000009970494000032203312000006171509000005475832000001154782000040003230000008072949000010568709000001609875000024873044000003225986000003327074000000230947000011402638000003356208000004919750000000102775000004273555000001906937000000583096000000000000,
  93389741000042856335000045513931000027112885000055343309000022880181000022284031000015212839000067611528000025903898000030500161000015981680000044522672000017419058000017625149000012238558000019265382000006007822000008935304000001336475000007926218000003328351000001587983000000613497,
  107813053000052513003000053910681000032727808000064876932000029782988000027416768000019045202000079650579000033957972000037336616000020390772000052706732000023459574000021944808000015427504000024562819000009142274000010952848000002084224000011315150000005685435000002426897000000988637,
  42978873000015575223000015568004000009525787000023329268000004632293000003471765000002271257000028533476000005473501000007875586000003185614000018395669000002722929000002375978000001818182000006264264000000721025000003588498000000263853000001429321000000184843000000115607000000000000,
  70408307000027143584000028013626000013926311000037958354000009940439000008939534000003974282000047336422000012669949000014819398000004829298000029738278000006361842000006183964000002532797000013693155000004312058000005783761000000479020000005466501000002328813000000800130000000000000,
  106688902000050145610000053513374000032137100000063279335000027779609000026795523000018842373000077648214000031757526000036186116000020113685000051240188000021457673000021382477000015256976000023120130000007489095000010455251000002057301000010149967000004109557000002126011000000884090,
  122492454000060467971000062681778000038126538000073689262000035116904000032400011000022921002000090794688000040358014000043621612000024835535000060149796000027860995000026088937000018659963000029065102000010903453000012783292000002945255000013965005000006656488000003151483000001353521,
  45485312000017149182000017236301000010657339000025015543000005688998000004682463000003092137000030568585000006745128000009255818000004130795000019794403000003607044000003383092000002508348000006743115000000988035000003838114000000398079000001622339000000284237000000181775000000000000,
  76854967000031189791000032376890000016785099000041148668000011904525000010857250000005232156000052601928000016177675000018344274000007346166000032446748000008028307000007778775000003576087000016209557000006089659000007384712000001707882000006393491000002841453000001124868000000142248,
  115320441000055536750000059304223000035990456000067486126000030322526000029226601000020482736000084770316000036444263000040936800000023543403000054819283000023606033000023422744000016640573000026787334000009989771000012789499000003859311000011539976000004829455000002622708000001162962,
  132088036000066471099000068944206000042270516000078298742000037882405000035057885000024693634000098698571000045544751000048748713000028505794000064047382000030181027000028301917000020143230000033097484000013621096000015338204000004893653000015535136000007465244000003731713000001676457,
  47519978000018551886000018548010000011696481000026467491000006686171000005710957000003929567000032389301000008009503000010437388000005083730000021115131000004523622000004321637000003286848000007800248000001745289000004492432000000958866000002380448000000824802000000700186000000460830,
  83185325000036077684000037132211000020731111000045657020000015524371000014353285000008291770000058048250000020471895000022453696000010859825000036409769000011209856000010876628000006301132000018244673000007568711000008681368000002792423000007606835000003672221000001874335000000774579,
  123110573000061475901000065114311000040770784000072913547000034635637000033377222000024104903000091457042000041646608000045952689000027797420000059571334000027377753000027091610000019858894000029318647000011781201000014397933000005181280000012978945000005774948000003475275000001871297,
  140450658000072813882000075051599000047257417000084052033000042427978000039396203000028451210000105860052000051084701000054009029000032933665000069069697000034145347000032124978000023473304000035790908000015511432000017039232000006276168000017053570000008451942000004623729000002406677,
  48487066000019212909000019159906000012152162000027145110000007156216000006170159000004286822000033206852000008576795000010975990000005503854000021696472000004930087000004735508000003621338000008270984000002086785000004796902000001215173000002716514000001072867000000938932000000674142,
  86484944000038566576000039121238000022272388000047596709000016986468000015766214000009443698000060915018000022675290000024173404000012237927000038087642000012472040000012129019000007333199000019648178000008607604000009319562000003272004000008231020000004068874000002261701000001066594,
  127289589000064626357000067600308000042695141000075310499000036436850000035101076000025509852000095087847000044430768000048099500000029511730000061641623000028927589000028612974000021109320000031045411000013039761000015185360000005762848000013724203000006230824000003919669000002194801,
  144926450000076171951000077680768000049277897000086601416000044334241000041206791000029918035000109734061000054043276000056268203000034726676000071264421000035780211000033715879000024772612000037608267000016828351000017868790000006883295000017836686000008926550000005086593000002739074]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct17 : sums tailCaps 512 1 = vector17 := by
  apply equalRows_eq
  decide +kernel

def vector18 : List ℕ := List.flatMap (unpack 24)
  [4880621000002590789000002605732000001363030000002618139000001353260000001349354000000705821000004070982000002089677000002116477000001017055000002139400000001013091000001015672000000449582000002132018000001004217000001027166000000430846000001052280000000426177000000420719000000195695,
  15529389000008924286000006741951000004159243000007889970000005235317000003211004000001863698000012699444000007071234000005169157000003028450000006218351000003981362000002223012000001091912000004928613000002172812000002193646000001054192000002215080000001046926000001042393000000471151,
  36918807000025289934000010717367000006045396000012197565000007449845000005711584000002736670000031542661000021353489000008686975000004633820000010029353000005892756000004466635000001797751000009435870000003793910000004464615000001859700000004578888000001958890000002561652000000739396,
  42602016000029491882000012320816000006907258000013991525000008559410000006732512000003254354000036263812000024858337000010036457000005405987000011421822000006719901000005362509000002266716000010864844000004510578000005299660000002324261000005419282000002438237000003154069000001053006,
  15414108000008882236000008048782000003945121000007590590000003991620000004250111000001942012000012578865000007151951000006274083000002846002000005895262000002890277000003106672000001204725000005916059000003613733000002427205000001157885000002449703000001147089000001136036000000522538,
  40655990000022289008000020152962000010084726000021320121000011649325000010819266000004663119000031362792000017615499000014152805000007390905000015376482000008738513000006724031000002955913000013370364000007211336000005881395000002890106000005973032000002893922000002946690000001260793,
  74510788000047127036000028556079000014301334000030170169000016283829000016128151000006896259000060059574000038686422000020773608000010638102000022435831000012389244000010834371000004548271000021142932000010451449000009949768000004592151000010167869000004736673000005608620000001998084,
  86805701000055978253000033754977000017896782000035204940000019448968000019193613000008963810000070486719000046263792000025257866000013899094000026582860000014982890000013487254000006415632000025875956000013477402000012941348000006861430000012851809000006389017000007393937000003295040,
  24120966000014631095000013458723000007462613000012822198000007502401000007829180000004360299000018281729000010526528000009354268000004431939000008838005000004490749000004789295000001983984000008779997000005427203000003847413000001924437000003866707000001916514000001921074000000852001,
  67770802000040975978000039158910000023671121000032789171000018517168000018192661000009107318000052320466000032348199000028550101000018009823000022472073000012748412000010647146000005141056000026174385000017036852000015182585000010409041000009115480000004532853000004616593000002068026,
  110860012000072354229000052613769000031344212000045148930000025326740000025661223000012653527000088722445000058983437000039341867000024217757000032210373000018095484000016340574000007734646000037721191000022987938000021905213000014152955000014711160000007242778000008204621000003405305,
  127305984000083981493000060266106000036605884000052194991000029666438000030011589000015526932000102600178000068888487000045939956000028975652000038036956000021681605000020071128000010309320000044355583000027375078000026183112000017455638000018320541000009478551000010578665000005142816,
  32933830000019122875000019408537000010025715000018845219000010224393000012021059000005821469000025657353000014000126000014274443000006225483000013838877000006453015000008207241000002833632000013771584000007558198000007207054000002903635000007354251000003046831000004314716000001175243,
  90393983000055697567000052039365000030929213000046794460000027031523000025118069000011933121000068895179000042380447000039263343000023939116000031694511000017427413000016046644000007022203000036201672000022736923000022327176000014201116000014346429000006538298000008134244000002906624,
  139355299000091282998000068544458000040621797000061919966000035741584000033805092000016153677000109471279000071864780000052341572000031612147000043229067000023912270000022671855000010131792000049667185000029891508000030360957000018792074000020757341000009704525000012242272000004530487,
  158875274000105187650000078147067000047356674000070809779000041446649000039350689000019931798000125790133000083557980000060558728000037602401000050526136000028575126000027410119000013477972000057249030000034911256000035257595000022537019000024834125000012218821000014893734000006441088,
  37457865000021659752000022172513000011386383000021635071000011605773000013867575000006623472000029352148000015988932000016531877000007235792000016141533000007510763000009741732000003416074000015922472000008629008000008675170000003506426000008853842000003693878000005374971000001517421,
  109286162000064129581000059184306000035491203000060261989000031946541000029454304000014501754000084340510000048871473000045385116000027878365000042544072000020914938000019747266000009216377000042120637000026736980000026492366000016949292000017852051000008672634000010758932000004445289,
  162919950000102088127000077519046000046425900000078287433000041811113000039068821000019327183000128650932000080139959000059906977000036514371000056405353000028242778000027146483000012839716000056884828000034820066000035338993000022115054000024901092000012274679000015316101000006379993,
  184283790000117083094000088017891000053810405000088272463000048122372000045154938000023504132000146472551000092691567000068856972000043034786000064594165000033381056000032336552000016520626000065023087000040178951000040540577000026074745000029231899000014947304000018123833000008395357,
  40622468000023703682000023992001000012543397000023566056000012896617000015024359000007364289000032078439000017749625000018120682000008231681000017831439000008632535000010768102000004066847000017391913000009530378000009714458000004133213000009869040000004327230000006135528000002004032,
  118985631000068865945000063726255000038190275000067039240000034906178000032446345000016172467000092435298000052744908000049335608000030263686000048177074000023272319000022361581000010711536000045174957000028839435000028647726000018451796000019739145000009955251000012185805000005449365,
  175133436000108212156000083197550000049810649000086771274000045628164000042787001000021408902000138705152000085024118000064677757000039345558000063363523000031204719000030277135000014588702000060758001000037504306000037889975000023862382000027304293000013926745000016981900000007520211,
  197434748000123753320000094165348000057497965000097335139000052262771000049163043000025769422000157265260000097994098000073987011000046091440000072005924000036585126000035685852000018403188000069201707000043046380000043234893000027909567000031801124000016702197000019864726000009579383,
  42443240000024834788000025160074000013228216000024443158000013478878000015515018000007656302000033648373000018714871000019143803000008818129000018582476000009131360000011192382000004319412000018106516000009873850000010244445000004363124000010240926000004555797000006402155000002166504,
  123611526000071280128000066189696000039618296000069830993000036223205000033718005000016860236000096332021000054755900000051482880000031519656000050495828000024342698000023453462000011321665000046709087000029766295000029742752000019092069000020543160000010499529000012757775000005839316,
  181255880000111313355000086531385000051593844000090615677000047355689000044671642000022292314000143841215000087555715000067546735000040850068000066559763000032575908000031880632000015322889000062998941000038732809000039460387000024639234000028619203000014654254000017905690000007975104,
  204090858000127119973000097817367000059435830000101496629000054136644000051231898000026734315000162838185000100729918000077117810000047711846000075459812000038064862000037438079000019194143000071673651000044365139000044951054000028730829000033251245000017480245000020872265000010054645,
  43500418000025510698000025871942000013685391000024922783000013795363000015790522000007840130000034454428000019207739000019677330000009128018000018981467000009402994000011429282000004475388000018431700000010045848000010470074000004468987000010406425000004654557000006506568000002220751,
  126215677000072885454000067826901000040745979000071403865000037177301000034634255000017520671000098454521000056047411000052832706000032433543000051840280000025175753000024272320000011924191000047700223000030480124000030489955000019637124000021181018000011000212000013253597000006237613,
  184585822000113287405000088614069000052945988000092687856000048544937000045905177000023099663000146559817000089141204000069271356000041939696000068328821000033599795000032973990000016044369000064334295000039636664000040449262000025301506000029508405000015286312000018587356000008458211,
  207724070000129271914000100098891000060908712000103724110000055405833000052560560000027590004000165767966000102423108000078974620000048867086000077356726000039151681000038611353000019954405000073123412000045325651000046014688000029426858000034211455000018148084000021601293000010558883]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct18 : sums tailCaps 1 512 = vector18 := by
  apply equalRows_eq
  decide +kernel

def vector19 : List ℕ := List.flatMap (unpack 24)
  [802967000000016715000000413291000000000000000000228719000000000000000000000000000000000000000000673938000000000000000000350878000000000000000000191205000000000000000000000000000000000000000000071074000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  2926517000000219634000000641717000000059845000001830307000000046275000000031837000000000000000002450206000000025120000000439167000000000000000001655282000000000000000000000000000000000000000001441075000000000000000000000000000000000000000001234568000000000000000000000000000000000000,
  5175971000001782835000001520662000000749432000002932850000000689382000000628614000000497513000003230072000000285843000000664716000000110988000002115985000000079937000000051256000000000000000001811991000000039201000000027390000000000000000001503700000000000000000000000000000000000000,
  7948678000003767467000002258776000001254949000003603870000001044986000000883605000000616620000005492650000001836976000001227603000000470415000002612951000000295746000000172531000000000000000002755662000000541311000000438087000000284901000001835278000000166390000000090827000000000000,
  2666202000000415048000000863138000000168635000000545013000000112740000000067797000000000000000001846750000000050531000000502286000000000000000000282588000000000000000000000000000000000000000000110718000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  9239850000003244190000002635150000001168730000004389091000001428816000000374197000000000000000006287383000001396960000001676850000000763359000002768085000000293256000000131407000000000000000002202972000000089207000000056149000000000000000001689741000000000000000000000000000000000000,
  14491562000006245146000004874809000002349600000006889362000002607414000001747810000000701073000009021732000002321666000002820837000001085064000004079520000000475730000000694011000000000000000003728446000000368434000000608601000000000000000002533566000000000000000000398407000000000000,
  19371775000009421976000006529127000003270979000008384609000003333042000002458521000000977330000012786787000004711383000003981055000001722891000005068357000000890663000001052825000000062461000005309756000001155022000001320291000000412116000003125585000000247822000000617881000000000000,
  7192005000001057368000003898652000000250978000003500668000000171556000002537457000000000000000005608488000000514447000003056560000000000000000002730560000000000000000002127660000000000000000000807791000000380229000000151746000000000000000000103627000000000000000000000000000000000000,
  16917946000005315162000007141132000001713214000009136869000002210302000003585649000000084675000012020540000002519478000005274941000001058779000006161020000000423571000002751492000000000000000003364854000000593699000000270492000000000000000001977028000000000000000000000000000000000000,
  24245409000009433671000010477396000003436266000012765021000003944097000005633590000001087952000016216952000004135207000007226388000001741804000008249519000000907448000003811121000000181489000005524526000001106659000001121096000000068918000003115006000000052604000000566912000000000000,
  32182154000014996073000014362765000006165749000016163661000006210607000007859261000002633745000022633036000008668389000010363724000004055924000010946117000002745626000005561094000001447209000008718261000003241451000003137009000001626143000004980117000001411706000001890276000000990100,
  9685993000002026128000005522918000000759000000005057065000000637275000003771669000000334449000007235024000000891424000004089493000000094787000003695215000000069784000002882563000000000000000001127848000000542221000000227173000000000000000000158401000000000000000000000000000000000000,
  21847268000007575875000009855052000002767439000011926708000003204136000005274042000000532125000015425552000003736921000007106213000001529579000007932182000000715974000003776241000000000000000004566449000001192476000000691394000000216920000002448182000000136799000000078679000000000000,
  31676517000012969908000014858754000005256713000016270473000005310372000007669816000001687093000021707340000006342208000010497529000002826953000010550808000001443883000005086714000000269006000007648354000001894368000002208019000000367818000003779885000000247200000000727064000000000000,
  41206022000019634472000019887101000008786109000020507070000008207290000010522400000003721403000029489908000011847542000014637432000005871461000013978040000003857724000007393955000001994253000011606111000004563744000004833405000002367722000006147565000002032923000002470266000001362670,
  15842288000006857087000006534248000000989653000010277108000004860327000004563337000000479888000012925971000005388806000004841549000000145566000008584213000004049689000003469563000000000000000005644578000004367446000000568438000000000000000004138780000003448276000000283287000000000000,
  30686767000014143346000011706585000003421787000018913745000008589716000006456103000000790445000023241498000009703178000008476553000001895924000014212570000005695045000004622479000000055219000010385729000005991886000001271831000000318374000007412078000004343911000000461913000000000000,
  42236936000020625261000017616795000006411970000024103495000011301712000009160776000002136940000030976783000013231596000012648309000003615973000017533738000006946596000006186874000000486218000014179910000007067364000003184040000000616117000009114802000004727763000001260971000000099901,
  52615053000027879266000023180138000010321299000028834368000014567833000012326702000004415553000039479474000019256034000017249856000007003482000021385846000009695799000008767787000002439014000018501165000009993701000006063330000002800379000011726819000006719130000003181042000001617730,
  18743471000009035212000007471448000001494020000012395718000006520263000005057736000000706370000015388293000007240936000005474178000000398593000010519736000005593671000003861999000000147711000007330267000005761893000000783768000000060643000005551729000004644541000000409902000000000000,
  38003601000020077760000013886848000004892434000022517136000011409524000007828173000001730919000029761374000015088590000010182707000003002535000017444283000008300462000005806528000000862604000015275121000010278964000002219667000001004226000009795808000006373095000001187734000000523561,
  51976354000028536148000020402484000008258021000028283764000014517879000010857300000003302653000039631006000020382125000014878310000005047298000021258632000009905665000007659542000001500891000019921161000012033240000004428082000001492315000011782154000006986697000002172137000000781275,
  63114622000036383122000026280188000012387467000033276662000017968310000014193704000005704478000048760860000026901401000019721423000008602542000025334475000012819610000010391440000003568873000024518888000015173319000007443831000003775561000014526962000009084118000004189705000002379133,
  20200753000010052599000008139743000001853200000013259793000007176543000005294321000000812766000016631547000008103313000005996997000000645344000011292218000006193096000004049129000000221464000008033049000006255980000000969591000000095154000006045337000005055127000000460903000000000000,
  41347969000022606058000015227672000005727768000024078987000012574473000008472729000002134376000032716009000017359064000011288527000003673044000018821767000009363325000006352498000001208841000017242259000011862945000002779858000001328677000010710363000007129885000001496021000000736236,
  56505964000031872885000022219263000009303609000030307244000015898945000011809519000003821002000043631385000023364385000016406055000005893590000023040625000011153664000008481342000001943223000022412966000013916426000005271206000001917733000012973073000007860825000002682595000001059998,
  68024385000039971002000028293441000013540947000035457179000019435626000015250494000006277161000053078022000030089934000021409262000009531082000027250169000014140621000011304132000004057620000027174361000017146795000008385737000004244042000015805938000010004315000004763338000002688332,
  21044598000010659955000008566392000002133686000013771381000007581222000005497200000000957199000017374754000008637513000006361938000000878639000011756706000006565730000004229849000000351319000008439186000006545805000001157613000000204801000006328233000005288238000000571713000000085985,
  43153302000023879507000016113836000006274598000025063660000013259184000008994360000002455601000034307162000018500221000012047865000004141641000019692244000009986663000006810203000001499796000018143503000012567083000003141861000001571729000011179623000007513514000001725699000000920399,
  58896429000033539695000023367213000009977515000031592667000016753835000012514747000004224445000045714101000024830651000017372627000006448487000024155696000011907111000009081115000002284763000023570447000014777360000005755149000002206297000013598696000008330480000002999689000001273500,
  70610131000041757542000029538414000014267865000036835233000020343322000016010529000006708875000055320659000031651898000022451455000010123424000028440495000014935527000011947097000004419192000028410609000018051968000008911087000004550149000016477525000010499520000005106298000002913824]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct19 : sums tailCaps 1024 1 = vector19 := by
  apply equalRows_eq
  decide +kernel

def vector20 : List ℕ := List.flatMap (unpack 24)
  [8856009000006704759000002007625000000868801000002044356000000913428000001170393000000346593000006433345000005340472000000985864000000497053000000980163000000492609000000488286000000223999000000948886000000477415000000476078000000214235000000475529000000211697000000208553000000097752,
  15216924000010038019000005378974000001952627000004116381000002017998000002380189000000860335000011678236000008005104000003739666000001250966000002454736000001258638000001303737000000540705000003492028000001364087000002155712000000518884000001025654000000513636000000507849000000234975,
  18186698000011622011000007019710000002698916000005557386000002770401000003169793000001245779000014141313000009355475000005132797000001877373000003609626000001891629000001965258000000859167000004792371000002012558000002980123000000839953000001627170000000840833000000854672000000366427,
  20325668000013218014000008580854000003916250000007057593000003967760000004350255000002240238000015929809000010721452000006471016000002931308000004886006000002932872000002994924000001737114000005282929000002313997000003310634000001036201000001907865000001035334000001049259000000504735,
  15749249000010858980000004654309000002118183000004768570000002175240000002525670000000936202000011827279000008604559000002858652000001348012000002920185000001341669000001343672000000598753000003007430000001328860000001366577000000573439000001420152000000567043000000559426000000260843,
  29280674000018130795000011952737000005299044000010325178000005107952000005596844000002528162000022152647000013812982000008231434000003214804000006719907000003220540000003290519000001451577000007990343000003346951000004452701000001399263000003010488000001388604000001380772000000627678,
  40905577000025333172000017724677000008033090000017709305000009613880000008795897000003749167000032147713000020146810000013060826000005447804000013112395000007248596000005919132000002385831000013455746000007459359000006558840000002623580000006443823000004156000000002130492000000983127,
  46661954000029277495000021421651000010485693000021701835000012406300000011418222000005515751000037118344000023604648000016262394000007578435000016609227000009732884000008213315000003940535000015535540000008932908000007655684000003322960000007797247000005165644000002762075000001392633,
  23058663000014410363000008916865000003600228000007370636000003864476000003678946000001593696000015905143000011338636000004580777000002397660000004851512000002571825000002084323000000979110000004416995000002051320000002098314000000941338000002165535000000932755000000924263000000424582,
  43497500000025512667000020318999000008902845000016210296000008532785000008556837000004051436000031092660000019180101000012559994000005503545000011254107000005762256000005422027000002408296000011932236000005303631000006673795000002371424000005154480000002393005000002538904000001024570,
  62180352000036149577000030432097000013343621000026837618000014895983000013149027000005871336000046375675000028008841000020564672000008740151000020234421000011400825000009199292000003819771000019581125000011008499000009675117000004162061000010004041000006242499000003717874000001626388,
  70592483000041580541000035703290000016582605000032190621000018491107000016507223000008044208000053454653000032640259000024989967000011434680000024839056000014559554000012100494000005699104000022635487000013136335000011207623000005119703000011909967000007613533000004588489000002172504,
  27711677000016524984000011338215000004629132000009718944000004966110000004623316000002097039000018737194000013081686000006021753000003228802000006396672000003468994000002842135000001362560000005700903000002772564000002844879000001327738000002921096000001326588000001342487000000583081,
  55728785000031598754000028310028000012741631000022283136000012287976000012160463000006587103000040163427000024108722000018662974000008554285000015837833000008885544000008422871000004499242000016213138000006877349000009683951000003197109000006729381000003235830000003458378000001418035,
  78865247000044650783000041355009000018657612000035217608000020163702000018119506000009335535000059003353000034872467000029019274000012927184000026701398000015848437000013355823000006733327000025625347000013652028000013732504000005562946000012566985000007826357000005153540000002427635,
  94396365000051006750000047622001000022433277000046473880000024303127000021982791000011838538000072786222000040241321000034248946000016039025000036953699000019455265000016677012000008890208000034060103000016159034000015622575000006706511000019144101000009413773000006195282000003088864,
  31261262000018842270000013757937000006339764000011134852000005814661000005405423000002660593000021503115000015157874000007998370000004794251000007453722000004189276000003506164000001847260000007228667000003989360000004050372000002335679000003328534000001582225000001602504000000743165,
  63745550000036319563000034006664000016158193000026160300000014621597000014759845000008257818000046606951000028117851000023384722000011488315000018903039000010811562000010589113000005874657000019426692000008899851000012159205000004762992000007753730000003898318000004138486000001860737,
  89084967000050542630000048501198000022802356000040295408000023201853000021475326000011444874000067214470000039815173000034909950000016427931000030739953000018368148000016145762000008478606000029669230000016185372000016708975000007425113000014039434000008807459000006073988000003052298,
  107488827000057509960000055379667000026932180000053771736000027648461000025601921000014093359000083631801000045662574000040646780000019828488000043059865000022202000000019681306000010751722000040122829000018989003000018867050000008743749000022255772000010517039000007204433000003763105,
  33090651000020044080000014948914000007147400000012036987000006402816000005919507000003017303000022886741000016167082000008972367000005537816000008113371000004647873000003946466000002170521000007995712000004587822000004639258000002821293000003644918000001813847000001831427000000924969,
  68138169000038876171000036801036000017790775000028431297000015964488000016171260000009101176000050161118000030246385000025728964000012916467000020716357000011892175000011793329000006600560000021248713000009959045000013437154000005540544000008583918000004378735000004667070000002183425,
  94787224000053879034000052114808000024915515000043312667000025025812000023350229000012583654000071846538000042585240000037927007000018246961000033173257000019853222000017736597000009450650000031949645000017507405000018255182000008351827000015122496000009440444000006733388000003449338,
  114330247000061158613000059296301000029227777000057636395000029640198000027622338000015319783000089284222000048676524000043907353000021792344000046266629000023811744000021386500000011789815000043127007000020435254000020529484000009741517000023912561000011202605000007906093000004180601,
  34602531000021092138000015901189000007903004000013007773000007072859000006550301000003550777000024206957000017123012000009826940000006254280000008976741000005257689000004536337000002681524000008928232000005280626000005255500000003362752000004274268000002264352000002272940000001324688,
  79359572000048618188000046333690000026365279000037840473000024352880000024400688000016667775000059900278000038748902000034068342000020459435000028920990000019218352000019032380000013266414000022755135000010965317000014423309000006295358000009541341000005023573000005314392000002720865,
  108318801000065582969000063582529000035186219000054619663000035094937000033221682000021637506000083567903000052779921000047937478000027261102000043019289000028637244000026405493000017413036000033692982000018653757000019380225000009190312000016217147000010169560000007457860000004033875,
  128719938000073388420000071217191000039874108000069633877000040132587000037852051000024684160000101759286000059318208000054303945000031128247000056724206000032955989000030363209000020019254000045142978000021643210000021707795000010612542000025213371000011957981000008653396000004777340,
  35291810000021517991000016351763000008200850000013459944000007339976000006858267000003753790000024786921000017498205000010215948000006529131000009364155000005494182000004810428000002872040000009274067000005534144000005480490000003554356000004501302000002423607000002426777000001457973,
  84031897000052499944000050226411000029700100000041292451000027322188000027332976000019266403000063988492000042173612000037502747000023425168000031925344000021812455000021604500000015554647000023785696000011751891000015164563000006903419000009990082000005329884000005591011000002934214,
  114061648000070352156000068356566000039273915000058775546000038674033000036741368000024759103000088594107000056988153000052151286000030896781000046633046000031761602000029489584000020157944000034987653000019650339000020322193000009965265000016740956000010525428000007775889000004274074,
  134837586000078400252000076203135000044134284000074047581000043872268000041508597000027921757000107104157000063725795000058697371000034910801000060560661000036212984000033560717000022860095000046571544000022696575000022702023000011428148000025815375000012328920000008984265000005024679]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct20 : sums tailCaps 1 1024 = vector20 := by
  apply equalRows_eq
  decide +kernel

def vector21 : List ℕ := List.flatMap (unpack 24)
  [361131000000020166000000014055000000000000000000011389000000000000000000000000000000000000000000305078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000261097000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  1545722000000328280000000259750000000154560000000349459000000087951000000047237000000000000000000472305000000033819000000022238000000000000000000017584000000000000000000000000000000000000000000323212000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  2746256000001038156000000506910000000194224000001133239000000616211000000185297000000000000000001341313000000600358000000191134000000000000000000639319000000440529000000107875000000000000000000479051000000065488000000038067000000000000000000028761000000000000000000000000000000000000,
  4956593000001286513000002284326000000245530000002987248000000761822000001759506000000024528000003391484000000775869000001883597000000013198000002394337000000539357000001621478000000000000000002071927000000084905000001467136000000000000000001437027000000000000000001298702000000000000,
  1339191000000267706000000358506000000000000000000322680000000000000000000221730000000000000000000650059000000104713000000053220000000000000000000038566000000000000000000000000000000000000000000367196000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  5316894000001980827000001236267000000222645000001035607000000130589000000338632000000000000000002965440000001356664000000499552000000000000000000227510000000000000000000000000000000000000000001793310000001030928000000132101000000000000000000078927000000000000000000000000000000000000,
  7774456000003383178000001860015000000392808000002343236000000940128000000623662000000061463000004726764000002424995000000866706000000026832000001183899000000608306000000158376000000000000000002300846000001335957000000217628000000000000000000139945000000000000000000000000000000000000,
  11585063000004308975000004693892000000802666000005241112000001443563000003003009000000310655000008140158000003156442000003503877000000326346000003871149000000993570000002403144000000173311000004642610000001506293000002213473000000048147000002090405000000035374000001754714000000000000,
  1833085000000436306000000544107000000035677000000485617000000027138000000313992000000000000000000820203000000153984000000081235000000000000000000059844000000000000000000000000000000000000000000407605000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  8063365000003593701000002619793000001068158000002225790000000922895000001169579000000636943000004232546000001972526000000863301000000070572000000434991000000048852000000030239000000000000000002353785000001397366000000191841000000000000000000117900000000000000000000000000000000000000,
  12787124000005928873000004047103000001732150000004942677000002127934000001770902000000857423000007734993000003708618000001737663000000394659000002418801000000858598000000279856000000000000000003477694000002166720000000608190000000234193000000375640000000114026000000056275000000000000,
  18138972000007722042000007483772000002392942000008954024000003245272000004532596000001230708000012433539000005152665000004869440000000878247000006043476000001743032000002829734000000248244000006233479000002483993000002893315000000354912000002570036000000191950000001980104000000000000,
  6843551000004852651000004672901000003742204000000986606000000322213000000447738000000000000000005108906000003978122000003640864000003225807000000449939000000244499000000085837000000000000000000544775000000055158000000033323000000000000000000025517000000000000000000000000000000000000,
  15595742000009501443000008584641000005845739000003756820000001580541000002081520000000871155000010405449000006804089000005788779000003977046000001494294000000368304000000613155000000000000000003195193000001591497000000697718000000000000000000601113000000000000000000404859000000000000,
  21661706000012490270000010687296000006918336000007196969000003023320000002957265000001194936000014963745000009024883000007174884000004595656000004026047000001315836000001043542000000037356000004712968000002556297000001346940000000330856000001041213000000166901000000571473000000000000,
  28033125000014915481000014708628000007935643000011779572000004479149000005987181000001713216000020526811000010998307000010809771000005377894000008137612000002484976000003825933000000408808000007828173000003039314000003891387000000564545000003445112000000345528000002651588000000075358,
  8921784000006466659000006323397000005064191000001304545000000500124000000564025000000052057000006805090000005312293000005000050000004324949000000650125000000344786000000127624000000000000000000617222000000084032000000052066000000000000000000040331000000000000000000000000000000000000,
  19214246000012051681000011200431000007762298000004777278000002099913000002659829000001162531000013332982000008851968000007898202000005497384000002217176000000672572000000983604000000127065000003743439000001823697000000963788000000041546000000839131000000031085000000560486000000000000,
  26335186000015723800000013669896000009052300000008865053000003945620000003696165000001563452000018498781000011390439000009566488000006280925000005042580000001724312000001524503000000210533000005508188000002921551000001725873000000417877000001374879000000225948000000771103000000000000,
  33250349000018499722000017966892000010236492000013762318000005604541000006852835000002154871000024456738000013601762000013428026000007197363000009371176000003020920000004415135000000645390000008791675000003491939000004381750000000706295000003872921000000454316000002918457000000112859,
  10161775000007357804000007182794000005709678000001661692000000681409000000674129000000079554000007876373000006086873000005738816000004880190000000942781000000486068000000200142000000000000000001000712000000367217000000282404000000160000000000194211000000090010000000048008000000000000,
  21415255000013574157000012614694000008762300000005664143000002606294000003058242000001351260000015125980000010076528000009024142000006270690000002874319000001006300000001221820000000184908000004395426000002251487000001339893000000256232000001113371000000156734000000675347000000000000,
  29209328000017628516000015366180000010202586000010184672000004675122000004261599000001826237000020710896000012825569000010881662000007167285000005948011000002160398000001858818000000317697000006357268000003445692000002188115000000684524000001764548000000394017000000930909000000024833,
  36465285000020622345000019824456000011487580000015282892000006464943000007497206000002463550000026932418000015203152000014871754000008167587000010428291000003556192000004809775000000791224000009781404000004103784000004909502000001015443000004343915000000676304000003110665000000158690,
  10936692000007800490000007693851000005998323000001999068000000813972000000876846000000129100000008389414000006432652000006066477000005121970000001115094000000585354000000271203000000032734000001180205000000495313000000388208000000230082000000270797000000133475000000073678000000000000,
  22937979000014437164000013599543000009323107000006407575000002959511000003538338000001544832000016238977000010752113000009722223000006722123000003355935000001269467000001496411000000319296000004898790000002526035000001650117000000418832000001372267000000284412000000839653000000062618,
  31172485000018759600000016587490000010912266000011182704000005176530000004879490000002100154000022145881000013692341000011762072000007742836000006605431000002522385000002235302000000518577000006995813000003783245000002568407000000886550000002099995000000557385000001140337000000114435,
  38605798000021866419000021139087000012256894000016381022000007030783000008163810000002766897000028506727000016158307000015827757000008793437000011163846000003969272000005225595000001017750000010489005000004481731000005325034000001238841000004719241000000864801000003339954000000260155,
  12351686000009001287000008883539000007036942000003116088000001784139000001850860000000992069000009683845000007574442000007169439000006123821000002152289000001523954000001181461000000873387000002185179000001409504000001269461000001042814000001133430000000926520000000846827000000719425,
  24963554000016077923000015235379000010701588000007939999000004243585000004837093000002663493000018063055000012281644000011216426000008027916000004758355000002490857000002696078000001393714000006244344000003694347000002796994000001440639000002488900000001279571000001828105000000958054,
  33459747000020573726000018385934000012403684000012880525000006571673000006285452000003294305000024178883000015360715000013392183000009147249000008139258000003833003000003525224000001660050000008452499000005024146000003789994000001962498000003292925000001605004000002184805000001051794,
  41023819000023743395000023024452000013784262000018166935000008463423000009631300000003982117000030648327000017877923000017531589000010228460000012771418000005310843000006568270000002177611000011987269000005749619000006570719000002330949000005937472000001929742000004400069000001208424]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct21 : sums tailCaps 2048 1 = vector21 := by
  apply equalRows_eq
  decide +kernel

def vector22 : List ℕ := List.flatMap (unpack 24)
  [1853626000000860340000000906993000000393285000000976317000000393567000000399767000000171819000001343410000000580958000000614284000000245942000000673496000000243234000000240045000000111803000000453979000000233787000000231272000000106826000000229423000000105508000000103836000000048852,
  3961518000001883587000002012235000000893005000002013325000000890942000000898596000000418474000002941785000001341917000001395861000000601403000001480697000000597346000000595327000000269093000001223585000000585623000000593387000000257526000000604164000000254560000000250947000000117338,
  6394585000003666617000003828495000002299197000002784531000001363307000001367549000000723639000004788635000002735340000002775779000001704515000002001235000000885746000000883789000000421892000001714587000000864843000000874408000000406702000000886226000000403614000000401337000000182421,
  7846328000004799003000004658057000002965630000003501435000001939947000001662135000000953002000006047014000003738501000003474007000002280495000002624429000001395533000001118865000000605067000002400647000001419556000001165847000000647175000001268455000000730454000000490188000000247832,
  5244972000003083532000002340703000001218229000002956393000001712113000000986459000000460891000003134117000001462225000001506018000000660659000001584453000000654395000000647979000000298494000001279713000000633065000000630499000000285394000000629368000000281970000000277691000000130315,
  11268495000006211407000005613324000002697764000006271278000003325023000002731729000001140530000007548305000003623208000003852779000001663954000003990901000001686039000001910739000000719871000003053126000001498520000001506525000000690253000001519453000000683004000000674763000000313170,
  17909140000009739347000009601459000005154563000008637648000004573445000004042414000001831168000012897519000006402022000007012351000003597349000005800158000002550003000002862273000001140251000004755420000002330440000002403174000001113493000002517417000001115406000001142652000000487890,
  27818502000018014722000017458312000012119967000016353781000011338630000010343321000007581454000015751222000008199045000008497923000004637138000007269172000003503087000003466695000001544784000006121676000003326258000003059018000001590430000003311512000001708512000001425327000000669603,
  10341263000004704307000003879501000001906125000006330298000002568248000001616704000000762032000007353077000002457134000002681543000001099338000004390956000001096517000001106639000000486539000004184782000001109946000001246686000000466013000002663972000000460844000000454713000000211940,
  19865726000009533379000008805439000004175619000011678009000005019797000004266556000001817394000014490749000005855301000006281827000002684772000008390402000002721559000003048814000001180164000007351080000002513966000002694890000001138757000004410731000001130973000001127259000000510026,
  29291542000014527964000014270894000007523456000015409725000007079491000006365095000003024326000022092757000009772147000010640504000005332621000011294771000004209741000004648827000002025212000009894816000003723866000003994160000001770982000005899053000001774185000001816616000000799173,
  43077726000025938601000025014087000016968058000025935685000016229274000014990630000010851682000026409814000012502223000012861067000006857709000013455564000005587483000005660721000002715729000012030190000005264838000005001347000002486400000007052871000002613110000002317873000001149470,
  15877547000005846567000007668428000002530759000008046576000003244735000002214407000001134682000009365075000003155778000003438190000001465179000005687969000001462278000001478244000000670689000005492505000001478881000001662266000000645703000003551053000000640343000000635753000000290438,
  28987561000012485787000014490436000005652310000015147645000006748402000005534406000002586570000018934004000008067262000008128301000003744112000011080766000003967623000003935355000001664306000010114427000003810280000003673309000001697122000006129624000001851606000001508534000000701431,
  40386490000018507058000021062596000009578637000019897477000009397334000008206584000004127454000027987797000012809946000013263724000006874082000014767693000005944518000005966012000002792105000013316433000005421644000005304517000002549312000008009633000002745958000002381604000001120291,
  55859244000031178730000032977077000019942816000031585994000019479462000017713863000012698997000033070637000016027088000015863084000008637839000017334802000007580072000007190802000003620412000015825260000007221506000006489343000003384392000009349282000003712135000002985650000001547316,
  18630166000006766010000009479669000003028751000009173442000003771679000002765636000001406330000010866120000003878996000004196498000001851333000006634424000001861088000001930142000000866092000006461466000001884942000002132202000000853263000004188620000000860497000000903119000000368046,
  33945663000014517105000017626879000006737553000017506150000007917459000006750663000003143431000022043338000009680831000009805668000004588348000013024678000004896785000004935931000002087895000011864022000004715145000004526821000002155267000007239105000002377367000001975222000000898397,
  52713124000027056460000030656661000016499144000028583750000016313057000015097662000009903432000038094204000020713041000021127304000013385362000022820237000012470250000012477196000008318582000020841383000011652050000011359570000007859286000014278870000008072430000007548206000005727252,
  70265242000041462816000044297803000028347625000041930481000027862526000026039453000019776372000044882126000025361265000025138013000016370800000026751863000015316551000014881510000010220587000024620414000014597022000013639788000009700207000016702049000010032649000009120430000007054203,
  22265189000007918617000010633021000003667597000010088903000004410491000003401437000001900493000013909563000004849860000004921577000002391400000007415648000002399033000002477981000001290285000008389956000002104984000002370493000000987816000004480192000000997771000001054221000000449518,
  39573000000016706768000019818944000008014530000019259206000009088306000007919504000003990429000026736346000011508431000011380042000005684082000014525991000005906004000005955743000002829881000014725454000005337590000005162166000002547628000007918219000002788682000002363303000001161072,
  61193272000031633523000035209796000019853554000032598976000019507085000018258641000012564822000045457458000024810523000024945254000016483661000026485916000015435433000015422216000010827012000025820187000014123686000013818838000009914699000016741341000010128085000009545279000007490381,
  79589676000046686118000049512609000032230891000046572677000031574764000029733064000022890032000052939544000029987875000029499357000019902846000030933884000018707043000018266535000013101377000030095583000017468436000016509919000012101361000019565726000012429763000011472485000009123993,
  23819578000008509284000011257188000004019434000010631438000004764169000003784961000002163048000015234331000005364069000005382819000002701758000007893072000002710092000002819047000001525833000009183107000002290260000002559731000001120112000004682589000001129185000001187940000000552559,
  42376247000018117083000021001331000008726478000020502225000009967974000008589959000004438465000029138715000012743213000012311950000006314044000015625483000006695255000006548818000003232627000016102564000005898027000005578523000002846216000008433172000003176247000002607778000001350287,
  65190044000034008992000037288804000021333659000034748775000021163546000019640474000013644305000048959036000026949727000026717261000017844151000028436221000016963907000016692142000011835704000028020837000015395596000014902096000010811762000017915220000011113469000010343407000008186954,
  83957522000049334784000051857156000033919423000048984924000033440752000031317566000024138121000056735835000032341648000031479123000021424469000033089999000020398229000019693281000014238677000032492277000018895597000017744884000013123516000020889329000013539918000012393401000009924688,
  24506180000008811343000011528849000004171967000010875469000004910424000003935566000002261075000015826026000005629133000005590033000002834430000008106041000002836821000002950616000001612635000009531846000002401194000002641032000001169180000004773684000001177132000001235628000000586929,
  43971120000018842885000021606308000009096162000021333171000010367256000008906960000004651539000030492062000013361201000012786885000006623212000016346437000007046639000006825295000003421921000016712529000006179167000005771277000002974852000008662177000003330981000002710989000001425833,
  67823230000035115901000038707015000021994426000035983611000021853248000020227329000014086703000051231329000027915434000027916986000018422745000029526680000017587129000017221527000012241791000028943601000015935343000015339410000011150864000018386222000011478552000010644356000008436175,
  86863247000050558891000053473794000034660846000050334805000034211403000031981264000024642256000059234323000033400199000032842316000022064876000034271698000021084288000020282142000014691576000033497842000019498196000018239798000013507465000021416915000013949757000012738868000010209946]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct22 : sums tailCaps 1 2048 = vector22 := by
  apply equalRows_eq
  decide +kernel

def vector23 : List ℕ := List.flatMap (unpack 24)
  [83549000000034353000000019736000000000000000000014853000000000000000000000000000000000000000000007740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  2056769000000170185000001653777000000000000000001611989000000000000000001449276000000000000000000215143000000110012000000040833000000000000000000027481000000000000000000000000000000000000000000012409000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  2814595000000224105000002203745000000010663000002031893000000008454000001745110000000000000000000573790000000136794000000249879000000000000000000115848000000000000000000000000000000000000000000278996000000000000000000172712000000000000000000069980000000000000000000000000000000000000,
  3141153000000354806000002415421000000088815000002220199000000080249000001868066000000049286000000719689000000185739000000327516000000018087000000163449000000013739000000009278000000000000000000350557000000007258000000212442000000000000000000088227000000000000000000000000000000000000,
  419078000000051713000000030590000000000000000000233027000000000000000000000000000000000000000000269514000000000000000000000000000000000000000000183487000000000000000000000000000000000000000000031280000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  3465184000000481687000002275057000000025069000002454740000000018319000001944275000000000000000000641642000000155842000000060880000000000000000000262061000000000000000000000000000000000000000000057172000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  5019047000000914252000003251031000000199369000003174908000000104920000002378198000000000000000001361487000000324004000000444020000000059560000000463214000000036644000000020709000000000000000000452680000000015086000000240355000000000000000000101321000000000000000000000000000000000000,
  10558764000005695731000007970204000004361423000003750386000000378305000002656906000000072719000006480948000004855744000004860286000004040511000000811984000000212332000000128493000000000000000004737869000003901269000004004862000003448276000000318221000000128370000000043879000000000000,
  858689000000291741000000222677000000132451000000414803000000061088000000029404000000000000000000410541000000020355000000013013000000000000000000254827000000000000000000000000000000000000000000047331000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  4698920000000931594000002857915000000197329000003000743000000101803000002238331000000000000000001158144000000246850000000198116000000000000000000459073000000000000000000079429000000000000000000240129000000042754000000023154000000000000000000017097000000000000000000000000000000000000,
  6824681000001588885000004061366000000457704000003956825000000240953000002759082000000014433000002231808000000521090000000686429000000086974000000793532000000054965000000127337000000000000000000745881000000074982000000293322000000000000000000134477000000000000000000000000000000000000,
  14375926000008092231000010399920000006051311000004817365000000689485000003142183000000130054000009158934000006626554000006622914000005434277000001319517000000326230000000308411000000026463000006485911000005280571000005321408000004609781000000436349000000180658000000065160000000000000,
  1263293000000395900000000428899000000186165000000554888000000089083000000044643000000000000000000669081000000031501000000140475000000000000000000342346000000000000000000000000000000000000000000225617000000000000000000104932000000000000000000053448000000000000000000000000000000000000,
  5804943000001229101000003402898000000329134000003521264000000196722000002445109000000039699000001775555000000336396000000430249000000015876000000718774000000012212000000114261000000000000000000527458000000063582000000161520000000000000000000090820000000000000000000000000000000000000,
  8572976000002286957000005004173000000870752000004874105000000591761000003228947000000252029000003331903000000920485000001211715000000325021000001356225000000273112000000358041000000158983000001164398000000159588000000494179000000030040000000254384000000021373000000013552000000000000,
  16998531000009479601000011995433000007017497000005952316000001165082000003708065000000427042000011033670000007647239000007747840000006191651000002045451000000631499000000612212000000231185000007453637000005822806000005967503000005036025000000621796000000226250000000090393000000000000,
  1616073000000563687000000597300000000259978000000681185000000135419000000071919000000000000000000917795000000135394000000263424000000046708000000432385000000030535000000018041000000000000000000317357000000013357000000148959000000000000000000078508000000000000000000000000000000000000,
  7076617000001979903000004158290000000780120000003966284000000386213000002594128000000059282000002774174000000950697000001029282000000399256000001035802000000153743000000190768000000000000000001132688000000481713000000553951000000278552000000254450000000085544000000035856000000000000,
  10339177000003312574000006076036000001508325000005550101000000912188000003517989000000351240000004732658000001762808000002068913000000866504000001855055000000521057000000541292000000221900000001927129000000689729000000984583000000379818000000468312000000135650000000064396000000000000,
  19287806000010811609000013460908000007888441000006858853000001567954000004155816000000569995000012891634000008764454000008960638000006951647000002737620000000945720000000931693000000331788000008455012000006547936000006645782000005549140000000887441000000371569000000165383000000016587,
  5743933000000676916000004320985000000307160000004339192000000171660000003423293000000012803000004909418000000204056000003887250000000069121000003995669000000046265000003293391000000000000000003724578000000021073000003282937000000000000000003165802000000000000000002857143000000000000,
  12575258000002476846000008906548000001009582000008623221000000601977000006705935000000108900000007988329000001329835000005601234000000573454000005512580000000303955000004182959000000022681000005434413000000653550000004450396000000382192000004022666000000122607000003482420000000000000,
  16353788000004042521000011184994000001888063000010560767000001271213000007890518000000495554000010399087000002339190000006965365000001171815000006650990000000794930000004775073000000330443000006520872000000977714000005105916000000566077000004453141000000239754000003685963000000050531,
  25653210000011763916000018842008000008444587000012089942000002054052000008702145000000814674000018864504000009536268000014100669000007416123000007726133000001328994000005320534000000529421000013185099000006922426000010873729000005806078000004934841000000501869000003833226000000086560,
  7421342000000960485000005753254000000482255000005738951000000333042000004679506000000133726000006503090000000443943000005263428000000215980000005341554000000181298000004505306000000099305000004932594000000072370000004368494000000025491000004228196000000018584000003821577000000000000,
  14932425000003039844000010773310000001308847000010452123000000879201000008265207000000277897000010176940000001801607000007364750000000818977000007238830000000525276000005669514000000154077000007031329000000819138000005810044000000450107000005335312000000159573000004647468000000000000,
  19118534000004799420000013215086000002263420000012551428000001623204000009560493000000712551000012946070000002981720000008871904000001482815000008517514000001077728000006361224000000504265000008309748000001258654000006557709000000671339000005854245000000308326000004917996000000074453,
  28613499000012632825000020987082000008890750000014178708000002461047000010445312000001071785000021579147000010278284000016108881000007790771000009677411000001659012000006971087000000738777000015053123000007254503000012373561000005940387000006369494000000584990000005088350000000119529,
  8051264000001088573000006277182000000561021000006250124000000406156000005130186000000185199000007088105000000549181000005758245000000280998000005824421000000241127000004934324000000141326000005351060000000099673000004739196000000038998000004590144000000028889000004146078000000000000,
  15949872000003363167000011552213000001494451000011193123000001038702000008870120000000367560000011106345000002078632000008089174000000977835000007926394000000657358000006237321000000226671000007666903000000952238000006331415000000523528000005822439000000205878000005061469000000014623,
  20462737000005350528000014122718000002533036000013487780000001931100000010244239000000850680000014150177000003448157000009689562000001696729000009363886000001327624000006979633000000601350000009125051000001534875000007135888000000779087000006456478000000443493000005361055000000101953,
  30069707000013259148000021952755000009199110000015181525000002815319000011165127000001232126000022874883000010807105000016972245000008034149000010577124000001945711000007616053000000850663000015920454000007570244000012974521000006063071000007001578000000741556000005541360000000151397]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct23 : sums tailCaps 4096 1 = vector23 := by
  apply equalRows_eq
  decide +kernel

def vector24 : List ℕ := List.flatMap (unpack 24)
  [826751000000396897000000396644000000190601000000396541000000189123000000187997000000085554000000615855000000272541000000272244000000122359000000272644000000120898000000119080000000055854000000282652000000115784000000114164000000053342000000112954000000052671000000051811000000024421,
  1982150000001067893000000944380000000504248000000983477000000538669000000425274000000206755000001344240000000631001000000629146000000296161000000628359000000293124000000289766000000134240000000631857000000282660000000280602000000128303000000279279000000126740000000124772000000058634,
  3105535000001794643000001460246000000775729000001511680000000825198000000725953000000331450000002242911000001206186000001018145000000482637000001022620000000486896000000516235000000209220000001063072000000607283000000411948000000200618000000409419000000198511000000196121000000091017,
  3890097000002171928000001858481000000962698000001955554000001017248000000929907000000426353000002884207000001532013000001324961000000640794000001407766000000649107000000694595000000287995000001361473000000795305000000570333000000281960000000569634000000282764000000289647000000122873,
  3039554000001178009000001774018000000521504000001134282000000522217000000534360000000228791000002186482000000788676000001284812000000327412000000690738000000323720000000319292000000149032000000692173000000310828000000307221000000142375000000304581000000140608000000138358000000065133,
  7146260000002811036000003397466000001288594000002742434000001337737000001207598000000556090000005351667000001813468000002441783000000798840000001787565000000793102000000790234000000358533000002538114000000778332000000797605000000342979000000843229000000338961000000334013000000156423,
  10053642000004545110000004873570000002165897000004219044000002230957000002117813000001092459000007486287000002973374000003382804000001253397000002724741000001257252000001300580000000561146000003663796000001414249000001183167000000540263000001237926000000535862000000532347000000243063,
  12255593000005658276000006129489000002757112000005361583000002906466000002679143000001444732000009260109000003864615000004351260000001699589000003647959000001778379000001731420000000808862000004286373000001780233000001509407000000719897000001567218000000718705000000727170000000329589,
  4514365000001812250000002610469000000824196000001760738000000824369000000840633000000374660000003302886000001255053000001921490000000537227000001133706000000532312000000527571000000242544000001132742000000516036000000515710000000231906000000517112000000229128000000225661000000105884,
  142709507000129161835000005260551000002197832000125188027000116352603000001929021000000935160000123561204000112085722000003836146000001439322000108685050000101272372000001269470000000585023000003774178000001249238000001279540000000561079000001345076000000555265000000548789000000254465,
  173918098000156705831000007961463000003571417000152053184000140588063000003652817000001734935000150334557000135704066000005771035000002227495000131750549000122064067000002433373000000929446000005893687000002239164000002306664000000917775000002403356000000934466000001212648000000396479,
  182371151000163294279000009828263000004439253000158588805000146135234000004546906000002252901000157529936000141353537000007242740000002892018000137365239000126825325000003135014000001302205000006886999000002781116000002867400000001199231000002972749000001222911000001569362000000545285,
  6249924000002901009000003331188000001138978000002418608000001149807000001224631000000524838000004765131000002191244000002481245000000762332000001636844000000767241000000813434000000332960000001888347000001109321000000683388000000319081000000684990000000315634000000311636000000144950,
  190021285000172700441000006778978000002950196000166890593000155169215000002697569000001274762000164774879000150058125000005026159000001992003000145024313000135120057000001857370000000809411000005198265000002191828000001725562000000783755000001799184000000780508000000785091000000348948,
  231160783000209170373000010105596000004613493000202434901000187308718000004811074000002229994000200157503000181420818000007464520000002988238000175637385000162784309000003339221000001260406000007810311000003404972000003055419000001250455000003166567000001277229000001662170000000547835,
  242234739000217989925000012466224000005799098000211055047000194701679000006044186000002987024000209629709000189030135000009354622000003935526000183062788000169164793000004332831000001851717000009254539000004290822000003885114000001733366000004004881000001766003000002235193000000864891,
  8198540000004407485000004694448000002225954000003750966000002229066000002310913000001429211000005561178000002691230000002858019000000949029000001995213000000957481000001023032000000424092000002318431000001416026000000850410000000409398000000852177000000406689000000405524000000183181,
  207925512000188872525000008907705000004571856000182443761000169462168000004290002000002559501000179303114000163182298000005883743000002472504000157638804000146697257000002349285000001083361000006056839000002709383000002085891000000974979000002180825000000972913000000983751000000443053,
  252790996000228618153000012682554000006511978000221155103000204444376000006689868000003695519000217878330000197355800000008666537000003667699000190974096000176806516000004045945000001659411000008984188000004092153000003614445000001547329000003747652000001576579000001998196000000717957,
  264876998000238270613000015285205000007855684000230553490000212509852000008084016000004566480000228212501000205684746000010750838000004747172000199062782000183768811000005168947000002348019000010626404000005119864000004560712000002115147000004701605000002149088000002659328000001103009,
  9301043000005274868000005373842000002774295000004459298000002814673000002771567000001813454000006243477000003198569000003187409000001182855000002358068000001232352000001180134000000529635000002734200000001750337000001018949000000540546000001058169000000573820000000465957000000221980,
  214757660000194922998000010119688000005500163000188103887000174596757000005051146000003156962000184897338000168147847000006597403000002976065000162256966000150890544000002701119000001320144000006771395000003232317000002412010000001211842000002556891000001252226000001135049000000545464,
  261119259000235911573000014224339000007636035000227959406000210583417000007593767000004380036000224751517000203385770000009650338000004325222000196570872000181861820000004505599000001958861000009894098000004706218000004071493000001838784000004220082000001911710000002210385000000855788,
  273634865000245897156000016963357000009064541000237652014000218892920000009057313000005295971000235450988000212001215000011847073000005475935000204909028000189034242000005683577000002684783000011641486000005801858000005081102000002446247000005227449000002521182000002907089000001265821,
  9857808000005661924000005702250000003022707000004817104000003069414000002981048000001980797000006615798000003440536000003375802000001312150000002578590000001374291000001281959000000602417000002932299000001906534000001118388000000618996000001168663000000663496000000519074000000264648,
  217740201000197445264000011037534000006212757000190507002000176698996000005687584000003680610000187391316000170263659000007305355000003519877000164272974000152658279000003184024000001714683000007428795000003759904000002866091000001590871000003023986000001641903000001479444000000842119,
  265311055000239441435000015859778000008944233000230874324000213112245000008371363000005005367000227843553000205968735000010580073000005006732000199024725000184001663000005110802000002441842000010705979000005337203000004639809000002295109000004788432000002377663000002631509000001211827,
  278127198000249665741000018773174000010511113000240699111000221526602000009879650000005952568000238707320000214705755000012844826000006200111000207472014000191262625000006325810000003194244000012509234000006471453000005685962000002928120000005828721000003011495000003351855000001639933,
  10770477000006439767000005945790000003209651000005536482000003705675000003125306000002102377000007386208000004096383000003563913000001452764000003184301000001910289000001387095000000690350000003106664000002034468000001231215000000704654000001277721000000751787000000593755000000331266,
  219731437000199135287000011571746000006623182000192112812000178108143000006039000000003970518000189093106000171715537000007741881000003858667000165648797000153873160000003468100000001954573000007801001000004041080000003126223000001798004000003278610000001850540000001670430000001009362,
  267791238000241519349000016671624000009573196000232711070000214701146000008796713000005342471000229816679000207619813000011122862000005408347000200597878000185372843000005458583000002722616000011156489000005663375000004955842000002534751000005094045000002618328000002861280000001403068,
  280742543000251841782000019658944000011194589000242601019000223160787000010327547000006303547000240765015000216412855000013423371000006622887000209099793000192671970000006692245000003486612000012991222000006814250000006019732000003178096000006153205000003262066000003592609000001838249]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct24 : sums tailCaps 1 4096 = vector24 := by
  apply equalRows_eq
  decide +kernel

def vector25 : List ℕ := List.flatMap (unpack 24)
  [166133000000000000000000102987000000000000000000037922000000000000000000000000000000000000000000011332000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  240836000000003726000000126243000000000000000000047684000000000000000000000000000000000000000000043739000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025234000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  359426000000046355000000164686000000018929000000075985000000012932000000007916000000000000000000096043000000005941000000004077000000000000000000003281000000000000000000000000000000000000000000032183000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  582761000000196395000000294029000000104159000000147369000000052825000000027645000000000000000000272724000000129216000000103279000000069784000000059743000000031417000000014964000000000000000000057556000000010328000000006587000000000000000000005146000000000000000000000000000000000000,
  243852000000007795000000142499000000000000000000054680000000000000000000000000000000000000000000017444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  541255000000121705000000215368000000000000000000182876000000073368000000023240000000000000000000109330000000014657000000008739000000000000000000006661000000000000000000000000000000000000000000037183000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  1583877000000509461000000486263000000028342000000439794000000107812000000196202000000000000000000702204000000294844000000197730000000000000000000180945000000000000000000136426000000000000000000123773000000039479000000017144000000000000000000011929000000000000000000000000000000000000,
  2169215000000809413000000742065000000161696000000648806000000181679000000270113000000009821000001121067000000526863000000385426000000097881000000340951000000045747000000186409000000000000000000214852000000063348000000030971000000000000000000055314000000000000000000000000000000000000,
  503721000000152103000000188861000000000000000000081329000000000000000000000000000000000000000000207165000000122400000000027863000000000000000000017449000000000000000000000000000000000000000000007307000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  1607014000000351071000000821781000000006226000000332267000000102709000000034401000000000000000000999112000000169137000000559553000000000000000000096646000000000000000000000000000000000000000000596082000000000000000000448431000000000000000000057046000000000000000000000000000000000000,
  3241039000000945474000001346700000000090860000000769706000000193363000000307146000000035299000001952123000000572081000000935381000000010950000000359457000000008142000000187284000000000000000000829150000000056809000000563929000000000000000000086770000000000000000000000000000000000000,
  4138876000001401643000001735628000000282646000001109191000000327054000000425278000000057585000002586971000000909862000001224856000000148984000000597883000000079122000000261267000000000000000001030457000000129385000000634484000000023907000000172390000000015545000000009147000000000000,
  664713000000235871000000233221000000015721000000113258000000011103000000006994000000000000000000297517000000168510000000040835000000000000000000026245000000000000000000000000000000000000000000011484000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  2379165000000571880000001144607000000080595000000621780000000155023000000061991000000000000000001591798000000313614000000816797000000045393000000299157000000024432000000012702000000000000000000809725000000008999000000603773000000000000000000080683000000000000000000000000000000000000,
  4605562000001490128000001839321000000202584000001427089000000476945000000412828000000051085000003010711000000997373000001313342000000071356000000875919000000238085000000255678000000000000000001340368000000261639000000787307000000000000000000332394000000171527000000030460000000000000,
  10071621000002074327000006336430000000432203000005865622000000687135000004256346000000086372000007604506000001436166000005183934000000236467000004686492000000368553000003580658000000006480000001640143000000395454000000889863000000035333000000480599000000229363000000050782000000000000,
  896186000000305397000000357031000000023782000000226290000000017108000000089995000000000000000000482778000000218955000000138008000000000000000000116229000000000000000000069109000000000000000000071354000000029490000000014379000000000000000000010300000000000000000000000000000000000000,
  3177013000000973652000001457277000000160630000000880956000000198260000000184012000000008582000002196029000000592532000001030158000000064874000000483375000000036065000000102367000000000000000000956927000000049399000000674290000000000000000000102152000000000000000000000000000000000000,
  5759356000002115303000002286554000000347698000001863381000000630871000000593689000000086848000003882629000001449612000001615061000000123740000001205730000000343792000000389658000000016715000001611463000000382918000000893322000000007101000000438690000000234218000000044426000000000000,
  12906068000002873176000008248821000000671979000007757781000000943159000005753531000000193063000009938599000002041896000006765966000000372789000006290822000000566979000004869402000000089419000002043717000000625952000001071836000000105072000000672002000000363779000000124625000000051734,
  1067970000000393040000000452771000000067516000000320966000000056993000000152195000000026918000000583237000000258577000000189123000000009507000000161812000000007184000000096972000000000000000000100761000000043086000000021857000000000000000000015932000000000000000000000000000000000000,
  4137272000001670571000002119436000000662111000001498345000000670876000000665692000000410824000002956305000001137761000001557103000000454577000000968276000000408639000000486236000000319489000001102656000000103160000000753016000000019332000000142748000000013153000000008024000000000000,
  7013371000003019224000003129967000000976435000002653337000001236095000001184695000000576319000004882862000002166001000002289790000000615044000001835824000000829587000000864734000000408587000001829816000000474441000001005029000000034373000000516515000000272312000000059762000000000000,
  14775989000003873934000009621039000001361622000009068580000001609723000006810491000000727682000011473429000002843185000007902295000000917928000007376001000001107702000005752498000000522370000002321424000000762745000001219609000000159562000000786267000000431704000000165423000000073487,
  1291294000000534962000000526741000000088702000000488892000000166915000000206088000000039524000000771319000000376397000000241703000000014762000000305472000000100239000000134737000000000000000000235899000000133557000000051099000000000000000000126499000000077822000000023804000000000000,
  4757114000002082845000002452104000000858109000001924966000000961603000000906067000000556450000003467194000001474406000001824465000000603822000001328612000000655008000000680665000000431759000001315211000000232144000000817905000000028911000000292374000000113477000000041124000000000000,
  7799437000003544859000003561461000001238326000003179930000001599141000001485540000000765271000005531113000002597294000002639673000000818987000002281667000001139036000001110940000000558369000002094223000000635574000001097841000000058622000000697762000000395745000000107510000000009968,
  15929170000004572620000010369698000001769451000009786234000002004802000007277257000000939525000012454671000003438812000008542175000001262130000007988680000001445764000006144104000000693021000002726541000001051025000001434115000000295423000000985211000000569425000000225443000000093906,
  1619835000000791922000000609514000000128385000000739320000000378286000000246650000000060796000000885766000000450694000000293114000000039673000000383422000000152561000000166544000000014051000000299926000000176223000000071535000000006304000000172514000000108704000000035189000000000000,
  5410621000002550267000002696066000001016755000002402200000001320875000001064265000000671259000003832635000001701326000002012626000000731926000001581092000000811912000000816160000000529173000001511029000000344367000000897400000000080334000000432329000000192857000000095462000000036457,
  8565153000004083589000003863171000001435653000003728130000002004345000001681108000000907209000005985826000002879327000002876392000000980083000002591013000001331302000001279346000000680202000002334754000000774029000001199702000000125837000000867832000000493488000000177090000000059192,
  16837604000005180268000010787101000002021379000010410623000002427316000007533825000001092668000013035639000003783545000008883193000001474723000008363444000001652268000006366074000000825141000003022617000001236789000001581102000000403016000001167076000000675100000000302355000000148880]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct25 : sums tailCaps 8192 1 = vector25 := by
  apply equalRows_eq
  decide +kernel

def vector26 : List ℕ := List.flatMap (unpack 24)
  [468415000000277141000000190601000000094063000000188923000000093073000000091934000000042690000000280598000000133430000000131978000000061030000000130934000000060278000000059316000000027916000000127639000000057630000000056741000000026653000000056075000000026316000000025880000000012209,
  1378511000000602024000000533903000000231732000000711965000000231047000000233006000000102803000000953736000000339852000000365589000000147071000000520977000000145366000000143276000000067047000000292376000000139389000000137607000000064039000000136287000000063241000000062218000000029308,
  1924192000000848863000000792017000000351275000001015127000000350546000000354255000000161632000001395623000000527010000000566274000000232190000000762590000000230514000000229597000000104205000000496631000000225925000000229906000000099686000000236839000000098519000000097082000000045462,
  2324195000001066248000000999520000000487266000001272540000000485432000000488690000000254409000001634697000000654005000000695890000000303081000000899838000000301247000000300958000000141443000000620895000000295066000000300548000000136336000000308924000000135306000000134592000000061188,
  1319589000000644057000000532039000000253242000000533656000000251158000000249432000000114003000000898597000000361893000000361680000000163022000000363136000000161065000000158593000000074467000000434873000000154168000000151944000000071109000000150287000000070216000000069063000000032561,
  4325579000002421604000002319752000001538402000001576179000000600762000000602138000000275213000002323784000000883997000000920914000000394094000001132069000000389936000000385208000000178933000000916595000000375583000000372595000000170977000000370781000000168886000000166228000000078173,
  5934492000003368894000003201535000002087535000002358288000001000116000000933651000000440222000003386964000001439821000001412923000000647551000001711137000000674335000000597308000000278635000001364271000000585045000000589395000000266991000000598222000000264108000000260754000000121320,
  7154068000004021535000003905078000002456013000003003442000001343094000001292127000000635114000004267132000001881894000001924605000000864135000002148771000000903062000000841951000000382434000001867398000000806126000000906467000000374645000000838213000000377024000000398982000000163623,
  2181859000001020354000001010113000000429700000001020729000000436950000000537126000000185934000001367405000000577493000000576838000000266098000000578414000000263133000000259575000000121100000000670953000000252751000000249948000000115688000000247943000000114260000000112430000000052923,
  6502366000003635975000003600204000002251077000002561140000001015070000001149570000000452458000003489891000001473659000001457804000000651071000001688143000000647756000000651323000000291350000001463120000000657291000000595906000000278723000000593106000000275478000000271480000000127102,
  8867198000005029607000004907314000003053003000003722969000001618690000001671477000000707972000005083902000002327906000002216809000001049712000002556585000001088876000001000887000000456260000002157752000001002792000000940777000000439781000000949857000000436624000000435162000000197512,
  11017976000006378911000006315812000003969193000005014500000002479151000002546653000001332456000006724048000003335850000003305241000001708852000003540357000001759492000001687245000000927898000002864053000001322278000001385385000000599877000001290734000000603488000000635673000000267946,
  2850338000001330313000001364359000000581015000001391955000000591427000000727155000000256826000001847913000000797640000000807595000000368659000000823640000000365719000000363600000000165919000000934051000000357147000000362063000000158678000000372398000000156802000000154466000000072411,
  8104213000004518787000004503164000002752222000003360744000001415746000001596561000000674227000004519804000001975160000001965113000000887464000002200685000000884608000000893515000000400526000001978855000000903363000000832407000000384496000000843984000000380741000000376836000000174054,
  11159122000006390999000006272436000003894182000004795971000002189779000002282470000001037133000006654007000003203042000003091295000001559418000003275138000001452785000001362567000000643670000002973492000001475487000001398456000000723694000001284062000000589583000000588958000000271405,
  13809090000008107014000008039040000005086713000006394245000003287704000003384920000001848733000008708496000004515147000004479903000002449702000004517478000002325857000002242526000001276071000003837474000001897078000001954017000000957579000001697867000000804101000000839207000000376102,
  3743457000001776176000001671403000000773493000001786672000000864677000000872026000000336244000002558954000001145151000001023809000000506310000001118437000000573587000000449869000000210158000001100559000000441555000000448766000000201596000000462771000000199535000000197246000000091387,
  9986049000005402625000005260755000003187993000004187977000001920959000001996618000000863096000006032876000002631679000002512835000001177408000002844831000001266499000001178015000000513220000002628960000001144015000001114775000000501731000001137116000000504755000000542955000000220152,
  13532390000007553666000007298876000004503413000005842894000002829910000002808276000001297084000008559188000004074212000003856353000001993078000004086292000001933546000001748142000000813664000003854429000001840735000001811884000000931230000001662730000000761389000000810946000000346940,
  16456654000009438050000009232023000005812919000007601362000004032411000004008605000002181674000010841213000005523412000005383695000002981303000005462077000002893074000002710813000001508591000004822013000002309942000002422902000001197697000002128647000000999753000001087029000000467400,
  4279521000002038785000001907804000000903174000002061866000001022196000000990861000000397392000003000009000001364733000001207449000000611958000001347552000000703814000000543946000000256559000001259913000000530331000000542416000000248972000000558576000000248249000000250281000000110345,
  11063263000005941801000005758107000003462046000004719780000002218240000002265502000000996503000006915413000003063874000002896116000001385418000003284179000001506702000001393329000000612784000003031444000001344457000001317076000000602906000001343328000000609456000000666354000000267529,
  15027292000008312743000008038293000004920018000006635316000003255668000003241100000001520709000009756916000004691924000004408194000002326743000004712388000002282937000002072143000000995582000004467639000002166758000002127326000001122227000001997190000000940847000001010747000000455784,
  18137160000010310084000010074145000006295220000008512963000004532780000004505608000002447970000012169205000006220608000006011649000003370055000006168532000003292922000003083211000001728056000005503277000002672694000002774277000001413505000002503569000001200564000001308237000000591979,
  5385500000002940826000002814752000001686055000002239738000001140378000001094281000000472690000004037224000002226617000002068346000001366470000001498161000000804866000000631656000000321521000002002117000001202833000001205320000000858575000000609542000000279902000000282906000000130081,
  12679537000007207333000007012015000004514639000005097050000002473346000002495960000001160532000008386304000004232577000004050188000002367174000003588403000001708524000001574279000000738395000004053571000002225496000002185396000001380374000001475982000000693605000000755774000000323923,
  16892573000009723178000009453194000006074014000007150845000003580977000003560808000001732816000011425032000005982901000005686392000003396323000005118497000002540956000002315084000001160964000005612406000003129699000003073030000001962146000002187906000001058935000001134237000000538612,
  20106549000011784395000011546722000007483470000009092117000004897548000004857578000002678640000013916679000007560542000007334578000004467973000006621450000003579909000003350510000001908687000006692995000003663654000003742798000002268454000002720587000001334336000001442910000000681358,
  5825833000003286932000003165191000001977498000002346134000001209959000001162748000000519508000004443129000002554800000002396518000001646552000001588630000000866821000000689704000000364035000002282562000001451794000001450385000001081095000000649759000000309360000000312158000000153319,
  13415052000007736408000007566654000004932449000005348405000002622229000002660053000001251932000009050068000004718056000004557264000002755616000003802035000001834472000001712682000000814673000004497102000002570582000002550229000001672952000001590729000000756361000000837760000000365301,
  17836644000010401424000010143643000006590071000007544139000003832051000003815870000001888676000012263866000006596699000006306419000003869710000005449581000002753821000002527241000001291858000006121733000003514666000003480280000002282340000002336842000001139249000001236691000000590487,
  21116481000012507555000012275991000008025803000009529033000005179411000005137413000002851540000014807496000008210050000007985606000004962783000006986537000003816842000003582113000002053179000007223812000004061150000004161633000002595253000002881916000001421360000001551144000000735857]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct26 : sums tailCaps 1 8192 = vector26 := by
  apply equalRows_eq
  decide +kernel

def vector27 : List ℕ := List.flatMap (unpack 24)
  [181521000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157978000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  234580000000005362000000003398000000000000000000002649000000000000000000000000000000000000000000191030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  310643000000020292000000036110000000000000000000032952000000000000000000022518000000000000000000224200000000011573000000006120000000000000000000004487000000000000000000000000000000000000000000002253000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  456169000000106306000000063481000000001962000000052989000000001582000000028162000000000000000000351600000000091460000000024373000000000000000000016119000000000000000000000000000000000000000000099180000000067070000000014305000000000000000000008897000000000000000000000000000000000000,
  286359000000021566000000009005000000000000000000006211000000000000000000000000000000000000000000213523000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  456853000000034158000000051319000000000000000000048456000000000000000000000000000000000000000000316184000000000000000000030760000000000000000000014661000000000000000000000000000000000000000000004980000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  1274486000000066047000000111369000000004160000000713079000000003186000000032194000000000000000001041450000000017135000000046295000000000000000000622937000000000000000000000000000000000000000000589345000000000000000000000000000000000000000000523561000000000000000000000000000000000000,
  1733161000000276401000000236293000000077579000000943227000000070200000000099541000000050227000001380970000000143430000000087660000000008006000000771278000000005637000000003541000000000000000000841849000000092113000000020935000000000000000000641641000000000000000000000000000000000000,
  348655000000030898000000013521000000000000000000009516000000000000000000000000000000000000000000253569000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018199000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  814350000000073219000000273491000000012705000000087729000000008143000000004740000000000000000000394787000000003490000000043366000000000000000000021427000000000000000000000000000000000000000000029555000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  2159172000000290973000000545938000000143199000001015926000000042744000000052692000000000000000001534622000000172006000000190341000000106270000000871320000000024444000000009624000000000000000000823262000000006333000000003893000000000000000000701082000000000000000000000000000000000000,
  2858533000000589372000000805899000000270042000001382289000000141893000000189371000000069552000002052907000000349528000000320884000000139623000001123833000000038012000000058819000000000000000001177449000000108754000000068134000000000000000000895878000000000000000000036484000000000000,
  561093000000179182000000039352000000000000000000163036000000122700000000016375000000000000000000289394000000009396000000005275000000000000000000003940000000000000000000000000000000000000000000026297000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  1245325000000305756000000394284000000018714000000296157000000159535000000027011000000000000000000519322000000055899000000067421000000000000000000037429000000000000000000000000000000000000000000097021000000034235000000011286000000000000000000007435000000000000000000000000000000000000,
  2832315000000616889000000767344000000201711000001337965000000219037000000089396000000005992000001839263000000290273000000275634000000144504000000977719000000034813000000014396000000000000000000975145000000050774000000019646000000000000000000769931000000000000000000000000000000000000,
  3674852000000986248000001108452000000372530000001787188000000354179000000271619000000099640000002468802000000518937000000465796000000207856000001295092000000070846000000096795000000013811000001380197000000167627000000106886000000004822000000997366000000003638000000051086000000000000,
  732994000000237608000000055396000000003667000000297177000000166440000000023792000000000000000000389289000000014074000000008150000000000000000000081511000000000000000000000000000000000000000000101463000000000000000000000000000000000000000000065920000000000000000000000000000000000000,
  1609736000000466889000000497549000000064858000000514067000000250521000000071285000000028894000000700414000000090841000000093633000000006757000000146864000000004885000000003144000000000000000000213303000000048055000000016733000000000000000000090386000000000000000000000000000000000000,
  3402199000000891541000000949372000000295431000001634097000000339625000000153757000000043871000002181709000000410941000000356756000000185476000001147139000000056226000000026541000000000000000001172316000000098102000000051218000000016976000000893118000000010060000000005543000000000000,
  4342721000001315327000001335271000000491153000002138232000000501766000000359969000000149257000002885616000000681128000000580448000000266462000001504743000000111348000000125995000000020251000001608217000000227937000000152923000000027855000001137045000000017791000000063248000000000000,
  905553000000340367000000133143000000054877000000377656000000201693000000035921000000000000000000518325000000087622000000067581000000042974000000137786000000017456000000007979000000000000000000139091000000005446000000003442000000000000000000090574000000000000000000000000000000000000,
  1940341000000634146000000659697000000146432000000668481000000310874000000129148000000040844000000933435000000194555000000205875000000061875000000252129000000028524000000041307000000000000000000304680000000059834000000048698000000000000000000146865000000000000000000023414000000000000,
  3850052000001118264000001166772000000404707000001841038000000420090000000236758000000064008000002500723000000557568000000505884000000260640000001288881000000092418000000079041000000003826000001305357000000125393000000100678000000024618000000971247000000015012000000036639000000000000,
  4858520000001582584000001592444000000625432000002382282000000603781000000464787000000183312000003258891000000861295000000761747000000362648000001675842000000165357000000196146000000035670000001769327000000270766000000219889000000046025000001232173000000032390000000105487000000007148,
  994132000000389236000000177822000000080732000000419153000000221526000000047237000000005172000000579751000000118475000000097291000000059815000000163231000000025277000000012061000000000000000000154550000000008401000000005424000000000000000000099483000000000000000000000000000000000000,
  2264290000000742357000000843348000000204208000000827309000000359259000000197782000000064168000001153095000000267485000000348687000000100415000000341407000000054606000000090780000000010952000000359228000000077868000000069205000000004218000000173690000000003226000000033413000000000000,
  4345174000001338438000001470939000000548460000002116475000000552014000000392016000000157226000002863187000000731303000000757123000000379959000001475643000000195149000000207994000000081224000001451251000000217893000000193315000000092029000001070596000000079486000000107493000000054319,
  5411871000001839164000001934941000000795838000002695819000000760937000000645482000000296366000003669208000001066788000001046486000000506103000001894289000000290783000000348147000000131656000001942745000000384316000000333565000000130637000001352132000000113526000000193198000000076052,
  1080754000000442652000000219943000000106553000000454973000000239680000000058296000000007998000000652571000000162718000000132027000000080982000000191366000000037919000000019329000000000000000000194455000000032816000000025386000000013033000000116636000000008301000000004809000000000000,
  2742201000000864783000000994378000000274114000001133967000000402344000000239300000000079322000001348911000000363297000000473341000000153988000000406060000000082641000000118840000000016266000000442252000000114401000000118858000000022227000000201424000000015060000000043107000000000000,
  4957045000001515626000001683017000000658614000002518100000000630884000000470558000000200322000003132313000000874723000000935058000000469968000001583947000000255050000000268356000000112278000001577417000000284539000000275488000000134838000001128417000000115185000000140659000000075038,
  6066748000002038380000002167529000000920010000003125504000000853260000000735617000000348247000003966830000001229513000001242227000000608658000002019190000000362751000000418666000000170755000002084840000000462598000000426157000000181460000001420315000000157574000000233055000000102545]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct27 : sums tailCaps 16384 1 = vector27 := by
  apply equalRows_eq
  decide +kernel

def vector28 : List ℕ := List.flatMap (unpack 24)
  [229793000000105822000000107598000000046754000000110668000000046203000000045529000000021324000000136140000000066125000000065190000000030482000000064491000000030098000000029607000000013955000000062065000000028751000000028288000000013322000000027941000000013153000000012934000000006104,
  541356000000248124000000250684000000113418000000254861000000112347000000111297000000051265000000359940000000161515000000160624000000073304000000160312000000072407000000071279000000033506000000166264000000069263000000068230000000031993000000067455000000031588000000031069000000014652,
  1047840000000634465000000398615000000205071000000597024000000386970000000167641000000079991000000531133000000247030000000246293000000114558000000246145000000113344000000111980000000052007000000252535000000109171000000108300000000049695000000107748000000049085000000048316000000022720,
  1377788000000814615000000587550000000279248000000828734000000503112000000292473000000111304000000751705000000343911000000392796000000163282000000396636000000166903000000211555000000070170000000307999000000141370000000140294000000067273000000139527000000066561000000065757000000030533,
  575103000000272705000000274031000000125203000000277328000000123844000000122262000000056905000000375177000000177494000000175447000000081352000000173984000000080345000000079055000000037221000000169552000000076791000000075590000000035534000000074692000000035087000000034505000000016279,
  1500077000000744435000000696322000000308164000000672174000000307778000000315697000000136966000000989370000000497255000000421034000000195925000000419184000000193624000000190775000000089390000000422269000000185529000000183057000000085366000000181233000000084301000000082932000000039077,
  2576350000001458177000001115303000000514927000001298703000000759454000000481305000000214933000001524304000000760079000000701322000000308728000000654519000000306459000000305581000000138873000000683212000000302049000000323934000000132798000000279549000000131227000000129272000000060611,
  3256525000001828847000001496089000000676616000001728679000000977298000000712606000000288990000002008582000000990045000001002812000000424536000000953678000000429002000000491022000000188183000000857518000000396652000000424527000000181183000000372073000000179738000000178708000000081536,
  979234000000450164000000461146000000206154000000485655000000204649000000203900000000092639000000662978000000296352000000301206000000132486000000317707000000130898000000128901000000060508000000269223000000125300000000123510000000057779000000122180000000057057000000056122000000026457,
  2425448000001179389000001123047000000498171000001117304000000497869000000510271000000223708000001655016000000798139000000708069000000320447000000730366000000317154000000313540000000145407000000682106000000305998000000304568000000138941000000304637000000137245000000135091000000063520,
  3898750000002121086000001746911000000814070000001957632000001078686000000782009000000362982000002454595000001195635000001129306000000498185000001092475000000494826000000493993000000226466000001073940000000487724000000519097000000217050000000462653000000214745000000212115000000098586,
  4973552000002737347000002295413000001082048000002595913000001444030000001096129000000485049000003270639000001630606000001567030000000701041000001562984000000740976000000743089000000312215000001455884000000713479000000690113000000314121000000656515000000343727000000285281000000132979,
  1330912000000651544000000664649000000331706000000638289000000275154000000274393000000127277000000886615000000402640000000410101000000182220000000432830000000180248000000177952000000082827000000368659000000173393000000171788000000079132000000170736000000078163000000076924000000036190,
  3620362000001630777000001929751000000749796000001863779000000691723000001035064000000311062000002556383000001081624000001301846000000450908000001335855000000454413000000739232000000199355000000906261000000415678000000414749000000190778000000415637000000188594000000185944000000086928,
  5501653000002758372000002805406000001159996000002958504000001374621000001474789000000497938000003679054000001615409000001926789000000697193000001898814000000703873000001057182000000312920000001430570000000665002000000706925000000302838000000648098000000301779000000305665000000135136,
  6823512000003513355000003486021000001498028000003731968000001819088000001859845000000652515000004692713000002158929000002468250000000953072000002479297000001015637000001364848000000425534000001918152000000956488000000924488000000430445000000898713000000472043000000402332000000183710,
  1712961000000825881000000912712000000421680000000775490000000347637000000350480000000162629000001195357000000526103000000606109000000234062000000538967000000232883000000233867000000104647000000548360000000234073000000292203000000100119000000210098000000098962000000097539000000045645,
  4629396000002122947000002498738000000934354000002304947000000858797000001321377000000390251000003372148000001463039000001755105000000571980000001683848000000579089000000965278000000253021000001216965000000540636000000612608000000243351000000516601000000241279000000239633000000109756,
  6826215000003448511000003568377000001459609000003590370000001658111000001898948000000660367000004750912000002157620000002540274000000912663000002401700000000923169000001398965000000436544000001820824000000833315000000953702000000379886000000793364000000379399000000386628000000171399,
  8366939000004347529000004395916000001896789000004461710000002169355000002347172000000859505000005951000000002823894000003208177000001253983000003065960000001293608000001762071000000589444000002394406000001174511000001224453000000538599000001089684000000584005000000511295000000242612,
  1967814000000964405000001070628000000505448000000905261000000425035000000428691000000212958000001372075000000611640000000715752000000278095000000618352000000277081000000279330000000126748000000649537000000280008000000358199000000121782000000248963000000120657000000119549000000055018,
  5482726000002697326000002877125000001136947000002818010000001213166000001516789000000490829000004077731000001943611000002048139000000714322000002105679000000878234000001103921000000312708000001634810000000850949000000761752000000322136000000778435000000456665000000285765000000132684,
  7923554000004186453000004073131000001737985000004264296000002120709000002176388000000809248000005666525000002781486000002940535000001119564000002963398000001318354000001607214000000537580000002341593000001222255000001145955000000487908000001125168000000651233000000455694000000210596,
  9937307000005498822000004969464000002219036000005524651000002982679000002657679000001029109000007277532000003808129000003666991000001498521000003967124000001996095000001998677000000708877000002962083000001594592000001441347000000662043000001449172000000877627000000593031000000291791,
  2187163000001087286000001201158000000571044000001028015000000490852000000506340000000248459000001555463000000710256000000824977000000327307000000719280000000328807000000343025000000151181000000763180000000333774000000429600000000148505000000313351000000149739000000159087000000064540,
  6069072000003096896000003201618000001338377000003128434000001411718000001666856000000562469000004516382000002226853000002264547000000825771000002369257000001047175000001226713000000365869000001893401000001017181000000886997000000383768000000943243000000566442000000351302000000157096,
  8664497000004693835000004482014000001996321000004652344000002368823000002365117000000903102000006220153000003141362000003211698000001263582000003293425000001530027000001762398000000609391000002659594000001430132000001294514000000563641000001323262000000784123000000533403000000242762,
  10866260000006166167000005419116000002505684000006056106000003357316000002866163000001136298000007990417000004303827000003969490000001663607000004421855000002318236000002170616000000792175000003304924000001818386000001602011000000745045000001660255000001019591000000676532000000327808,
  2429268000001277199000001389065000000723320000001211227000000640993000000657826000000375955000001761473000000871936000000986499000000457401000000876513000000458156000000474379000000261297000000815214000000362349000000463675000000165668000000344758000000167502000000180095000000074761,
  6534107000003455162000003525744000001595112000003449017000001664194000001899506000000751143000004898372000002519524000002526534000001030851000002649228000001268940000001430237000000531020000002040652000001117721000000970123000000438054000001042631000000636306000000405999000000193302,
  9417047000005114630000005042104000002289624000005023007000002655597000002627058000001112018000006866065000003481662000003692951000001494641000003615846000001780799000001991233000000792100000003011817000001555053000001552447000000629086000001442785000000867923000000598165000000286006,
  11759345000006647556000006061037000002812796000006505719000003690676000003161656000001352611000008762943000004694931000004526510000001905105000004814650000002609154000002430461000000981106000003726147000001951042000001918874000000814326000001807123000001107781000000763951000000373280]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct28 : sums tailCaps 1 16384 = vector28 := by
  apply equalRows_eq
  decide +kernel

def vector29 : List ℕ := List.flatMap (unpack 24)
  [1159000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  63821000000044112000000007665000000000000000000004678000000000000000000000000000000000000000000001912000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  103698000000053638000000009708000000000000000000025384000000000000000000000000000000000000000000025102000000000000000000000000000000000000000000016930000000000000000000000000000000000000000000003571000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  125000000000062343000000015672000000002890000000034084000000002135000000001402000000000000000000034204000000001083000000000765000000000000000000020939000000000000000000000000000000000000000000004655000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  12912000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  134830000000060199000000011176000000000000000000007010000000000000000000000000000000000000000000040478000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027049000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  233692000000098719000000034261000000013060000000047538000000006664000000003367000000000000000000084505000000002364000000001529000000000000000000023776000000000000000000000000000000000000000000037890000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  426184000000218876000000081800000000020117000000184519000000095550000000033088000000000000000000216270000000094174000000016866000000000000000000119989000000073692000000008434000000000000000000051291000000004795000000002677000000000000000000001996000000000000000000000000000000000000,
  25227000000003301000000002013000000000000000000001546000000000000000000000000000000000000000000008125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  215266000000079188000000042528000000000000000000035797000000000000000000021200000000000000000000071669000000008146000000003826000000000000000000002714000000000000000000000000000000000000000000037372000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  371317000000132302000000093151000000018544000000097147000000009791000000030577000000000000000000149366000000013448000000019294000000000000000000036374000000000000000000000000000000000000000000069099000000000000000000010745000000000000000000005898000000000000000000000000000000000000,
  667375000000302316000000170676000000034393000000295541000000134382000000076695000000004473000000353673000000140484000000045935000000001857000000173218000000099693000000012236000000000000000000103435000000007175000000017028000000000000000000010204000000000000000000000000000000000000,
  96424000000005042000000047533000000000000000000015146000000000000000000000000000000000000000000066666000000000000000000038835000000000000000000011110000000000000000000000000000000000000000000003043000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  340942000000096201000000112892000000002501000000065934000000001879000000029522000000000000000000155443000000011839000000052399000000000000000000017519000000000000000000000000000000000000000000044804000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  954954000000553697000000563303000000384974000000516287000000368119000000388640000000325733000000266004000000029682000000083357000000005207000000062074000000003490000000002103000000000000000000087501000000001569000000015398000000000000000000008724000000000000000000000000000000000000,
  1430887000000863294000000768011000000504258000000830205000000587448000000515646000000397599000000552619000000211801000000152435000000035397000000230937000000123204000000020944000000000000000000172299000000044615000000052002000000022952000000028024000000009004000000004064000000000000,
  156996000000023858000000077275000000009182000000029762000000005311000000002882000000000000000000091794000000002070000000053145000000000000000000015895000000000000000000000000000000000000000000004668000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  486653000000160549000000165984000000014894000000128903000000037289000000043494000000000000000000241697000000047062000000080164000000000000000000058826000000024468000000006483000000000000000000059786000000003977000000002328000000000000000000001763000000000000000000000000000000000000,
  1363470000000767390000000834166000000521816000000799150000000530696000000593264000000435816000000462982000000079226000000195996000000007755000000190337000000034677000000080038000000000000000000181582000000007255000000085871000000000000000000077018000000000000000000060351000000000000,
  1936023000001136536000001106630000000682107000001177991000000789487000000766399000000533663000000806900000000288553000000301568000000052005000000392368000000166272000000118918000000002625000000302180000000065041000000148087000000031876000000116326000000013018000000078559000000000000,
  267779000000091449000000098539000000013262000000042069000000007902000000004433000000000000000000185096000000060928000000067285000000000000000000023242000000000000000000000000000000000000000000072549000000050480000000007891000000000000000000004777000000000000000000000000000000000000,
  670435000000267043000000210489000000026367000000173481000000055705000000056534000000003736000000385038000000133938000000104686000000001646000000085392000000033910000000009539000000000000000000147629000000066589000000013089000000000000000000008509000000000000000000000000000000000000,
  1675059000000953484000000974953000000592940000000939658000000608451000000686055000000489087000000676438000000196310000000268059000000025349000000264240000000060323000000119711000000010250000000307295000000078244000000124514000000002937000000110116000000002165000000081887000000000000,
  2302654000001355888000001279066000000772927000001348993000000885704000000879338000000598868000001059245000000426451000000393285000000079291000000484691000000200230000000169033000000016356000000448173000000146094000000197540000000038708000000158567000000017231000000105301000000000000,
  367925000000166076000000154390000000056735000000092685000000048871000000043099000000033864000000231967000000090152000000079766000000004280000000031826000000002979000000001853000000000000000000098609000000068707000000011488000000000000000000007150000000000000000000000000000000000000,
  864462000000394509000000309693000000098305000000274365000000119430000000111919000000046305000000502774000000201335000000145584000000023334000000128045000000048788000000016948000000000000000000209742000000111508000000036181000000013649000000022759000000006842000000003426000000000000,
  1952695000001135980000001119558000000692383000001101933000000712881000000774204000000550982000000851108000000297004000000334663000000057632000000346466000000097358000000143054000000014722000000389905000000131702000000161664000000020892000000136329000000011588000000093539000000000000,
  2614912000001559937000001442431000000883597000001532801000001003653000000979395000000667511000001260721000000543040000000473453000000118805000000582802000000246367000000200253000000024324000000542516000000206580000000241725000000060601000000190836000000029641000000120778000000001714,
  442314000000196448000000206152000000073626000000141843000000064739000000084345000000046497000000284661000000103002000000114351000000006445000000064380000000004574000000028821000000000000000000135673000000075141000000037685000000000000000000032578000000000000000000022671000000000000,
  1032248000000483672000000423482000000155461000000359044000000151794000000169498000000064919000000626871000000261116000000226229000000057308000000187576000000060924000000055323000000002285000000269529000000129879000000076260000000019342000000059104000000010038000000032428000000000000,
  2182027000001266772000001274401000000777052000001219627000000767366000000851330000000582331000001022749000000388126000000446042000000111326000000430395000000124521000000194766000000024459000000469395000000160112000000215928000000033405000000184395000000020892000000131266000000004565,
  2872816000001711544000001612992000000979359000001664390000001067963000001065738000000705520000001455831000000651272000000597457000000181351000000677890000000281249000000259292000000039222000000629417000000239404000000300843000000075992000000243058000000041468000000161440000000008180]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct29 : sums tailCaps 32768 1 = vector29 := by
  apply equalRows_eq
  decide +kernel

def vector30 : List ℕ := List.flatMap (unpack 24)
  [111716000000051187000000050765000000023312000000050494000000023025000000022662000000010658000000073565000000032930000000032418000000015233000000032032000000015039000000014790000000006977000000030694000000014362000000014127000000006661000000013948000000006575000000006466000000003052,
  253751000000120047000000118958000000056236000000118157000000055591000000054831000000025605000000173798000000079631000000078615000000036604000000077857000000036142000000035557000000016753000000075433000000034537000000033991000000015994000000033573000000015787000000015527000000007327,
  3256101000000200845000002844679000000089551000000186198000000089323000000090616000000039820000002771066000000133962000002445187000000056965000000118508000000056288000000055463000000025988000000114704000000053940000000053227000000024819000000052687000000024504000000024108000000011360,
  3965740000000263745000003441544000000119111000000261537000000119082000000121491000000054217000003385920000000182725000002961391000000077925000000179530000000077387000000077235000000034968000000180753000000076285000000079286000000033447000000087357000000033047000000032567000000015255,
  695074000000141496000000150481000000062300000000486372000000061556000000060632000000028435000000190670000000088097000000086807000000040647000000085843000000040133000000039471000000018611000000082548000000038337000000037713000000017768000000037243000000017540000000017248000000008141,
  1179270000000332089000000344219000000150949000000749626000000149468000000147999000000068349000000472489000000214984000000214159000000097738000000214889000000096527000000094996000000044691000000197338000000092310000000090904000000042670000000089835000000042123000000041428000000019543,
  5364803000000520281000004060336000000235076000000936742000000233912000000235140000000106548000004062204000000346896000003430012000000152571000000330669000000150908000000149003000000069354000000309526000000145239000000144045000000066259000000143371000000065435000000064394000000030301,
  6468539000000707912000004954326000000344140000001107772000000315628000000312683000000148243000004991537000000483810000004189685000000230160000000456207000000202829000000201755000000093501000000439830000000198062000000201891000000089580000000212735000000088596000000087470000000040712,
  1008638000000227264000000239431000000101807000000687455000000100713000000099462000000046251000000317500000000144450000000142914000000066125000000141887000000065304000000064249000000030251000000140320000000062426000000061447000000028883000000060712000000028515000000028042000000013230,
  1798383000000565428000000554990000000254834000001109176000000265163000000238602000000111340000000769413000000348359000000347430000000159298000000348668000000157424000000155109000000072662000000327812000000150904000000148941000000069396000000147495000000068519000000067401000000031762,
  6742628000001062604000004683418000000395057000001424510000000409716000000390541000000174975000005004579000000750637000003906902000000251985000000551163000000251028000000256626000000112895000000676351000000402473000000232030000000107968000000230992000000106684000000105093000000049264,
  8119179000001383023000005735642000000558370000001682237000000537722000000515283000000239390000006161616000000997713000004797381000000371102000000743235000000336630000000346566000000153098000000902547000000520839000000323775000000147636000000335576000000146664000000146667000000066276,
  1233199000000328839000000325136000000141977000000810964000000141438000000143090000000063395000000437356000000212712000000193375000000090680000000192082000000089599000000088247000000041392000000189970000000085818000000084632000000039529000000083748000000039029000000038393000000018095,
  2305901000000790591000000759672000000350631000001387913000000365827000000335381000000153285000001097402000000499296000000484404000000219778000000509248000000217693000000215774000000099498000000493308000000211499000000214874000000095090000000233833000000093920000000092459000000043451,
  7593763000001437021000005071753000000533453000001797318000000554330000000533370000000237794000005622302000001029050000004196848000000344941000000783901000000344298000000353546000000155094000000963616000000549135000000329225000000148782000000352727000000147269000000145682000000067449,
  9137125000001852228000006212796000000741212000002125208000000723653000000699294000000329785000006908399000001345577000005161219000000500432000001033151000000463359000000477835000000218278000001240081000000699150000000442160000000200228000000479600000000199108000000199631000000091053,
  1391744000000405144000000396984000000177322000000896213000000176867000000179570000000080389000000548083000000269631000000245353000000115171000000244930000000113990000000112707000000052235000000243272000000110028000000109519000000049917000000109466000000049301000000048531000000022815,
  2739606000001040321000001005644000000509221000001580439000000453471000000421696000000198831000001416714000000688051000000668839000000339091000000636396000000273631000000272013000000125817000000618667000000267046000000273064000000120482000000299769000000119127000000117554000000054812,
  8246790000001815495000005438993000000752710000002070768000000695226000000655154000000305428000006126677000001329318000004481343000000514909000000977578000000445015000000437621000000198495000001175839000000670089000000417275000000194930000000456097000000199147000000181940000000085265,
  9890616000002291728000006637006000000993160000002447071000000894601000000849592000000415591000007492084000001694461000005492292000000698394000001266289000000589859000000584857000000277388000001487769000000844852000000547858000000258696000000601973000000264399000000246211000000116406,
  1547520000000480628000000491017000000216521000000996421000000218420000000240134000000098714000000668371000000327398000000319102000000143220000000320710000000144138000000159335000000063050000000280007000000130136000000129731000000060365000000129822000000059678000000058866000000027476,
  3147839000001238776000001267698000000619792000001782790000000551712000000533195000000240420000001733177000000832964000000880174000000421895000000785019000000338478000000359134000000152859000000720357000000319977000000329053000000147605000000358724000000146781000000147407000000066103,
  8814821000002084898000005779179000000899155000002353856000000827709000000793488000000362548000006574088000001530794000004756407000000626388000001191958000000536646000000546919000000238491000001323909000000755590000000494249000000235981000000538479000000242725000000222864000000103476,
  10579487000002649596000007064177000001208954000002816619000001094719000001053584000000529795000008046972000001976604000005847534000000875490000001560272000000745429000000756226000000372427000001706885000000991766000000682386000000351237000000741829000000359196000000336570000000179910,
  1648188000000534980000000549595000000245007000001057745000000247716000000276132000000113168000000748066000000370419000000367976000000166624000000370516000000168331000000189463000000074288000000315058000000150679000000150718000000071585000000150912000000071042000000070717000000032157,
  3452852000001383621000001428761000000703999000001962577000000631376000000617365000000286976000001986513000000946792000001014856000000490833000000936442000000401264000000429699000000190627000000840727000000363492000000375811000000171343000000439327000000170795000000172627000000077674,
  9227770000002284813000005996681000001017152000002592776000000936318000000903910000000428216000006919501000001690989000004939047000000724372000001394270000000624058000000640220000000293433000001488337000000822955000000562147000000273838000000646351000000281360000000260894000000125295,
  11052053000002889034000007321632000001356339000003095539000001231244000001192626000000618287000008442170000002171548000006064466000001000676000001796983000000858621000000874496000000449086000001902277000001083115000000773108000000408596000000873477000000417136000000393187000000218446,
  1761318000000615250000000601502000000281525000001123955000000297637000000301060000000128914000000849131000000443462000000413821000000199511000000429978000000214481000000210953000000087948000000379403000000200038000000174676000000090660000000187012000000101653000000078319000000036990,
  3690001000001528596000001546900000000777734000002103025000000719349000000679883000000324909000002186309000001071028000001111990000000554436000001054896000000478430000000478398000000222289000000957232000000438335000000420932000000204402000000509979000000217627000000191943000000090663,
  9523466000002461997000006144747000001108135000002767308000001043014000000982261000000476003000007167380000001841853000005060386000000802493000001540776000000717024000000701378000000333517000001626941000000910680000000618148000000314176000000730333000000336015000000286409000000142998,
  11380781000003085365000007488167000001460057000003288836000001350212000001282728000000674559000008717857000002339029000006201392000001090351000001959297000000962640000000945542000000497016000002058240000001181951000000839258000000457164000000967474000000479537000000425700000000242008]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct30 : sums tailCaps 1 32768 = vector30 := by
  apply equalRows_eq
  decide +kernel

def vector31 : List ℕ := List.flatMap (unpack 24)
  [1867000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  8277000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005116000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  12072000000000913000000000612000000000000000000000488000000000000000000000000000000000000000000006418000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  91718000000069444000000062399000000054378000000011867000000007098000000002592000000000000000000010939000000001679000000001020000000000000000000000783000000000000000000000000000000000000000000000420000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  2833000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  21034000000002528000000001391000000000000000000001033000000000000000000000000000000000000000000007350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  55035000000016452000000009230000000000000000000005639000000000000000000000000000000000000000000027256000000010484000000003064000000000000000000001981000000000000000000000000000000000000000000000857000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  206718000000112345000000119994000000073237000000029697000000010041000000003862000000000000000000073234000000015143000000030179000000000000000000010209000000000000000000000000000000000000000000032403000000000000000000021792000000000000000000005768000000000000000000000000000000000000,
  14341000000000000000000005907000000000000000000003133000000000000000000000000000000000000000000001142000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  90574000000003772000000009233000000000000000000033395000000000000000000000000000000000000000000038960000000000000000000000000000000000000000000024516000000000000000000000000000000000000000000002281000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  153850000000026234000000023123000000001795000000047845000000001286000000000821000000000000000000073934000000014606000000004523000000000000000000032416000000000000000000000000000000000000000000004089000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  361334000000143371000000160367000000087283000000085219000000015823000000007061000000000000000000157562000000029747000000047905000000004742000000049314000000002715000000001464000000000000000000048634000000001049000000029747000000000000000000008238000000000000000000000000000000000000,
  1172181000000000809000000008426000000000000000000004619000000000000000000000000000000000000000001133320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000990100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  1528297000000027147000000030596000000013834000000053054000000004888000000002132000000000000000001412148000000001437000000000900000000000000000000033386000000000000000000000000000000000000000001191543000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  1675920000000061511000000061226000000019331000000082829000000007856000000011584000000000000000001517747000000021557000000015473000000000000000000052152000000000000000000006762000000000000000001239909000000003227000000001648000000000000000000001196000000000000000000000000000000000000,
  1932703000000195267000000213589000000111264000000129898000000025745000000021726000000001002000001639662000000046522000000067870000000006838000000075016000000004034000000010365000000000000000001302660000000005512000000034554000000000000000000010644000000000000000000000000000000000000,
  1633827000000008631000000068558000000000000000000062751000000000000000000051627000000000000000001522960000000006433000000002470000000000000000000001674000000000000000000000000000000000000000001320896000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  2120196000000046067000000121887000000019101000000134985000000007038000000065164000000000000000001903015000000009931000000015586000000000000000000043301000000000000000000000000000000000000000001604100000000000000000000009805000000000000000000004173000000000000000000000000000000000000,
  2313959000000092395000000169253000000030565000000179715000000014914000000083490000000002969000002040895000000034880000000038093000000001107000000068585000000000843000000009586000000000000000001672187000000004750000000014284000000000000000000006865000000000000000000000000000000000000,
  2626979000000264553000000358510000000151920000000260472000000060006000000120250000000026539000002209251000000091274000000120454000000031935000000118988000000027506000000035011000000018731000001747846000000011612000000052090000000002182000000019598000000001514000000000939000000000000,
  1794759000000014814000000091519000000001529000000084512000000001121000000069567000000000000000001655219000000009141000000003690000000000000000000002555000000000000000000000000000000000000000001431352000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  2346356000000067314000000163216000000026941000000173354000000011781000000088606000000000000000002084355000000020852000000026894000000003570000000053403000000002221000000001266000000000000000001744450000000000925000000013693000000000000000000006057000000000000000000000000000000000000,
  2742445000000229749000000374589000000132340000000238673000000031260000000113965000000004390000002405975000000154576000000200417000000094672000000095022000000012502000000015230000000000000000001920653000000098160000000104368000000077580000000020160000000007442000000002650000000000000,
  3118059000000439715000000612488000000283440000000338284000000088888000000163861000000036419000002629276000000244783000000326089000000152635000000160932000000049658000000051355000000025655000002022096000000125701000000161515000000096379000000036748000000011254000000004654000000000000,
  2028392000000175942000000107366000000002345000000250071000000144071000000081120000000000000000001856627000000149004000000010967000000000000000000141078000000124534000000004714000000000000000001473631000000002584000000001413000000000000000000001047000000000000000000000000000000000000,
  2649958000000272498000000191953000000033007000000379956000000186615000000104749000000000885000002340211000000194288000000040517000000005225000000223925000000152779000000007617000000000000000001799608000000004555000000016848000000000000000000008078000000000000000000000000000000000000,
  3135050000000489390000000464944000000174030000000465970000000221408000000135623000000007890000002737548000000374514000000268870000000129101000000280267000000173730000000025507000000001612000002015430000000134243000000137608000000104182000000027140000000010507000000003944000000000000,
  3546475000000722565000000726817000000341494000000582521000000290950000000195810000000047937000002992182000000485178000000415958000000202050000000360786000000221142000000070788000000034540000002134168000000174698000000206303000000133040000000051439000000019501000000010591000000003908,
  2121956000000235778000000119428000000006441000000315117000000195243000000088161000000002403000001932289000000198003000000015355000000000973000000192977000000166796000000006800000000000000000001488750000000003851000000002176000000000000000000001636000000000000000000000000000000000000,
  2793921000000365921000000227561000000053586000000477016000000262283000000126316000000014659000002456857000000270359000000063131000000019072000000301900000000215249000000021001000000009084000001826387000000009711000000022374000000001827000000012004000000001306000000000831000000000000,
  3326853000000607531000000528447000000210971000000577571000000306102000000163063000000025151000002894562000000471564000000315447000000157621000000369215000000243000000000043048000000013367000002059442000000151311000000154814000000115430000000034912000000013252000000005489000000000000,
  3756387000000851410000000801248000000385674000000702951000000381570000000228440000000069026000003164417000000591335000000471994000000237144000000456972000000295301000000092772000000049752000002185715000000197010000000228388000000148310000000062894000000024605000000014273000000005693]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct31 : sums tailCaps 65536 1 = vector31 := by
  apply equalRows_eq
  decide +kernel

def vector32 : List ℕ := List.flatMap (unpack 24)
  [53240000000025310000000024966000000011643000000024712000000011501000000011310000000005330000000035491000000016441000000016173000000007616000000015971000000007521000000007393000000003489000000015277000000007181000000007061000000003331000000006971000000003289000000003233000000001526,
  139728000000062594000000063546000000028019000000066634000000027689000000027251000000012799000000083928000000039613000000039006000000018293000000038558000000018068000000017761000000008376000000037016000000017257000000016969000000007998000000016758000000007897000000007762000000003664,
  235432000000096957000000098686000000043894000000103009000000043476000000043032000000019873000000156342000000062511000000062188000000028414000000062181000000028071000000027617000000012990000000077084000000026847000000026432000000012405000000026127000000012250000000012043000000005680,
  293127000000124296000000126278000000057823000000130912000000057304000000056820000000026848000000202851000000083546000000083470000000038450000000083701000000038047000000037577000000017456000000101811000000036660000000036386000000016682000000036240000000016478000000016214000000007625,
  151866000000068142000000067555000000031087000000067228000000030712000000030211000000014217000000099775000000043918000000043222000000020318000000042699000000020065000000019725000000009305000000040895000000019160000000018841000000008885000000018603000000008773000000008623000000004070,
  367030000000164781000000165634000000074954000000169584000000074109000000073024000000034154000000234381000000106133000000104701000000048823000000103679000000048226000000047413000000022343000000100553000000046075000000045319000000021336000000044767000000021067000000020706000000009773,
  623564000000264020000000290334000000119498000000296953000000119983000000145707000000053092000000387840000000165090000000163842000000075942000000163261000000075055000000073896000000034659000000181427000000071887000000070880000000033105000000070154000000032694000000032145000000015151,
  832948000000352509000000377929000000159449000000417225000000160508000000193384000000072162000000549211000000231815000000224346000000103742000000252154000000103099000000103376000000046619000000243059000000104432000000095101000000044587000000094486000000044058000000043383000000020344,
  281500000000149894000000108484000000050658000000107901000000050073000000049304000000023115000000160559000000071662000000070618000000033043000000069842000000032634000000032084000000015126000000067245000000031173000000030659000000014442000000030277000000014261000000014017000000006615,
  646053000000318564000000282631000000122926000000269319000000121866000000120994000000055572000000393260000000176357000000184331000000079471000000167661000000078514000000077231000000036325000000162701000000075092000000073916000000034689000000073069000000034255000000033668000000015883,
  1034376000000476406000000476476000000193920000000465100000000194684000000229882000000086664000000634593000000274013000000285655000000124141000000268637000000122856000000121363000000056379000000287973000000118527000000118178000000053873000000119081000000053217000000052345000000024629,
  1374442000000643308000000618737000000265298000000650409000000266675000000311349000000125736000000869330000000374690000000378694000000167950000000399245000000166993000000167534000000076026000000380753000000168534000000157327000000072874000000158695000000072102000000071195000000033092,
  379927000000204256000000149958000000069796000000150120000000069107000000068327000000031648000000220462000000099278000000098611000000045253000000098467000000044703000000043974000000020693000000090735000000042740000000042071000000019758000000041574000000019512000000019181000000009047,
  861548000000429510000000382787000000167654000000366378000000166373000000165608000000076238000000534802000000242375000000254278000000109109000000233431000000107876000000106306000000049716000000221888000000103524000000102281000000047491000000101466000000046902000000046117000000021727,
  1378226000000670828000000633252000000270540000000638905000000290457000000300905000000120443000000871697000000404249000000394234000000176386000000390640000000191687000000165588000000077279000000377716000000161801000000161740000000073937000000163294000000073082000000071994000000033703,
  1821951000000896665000000829877000000367851000000887016000000393346000000417144000000173133000001183635000000544610000000530404000000238692000000571886000000258861000000238708000000105086000000512437000000231056000000227464000000101978000000230505000000102053000000108542000000045358,
  463128000000254997000000188348000000091337000000191387000000093110000000085044000000040006000000270289000000124430000000123849000000057237000000123874000000056582000000055744000000026099000000114022000000054245000000053542000000024925000000053035000000024619000000024211000000011405,
  1061113000000548596000000475844000000215988000000461871000000218139000000211104000000096980000000673794000000319453000000319870000000139364000000297957000000138455000000138909000000062764000000287206000000142806000000128347000000060008000000127491000000059292000000058363000000027397,
  1680196000000843531000000773791000000342046000000793102000000372184000000368860000000151858000001089429000000524628000000493264000000224616000000502241000000246122000000214994000000097995000000473402000000218545000000203328000000094198000000205164000000093389000000092747000000042543,
  2183029000001102068000001000672000000454574000001075147000000491772000000503056000000212854000001446130000000688818000000652944000000298476000000711141000000326342000000302611000000131919000000630157000000299611000000282801000000128504000000286398000000128961000000138494000000057518,
  542980000000295004000000226413000000109887000000234333000000112532000000102353000000048539000000332224000000151526000000153165000000069623000000157183000000069017000000068473000000031454000000148964000000067179000000068099000000030066000000070985000000029710000000029246000000013730,
  1256933000000655275000000586627000000274078000000566079000000277225000000268447000000132669000000811598000000383435000000391960000000167954000000363963000000167247000000168874000000075853000000355438000000174997000000158191000000072728000000161390000000071978000000071116000000033005,
  1944555000000989893000000923210000000423337000000938068000000456484000000448680000000203169000001278377000000617876000000592349000000269250000000598461000000292782000000260340000000121328000000560214000000261457000000243231000000112657000000249283000000111832000000111422000000051394,
  2486963000001272937000001171962000000549538000001243446000000590928000000596161000000273035000001666440000000801334000000769631000000354085000000826540000000385086000000358785000000162365000000731983000000351700000000332550000000152981000000340213000000153462000000164006000000070780,
  609263000000337870000000268602000000139055000000264613000000129714000000118714000000058721000000382261000000182758000000184844000000090908000000178810000000079637000000079175000000036886000000170481000000077695000000079139000000035350000000083106000000034980000000034539000000016052,
  1442173000000751087000000712058000000334134000000674285000000324552000000341026000000159522000000960710000000453898000000492640000000209750000000450222000000197986000000225566000000089876000000441395000000207519000000214337000000087775000000220095000000088545000000110185000000038657,
  2180877000001112139000001080849000000499092000001078813000000519993000000542300000000239743000001468960000000709512000000719118000000323391000000711603000000336348000000334241000000142767000000667915000000304143000000314118000000133662000000322920000000134615000000161181000000060755,
  2748870000001409544000001344970000000633625000001398246000000662241000000697882000000313880000001877499000000904541000000909207000000415096000000951099000000435086000000439437000000187290000000849525000000399190000000410276000000177002000000419738000000179295000000217925000000082154,
  658029000000367117000000299870000000157211000000289662000000144066000000133580000000066517000000423224000000206798000000211136000000105706000000199835000000091102000000091485000000042717000000191675000000089165000000091552000000041390000000096058000000041255000000041596000000018406,
  1576094000000830883000000786149000000370849000000740244000000357106000000383515000000177426000001073401000000519589000000554231000000238013000000505162000000222900000000260745000000102418000000499595000000238589000000247404000000100767000000254129000000102281000000132289000000044580,
  2372661000001235106000001183910000000555995000001173768000000572781000000606050000000273058000001632723000000814121000000806129000000369682000000792009000000379205000000388671000000169472000000760504000000362801000000364666000000159720000000374374000000161349000000197592000000077677,
  2961394000001546566000001459286000000697944000001503290000000721676000000768181000000351764000002058262000001020924000001005455000000467423000001039981000000483712000000499634000000218074000000951747000000464823000000466085000000206544000000476053000000209440000000258027000000101716]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct32 : sums tailCaps 1 65536 = vector32 := by
  apply equalRows_eq
  decide +kernel

def vector33 : List ℕ := List.flatMap (unpack 24)
  [0,
  216000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  4970000000002268000000001021000000000000000000000717000000000000000000000000000000000000000000000340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  12783000000002857000000004836000000000000000000002779000000000000000000000000000000000000000000006182000000000000000000003072000000000000000000001606000000000000000000000000000000000000000000000579000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  442000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  22676000000000000000000015692000000000000000000003189000000000000000000000000000000000000000000000806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  40000000000003278000000020373000000000000000000004930000000000000000000000000000000000000000000006846000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001952000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  58242000000007363000000028699000000001408000000009801000000000928000000000552000000000000000000016953000000000410000000004374000000000000000000002365000000000000000000000000000000000000000000003244000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  5873000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004529000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  38210000000000543000000021279000000000000000000004533000000000000000000000000000000000000000000006668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  75341000000014456000000029940000000000000000000017799000000008162000000001775000000000000000000017413000000001063000000000612000000000000000000000461000000000000000000000000000000000000000000002844000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  157095000000026214000000086728000000002089000000071715000000011204000000043765000000000000000000078898000000005760000000045981000000000000000000042630000000000000000000035677000000000000000000010303000000003356000000001261000000000000000000000851000000000000000000000000000000000000,
  11492000000001721000000000860000000000000000000000620000000000000000000000000000000000000000000006344000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  88018000000031043000000026768000000000000000000007271000000000000000000000000000000000000000000039440000000024613000000002191000000000000000000001286000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  148991000000055283000000038189000000000430000000031883000000011218000000002599000000000000000000065429000000031138000000003579000000000000000000008583000000000000000000000000000000000000000000009845000000000000000000000000000000000000000000005524000000000000000000000000000000000000,
  263881000000077552000000116633000000006962000000108521000000018873000000061998000000002916000000149814000000040099000000064207000000000777000000066564000000000569000000047940000000000000000000021308000000004760000000001882000000000000000000007927000000000000000000000000000000000000,
  15805000000002525000000001311000000000000000000000962000000000000000000000000000000000000000000008766000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001519000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  115457000000044037000000032007000000001147000000010410000000000788000000000485000000000000000000055205000000033183000000003173000000000000000000001917000000000000000000000000000000000000000000002619000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  197897000000080548000000052116000000006655000000043195000000015419000000004561000000000000000000096725000000048761000000010626000000004024000000014901000000001880000000000910000000000000000000015677000000000631000000000404000000000000000000007683000000000000000000000000000000000000,
  575451000000338644000000143325000000016150000000354875000000235903000000073249000000004162000000434694000000286637000000080984000000006020000000301032000000209808000000055997000000000000000000241379000000203334000000005289000000000000000000204809000000180832000000002436000000000000,
  26740000000008478000000003651000000000000000000007560000000004217000000001402000000000000000000011817000000000892000000000535000000000000000000000409000000000000000000000000000000000000000000002244000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  152562000000058508000000047301000000001721000000029608000000006268000000010903000000000000000000077468000000039882000000013475000000000000000000011479000000000000000000007401000000000000000000008019000000002344000000001041000000000000000000000728000000000000000000000000000000000000,
  249528000000101723000000074683000000009988000000069158000000023183000000018094000000000601000000129310000000059821000000025924000000005663000000028924000000002745000000010265000000000000000000023564000000003791000000001889000000000000000000009359000000000000000000000000000000000000,
  724600000000444568000000177197000000025076000000463242000000316923000000092308000000006777000000557808000000377182000000103537000000010074000000394151000000281635000000069691000000001227000000322395000000273565000000008660000000000493000000272138000000241490000000003508000000000000,
  60328000000011416000000027376000000000382000000014309000000005924000000002081000000000000000000041043000000001358000000022601000000000000000000004453000000000000000000000000000000000000000000026688000000000000000000019044000000000000000000003330000000000000000000000000000000000000,
  211159000000070902000000084389000000005487000000046567000000011340000000017272000000002104000000123556000000045251000000044810000000000669000000020644000000000499000000010199000000000000000000039597000000003383000000024423000000000000000000005116000000000000000000000000000000000000,
  322600000000121768000000119123000000017234000000092113000000030931000000026894000000003459000000186645000000070923000000062929000000008738000000042231000000004778000000014471000000000000000000060953000000007777000000028385000000001441000000015857000000000945000000000560000000000000,
  836732000000496630000000229816000000036508000000515741000000350336000000103817000000010667000000650879000000417894000000146780000000015868000000435420000000308283000000075956000000001834000000386531000000300680000000037517000000002503000000301062000000262938000000004609000000000000,
  81376000000018427000000040395000000003669000000020665000000008256000000003253000000000000000000058233000000006685000000034089000000002680000000008551000000001472000000000775000000000000000000036138000000000551000000025752000000000000000000004724000000000000000000000000000000000000,
  260141000000095125000000106372000000011176000000071566000000026194000000023114000000003054000000164006000000065089000000062938000000004249000000040541000000012861000000014234000000000000000000064858000000014305000000034693000000000000000000018484000000009023000000001825000000000000,
  395510000000152894000000156408000000025241000000134978000000049824000000044563000000005204000000246928000000096345000000093788000000013960000000077204000000020443000000028377000000000398000000091557000000022120000000040491000000002135000000032581000000012261000000003063000000000000,
  929830000000541604000000274128000000047470000000573570000000380014000000125611000000013757000000729285000000456032000000183470000000023410000000484229000000334194000000093398000000003376000000428157000000324245000000051608000000004231000000326764000000282272000000008159000000000703]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct33 : sums tailCaps 131072 1 = vector33 := by
  apply equalRows_eq
  decide +kernel

def vector34 : List ℕ := List.flatMap (unpack 24)
  [34595000000012608000000012414000000005824000000012266000000005749000000005651000000002665000000017579000000008222000000008086000000003811000000007984000000003761000000003697000000001744000000007632000000003593000000003533000000001667000000003487000000001645000000001617000000000763,
  76095000000030580000000030241000000013999000000030011000000013823000000013596000000006400000000043702000000019778000000019462000000009152000000019220000000009034000000008882000000004188000000018401000000008631000000008485000000004002000000008376000000003949000000003882000000001832,
  110432000000046995000000046539000000021810000000046229000000021559000000021245000000009931000000068097000000030895000000030483000000014204000000030179000000014025000000013793000000006496000000029252000000013407000000013186000000006206000000013023000000006125000000006021000000002841,
  164965000000083115000000065206000000030189000000065131000000030238000000031607000000013375000000105357000000057799000000040497000000019142000000040132000000018916000000018632000000008727000000038932000000018133000000017886000000008339000000017703000000008231000000008095000000003814,
  82496000000033772000000033307000000015551000000032948000000015349000000015090000000007112000000047364000000021956000000021603000000010173000000021329000000010037000000009868000000004655000000020399000000009588000000009428000000004448000000009305000000004389000000004313000000002036,
  189354000000084697000000079890000000037416000000079191000000036947000000036359000000017083000000115218000000052886000000052084000000024433000000051463000000024115000000023712000000011178000000049383000000023038000000022654000000010679000000022364000000010537000000010356000000004888,
  292501000000131228000000127057000000058557000000130440000000057966000000057374000000026525000000187498000000083499000000083642000000037948000000086400000000037469000000036867000000017343000000077003000000035835000000035270000000016563000000034847000000016347000000016068000000007580,
  427416000000199576000000172709000000079481000000177688000000079259000000080986000000035811000000287684000000134268000000112541000000051309000000116389000000050744000000050108000000023307000000106066000000048881000000048546000000022273000000048465000000021989000000021630000000010178,
  131731000000055666000000055501000000025307000000055833000000024985000000024575000000011560000000076415000000035754000000035197000000016538000000034766000000016319000000016044000000007566000000033311000000015589000000015329000000007228000000015131000000007132000000007009000000003308,
  306885000000137643000000131907000000061042000000132090000000060330000000059471000000027778000000191466000000086499000000085437000000039742000000084685000000039233000000038579000000018172000000084327000000037494000000036879000000017358000000036420000000017129000000016833000000007944,
  477143000000221355000000216324000000104937000000211206000000093814000000092916000000043198000000304874000000135711000000135975000000061843000000139798000000061099000000060171000000028203000000130071000000058551000000057748000000026934000000057174000000026590000000026138000000012320,
  674198000000322484000000291061000000141977000000284227000000130532000000128093000000058846000000448774000000209403000000182222000000085096000000188753000000085444000000080965000000037946000000173912000000078972000000078458000000036290000000078319000000035851000000035297000000016547,
  174400000000075802000000075667000000034732000000076175000000034318000000033800000000015821000000105455000000049164000000048492000000022638000000047982000000022344000000021970000000010352000000046406000000021351000000021001000000009888000000020736000000009758000000009590000000004525,
  413498000000187927000000185082000000084697000000185863000000084273000000086319000000038051000000259436000000118159000000116871000000054462000000115979000000053792000000052928000000024869000000115942000000051470000000050686000000023752000000050109000000023444000000023042000000010866,
  665500000000302880000000322515000000144605000000290971000000130555000000133678000000059433000000435553000000187983000000208848000000085279000000189408000000084473000000083781000000038623000000200544000000082507000000099215000000036900000000077854000000036445000000035848000000016855,
  910406000000426235000000423078000000192970000000385195000000178436000000179108000000080249000000615658000000278837000000274782000000116810000000254099000000117555000000112405000000052138000000262348000000110623000000131337000000050015000000106337000000049512000000048982000000022657,
  239718000000097108000000099437000000044241000000115250000000043845000000043527000000019973000000154724000000063410000000064604000000028586000000077350000000028226000000027775000000013056000000058085000000027001000000026589000000012469000000026277000000012307000000012098000000005705,
  539023000000236996000000237395000000107054000000257259000000106773000000110133000000048161000000352326000000151136000000152573000000069006000000168201000000068241000000067335000000031378000000147571000000065658000000065160000000029977000000065060000000029596000000029106000000013700,
  849869000000377373000000406643000000181369000000391665000000166322000000171097000000077637000000566120000000236438000000267140000000107445000000257135000000106567000000106020000000048826000000253551000000104619000000127599000000046724000000099922000000046194000000045540000000021262,
  1132291000000522952000000530421000000245122000000502241000000223529000000225432000000104471000000775191000000345542000000352179000000151842000000333293000000146804000000141429000000066851000000330877000000143048000000171154000000067666000000133083000000062006000000061456000000028641,
  1480985000001248024000001232155000001105402000000138543000000052341000000052066000000024129000000187084000000076361000000078260000000034564000000095492000000034164000000033691000000015725000000070275000000032816000000032457000000015024000000032211000000014832000000014587000000006867,
  2074633000001645800000001618296000001393485000000309624000000132503000000130639000000058789000000426182000000187316000000184355000000085340000000207888000000086696000000080872000000037842000000175967000000078924000000078578000000036196000000078700000000035760000000035218000000016497,
  2481093000001855971000001857115000001521917000000468995000000204522000000204910000000094357000000676800000000291503000000319003000000132426000000315279000000134474000000129937000000059269000000302537000000126632000000153509000000057217000000124082000000056969000000057922000000025637,
  2796970000002024764000002003673000001602614000000591600000000268838000000266032000000125225000000904478000000412080000000415544000000184121000000400478000000180238000000170921000000080625000000389915000000171283000000203964000000082568000000161899000000075540000000076907000000034758,
  1917712000001646732000001621174000001465278000000157828000000061502000000061974000000028515000000216981000000093236000000091769000000041053000000110608000000040814000000041004000000018403000000082966000000041452000000037344000000017602000000037084000000017389000000017125000000008024,
  2634645000002143535000002104788000001835178000000353597000000154344000000153370000000068634000000488372000000222431000000214033000000100659000000240796000000102984000000096545000000044460000000203649000000095862000000091254000000042716000000091452000000042316000000041969000000019295,
  3125083000002421790000002410939000002020776000000564936000000269136000000270388000000140876000000795412000000371578000000393124000000184626000000391753000000187493000000182164000000097553000000341245000000149173000000172877000000066822000000142833000000066714000000068425000000030101,
  3469955000002612394000002578372000002118671000000705396000000347178000000344956000000183125000001044840000000508479000000505179000000249099000000492234000000245275000000234979000000129096000000437815000000200133000000229316000000096807000000186489000000089320000000091489000000042545,
  2084367000001793062000001762036000001593523000000175369000000072766000000073429000000036198000000238697000000104521000000101950000000046602000000121304000000046414000000046863000000021161000000092504000000047604000000042283000000020318000000042010000000020116000000019908000000009187,
  2872254000002344904000002300019000002008260000000389358000000176510000000175674000000083172000000546498000000258792000000248886000000124733000000265134000000116727000000110075000000052165000000234038000000117593000000111496000000057716000000102020000000048055000000047815000000022151,
  3403467000002654766000002637004000002219145000000623819000000309751000000310495000000170441000000883243000000430662000000450146000000226562000000435453000000217029000000210862000000118232000000381478000000177433000000199972000000086621000000157991000000075398000000077361000000035082,
  3762878000002855410000002814340000002324485000000772623000000393652000000391059000000217278000001143643000000575172000000569778000000296753000000542896000000279848000000268833000000153834000000482802000000231667000000259548000000119015000000204309000000099821000000102229000000048958]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem correct34 : sums tailCaps 1 131072 = vector34 := by
  apply equalRows_eq
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Grid

namespace D5.S3.Arith.ErdosNicolas.Grid

def vectors (x y : ℕ) : List ℕ :=
  if x=1 ∧ y=1 then vector0 else
  if x=2 ∧ y=1 then vector1 else
  if x=1 ∧ y=2 then vector2 else
  if x=4 ∧ y=1 then vector3 else
  if x=1 ∧ y=4 then vector4 else
  if x=8 ∧ y=1 then vector5 else
  if x=1 ∧ y=8 then vector6 else
  if x=16 ∧ y=1 then vector7 else
  if x=1 ∧ y=16 then vector8 else
  if x=32 ∧ y=1 then vector9 else
  if x=1 ∧ y=32 then vector10 else
  if x=64 ∧ y=1 then vector11 else
  if x=1 ∧ y=64 then vector12 else
  if x=128 ∧ y=1 then vector13 else
  if x=1 ∧ y=128 then vector14 else
  if x=256 ∧ y=1 then vector15 else
  if x=1 ∧ y=256 then vector16 else
  if x=512 ∧ y=1 then vector17 else
  if x=1 ∧ y=512 then vector18 else
  if x=1024 ∧ y=1 then vector19 else
  if x=1 ∧ y=1024 then vector20 else
  if x=2048 ∧ y=1 then vector21 else
  if x=1 ∧ y=2048 then vector22 else
  if x=4096 ∧ y=1 then vector23 else
  if x=1 ∧ y=4096 then vector24 else
  if x=8192 ∧ y=1 then vector25 else
  if x=1 ∧ y=8192 then vector26 else
  if x=16384 ∧ y=1 then vector27 else
  if x=1 ∧ y=16384 then vector28 else
  if x=32768 ∧ y=1 then vector29 else
  if x=1 ∧ y=32768 then vector30 else
  if x=65536 ∧ y=1 then vector31 else
  if x=1 ∧ y=65536 then vector32 else
  if x=131072 ∧ y=1 then vector33 else
  if x=1 ∧ y=131072 then vector34 else
  sums tailCaps x y

theorem select_vector {a b x y : ℕ} {r t : List ℕ}
    (ha : sums tailCaps a b = r) (hr : t = sums tailCaps x y) :
    (if x=a ∧ y=b then r else t) = sums tailCaps x y := by
  split
  · rename_i h
    rcases h with ⟨rfl,rfl⟩
    exact ha.symm
  · exact hr

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem vectors_eq : vectors = sums tailCaps := by
  funext x y
  unfold vectors
  apply select_vector correct0
  apply select_vector correct1
  apply select_vector correct2
  apply select_vector correct3
  apply select_vector correct4
  apply select_vector correct5
  apply select_vector correct6
  apply select_vector correct7
  apply select_vector correct8
  apply select_vector correct9
  apply select_vector correct10
  apply select_vector correct11
  apply select_vector correct12
  apply select_vector correct13
  apply select_vector correct14
  apply select_vector correct15
  apply select_vector correct16
  apply select_vector correct17
  apply select_vector correct18
  apply select_vector correct19
  apply select_vector correct20
  apply select_vector correct21
  apply select_vector correct22
  apply select_vector correct23
  apply select_vector correct24
  apply select_vector correct25
  apply select_vector correct26
  apply select_vector correct27
  apply select_vector correct28
  apply select_vector correct29
  apply select_vector correct30
  apply select_vector correct31
  apply select_vector correct32
  apply select_vector correct33
  apply select_vector correct34
  rfl

def caps : List (ℕ × ℕ) := (2,17)::tailCaps

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3200000 in
theorem accepted_main : accepted caps = true := by
  unfold accepted caps
  rw [sums, ← vectors_eq]
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Grid

namespace D5.S3.Arith.ErdosNicolas.Data.MainBox
open D5.S3.Arith.ErdosNicolas
open Grid

theorem main_divides (v : Fin 7 → ℕ) (hv : v ∈ mainBox) :
    mainBoxValue v ∣ factorValue caps := by
  have h : mainBoxValue v ∣ mainBoxValue mainCaps := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    exact pow_dvd_pow _ (Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hv i)))
  have e : mainBoxValue mainCaps = factorValue caps := by
    simp only [mainBoxValue, Fin.prod_univ_succ]
    rfl
  exact e ▸ h

theorem main_box_ok (hb : BaseOK) : MainBoxOK := by
  intro v hv
  have h : tested caps = true := by
    rw [tested, Bool.and_eq_true]
    exact ⟨by decide +kernel,accepted_main⟩
  exact good_of_dvd hb h
    (main_divides v hv)

end D5.S3.Arith.ErdosNicolas.Data.MainBox

/- Residue certificates from Data.ResidueP19 through Data.ResidueTrees. -/

-- Data.ResidueP19.Initial
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19

def initialVector (r : ℕ) : ℕ :=
  if r < 19 then
    if r < 9 then
      if r < 4 then
        if r < 2 then
          if r < 1 then 0 else 79538796038
        else
          if r < 3 then 38870256127 else 25457674971
      else
        if r < 6 then
          if r < 5 then 18904629957 else 15137900477
        else
          if r < 7 then
            12807399769
          else
            if r < 8 then 11344260670 else 10476755687
    else
      if r < 14 then
        if r < 11 then
          if r < 10 then 10071075382 else 10071075382
        else
          if r < 12 then
            10476755687
          else
            if r < 13 then 11344260670 else 12807399769
      else
        if r < 16 then
          if r < 15 then 15137900477 else 18904629957
        else
          if r < 17 then
            25457674971
          else
            if r < 18 then 38870256127 else 79538796038
  else 0

set_option maxRecDepth 50000 in
theorem initial_checked :
    checkResidueInitial 19 2 4294967296 initialVector = true := by decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19
end

-- Data.ResidueP19.Block00
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block00

def certificates : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 1, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 2, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 2, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 1, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 1, 1, 0], .kernel, 112894026876⟩,
    ⟨[0, 0, 0, 0, 1, 1, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 1, 2, 0], .kernel, 177221957974⟩,
    ⟨[0, 0, 0, 0, 1, 2, 1], .initialSegment, 364144975506⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 2, 0, 1], .initialSegment, 180825643970⟩,
    ⟨[0, 0, 0, 0, 2, 1], .initialSegment, 180825643970⟩,
    ⟨[0, 0, 0, 0, 2, 2], .initialSegment, 222608749078⟩,
    ⟨[0, 0, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 1, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 1, 0, 1, 0], .kernel, 122595086434⟩,
    ⟨[0, 0, 0, 1, 0, 1, 1], .kernel, 198424259395⟩,
    ⟨[0, 0, 0, 1, 0, 2, 0], .kernel, 176603243038⟩,
    ⟨[0, 0, 0, 1, 0, 2, 1], .initialSegment, 364144975506⟩,
    ⟨[0, 0, 0, 1, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 1, 1, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 1, 1, 1, 0], .kernel, 235489113310⟩,
    ⟨[0, 0, 0, 1, 1, 1, 1], .initialSegment, 466529274077⟩,
    ⟨[0, 0, 0, 1, 1, 2], .initialSegment, 353825201012⟩,
    ⟨[0, 0, 0, 1, 2, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 1, 2, 0, 1], .initialSegment, 361651287940⟩,
    ⟨[0, 0, 0, 1, 2, 1], .initialSegment, 361651287940⟩,
    ⟨[0, 0, 0, 1, 2, 2], .initialSegment, 445217498156⟩,
    ⟨[0, 0, 0, 2, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 2, 0, 0, 1], .initialSegment, 180825643970⟩,
    ⟨[0, 0, 0, 2, 0, 1], .initialSegment, 180825643970⟩,
    ⟨[0, 0, 0, 2, 0, 2], .initialSegment, 222608749078⟩,
    ⟨[0, 0, 0, 2, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 2, 1, 0, 1], .initialSegment, 361651287940⟩,
    ⟨[0, 0, 0, 2, 1, 1], .initialSegment, 361651287940⟩,
    ⟨[0, 0, 0, 2, 1, 2], .initialSegment, 445217498156⟩,
    ⟨[0, 0, 0, 2, 2, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 2, 2, 0, 1], .initialSegment, 542476931910⟩,
    ⟨[0, 0, 0, 2, 2, 1], .initialSegment, 542476931910⟩,
    ⟨[0, 0, 0, 2, 2, 2], .initialSegment, 667826247234⟩,
    ⟨[0, 0, 0, 3, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 3, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 3, 0, 1, 0], .kernel, 235489113310⟩,
    ⟨[0, 0, 0, 3, 0, 1, 1], .initialSegment, 466529274077⟩,
    ⟨[0, 0, 0, 3, 0, 2], .initialSegment, 353825201012⟩,
    ⟨[0, 0, 0, 3, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 3, 1, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 3, 1, 1, 0], .kernel, 399179861882⟩,
    ⟨[0, 0, 0, 3, 1, 1, 1], .initialSegment, 916042137628⟩,
    ⟨[0, 0, 0, 3, 1, 2], .initialSegment, 632140515688⟩,
    ⟨[0, 0, 0, 3, 2, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 3, 2, 0, 1], .initialSegment, 723302575880⟩,
    ⟨[0, 0, 0, 3, 2, 1], .initialSegment, 723302575880⟩,
    ⟨[0, 0, 0, 3, 2, 2], .initialSegment, 890434996312⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 1, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 1, 0, 0, 1, 0], .kernel, 117960851971⟩,
    ⟨[0, 0, 1, 0, 0, 1, 1], .initialSegment, 212537673696⟩,
    ⟨[0, 0, 1, 0, 0, 2], .initialSegment, 184186693145⟩,
    ⟨[0, 0, 1, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 1, 0, 1, 0, 1], .kernel, 237327344766⟩
  ]

set_option maxRecDepth 50000 in
theorem chunk_checked :
    certificates.all (checkResidueTerminal 19 2 4294967296 initialVector) = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block00
end

-- Data.ResidueP19.Block01
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block01

def certificates : List ResidueTerminal :=
  [
    ⟨[0, 0, 1, 0, 1, 1, 0], .kernel, 188723199837⟩,
    ⟨[0, 0, 1, 0, 1, 1, 1], .initialSegment, 423396481799⟩,
    ⟨[0, 0, 1, 0, 1, 2], .initialSegment, 346509850044⟩,
    ⟨[0, 0, 1, 0, 2], .initialSegment, 180825643970⟩,
    ⟨[0, 0, 1, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 1, 1, 0, 0, 1], .kernel, 208365263911⟩,
    ⟨[0, 0, 1, 1, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 0, 1, 1, 0, 1, 1], .initialSegment, 423396481799⟩,
    ⟨[0, 0, 1, 1, 0, 2], .initialSegment, 346509850044⟩,
    ⟨[0, 0, 1, 1, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 1, 1, 1, 0, 1], .initialSegment, 471758999282⟩,
    ⟨[0, 0, 1, 1, 1, 1], .initialSegment, 459213923109⟩,
    ⟨[0, 0, 1, 1, 1, 2], .initialSegment, 629404191301⟩,
    ⟨[0, 0, 1, 1, 2], .initialSegment, 361651287940⟩,
    ⟨[0, 0, 1, 2], .initialSegment, 180825643970⟩,
    ⟨[0, 0, 1, 3, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 1, 3, 0, 0, 1], .initialSegment, 471758999282⟩,
    ⟨[0, 0, 1, 3, 0, 1], .initialSegment, 459213923109⟩,
    ⟨[0, 0, 1, 3, 0, 2], .initialSegment, 629404191301⟩,
    ⟨[0, 0, 1, 3, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 1, 3, 1, 0, 1], .initialSegment, 911819593322⟩,
    ⟨[0, 0, 1, 3, 1, 1], .initialSegment, 901143336553⟩,
    ⟨[0, 0, 1, 3, 1, 2], .initialSegment, 1236944846356⟩,
    ⟨[0, 0, 1, 3, 2], .initialSegment, 723302575880⟩,
    ⟨[0, 0, 2, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 2, 0, 0, 0, 1], .kernel, 167769688463⟩,
    ⟨[0, 0, 2, 0, 0, 1, 0], .kernel, 169638507867⟩,
    ⟨[0, 0, 2, 0, 0, 1, 1], .initialSegment, 353825201012⟩,
    ⟨[0, 0, 2, 0, 0, 2, 0], .kernel, 229924100046⟩,
    ⟨[0, 0, 2, 0, 0, 2, 1], .initialSegment, 523731808018⟩,
    ⟨[0, 0, 2, 0, 1], .initialSegment, 184186693145⟩,
    ⟨[0, 0, 2, 0, 2], .initialSegment, 222608749078⟩,
    ⟨[0, 0, 2, 1], .initialSegment, 184186693145⟩,
    ⟨[0, 0, 2, 2], .initialSegment, 222608749078⟩,
    ⟨[0, 0, 2, 3], .initialSegment, 346509850044⟩,
    ⟨[0, 0, 3, 0, 0, 0, 0], .kernel, 117960851971⟩,
    ⟨[0, 0, 3, 0, 0, 0, 1], .initialSegment, 212537673696⟩,
    ⟨[0, 0, 3, 0, 0, 1, 0], .kernel, 190186338936⟩,
    ⟨[0, 0, 3, 0, 0, 1, 1], .initialSegment, 424669667087⟩,
    ⟨[0, 0, 3, 0, 0, 2], .initialSegment, 347377355027⟩,
    ⟨[0, 0, 3, 0, 1, 0, 0], .kernel, 188723199837⟩,
    ⟨[0, 0, 3, 0, 1, 0, 1], .initialSegment, 423396481799⟩,
    ⟨[0, 0, 3, 0, 1, 1], .initialSegment, 477988482200⟩,
    ⟨[0, 0, 3, 0, 1, 2], .initialSegment, 676602695406⟩,
    ⟨[0, 0, 3, 0, 2], .initialSegment, 323968561473⟩,
    ⟨[0, 0, 3, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 3, 1, 0, 0, 1], .initialSegment, 423396481799⟩,
    ⟨[0, 0, 3, 1, 0, 1], .initialSegment, 477988482200⟩,
    ⟨[0, 0, 3, 1, 0, 2], .initialSegment, 676602695406⟩,
    ⟨[0, 0, 3, 1, 1], .initialSegment, 459213923109⟩,
    ⟨[0, 0, 3, 1, 2], .initialSegment, 647937122946⟩,
    ⟨[0, 0, 3, 2], .initialSegment, 323968561473⟩,
    ⟨[0, 0, 3, 3], .initialSegment, 459213923109⟩,
    ⟨[0, 0, 4, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 4, 0, 0, 0, 1], .initialSegment, 302147545116⟩,
    ⟨[0, 0, 4, 0, 0, 1, 0], .kernel, 240400855733⟩,
    ⟨[0, 0, 4, 0, 0, 1, 1], .initialSegment, 550213969165⟩,
    ⟨[0, 0, 4, 0, 0, 2], .initialSegment, 453993946328⟩,
    ⟨[0, 0, 4, 0, 1], .initialSegment, 307214370211⟩,
    ⟨[0, 0, 4, 0, 2], .initialSegment, 403434393048⟩,
    ⟨[0, 0, 4, 1], .initialSegment, 307214370211⟩,
    ⟨[0, 0, 4, 2], .initialSegment, 403434393048⟩,
    ⟨[0, 0, 4, 3], .initialSegment, 560265501146⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0], .direct, 0⟩
  ]

set_option maxRecDepth 50000 in
theorem chunk_checked :
    certificates.all (checkResidueTerminal 19 2 4294967296 initialVector) = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block01
end

-- Data.ResidueP19.Block02
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block02

def certificates : List ResidueTerminal :=
  [
    ⟨[0, 1, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 1, 1], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 2, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 2, 1], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 1, 0, 1], .kernel, 217817533422⟩,
    ⟨[0, 1, 0, 0, 1, 1, 0], .kernel, 243505154049⟩,
    ⟨[0, 1, 0, 0, 1, 1, 1], .initialSegment, 485922548104⟩,
    ⟨[0, 1, 0, 0, 1, 2], .initialSegment, 365012480489⟩,
    ⟨[0, 1, 0, 0, 2], .initialSegment, 180825643970⟩,
    ⟨[0, 1, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 1, 0, 0, 1], .kernel, 240931174136⟩,
    ⟨[0, 1, 0, 1, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 1, 0, 1, 1], .initialSegment, 485922548104⟩,
    ⟨[0, 1, 0, 1, 0, 2], .initialSegment, 365012480489⟩,
    ⟨[0, 1, 0, 1, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 1, 1, 0, 1], .initialSegment, 466529274077⟩,
    ⟨[0, 1, 0, 1, 1, 1, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 1, 1, 1, 1], .initialSegment, 925277981635⟩,
    ⟨[0, 1, 0, 1, 1, 2], .initialSegment, 694237820868⟩,
    ⟨[0, 1, 0, 1, 2], .initialSegment, 361651287940⟩,
    ⟨[0, 1, 0, 2], .initialSegment, 180825643970⟩,
    ⟨[0, 1, 0, 3, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 3, 0, 0, 1], .initialSegment, 466529274077⟩,
    ⟨[0, 1, 0, 3, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 3, 0, 1, 1], .initialSegment, 925277981635⟩,
    ⟨[0, 1, 0, 3, 0, 2], .initialSegment, 694237820868⟩,
    ⟨[0, 1, 0, 3, 1, 0, 0], .kernel, 492262415113⟩,
    ⟨[0, 1, 0, 3, 1, 0, 1], .initialSegment, 916042137628⟩,
    ⟨[0, 1, 0, 3, 1, 1], .initialSegment, 925743197186⟩,
    ⟨[0, 1, 0, 3, 1, 2], .initialSegment, 1255447476801⟩,
    ⟨[0, 1, 0, 3, 2], .initialSegment, 723302575880⟩,
    ⟨[0, 1, 1, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 1, 0, 0, 0, 1], .initialSegment, 212537673696⟩,
    ⟨[0, 1, 1, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 1, 1, 0, 0, 1, 1], .initialSegment, 424669667087⟩,
    ⟨[0, 1, 1, 0, 0, 2], .initialSegment, 347377355027⟩,
    ⟨[0, 1, 1, 0, 1, 0, 0], .kernel, 216331313503⟩,
    ⟨[0, 1, 1, 0, 1, 0, 1], .initialSegment, 423396481799⟩,
    ⟨[0, 1, 1, 0, 1, 1], .initialSegment, 477988482200⟩,
    ⟨[0, 1, 1, 0, 1, 2], .initialSegment, 676602695406⟩,
    ⟨[0, 1, 1, 0, 2], .initialSegment, 323968561473⟩,
    ⟨[0, 1, 1, 1, 0, 0, 0], .kernel, 224782268593⟩,
    ⟨[0, 1, 1, 1, 0, 0, 1], .initialSegment, 423396481799⟩,
    ⟨[0, 1, 1, 1, 0, 1], .initialSegment, 477988482200⟩,
    ⟨[0, 1, 1, 1, 0, 2], .initialSegment, 676602695406⟩,
    ⟨[0, 1, 1, 1, 1], .initialSegment, 459213923109⟩,
    ⟨[0, 1, 1, 1, 2], .initialSegment, 647937122946⟩,
    ⟨[0, 1, 1, 2], .initialSegment, 323968561473⟩,
    ⟨[0, 1, 1, 3], .initialSegment, 459213923109⟩,
    ⟨[0, 1, 2, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 2, 0, 0, 0, 1], .initialSegment, 353825201012⟩,
    ⟨[0, 1, 2, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 1, 2, 0, 0, 1, 1], .initialSegment, 694237820868⟩,
    ⟨[0, 1, 2, 0, 0, 2, 0], .kernel, 523463708879⟩,
    ⟨[0, 1, 2, 0, 0, 2, 1], .initialSegment, 1031914116337⟩,
    ⟨[0, 1, 2, 0, 1], .initialSegment, 347377355027⟩,
    ⟨[0, 1, 2, 0, 2], .initialSegment, 445217498156⟩,
    ⟨[0, 1, 2, 1], .initialSegment, 347377355027⟩,
    ⟨[0, 1, 2, 2], .initialSegment, 445217498156⟩,
    ⟨[0, 1, 2, 3], .initialSegment, 676602695406⟩,
    ⟨[0, 1, 3, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 3, 0, 0, 0, 1], .initialSegment, 424669667087⟩
  ]

set_option maxRecDepth 50000 in
theorem chunk_checked :
    certificates.all (checkResidueTerminal 19 2 4294967296 initialVector) = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block02
end

-- Data.ResidueP19.Block03
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block03

def certificates : List ResidueTerminal :=
  [
    ⟨[0, 1, 3, 0, 0, 1], .initialSegment, 482622716663⟩,
    ⟨[0, 1, 3, 0, 0, 2], .initialSegment, 686303754964⟩,
    ⟨[0, 1, 3, 0, 1], .initialSegment, 477988482200⟩,
    ⟨[0, 1, 3, 0, 2], .initialSegment, 626043142126⟩,
    ⟨[0, 1, 3, 1], .initialSegment, 477988482200⟩,
    ⟨[0, 1, 3, 2], .initialSegment, 626043142126⟩,
    ⟨[0, 1, 3, 3], .initialSegment, 883042995540⟩,
    ⟨[0, 1, 4, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 4, 0, 0, 0, 1], .initialSegment, 550213969165⟩,
    ⟨[0, 1, 4, 0, 0, 1], .initialSegment, 605840347540⟩,
    ⟨[0, 1, 4, 0, 0, 2], .initialSegment, 847376807395⟩,
    ⟨[0, 1, 4, 0, 1], .initialSegment, 563708668530⟩,
    ⟨[0, 1, 4, 0, 2], .initialSegment, 769186059629⟩,
    ⟨[0, 1, 4, 1], .initialSegment, 563708668530⟩,
    ⟨[0, 1, 4, 2], .initialSegment, 769186059629⟩,
    ⟨[0, 1, 4, 3], .initialSegment, 1056434803670⟩,
    ⟨[0, 2, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 2, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 2, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 2, 0, 0, 0, 1, 1], .direct, 0⟩,
    ⟨[0, 2, 0, 0, 0, 2, 0], .direct, 0⟩,
    ⟨[0, 2, 0, 0, 0, 2, 1], .direct, 0⟩,
    ⟨[0, 2, 0, 0, 1, 0, 0], .kernel, 159586832512⟩,
    ⟨[0, 2, 0, 0, 1, 0, 1], .initialSegment, 364144975506⟩,
    ⟨[0, 2, 0, 0, 1, 1], .initialSegment, 365012480489⟩,
    ⟨[0, 2, 0, 0, 1, 2], .initialSegment, 542234438463⟩,
    ⟨[0, 2, 0, 0, 2], .initialSegment, 222608749078⟩,
    ⟨[0, 2, 0, 1, 0, 0, 0], .kernel, 178089462957⟩,
    ⟨[0, 2, 0, 1, 0, 0, 1], .initialSegment, 364144975506⟩,
    ⟨[0, 2, 0, 1, 0, 1], .initialSegment, 365012480489⟩,
    ⟨[0, 2, 0, 1, 0, 2], .initialSegment, 542234438463⟩,
    ⟨[0, 2, 0, 1, 1], .initialSegment, 353825201012⟩,
    ⟨[0, 2, 0, 1, 2], .initialSegment, 445217498156⟩,
    ⟨[0, 2, 0, 2], .initialSegment, 222608749078⟩,
    ⟨[0, 2, 0, 3], .initialSegment, 353825201012⟩,
    ⟨[0, 2, 1], .initialSegment, 184186693145⟩,
    ⟨[0, 2, 2, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 2, 2, 0, 0, 0, 1], .initialSegment, 523731808018⟩,
    ⟨[0, 2, 2, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 2, 2, 0, 0, 1, 1], .initialSegment, 1031914116337⟩,
    ⟨[0, 2, 2, 0, 0, 2], .initialSegment, 801990016291⟩,
    ⟨[0, 2, 2, 0, 1], .initialSegment, 523113093082⟩,
    ⟨[0, 2, 2, 0, 2], .initialSegment, 667826247234⟩,
    ⟨[0, 2, 2, 1], .initialSegment, 523113093082⟩,
    ⟨[0, 2, 2, 2], .initialSegment, 667826247234⟩,
    ⟨[0, 2, 2, 3], .initialSegment, 961365856067⟩,
    ⟨[0, 2, 3], .initialSegment, 347377355027⟩,
    ⟨[0, 2, 4], .initialSegment, 453993946328⟩,
    ⟨[0, 3, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 3, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 3, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 3, 0, 0, 0, 1, 1], .direct, 0⟩,
    ⟨[0, 3, 0, 0, 0, 2, 0], .direct, 0⟩,
    ⟨[0, 3, 0, 0, 0, 2, 1], .direct, 0⟩,
    ⟨[0, 3, 0, 0, 1, 0, 0], .kernel, 181407848869⟩,
    ⟨[0, 3, 0, 0, 1, 0, 1], .kernel, 399225382291⟩,
    ⟨[0, 3, 0, 0, 1, 1], .initialSegment, 485922548104⟩,
    ⟨[0, 3, 0, 0, 1, 2], .initialSegment, 718837681501⟩,
    ⟨[0, 3, 0, 0, 2], .initialSegment, 323968561473⟩,
    ⟨[0, 3, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 3, 0, 1, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 3, 0, 1, 0, 1], .initialSegment, 485922548104⟩,
    ⟨[0, 3, 0, 1, 0, 2], .initialSegment, 718837681501⟩,
    ⟨[0, 3, 0, 1, 1], .initialSegment, 466529274077⟩
  ]

set_option maxRecDepth 50000 in
theorem chunk_checked :
    certificates.all (checkResidueTerminal 19 2 4294967296 initialVector) = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block03
end

-- Data.ResidueP19.Block04
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block04

def certificates : List ResidueTerminal :=
  [
    ⟨[0, 3, 0, 1, 2], .initialSegment, 647937122946⟩,
    ⟨[0, 3, 0, 2], .initialSegment, 323968561473⟩,
    ⟨[0, 3, 0, 3], .initialSegment, 466529274077⟩,
    ⟨[0, 3, 1], .initialSegment, 212537673696⟩,
    ⟨[0, 3, 2], .initialSegment, 353825201012⟩,
    ⟨[0, 3, 3], .initialSegment, 424669667087⟩,
    ⟨[0, 3, 4], .initialSegment, 550213969165⟩,
    ⟨[0, 4, 0, 0, 0, 0, 0], .kernel, 140682202555⟩,
    ⟨[0, 4, 0, 0, 0, 0, 1], .kernel, 307427404842⟩,
    ⟨[0, 4, 0, 0, 0, 1, 0], .kernel, 279033904402⟩,
    ⟨[0, 4, 0, 0, 0, 1, 1], .kernel, 613797494264⟩,
    ⟨[0, 4, 0, 0, 0, 2, 0], .kernel, 445779106689⟩,
    ⟨[0, 4, 0, 0, 0, 2, 1], .direct, 0⟩,
    ⟨[0, 4, 0, 0, 1, 0, 0], .kernel, 235416005473⟩,
    ⟨[0, 4, 0, 0, 1, 0, 1], .initialSegment, 572510239417⟩,
    ⟨[0, 4, 0, 0, 1, 1], .initialSegment, 608517634538⟩,
    ⟨[0, 4, 0, 0, 1, 2], .initialSegment, 872327283825⟩,
    ⟨[0, 4, 0, 0, 2], .initialSegment, 403434393048⟩,
    ⟨[0, 4, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 4, 0, 1, 0, 0, 1], .initialSegment, 572510239417⟩,
    ⟨[0, 4, 0, 1, 0, 1], .initialSegment, 608517634538⟩,
    ⟨[0, 4, 0, 1, 0, 2], .initialSegment, 872327283825⟩,
    ⟨[0, 4, 0, 1, 1], .initialSegment, 571452780623⟩,
    ⟨[0, 4, 0, 1, 2], .initialSegment, 806868786096⟩,
    ⟨[0, 4, 0, 2], .initialSegment, 403434393048⟩,
    ⟨[0, 4, 0, 3], .initialSegment, 571452780623⟩,
    ⟨[0, 4, 1], .initialSegment, 302147545116⟩,
    ⟨[0, 4, 2], .initialSegment, 409531766610⟩,
    ⟨[0, 4, 3], .initialSegment, 550213969165⟩,
    ⟨[0, 4, 4], .initialSegment, 647278416165⟩,
    ⟨[0, 5, 0, 0, 0, 0, 0], .kernel, 159586832512⟩,
    ⟨[0, 5, 0, 0, 0, 0, 1], .initialSegment, 364144975506⟩,
    ⟨[0, 5, 0, 0, 0, 1], .initialSegment, 365012480489⟩,
    ⟨[0, 5, 0, 0, 0, 2], .initialSegment, 542234438463⟩,
    ⟨[0, 5, 0, 0, 1], .initialSegment, 353825201012⟩,
    ⟨[0, 5, 0, 0, 2], .initialSegment, 445217498156⟩,
    ⟨[0, 5, 0, 1], .initialSegment, 353825201012⟩,
    ⟨[0, 5, 0, 2], .initialSegment, 445217498156⟩,
    ⟨[0, 5, 0, 3], .initialSegment, 632140515688⟩,
    ⟨[0, 5, 1], .initialSegment, 346509850044⟩,
    ⟨[0, 5, 2], .initialSegment, 523113093082⟩,
    ⟨[0, 5, 3], .initialSegment, 676602695406⟩,
    ⟨[0, 5, 4], .initialSegment, 792594853183⟩,
    ⟨[0, 6], .initialSegment, 202060918009⟩,
    ⟨[0, 7], .initialSegment, 212537673696⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 1, 1], .kernel, 226817759835⟩,
    ⟨[1, 0, 0, 0, 0, 2, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 2, 1], .kernel, 313974031563⟩,
    ⟨[1, 0, 0, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 1, 0, 1], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 1, 1, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 1, 1, 1], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 1, 2], .initialSegment, 364144975506⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 180825643970⟩,
    ⟨[1, 0, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 1, 0, 0, 1], .kernel, 227875075255⟩,
    ⟨[1, 0, 0, 1, 0, 1, 0], .kernel, 198424259395⟩,
    ⟨[1, 0, 0, 1, 0, 1, 1], .kernel, 343824713143⟩,
    ⟨[1, 0, 0, 1, 0, 2], .initialSegment, 364144975506⟩,
    ⟨[1, 0, 0, 1, 1, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 1, 1, 0, 1], .kernel, 478258518902⟩
  ]

set_option maxRecDepth 50000 in
theorem chunk_checked :
    certificates.all (checkResidueTerminal 19 2 4294967296 initialVector) = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block04
end

-- Data.ResidueP19.Block05
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block05

def certificates : List ResidueTerminal :=
  [
    ⟨[1, 0, 0, 1, 1, 1], .initialSegment, 466529274077⟩,
    ⟨[1, 0, 0, 1, 1, 2], .initialSegment, 691501496481⟩,
    ⟨[1, 0, 0, 1, 2], .initialSegment, 361651287940⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 180825643970⟩,
    ⟨[1, 0, 0, 3, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 3, 0, 0, 1], .kernel, 478258518902⟩,
    ⟨[1, 0, 0, 3, 0, 1], .initialSegment, 466529274077⟩,
    ⟨[1, 0, 0, 3, 0, 2], .initialSegment, 691501496481⟩,
    ⟨[1, 0, 0, 3, 1, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 3, 1, 0, 1], .initialSegment, 921271862833⟩,
    ⟨[1, 0, 0, 3, 1, 1], .initialSegment, 916042137628⟩,
    ⟨[1, 0, 0, 3, 1, 2], .initialSegment, 1254579971818⟩,
    ⟨[1, 0, 0, 3, 2], .initialSegment, 723302575880⟩,
    ⟨[1, 0, 1, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 1, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[1, 0, 1, 0, 0, 1], .initialSegment, 212537673696⟩,
    ⟨[1, 0, 1, 0, 0, 2], .initialSegment, 359922431200⟩,
    ⟨[1, 0, 1, 0, 1, 0, 0], .kernel, 237327344766⟩,
    ⟨[1, 0, 1, 0, 1, 0, 1], .kernel, 452358562654⟩,
    ⟨[1, 0, 1, 0, 1, 1], .initialSegment, 423396481799⟩,
    ⟨[1, 0, 1, 0, 1, 2], .initialSegment, 631273010705⟩,
    ⟨[1, 0, 1, 0, 2], .initialSegment, 323968561473⟩,
    ⟨[1, 0, 1, 1, 0, 0, 0], .kernel, 208365263911⟩,
    ⟨[1, 0, 1, 1, 0, 0, 1], .kernel, 405110657713⟩,
    ⟨[1, 0, 1, 1, 0, 1], .initialSegment, 423396481799⟩,
    ⟨[1, 0, 1, 1, 0, 2], .initialSegment, 631273010705⟩,
    ⟨[1, 0, 1, 1, 1], .initialSegment, 471758999282⟩,
    ⟨[1, 0, 1, 1, 2], .initialSegment, 647937122946⟩,
    ⟨[1, 0, 1, 2], .initialSegment, 323968561473⟩,
    ⟨[1, 0, 1, 3], .initialSegment, 471758999282⟩,
    ⟨[1, 0, 2, 0, 0, 0, 0], .kernel, 167769688463⟩,
    ⟨[1, 0, 2, 0, 0, 0, 1], .initialSegment, 369374700711⟩,
    ⟨[1, 0, 2, 0, 0, 1], .initialSegment, 353825201012⟩,
    ⟨[1, 0, 2, 0, 0, 2], .initialSegment, 523731808018⟩,
    ⟨[1, 0, 2, 0, 1], .initialSegment, 359922431200⟩,
    ⟨[1, 0, 2, 0, 2], .initialSegment, 445217498156⟩,
    ⟨[1, 0, 2, 1], .initialSegment, 359922431200⟩,
    ⟨[1, 0, 2, 2], .initialSegment, 445217498156⟩,
    ⟨[1, 0, 2, 3], .initialSegment, 631273010705⟩,
    ⟨[1, 0, 3], .initialSegment, 212537673696⟩,
    ⟨[1, 0, 4], .initialSegment, 302147545116⟩,
    ⟨[1, 1, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 1, 0, 0, 0, 0, 1], .kernel, 238600673428⟩,
    ⟨[1, 1, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[1, 1, 0, 0, 0, 1, 1], .kernel, 465418433263⟩,
    ⟨[1, 1, 0, 0, 0, 2, 0], .direct, 0⟩,
    ⟨[1, 1, 0, 0, 0, 2, 1], .kernel, 603208526577⟩,
    ⟨[1, 1, 0, 0, 1, 0, 0], .kernel, 217817533422⟩,
    ⟨[1, 1, 0, 0, 1, 0, 1], .kernel, 427619026105⟩,
    ⟨[1, 1, 0, 0, 1, 1], .initialSegment, 485922548104⟩,
    ⟨[1, 1, 0, 0, 1, 2], .initialSegment, 718837681501⟩,
    ⟨[1, 1, 0, 0, 2], .initialSegment, 323968561473⟩,
    ⟨[1, 1, 0, 1, 0, 0, 0], .kernel, 240931174136⟩,
    ⟨[1, 1, 0, 1, 0, 0, 1], .kernel, 377448082162⟩,
    ⟨[1, 1, 0, 1, 0, 1], .initialSegment, 485922548104⟩,
    ⟨[1, 1, 0, 1, 0, 2], .initialSegment, 718837681501⟩,
    ⟨[1, 1, 0, 1, 1], .initialSegment, 466529274077⟩,
    ⟨[1, 1, 0, 1, 2], .initialSegment, 647937122946⟩,
    ⟨[1, 1, 0, 2], .initialSegment, 323968561473⟩,
    ⟨[1, 1, 0, 3], .initialSegment, 466529274077⟩,
    ⟨[1, 1, 1], .initialSegment, 212537673696⟩,
    ⟨[1, 1, 2], .initialSegment, 353825201012⟩,
    ⟨[1, 1, 3], .initialSegment, 424669667087⟩,
    ⟨[1, 1, 4], .initialSegment, 550213969165⟩
  ]

set_option maxRecDepth 50000 in
theorem chunk_checked :
    certificates.all (checkResidueTerminal 19 2 4294967296 initialVector) = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block05
end

-- Data.ResidueP19.Block06
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block06

def certificates : List ResidueTerminal :=
  [
    ⟨[1, 2, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 2, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[1, 2, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[1, 2, 0, 0, 0, 1, 1], .kernel, 735854092027⟩,
    ⟨[1, 2, 0, 0, 0, 2, 0], .direct, 0⟩,
    ⟨[1, 2, 0, 0, 0, 2, 1], .kernel, 1049828123590⟩,
    ⟨[1, 2, 0, 0, 1], .initialSegment, 364144975506⟩,
    ⟨[1, 2, 0, 0, 2], .initialSegment, 445217498156⟩,
    ⟨[1, 2, 0, 1], .initialSegment, 364144975506⟩,
    ⟨[1, 2, 0, 2], .initialSegment, 445217498156⟩,
    ⟨[1, 2, 0, 3], .initialSegment, 691501496481⟩,
    ⟨[1, 2, 1], .initialSegment, 359922431200⟩,
    ⟨[1, 2, 2], .initialSegment, 523731808018⟩,
    ⟨[1, 2, 3], .initialSegment, 632140515688⟩,
    ⟨[1, 2, 4], .initialSegment, 799042699168⟩,
    ⟨[1, 3, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 3, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[1, 3, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[1, 3, 0, 0, 0, 1, 1], .direct, 0⟩,
    ⟨[1, 3, 0, 0, 0, 2, 0], .direct, 0⟩,
    ⟨[1, 3, 0, 0, 0, 2, 1], .initialSegment, 1477526532451⟩,
    ⟨[1, 3, 0, 0, 1, 0, 0], .kernel, 399225382291⟩,
    ⟨[1, 3, 0, 0, 1, 0, 1], .initialSegment, 959606511163⟩,
    ⟨[1, 3, 0, 0, 1, 1], .initialSegment, 936655214923⟩,
    ⟨[1, 3, 0, 0, 1, 2], .initialSegment, 1387225537268⟩,
    ⟨[1, 3, 0, 0, 2], .initialSegment, 626043142126⟩,
    ⟨[1, 3, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 3, 0, 1, 0, 0, 1], .initialSegment, 959606511163⟩,
    ⟨[1, 3, 0, 1, 0, 1], .initialSegment, 936655214923⟩,
    ⟨[1, 3, 0, 1, 0, 2], .initialSegment, 1387225537268⟩,
    ⟨[1, 3, 0, 1, 1], .initialSegment, 908261571109⟩,
    ⟨[1, 3, 0, 1, 2], .initialSegment, 1252086284252⟩,
    ⟨[1, 3, 0, 2], .initialSegment, 626043142126⟩,
    ⟨[1, 3, 0, 3], .initialSegment, 908261571109⟩,
    ⟨[1, 3, 1], .initialSegment, 421065837717⟩,
    ⟨[1, 3, 2], .initialSegment, 691501496481⟩,
    ⟨[1, 3, 3], .initialSegment, 835844634809⟩,
    ⟨[1, 3, 4], .initialSegment, 1047109123217⟩,
    ⟨[1, 4, 0, 0, 0, 0, 0], .kernel, 307427404842⟩,
    ⟨[1, 4, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[1, 4, 0, 0, 0, 1, 0], .kernel, 613797494264⟩,
    ⟨[1, 4, 0, 0, 0, 1, 1], .initialSegment, 1207090873687⟩,
    ⟨[1, 4, 0, 0, 0, 2, 0], .direct, 0⟩,
    ⟨[1, 4, 0, 0, 0, 2, 1], .initialSegment, 1791500564014⟩,
    ⟨[1, 4, 0, 0, 1], .initialSegment, 572510239417⟩,
    ⟨[1, 4, 0, 0, 2], .initialSegment, 769186059629⟩,
    ⟨[1, 4, 0, 1], .initialSegment, 572510239417⟩,
    ⟨[1, 4, 0, 2], .initialSegment, 769186059629⟩,
    ⟨[1, 4, 0, 3], .initialSegment, 1075556149051⟩,
    ⟨[1, 4, 1], .initialSegment, 563626550321⟩,
    ⟨[1, 4, 2], .initialSegment, 809362473662⟩,
    ⟨[1, 4, 3], .initialSegment, 1047109123217⟩,
    ⟨[1, 4, 4], .initialSegment, 1281062132965⟩,
    ⟨[1, 5], .initialSegment, 364144975506⟩,
    ⟨[1, 6], .initialSegment, 390627136653⟩,
    ⟨[1, 7], .initialSegment, 421065837717⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[2, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[2, 0, 0, 0, 0, 1, 0], .kernel, 176603243038⟩,
    ⟨[2, 0, 0, 0, 0, 1, 1], .initialSegment, 364144975506⟩,
    ⟨[2, 0, 0, 0, 0, 2, 0], .kernel, 244854884809⟩,
    ⟨[2, 0, 0, 0, 0, 2, 1], .kernel, 404498823724⟩,
    ⟨[2, 0, 0, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[2, 0, 0, 0, 1, 0, 1], .initialSegment, 369374700711⟩
  ]

set_option maxRecDepth 50000 in
theorem chunk_checked :
    certificates.all (checkResidueTerminal 19 2 4294967296 initialVector) = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block06
end

-- Data.ResidueP19.Block07
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block07

def certificates : List ResidueTerminal :=
  [
    ⟨[2, 0, 0, 0, 1, 1], .initialSegment, 353825201012⟩,
    ⟨[2, 0, 0, 0, 1, 2], .initialSegment, 523731808018⟩,
    ⟨[2, 0, 0, 0, 2], .initialSegment, 222608749078⟩,
    ⟨[2, 0, 0, 1, 0, 0, 0], .kernel, 173866918651⟩,
    ⟨[2, 0, 0, 1, 0, 0, 1], .initialSegment, 369374700711⟩,
    ⟨[2, 0, 0, 1, 0, 1], .initialSegment, 353825201012⟩,
    ⟨[2, 0, 0, 1, 0, 2], .initialSegment, 523731808018⟩,
    ⟨[2, 0, 0, 1, 1], .initialSegment, 359922431200⟩,
    ⟨[2, 0, 0, 1, 2], .initialSegment, 445217498156⟩,
    ⟨[2, 0, 0, 2], .initialSegment, 222608749078⟩,
    ⟨[2, 0, 0, 3], .initialSegment, 359922431200⟩,
    ⟨[2, 0, 1, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[2, 0, 1, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[2, 0, 1, 0, 0, 1], .initialSegment, 346509850044⟩,
    ⟨[2, 0, 1, 0, 0, 2], .initialSegment, 526824614680⟩,
    ⟨[2, 0, 1, 0, 1], .initialSegment, 359054926217⟩,
    ⟨[2, 0, 1, 0, 2], .initialSegment, 445217498156⟩,
    ⟨[2, 0, 1, 1], .initialSegment, 359054926217⟩,
    ⟨[2, 0, 1, 2], .initialSegment, 445217498156⟩,
    ⟨[2, 0, 1, 3], .initialSegment, 687278952175⟩,
    ⟨[2, 0, 2, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[2, 0, 2, 0, 0, 0, 1], .initialSegment, 542374114379⟩,
    ⟨[2, 0, 2, 0, 0, 1], .initialSegment, 523113093082⟩,
    ⟨[2, 0, 2, 0, 0, 2], .initialSegment, 737755792568⟩,
    ⟨[2, 0, 2, 0, 1], .initialSegment, 526824614680⟩,
    ⟨[2, 0, 2, 0, 2], .initialSegment, 667826247234⟩,
    ⟨[2, 0, 2, 1], .initialSegment, 526824614680⟩,
    ⟨[2, 0, 2, 2], .initialSegment, 667826247234⟩,
    ⟨[2, 0, 2, 3], .initialSegment, 964726761868⟩,
    ⟨[2, 0, 3], .initialSegment, 346509850044⟩,
    ⟨[2, 0, 4], .initialSegment, 406795442223⟩,
    ⟨[2, 1, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[2, 1, 0, 0, 0, 0, 1], .initialSegment, 364144975506⟩,
    ⟨[2, 1, 0, 0, 0, 1], .initialSegment, 365012480489⟩,
    ⟨[2, 1, 0, 0, 0, 2], .initialSegment, 542234438463⟩,
    ⟨[2, 1, 0, 0, 1], .initialSegment, 353825201012⟩,
    ⟨[2, 1, 0, 0, 2], .initialSegment, 445217498156⟩,
    ⟨[2, 1, 0, 1], .initialSegment, 353825201012⟩,
    ⟨[2, 1, 0, 2], .initialSegment, 445217498156⟩,
    ⟨[2, 1, 0, 3], .initialSegment, 632140515688⟩,
    ⟨[2, 1, 1], .initialSegment, 346509850044⟩,
    ⟨[2, 1, 2], .initialSegment, 523113093082⟩,
    ⟨[2, 1, 3], .initialSegment, 676602695406⟩,
    ⟨[2, 1, 4], .initialSegment, 792594853183⟩,
    ⟨[2, 2, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[2, 2, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[2, 2, 0, 0, 0, 1], .initialSegment, 542234438463⟩,
    ⟨[2, 2, 0, 0, 0, 2], .initialSegment, 824204168334⟩,
    ⟨[2, 2, 0, 0, 1], .initialSegment, 523731808018⟩,
    ⟨[2, 2, 0, 0, 2], .initialSegment, 667826247234⟩,
    ⟨[2, 2, 0, 1], .initialSegment, 523731808018⟩,
    ⟨[2, 2, 0, 2], .initialSegment, 667826247234⟩,
    ⟨[2, 2, 0, 3], .initialSegment, 983229392313⟩,
    ⟨[2, 2, 1], .initialSegment, 526824614680⟩,
    ⟨[2, 2, 2], .initialSegment, 737755792568⟩,
    ⟨[2, 2, 3], .initialSegment, 961365856067⟩,
    ⟨[2, 2, 4], .initialSegment, 1190939340316⟩,
    ⟨[2, 3], .initialSegment, 364144975506⟩,
    ⟨[2, 4, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[2, 4, 0, 0, 0, 0, 1], .initialSegment, 891837095169⟩,
    ⟨[2, 4, 0, 0, 0, 1], .initialSegment, 872327283825⟩,
    ⟨[2, 4, 0, 0, 0, 2], .initialSegment, 1295271631591⟩,
    ⟨[2, 4, 0, 0, 1], .initialSegment, 809362473662⟩,
    ⟨[2, 4, 0, 0, 2], .initialSegment, 1113043745390⟩
  ]

set_option maxRecDepth 50000 in
theorem chunk_checked :
    certificates.all (checkResidueTerminal 19 2 4294967296 initialVector) = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block07
end

-- Data.ResidueP19.Block08
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block08

def certificates : List ResidueTerminal :=
  [
    ⟨[2, 4, 0, 1], .initialSegment, 809362473662⟩,
    ⟨[2, 4, 0, 2], .initialSegment, 1113043745390⟩,
    ⟨[2, 4, 0, 3], .initialSegment, 1581936492793⟩,
    ⟨[2, 4, 1], .initialSegment, 805139929356⟩,
    ⟨[2, 4, 2], .initialSegment, 1191558055252⟩,
    ⟨[2, 4, 3], .initialSegment, 1522575512000⟩,
    ⟨[2, 4, 4], .initialSegment, 1912086444558⟩,
    ⟨[2, 5], .initialSegment, 523731808018⟩,
    ⟨[2, 6], .initialSegment, 576433950090⟩,
    ⟨[2, 7], .initialSegment, 631273010705⟩,
    ⟨[3, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[3, 0, 0, 0, 0, 0, 1], .kernel, 241499754551⟩,
    ⟨[3, 0, 0, 0, 0, 1], .initialSegment, 212537673696⟩,
    ⟨[3, 0, 0, 0, 0, 2], .initialSegment, 359922431200⟩,
    ⟨[3, 0, 0, 0, 1, 0, 0], .kernel, 207876528906⟩,
    ⟨[3, 0, 0, 0, 1, 0, 1], .kernel, 366333081535⟩,
    ⟨[3, 0, 0, 0, 1, 1], .initialSegment, 423396481799⟩,
    ⟨[3, 0, 0, 0, 1, 2], .initialSegment, 631273010705⟩,
    ⟨[3, 0, 0, 0, 2], .initialSegment, 323968561473⟩,
    ⟨[3, 0, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[3, 0, 0, 1, 0, 0, 1], .direct, 0⟩,
    ⟨[3, 0, 0, 1, 0, 1], .initialSegment, 423396481799⟩,
    ⟨[3, 0, 0, 1, 0, 2], .initialSegment, 631273010705⟩,
    ⟨[3, 0, 0, 1, 1], .initialSegment, 471758999282⟩,
    ⟨[3, 0, 0, 1, 2], .initialSegment, 647937122946⟩,
    ⟨[3, 0, 0, 2], .initialSegment, 323968561473⟩,
    ⟨[3, 0, 0, 3], .initialSegment, 471758999282⟩,
    ⟨[3, 0, 1, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[3, 0, 1, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[3, 0, 1, 0, 0, 1], .initialSegment, 423802162104⟩,
    ⟨[3, 0, 1, 0, 0, 2], .initialSegment, 687278952175⟩,
    ⟨[3, 0, 1, 0, 1], .initialSegment, 478913688264⟩,
    ⟨[3, 0, 1, 0, 2], .initialSegment, 626043142126⟩,
    ⟨[3, 0, 1, 1], .initialSegment, 478913688264⟩,
    ⟨[3, 0, 1, 2], .initialSegment, 626043142126⟩,
    ⟨[3, 0, 1, 3], .initialSegment, 917451607959⟩,
    ⟨[3, 0, 2], .initialSegment, 359054926217⟩,
    ⟨[3, 0, 3], .initialSegment, 423802162104⟩,
    ⟨[3, 0, 4], .initialSegment, 543660924151⟩,
    ⟨[3, 1], .initialSegment, 212537673696⟩,
    ⟨[3, 2], .initialSegment, 359922431200⟩,
    ⟨[3, 3], .initialSegment, 421065837717⟩,
    ⟨[3, 4], .initialSegment, 563626550321⟩,
    ⟨[3, 5], .initialSegment, 631273010705⟩,
    ⟨[3, 6], .initialSegment, 747365043272⟩,
    ⟨[3, 7], .initialSegment, 841074360014⟩,
    ⟨[4, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[4, 0, 0, 0, 0, 0, 1], .kernel, 279764829291⟩,
    ⟨[4, 0, 0, 0, 0, 1], .initialSegment, 302147545116⟩,
    ⟨[4, 0, 0, 0, 0, 2], .initialSegment, 408664261627⟩,
    ⟨[4, 0, 0, 0, 1, 0, 0], .kernel, 248472104354⟩,
    ⟨[4, 0, 0, 0, 1, 0, 1], .initialSegment, 614971347001⟩,
    ⟨[4, 0, 0, 0, 1, 1], .initialSegment, 536100554864⟩,
    ⟨[4, 0, 0, 0, 1, 2], .initialSegment, 805139929356⟩,
    ⟨[4, 0, 0, 0, 2], .initialSegment, 403434393048⟩,
    ⟨[4, 0, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[4, 0, 0, 1, 0, 0, 1], .initialSegment, 614971347001⟩,
    ⟨[4, 0, 0, 1, 0, 1], .initialSegment, 536100554864⟩,
    ⟨[4, 0, 0, 1, 0, 2], .initialSegment, 805139929356⟩,
    ⟨[4, 0, 0, 1, 1], .initialSegment, 576682505828⟩,
    ⟨[4, 0, 0, 1, 2], .initialSegment, 806868786096⟩,
    ⟨[4, 0, 0, 2], .initialSegment, 403434393048⟩,
    ⟨[4, 0, 0, 3], .initialSegment, 576682505828⟩,
    ⟨[4, 0, 1, 0, 0, 0, 0], .direct, 0⟩
  ]

set_option maxRecDepth 50000 in
theorem chunk_checked :
    certificates.all (checkResidueTerminal 19 2 4294967296 initialVector) = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block08
end

-- Data.ResidueP19.Block09
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block09

def certificates : List ResidueTerminal :=
  [
    ⟨[4, 0, 1, 0, 0, 0, 1], .kernel, 600149000463⟩,
    ⟨[4, 0, 1, 0, 0, 1], .initialSegment, 543660924151⟩,
    ⟨[4, 0, 1, 0, 0, 2], .initialSegment, 804272424373⟩,
    ⟨[4, 0, 1, 0, 1], .initialSegment, 565551370724⟩,
    ⟨[4, 0, 1, 0, 2], .initialSegment, 769186059629⟩,
    ⟨[4, 0, 1, 1], .initialSegment, 565551370724⟩,
    ⟨[4, 0, 1, 2], .initialSegment, 769186059629⟩,
    ⟨[4, 0, 1, 3], .initialSegment, 1083062849570⟩,
    ⟨[4, 0, 2, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[4, 0, 2, 0, 0, 0, 1], .initialSegment, 884010721493⟩,
    ⟨[4, 0, 2, 0, 0, 1], .initialSegment, 791727348200⟩,
    ⟨[4, 0, 2, 0, 0, 2], .initialSegment, 1194650861914⟩,
    ⟨[4, 0, 2, 0, 1], .initialSegment, 804272424373⟩,
    ⟨[4, 0, 2, 0, 2], .initialSegment, 1113043745390⟩,
    ⟨[4, 0, 2, 1], .initialSegment, 804272424373⟩,
    ⟨[4, 0, 2, 2], .initialSegment, 1113043745390⟩,
    ⟨[4, 0, 2, 3], .initialSegment, 1577713948487⟩,
    ⟨[4, 0, 3], .initialSegment, 543660924151⟩,
    ⟨[4, 0, 4], .initialSegment, 646410911182⟩,
    ⟨[4, 1], .initialSegment, 302147545116⟩,
    ⟨[4, 2], .initialSegment, 408664261627⟩,
    ⟨[4, 3], .initialSegment, 563626550321⟩,
    ⟨[4, 4], .initialSegment, 643674586795⟩,
    ⟨[4, 5], .initialSegment, 805139929356⟩,
    ⟨[4, 6], .initialSegment, 880363920930⟩,
    ⟨[4, 7], .initialSegment, 1038225434121⟩,
    ⟨[5, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[5, 0, 0, 0, 0, 0, 1], .initialSegment, 369374700711⟩,
    ⟨[5, 0, 0, 0, 0, 1], .initialSegment, 353825201012⟩,
    ⟨[5, 0, 0, 0, 0, 2], .initialSegment, 523731808018⟩,
    ⟨[5, 0, 0, 0, 1], .initialSegment, 359922431200⟩,
    ⟨[5, 0, 0, 0, 2], .initialSegment, 445217498156⟩,
    ⟨[5, 0, 0, 1], .initialSegment, 359922431200⟩,
    ⟨[5, 0, 0, 2], .initialSegment, 445217498156⟩,
    ⟨[5, 0, 0, 3], .initialSegment, 631273010705⟩,
    ⟨[5, 0, 1], .initialSegment, 359054926217⟩,
    ⟨[5, 0, 2], .initialSegment, 526824614680⟩,
    ⟨[5, 0, 3], .initialSegment, 629404191301⟩,
    ⟨[5, 0, 4], .initialSegment, 791727348200⟩,
    ⟨[5, 1], .initialSegment, 353825201012⟩,
    ⟨[5, 2], .initialSegment, 523731808018⟩,
    ⟨[5, 3], .initialSegment, 691501496481⟩,
    ⟨[5, 4], .initialSegment, 809362473662⟩,
    ⟨[5, 5], .initialSegment, 983229392313⟩,
    ⟨[5, 6], .initialSegment, 1077358013844⟩,
    ⟨[5, 7], .initialSegment, 1250357427512⟩,
    ⟨[6], .initialSegment, 198457088639⟩,
    ⟨[7], .initialSegment, 212537673696⟩,
    ⟨[8], .initialSegment, 222608749078⟩,
    ⟨[9], .initialSegment, 302147545116⟩,
    ⟨[10, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[10, 0, 0, 0, 0, 0, 1], .initialSegment, 653236421741⟩,
    ⟨[10, 0, 0, 0, 0, 1], .initialSegment, 601891625061⟩,
    ⟨[10, 0, 0, 0, 0, 2], .initialSegment, 914110245559⟩,
    ⟨[10, 0, 0, 0, 1], .initialSegment, 599560980979⟩,
    ⟨[10, 0, 0, 0, 2], .initialSegment, 848651891204⟩,
    ⟨[10, 0, 0, 1], .initialSegment, 599560980979⟩,
    ⟨[10, 0, 0, 2], .initialSegment, 848651891204⟩,
    ⟨[10, 0, 0, 3], .initialSegment, 1189669692447⟩,
    ⟨[10, 0, 1], .initialSegment, 593007935965⟩,
    ⟨[10, 0, 2], .initialSegment, 853881759783⟩,
    ⟨[10, 0, 3], .initialSegment, 1102972670008⟩,
    ⟨[10, 0, 4], .initialSegment, 1415191290506⟩,
    ⟨[10, 1], .initialSegment, 601891625061⟩
  ]

set_option maxRecDepth 50000 in
theorem chunk_checked :
    certificates.all (checkResidueTerminal 19 2 4294967296 initialVector) = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block09
end

-- Data.ResidueP19.Block10
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block10

def certificates : List ResidueTerminal :=
  [
    ⟨[10, 2], .initialSegment, 914110245559⟩,
    ⟨[10, 3], .initialSegment, 1172653425295⟩,
    ⟨[10, 4], .initialSegment, 1441254290238⟩,
    ⟨[10, 5], .initialSegment, 1699797469974⟩,
    ⟨[10, 6], .initialSegment, 1948888380199⟩,
    ⟨[10, 7], .initialSegment, 2201935830341⟩,
    ⟨[11], .initialSegment, 359922431200⟩,
    ⟨[12], .initialSegment, 370399186887⟩,
    ⟨[13], .initialSegment, 395856861858⟩,
    ⟨[14], .initialSegment, 408664261627⟩,
    ⟨[15], .initialSegment, 421065837717⟩,
    ⟨[16], .initialSegment, 435146422774⟩,
    ⟨[17], .initialSegment, 445217498156⟩
  ]

set_option maxRecDepth 50000 in
theorem chunk_checked :
    certificates.all (checkResidueTerminal 19 2 4294967296 initialVector) = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Block10
end

-- Data.ResidueP19.Terminals
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19

def terminalPrefixes : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 0, 2, 1],
  [0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 2, 0],
  [0, 0, 0, 0, 1, 2, 1],
  [0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 2, 0, 1],
  [0, 0, 0, 0, 2, 1],
  [0, 0, 0, 0, 2, 2],
  [0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 1],
  [0, 0, 0, 1, 0, 1, 0],
  [0, 0, 0, 1, 0, 1, 1],
  [0, 0, 0, 1, 0, 2, 0],
  [0, 0, 0, 1, 0, 2, 1],
  [0, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 1, 1, 0, 1],
  [0, 0, 0, 1, 1, 1, 0],
  [0, 0, 0, 1, 1, 1, 1],
  [0, 0, 0, 1, 1, 2],
  [0, 0, 0, 1, 2, 0, 0],
  [0, 0, 0, 1, 2, 0, 1],
  [0, 0, 0, 1, 2, 1],
  [0, 0, 0, 1, 2, 2],
  [0, 0, 0, 2, 0, 0, 0],
  [0, 0, 0, 2, 0, 0, 1],
  [0, 0, 0, 2, 0, 1],
  [0, 0, 0, 2, 0, 2],
  [0, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 2, 1, 0, 1],
  [0, 0, 0, 2, 1, 1],
  [0, 0, 0, 2, 1, 2],
  [0, 0, 0, 2, 2, 0, 0],
  [0, 0, 0, 2, 2, 0, 1],
  [0, 0, 0, 2, 2, 1],
  [0, 0, 0, 2, 2, 2],
  [0, 0, 0, 3, 0, 0, 0],
  [0, 0, 0, 3, 0, 0, 1],
  [0, 0, 0, 3, 0, 1, 0],
  [0, 0, 0, 3, 0, 1, 1],
  [0, 0, 0, 3, 0, 2],
  [0, 0, 0, 3, 1, 0, 0],
  [0, 0, 0, 3, 1, 0, 1],
  [0, 0, 0, 3, 1, 1, 0],
  [0, 0, 0, 3, 1, 1, 1],
  [0, 0, 0, 3, 1, 2],
  [0, 0, 0, 3, 2, 0, 0],
  [0, 0, 0, 3, 2, 0, 1],
  [0, 0, 0, 3, 2, 1],
  [0, 0, 0, 3, 2, 2],
  [0, 0, 1, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 1],
  [0, 0, 1, 0, 0, 1, 0],
  [0, 0, 1, 0, 0, 1, 1],
  [0, 0, 1, 0, 0, 2],
  [0, 0, 1, 0, 1, 0, 0],
  [0, 0, 1, 0, 1, 0, 1],
  [0, 0, 1, 0, 1, 1, 0],
  [0, 0, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 1, 2],
  [0, 0, 1, 0, 2],
  [0, 0, 1, 1, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 1],
  [0, 0, 1, 1, 0, 1, 0],
  [0, 0, 1, 1, 0, 1, 1],
  [0, 0, 1, 1, 0, 2],
  [0, 0, 1, 1, 1, 0, 0],
  [0, 0, 1, 1, 1, 0, 1],
  [0, 0, 1, 1, 1, 1],
  [0, 0, 1, 1, 1, 2],
  [0, 0, 1, 1, 2],
  [0, 0, 1, 2],
  [0, 0, 1, 3, 0, 0, 0],
  [0, 0, 1, 3, 0, 0, 1],
  [0, 0, 1, 3, 0, 1],
  [0, 0, 1, 3, 0, 2],
  [0, 0, 1, 3, 1, 0, 0],
  [0, 0, 1, 3, 1, 0, 1],
  [0, 0, 1, 3, 1, 1],
  [0, 0, 1, 3, 1, 2],
  [0, 0, 1, 3, 2],
  [0, 0, 2, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 1],
  [0, 0, 2, 0, 0, 1, 0],
  [0, 0, 2, 0, 0, 1, 1],
  [0, 0, 2, 0, 0, 2, 0],
  [0, 0, 2, 0, 0, 2, 1],
  [0, 0, 2, 0, 1],
  [0, 0, 2, 0, 2],
  [0, 0, 2, 1],
  [0, 0, 2, 2],
  [0, 0, 2, 3],
  [0, 0, 3, 0, 0, 0, 0],
  [0, 0, 3, 0, 0, 0, 1],
  [0, 0, 3, 0, 0, 1, 0],
  [0, 0, 3, 0, 0, 1, 1],
  [0, 0, 3, 0, 0, 2],
  [0, 0, 3, 0, 1, 0, 0],
  [0, 0, 3, 0, 1, 0, 1],
  [0, 0, 3, 0, 1, 1],
  [0, 0, 3, 0, 1, 2],
  [0, 0, 3, 0, 2],
  [0, 0, 3, 1, 0, 0, 0],
  [0, 0, 3, 1, 0, 0, 1],
  [0, 0, 3, 1, 0, 1],
  [0, 0, 3, 1, 0, 2],
  [0, 0, 3, 1, 1],
  [0, 0, 3, 1, 2],
  [0, 0, 3, 2],
  [0, 0, 3, 3],
  [0, 0, 4, 0, 0, 0, 0],
  [0, 0, 4, 0, 0, 0, 1],
  [0, 0, 4, 0, 0, 1, 0],
  [0, 0, 4, 0, 0, 1, 1],
  [0, 0, 4, 0, 0, 2],
  [0, 0, 4, 0, 1],
  [0, 0, 4, 0, 2],
  [0, 0, 4, 1],
  [0, 0, 4, 2],
  [0, 0, 4, 3],
  [0, 1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 1],
  [0, 1, 0, 0, 0, 1, 0],
  [0, 1, 0, 0, 0, 1, 1],
  [0, 1, 0, 0, 0, 2, 0],
  [0, 1, 0, 0, 0, 2, 1],
  [0, 1, 0, 0, 1, 0, 0],
  [0, 1, 0, 0, 1, 0, 1],
  [0, 1, 0, 0, 1, 1, 0],
  [0, 1, 0, 0, 1, 1, 1],
  [0, 1, 0, 0, 1, 2],
  [0, 1, 0, 0, 2],
  [0, 1, 0, 1, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 1],
  [0, 1, 0, 1, 0, 1, 0],
  [0, 1, 0, 1, 0, 1, 1],
  [0, 1, 0, 1, 0, 2],
  [0, 1, 0, 1, 1, 0, 0],
  [0, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 1, 1, 1, 0],
  [0, 1, 0, 1, 1, 1, 1],
  [0, 1, 0, 1, 1, 2],
  [0, 1, 0, 1, 2],
  [0, 1, 0, 2],
  [0, 1, 0, 3, 0, 0, 0],
  [0, 1, 0, 3, 0, 0, 1],
  [0, 1, 0, 3, 0, 1, 0],
  [0, 1, 0, 3, 0, 1, 1],
  [0, 1, 0, 3, 0, 2],
  [0, 1, 0, 3, 1, 0, 0],
  [0, 1, 0, 3, 1, 0, 1],
  [0, 1, 0, 3, 1, 1],
  [0, 1, 0, 3, 1, 2],
  [0, 1, 0, 3, 2],
  [0, 1, 1, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 1],
  [0, 1, 1, 0, 0, 1, 0],
  [0, 1, 1, 0, 0, 1, 1],
  [0, 1, 1, 0, 0, 2],
  [0, 1, 1, 0, 1, 0, 0],
  [0, 1, 1, 0, 1, 0, 1],
  [0, 1, 1, 0, 1, 1],
  [0, 1, 1, 0, 1, 2],
  [0, 1, 1, 0, 2],
  [0, 1, 1, 1, 0, 0, 0],
  [0, 1, 1, 1, 0, 0, 1],
  [0, 1, 1, 1, 0, 1],
  [0, 1, 1, 1, 0, 2],
  [0, 1, 1, 1, 1],
  [0, 1, 1, 1, 2],
  [0, 1, 1, 2],
  [0, 1, 1, 3],
  [0, 1, 2, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 0, 1],
  [0, 1, 2, 0, 0, 1, 0],
  [0, 1, 2, 0, 0, 1, 1],
  [0, 1, 2, 0, 0, 2, 0],
  [0, 1, 2, 0, 0, 2, 1],
  [0, 1, 2, 0, 1],
  [0, 1, 2, 0, 2],
  [0, 1, 2, 1],
  [0, 1, 2, 2],
  [0, 1, 2, 3],
  [0, 1, 3, 0, 0, 0, 0],
  [0, 1, 3, 0, 0, 0, 1],
  [0, 1, 3, 0, 0, 1],
  [0, 1, 3, 0, 0, 2],
  [0, 1, 3, 0, 1],
  [0, 1, 3, 0, 2],
  [0, 1, 3, 1],
  [0, 1, 3, 2],
  [0, 1, 3, 3],
  [0, 1, 4, 0, 0, 0, 0],
  [0, 1, 4, 0, 0, 0, 1],
  [0, 1, 4, 0, 0, 1],
  [0, 1, 4, 0, 0, 2],
  [0, 1, 4, 0, 1],
  [0, 1, 4, 0, 2],
  [0, 1, 4, 1],
  [0, 1, 4, 2],
  [0, 1, 4, 3],
  [0, 2, 0, 0, 0, 0, 0],
  [0, 2, 0, 0, 0, 0, 1],
  [0, 2, 0, 0, 0, 1, 0],
  [0, 2, 0, 0, 0, 1, 1],
  [0, 2, 0, 0, 0, 2, 0],
  [0, 2, 0, 0, 0, 2, 1],
  [0, 2, 0, 0, 1, 0, 0],
  [0, 2, 0, 0, 1, 0, 1],
  [0, 2, 0, 0, 1, 1],
  [0, 2, 0, 0, 1, 2],
  [0, 2, 0, 0, 2],
  [0, 2, 0, 1, 0, 0, 0],
  [0, 2, 0, 1, 0, 0, 1],
  [0, 2, 0, 1, 0, 1],
  [0, 2, 0, 1, 0, 2],
  [0, 2, 0, 1, 1],
  [0, 2, 0, 1, 2],
  [0, 2, 0, 2],
  [0, 2, 0, 3],
  [0, 2, 1],
  [0, 2, 2, 0, 0, 0, 0],
  [0, 2, 2, 0, 0, 0, 1],
  [0, 2, 2, 0, 0, 1, 0],
  [0, 2, 2, 0, 0, 1, 1],
  [0, 2, 2, 0, 0, 2],
  [0, 2, 2, 0, 1],
  [0, 2, 2, 0, 2],
  [0, 2, 2, 1],
  [0, 2, 2, 2],
  [0, 2, 2, 3],
  [0, 2, 3],
  [0, 2, 4],
  [0, 3, 0, 0, 0, 0, 0],
  [0, 3, 0, 0, 0, 0, 1],
  [0, 3, 0, 0, 0, 1, 0],
  [0, 3, 0, 0, 0, 1, 1],
  [0, 3, 0, 0, 0, 2, 0],
  [0, 3, 0, 0, 0, 2, 1],
  [0, 3, 0, 0, 1, 0, 0],
  [0, 3, 0, 0, 1, 0, 1],
  [0, 3, 0, 0, 1, 1],
  [0, 3, 0, 0, 1, 2],
  [0, 3, 0, 0, 2],
  [0, 3, 0, 1, 0, 0, 0],
  [0, 3, 0, 1, 0, 0, 1],
  [0, 3, 0, 1, 0, 1],
  [0, 3, 0, 1, 0, 2],
  [0, 3, 0, 1, 1],
  [0, 3, 0, 1, 2],
  [0, 3, 0, 2],
  [0, 3, 0, 3],
  [0, 3, 1],
  [0, 3, 2],
  [0, 3, 3],
  [0, 3, 4],
  [0, 4, 0, 0, 0, 0, 0],
  [0, 4, 0, 0, 0, 0, 1],
  [0, 4, 0, 0, 0, 1, 0],
  [0, 4, 0, 0, 0, 1, 1],
  [0, 4, 0, 0, 0, 2, 0],
  [0, 4, 0, 0, 0, 2, 1],
  [0, 4, 0, 0, 1, 0, 0],
  [0, 4, 0, 0, 1, 0, 1],
  [0, 4, 0, 0, 1, 1],
  [0, 4, 0, 0, 1, 2],
  [0, 4, 0, 0, 2],
  [0, 4, 0, 1, 0, 0, 0],
  [0, 4, 0, 1, 0, 0, 1],
  [0, 4, 0, 1, 0, 1],
  [0, 4, 0, 1, 0, 2],
  [0, 4, 0, 1, 1],
  [0, 4, 0, 1, 2],
  [0, 4, 0, 2],
  [0, 4, 0, 3],
  [0, 4, 1],
  [0, 4, 2],
  [0, 4, 3],
  [0, 4, 4],
  [0, 5, 0, 0, 0, 0, 0],
  [0, 5, 0, 0, 0, 0, 1],
  [0, 5, 0, 0, 0, 1],
  [0, 5, 0, 0, 0, 2],
  [0, 5, 0, 0, 1],
  [0, 5, 0, 0, 2],
  [0, 5, 0, 1],
  [0, 5, 0, 2],
  [0, 5, 0, 3],
  [0, 5, 1],
  [0, 5, 2],
  [0, 5, 3],
  [0, 5, 4],
  [0, 6],
  [0, 7],
  [1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 1],
  [1, 0, 0, 0, 0, 1, 0],
  [1, 0, 0, 0, 0, 1, 1],
  [1, 0, 0, 0, 0, 2, 0],
  [1, 0, 0, 0, 0, 2, 1],
  [1, 0, 0, 0, 1, 0, 0],
  [1, 0, 0, 0, 1, 0, 1],
  [1, 0, 0, 0, 1, 1, 0],
  [1, 0, 0, 0, 1, 1, 1],
  [1, 0, 0, 0, 1, 2],
  [1, 0, 0, 0, 2],
  [1, 0, 0, 1, 0, 0, 0],
  [1, 0, 0, 1, 0, 0, 1],
  [1, 0, 0, 1, 0, 1, 0],
  [1, 0, 0, 1, 0, 1, 1],
  [1, 0, 0, 1, 0, 2],
  [1, 0, 0, 1, 1, 0, 0],
  [1, 0, 0, 1, 1, 0, 1],
  [1, 0, 0, 1, 1, 1],
  [1, 0, 0, 1, 1, 2],
  [1, 0, 0, 1, 2],
  [1, 0, 0, 2],
  [1, 0, 0, 3, 0, 0, 0],
  [1, 0, 0, 3, 0, 0, 1],
  [1, 0, 0, 3, 0, 1],
  [1, 0, 0, 3, 0, 2],
  [1, 0, 0, 3, 1, 0, 0],
  [1, 0, 0, 3, 1, 0, 1],
  [1, 0, 0, 3, 1, 1],
  [1, 0, 0, 3, 1, 2],
  [1, 0, 0, 3, 2],
  [1, 0, 1, 0, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 1],
  [1, 0, 1, 0, 0, 1],
  [1, 0, 1, 0, 0, 2],
  [1, 0, 1, 0, 1, 0, 0],
  [1, 0, 1, 0, 1, 0, 1],
  [1, 0, 1, 0, 1, 1],
  [1, 0, 1, 0, 1, 2],
  [1, 0, 1, 0, 2],
  [1, 0, 1, 1, 0, 0, 0],
  [1, 0, 1, 1, 0, 0, 1],
  [1, 0, 1, 1, 0, 1],
  [1, 0, 1, 1, 0, 2],
  [1, 0, 1, 1, 1],
  [1, 0, 1, 1, 2],
  [1, 0, 1, 2],
  [1, 0, 1, 3],
  [1, 0, 2, 0, 0, 0, 0],
  [1, 0, 2, 0, 0, 0, 1],
  [1, 0, 2, 0, 0, 1],
  [1, 0, 2, 0, 0, 2],
  [1, 0, 2, 0, 1],
  [1, 0, 2, 0, 2],
  [1, 0, 2, 1],
  [1, 0, 2, 2],
  [1, 0, 2, 3],
  [1, 0, 3],
  [1, 0, 4],
  [1, 1, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 1],
  [1, 1, 0, 0, 0, 1, 0],
  [1, 1, 0, 0, 0, 1, 1],
  [1, 1, 0, 0, 0, 2, 0],
  [1, 1, 0, 0, 0, 2, 1],
  [1, 1, 0, 0, 1, 0, 0],
  [1, 1, 0, 0, 1, 0, 1],
  [1, 1, 0, 0, 1, 1],
  [1, 1, 0, 0, 1, 2],
  [1, 1, 0, 0, 2],
  [1, 1, 0, 1, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, 1],
  [1, 1, 0, 1, 0, 1],
  [1, 1, 0, 1, 0, 2],
  [1, 1, 0, 1, 1],
  [1, 1, 0, 1, 2],
  [1, 1, 0, 2],
  [1, 1, 0, 3],
  [1, 1, 1],
  [1, 1, 2],
  [1, 1, 3],
  [1, 1, 4],
  [1, 2, 0, 0, 0, 0, 0],
  [1, 2, 0, 0, 0, 0, 1],
  [1, 2, 0, 0, 0, 1, 0],
  [1, 2, 0, 0, 0, 1, 1],
  [1, 2, 0, 0, 0, 2, 0],
  [1, 2, 0, 0, 0, 2, 1],
  [1, 2, 0, 0, 1],
  [1, 2, 0, 0, 2],
  [1, 2, 0, 1],
  [1, 2, 0, 2],
  [1, 2, 0, 3],
  [1, 2, 1],
  [1, 2, 2],
  [1, 2, 3],
  [1, 2, 4],
  [1, 3, 0, 0, 0, 0, 0],
  [1, 3, 0, 0, 0, 0, 1],
  [1, 3, 0, 0, 0, 1, 0],
  [1, 3, 0, 0, 0, 1, 1],
  [1, 3, 0, 0, 0, 2, 0],
  [1, 3, 0, 0, 0, 2, 1],
  [1, 3, 0, 0, 1, 0, 0],
  [1, 3, 0, 0, 1, 0, 1],
  [1, 3, 0, 0, 1, 1],
  [1, 3, 0, 0, 1, 2],
  [1, 3, 0, 0, 2],
  [1, 3, 0, 1, 0, 0, 0],
  [1, 3, 0, 1, 0, 0, 1],
  [1, 3, 0, 1, 0, 1],
  [1, 3, 0, 1, 0, 2],
  [1, 3, 0, 1, 1],
  [1, 3, 0, 1, 2],
  [1, 3, 0, 2],
  [1, 3, 0, 3],
  [1, 3, 1],
  [1, 3, 2],
  [1, 3, 3],
  [1, 3, 4],
  [1, 4, 0, 0, 0, 0, 0],
  [1, 4, 0, 0, 0, 0, 1],
  [1, 4, 0, 0, 0, 1, 0],
  [1, 4, 0, 0, 0, 1, 1],
  [1, 4, 0, 0, 0, 2, 0],
  [1, 4, 0, 0, 0, 2, 1],
  [1, 4, 0, 0, 1],
  [1, 4, 0, 0, 2],
  [1, 4, 0, 1],
  [1, 4, 0, 2],
  [1, 4, 0, 3],
  [1, 4, 1],
  [1, 4, 2],
  [1, 4, 3],
  [1, 4, 4],
  [1, 5],
  [1, 6],
  [1, 7],
  [2, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 0, 0, 0, 1],
  [2, 0, 0, 0, 0, 1, 0],
  [2, 0, 0, 0, 0, 1, 1],
  [2, 0, 0, 0, 0, 2, 0],
  [2, 0, 0, 0, 0, 2, 1],
  [2, 0, 0, 0, 1, 0, 0],
  [2, 0, 0, 0, 1, 0, 1],
  [2, 0, 0, 0, 1, 1],
  [2, 0, 0, 0, 1, 2],
  [2, 0, 0, 0, 2],
  [2, 0, 0, 1, 0, 0, 0],
  [2, 0, 0, 1, 0, 0, 1],
  [2, 0, 0, 1, 0, 1],
  [2, 0, 0, 1, 0, 2],
  [2, 0, 0, 1, 1],
  [2, 0, 0, 1, 2],
  [2, 0, 0, 2],
  [2, 0, 0, 3],
  [2, 0, 1, 0, 0, 0, 0],
  [2, 0, 1, 0, 0, 0, 1],
  [2, 0, 1, 0, 0, 1],
  [2, 0, 1, 0, 0, 2],
  [2, 0, 1, 0, 1],
  [2, 0, 1, 0, 2],
  [2, 0, 1, 1],
  [2, 0, 1, 2],
  [2, 0, 1, 3],
  [2, 0, 2, 0, 0, 0, 0],
  [2, 0, 2, 0, 0, 0, 1],
  [2, 0, 2, 0, 0, 1],
  [2, 0, 2, 0, 0, 2],
  [2, 0, 2, 0, 1],
  [2, 0, 2, 0, 2],
  [2, 0, 2, 1],
  [2, 0, 2, 2],
  [2, 0, 2, 3],
  [2, 0, 3],
  [2, 0, 4],
  [2, 1, 0, 0, 0, 0, 0],
  [2, 1, 0, 0, 0, 0, 1],
  [2, 1, 0, 0, 0, 1],
  [2, 1, 0, 0, 0, 2],
  [2, 1, 0, 0, 1],
  [2, 1, 0, 0, 2],
  [2, 1, 0, 1],
  [2, 1, 0, 2],
  [2, 1, 0, 3],
  [2, 1, 1],
  [2, 1, 2],
  [2, 1, 3],
  [2, 1, 4],
  [2, 2, 0, 0, 0, 0, 0],
  [2, 2, 0, 0, 0, 0, 1],
  [2, 2, 0, 0, 0, 1],
  [2, 2, 0, 0, 0, 2],
  [2, 2, 0, 0, 1],
  [2, 2, 0, 0, 2],
  [2, 2, 0, 1],
  [2, 2, 0, 2],
  [2, 2, 0, 3],
  [2, 2, 1],
  [2, 2, 2],
  [2, 2, 3],
  [2, 2, 4],
  [2, 3],
  [2, 4, 0, 0, 0, 0, 0],
  [2, 4, 0, 0, 0, 0, 1],
  [2, 4, 0, 0, 0, 1],
  [2, 4, 0, 0, 0, 2],
  [2, 4, 0, 0, 1],
  [2, 4, 0, 0, 2],
  [2, 4, 0, 1],
  [2, 4, 0, 2],
  [2, 4, 0, 3],
  [2, 4, 1],
  [2, 4, 2],
  [2, 4, 3],
  [2, 4, 4],
  [2, 5],
  [2, 6],
  [2, 7],
  [3, 0, 0, 0, 0, 0, 0],
  [3, 0, 0, 0, 0, 0, 1],
  [3, 0, 0, 0, 0, 1],
  [3, 0, 0, 0, 0, 2],
  [3, 0, 0, 0, 1, 0, 0],
  [3, 0, 0, 0, 1, 0, 1],
  [3, 0, 0, 0, 1, 1],
  [3, 0, 0, 0, 1, 2],
  [3, 0, 0, 0, 2],
  [3, 0, 0, 1, 0, 0, 0],
  [3, 0, 0, 1, 0, 0, 1],
  [3, 0, 0, 1, 0, 1],
  [3, 0, 0, 1, 0, 2],
  [3, 0, 0, 1, 1],
  [3, 0, 0, 1, 2],
  [3, 0, 0, 2],
  [3, 0, 0, 3],
  [3, 0, 1, 0, 0, 0, 0],
  [3, 0, 1, 0, 0, 0, 1],
  [3, 0, 1, 0, 0, 1],
  [3, 0, 1, 0, 0, 2],
  [3, 0, 1, 0, 1],
  [3, 0, 1, 0, 2],
  [3, 0, 1, 1],
  [3, 0, 1, 2],
  [3, 0, 1, 3],
  [3, 0, 2],
  [3, 0, 3],
  [3, 0, 4],
  [3, 1],
  [3, 2],
  [3, 3],
  [3, 4],
  [3, 5],
  [3, 6],
  [3, 7],
  [4, 0, 0, 0, 0, 0, 0],
  [4, 0, 0, 0, 0, 0, 1],
  [4, 0, 0, 0, 0, 1],
  [4, 0, 0, 0, 0, 2],
  [4, 0, 0, 0, 1, 0, 0],
  [4, 0, 0, 0, 1, 0, 1],
  [4, 0, 0, 0, 1, 1],
  [4, 0, 0, 0, 1, 2],
  [4, 0, 0, 0, 2],
  [4, 0, 0, 1, 0, 0, 0],
  [4, 0, 0, 1, 0, 0, 1],
  [4, 0, 0, 1, 0, 1],
  [4, 0, 0, 1, 0, 2],
  [4, 0, 0, 1, 1],
  [4, 0, 0, 1, 2],
  [4, 0, 0, 2],
  [4, 0, 0, 3],
  [4, 0, 1, 0, 0, 0, 0],
  [4, 0, 1, 0, 0, 0, 1],
  [4, 0, 1, 0, 0, 1],
  [4, 0, 1, 0, 0, 2],
  [4, 0, 1, 0, 1],
  [4, 0, 1, 0, 2],
  [4, 0, 1, 1],
  [4, 0, 1, 2],
  [4, 0, 1, 3],
  [4, 0, 2, 0, 0, 0, 0],
  [4, 0, 2, 0, 0, 0, 1],
  [4, 0, 2, 0, 0, 1],
  [4, 0, 2, 0, 0, 2],
  [4, 0, 2, 0, 1],
  [4, 0, 2, 0, 2],
  [4, 0, 2, 1],
  [4, 0, 2, 2],
  [4, 0, 2, 3],
  [4, 0, 3],
  [4, 0, 4],
  [4, 1],
  [4, 2],
  [4, 3],
  [4, 4],
  [4, 5],
  [4, 6],
  [4, 7],
  [5, 0, 0, 0, 0, 0, 0],
  [5, 0, 0, 0, 0, 0, 1],
  [5, 0, 0, 0, 0, 1],
  [5, 0, 0, 0, 0, 2],
  [5, 0, 0, 0, 1],
  [5, 0, 0, 0, 2],
  [5, 0, 0, 1],
  [5, 0, 0, 2],
  [5, 0, 0, 3],
  [5, 0, 1],
  [5, 0, 2],
  [5, 0, 3],
  [5, 0, 4],
  [5, 1],
  [5, 2],
  [5, 3],
  [5, 4],
  [5, 5],
  [5, 6],
  [5, 7],
  [6],
  [7],
  [8],
  [9],
  [10, 0, 0, 0, 0, 0, 0],
  [10, 0, 0, 0, 0, 0, 1],
  [10, 0, 0, 0, 0, 1],
  [10, 0, 0, 0, 0, 2],
  [10, 0, 0, 0, 1],
  [10, 0, 0, 0, 2],
  [10, 0, 0, 1],
  [10, 0, 0, 2],
  [10, 0, 0, 3],
  [10, 0, 1],
  [10, 0, 2],
  [10, 0, 3],
  [10, 0, 4],
  [10, 1],
  [10, 2],
  [10, 3],
  [10, 4],
  [10, 5],
  [10, 6],
  [10, 7],
  [11],
  [12],
  [13],
  [14],
  [15],
  [16],
  [17]
  ]

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19
end

-- Data.ResidueP19.Cover00
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover00

set_option maxRecDepth 50000 in
theorem checked0 :
    checkPrefixCover terminalPrefixes [0, 0] [4, 3, 2, 2, 1] = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover00
end

-- Data.ResidueP19.Cover01
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover01

set_option maxRecDepth 50000 in
theorem checked1 :
    checkPrefixCover terminalPrefixes [0, 1] [4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked2 :
    checkPrefixCover terminalPrefixes [0, 2] [4, 3, 2, 2, 1] = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover01
end

-- Data.ResidueP19.Cover02
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover02

set_option maxRecDepth 50000 in
theorem checked3 :
    checkPrefixCover terminalPrefixes [0, 3] [4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked4 :
    checkPrefixCover terminalPrefixes [0, 4] [4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked5 :
    checkPrefixCover terminalPrefixes [0, 5] [4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked6 :
    checkPrefixCover terminalPrefixes [0, 6] [4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked7 :
    checkPrefixCover terminalPrefixes [0, 7] [4, 3, 2, 2, 1] = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover02
end

-- Data.ResidueP19.Cover03
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover03

set_option maxRecDepth 50000 in
theorem checked8 :
    checkPrefixCover terminalPrefixes [1, 0] [4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked9 :
    checkPrefixCover terminalPrefixes [1, 1] [4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked10 :
    checkPrefixCover terminalPrefixes [1, 2] [4, 3, 2, 2, 1] = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover03
end

-- Data.ResidueP19.Cover04
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover04

set_option maxRecDepth 50000 in
theorem checked11 :
    checkPrefixCover terminalPrefixes [1, 3] [4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked12 :
    checkPrefixCover terminalPrefixes [1, 4] [4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked13 :
    checkPrefixCover terminalPrefixes [1, 5] [4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked14 :
    checkPrefixCover terminalPrefixes [1, 6] [4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked15 :
    checkPrefixCover terminalPrefixes [1, 7] [4, 3, 2, 2, 1] = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover04
end

-- Data.ResidueP19.Cover05
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover05

set_option maxRecDepth 50000 in
theorem checked16 :
    checkPrefixCover terminalPrefixes [2] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover05
end

-- Data.ResidueP19.Cover06
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover06

set_option maxRecDepth 50000 in
theorem checked17 :
    checkPrefixCover terminalPrefixes [3] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked18 :
    checkPrefixCover terminalPrefixes [4] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover06
end

-- Data.ResidueP19.Cover07
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover07

set_option maxRecDepth 50000 in
theorem checked19 :
    checkPrefixCover terminalPrefixes [5] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked20 :
    checkPrefixCover terminalPrefixes [6] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked21 :
    checkPrefixCover terminalPrefixes [7] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked22 :
    checkPrefixCover terminalPrefixes [8] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked23 :
    checkPrefixCover terminalPrefixes [9] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked24 :
    checkPrefixCover terminalPrefixes [10] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked25 :
    checkPrefixCover terminalPrefixes [11] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked26 :
    checkPrefixCover terminalPrefixes [12] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked27 :
    checkPrefixCover terminalPrefixes [13] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked28 :
    checkPrefixCover terminalPrefixes [14] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked29 :
    checkPrefixCover terminalPrefixes [15] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked30 :
    checkPrefixCover terminalPrefixes [16] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked31 :
    checkPrefixCover terminalPrefixes [17] [7, 4, 3, 2, 2, 1] = true := by
  decide +kernel

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19.Cover07
end

-- Data.ResidueP19.Cover
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19

def certificates : List ResidueTerminal :=
  Block00.certificates ++ Block01.certificates ++ Block02.certificates ++ Block03.certificates ++
  Block04.certificates ++ Block05.certificates ++ Block06.certificates ++ Block07.certificates ++
  Block08.certificates ++ Block09.certificates ++ Block10.certificates

set_option maxRecDepth 50000 in
private theorem prefixes_eq :
    certificates.map ResidueTerminal.exponents = terminalPrefixes := by rfl

set_option maxRecDepth 50000 in
private theorem children0_checked :
    checkPrefixCover terminalPrefixes [0] [7, 4, 3, 2, 2, 1] = true := by
  apply checkPrefixCover_of_children
  apply List.all_eq_true.mpr
  intro e he
  have he' : e < 8 := List.mem_range.mp he
  interval_cases e
  · exact Cover00.checked0
  · exact Cover01.checked1
  · exact Cover01.checked2
  · exact Cover02.checked3
  · exact Cover02.checked4
  · exact Cover02.checked5
  · exact Cover02.checked6
  · exact Cover02.checked7

set_option maxRecDepth 50000 in
private theorem children1_checked :
    checkPrefixCover terminalPrefixes [1] [7, 4, 3, 2, 2, 1] = true := by
  apply checkPrefixCover_of_children
  apply List.all_eq_true.mpr
  intro e he
  have he' : e < 8 := List.mem_range.mp he
  interval_cases e
  · exact Cover03.checked8
  · exact Cover03.checked9
  · exact Cover03.checked10
  · exact Cover04.checked11
  · exact Cover04.checked12
  · exact Cover04.checked13
  · exact Cover04.checked14
  · exact Cover04.checked15

set_option maxRecDepth 50000 in
theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 19) =
      true := by
  rw [prefixes_eq]
  change checkPrefixCover terminalPrefixes [] [17, 7, 4, 3, 2, 2, 1] = true
  apply checkPrefixCover_of_children
  apply List.all_eq_true.mpr
  intro e he
  have he' : e < 18 := List.mem_range.mp he
  interval_cases e
  · exact children0_checked
  · exact children1_checked
  · exact Cover05.checked16
  · exact Cover06.checked17
  · exact Cover06.checked18
  · exact Cover07.checked19
  · exact Cover07.checked20
  · exact Cover07.checked21
  · exact Cover07.checked22
  · exact Cover07.checked23
  · exact Cover07.checked24
  · exact Cover07.checked25
  · exact Cover07.checked26
  · exact Cover07.checked27
  · exact Cover07.checked28
  · exact Cover07.checked29
  · exact Cover07.checked30
  · exact Cover07.checked31

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19
end

-- Data.ResidueP19
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP19

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 19 2 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append,
    Block00.chunk_checked, Block01.chunk_checked, Block02.chunk_checked, Block03.chunk_checked,
    Block04.chunk_checked, Block05.chunk_checked, Block06.chunk_checked, Block07.chunk_checked,
    Block08.chunk_checked, Block09.chunk_checked, Block10.chunk_checked, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 19 2 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 19,
      hHat (residueBoxValue 19 v / 19) ≤ ((residueBoxValue 19 v / 19).divisors.card : ℚ) →
      hHat (residueBoxValue 19 v) < ((residueBoxValue 19 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP19
end

-- Data.ResidueP23
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP23

def initialVector (r : ℕ) : ℕ :=
  if r < 23 then
    if r < 11 then
      if r < 5 then
        if r < 2 then
          if r < 1 then 0 else 96700754868
        else
          if r < 3 then
            47407700313
          else
            if r < 4 then 31079095378 else 23021012787
      else
        if r < 8 then
          if r < 6 then
            18297342247
          else
            if r < 7 then 15265937141 else 13226886723
        else
          if r < 9 then
            11834919777
          else
            if r < 10 then 10903995674 else 10329780181
    else
      if r < 17 then
        if r < 14 then
          if r < 12 then
            10055331117
          else
            if r < 13 then 10055331117 else 10329780181
        else
          if r < 15 then
            10903995674
          else
            if r < 16 then 11834919777 else 13226886723
      else
        if r < 20 then
          if r < 18 then
            15265937141
          else
            if r < 19 then 18297342247 else 23021012787
        else
          if r < 21 then
            31079095378
          else
            if r < 22 then 47407700313 else 96700754868
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 151245996625⟩,
    ⟨[0, 0, 0, 0, 0, 1, 1], .initialSegment, 151245996625⟩,
    ⟨[0, 0, 0, 0, 0, 2, 0, 0], .kernel, 118865454826⟩,
    ⟨[0, 0, 0, 0, 0, 2, 0, 1], .initialSegment, 197591029144⟩,
    ⟨[0, 0, 0, 0, 0, 2, 1], .initialSegment, 197591029144⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 1, 0, 1, 0], .kernel, 153101118504⟩,
    ⟨[0, 0, 0, 0, 1, 0, 1, 1], .kernel, 330285917589⟩,
    ⟨[0, 0, 0, 0, 1, 1, 0, 0], .kernel, 135383208413⟩,
    ⟨[0, 0, 0, 0, 1, 1, 0, 1], .initialSegment, 252156954032⟩,
    ⟨[0, 0, 0, 0, 1, 1, 1], .initialSegment, 252156954032⟩,
    ⟨[0, 0, 0, 0, 1, 2], .initialSegment, 214584370097⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 0], .kernel, 122022023126⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 2, 0, 1, 0], .kernel, 178696835826⟩,
    ⟨[0, 0, 0, 0, 2, 0, 1, 1], .initialSegment, 504363778349⟩,
    ⟨[0, 0, 0, 0, 2, 1], .initialSegment, 223804280668⟩,
    ⟨[0, 0, 0, 0, 2, 2], .initialSegment, 266232505312⟩,
    ⟨[0, 0, 0, 1, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 151245996625⟩,
    ⟨[0, 0, 0, 1, 0, 0, 1], .initialSegment, 151245996625⟩,
    ⟨[0, 0, 0, 1, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 1, 0, 1, 0, 1], .initialSegment, 296563481602⟩,
    ⟨[0, 0, 0, 1, 0, 1, 1], .initialSegment, 296563481602⟩,
    ⟨[0, 0, 0, 1, 0, 2, 0, 0], .kernel, 239122876598⟩,
    ⟨[0, 0, 0, 1, 0, 2, 0, 1], .initialSegment, 369222137067⟩,
    ⟨[0, 0, 0, 1, 0, 2, 1], .initialSegment, 369222137067⟩,
    ⟨[0, 0, 0, 1, 1, 0, 0, 0], .kernel, 131817892485⟩,
    ⟨[0, 0, 0, 1, 1, 0, 0, 1], .initialSegment, 252156954032⟩,
    ⟨[0, 0, 0, 1, 1, 0, 1], .initialSegment, 252156954032⟩,
    ⟨[0, 0, 0, 1, 1, 1, 0, 0], .kernel, 267201100898⟩,
    ⟨[0, 0, 0, 1, 1, 1, 0, 1], .initialSegment, 483604897538⟩,
    ⟨[0, 0, 0, 1, 1, 1, 1], .initialSegment, 483604897538⟩,
    ⟨[0, 0, 0, 1, 1, 2], .initialSegment, 424232583234⟩,
    ⟨[0, 0, 0, 1, 2], .initialSegment, 223804280668⟩,
    ⟨[0, 0, 0, 2, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 2, 0, 0, 0, 1], .initialSegment, 197591029144⟩,
    ⟨[0, 0, 0, 2, 0, 0, 1], .initialSegment, 197591029144⟩,
    ⟨[0, 0, 0, 2, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 2, 0, 1, 0, 1], .initialSegment, 369222137067⟩,
    ⟨[0, 0, 0, 2, 0, 1, 1], .initialSegment, 369222137067⟩,
    ⟨[0, 0, 0, 2, 0, 2], .initialSegment, 380129613567⟩,
    ⟨[0, 0, 0, 2, 1], .initialSegment, 214584370097⟩,
    ⟨[0, 0, 0, 2, 2], .initialSegment, 266232505312⟩,
    ⟨[0, 0, 0, 3, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 3, 0, 0, 0, 1], .initialSegment, 255054060574⟩,
    ⟨[0, 0, 0, 3, 0, 0, 1], .initialSegment, 255054060574⟩,
    ⟨[0, 0, 0, 3, 0, 1], .initialSegment, 339750954432⟩,
    ⟨[0, 0, 0, 3, 0, 2], .initialSegment, 471843295981⟩,
    ⟨[0, 0, 0, 3, 1], .initialSegment, 317335223225⟩,
    ⟨[0, 0, 0, 3, 2], .initialSegment, 413933869140⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 169098205280⟩,
    ⟨[0, 0, 1, 0, 0, 0, 1], .initialSegment, 169098205280⟩,
    ⟨[0, 0, 1, 0, 0, 1], .initialSegment, 165342231036⟩,
    ⟨[0, 0, 1, 0, 0, 2], .initialSegment, 208256246191⟩,
    ⟨[0, 0, 1, 0, 1], .initialSegment, 173309793102⟩,
    ⟨[0, 0, 1, 0, 2], .initialSegment, 226835685774⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 23 2 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[0, 0, 1, 1], .initialSegment, 165342231036⟩,
    ⟨[0, 0, 1, 2], .initialSegment, 208256246191⟩,
    ⟨[0, 0, 1, 3], .initialSegment, 255902725131⟩,
    ⟨[0, 0, 2, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 2, 0, 0, 0, 0, 1], .initialSegment, 228340825370⟩,
    ⟨[0, 0, 2, 0, 0, 0, 1], .initialSegment, 228340825370⟩,
    ⟨[0, 0, 2, 0, 0, 1], .initialSegment, 226835685774⟩,
    ⟨[0, 0, 2, 0, 0, 2], .initialSegment, 267163429415⟩,
    ⟨[0, 0, 2, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 2, 0, 1, 0, 0, 1], .initialSegment, 426759400310⟩,
    ⟨[0, 0, 2, 0, 1, 0, 1], .initialSegment, 426759400310⟩,
    ⟨[0, 0, 2, 0, 1, 1], .initialSegment, 420530590174⟩,
    ⟨[0, 0, 2, 0, 1, 2], .initialSegment, 526793361757⟩,
    ⟨[0, 0, 2, 0, 2], .initialSegment, 360824372368⟩,
    ⟨[0, 0, 2, 1], .initialSegment, 226835685774⟩,
    ⟨[0, 0, 2, 2], .initialSegment, 267163429415⟩,
    ⟨[0, 0, 2, 3], .initialSegment, 384823511074⟩,
    ⟨[0, 0, 3], .initialSegment, 173309793102⟩,
    ⟨[0, 0, 4], .initialSegment, 195756590396⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 171209312099⟩,
    ⟨[0, 1, 0, 0, 0, 0, 1], .initialSegment, 171209312099⟩,
    ⟨[0, 1, 0, 0, 0, 1, 0, 0], .kernel, 151336517150⟩,
    ⟨[0, 1, 0, 0, 0, 1, 0, 1], .initialSegment, 255054060574⟩,
    ⟨[0, 1, 0, 0, 0, 1, 1], .initialSegment, 255054060574⟩,
    ⟨[0, 1, 0, 0, 0, 2], .initialSegment, 259872191795⟩,
    ⟨[0, 1, 0, 0, 1, 0, 0, 0], .kernel, 148164961544⟩,
    ⟨[0, 1, 0, 0, 1, 0, 0, 1], .initialSegment, 332065506249⟩,
    ⟨[0, 1, 0, 0, 1, 0, 1], .initialSegment, 332065506249⟩,
    ⟨[0, 1, 0, 0, 1, 1], .initialSegment, 317335223225⟩,
    ⟨[0, 1, 0, 0, 1, 2], .initialSegment, 425163507337⟩,
    ⟨[0, 1, 0, 0, 2], .initialSegment, 223529831604⟩,
    ⟨[0, 1, 0, 1, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 1, 0, 0, 0, 1], .initialSegment, 255054060574⟩,
    ⟨[0, 1, 0, 1, 0, 0, 1], .initialSegment, 255054060574⟩,
    ⟨[0, 1, 0, 1, 0, 1], .initialSegment, 339750954432⟩,
    ⟨[0, 1, 0, 1, 0, 2], .initialSegment, 471843295981⟩,
    ⟨[0, 1, 0, 1, 1], .initialSegment, 317335223225⟩,
    ⟨[0, 1, 0, 1, 2], .initialSegment, 413933869140⟩,
    ⟨[0, 1, 0, 2], .initialSegment, 259872191795⟩,
    ⟨[0, 1, 0, 3], .initialSegment, 320506778831⟩,
    ⟨[0, 1, 1], .initialSegment, 161704858707⟩,
    ⟨[0, 1, 2], .initialSegment, 220585749724⟩,
    ⟨[0, 1, 3], .initialSegment, 254510758185⟩,
    ⟨[0, 1, 4], .initialSegment, 278067425089⟩,
    ⟨[0, 2, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 2, 0, 0, 0, 0, 0, 1], .initialSegment, 220585749724⟩,
    ⟨[0, 2, 0, 0, 0, 0, 1], .initialSegment, 220585749724⟩,
    ⟨[0, 2, 0, 0, 0, 1], .initialSegment, 214584370097⟩,
    ⟨[0, 2, 0, 0, 0, 2], .initialSegment, 349262983160⟩,
    ⟨[0, 2, 0, 0, 1], .initialSegment, 219654825621⟩,
    ⟨[0, 2, 0, 0, 2], .initialSegment, 263991873809⟩,
    ⟨[0, 2, 0, 1], .initialSegment, 214584370097⟩,
    ⟨[0, 2, 0, 2], .initialSegment, 349262983160⟩,
    ⟨[0, 2, 0, 3], .initialSegment, 425163507337⟩,
    ⟨[0, 2, 1, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 2, 1, 0, 0, 0, 0, 1], .initialSegment, 412422870455⟩,
    ⟨[0, 2, 1, 0, 0, 0, 1], .initialSegment, 412422870455⟩,
    ⟨[0, 2, 1, 0, 0, 1], .initialSegment, 379887354114⟩,
    ⟨[0, 2, 1, 0, 0, 2], .initialSegment, 579648258872⟩,
    ⟨[0, 2, 1, 0, 1], .initialSegment, 417452209730⟩,
    ⟨[0, 2, 1, 0, 2], .initialSegment, 526793361757⟩,
    ⟨[0, 2, 1, 1], .initialSegment, 379887354114⟩,
    ⟨[0, 2, 1, 2], .initialSegment, 579648258872⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 23 2 4294967296 initialVector) = true := by
  decide +kernel

private def block2 : List ResidueTerminal :=
  [
    ⟨[0, 2, 1, 3], .initialSegment, 731583605790⟩,
    ⟨[0, 2, 2], .initialSegment, 346487842513⟩,
    ⟨[0, 2, 3], .initialSegment, 417452209730⟩,
    ⟨[0, 2, 4], .initialSegment, 461432549308⟩,
    ⟨[0, 3], .initialSegment, 161704858707⟩,
    ⟨[0, 4], .initialSegment, 189506654346⟩,
    ⟨[0, 5], .initialSegment, 220585749724⟩,
    ⟨[0, 6], .initialSegment, 233812636447⟩,
    ⟨[0, 7], .initialSegment, 254510758185⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1, 0], .kernel, 169429723439⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1, 1], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 252156954032⟩,
    ⟨[1, 0, 0, 0, 0, 1, 1], .initialSegment, 252156954032⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 214584370097⟩,
    ⟨[1, 0, 0, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 1, 0, 0, 1], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 1, 0, 1, 0], .kernel, 322530841943⟩,
    ⟨[1, 0, 0, 0, 1, 0, 1, 1], .initialSegment, 678680028773⟩,
    ⟨[1, 0, 0, 0, 1, 1], .initialSegment, 320900539153⟩,
    ⟨[1, 0, 0, 0, 1, 2], .initialSegment, 387811138141⟩,
    ⟨[1, 0, 0, 0, 2, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 2, 0, 0, 1], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 2, 0, 1, 0], .kernel, 389260985760⟩,
    ⟨[1, 0, 0, 0, 2, 0, 1, 1], .initialSegment, 951355347458⟩,
    ⟨[1, 0, 0, 0, 2, 1], .initialSegment, 437674284772⟩,
    ⟨[1, 0, 0, 0, 2, 2], .initialSegment, 521722906233⟩,
    ⟨[1, 0, 0, 1, 0, 0, 0, 0], .kernel, 168239337578⟩,
    ⟨[1, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 252156954032⟩,
    ⟨[1, 0, 0, 1, 0, 0, 1], .initialSegment, 252156954032⟩,
    ⟨[1, 0, 0, 1, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 1, 0, 1, 0, 1], .initialSegment, 483604897538⟩,
    ⟨[1, 0, 0, 1, 0, 1, 1], .initialSegment, 483604897538⟩,
    ⟨[1, 0, 0, 1, 0, 2], .initialSegment, 424232583234⟩,
    ⟨[1, 0, 0, 1, 1], .initialSegment, 320900539153⟩,
    ⟨[1, 0, 0, 1, 2], .initialSegment, 437674284772⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 214584370097⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 317335223225⟩,
    ⟨[1, 0, 1], .initialSegment, 173309793102⟩,
    ⟨[1, 0, 2, 0, 0, 0, 0, 0], .kernel, 243164290709⟩,
    ⟨[1, 0, 2, 0, 0, 0, 0, 1], .initialSegment, 426759400310⟩,
    ⟨[1, 0, 2, 0, 0, 0, 1], .initialSegment, 426759400310⟩,
    ⟨[1, 0, 2, 0, 0, 1], .initialSegment, 420530590174⟩,
    ⟨[1, 0, 2, 0, 0, 2], .initialSegment, 526793361757⟩,
    ⟨[1, 0, 2, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 2, 0, 1, 0, 0, 1], .initialSegment, 826131927659⟩,
    ⟨[1, 0, 2, 0, 1, 0, 1], .initialSegment, 826131927659⟩,
    ⟨[1, 0, 2, 0, 1, 1], .initialSegment, 786304721525⟩,
    ⟨[1, 0, 2, 0, 1, 2], .initialSegment, 1031632035150⟩,
    ⟨[1, 0, 2, 0, 2], .initialSegment, 679438406436⟩,
    ⟨[1, 0, 2, 1], .initialSegment, 420530590174⟩,
    ⟨[1, 0, 2, 2], .initialSegment, 526793361757⟩,
    ⟨[1, 0, 2, 3], .initialSegment, 720353967593⟩,
    ⟨[1, 0, 3], .initialSegment, 308693001515⟩,
    ⟨[1, 0, 4], .initialSegment, 379121714615⟩,
    ⟨[1, 1, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 332065506249⟩,
    ⟨[1, 1, 0, 0, 0, 0, 1], .initialSegment, 332065506249⟩,
    ⟨[1, 1, 0, 0, 0, 1], .initialSegment, 317335223225⟩,
    ⟨[1, 1, 0, 0, 0, 2], .initialSegment, 425163507337⟩,
    ⟨[1, 1, 0, 0, 1], .initialSegment, 338618449244⟩,
    ⟨[1, 1, 0, 0, 2], .initialSegment, 434368430602⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked2 :
    block2.all (checkResidueTerminal 23 2 4294967296 initialVector) = true := by
  decide +kernel

private def block3 : List ResidueTerminal :=
  [
    ⟨[1, 1, 0, 1], .initialSegment, 317335223225⟩,
    ⟨[1, 1, 0, 2], .initialSegment, 425163507337⟩,
    ⟨[1, 1, 0, 3], .initialSegment, 573328468881⟩,
    ⟨[1, 1, 1], .initialSegment, 254510758185⟩,
    ⟨[1, 1, 2], .initialSegment, 402675719729⟩,
    ⟨[1, 1, 3], .initialSegment, 497235315226⟩,
    ⟨[1, 1, 4], .initialSegment, 552114630015⟩,
    ⟨[1, 2], .initialSegment, 219654825621⟩,
    ⟨[1, 3], .initialSegment, 254510758185⟩,
    ⟨[1, 4], .initialSegment, 361266844170⟩,
    ⟨[1, 5], .initialSegment, 402675719729⟩,
    ⟨[1, 6], .initialSegment, 427737526229⟩,
    ⟨[1, 7], .initialSegment, 497235315226⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 1], .kernel, 215212287255⟩,
    ⟨[2, 0, 0, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[2, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 504363778349⟩,
    ⟨[2, 0, 0, 0, 0, 1], .initialSegment, 223804280668⟩,
    ⟨[2, 0, 0, 0, 0, 2], .initialSegment, 266232505312⟩,
    ⟨[2, 0, 0, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[2, 0, 0, 0, 1, 0, 0, 1], .kernel, 451639706430⟩,
    ⟨[2, 0, 0, 0, 1, 0, 1, 0], .kernel, 499715641028⟩,
    ⟨[2, 0, 0, 0, 1, 0, 1, 1], .initialSegment, 951355347458⟩,
    ⟨[2, 0, 0, 0, 1, 1], .initialSegment, 437674284772⟩,
    ⟨[2, 0, 0, 0, 1, 2], .initialSegment, 521722906233⟩,
    ⟨[2, 0, 0, 0, 2, 0, 0, 0], .direct, 0⟩,
    ⟨[2, 0, 0, 0, 2, 0, 0, 1], .initialSegment, 740791197524⟩,
    ⟨[2, 0, 0, 0, 2, 0, 1], .initialSegment, 740791197524⟩,
    ⟨[2, 0, 0, 0, 2, 1], .initialSegment, 599227426000⟩,
    ⟨[2, 0, 0, 0, 2, 2], .initialSegment, 771727653744⟩,
    ⟨[2, 0, 0, 1], .initialSegment, 223804280668⟩,
    ⟨[2, 0, 0, 2], .initialSegment, 266232505312⟩,
    ⟨[2, 0, 0, 3], .initialSegment, 413933869140⟩,
    ⟨[2, 0, 1], .initialSegment, 226835685774⟩,
    ⟨[2, 0, 2], .initialSegment, 360824372368⟩,
    ⟨[2, 0, 3], .initialSegment, 420530590174⟩,
    ⟨[2, 0, 4], .initialSegment, 525274620138⟩,
    ⟨[2, 1], .initialSegment, 223529831604⟩,
    ⟨[2, 2], .initialSegment, 263991873809⟩,
    ⟨[2, 3], .initialSegment, 384823511074⟩,
    ⟨[2, 4], .initialSegment, 467087143951⟩,
    ⟨[2, 5], .initialSegment, 523487507587⟩,
    ⟨[2, 6], .initialSegment, 566190181295⟩,
    ⟨[2, 7], .initialSegment, 720353967593⟩,
    ⟨[3, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[3, 0, 0, 0, 0, 0, 0, 1], .kernel, 237951202706⟩,
    ⟨[3, 0, 0, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[3, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 602961236274⟩,
    ⟨[3, 0, 0, 0, 0, 1], .initialSegment, 252156954032⟩,
    ⟨[3, 0, 0, 0, 0, 2], .initialSegment, 384823511074⟩,
    ⟨[3, 0, 0, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[3, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 678680028773⟩,
    ⟨[3, 0, 0, 0, 1, 0, 1], .initialSegment, 678680028773⟩,
    ⟨[3, 0, 0, 0, 1, 1], .initialSegment, 497851485594⟩,
    ⟨[3, 0, 0, 0, 1, 2], .initialSegment, 720353967593⟩,
    ⟨[3, 0, 0, 0, 2, 0, 0, 0], .direct, 0⟩,
    ⟨[3, 0, 0, 0, 2, 0, 0, 1], .initialSegment, 951355347458⟩,
    ⟨[3, 0, 0, 0, 2, 0, 1], .initialSegment, 951355347458⟩,
    ⟨[3, 0, 0, 0, 2, 1], .initialSegment, 746443123698⟩,
    ⟨[3, 0, 0, 0, 2, 2], .initialSegment, 1031497736586⟩,
    ⟨[3, 0, 0, 1], .initialSegment, 252156954032⟩,
    ⟨[3, 0, 0, 2], .initialSegment, 384823511074⟩,
    ⟨[3, 0, 0, 3], .initialSegment, 488631575023⟩,
    ⟨[3, 0, 1], .initialSegment, 253936542692⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked3 :
    block3.all (checkResidueTerminal 23 2 4294967296 initialVector) = true := by
  decide +kernel

private def block4 : List ResidueTerminal :=
  [
    ⟨[3, 0, 2], .initialSegment, 426759400310⟩,
    ⟨[3, 0, 3], .initialSegment, 501731555257⟩,
    ⟨[3, 0, 4], .initialSegment, 648947128574⟩,
    ⟨[3, 1], .initialSegment, 332065506249⟩,
    ⟨[3, 2], .initialSegment, 402675719729⟩,
    ⟨[3, 3], .initialSegment, 477629410552⟩,
    ⟨[3, 4], .initialSegment, 638847333775⟩,
    ⟨[3, 5], .initialSegment, 726221048656⟩,
    ⟨[3, 6], .initialSegment, 796831262136⟩,
    ⟨[3, 7], .initialSegment, 937512356582⟩,
    ⟨[4], .initialSegment, 200508818817⟩,
    ⟨[5], .initialSegment, 223529831604⟩,
    ⟨[6], .initialSegment, 235364751381⟩,
    ⟨[7], .initialSegment, 252156954032⟩,
    ⟨[8], .initialSegment, 263991873809⟩,
    ⟨[9], .initialSegment, 278067425089⟩,
    ⟨[10], .initialSegment, 288122756206⟩,
    ⟨[11], .initialSegment, 384823511074⟩,
    ⟨[12], .initialSegment, 432231211387⟩,
    ⟨[13], .initialSegment, 455252224174⟩,
    ⟨[14], .initialSegment, 467087143951⟩,
    ⟨[15], .initialSegment, 488631575023⟩,
    ⟨[16], .initialSegment, 511652587810⟩,
    ⟨[17], .initialSegment, 523487507587⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked4 :
    block4.all (checkResidueTerminal 23 2 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1 ++ block2 ++ block3 ++ block4

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 23 2 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, checked2, checked3, checked4,
    Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 23 2 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 23) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
theorem chunk_checked :
    checkResidueTree 23 2 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 23,
      hHat (residueBoxValue 23 v / 23) ≤ ((residueBoxValue 23 v / 23).divisors.card : ℚ) →
      hHat (residueBoxValue 23 v) < ((residueBoxValue 23 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP23
end

-- Data.ResidueP29
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP29

def initialVector (r : ℕ) : ℕ :=
  if r < 29 then
    if r < 14 then
      if r < 7 then
        if r < 3 then
          if r < 1 then
            0
          else
            if r < 2 then 122454469255 else 60247289093
        else
          if r < 5 then
            if r < 4 then 39580589023 else 29316694829
          else
            if r < 6 then 23229091534 else 19243457713
      else
        if r < 10 then
          if r < 8 then
            16472153014
          else
            if r < 9 then 14472906673 else 13001797428
        else
          if r < 12 then
            if r < 11 then 11914549438 else 11121800798
          else
            if r < 13 then 10566911869 else 10214247741
    else
      if r < 21 then
        if r < 17 then
          if r < 15 then
            10042799364
          else
            if r < 16 then 10042799364 else 10214247741
        else
          if r < 19 then
            if r < 18 then 10566911869 else 11121800798
          else
            if r < 20 then 11914549438 else 13001797428
      else
        if r < 25 then
          if r < 23 then
            if r < 22 then 14472906673 else 16472153014
          else
            if r < 24 then 19243457713 else 23229091534
        else
          if r < 27 then
            if r < 26 then 29316694829 else 39580589023
          else
            if r < 28 then 60247289093 else 122454469255
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 213859765499⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 216497761751⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 189074123161⟩,
    ⟨[0, 0, 0, 0, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 184016419225⟩,
    ⟨[0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 235284144799⟩,
    ⟨[0, 0, 0, 0, 0, 1, 1], .initialSegment, 160496085225⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 155897808530⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 196385950610⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 202473553905⟩,
    ⟨[0, 0, 0, 0, 1, 0, 1], .initialSegment, 160496085225⟩,
    ⟨[0, 0, 0, 0, 1, 1], .initialSegment, 204037806887⟩,
    ⟨[0, 0, 0, 0, 1, 2], .initialSegment, 266847487444⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 156805361587⟩,
    ⟨[0, 0, 0, 1, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 194243713331⟩,
    ⟨[0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 201918664976⟩,
    ⟨[0, 0, 0, 1, 0, 0, 1], .initialSegment, 189074123161⟩,
    ⟨[0, 0, 0, 1, 0, 1], .initialSegment, 181245114526⟩,
    ⟨[0, 0, 0, 1, 0, 2], .initialSegment, 223717663773⟩,
    ⟨[0, 0, 0, 1, 1], .initialSegment, 213646818035⟩,
    ⟨[0, 0, 0, 1, 2], .initialSegment, 248297209027⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 168243317098⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 181245114526⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 213859765499⟩,
    ⟨[0, 0, 1, 0, 0, 0, 1], .initialSegment, 216497761751⟩,
    ⟨[0, 0, 1, 0, 0, 1], .initialSegment, 184016419225⟩,
    ⟨[0, 0, 1, 0, 0, 2], .initialSegment, 310597532926⟩,
    ⟨[0, 0, 1, 0, 1], .initialSegment, 196385950610⟩,
    ⟨[0, 0, 1, 0, 2], .initialSegment, 312976195228⟩,
    ⟨[0, 0, 1, 1], .initialSegment, 194243713331⟩,
    ⟨[0, 0, 1, 2], .initialSegment, 223717663773⟩,
    ⟨[0, 0, 1, 3], .initialSegment, 356386380769⟩,
    ⟨[0, 0, 2], .initialSegment, 175000255618⟩,
    ⟨[0, 0, 3], .initialSegment, 194243713331⟩,
    ⟨[0, 0, 4], .initialSegment, 210715866345⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 213859765499⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 406260082288⟩,
    ⟨[0, 1, 0, 0, 0, 0, 1], .initialSegment, 189074123161⟩,
    ⟨[0, 1, 0, 0, 0, 1], .initialSegment, 235284144799⟩,
    ⟨[0, 1, 0, 0, 0, 2], .initialSegment, 266442151950⟩,
    ⟨[0, 1, 0, 0, 1], .initialSegment, 202473553905⟩,
    ⟨[0, 1, 0, 0, 2], .initialSegment, 244804825186⟩,
    ⟨[0, 1, 0, 1], .initialSegment, 201918664976⟩,
    ⟨[0, 1, 0, 2], .initialSegment, 266229204486⟩,
    ⟨[0, 1, 0, 3], .initialSegment, 306112811184⟩,
    ⟨[0, 1, 1], .initialSegment, 213859765499⟩,
    ⟨[0, 1, 2], .initialSegment, 251561763706⟩,
    ⟨[0, 1, 3], .initialSegment, 308439642395⟩,
    ⟨[0, 1, 4], .initialSegment, 344582645784⟩,
    ⟨[0, 2], .initialSegment, 175036855706⟩,
    ⟨[0, 3], .initialSegment, 235284144799⟩,
    ⟨[0, 4], .initialSegment, 254527602512⟩,
    ⟨[0, 5], .initialSegment, 266442151950⟩,
    ⟨[0, 6], .initialSegment, 294966098139⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 29 2 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[0, 7], .initialSegment, 306880647577⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 217845399320⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 241525805084⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 216497761751⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 232496595112⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 267640236084⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 210295712160⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 245439353132⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 226491359850⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 276286196614⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 306096566196⟩,
    ⟨[1, 0, 1], .initialSegment, 217845399320⟩,
    ⟨[1, 0, 2], .initialSegment, 261635000822⟩,
    ⟨[1, 0, 3], .initialSegment, 314681302680⟩,
    ⟨[1, 0, 4], .initialSegment, 342275256492⟩,
    ⟨[1, 1], .initialSegment, 241525805084⟩,
    ⟨[1, 2], .initialSegment, 266442151950⟩,
    ⟨[1, 3], .initialSegment, 389910210597⟩,
    ⟨[1, 4], .initialSegment, 448734257333⟩,
    ⟨[1, 5], .initialSegment, 483877898305⟩,
    ⟨[1, 6], .initialSegment, 562421839481⟩,
    ⟨[1, 7], .initialSegment, 597565480453⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 265057914293⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 281409411782⟩,
    ⟨[2, 0, 0, 0, 0, 0, 1], .initialSegment, 257729006018⟩,
    ⟨[2, 0, 0, 0, 0, 1], .initialSegment, 281056747654⟩,
    ⟨[2, 0, 0, 0, 0, 2], .initialSegment, 329202186054⟩,
    ⟨[2, 0, 0, 0, 1], .initialSegment, 276286196614⟩,
    ⟨[2, 0, 0, 0, 2], .initialSegment, 329325657730⟩,
    ⟨[2, 0, 0, 1], .initialSegment, 360987874810⟩,
    ⟨[2, 0, 0, 2], .initialSegment, 414991724053⟩,
    ⟨[2, 0, 0, 3], .initialSegment, 484030018530⟩,
    ⟨[2, 0, 1], .initialSegment, 265057914293⟩,
    ⟨[2, 0, 2], .initialSegment, 414027335926⟩,
    ⟨[2, 0, 3], .initialSegment, 483065630403⟩,
    ⟨[2, 0, 4], .initialSegment, 531211068803⟩,
    ⟨[2, 1], .initialSegment, 281409411782⟩,
    ⟨[2, 2], .initialSegment, 322005163022⟩,
    ⟨[2, 3], .initialSegment, 509839453030⟩,
    ⟨[2, 4], .initialSegment, 579230411635⟩,
    ⟨[2, 5], .initialSegment, 627375850035⟩,
    ⟨[2, 6], .initialSegment, 771222056500⟩,
    ⟨[2, 7], .initialSegment, 840613015105⟩,
    ⟨[3], .initialSegment, 226491359850⟩,
    ⟨[4], .initialSegment, 238533405555⟩,
    ⟨[5], .initialSegment, 276286196614⟩,
    ⟨[6], .initialSegment, 295529654327⟩,
    ⟨[7], .initialSegment, 306096566196⟩,
    ⟨[8], .initialSegment, 329325657730⟩,
    ⟨[9], .initialSegment, 341240207168⟩,
    ⟨[10], .initialSegment, 355840610108⟩,
    ⟨[11], .initialSegment, 367755159546⟩,
    ⟨[12], .initialSegment, 381835958408⟩,
    ⟨[13], .initialSegment, 391878757772⟩,
    ⟨[14], .initialSegment, 514333227027⟩,
    ⟨[15], .initialSegment, 574580516120⟩,
    ⟨[16], .initialSegment, 603897210949⟩,
    ⟨[17], .initialSegment, 618370117622⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 29 2 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 29 2 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 29 2 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 29) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 29 2 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 29,
      hHat (residueBoxValue 29 v / 29) ≤ ((residueBoxValue 29 v / 29).divisors.card : ℚ) →
      hHat (residueBoxValue 29 v) < ((residueBoxValue 29 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP29
end

-- Data.ResidueP31
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP31

def initialVector (r : ℕ) : ℕ :=
  if r < 31 then
    if r < 15 then
      if r < 7 then
        if r < 3 then
          if r < 1 then
            0
          else
            if r < 2 then 131040655043 else 64531995885
        else
          if r < 5 then
            if r < 4 then 42424246592 else 31432053312
          else
            if r < 6 then 24899121434 else 20607579270
      else
        if r < 11 then
          if r < 9 then
            if r < 8 then 17607922581 else 15426543132
          else
            if r < 10 then 13801624130 else 12577562160
        else
          if r < 13 then
            if r < 12 then 11657057553 else 10977260072
          else
            if r < 14 then 10497055285 else 10189970401
    else
      if r < 23 then
        if r < 19 then
          if r < 17 then
            if r < 16 then 10040148300 else 10040148300
          else
            if r < 18 then 10189970401 else 10497055285
        else
          if r < 21 then
            if r < 20 then 10977260072 else 11657057553
          else
            if r < 22 then 12577562160 else 13801624130
      else
        if r < 27 then
          if r < 25 then
            if r < 24 then 15426543132 else 17607922581
          else
            if r < 26 then 20607579270 else 24899121434
        else
          if r < 29 then
            if r < 28 then 31432053312 else 42424246592
          else
            if r < 30 then 64531995885 else 131040655043
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 242431247372⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 230968827647⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 199868704839⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 248186867921⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 193270258026⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 183159734041⟩,
    ⟨[0, 0, 0, 0, 0, 1, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 230968827647⟩,
    ⟨[0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 199868704839⟩,
    ⟨[0, 0, 0, 0, 0, 1, 0, 1, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 1, 0, 1, 0, 1], .initialSegment, 455126661228⟩,
    ⟨[0, 0, 0, 0, 0, 1, 0, 1, 1], .initialSegment, 369187264628⟩,
    ⟨[0, 0, 0, 0, 0, 1, 1], .initialSegment, 183159734041⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 153674972668⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 248186867921⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 193270258026⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 183159734041⟩,
    ⟨[0, 0, 0, 0, 1, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 1, 0, 1, 0, 0, 1], .initialSegment, 469218200532⟩,
    ⟨[0, 0, 0, 0, 1, 0, 1, 0, 1], .initialSegment, 377897079219⟩,
    ⟨[0, 0, 0, 0, 1, 0, 1, 1], .initialSegment, 347331761994⟩,
    ⟨[0, 0, 0, 0, 1, 1], .initialSegment, 183159734041⟩,
    ⟨[0, 0, 0, 0, 1, 2], .initialSegment, 305402653397⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 185121959188⟩,
    ⟨[0, 0, 0, 1, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 223370543910⟩,
    ⟨[0, 0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 222504877528⟩,
    ⟨[0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 223677628794⟩,
    ⟨[0, 0, 0, 1, 0, 0, 1], .initialSegment, 219564245459⟩,
    ⟨[0, 0, 0, 1, 0, 1], .initialSegment, 223677628794⟩,
    ⟨[0, 0, 0, 1, 0, 2], .initialSegment, 258766720629⟩,
    ⟨[0, 0, 0, 1, 1], .initialSegment, 219564245459⟩,
    ⟨[0, 0, 0, 1, 2], .initialSegment, 274566054211⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 162450201754⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 223677628794⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 233049334522⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 200688210206⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 231449032434⟩,
    ⟨[0, 0, 1, 0, 0, 0, 1], .initialSegment, 194737345178⟩,
    ⟨[0, 0, 1, 0, 0, 1], .initialSegment, 231449032434⟩,
    ⟨[0, 0, 1, 0, 0, 2], .initialSegment, 284370334311⟩,
    ⟨[0, 0, 1, 0, 1], .initialSegment, 194737345178⟩,
    ⟨[0, 0, 1, 0, 2], .initialSegment, 252749386889⟩,
    ⟨[0, 0, 1, 1], .initialSegment, 204979752370⟩,
    ⟨[0, 0, 1, 2], .initialSegment, 257901054247⟩,
    ⟨[0, 0, 1, 3], .initialSegment, 335010612292⟩,
    ⟨[0, 0, 2], .initialSegment, 176547355747⟩,
    ⟨[0, 0, 3, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 3, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 460206824792⟩,
    ⟨[0, 0, 3, 0, 0, 0, 0, 0, 1], .initialSegment, 399717097548⟩,
    ⟨[0, 0, 3, 0, 0, 0, 0, 1], .initialSegment, 406652088979⟩,
    ⟨[0, 0, 3, 0, 0, 0, 1], .initialSegment, 379942101789⟩,
    ⟨[0, 0, 3, 0, 0, 1], .initialSegment, 406652088979⟩,
    ⟨[0, 0, 3, 0, 0, 2], .initialSegment, 480110594441⟩,
    ⟨[0, 0, 3, 0, 1], .initialSegment, 379942101789⟩,
    ⟨[0, 0, 3, 0, 2], .initialSegment, 485327798558⟩,
    ⟨[0, 0, 3, 1], .initialSegment, 385892966817⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 31 2 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[0, 0, 3, 2], .initialSegment, 459871850772⟩,
    ⟨[0, 0, 3, 3], .initialSegment, 611970286281⟩,
    ⟨[0, 0, 4], .initialSegment, 332487132224⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 258604476790⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 215874215019⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 209341283141⟩,
    ⟨[0, 1, 0, 0, 0, 0, 1], .initialSegment, 249653955073⟩,
    ⟨[0, 1, 0, 0, 0, 1], .initialSegment, 209341283141⟩,
    ⟨[0, 1, 0, 0, 0, 2], .initialSegment, 285530336579⟩,
    ⟨[0, 1, 0, 0, 1], .initialSegment, 249653955073⟩,
    ⟨[0, 1, 0, 0, 2], .initialSegment, 338930146792⟩,
    ⟨[0, 1, 0, 1], .initialSegment, 218698579077⟩,
    ⟨[0, 1, 0, 2], .initialSegment, 254574960583⟩,
    ⟨[0, 1, 0, 3], .initialSegment, 314713559948⟩,
    ⟨[0, 1, 1], .initialSegment, 228757792358⟩,
    ⟨[0, 1, 2], .initialSegment, 264634173864⟩,
    ⟨[0, 1, 3], .initialSegment, 412973707559⟩,
    ⟨[0, 1, 4], .initialSegment, 493391966222⟩,
    ⟨[0, 2], .initialSegment, 187266525765⟩,
    ⟨[0, 3], .initialSegment, 218698579077⟩,
    ⟨[0, 4], .initialSegment, 231276141237⟩,
    ⟨[0, 5], .initialSegment, 254574960583⟩,
    ⟨[0, 6], .initialSegment, 272289313356⟩,
    ⟨[0, 7], .initialSegment, 314713559948⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 242431247372⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 230968827647⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 248186867921⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 230968827647⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 283583044640⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 248186867921⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 284063158473⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 223370543910⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 258766720629⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 389537316339⟩,
    ⟨[1, 0, 1], .initialSegment, 233049334522⟩,
    ⟨[1, 0, 2], .initialSegment, 264634173864⟩,
    ⟨[1, 0, 3], .initialSegment, 460206824792⟩,
    ⟨[1, 0, 4], .initialSegment, 497683508386⟩,
    ⟨[1, 1], .initialSegment, 258604476790⟩,
    ⟨[1, 2], .initialSegment, 282903156205⟩,
    ⟨[1, 3], .initialSegment, 329761752649⟩,
    ⟨[1, 4], .initialSegment, 358346935302⟩,
    ⟨[1, 5], .initialSegment, 395823618896⟩,
    ⟨[1, 6], .initialSegment, 536904422239⟩,
    ⟨[1, 7], .initialSegment, 589518639232⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 0, 0, 1], .kernel, 338395296569⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 383512050715⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 274978443119⟩,
    ⟨[2, 0, 0, 0, 0, 0, 1], .initialSegment, 300226500503⟩,
    ⟨[2, 0, 0, 0, 0, 1], .initialSegment, 274978443119⟩,
    ⟨[2, 0, 0, 0, 0, 2], .initialSegment, 348200239382⟩,
    ⟨[2, 0, 0, 0, 1], .initialSegment, 300226500503⟩,
    ⟨[2, 0, 0, 0, 2], .initialSegment, 338262744346⟩,
    ⟨[2, 0, 0, 1], .initialSegment, 297226843814⟩,
    ⟨[2, 0, 0, 2], .initialSegment, 346424644663⟩,
    ⟨[2, 0, 0, 3], .initialSegment, 520590457371⟩,
    ⟨[2, 0, 1], .initialSegment, 279621885162⟩,
    ⟨[2, 0, 2], .initialSegment, 327595624041⟩,
    ⟨[2, 0, 3], .initialSegment, 552335911550⟩,
    ⟨[2, 0, 4], .initialSegment, 607217509203⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 31 2 4294967296 initialVector) = true := by
  decide +kernel

private def block2 : List ResidueTerminal :=
  [
    ⟨[2, 1], .initialSegment, 301013790174⟩,
    ⟨[2, 2], .initialSegment, 350211591023⟩,
    ⟨[2, 3], .initialSegment, 491770434132⟩,
    ⟨[2, 4], .initialSegment, 565779520066⟩,
    ⟨[2, 5], .initialSegment, 614977320915⟩,
    ⟨[2, 6], .initialSegment, 700632029196⟩,
    ⟨[2, 7], .initialSegment, 774336613197⟩,
    ⟨[3], .initialSegment, 242431247372⟩,
    ⟨[4], .initialSegment, 252471395672⟩,
    ⟨[5], .initialSegment, 383512050715⟩,
    ⟨[6], .initialSegment, 448044046600⟩,
    ⟨[7], .initialSegment, 479476099912⟩,
    ⟨[8], .initialSegment, 494902643044⟩,
    ⟨[9], .initialSegment, 504942791344⟩,
    ⟨[10], .initialSegment, 635983446387⟩,
    ⟨[11], .initialSegment, 700515442272⟩,
    ⟨[12], .initialSegment, 731947495584⟩,
    ⟨[13], .initialSegment, 747374038716⟩,
    ⟨[14], .initialSegment, 757414187016⟩,
    ⟨[15], .initialSegment, 888454842059⟩,
    ⟨[16], .initialSegment, 952986837944⟩,
    ⟨[17], .initialSegment, 984418891256⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked2 :
    block2.all (checkResidueTerminal 31 2 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1 ++ block2

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 31 2 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, checked2, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 31 2 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 31) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 31 2 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 31,
      hHat (residueBoxValue 31 v / 31) ≤ ((residueBoxValue 31 v / 31).divisors.card : ℚ) →
      hHat (residueBoxValue 31 v) < ((residueBoxValue 31 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP31
end

-- Data.ResidueP37
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP37

def initialVector (r : ℕ) : ℕ :=
  if r < 37 then
    if r < 18 then
      if r < 9 then
        if r < 4 then
          if r < 2 then
            if r < 1 then 0 else 156802003165
          else
            if r < 3 then 77394235679 else 50971363667
        else
          if r < 6 then
            if r < 5 then 37805258137 else 29950672178
          else
            if r < 7 then
              24759618169
            else
              if r < 8 then 21097719178 else 18398310030
      else
        if r < 13 then
          if r < 11 then
            if r < 10 then 16347153610 else 14756345492
          else
            if r < 12 then 13507020290 else 12520729827
        else
          if r < 15 then
            if r < 14 then 11744063641 else 11139898263
          else
            if r < 16 then
              10682193426
            else
              if r < 17 then 10352799705 else 10139466881
    else
      if r < 27 then
        if r < 22 then
          if r < 20 then
            if r < 19 then 10034613654 else 10034613654
          else
            if r < 21 then 10139466881 else 10352799705
        else
          if r < 24 then
            if r < 23 then 10682193426 else 11139898263
          else
            if r < 25 then
              11744063641
            else
              if r < 26 then 12520729827 else 13507020290
      else
        if r < 32 then
          if r < 29 then
            if r < 28 then 14756345492 else 16347153610
          else
            if r < 30 then
              18398310030
            else
              if r < 31 then 21097719178 else 24759618169
        else
          if r < 34 then
            if r < 33 then 29950672178 else 37805258137
          else
            if r < 35 then
              50971363667
            else
              if r < 36 then 77394235679 else 156802003165
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 175200313195⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 175200313195⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], .kernel, 166836616819⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 271476586840⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 262947348579⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 262947348579⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 168546066806⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 168546066806⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 188039189224⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 171558348657⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 185065368947⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 177899722343⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 218126166537⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 239223885715⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 232610012690⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 256122349040⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 256122349040⟩,
    ⟨[0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 278903256514⟩,
    ⟨[0, 0, 1, 0, 0, 0, 1], .initialSegment, 215428921609⟩,
    ⟨[0, 0, 1, 0, 0, 1], .initialSegment, 215428921609⟩,
    ⟨[0, 0, 1, 0, 0, 2], .initialSegment, 308891117371⟩,
    ⟨[0, 0, 1, 0, 1], .initialSegment, 259634777762⟩,
    ⟨[0, 0, 1, 0, 2], .initialSegment, 283281264933⟩,
    ⟨[0, 0, 1, 1], .initialSegment, 285244630200⟩,
    ⟨[0, 0, 1, 2], .initialSegment, 320357048074⟩,
    ⟨[0, 0, 1, 3], .initialSegment, 382010605167⟩,
    ⟨[0, 0, 2], .initialSegment, 218455560258⟩,
    ⟨[0, 0, 3], .initialSegment, 248406232436⟩,
    ⟨[0, 0, 4], .initialSegment, 266804542466⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 271476586840⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 248863937273⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 248863937273⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 309927220680⟩,
    ⟨[0, 1, 0, 0, 0, 0, 1], .initialSegment, 296911666152⟩,
    ⟨[0, 1, 0, 0, 0, 1], .initialSegment, 296911666152⟩,
    ⟨[0, 1, 0, 0, 0, 2], .initialSegment, 320771486147⟩,
    ⟨[0, 1, 0, 0, 1], .initialSegment, 259085645259⟩,
    ⟨[0, 1, 0, 0, 2], .initialSegment, 294939709929⟩,
    ⟨[0, 1, 0, 1], .initialSegment, 239223885715⟩,
    ⟨[0, 1, 0, 2], .initialSegment, 408546618707⟩,
    ⟨[0, 1, 0, 3], .initialSegment, 444400683377⟩,
    ⟨[0, 1, 1], .initialSegment, 248406232436⟩,
    ⟨[0, 1, 2], .initialSegment, 417728965428⟩,
    ⟨[0, 1, 3], .initialSegment, 458819535869⟩,
    ⟨[0, 1, 4], .initialSegment, 514127986161⟩,
    ⟨[0, 2], .initialSegment, 224120520442⟩,
    ⟨[0, 3], .initialSegment, 258099354796⟩,
    ⟨[0, 4], .initialSegment, 274446508406⟩,
    ⟨[0, 5], .initialSegment, 289202853898⟩,
    ⟨[0, 6], .initialSegment, 310300573076⟩,
    ⟨[0, 7], .initialSegment, 323807593366⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 271476586840⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 262947348579⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 262947348579⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 514044185495⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 485987533565⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 485987533565⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 295307069392⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 37 2 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 295307069392⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 327544686833⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 259092051217⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 283281264933⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 274499710727⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 350230692563⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 382468310004⟩,
    ⟨[1, 0, 1], .initialSegment, 278903256514⟩,
    ⟨[1, 0, 2], .initialSegment, 341707133284⟩,
    ⟨[1, 0, 3], .initialSegment, 386414150954⟩,
    ⟨[1, 0, 4], .initialSegment, 415165260689⟩,
    ⟨[1, 1], .initialSegment, 309927220680⟩,
    ⟨[1, 2], .initialSegment, 336308987944⟩,
    ⟨[1, 3], .initialSegment, 390395582315⟩,
    ⟨[1, 4], .initialSegment, 416777349579⟩,
    ⟨[1, 5], .initialSegment, 454888267914⟩,
    ⟨[1, 6], .initialSegment, 487125885355⟩,
    ⟨[1, 7], .initialSegment, 514214251276⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 332482564161⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 330703278894⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 330703278894⟩,
    ⟨[2, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 516232349479⟩,
    ⟨[2, 0, 0, 0, 0, 0, 1], .initialSegment, 357871945698⟩,
    ⟨[2, 0, 0, 0, 0, 1], .initialSegment, 357871945698⟩,
    ⟨[2, 0, 0, 0, 0, 2], .initialSegment, 406456716749⟩,
    ⟨[2, 0, 0, 0, 1], .initialSegment, 347868673021⟩,
    ⟨[2, 0, 0, 0, 2], .initialSegment, 393155605915⟩,
    ⟨[2, 0, 0, 1], .initialSegment, 327061314356⟩,
    ⟨[2, 0, 0, 2], .initialSegment, 415313026019⟩,
    ⟨[2, 0, 0, 3], .initialSegment, 463897797070⟩,
    ⟨[2, 0, 1], .initialSegment, 326847981532⟩,
    ⟨[2, 0, 2], .initialSegment, 403173019511⟩,
    ⟨[2, 0, 3], .initialSegment, 461874801424⟩,
    ⟨[2, 0, 4], .initialSegment, 645058571853⟩,
    ⟨[2, 1], .initialSegment, 360253208644⟩,
    ⟨[2, 2], .initialSegment, 543436979073⟩,
    ⟨[2, 3], .initialSegment, 619304155113⟩,
    ⟨[2, 4], .initialSegment, 667888926164⟩,
    ⟨[2, 5], .initialSegment, 723632336743⟩,
    ⟨[2, 6], .initialSegment, 772217107794⟩,
    ⟨[2, 7], .initialSegment, 834792044305⟩,
    ⟨[3], .initialSegment, 290399807011⟩,
    ⟨[4], .initialSegment, 300752606716⟩,
    ⟨[5], .initialSegment, 330703278894⟩,
    ⟨[6], .initialSegment, 345459624386⟩,
    ⟨[7], .initialSegment, 357085046158⟩,
    ⟨[8], .initialSegment, 406570454934⟩,
    ⟨[9], .initialSegment, 431330073103⟩,
    ⟨[10], .initialSegment, 443850802930⟩,
    ⟨[11], .initialSegment, 457711840367⟩,
    ⟨[12], .initialSegment, 470232570194⟩,
    ⟨[13], .initialSegment, 489949457808⟩,
    ⟨[14], .initialSegment, 502470187635⟩,
    ⟨[15], .initialSegment, 514214251276⟩,
    ⟨[16], .initialSegment, 528368851338⟩,
    ⟨[17], .initialSegment, 538403464992⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 37 2 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 37 2 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 37 2 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 37) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 37 2 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 37,
      hHat (residueBoxValue 37 v / 37) ≤ ((residueBoxValue 37 v / 37).divisors.card : ℚ) →
      hHat (residueBoxValue 37 v) < ((residueBoxValue 37 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP37
end

-- Data.ResidueP41
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP41

def initialVector (r : ℕ) : ℕ :=
  if r < 41 then
    if r < 20 then
      if r < 10 then
        if r < 5 then
          if r < 2 then
            if r < 1 then 0 else 173977800766
          else
            if r < 3 then
              85973521900
            else
              if r < 4 then 56678190543 else 42068604496
        else
          if r < 7 then
            if r < 6 then 33340374272 else 27558984198
          else
            if r < 8 then
              23467093834
            else
              if r < 9 then 20436369242 else 18118102224
      else
        if r < 15 then
          if r < 12 then
            if r < 11 then 16303466865 else 14860010205
          else
            if r < 13 then
              13699910490
            else
              if r < 14 then 12762899237 else 12006519593
        else
          if r < 17 then
            if r < 16 then 11400301711 else 10922146427
          else
            if r < 18 then
              10556015320
            else
              if r < 19 then 10290426996 else 10117474564
    else
      if r < 30 then
        if r < 25 then
          if r < 22 then
            if r < 21 then 10032195097 else 10032195097
          else
            if r < 23 then
              10117474564
            else
              if r < 24 then 10290426996 else 10556015320
        else
          if r < 27 then
            if r < 26 then 10922146427 else 11400301711
          else
            if r < 28 then
              12006519593
            else
              if r < 29 then 12762899237 else 13699910490
      else
        if r < 35 then
          if r < 32 then
            if r < 31 then 14860010205 else 16303466865
          else
            if r < 33 then
              18118102224
            else
              if r < 34 then 20436369242 else 23467093834
        else
          if r < 38 then
            if r < 36 then
              27558984198
            else
              if r < 37 then 33340374272 else 42068604496
          else
            if r < 39 then
              56678190543
            else
              if r < 40 then 85973521900 else 173977800766
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], .kernel, 190281267631⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 406327672893⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 187677711256⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 184899947193⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 186740700003⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 187677711256⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 186740700003⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 220081074275⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 188837810971⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 274811332871⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 201536784964⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 234877159236⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 258344253070⟩,
    ⟨[0, 0, 1], .initialSegment, 207318175038⟩,
    ⟨[0, 0, 2], .initialSegment, 227754544280⟩,
    ⟨[0, 0, 3], .initialSegment, 304213843365⟩,
    ⟨[0, 0, 4], .initialSegment, 324650212607⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 286424506295⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 286424506295⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 277696276071⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 265045231570⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 329392412446⟩,
    ⟨[0, 1, 0, 0, 0, 0, 1], .initialSegment, 277696276071⟩,
    ⟨[0, 1, 0, 0, 0, 1], .initialSegment, 329392412446⟩,
    ⟨[0, 1, 0, 0, 0, 2], .initialSegment, 374133088429⟩,
    ⟨[0, 1, 0, 0, 1], .initialSegment, 284124897516⟩,
    ⟨[0, 1, 0, 0, 2], .initialSegment, 379484876854⟩,
    ⟨[0, 1, 0, 1], .initialSegment, 299516826457⟩,
    ⟨[0, 1, 0, 2], .initialSegment, 346557111219⟩,
    ⟨[0, 1, 0, 3], .initialSegment, 380946351480⟩,
    ⟨[0, 1, 1], .initialSegment, 275396667292⟩,
    ⟨[0, 1, 2], .initialSegment, 309785907553⟩,
    ⟨[0, 1, 3], .initialSegment, 423318413651⟩,
    ⟨[0, 1, 4], .initialSegment, 454481890721⟩,
    ⟨[0, 2], .initialSegment, 248774093533⟩,
    ⟨[0, 3], .initialSegment, 260780613126⟩,
    ⟨[0, 4], .initialSegment, 434758413892⟩,
    ⟨[0, 5], .initialSegment, 491436604435⟩,
    ⟨[0, 6], .initialSegment, 509554706659⟩,
    ⟨[0, 7], .initialSegment, 521561226252⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 322456296404⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 322456296404⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 293974431820⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 303582123934⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 326746987773⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 293974431820⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 326746987773⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 358105503442⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 286211634582⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 470221630445⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 301210217354⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 350854058491⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 386327671918⟩,
    ⟨[1, 0, 1], .initialSegment, 309595163803⟩,
    ⟨[1, 0, 2], .initialSegment, 340953679472⟩,
    ⟨[1, 0, 3], .initialSegment, 518950635466⟩,
    ⟨[1, 0, 4], .initialSegment, 581455609204⟩,
    ⟨[1, 1], .initialSegment, 344188497407⟩,
    ⟨[1, 2], .initialSegment, 372597026627⟩,
    ⟨[1, 3], .initialSegment, 397366445457⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 41 2 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[1, 4], .initialSegment, 657317768123⟩,
    ⟨[1, 5], .initialSegment, 741554942864⟩,
    ⟨[1, 6], .initialSegment, 769963472084⟩,
    ⟨[1, 7], .initialSegment, 794732890914⟩,
    ⟨[2], .initialSegment, 302019927162⟩,
    ⟨[3], .initialSegment, 322456296404⟩,
    ⟨[4], .initialSegment, 333378442831⟩,
    ⟨[5], .initialSegment, 361695963396⟩,
    ⟨[6], .initialSegment, 382132332638⟩,
    ⟨[7], .initialSegment, 395127346323⟩,
    ⟨[8], .initialSegment, 411430813188⟩,
    ⟨[9], .initialSegment, 421463008285⟩,
    ⟨[10], .initialSegment, 595440809051⟩,
    ⟨[11], .initialSegment, 681414330951⟩,
    ⟨[12], .initialSegment, 723482935447⟩,
    ⟨[13], .initialSegment, 743919304689⟩,
    ⟨[14], .initialSegment, 754841451116⟩,
    ⟨[15], .initialSegment, 783158971681⟩,
    ⟨[16], .initialSegment, 803595340923⟩,
    ⟨[17], .initialSegment, 816590354608⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 41 2 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 41 2 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 41 2 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 41) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 41 2 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 41,
      hHat (residueBoxValue 41 v / 41) ≤ ((residueBoxValue 41 v / 41).divisors.card : ℚ) →
      hHat (residueBoxValue 41 v) < ((residueBoxValue 41 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP41
end

-- Data.ResidueP43
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP43

def initialVector (r : ℕ) : ℕ :=
  if r < 43 then
    if r < 21 then
      if r < 10 then
        if r < 5 then
          if r < 2 then
            if r < 1 then 0 else 182566022947
          else
            if r < 3 then
              90264067002
            else
              if r < 4 then 59533350226 else 44203150444
        else
          if r < 7 then
            if r < 6 then 35039530782 else 28964743493
          else
            if r < 8 then
              24660007430
            else
              if r < 9 then 21466206854 else 19017463709
      else
        if r < 15 then
          if r < 12 then
            if r < 11 then 17094573498 else 15558392564
          else
            if r < 13 then
              14316540739
            else
              if r < 14 then 13305481825 else 12480296216
        else
          if r < 18 then
            if r < 16 then
              11808557741
            else
              if r < 17 then 11266523305 else 10836687866
          else
            if r < 19 then
              10506176665
            else
              if r < 20 then 10265676289 else 10108721258
    else
      if r < 32 then
        if r < 26 then
          if r < 23 then
            if r < 22 then 10031231044 else 10031231044
          else
            if r < 24 then
              10108721258
            else
              if r < 25 then 10265676289 else 10506176665
        else
          if r < 29 then
            if r < 27 then
              10836687866
            else
              if r < 28 then 11266523305 else 11808557741
          else
            if r < 30 then
              12480296216
            else
              if r < 31 then 13305481825 else 14316540739
      else
        if r < 37 then
          if r < 34 then
            if r < 33 then 15558392564 else 17094573498
          else
            if r < 35 then
              19017463709
            else
              if r < 36 then 21466206854 else 24660007430
        else
          if r < 40 then
            if r < 38 then
              28964743493
            else
              if r < 39 then 35039530782 else 44203150444
          else
            if r < 41 then
              59533350226
            else
              if r < 42 then 90264067002 else 182566022947
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 211530766440⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 196882563686⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], .kernel, 195046319163⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 361328183668⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 314275129658⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 281075921342⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 194374580688⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 201583486656⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 217605553729⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 199660596445⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 255404854998⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], .kernel, 198124415511⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 338499447247⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 265999593173⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 276125244912⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 300619064356⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 265842638142⟩,
    ⟨[0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 270446644530⟩,
    ⟨[0, 0, 0, 0, 1, 0, 1], .initialSegment, 271917425431⟩,
    ⟨[0, 0, 0, 0, 1, 1], .initialSegment, 303397097115⟩,
    ⟨[0, 0, 0, 0, 1, 2], .initialSegment, 335720042649⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 242327565955⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 211530766440⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 236190773870⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 418756796817⟩,
    ⟨[0, 0, 1], .initialSegment, 217605553729⟩,
    ⟨[0, 0, 2], .initialSegment, 228442241595⟩,
    ⟨[0, 0, 3], .initialSegment, 272314880838⟩,
    ⟨[0, 0, 4], .initialSegment, 283151568704⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 361328183668⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 314275129658⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 281075921342⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 437145692336⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 344171997916⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 273597133098⟩,
    ⟨[0, 1, 0, 0, 0, 0, 1], .initialSegment, 288947461696⟩,
    ⟨[0, 1, 0, 0, 0, 1], .initialSegment, 299608005442⟩,
    ⟨[0, 1, 0, 0, 0, 2], .initialSegment, 467545747659⟩,
    ⟨[0, 1, 0, 0, 1], .initialSegment, 300619064356⟩,
    ⟨[0, 1, 0, 0, 2], .initialSegment, 346925118443⟩,
    ⟨[0, 1, 0, 1], .initialSegment, 314275129658⟩,
    ⟨[0, 1, 0, 2], .initialSegment, 353251677827⟩,
    ⟨[0, 1, 0, 3], .initialSegment, 558360904978⟩,
    ⟨[0, 1, 1], .initialSegment, 288947461696⟩,
    ⟨[0, 1, 2], .initialSegment, 321250356416⟩,
    ⟨[0, 1, 3], .initialSegment, 373531722108⟩,
    ⟨[0, 1, 4], .initialSegment, 448104406867⟩,
    ⟨[0, 2], .initialSegment, 261116836882⟩,
    ⟨[0, 3], .initialSegment, 273597133098⟩,
    ⟨[0, 4], .initialSegment, 307422890969⟩,
    ⟨[0, 5], .initialSegment, 319903187185⟩,
    ⟨[0, 6], .initialSegment, 409495515712⟩,
    ⟨[0, 7], .initialSegment, 438460259205⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .kernel, 407297307395⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 316111374181⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 307996274044⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 361328183668⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 342472161433⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 318135297020⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 324964194229⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 43 2 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 300033384705⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 385470353359⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 338499447247⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 365324363116⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 316111374181⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 353251677827⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 626081767776⟩,
    ⟨[1, 0, 1], .initialSegment, 324964194229⟩,
    ⟨[1, 0, 2], .initialSegment, 360130378324⟩,
    ⟨[1, 0, 3], .initialSegment, 425799735622⟩,
    ⟨[1, 0, 4], .initialSegment, 495441807106⟩,
    ⟨[1, 1], .initialSegment, 361328183668⟩,
    ⟨[1, 2], .initialSegment, 390851824042⟩,
    ⟨[1, 3], .initialSegment, 430922244696⟩,
    ⟨[1, 4], .initialSegment, 469810844191⟩,
    ⟨[1, 5], .initialSegment, 494924883757⟩,
    ⟨[1, 6], .initialSegment, 667250358186⟩,
    ⟨[1, 7], .initialSegment, 755748451905⟩,
    ⟨[2], .initialSegment, 317033240393⟩,
    ⟨[3], .initialSegment, 338499447247⟩,
    ⟨[4], .initialSegment, 349765970552⟩,
    ⟨[5], .initialSegment, 365324363116⟩,
    ⟨[6], .initialSegment, 375355594160⟩,
    ⟨[7], .initialSegment, 557921617107⟩,
    ⟨[8], .initialSegment, 648185684109⟩,
    ⟨[9], .initialSegment, 692388834553⟩,
    ⟨[10], .initialSegment, 713855041407⟩,
    ⟨[11], .initialSegment, 725121564712⟩,
    ⟨[12], .initialSegment, 740679957276⟩,
    ⟨[13], .initialSegment, 750711188320⟩,
    ⟨[14], .initialSegment, 933277211267⟩,
    ⟨[15], .initialSegment, 1023541278269⟩,
    ⟨[16], .initialSegment, 1067744428713⟩,
    ⟨[17], .initialSegment, 1089210635567⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 43 2 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 43 2 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 43 2 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 43) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 43 2 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 43,
      hHat (residueBoxValue 43 v / 43) ≤ ((residueBoxValue 43 v / 43).divisors.card : ℚ) →
      hHat (residueBoxValue 43 v) < ((residueBoxValue 43 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP43
end

-- Data.ResidueP47
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP47

def initialVector (r : ℕ) : ℕ :=
  if r < 47 then
    if r < 23 then
      if r < 11 then
        if r < 5 then
          if r < 2 then
            if r < 1 then 0 else 193366897209
          else
            if r < 3 then
              92532684314
            else
              if r < 4 then 58990725132 else 42275463007
        else
          if r < 8 then
            if r < 6 then
              32294063701
            else
              if r < 7 then 25682507713 else 20999322292
          else
            if r < 9 then
              17524017225
            else
              if r < 10 then 14856568227 else 12757213728
      else
        if r < 17 then
          if r < 14 then
            if r < 12 then
              11073640499
            else
              if r < 13 then 9704580930 else 8580217508
          else
            if r < 15 then
              7650991600
            else
              if r < 16 then 6880895566 else 6243289195
        else
          if r < 20 then
            if r < 18 then
              5718201623
            else
              if r < 19 then 5290544064 else 4948900359
          else
            if r < 21 then
              4684695828
            else
              if r < 22 then 4491623353 else 4365248625
    else
      if r < 35 then
        if r < 29 then
          if r < 26 then
            if r < 24 then
              4302748072
            else
              if r < 25 then 4302748072 else 4365248625
          else
            if r < 27 then
              4491623353
            else
              if r < 28 then 4684695828 else 4948900359
        else
          if r < 32 then
            if r < 30 then
              5290544064
            else
              if r < 31 then 5718201623 else 6243289195
          else
            if r < 33 then
              6880895566
            else
              if r < 34 then 7650991600 else 8580217508
      else
        if r < 41 then
          if r < 38 then
            if r < 36 then
              9704580930
            else
              if r < 37 then 11073640499 else 12757213728
          else
            if r < 39 then
              14856568227
            else
              if r < 40 then 17524017225 else 20999322292
        else
          if r < 44 then
            if r < 42 then
              25682507713
            else
              if r < 43 then 32294063701 else 42275463007
          else
            if r < 45 then
              58990725132
            else
              if r < 46 then 92532684314 else 193366897209
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 219049404922⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 206124110937⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], .kernel, 199610186404⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 304337666278⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 317825378431⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 292302677642⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 201947114717⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], .kernel, 197669645281⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 345699061755⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 321286670166⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 303341491079⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 370572814368⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 302263766086⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 225660960910⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 204440537708⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 201947114717⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 230951504974⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 204440537708⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 220084421124⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 214366219501⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 306898903815⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 314549895415⟩,
    ⟨[0, 0, 1], .initialSegment, 225660960910⟩,
    ⟨[0, 0, 2], .initialSegment, 230609861269⟩,
    ⟨[0, 0, 3], .initialSegment, 264187418266⟩,
    ⟨[0, 0, 4], .initialSegment, 296481481967⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 304337666278⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 317825378431⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 292302677642⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 451967808745⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 278647488697⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 370572814368⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 291532581608⟩,
    ⟨[0, 1, 0, 0, 0, 0, 1], .initialSegment, 300351286971⟩,
    ⟨[0, 1, 0, 0, 0, 1], .initialSegment, 278647488697⟩,
    ⟨[0, 1, 0, 0, 0, 2], .initialSegment, 317822447964⟩,
    ⟨[0, 1, 0, 0, 1], .initialSegment, 300351286971⟩,
    ⟨[0, 1, 0, 0, 2], .initialSegment, 325842232616⟩,
    ⟨[0, 1, 0, 1], .initialSegment, 277848567986⟩,
    ⟨[0, 1, 0, 2], .initialSegment, 396063760013⟩,
    ⟨[0, 1, 0, 3], .initialSegment, 436008815314⟩,
    ⟨[0, 1, 1], .initialSegment, 291532581608⟩,
    ⟨[0, 1, 2], .initialSegment, 369477316308⟩,
    ⟨[0, 1, 3], .initialSegment, 500456916996⟩,
    ⟨[0, 1, 4], .initialSegment, 540401972297⟩,
    ⟨[0, 2], .initialSegment, 267214190568⟩,
    ⟨[0, 3], .initialSegment, 273457479763⟩,
    ⟨[0, 4], .initialSegment, 284091857181⟩,
    ⟨[0, 5], .initialSegment, 298948425408⟩,
    ⟨[0, 6], .initialSegment, 348606868140⟩,
    ⟨[0, 7], .initialSegment, 407597593272⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 345699061755⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 321286670166⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 303341491079⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 370572814368⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 302263766086⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 678176854357⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 603629548292⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 546062413789⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 47 1 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 631598433406⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 520080523658⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 330950858952⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 301338470647⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 302263766086⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 347315043515⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 301338470647⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 328848314546⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 314549895415⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 509253244924⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 537903558816⟩,
    ⟨[1, 0, 1], .initialSegment, 330950858952⟩,
    ⟨[1, 0, 2], .initialSegment, 394306832709⟩,
    ⟨[1, 0, 3], .initialSegment, 414112301295⟩,
    ⟨[1, 0, 4], .initialSegment, 448028657572⟩,
    ⟨[1, 1], .initialSegment, 370572814368⟩,
    ⟨[1, 2], .initialSegment, 390719926659⟩,
    ⟨[1, 3], .initialSegment, 420482686183⟩,
    ⟨[1, 4], .initialSegment, 449133000075⟩,
    ⟨[1, 5], .initialSegment, 469280112366⟩,
    ⟨[1, 6], .initialSegment, 650912737341⟩,
    ⟨[1, 7], .initialSegment, 714268711098⟩,
    ⟨[2], .initialSegment, 328175044530⟩,
    ⟨[3], .initialSegment, 345699061755⟩,
    ⟨[4], .initialSegment, 351942350950⟩,
    ⟨[5], .initialSegment, 384580143370⟩,
    ⟨[6], .initialSegment, 426855606377⟩,
    ⟨[7], .initialSegment, 444379623602⟩,
    ⟨[8], .initialSegment, 450622912797⟩,
    ⟨[9], .initialSegment, 459818512726⟩,
    ⟨[10], .initialSegment, 466061801921⟩,
    ⟨[11], .initialSegment, 479965625017⟩,
    ⟨[12], .initialSegment, 486208914212⟩,
    ⟨[13], .initialSegment, 508587914548⟩,
    ⟨[14], .initialSegment, 521345128276⟩,
    ⟨[15], .initialSegment, 526029824104⟩,
    ⟨[16], .initialSegment, 547029146396⟩,
    ⟨[17], .initialSegment, 563300812525⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 47 1 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 47 1 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 47 1 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 47) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 47 1 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 47,
      hHat (residueBoxValue 47 v / 47) ≤ ((residueBoxValue 47 v / 47).divisors.card : ℚ) →
      hHat (residueBoxValue 47 v) < ((residueBoxValue 47 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP47
end

-- Data.ResidueP53
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP53

def initialVector (r : ℕ) : ℕ :=
  if r < 53 then
    if r < 26 then
      if r < 13 then
        if r < 6 then
          if r < 3 then
            if r < 1 then
              0
            else
              if r < 2 then 219125927625 else 105395128894
          else
            if r < 4 then
              67545519048
            else
              if r < 5 then 48668991666 else 37384111250
        else
          if r < 9 then
            if r < 7 then
              29897236910
            else
              if r < 8 then 24582685548 else 20627773502
          else
            if r < 11 then
              if r < 10 then 17581166711 else 15172221735
            else
              if r < 12 then 13228871212 else 11636567938
      else
        if r < 19 then
          if r < 16 then
            if r < 14 then
              10316181111
            else
              if r < 15 then 9211367650 else 8280998442
          else
            if r < 17 then
              7494427774
            else
              if r < 18 then 6828436664 else 6265198403
        else
          if r < 22 then
            if r < 20 then
              5790892499
            else
              if r < 21 then 5394739282 else 5068317105
          else
            if r < 24 then
              if r < 23 then 4805073472 else 4599972270
            else
              if r < 25 then 4449240588 else 4350188358
    else
      if r < 39 then
        if r < 32 then
          if r < 29 then
            if r < 27 then
              4301085501
            else
              if r < 28 then 4301085501 else 4350188358
          else
            if r < 30 then
              4449240588
            else
              if r < 31 then 4599972270 else 4805073472
        else
          if r < 35 then
            if r < 33 then
              5068317105
            else
              if r < 34 then 5394739282 else 5790892499
          else
            if r < 37 then
              if r < 36 then 6265198403 else 6828436664
            else
              if r < 38 then 7494427774 else 8280998442
      else
        if r < 46 then
          if r < 42 then
            if r < 40 then
              9211367650
            else
              if r < 41 then 10316181111 else 11636567938
          else
            if r < 44 then
              if r < 43 then 13228871212 else 15172221735
            else
              if r < 45 then 17581166711 else 20627773502
        else
          if r < 49 then
            if r < 47 then
              24582685548
            else
              if r < 48 then 29897236910 else 37384111250
          else
            if r < 51 then
              if r < 50 then 48668991666 else 67545519048
            else
              if r < 52 then 105395128894 else 219125927625
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 249023164535⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 234298149360⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 230762495563⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 234298149360⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 230762495563⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 232354798837⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 223725899895⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 228337295275⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 225954364289⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 267794919291⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 278111100402⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 232354798837⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 248157853761⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 243708613173⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 292377604839⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 300658603281⟩,
    ⟨[0, 0, 1], .initialSegment, 256510038875⟩,
    ⟨[0, 0, 2], .initialSegment, 261578355980⟩,
    ⟨[0, 0, 3], .initialSegment, 268406792644⟩,
    ⟨[0, 0, 4], .initialSegment, 279879990944⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 360683491832⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 331549985697⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 305136451275⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 331549985697⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 305136451275⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 305295057167⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 298765846717⟩,
    ⟨[0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 341131330838⟩,
    ⟨[0, 1, 0, 0, 0, 0, 1], .initialSegment, 398895012231⟩,
    ⟨[0, 1, 0, 0, 0, 1], .initialSegment, 346977006277⟩,
    ⟨[0, 1, 0, 0, 0, 2], .initialSegment, 391855545301⟩,
    ⟨[0, 1, 0, 0, 1], .initialSegment, 305295057167⟩,
    ⟨[0, 1, 0, 0, 2], .initialSegment, 334203829111⟩,
    ⟨[0, 1, 0, 1], .initialSegment, 316322449326⟩,
    ⟨[0, 1, 0, 2], .initialSegment, 376628008930⟩,
    ⟨[0, 1, 0, 3], .initialSegment, 447331332936⟩,
    ⟨[0, 1, 1], .initialSegment, 332336556365⟩,
    ⟨[0, 1, 2], .initialSegment, 419135551071⟩,
    ⟨[0, 1, 3], .initialSegment, 464800660763⟩,
    ⟨[0, 1, 4], .initialSegment, 487240899625⟩,
    ⟨[0, 2], .initialSegment, 304252613384⟩,
    ⟨[0, 3], .initialSegment, 360683491832⟩,
    ⟨[0, 4], .initialSegment, 428229010880⟩,
    ⟨[0, 5], .initialSegment, 445810177591⟩,
    ⟨[0, 6], .initialSegment, 452638614255⟩,
    ⟨[0, 7], .initialSegment, 495363007148⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 366054861367⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 345088017536⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 346907296702⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 345088017536⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 346907296702⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 366354408357⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 353703714337⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 338592947460⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 396416763925⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 393817821687⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 408435088299⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 366354408357⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 400148461555⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 358315109717⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 427611874885⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 53 1 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[1, 0, 0, 3], .initialSegment, 499507582291⟩,
    ⟨[1, 0, 1], .initialSegment, 377077389504⟩,
    ⟨[1, 0, 2], .initialSegment, 448973096910⟩,
    ⟨[1, 0, 3], .initialSegment, 467270285227⟩,
    ⟨[1, 0, 4], .initialSegment, 481342176168⟩,
    ⟨[1, 1], .initialSegment, 421963812477⟩,
    ⟨[1, 2], .initialSegment, 445810177591⟩,
    ⟨[1, 3], .initialSegment, 669237190717⟩,
    ⟨[1, 4], .initialSegment, 741132898123⟩,
    ⟨[1, 5], .initialSegment, 763519138306⟩,
    ⟨[1, 6], .initialSegment, 877928751192⟩,
    ⟨[1, 7], .initialSegment, 949824458598⟩,
    ⟨[2], .initialSegment, 373190048185⟩,
    ⟨[3], .initialSegment, 393817821687⟩,
    ⟨[4], .initialSegment, 401312249461⟩,
    ⟨[5], .initialSegment, 408435088299⟩,
    ⟨[6], .initialSegment, 419609437778⟩,
    ⟨[7], .initialSegment, 445758387064⟩,
    ⟨[8], .initialSegment, 466386160566⟩,
    ⟨[9], .initialSegment, 473880588340⟩,
    ⟨[10], .initialSegment, 510617959882⟩,
    ⟨[11], .initialSegment, 559286951548⟩,
    ⟨[12], .initialSegment, 579914725050⟩,
    ⟨[13], .initialSegment, 587409152824⟩,
    ⟨[14], .initialSegment, 597431193104⟩,
    ⟨[15], .initialSegment, 618058966606⟩,
    ⟨[16], .initialSegment, 625553394380⟩,
    ⟨[17], .initialSegment, 630939937318⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 53 1 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 53 1 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 53 1 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 53) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 53 1 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 53,
      hHat (residueBoxValue 53 v / 53) ≤ ((residueBoxValue 53 v / 53).divisors.card : ℚ) →
      hHat (residueBoxValue 53 v) < ((residueBoxValue 53 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP53
end

-- Data.ResidueP59
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP59

def initialVector (r : ℕ) : ℕ :=
  if r < 59 then
    if r < 29 then
      if r < 14 then
        if r < 7 then
          if r < 3 then
            if r < 1 then
              0
            else
              if r < 2 then 251276409883 else 124600959259
          else
            if r < 5 then
              if r < 4 then 82398494492 else 61318299296
            else
              if r < 6 then 48690289815 else 40291169467
        else
          if r < 10 then
            if r < 8 then
              34311023867
            else
              if r < 9 then 29844969366 else 26390370863
          else
            if r < 12 then
              if r < 11 then 23645729449 else 21419268515
            else
              if r < 13 then 19583227809 else 18049254182
      else
        if r < 21 then
          if r < 17 then
            if r < 15 then
              16754339823
            else
              if r < 16 then 15652386793 else 14708936201
          else
            if r < 19 then
              if r < 18 then 13897759892 else 13198588947
            else
              if r < 20 then 12595563045 else 12076145748
        else
          if r < 25 then
            if r < 23 then
              if r < 22 then 11630354197 else 11250199556
            else
              if r < 24 then 10929279322 else 10662473593
          else
            if r < 27 then
              if r < 26 then 10445719983 else 10275844941
            else
              if r < 28 then 10150439497 else 10067769169
    else
      if r < 44 then
        if r < 36 then
          if r < 32 then
            if r < 30 then
              10026710007
            else
              if r < 31 then 10026710007 else 10067769169
          else
            if r < 34 then
              if r < 33 then 10150439497 else 10275844941
            else
              if r < 35 then 10445719983 else 10662473593
        else
          if r < 40 then
            if r < 38 then
              if r < 37 then 10929279322 else 11250199556
            else
              if r < 39 then 11630354197 else 12076145748
          else
            if r < 42 then
              if r < 41 then 12595563045 else 13198588947
            else
              if r < 43 then 13897759892 else 14708936201
      else
        if r < 51 then
          if r < 47 then
            if r < 45 then
              15652386793
            else
              if r < 46 then 16754339823 else 18049254182
          else
            if r < 49 then
              if r < 48 then 19583227809 else 21419268515
            else
              if r < 50 then 23645729449 else 26390370863
        else
          if r < 55 then
            if r < 53 then
              if r < 52 then 29844969366 else 34311023867
            else
              if r < 54 then 40291169467 else 48690289815
          else
            if r < 57 then
              if r < 56 then 61318299296 else 82398494492
            else
              if r < 58 then 124600959259 else 251276409883
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 291567579350⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 299966699698⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 272695678398⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 264474998830⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 281121379249⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 263871972928⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], .kernel, 261303119890⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 435751766418⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 448213388406⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 408546837213⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 404855902646⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 420431274709⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 468343632803⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 264474998830⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 263871972928⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 285587433750⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 277666780746⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 299170633431⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 272695678398⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 355094172890⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 285587433750⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 309233163199⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 339776363109⟩,
    ⟨[0, 0, 1], .initialSegment, 299966699698⟩,
    ⟨[0, 0, 2], .initialSegment, 319549927507⟩,
    ⟨[0, 0, 3], .initialSegment, 344723443548⟩,
    ⟨[0, 0, 4], .initialSegment, 364306671357⟩,
    ⟨[0, 1], .initialSegment, 333674904375⟩,
    ⟨[0, 2], .initialSegment, 360065275238⟩,
    ⟨[0, 3], .initialSegment, 372141420986⟩,
    ⟨[0, 4], .initialSegment, 390190675168⟩,
    ⟨[0, 5], .initialSegment, 415776938158⟩,
    ⟨[0, 6], .initialSegment, 430698118127⟩,
    ⟨[0, 7], .initialSegment, 488725591651⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 435751766418⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 448213388406⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 408546837213⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 404855902646⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 420431274709⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 468343632803⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 637180489032⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 404855902646⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 468343632803⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 426942732832⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 415466328952⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 448756373832⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 408546837213⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 531236501172⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 426942732832⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 462664608029⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 511160609983⟩,
    ⟨[1, 0, 1], .initialSegment, 448213388406⟩,
    ⟨[1, 0, 2], .initialSegment, 485049479252⟩,
    ⟨[1, 0, 3], .initialSegment, 536114842942⟩,
    ⟨[1, 0, 4], .initialSegment, 568196585050⟩,
    ⟨[1, 1], .initialSegment, 498567033101⟩,
    ⟨[1, 2], .initialSegment, 538155992911⟩,
    ⟨[1, 3], .initialSegment, 596996722223⟩,
    ⟨[1, 4], .initialSegment, 623899308572⟩,
    ⟨[1, 5], .initialSegment, 674964672262⟩,
    ⟨[1, 6], .initialSegment, 700492786351⟩,
    ⟨[1, 7], .initialSegment, 791656055013⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 59 2 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[2], .initialSegment, 437195668438⟩,
    ⟨[3], .initialSegment, 467040637804⟩,
    ⟨[4], .initialSegment, 481749574005⟩,
    ⟨[5], .initialSegment, 492719734604⟩,
    ⟨[6], .initialSegment, 540590303317⟩,
    ⟨[7], .initialSegment, 564236032766⟩,
    ⟨[8], .initialSegment, 576312178514⟩,
    ⟨[9], .initialSegment, 589915129566⟩,
    ⟨[10], .initialSegment, 648479598670⟩,
    ⟨[11], .initialSegment, 678324568036⟩,
    ⟨[12], .initialSegment, 693033504237⟩,
    ⟨[13], .initialSegment, 709612731529⟩,
    ⟨[14], .initialSegment, 751874233549⟩,
    ⟨[15], .initialSegment, 775519962998⟩,
    ⟨[16], .initialSegment, 787596108746⟩,
    ⟨[17], .initialSegment, 813007366408⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 59 2 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 59 2 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 59 2 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 59) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 59 2 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 59,
      hHat (residueBoxValue 59 v / 59) ≤ ((residueBoxValue 59 v / 59).divisors.card : ℚ) →
      hHat (residueBoxValue 59 v) < ((residueBoxValue 59 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP59
end

-- Data.ResidueP61
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP61

def initialVector (r : ℕ) : ℕ :=
  if r < 61 then
    if r < 30 then
      if r < 15 then
        if r < 7 then
          if r < 3 then
            if r < 1 then
              0
            else
              if r < 2 then 259865578462 else 128894054336
          else
            if r < 5 then
              if r < 4 then 85258483306 else 63460659248
            else
              if r < 6 then 50400993263 else 41713012021
        else
          if r < 11 then
            if r < 9 then
              if r < 8 then 35525431027 else 30902672358
            else
              if r < 10 then 27325038523 else 24480782129
          else
            if r < 13 then
              if r < 12 then 22171593335 else 20265344555
            else
              if r < 14 then 18670645467 else 17322304761
      else
        if r < 22 then
          if r < 18 then
            if r < 16 then
              16172607871
            else
              if r < 17 then 15185866503 else 14334894177
          else
            if r < 20 then
              if r < 19 then 13598656446 else 12960666474
            else
              if r < 21 then 12407862148 else 11929807527
        else
          if r < 26 then
            if r < 24 then
              if r < 23 then 11518112793 else 11166009630
            else
              if r < 25 then 10868034146 else 10619791047
          else
            if r < 28 then
              if r < 27 then 10417774358 else 10259233833
            else
              if r < 29 then 10142074549 else 10064783645
    else
      if r < 45 then
        if r < 37 then
          if r < 33 then
            if r < 31 then
              10026379753
            else
              if r < 32 then 10026379753 else 10064783645
          else
            if r < 35 then
              if r < 34 then 10142074549 else 10259233833
            else
              if r < 36 then 10417774358 else 10619791047
        else
          if r < 41 then
            if r < 39 then
              if r < 38 then 10868034146 else 11166009630
            else
              if r < 40 then 11518112793 else 11929807527
          else
            if r < 43 then
              if r < 42 then 12407862148 else 12960666474
            else
              if r < 44 then 13598656446 else 14334894177
      else
        if r < 53 then
          if r < 49 then
            if r < 47 then
              if r < 46 then 15185866503 else 16172607871
            else
              if r < 48 then 17322304761 else 18670645467
          else
            if r < 51 then
              if r < 50 then 20265344555 else 22171593335
            else
              if r < 52 then 24480782129 else 27325038523
        else
          if r < 57 then
            if r < 55 then
              if r < 54 then 30902672358 else 35525431027
            else
              if r < 56 then 41713012021 else 50400993263
          else
            if r < 59 then
              if r < 58 then 63460659248 else 85258483306
            else
              if r < 60 then 128894054336 else 259865578462
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 290768250820⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 278536223929⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 274200472639⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 345124061768⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 270733612608⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], .kernel, 269891958215⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 658651591013⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 434848171659⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 417848052623⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 413353760808⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 515731128125⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 449302700610⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 271795385989⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 290768250820⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 275051444965⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 274200472639⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 278536223929⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 295858528690⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 282037171797⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 811208971724⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 613967328808⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 591173848720⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 634033197861⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 722561791420⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 647445382663⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1], .initialSegment, 811208971724⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 0, 0, 1], .initialSegment, 584433010780⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 0, 1], .initialSegment, 613967328808⟩,
    ⟨[0, 0, 0, 0, 2, 0, 0, 1], .initialSegment, 607799914292⟩,
    ⟨[0, 0, 0, 0, 2, 0, 1], .initialSegment, 634033197861⟩,
    ⟨[0, 0, 0, 0, 2, 1], .initialSegment, 591173848720⟩,
    ⟨[0, 0, 0, 0, 2, 2], .initialSegment, 635883241887⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 295391009489⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 320684346083⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 356209777110⟩,
    ⟨[0, 0, 1], .initialSegment, 310266571725⟩,
    ⟨[0, 0, 2], .initialSegment, 330531916280⟩,
    ⟨[0, 0, 3], .initialSegment, 406144846078⟩,
    ⟨[0, 0, 4], .initialSegment, 426410190633⟩,
    ⟨[0, 1], .initialSegment, 345124061768⟩,
    ⟨[0, 2], .initialSegment, 372449100291⟩,
    ⟨[0, 3], .initialSegment, 384856962439⟩,
    ⟨[0, 4], .initialSegment, 395116196272⟩,
    ⟨[0, 5], .initialSegment, 654981774734⟩,
    ⟨[0, 6], .initialSegment, 740240258040⟩,
    ⟨[0, 7], .initialSegment, 767565296563⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 658651591013⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 434848171659⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 417848052623⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 413353760808⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 515731128125⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 449302700610⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 658651591013⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 484082899749⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 434848171659⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 414010282946⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 413353760808⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 417848052623⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 445312431933⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 422449338926⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 61 2 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[1, 0, 0, 0, 2], .initialSegment, 811208971724⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 441607368586⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 501384221071⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 554231956859⟩,
    ⟨[1, 0, 1], .initialSegment, 463641408190⟩,
    ⟨[1, 0, 2], .initialSegment, 496432792572⟩,
    ⟨[1, 0, 3], .initialSegment, 623404287899⟩,
    ⟨[1, 0, 4], .initialSegment, 654537666600⟩,
    ⟨[1, 1], .initialSegment, 515731128125⟩,
    ⟨[1, 2], .initialSegment, 556654823094⟩,
    ⟨[1, 3], .initialSegment, 602439487954⟩,
    ⟨[1, 4], .initialSegment, 626777157629⟩,
    ⟨[1, 5], .initialSegment, 1015536790427⟩,
    ⟨[1, 6], .initialSegment, 1142508285754⟩,
    ⟨[1, 7], .initialSegment, 1183431980723⟩,
    ⟨[2], .initialSegment, 452220292046⟩,
    ⟨[3], .initialSegment, 483122964404⟩,
    ⟨[4], .initialSegment, 498308830907⟩,
    ⟨[5], .initialSegment, 509321952028⟩,
    ⟨[6], .initialSegment, 593632097858⟩,
    ⟨[7], .initialSegment, 635345109879⟩,
    ⟨[8], .initialSegment, 655610454434⟩,
    ⟨[9], .initialSegment, 666478488580⟩,
    ⟨[10], .initialSegment, 685149134047⟩,
    ⟨[11], .initialSegment, 695566908405⟩,
    ⟨[12], .initialSegment, 722891946928⟩,
    ⟨[13], .initialSegment, 736490603374⟩,
    ⟨[14], .initialSegment, 749090934552⟩,
    ⟨[15], .initialSegment, 784890218674⟩,
    ⟨[16], .initialSegment, 805155563229⟩,
    ⟨[17], .initialSegment, 816023597375⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 61 2 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 61 2 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 61 2 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 61) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 61 2 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 61,
      hHat (residueBoxValue 61 v / 61) ≤ ((residueBoxValue 61 v / 61).divisors.card : ℚ) →
      hHat (residueBoxValue 61 v) < ((residueBoxValue 61 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP61
end

-- Data.ResidueP67
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP67

def initialVector (r : ℕ) : ℕ :=
  if r < 67 then
    if r < 33 then
      if r < 16 then
        if r < 8 then
          if r < 4 then
            if r < 2 then
              if r < 1 then 0 else 285633385789
            else
              if r < 3 then 141774119513 else 93839888284
          else
            if r < 6 then
              if r < 5 then 69890021451 else 55536420836
            else
              if r < 7 then 45983092640 else 39174653274
        else
          if r < 12 then
            if r < 10 then
              if r < 9 then 34083454326 else 30138626651
            else
              if r < 11 then 26997696667 else 24442777024
          else
            if r < 14 then
              if r < 13 then 22328662106 else 20554879986
            else
              if r < 15 then 19049722239 else 17760663076
      else
        if r < 24 then
          if r < 20 then
            if r < 18 then
              if r < 17 then 16648371420 else 15682837435
            else
              if r < 19 then 14840790078 else 14103932252
          else
            if r < 22 then
              if r < 21 then 13457705259 else 12890407884
            else
              if r < 23 then 12392555808 else 11956410866
        else
          if r < 28 then
            if r < 26 then
              if r < 25 then 11575627823 else 11244988451
            else
              if r < 27 then 10960197849 else 10717728802
          else
            if r < 30 then
              if r < 29 then 10514700712 else 10348786669
            else
              if r < 31 then
                10218142096
              else
                if r < 32 then 10121349742 else 10057379616
    else
      if r < 50 then
        if r < 41 then
          if r < 37 then
            if r < 35 then
              if r < 34 then 10025560177 else 10025560177
            else
              if r < 36 then 10057379616 else 10121349742
          else
            if r < 39 then
              if r < 38 then 10218142096 else 10348786669
            else
              if r < 40 then 10514700712 else 10717728802
        else
          if r < 45 then
            if r < 43 then
              if r < 42 then 10960197849 else 11244988451
            else
              if r < 44 then 11575627823 else 11956410866
          else
            if r < 47 then
              if r < 46 then 12392555808 else 12890407884
            else
              if r < 48 then
                13457705259
              else
                if r < 49 then 14103932252 else 14840790078
      else
        if r < 58 then
          if r < 54 then
            if r < 52 then
              if r < 51 then 15682837435 else 16648371420
            else
              if r < 53 then 17760663076 else 19049722239
          else
            if r < 56 then
              if r < 55 then 20554879986 else 22328662106
            else
              if r < 57 then 24442777024 else 26997696667
        else
          if r < 62 then
            if r < 60 then
              if r < 59 then 30138626651 else 34083454326
            else
              if r < 61 then 39174653274 else 45983092640
          else
            if r < 64 then
              if r < 63 then 55536420836 else 69890021451
            else
              if r < 65 then
                93839888284
              else
                if r < 66 then 141774119513 else 285633385789
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 331616478429⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 319716840115⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 304683108028⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 312631082456⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 304683108028⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 300474175867⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 295982172458⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 306188265775⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 295982172458⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 297589796655⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 324808039063⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 355523407240⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 306188265775⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 316309615517⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 331616478429⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 356059255453⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 324808039063⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 339648829141⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 373732283467⟩,
    ⟨[0, 0, 1], .initialSegment, 341169806625⟩,
    ⟨[0, 0, 2], .initialSegment, 352414795076⟩,
    ⟨[0, 0, 3], .initialSegment, 385970989753⟩,
    ⟨[0, 0, 4], .initialSegment, 442035120277⟩,
    ⟨[0, 1], .initialSegment, 379473274073⟩,
    ⟨[0, 2], .initialSegment, 409611900724⟩,
    ⟨[0, 3], .initialSegment, 422004456532⟩,
    ⟨[0, 4], .initialSegment, 465162913793⟩,
    ⟨[0, 5], .initialSegment, 495301540444⟩,
    ⟨[0, 6], .initialSegment, 510821995942⟩,
    ⟨[0, 7], .initialSegment, 540960622593⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 495719260048⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 478139331048⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 456971928253⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 467862907228⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 456971928253⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 456128366227⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 476800300672⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 493065275880⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 476800300672⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 531304773202⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 485631880815⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 531380981079⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 493065275880⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 562819851037⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 495719260048⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 561377030626⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 485631880815⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 510594020635⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 561325846381⟩,
    ⟨[1, 0, 1], .initialSegment, 509941622805⟩,
    ⟨[1, 0, 2], .initialSegment, 541214231593⟩,
    ⟨[1, 0, 3], .initialSegment, 591946057339⟩,
    ⟨[1, 0, 4], .initialSegment, 677213725932⟩,
    ⟨[1, 1], .initialSegment, 567230486226⟩,
    ⟨[1, 2], .initialSegment, 612209902955⟩,
    ⟨[1, 3], .initialSegment, 643482511743⟩,
    ⟨[1, 4], .initialSegment, 702092375575⟩,
    ⟨[1, 5], .initialSegment, 747071792304⟩,
    ⟨[1, 6], .initialSegment, 778503761396⟩,
    ⟨[1, 7], .initialSegment, 823483178125⟩,
    ⟨[2], .initialSegment, 497297526753⟩,
    ⟨[3], .initialSegment, 531380981079⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 67 2 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[4], .initialSegment, 548029352499⟩,
    ⟨[5], .initialSegment, 558086732115⟩,
    ⟨[6], .initialSegment, 651926620399⟩,
    ⟨[7], .initialSegment, 697909713039⟩,
    ⟨[8], .initialSegment, 720238375145⟩,
    ⟨[9], .initialSegment, 731814002968⟩,
    ⟨[10], .initialSegment, 745946772757⟩,
    ⟨[11], .initialSegment, 757522400580⟩,
    ⟨[12], .initialSegment, 786405348540⟩,
    ⟨[13], .initialSegment, 801246138618⟩,
    ⟨[14], .initialSegment, 812113746152⟩,
    ⟨[15], .initialSegment, 866903909196⟩,
    ⟨[16], .initialSegment, 893901605863⟩,
    ⟨[17], .initialSegment, 907359311122⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 67 2 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 67 2 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 67 2 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 67) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 67 2 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 67,
      hHat (residueBoxValue 67 v / 67) ≤ ((residueBoxValue 67 v / 67).divisors.card : ℚ) →
      hHat (residueBoxValue 67 v) < ((residueBoxValue 67 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP67
end

-- Data.ResidueP71
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP71

def initialVector (r : ℕ) : ℕ :=
  if r < 71 then
    if r < 35 then
      if r < 17 then
        if r < 8 then
          if r < 4 then
            if r < 2 then
              if r < 1 then 0 else 296414100124
            else
              if r < 3 then 144005896233 else 93247108662
          else
            if r < 6 then
              if r < 5 then 67902150906 else 52723977445
            else
              if r < 7 then 42630303625 else 35443067203
        else
          if r < 12 then
            if r < 10 then
              if r < 9 then 30073292899 else 25916048288
            else
              if r < 11 then 22608426242 else 19919537814
          else
            if r < 14 then
              if r < 13 then 17695507970 else 15829859643
            else
              if r < 15 then
                14246589605
              else
                if r < 16 then 12890015041 else 11718427853
      else
        if r < 26 then
          if r < 21 then
            if r < 19 then
              if r < 18 then 10699989440 else 9809993506
            else
              if r < 20 then 9028995068 else 8341500293
          else
            if r < 23 then
              if r < 22 then 7735031641 else 7199448963
            else
              if r < 24 then
                6726447957
              else
                if r < 25 then 6309185146 else 5941993949
        else
          if r < 30 then
            if r < 28 then
              if r < 27 then 5620166640 else 5339786859
            else
              if r < 29 then 5097598333 else 4890902920
          else
            if r < 32 then
              if r < 31 then 4717480379 else 4575525748
            else
              if r < 33 then
                4463599857
              else
                if r < 34 then 4380592763 else 4325694498
    else
      if r < 53 then
        if r < 44 then
          if r < 39 then
            if r < 37 then
              if r < 36 then 4298376112 else 4298376112
            else
              if r < 38 then 4325694498 else 4380592763
          else
            if r < 41 then
              if r < 40 then 4463599857 else 4575525748
            else
              if r < 42 then
                4717480379
              else
                if r < 43 then 4890902920 else 5097598333
        else
          if r < 48 then
            if r < 46 then
              if r < 45 then 5339786859 else 5620166640
            else
              if r < 47 then 5941993949 else 6309185146
          else
            if r < 50 then
              if r < 49 then 6726447957 else 7199448963
            else
              if r < 51 then
                7735031641
              else
                if r < 52 then 8341500293 else 9028995068
      else
        if r < 62 then
          if r < 57 then
            if r < 55 then
              if r < 54 then 9809993506 else 10699989440
            else
              if r < 56 then 11718427853 else 12890015041
          else
            if r < 59 then
              if r < 58 then 14246589605 else 15829859643
            else
              if r < 60 then
                17695507970
              else
                if r < 61 then 19919537814 else 22608426242
        else
          if r < 66 then
            if r < 64 then
              if r < 63 then 25916048288 else 30073292899
            else
              if r < 65 then 35443067203 else 42630303625
          else
            if r < 68 then
              if r < 67 then 52723977445 else 67902150906
            else
              if r < 69 then
                93247108662
              else
                if r < 70 then 144005896233 else 296414100124
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 364316251030⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 331857167327⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 339044403749⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 364316251030⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 389661208786⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 301511698457⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 302034266764⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 303140548081⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 308132527977⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 303613549087⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 303140548081⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 309304115165⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 307114089564⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 316333637938⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 332163497581⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 316333637938⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 332163497581⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 331857167327⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 354465593569⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 366543732911⟩,
    ⟨[0, 0, 1], .initialSegment, 349138077569⟩,
    ⟨[0, 0, 2], .initialSegment, 363384667174⟩,
    ⟨[0, 0, 3], .initialSegment, 374084656614⟩,
    ⟨[0, 0, 4], .initialSegment, 380026650563⟩,
    ⟨[0, 1], .initialSegment, 389661208786⟩,
    ⟨[0, 2], .initialSegment, 415577257074⟩,
    ⟨[0, 3], .initialSegment, 426043686831⟩,
    ⟨[0, 4], .initialSegment, 451959735119⟩,
    ⟨[0, 5], .initialSegment, 469221785675⟩,
    ⟨[0, 6], .initialSegment, 495137833963⟩,
    ⟨[0, 7], .initialSegment, 500758000603⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 538395440162⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 490109653165⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 500745807952⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 538395440162⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 576297408644⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 497524566565⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 465057014550⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 537992799517⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 470911570393⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 461140758920⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 537992799517⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 458027491777⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 455445680295⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 467538983134⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 488989009417⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 467538983134⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 488989009417⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 490109653165⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 521059579700⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 552416497050⟩,
    ⟨[1, 0, 1], .initialSegment, 515752400044⟩,
    ⟨[1, 0, 2], .initialSegment, 535096587982⟩,
    ⟨[1, 0, 3], .initialSegment, 550122271920⟩,
    ⟨[1, 0, 4], .initialSegment, 563799297510⟩,
    ⟨[1, 1], .initialSegment, 576297408644⟩,
    ⟨[1, 2], .initialSegment, 612023450438⟩,
    ⟨[1, 3], .initialSegment, 631124762499⟩,
    ⟨[1, 4], .initialSegment, 666850804293⟩,
    ⟨[1, 5], .initialSegment, 693440353868⟩,
    ⟨[1, 6], .initialSegment, 729166395662⟩,
    ⟨[1, 7], .initialSegment, 745206171961⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 71 1 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[2], .initialSegment, 508322147263⟩,
    ⟨[3], .initialSegment, 538395440162⟩,
    ⟨[4], .initialSegment, 550113868015⟩,
    ⟨[5], .initialSegment, 554577467872⟩,
    ⟨[6], .initialSegment, 590020535075⟩,
    ⟨[7], .initialSegment, 604267124680⟩,
    ⟨[8], .initialSegment, 609364723013⟩,
    ⟨[9], .initialSegment, 636595994897⟩,
    ⟨[10], .initialSegment, 666669287796⟩,
    ⟨[11], .initialSegment, 678387715649⟩,
    ⟨[12], .initialSegment, 682851315506⟩,
    ⟨[13], .initialSegment, 718294382709⟩,
    ⟨[14], .initialSegment, 732540972314⟩,
    ⟨[15], .initialSegment, 737638570647⟩,
    ⟨[16], .initialSegment, 767703784669⟩,
    ⟨[17], .initialSegment, 810334088294⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 71 1 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 71 1 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 71 1 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 71) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 71 1 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 71,
      hHat (residueBoxValue 71 v / 71) ≤ ((residueBoxValue 71 v / 71).divisors.card : ℚ) →
      hHat (residueBoxValue 71 v) < ((residueBoxValue 71 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP71
end

-- Data.ResidueP73
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP73

def initialVector (r : ℕ) : ℕ :=
  if r < 73 then
    if r < 36 then
      if r < 18 then
        if r < 9 then
          if r < 4 then
            if r < 2 then
              if r < 1 then 0 else 305002330372
            else
              if r < 3 then 148297356770 else 96105006378
          else
            if r < 6 then
              if r < 5 then 70042202183 else 54432394424
            else
              if r < 7 then
                44050124841
              else
                if r < 8 then 36655965572 else 31130253348
        else
          if r < 13 then
            if r < 11 then
              if r < 10 then 26851002181 else 23445067607
            else
              if r < 12 then 20675040632 else 18382694778
          else
            if r < 15 then
              if r < 14 then 16458535009 else 14824396867
            else
              if r < 16 then
                13423007107
              else
                if r < 17 then 12211458592 else 11156989725
      else
        if r < 27 then
          if r < 22 then
            if r < 20 then
              if r < 19 then 10234169642 else 9422974151
            else
              if r < 21 then 8707438444 else 8074695906
          else
            if r < 24 then
              if r < 23 then 7514278921 else 7017603127
            else
              if r < 25 then
                6577581757
              else
                if r < 26 then 6188332106 else 5844951421
        else
          if r < 31 then
            if r < 29 then
              if r < 28 then 5543343526 else 5280082896
            else
              if r < 30 then 5052308807 else 4857641386
          else
            if r < 33 then
              if r < 32 then 4694115692 else 4560129156
            else
              if r < 34 then
                4454401796
              else
                if r < 35 then 4375943367 else 4324031096
    else
      if r < 54 then
        if r < 45 then
          if r < 40 then
            if r < 38 then
              if r < 37 then 4298191870 else 4298191870
            else
              if r < 39 then 4324031096 else 4375943367
          else
            if r < 42 then
              if r < 41 then 4454401796 else 4560129156
            else
              if r < 43 then
                4694115692
              else
                if r < 44 then 4857641386 else 5052308807
        else
          if r < 49 then
            if r < 47 then
              if r < 46 then 5280082896 else 5543343526
            else
              if r < 48 then 5844951421 else 6188332106
          else
            if r < 51 then
              if r < 50 then 6577581757 else 7017603127
            else
              if r < 52 then
                7514278921
              else
                if r < 53 then 8074695906 else 8707438444
      else
        if r < 63 then
          if r < 58 then
            if r < 56 then
              if r < 55 then 9422974151 else 10234169642
            else
              if r < 57 then 11156989725 else 12211458592
          else
            if r < 60 then
              if r < 59 then 13423007107 else 14824396867
            else
              if r < 61 then
                16458535009
              else
                if r < 62 then 18382694778 else 20675040632
        else
          if r < 68 then
            if r < 65 then
              if r < 64 then 23445067607 else 26851002181
            else
              if r < 66 then
                31130253348
              else
                if r < 67 then 36655965572 else 44050124841
          else
            if r < 70 then
              if r < 69 then 54432394424 else 70042202183
            else
              if r < 71 then
                96105006378
              else
                if r < 72 then 148297356770 else 305002330372
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 349052455213⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 349052455213⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 319826727239⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 325677371004⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 319826727239⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 316159320097⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 317213788964⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], .kernel, 309300522242⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 762600209384⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 515732506761⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 515732506761⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 473404166905⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 481489006695⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 473404166905⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 474615863537⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 484710818479⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 309696446064⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 359434724796⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 314425304523⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 314425304523⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 316159320097⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 321460865381⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 328478468508⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 325677371004⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 334384809448⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 341658295944⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 409182032656⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 445837998228⟩,
    ⟨[0, 0, 1], .initialSegment, 359434724796⟩,
    ⟨[0, 0, 2], .initialSegment, 365623056902⟩,
    ⟨[0, 0, 3], .initialSegment, 373697752808⟩,
    ⟨[0, 0, 4], .initialSegment, 405467030271⟩,
    ⟨[0, 1], .initialSegment, 401107336750⟩,
    ⟨[0, 2], .initialSegment, 427958338931⟩,
    ⟨[0, 3], .initialSegment, 438815171855⟩,
    ⟨[0, 4], .initialSegment, 465666174036⟩,
    ⟨[0, 5], .initialSegment, 471209517562⟩,
    ⟨[0, 6], .initialSegment, 776211847934⟩,
    ⟨[0, 7], .initialSegment, 872316854312⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 762600209384⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 515732506761⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 515732506761⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 473404166905⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 481489006695⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 473404166905⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 474615863537⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 484710818479⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 762600209384⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 494410054510⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 531177149173⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 467046692389⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 467046692389⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 474615863537⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 475603173572⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 492040246193⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 481489006695⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 566890564856⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 504780049581⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 606223629959⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 657703992398⟩,
    ⟨[1, 0, 1], .initialSegment, 531177149173⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 73 1 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[1, 0, 2], .initialSegment, 572204040530⟩,
    ⟨[1, 0, 3], .initialSegment, 650081502561⟩,
    ⟨[1, 0, 4], .initialSegment, 701561865000⟩,
    ⟨[1, 1], .initialSegment, 593454818361⟩,
    ⟨[1, 2], .initialSegment, 630539990184⟩,
    ⟨[1, 3], .initialSegment, 649562444164⟩,
    ⟨[1, 4], .initialSegment, 688848019801⟩,
    ⟨[1, 5], .initialSegment, 701613933664⟩,
    ⟨[1, 6], .initialSegment, 1154913620806⟩,
    ⟨[1, 7], .initialSegment, 1295068752025⟩,
    ⟨[2], .initialSegment, 523341889325⟩,
    ⟨[3], .initialSegment, 554472142673⟩,
    ⟨[4], .initialSegment, 566683601265⟩,
    ⟨[5], .initialSegment, 571243730421⟩,
    ⟨[6], .initialSegment, 598094732602⟩,
    ⟨[7], .initialSegment, 608328902244⟩,
    ⟨[8], .initialSegment, 612627094114⟩,
    ⟨[9], .initialSegment, 917629424486⟩,
    ⟨[10], .initialSegment, 1065926781256⟩,
    ⟨[11], .initialSegment, 1135968983439⟩,
    ⟨[12], .initialSegment, 1167099236787⟩,
    ⟨[13], .initialSegment, 1179310695379⟩,
    ⟨[14], .initialSegment, 1183870824535⟩,
    ⟨[15], .initialSegment, 1210721826716⟩,
    ⟨[16], .initialSegment, 1220955996358⟩,
    ⟨[17], .initialSegment, 1225254188228⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 73 1 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 73 1 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 73 1 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 73) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 73 1 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 73,
      hHat (residueBoxValue 73 v / 73) ≤ ((residueBoxValue 73 v / 73).divisors.card : ℚ) →
      hHat (residueBoxValue 73 v) < ((residueBoxValue 73 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP73
end

-- Data.ResidueP79
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP79

def initialVector (r : ℕ) : ℕ :=
  if r < 79 then
    if r < 39 then
      if r < 19 then
        if r < 9 then
          if r < 4 then
            if r < 2 then
              if r < 1 then 0 else 330767545532
            else
              if r < 3 then 161172831267 else 104680409138
          else
            if r < 6 then
              if r < 5 then 76464734457 else 59560749273
            else
              if r < 7 then
                48313479220
              else
                if r < 8 then 40299405511 else 34306807502
        else
          if r < 14 then
            if r < 11 then
              if r < 10 then 29662544047 else 25962766119
            else
              if r < 12 then
                22950513815
              else
                if r < 13 then 20454514740 else 18356229789
          else
            if r < 16 then
              if r < 15 then 16571022233 else 15036859534
            else
              if r < 17 then
                13707251851
              else
                if r < 18 then 12546683549 else 11527567117
      else
        if r < 29 then
          if r < 24 then
            if r < 21 then
              if r < 20 then 10628160412 else 9831107371
            else
              if r < 22 then
                9122397818
              else
                if r < 23 then 8490609301 else 7926348878
          else
            if r < 26 then
              if r < 25 then 7421833706 else 6970572908
            else
              if r < 27 then
                6567123463
              else
                if r < 28 then 6206900764 else 5886030256
        else
          if r < 34 then
            if r < 31 then
              if r < 30 then 5601229805 else 5349717821
            else
              if r < 32 then
                5129137813
              else
                if r < 33 then 4937498981 else 4773129132
          else
            if r < 36 then
              if r < 35 then 4634634706 else 4520871546
            else
              if r < 37 then
                4430919223
              else
                if r < 38 then 4364062787 else 4319777836
    else
      if r < 59 then
        if r < 49 then
          if r < 44 then
            if r < 41 then
              if r < 40 then 4297720562 else 4297720562
            else
              if r < 42 then
                4319777836
              else
                if r < 43 then 4364062787 else 4430919223
          else
            if r < 46 then
              if r < 45 then 4520871546 else 4634634706
            else
              if r < 47 then
                4773129132
              else
                if r < 48 then 4937498981 else 5129137813
        else
          if r < 54 then
            if r < 51 then
              if r < 50 then 5349717821 else 5601229805
            else
              if r < 52 then
                5886030256
              else
                if r < 53 then 6206900764 else 6567123463
          else
            if r < 56 then
              if r < 55 then 6970572908 else 7421833706
            else
              if r < 57 then
                7926348878
              else
                if r < 58 then 8490609301 else 9122397818
      else
        if r < 69 then
          if r < 64 then
            if r < 61 then
              if r < 60 then 9831107371 else 10628160412
            else
              if r < 62 then
                11527567117
              else
                if r < 63 then 12546683549 else 13707251851
          else
            if r < 66 then
              if r < 65 then 15036859534 else 16571022233
            else
              if r < 67 then
                18356229789
              else
                if r < 68 then 20454514740 else 22950513815
        else
          if r < 74 then
            if r < 71 then
              if r < 70 then 25962766119 else 29662544047
            else
              if r < 72 then
                34306807502
              else
                if r < 73 then 40299405511 else 48313479220
          else
            if r < 76 then
              if r < 75 then 59560749273 else 76464734457
            else
              if r < 77 then
                104680409138
              else
                if r < 78 then 161172831267 else 330767545532
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 379081024752⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 365074353034⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 351222060272⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 342295112649⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 407232279989⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 435447954670⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 335705044513⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 353718059347⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 336974446296⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 335705044513⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 336653575788⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 336368775337⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 338693894410⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 341395705944⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 347338567765⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 379081024752⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 397437254541⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 353718059347⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 358148978570⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 371066951043⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 376416668864⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 382623569628⟩,
    ⟨[0, 0, 1], .initialSegment, 390328294805⟩,
    ⟨[0, 0, 2], .initialSegment, 404035546656⟩,
    ⟨[0, 0, 3], .initialSegment, 414663707068⟩,
    ⟨[0, 0, 4], .initialSegment, 442371402356⟩,
    ⟨[0, 1], .initialSegment, 435447954670⟩,
    ⟨[0, 2], .initialSegment, 465110498717⟩,
    ⟨[0, 3], .initialSegment, 471677622180⟩,
    ⟨[0, 4], .initialSegment, 632490230748⟩,
    ⟨[0, 5], .initialSegment, 680803709968⟩,
    ⟨[0, 6], .initialSegment, 692331277085⟩,
    ⟨[0, 7], .initialSegment, 699301849993⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 560708370759⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 539954436152⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 519816725245⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 507898863139⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 602711918758⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 644934265157⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 555865188859⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 536670701533⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 600940563773⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 555865188859⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 509616198161⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 507918255032⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 504639854809⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 506888315047⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 514397429288⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 560708370759⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 605438695493⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 536670701533⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 587306311975⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 548810804543⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 576395953064⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 643249339917⟩,
    ⟨[1, 0, 1], .initialSegment, 577463892191⟩,
    ⟨[1, 0, 2], .initialSegment, 596108643023⟩,
    ⟨[1, 0, 3], .initialSegment, 613165053825⟩,
    ⟨[1, 0, 4], .initialSegment, 670035481569⟩,
    ⟨[1, 1], .initialSegment, 644934265157⟩,
    ⟨[1, 2], .initialSegment, 686124376321⟩,
    ⟨[1, 3], .initialSegment, 699301849993⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 79 1 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[1, 4], .initialSegment, 982963269687⟩,
    ⟨[1, 5], .initialSegment, 1135957158045⟩,
    ⟨[1, 6], .initialSegment, 1177147269209⟩,
    ⟨[1, 7], .initialSegment, 1202070622461⟩,
    ⟨[2], .initialSegment, 568405111256⟩,
    ⟨[3], .initialSegment, 602711918758⟩,
    ⟨[4], .initialSegment, 616419170609⟩,
    ⟨[5], .initialSegment, 621356669590⟩,
    ⟨[6], .initialSegment, 668057454581⟩,
    ⟨[7], .initialSegment, 702364262083⟩,
    ⟨[8], .initialSegment, 716071513934⟩,
    ⟨[9], .initialSegment, 721009012915⟩,
    ⟨[10], .initialSegment, 761371594331⟩,
    ⟨[11], .initialSegment, 809685073551⟩,
    ⟨[12], .initialSegment, 830139588291⟩,
    ⟨[13], .initialSegment, 837561421997⟩,
    ⟨[14], .initialSegment, 861023937656⟩,
    ⟨[15], .initialSegment, 909337416876⟩,
    ⟨[16], .initialSegment, 929791931616⟩,
    ⟨[17], .initialSegment, 937213765322⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 79 1 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 79 1 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 79 1 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 79) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 79 1 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 79,
      hHat (residueBoxValue 79 v / 79) ≤ ((residueBoxValue 79 v / 79).divisors.card : ℚ) →
      hHat (residueBoxValue 79 v) < ((residueBoxValue 79 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP79
end

-- Data.ResidueP83
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP83

def initialVector (r : ℕ) : ℕ :=
  if r < 83 then
    if r < 41 then
      if r < 20 then
        if r < 10 then
          if r < 5 then
            if r < 2 then
              if r < 1 then 0 else 347944728630
            else
              if r < 3 then
                169757256800
              else
                if r < 4 then 110398555326 else 80748103529
          else
            if r < 7 then
              if r < 6 then 62981841064 else 51158452552
            else
              if r < 8 then
                42731695367
              else
                if r < 9 then 36428480981 else 31541569216
        else
          if r < 15 then
            if r < 12 then
              if r < 11 then 27646645729 else 24473721563
            else
              if r < 13 then
                21842832632
              else
                if r < 14 then 19629416520 else 17744528518
          else
            if r < 17 then
              if r < 16 then 16122970466 else 14715872130
            else
              if r < 18 then
                13485891229
              else
                if r < 19 then 12404012457 else 11447359437
      else
        if r < 30 then
          if r < 25 then
            if r < 22 then
              if r < 21 then 10597661462 else 9840159472
            else
              if r < 23 then
                9162810333
              else
                if r < 24 then 8555699446 else 8010599353
          else
            if r < 27 then
              if r < 26 then 7520635911 else 7080030494
            else
              if r < 28 then
                6683900876
              else
                if r < 29 then 6328104527 else 6009114611
        else
          if r < 35 then
            if r < 32 then
              if r < 31 then 5723921880 else 5469955326
            else
              if r < 33 then
                5245018354
              else
                if r < 34 then 5047237405 else 4875019958
          else
            if r < 38 then
              if r < 36 then
                4727020666
              else
                if r < 37 then 4602113385 else 4499369511
            else
              if r < 39 then
                4418039554
              else
                if r < 40 then 4357539775 else 4317441064
    else
      if r < 62 then
        if r < 51 then
          if r < 46 then
            if r < 43 then
              if r < 42 then 4297461553 else 4297461553
            else
              if r < 44 then
                4317441064
              else
                if r < 45 then 4357539775 else 4418039554
          else
            if r < 48 then
              if r < 47 then 4499369511 else 4602113385
            else
              if r < 49 then
                4727020666
              else
                if r < 50 then 4875019958 else 5047237405
        else
          if r < 56 then
            if r < 53 then
              if r < 52 then 5245018354 else 5469955326
            else
              if r < 54 then
                5723921880
              else
                if r < 55 then 6009114611 else 6328104527
          else
            if r < 59 then
              if r < 57 then
                6683900876
              else
                if r < 58 then 7080030494 else 7520635911
            else
              if r < 60 then
                8010599353
              else
                if r < 61 then 8555699446 else 9162810333
      else
        if r < 72 then
          if r < 67 then
            if r < 64 then
              if r < 63 then 9840159472 else 10597661462
            else
              if r < 65 then
                11447359437
              else
                if r < 66 then 12404012457 else 13485891229
          else
            if r < 69 then
              if r < 68 then 14715872130 else 16122970466
            else
              if r < 70 then
                17744528518
              else
                if r < 71 then 19629416520 else 21842832632
        else
          if r < 77 then
            if r < 74 then
              if r < 73 then 24473721563 else 27646645729
            else
              if r < 75 then
                31541569216
              else
                if r < 76 then 36428480981 else 42731695367
          else
            if r < 80 then
              if r < 78 then
                51158452552
              else
                if r < 79 then 62981841064 else 80748103529
            else
              if r < 81 then
                110398555326
              else
                if r < 82 then 169757256800 else 347944728630
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 428692832159⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 375591374359⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 390676423997⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 362660600760⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 357107538963⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 355955327983⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 353668650510⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 353668650510⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 354628629506⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], .kernel, 352242190183⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 634878569940⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 555946292621⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 578178209315⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], .initialSegment, 537662875914⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], .initialSegment, 538699975854⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], .initialSegment, 564851720351⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], .initialSegment, 546777820378⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], .initialSegment, 546777820378⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], .initialSegment, 632417981820⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 379486297846⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 384373209611⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 358542390092⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 360348741087⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 359392088067⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 361430619859⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 367574145150⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 477972700476⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 372418450193⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 388541420659⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 390676423997⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 412519256629⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 421682066962⟩,
    ⟨[0, 0, 1], .initialSegment, 410926569694⟩,
    ⟨[0, 0, 2], .initialSegment, 418447205605⟩,
    ⟨[0, 0, 3], .initialSegment, 550395868564⟩,
    ⟨[0, 0, 4], .initialSegment, 613377709628⟩,
    ⟨[0, 1], .initialSegment, 458343283956⟩,
    ⟨[0, 2], .initialSegment, 489884853172⟩,
    ⟨[0, 3], .initialSegment, 496568754048⟩,
    ⟨[0, 4], .initialSegment, 666326010848⟩,
    ⟨[0, 5], .initialSegment, 717484463400⟩,
    ⟨[0, 6], .initialSegment, 729888475857⟩,
    ⟨[0, 7], .initialSegment, 736216580384⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 634878569940⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 555946292621⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 578178209315⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 537662875914⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 538699975854⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 564851720351⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 546777820378⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 546777820378⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 632417981820⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 869944175613⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 561647567103⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 568846338541⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 532617087956⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 534708111272⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 542058422616⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 585041366269⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 544411432444⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 705968440322⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 551338517326⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 83 1 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[1, 0, 0, 0, 2], .initialSegment, 598488252247⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 578178209315⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 608031641300⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 632812731635⟩,
    ⟨[1, 0, 1], .initialSegment, 608330472223⟩,
    ⟨[1, 0, 2], .initialSegment, 626863600857⟩,
    ⟨[1, 0, 3], .initialSegment, 973140535722⟩,
    ⟨[1, 0, 4], .initialSegment, 1040479916561⟩,
    ⟨[1, 1], .initialSegment, 679258993308⟩,
    ⟨[1, 2], .initialSegment, 723204574981⟩,
    ⟨[1, 3], .initialSegment, 736216580384⟩,
    ⟨[1, 4], .initialSegment, 1033713116133⟩,
    ⟨[1, 5], .initialSegment, 1195270124011⟩,
    ⟨[1, 6], .initialSegment, 1239215705684⟩,
    ⟨[1, 7], .initialSegment, 1263288338729⟩,
    ⟨[2], .initialSegment, 598450088959⟩,
    ⟨[3], .initialSegment, 634878569940⟩,
    ⟨[4], .initialSegment, 649594442070⟩,
    ⟨[5], .initialSegment, 654839460424⟩,
    ⟨[6], .initialSegment, 666286819861⟩,
    ⟨[7], .initialSegment, 670704859415⟩,
    ⟨[8], .initialSegment, 713436554782⟩,
    ⟨[9], .initialSegment, 731181083300⟩,
    ⟨[10], .initialSegment, 737509187827⟩,
    ⟨[11], .initialSegment, 760156469324⟩,
    ⟨[12], .initialSegment, 840904572853⟩,
    ⟨[13], .initialSegment, 877333053834⟩,
    ⟨[14], .initialSegment, 892048925964⟩,
    ⟨[15], .initialSegment, 897293944318⟩,
    ⟨[16], .initialSegment, 946448162172⟩,
    ⟨[17], .initialSegment, 982876643153⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 83 1 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 83 1 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 83 1 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 83) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 83 1 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 83,
      hHat (residueBoxValue 83 v / 83) ≤ ((residueBoxValue 83 v / 83).divisors.card : ℚ) →
      hHat (residueBoxValue 83 v) < ((residueBoxValue 83 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP83
end

-- Data.ResidueP89
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP89

def initialVector (r : ℕ) : ℕ :=
  if r < 89 then
    if r < 44 then
      if r < 22 then
        if r < 11 then
          if r < 5 then
            if r < 2 then
              if r < 1 then 0 else 373710961239
            else
              if r < 3 then
                182634845033
              else
                if r < 4 then 118977253095 else 87175203940
          else
            if r < 8 then
              if r < 6 then
                68116136248
              else
                if r < 7 then 55429226565 else 46384150335
            else
              if r < 9 then
                39615770912
              else
                if r < 10 then 34365703721 else 30178941157
        else
          if r < 16 then
            if r < 13 then
              if r < 12 then 26765955985 else 23933751883
            else
              if r < 14 then
                21548737804
              else
                if r < 15 then 19515513402 else 17764139629
          else
            if r < 19 then
              if r < 17 then
                16242183737
              else
                if r < 18 then 14909572052 else 13735157689
            else
              if r < 20 then
                12694373355
              else
                if r < 21 then 11767587964 else 10938932905
      else
        if r < 33 then
          if r < 27 then
            if r < 24 then
              if r < 23 then 10195448265 else 9526452620
            else
              if r < 25 then
                8923069911
              else
                if r < 26 then 8377870596 else 7884595127
          else
            if r < 30 then
              if r < 28 then
                7437939282
              else
                if r < 29 then 7033386222 else 6667072902
            else
              if r < 31 then
                6335683449
              else
                if r < 32 then 6036364078 else 5766652960
        else
          if r < 38 then
            if r < 35 then
              if r < 34 then 5524425042 else 5307844699
            else
              if r < 36 then
                5115328888
              else
                if r < 37 then 4945515375 else 4797237459
          else
            if r < 41 then
              if r < 39 then
                4669502790
              else
                if r < 40 then 4561475569 else 4472463465
            else
              if r < 42 then
                4401905066
              else
                if r < 43 then 4349361602 else 4314509736
    else
      if r < 66 then
        if r < 55 then
          if r < 49 then
            if r < 46 then
              if r < 45 then 4297136580 else 4297136580
            else
              if r < 47 then
                4314509736
              else
                if r < 48 then 4349361602 else 4401905066
          else
            if r < 52 then
              if r < 50 then
                4472463465
              else
                if r < 51 then 4561475569 else 4669502790
            else
              if r < 53 then
                4797237459
              else
                if r < 54 then 4945515375 else 5115328888
        else
          if r < 60 then
            if r < 57 then
              if r < 56 then 5307844699 else 5524425042
            else
              if r < 58 then
                5766652960
              else
                if r < 59 then 6036364078 else 6335683449
          else
            if r < 63 then
              if r < 61 then
                6667072902
              else
                if r < 62 then 7033386222 else 7437939282
            else
              if r < 64 then
                7884595127
              else
                if r < 65 then 8377870596 else 8923069911
      else
        if r < 77 then
          if r < 71 then
            if r < 68 then
              if r < 67 then 9526452620 else 10195448265
            else
              if r < 69 then
                10938932905
              else
                if r < 70 then 11767587964 else 12694373355
          else
            if r < 74 then
              if r < 72 then
                13735157689
              else
                if r < 73 then 14909572052 else 16242183737
            else
              if r < 75 then
                17764139629
              else
                if r < 76 then 19515513402 else 21548737804
        else
          if r < 83 then
            if r < 80 then
              if r < 78 then
                23933751883
              else
                if r < 79 then 26765955985 else 30178941157
            else
              if r < 81 then
                34365703721
              else
                if r < 82 then 39615770912 else 46384150335
          else
            if r < 86 then
              if r < 84 then
                55429226565
              else
                if r < 85 then 68116136248 else 87175203940
            else
              if r < 87 then
                118977253095
              else
                if r < 88 then 182634845033 else 373710961239
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 429140187804⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 408076664960⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 389953144976⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 441827097487⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 460886165179⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 380744347461⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 492688214334⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 378656476614⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 378656476614⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 380378034141⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 395259699043⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 397644713122⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 383237413859⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 380378034141⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 383237413859⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 393226474641⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 388620533291⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 395259699043⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 429625402764⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 413326732151⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 440092688136⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 420095111574⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 424764614364⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 446116312843⟩,
    ⟨[0, 0, 1], .initialSegment, 441827097487⟩,
    ⟨[0, 0, 2], .initialSegment, 455562255176⟩,
    ⟨[0, 0, 3], .initialSegment, 463940125772⟩,
    ⟨[0, 0, 4], .initialSegment, 637785328491⟩,
    ⟨[0, 1], .initialSegment, 492688214334⟩,
    ⟨[0, 2], .initialSegment, 527053918055⟩,
    ⟨[0, 3], .initialSegment, 534491857337⟩,
    ⟨[0, 4], .initialSegment, 574107628249⟩,
    ⟨[0, 5], .initialSegment, 583030698160⟩,
    ⟨[0, 6], .initialSegment, 610622252855⟩,
    ⟨[0, 7], .initialSegment, 619545322766⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 635708784720⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 604446667682⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 587673237826⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 654640883677⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 683136781124⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 574155508515⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 730752285932⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 628811304122⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 628811304122⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 679637569103⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 607131861673⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 589202628066⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 570186768628⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 679637569103⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 570186768628⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 582894705896⟩,
    ⟨[1, 0, 0, 0, 0, 0, 1], .initialSegment, 576563223023⟩,
    ⟨[1, 0, 0, 0, 0, 1], .initialSegment, 607131861673⟩,
    ⟨[1, 0, 0, 0, 0, 2], .initialSegment, 649078390794⟩,
    ⟨[1, 0, 0, 0, 1], .initialSegment, 612203760921⟩,
    ⟨[1, 0, 0, 0, 2], .initialSegment, 649165165171⟩,
    ⟨[1, 0, 0, 1], .initialSegment, 622245470009⟩,
    ⟨[1, 0, 0, 2], .initialSegment, 661083637195⟩,
    ⟨[1, 0, 0, 3], .initialSegment, 690516970126⟩,
    ⟨[1, 0, 1], .initialSegment, 654640883677⟩,
    ⟨[1, 0, 2], .initialSegment, 673321556741⟩,
    ⟨[1, 0, 3], .initialSegment, 687466080297⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 89 1 4294967296 initialVector) = true := by
  decide +kernel

private def block1 : List ResidueTerminal :=
  [
    ⟨[1, 0, 4], .initialSegment, 1039644598561⟩,
    ⟨[1, 1], .initialSegment, 730752285932⟩,
    ⟨[1, 2], .initialSegment, 778853147342⟩,
    ⟨[1, 3], .initialSegment, 791855903693⟩,
    ⟨[1, 4], .initialSegment, 847264370161⟩,
    ⟨[1, 5], .initialSegment, 860589345138⟩,
    ⟨[1, 6], .initialSegment, 902213655633⟩,
    ⟨[1, 7], .initialSegment, 917264533295⟩,
    ⟨[2], .initialSegment, 643521010212⟩,
    ⟨[3], .initialSegment, 683136781124⟩,
    ⟨[4], .initialSegment, 699378964861⟩,
    ⟨[5], .initialSegment, 705145617821⟩,
    ⟨[6], .initialSegment, 724395321954⟩,
    ⟨[7], .initialSegment, 740637505691⟩,
    ⟨[8], .initialSegment, 746404158651⟩,
    ⟨[9], .initialSegment, 755046368236⟩,
    ⟨[10], .initialSegment, 759343504816⟩,
    ⟨[11], .initialSegment, 1133054466055⟩,
    ⟨[12], .initialSegment, 1315689311088⟩,
    ⟨[13], .initialSegment, 1402864515028⟩,
    ⟨[14], .initialSegment, 1442480285940⟩,
    ⟨[15], .initialSegment, 1458722469677⟩,
    ⟨[16], .initialSegment, 1464489122637⟩,
    ⟨[17], .initialSegment, 1483738826770⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked1 :
    block1.all (checkResidueTerminal 89 1 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0 ++ block1

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 89 1 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, checked1, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 89 1 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 89) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 89 1 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 89,
      hHat (residueBoxValue 89 v / 89) ≤ ((residueBoxValue 89 v / 89).divisors.card : ℚ) →
      hHat (residueBoxValue 89 v) < ((residueBoxValue 89 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP89
end

-- Data.ResidueP97
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP97

def initialVector (r : ℕ) : ℕ :=
  if r < 97 then
    if r < 48 then
      if r < 24 then
        if r < 12 then
          if r < 6 then
            if r < 3 then
              if r < 1 then
                0
              else
                if r < 2 then 418049447632 else 209751587492
            else
              if r < 4 then
                140326430011
              else
                if r < 5 then 105621025148 else 84804790034
          else
            if r < 9 then
              if r < 7 then
                70934205291
              else
                if r < 8 then 61033486489 else 53614750240
            else
              if r < 10 then
                47851404836
              else
                if r < 11 then 43247505379 else 39487460914
        else
          if r < 18 then
            if r < 15 then
              if r < 13 then
                36360889111
              else
                if r < 14 then 33722151066 else 31467230963
            else
              if r < 16 then
                29519862261
              else
                if r < 17 then 27822857640 else 26332498036
          else
            if r < 21 then
              if r < 19 then
                25014792321
              else
                if r < 20 then 23842919510 else 22795436007
            else
              if r < 22 then
                21854997242
              else
                if r < 23 then 21007426956 else 20241029374
      else
        if r < 36 then
          if r < 30 then
            if r < 27 then
              if r < 25 then
                19546073941
              else
                if r < 26 then 18914403539 else 18339133011
            else
              if r < 28 then
                17814414615
              else
                if r < 29 then 17335254500 else 16897367206
          else
            if r < 33 then
              if r < 31 then
                16497058585
              else
                if r < 32 then 16131132002 else 15796812772
            else
              if r < 34 then
                15491685401
              else
                if r < 35 then 15213643049 else 14960845044
        else
          if r < 42 then
            if r < 39 then
              if r < 37 then
                14731682447
              else
                if r < 38 then 14524748564 else 14338814890
            else
              if r < 40 then
                14172811224
              else
                if r < 41 then 14025808015 else 13897002394
          else
            if r < 45 then
              if r < 43 then
                13785707019
              else
                if r < 44 then 13691339114 else 13613413000
            else
              if r < 46 then
                13551533208
              else
                if r < 47 then 13505390017 else 13474753343
    else
      if r < 72 then
        if r < 60 then
          if r < 54 then
            if r < 51 then
              if r < 49 then
                13459472836
              else
                if r < 50 then 13459472836 else 13474753343
            else
              if r < 52 then
                13505390017
              else
                if r < 53 then 13551533208 else 13613413000
          else
            if r < 57 then
              if r < 55 then
                13691339114
              else
                if r < 56 then 13785707019 else 13897002394
            else
              if r < 58 then
                14025808015
              else
                if r < 59 then 14172811224 else 14338814890
        else
          if r < 66 then
            if r < 63 then
              if r < 61 then
                14524748564
              else
                if r < 62 then 14731682447 else 14960845044
            else
              if r < 64 then
                15213643049
              else
                if r < 65 then 15491685401 else 15796812772
          else
            if r < 69 then
              if r < 67 then
                16131132002
              else
                if r < 68 then 16497058585 else 16897367206
            else
              if r < 70 then
                17335254500
              else
                if r < 71 then 17814414615 else 18339133011
      else
        if r < 84 then
          if r < 78 then
            if r < 75 then
              if r < 73 then
                18914403539
              else
                if r < 74 then 19546073941 else 20241029374
            else
              if r < 76 then
                21007426956
              else
                if r < 77 then 21854997242 else 22795436007
          else
            if r < 81 then
              if r < 79 then
                23842919510
              else
                if r < 80 then 25014792321 else 26332498036
            else
              if r < 82 then
                27822857640
              else
                if r < 83 then 29519862261 else 31467230963
        else
          if r < 90 then
            if r < 87 then
              if r < 85 then
                33722151066
              else
                if r < 86 then 36360889111 else 39487460914
            else
              if r < 88 then
                43247505379
              else
                if r < 89 then 47851404836 else 53614750240
          else
            if r < 93 then
              if r < 91 then
                61033486489
              else
                if r < 92 then 70934205291 else 84804790034
            else
              if r < 95 then
                if r < 94 then 105621025148 else 140326430011
              else
                if r < 96 then 209751587492 else 418049447632
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      .initialSegment, 471664197872⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 479082934121⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 443064239953⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 523670472780⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 436388580643⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 434546506217⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 433010292676⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 438290477006⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 457536908546⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 433541133033⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 465900852468⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 436388580643⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 439904444874⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 436963851171⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 461296953011⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 438290477006⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 441892367142⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 444381945668⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 451771598698⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 481291460959⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 457536908546⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 537283885780⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 479082934121⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 659268266087⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 720301752576⟩,
    ⟨[0, 0, 1], .initialSegment, 502854237666⟩,
    ⟨[0, 0, 2], .initialSegment, 521768641205⟩,
    ⟨[0, 0, 3], .initialSegment, 539103895705⟩,
    ⟨[0, 0, 4], .initialSegment, 553276706929⟩,
    ⟨[0, 1], .initialSegment, 558375877643⟩,
    ⟨[0, 2], .initialSegment, 606227282479⟩,
    ⟨[0, 3], .initialSegment, 624041697094⟩,
    ⟨[0, 4], .initialSegment, 651864554734⟩,
    ⟨[0, 5], .initialSegment, 753238184622⟩,
    ⟨[0, 6], .initialSegment, 893564614633⟩,
    ⟨[0, 7], .initialSegment, 941416019469⟩,
    ⟨[1], .initialSegment, 627801035124⟩,
    ⟨[2], .initialSegment, 733422060272⟩,
    ⟨[3], .initialSegment, 787036810512⟩,
    ⟨[4], .initialSegment, 814859668152⟩,
    ⟨[5], .initialSegment, 830656480924⟩,
    ⟨[6], .initialSegment, 908428106314⟩,
    ⟨[7], .initialSegment, 1014049131462⟩,
    ⟨[8], .initialSegment, 1067663881702⟩,
    ⟨[9], .initialSegment, 1095486739342⟩,
    ⟨[10], .initialSegment, 1111283552114⟩,
    ⟨[11], .initialSegment, 1127875896224⟩,
    ⟨[12], .initialSegment, 1143672708996⟩,
    ⟨[13], .initialSegment, 1187650918188⟩,
    ⟨[14], .initialSegment, 1215473775828⟩,
    ⟨[15], .initialSegment, 1231270588600⟩,
    ⟨[16], .initialSegment, 1261759219058⟩,
    ⟨[17], .initialSegment, 1289582076698⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 97 3 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 97 3 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 97 3 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 97) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 97 3 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 97,
      hHat (residueBoxValue 97 v / 97) ≤ ((residueBoxValue 97 v / 97).divisors.card : ℚ) →
      hHat (residueBoxValue 97 v) < ((residueBoxValue 97 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP97
end

-- Data.ResidueP101
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP101

def initialVector (r : ℕ) : ℕ :=
  if r < 101 then
    if r < 50 then
      if r < 25 then
        if r < 12 then
          if r < 6 then
            if r < 3 then
              if r < 1 then
                0
              else
                if r < 2 then 431655739501 else 214773209418
            else
              if r < 4 then
                142489708289
              else
                if r < 5 then 106357318556 else 84686464040
          else
            if r < 9 then
              if r < 7 then
                70247293859
              else
                if r < 8 then 59941308601 else 52219267246
            else
              if r < 10 then
                46220489204
              else
                if r < 11 then 41428574807 else 37514915707
        else
          if r < 18 then
            if r < 15 then
              if r < 13 then
                34260449267
              else
                if r < 14 then 31513525906 else 29165835345
            else
              if r < 16 then
                27137959668
              else
                if r < 17 then 25370345942 else 23817464680
          else
            if r < 21 then
              if r < 19 then
                22443914978
              else
                if r < 20 then 21221760135 else 20128662385
            else
              if r < 23 then
                if r < 22 then 19146550909 else 18260652538
              else
                if r < 24 then 17458776370 else 16730776349
      else
        if r < 37 then
          if r < 31 then
            if r < 28 then
              if r < 26 then
                16068143427
              else
                if r < 27 then 15463691858 else 14911314677
            else
              if r < 29 then
                14405793113
              else
                if r < 30 then 13942642968 else 13517995538
          else
            if r < 34 then
              if r < 32 then
                13128497421
              else
                if r < 33 then 12771232545 else 12443657124
            else
              if r < 35 then
                12143545825
              else
                if r < 36 then 11868948237 else 11618151804
        else
          if r < 43 then
            if r < 40 then
              if r < 38 then
                11389652131
              else
                if r < 39 then 11182126724 else 10994413477
            else
              if r < 41 then
                10825493300
              else
                if r < 42 then 10674474666 else 10540580178
          else
            if r < 46 then
              if r < 44 then
                10423136469
              else
                if r < 45 then 10321565213 else 10235374540
            else
              if r < 48 then
                if r < 47 then 10164154289 else 10107569544
              else
                if r < 49 then 10065357200 else 10037322529
    else
      if r < 75 then
        if r < 62 then
          if r < 56 then
            if r < 53 then
              if r < 51 then
                10023337261
              else
                if r < 52 then 10023337261 else 10037322529
            else
              if r < 54 then
                10065357200
              else
                if r < 55 then 10107569544 else 10164154289
          else
            if r < 59 then
              if r < 57 then
                10235374540
              else
                if r < 58 then 10321565213 else 10423136469
            else
              if r < 60 then
                10540580178
              else
                if r < 61 then 10674474666 else 10825493300
        else
          if r < 68 then
            if r < 65 then
              if r < 63 then
                10994413477
              else
                if r < 64 then 11182126724 else 11389652131
            else
              if r < 66 then
                11618151804
              else
                if r < 67 then 11868948237 else 12143545825
          else
            if r < 71 then
              if r < 69 then
                12443657124
              else
                if r < 70 then 12771232545 else 13128497421
            else
              if r < 73 then
                if r < 72 then 13517995538 else 13942642968
              else
                if r < 74 then 14405793113 else 14911314677
      else
        if r < 88 then
          if r < 81 then
            if r < 78 then
              if r < 76 then
                15463691858
              else
                if r < 77 then 16068143427 else 16730776349
            else
              if r < 79 then
                17458776370
              else
                if r < 80 then 18260652538 else 19146550909
          else
            if r < 84 then
              if r < 82 then
                20128662385
              else
                if r < 83 then 21221760135 else 22443914978
            else
              if r < 86 then
                if r < 85 then 23817464680 else 25370345942
              else
                if r < 87 then 27137959668 else 29165835345
        else
          if r < 94 then
            if r < 91 then
              if r < 89 then
                31513525906
              else
                if r < 90 then 34260449267 else 37514915707
            else
              if r < 92 then
                41428574807
              else
                if r < 93 then 46220489204 else 52219267246
          else
            if r < 97 then
              if r < 95 then
                59941308601
              else
                if r < 96 then 70247293859 else 84686464040
            else
              if r < 99 then
                if r < 98 then 106357318556 else 142489708289
              else
                if r < 100 then 214773209418 else 431655739501
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      .initialSegment, 538013058057⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      .initialSegment, 465916188768⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 454099654479⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 449916392039⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 454099654479⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 445173735039⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 574145447790⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 442481232801⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 465916188768⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 442481232801⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 442078875970⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 442078875970⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 444426972046⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 445173735039⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 463169265407⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 491597048102⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 449916392039⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 457026085443⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 501903033360⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 463169265407⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 476297762828⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 469170655208⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 526506357830⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 491597048102⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 505539691070⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 517983348194⟩,
    ⟨[0, 0, 1], .initialSegment, 516342203541⟩,
    ⟨[0, 0, 2], .initialSegment, 558141720442⟩,
    ⟨[0, 0, 3], .initialSegment, 642828184482⟩,
    ⟨[0, 0, 4], .initialSegment, 661974735391⟩,
    ⟨[0, 1], .initialSegment, 574145447790⟩,
    ⟨[0, 2], .initialSegment, 620365936994⟩,
    ⟨[0, 3], .initialSegment, 635277251671⟩,
    ⟨[0, 4], .initialSegment, 655405914056⟩,
    ⟨[0, 5], .initialSegment, 708348791863⟩,
    ⟨[0, 6], .initialSegment, 754569281067⟩,
    ⟨[0, 7], .initialSegment, 769480595744⟩,
    ⟨[1], .initialSegment, 646428948919⟩,
    ⟨[2], .initialSegment, 752786267475⟩,
    ⟨[3], .initialSegment, 805005534721⟩,
    ⟨[4], .initialSegment, 830375880663⟩,
    ⟨[5], .initialSegment, 843147113208⟩,
    ⟨[6], .initialSegment, 856467361351⟩,
    ⟨[7], .initialSegment, 869448080016⟩,
    ⟨[8], .initialSegment, 888871248210⟩,
    ⟨[9], .initialSegment, 939496958161⟩,
    ⟨[10], .initialSegment, 968662793506⟩,
    ⟨[11], .initialSegment, 983068586619⟩,
    ⟨[12], .initialSegment, 994754274194⟩,
    ⟨[13], .initialSegment, 1030818876866⟩,
    ⟨[14], .initialSegment, 1049079529404⟩,
    ⟨[15], .initialSegment, 1059401094617⟩,
    ⟨[16], .initialSegment, 1090914620523⟩,
    ⟨[17], .initialSegment, 1106378312381⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 101 2 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 101 2 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0, Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 101 2 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 101) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 101 2 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 101,
      hHat (residueBoxValue 101 v / 101) ≤ ((residueBoxValue 101 v / 101).divisors.card : ℚ) →
      hHat (residueBoxValue 101 v) < ((residueBoxValue 101 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP101
end

-- Data.ResidueP103
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueP103

def initialVector (r : ℕ) : ℕ :=
  if r < 103 then
    if r < 51 then
      if r < 25 then
        if r < 12 then
          if r < 6 then
            if r < 3 then
              if r < 1 then
                0
              else
                if r < 2 then 440245433238 else 219067625982
            else
              if r < 4 then
                145352089934
              else
                if r < 5 then 108503423402 else 86402552722
          else
            if r < 9 then
              if r < 7 then
                71676460824
              else
                if r < 8 then 61165290739 else 53289121862
            else
              if r < 10 then
                47170228569
              else
                if r < 11 then 42281984117 else 38289270693
        else
          if r < 18 then
            if r < 15 then
              if r < 13 then
                34968685314
              else
                if r < 14 then 32165573583 else 29769477064
            else
              if r < 16 then
                27699402119
              else
                if r < 17 then 25894613768 else 24308676933
          else
            if r < 21 then
              if r < 19 then
                22905485788
              else
                if r < 20 then 21656546207 else 20539073560
            else
              if r < 23 then
                if r < 22 then 19534634143 else 18628156996
              else
                if r < 24 then 17807204045 else 17061422039
      else
        if r < 38 then
          if r < 31 then
            if r < 28 then
              if r < 26 then
                16382126842
              else
                if r < 27 then 15761983206 else 15194755408
            else
              if r < 29 then
                14675113095
              else
                if r < 30 then 14198474724 else 13760884786
          else
            if r < 34 then
              if r < 32 then
                13358913381
              else
                if r < 33 then 12989575672 else 12650265244
            else
              if r < 36 then
                if r < 35 then 12338700029 else 12052876780
              else
                if r < 37 then 11791034506 else 11551622233
        else
          if r < 44 then
            if r < 41 then
              if r < 39 then
                11333273769
              else
                if r < 40 then 11134785456 else 10955097218
            else
              if r < 42 then
                10793277214
              else
                if r < 43 then 10648508963 else 10520079396
          else
            if r < 47 then
              if r < 45 then
                10407369689
              else
                if r < 46 then 10309847847 else 10227060979
            else
              if r < 49 then
                if r < 48 then 10158630663 else 10104248208
              else
                if r < 50 then 10063670122 else 10036716979
    else
      if r < 77 then
        if r < 64 then
          if r < 57 then
            if r < 54 then
              if r < 52 then
                10023270123
              else
                if r < 53 then 10023270123 else 10036716979
            else
              if r < 55 then
                10063670122
              else
                if r < 56 then 10104248208 else 10158630663
          else
            if r < 60 then
              if r < 58 then
                10227060979
              else
                if r < 59 then 10309847847 else 10407369689
            else
              if r < 62 then
                if r < 61 then 10520079396 else 10648508963
              else
                if r < 63 then 10793277214 else 10955097218
        else
          if r < 70 then
            if r < 67 then
              if r < 65 then
                11134785456
              else
                if r < 66 then 11333273769 else 11551622233
            else
              if r < 68 then
                11791034506
              else
                if r < 69 then 12052876780 else 12338700029
          else
            if r < 73 then
              if r < 71 then
                12650265244
              else
                if r < 72 then 12989575672 else 13358913381
            else
              if r < 75 then
                if r < 74 then 13760884786 else 14198474724
              else
                if r < 76 then 14675113095 else 15194755408
      else
        if r < 90 then
          if r < 83 then
            if r < 80 then
              if r < 78 then
                15761983206
              else
                if r < 79 then 16382126842 else 17061422039
            else
              if r < 81 then
                17807204045
              else
                if r < 82 then 18628156996 else 19534634143
          else
            if r < 86 then
              if r < 84 then
                20539073560
              else
                if r < 85 then 21656546207 else 22905485788
            else
              if r < 88 then
                if r < 87 then 24308676933 else 25894613768
              else
                if r < 89 then 27699402119 else 29769477064
        else
          if r < 96 then
            if r < 93 then
              if r < 91 then
                32165573583
              else
                if r < 92 then 34968685314 else 38289270693
            else
              if r < 94 then
                42281984117
              else
                if r < 95 then 47170228569 else 53289121862
          else
            if r < 99 then
              if r < 97 then
                61165290739
              else
                if r < 98 then 71676460824 else 86402552722
            else
              if r < 101 then
                if r < 100 then 108503423402 else 145352089934
              else
                if r < 102 then 219067625982 else 440245433238
  else 0

private def block0 : List ResidueTerminal :=
  [
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .direct, 0⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      .initialSegment, 659313059220⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      .initialSegment, 511921894062⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      .initialSegment, 470014910302⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 460784506798⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 457306855277⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 457306855277⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 454443907962⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 460784506798⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 455440188646⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 501410723977⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 452298310018⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 450472494217⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 475214118552⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 526647985960⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 451797055471⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 482527417355⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 454443907962⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 487415661807⟩,
    ⟨[0, 0, 0, 0, 0, 0, 0, 1], .initialSegment, 461901979445⟩,
    ⟨[0, 0, 0, 0, 0, 0, 1], .initialSegment, 511921894062⟩,
    ⟨[0, 0, 0, 0, 0, 1], .initialSegment, 493534555100⟩,
    ⟨[0, 0, 0, 0, 0, 2], .initialSegment, 525700128683⟩,
    ⟨[0, 0, 0, 0, 1], .initialSegment, 478534703931⟩,
    ⟨[0, 0, 0, 0, 2], .initialSegment, 501440189719⟩,
    ⟨[0, 0, 0, 1], .initialSegment, 501410723977⟩,
    ⟨[0, 0, 0, 2], .initialSegment, 511818093666⟩,
    ⟨[0, 0, 0, 3], .initialSegment, 615539527004⟩,
    ⟨[0, 0, 1], .initialSegment, 526647985960⟩,
    ⟨[0, 0, 2], .initialSegment, 543030112802⟩,
    ⟨[0, 0, 3], .initialSegment, 561658269798⟩,
    ⟨[0, 0, 4], .initialSegment, 622823560537⟩,
    ⟨[0, 1], .initialSegment, 585597523172⟩,
    ⟨[0, 2], .initialSegment, 632767751741⟩,
    ⟨[0, 3], .initialSegment, 647962507149⟩,
    ⟨[0, 4], .initialSegment, 666590664145⟩,
    ⟨[0, 5], .initialSegment, 678929364174⟩,
    ⟨[0, 6], .initialSegment, 731431408240⟩,
    ⟨[0, 7], .initialSegment, 748492830279⟩,
    ⟨[1], .initialSegment, 659313059220⟩,
    ⟨[2], .initialSegment, 767816482622⟩,
    ⟨[3], .initialSegment, 821105604484⟩,
    ⟨[4], .initialSegment, 847000218252⟩,
    ⟨[5], .initialSegment, 859989793924⟩,
    ⟨[6], .initialSegment, 879056431396⟩,
    ⟨[7], .initialSegment, 904951045164⟩,
    ⟨[8], .initialSegment, 917940620836⟩,
    ⟨[9], .initialSegment, 1042895513135⟩,
    ⟨[10], .initialSegment, 1114571973959⟩,
    ⟨[11], .initialSegment, 1149540659273⟩,
    ⟨[12], .initialSegment, 1166602081312⟩,
    ⟨[13], .initialSegment, 1176706329520⟩,
    ⟨[14], .initialSegment, 1237871620259⟩,
    ⟨[15], .initialSegment, 1267641097323⟩,
    ⟨[16], .initialSegment, 1282316210418⟩,
    ⟨[17], .initialSegment, 1295822447171⟩
  ]

set_option maxRecDepth 50000 in
private theorem checked0 :
    block0.all (checkResidueTerminal 103 2 4294967296 initialVector) = true := by
  decide +kernel

def certificates : List ResidueTerminal :=
  block0

set_option maxRecDepth 50000 in
private theorem all_checked :
    certificates.all (checkResidueTerminal 103 2 4294967296 initialVector) = true := by
  simp only [certificates, List.all_append, checked0,
    Bool.and_self]

set_option maxRecDepth 50000 in
private theorem initial_checked :
    checkResidueInitial 103 2 4294967296 initialVector = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem coverage_checked :
    checkPrefixCover (certificates.map ResidueTerminal.exponents) [] (residueCaps 103) =
      true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem chunk_checked :
    checkResidueTree 103 2 4294967296 initialVector certificates = true := by
  simp only [checkResidueTree, initial_checked, coverage_checked, all_checked, Bool.and_self]
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_step :
    ∀ v ∈ residueBox 103,
      hHat (residueBoxValue 103 v / 103) ≤ ((residueBoxValue 103 v / 103).divisors.card : ℚ) →
      hHat (residueBoxValue 103 v) < ((residueBoxValue 103 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked

end D5.S3.Arith.ErdosNicolas.Data.ResidueP103
end

-- Data.ResidueTrees
section
namespace D5.S3.Arith.ErdosNicolas.Data.ResidueTrees

set_option maxRecDepth 50000 in
private theorem prime_values :
    largePrimes 107 =
      {19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
        103} := by
  unfold largePrimes
  decide +kernel

set_option maxRecDepth 50000 in
theorem residue_tree_ok : ResidueTreeOK := by
  intro p hp
  rw [prime_values] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ResidueP19.residue_step
  · exact ResidueP23.residue_step
  · exact ResidueP29.residue_step
  · exact ResidueP31.residue_step
  · exact ResidueP37.residue_step
  · exact ResidueP41.residue_step
  · exact ResidueP43.residue_step
  · exact ResidueP47.residue_step
  · exact ResidueP53.residue_step
  · exact ResidueP59.residue_step
  · exact ResidueP61.residue_step
  · exact ResidueP67.residue_step
  · exact ResidueP71.residue_step
  · exact ResidueP73.residue_step
  · exact ResidueP79.residue_step
  · exact ResidueP83.residue_step
  · exact ResidueP89.residue_step
  · exact ResidueP97.residue_step
  · exact ResidueP101.residue_step
  · exact ResidueP103.residue_step

end D5.S3.Arith.ErdosNicolas.Data.ResidueTrees
end

/- Translation from the sum with a conditional summand to the filtered product. -/

open D5.S3.Arith.ErdosNicolas
open OMA.S_oeis_a330076

private theorem reciprocal_gap_sum (n : ℕ) : H n = hHat n := by
  unfold H hHat pairSum
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  dsimp only
  split
  next h => rw [Nat.cast_sub (le_of_lt h), one_div]
  next => rfl

private theorem all_divisor_cases : ∀ n : ℕ, 0 < n → Good n :=
  good_of_finite_certificates Data.Base.base_ok
    (Data.SmallLifts.small_ok Data.Base.base_ok) Data.LargeLifts.large_ok
    Data.ResidueTrees.residue_tree_ok (Data.MainBox.main_box_ok Data.Base.base_ok)
    Data.Extra.extra_ok

theorem oeis_a330076_H1 : OMA.R_oeis_a330076_R1.H1 := by
  intro n hn
  change 0 < n ∧ H n > (n.divisors.card : ℚ) at hn
  change n ∈ exceptions
  by_contra h
  have hh := all_divisor_cases n hn.1
  rw [Good, if_neg h] at hh
  exact (not_lt_of_ge hh.le) (by rw [← reciprocal_gap_sum]; exact hn.2)


-- Step oeis-a330076.R1.H2: hypothesis H2 of reduction oeis-a330076.R1
-- Credit: @huurou

open OMA.S_oeis_a330076
open scoped BigOperators

private def shortSum (d : Finset ℕ) : ℚ :=
  ∑ p ∈ (d ×ˢ d).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ 80),
    1 / ((p.2 : ℚ) - (p.1 : ℚ))

-- 差が80以下の項の和は、元の和の下界である。
private theorem shortSum_le (k : ℕ) : shortSum k.divisors ≤ H k := by
  unfold shortSum H
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  · intro p hp _
    have h := (Finset.mem_filter.mp hp).2
    have h' : (p.1 : ℚ) < (p.2 : ℚ) := by exact_mod_cast h
    positivity

private theorem from_shortSum {k : ℕ} {d : Finset ℕ}
    (hd : k.divisors = d) (h : (d.card : ℚ) < shortSum d) : (k.divisors.card : ℚ) < H k := by
  apply lt_of_lt_of_le _ (shortSum_le k)
  simpa only [hd] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness12 : ((12 : ℕ).divisors.card : ℚ) < H 12 := by
  apply from_shortSum (d := {1, 2, 3, 4, 6, 12})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness24 : ((24 : ℕ).divisors.card : ℚ) < H 24 := by
  apply from_shortSum (d := {1, 2, 3, 4, 6, 8, 12, 24})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness60 : ((60 : ℕ).divisors.card : ℚ) < H 60 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness120 : ((120 : ℕ).divisors.card : ℚ) < H 120 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness180 : ((180 : ℕ).divisors.card : ℚ) < H 180 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 9, 10, 12, 15, 18, 20, 30, 36, 45, 60, 90, 180})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness240 : ((240 : ℕ).divisors.card : ℚ) < H 240 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 30, 40, 48, 60, 80, 120, 240})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness360 : ((360 : ℕ).divisors.card : ℚ) < H 360 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness420 : ((420 : ℕ).divisors.card : ℚ) < H 420 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 7, 10, 12, 14, 15, 20, 21, 28, 30, 35, 42, 60, 70, 84, 105, 140, 210, 420})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness720 : ((720 : ℕ).divisors.card : ℚ) < H 720 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360, 720})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness840 : ((840 : ℕ).divisors.card : ℚ) < H 840 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 20, 21, 24, 28, 30, 35, 40, 42, 56, 60, 70, 84, 105, 120, 140, 168, 210, 280, 420, 840})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness1260 : ((1260 : ℕ).divisors.card : ℚ) < H 1260 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 18, 20, 21, 28, 30, 35, 36, 42, 45, 60, 63, 70, 84, 90, 105, 126, 140, 180, 210, 252, 315, 420, 630, 1260})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness1680 : ((1680 : ℕ).divisors.card : ℚ) < H 1680 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 20, 21, 24, 28, 30, 35, 40, 42, 48, 56, 60, 70, 80, 84, 105, 112, 120, 140, 168, 210, 240, 280, 336, 420, 560, 840, 1680})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness2520 : ((2520 : ℕ).divisors.card : ℚ) < H 2520 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 20, 21, 24, 28, 30, 35, 36, 40, 42, 45, 56, 60, 63, 70, 72, 84, 90, 105, 120, 126, 140, 168, 180, 210, 252, 280, 315, 360, 420, 504, 630, 840, 1260, 2520})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness5040 : ((5040 : ℕ).divisors.card : ℚ) < H 5040 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 28, 30, 35, 36, 40, 42, 45, 48, 56, 60, 63, 70, 72, 80, 84, 90, 105, 112, 120, 126, 140, 144, 168, 180, 210, 240, 252, 280, 315, 336, 360, 420, 504, 560, 630, 720, 840, 1008, 1260, 1680, 2520, 5040})
  · decide +kernel
  · decide +kernel

theorem oeis_a330076_H2 : OMA.R_oeis_a330076_R1.H2 := by
  unfold OMA.R_oeis_a330076_R1.H2
  intro k hk
  change k ∈ ({12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040} : Finset ℕ) at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, witness12⟩
  · exact ⟨by decide, witness24⟩
  · exact ⟨by decide, witness60⟩
  · exact ⟨by decide, witness120⟩
  · exact ⟨by decide, witness180⟩
  · exact ⟨by decide, witness240⟩
  · exact ⟨by decide, witness360⟩
  · exact ⟨by decide, witness420⟩
  · exact ⟨by decide, witness720⟩
  · exact ⟨by decide, witness840⟩
  · exact ⟨by decide, witness1260⟩
  · exact ⟨by decide, witness1680⟩
  · exact ⟨by decide, witness2520⟩
  · exact ⟨by decide, witness5040⟩


theorem OMA.solution : type_of% @OMA.S_oeis_a330076.main :=
  OMA.R_oeis_a330076_R1.main oeis_a330076_H1 oeis_a330076_H2
