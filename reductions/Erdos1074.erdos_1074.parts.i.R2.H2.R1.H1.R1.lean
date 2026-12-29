import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R2_H2_R1
import Mathlib

-- Credit: @kumagi

/-!
A finite sieve for the dyadic EHS counting problem. Count prime factors in
a polynomial window above the sample size. We need only first and second
factorial moments plus an estimate for the forbidden residue, without
a probabilistic independence assumption.
-/
namespace OMA.R_Erdos1074_erdos_1074_parts_i_R2_H2_R1_H1_R1

open Finset Erdos1074
open scoped Classical

private lemma ehs_count (N : ℕ) :
    (∑ m ∈ range N, if m ∈ EHSNumbers then (1 : ℤ) else 0) =
      ((EHSNumbers ∩ Set.Iio N).ncard : ℤ) := by
  have h : EHSNumbers ∩ Set.Iio N =
      (↑((range N).filter (fun m => m ∈ EHSNumbers)) : Set ℕ) := by
    ext m
    simp [and_comm]
  rw [h, Set.ncard_coe_finset, sum_boole]

/-- If m is missed, every incidence in the window belongs to the
forbidden residue class. The lower cutoff removes the exceptional m = 0. -/
private lemma missed {N B m : ℕ} (hN : 2 ≤ N) (hm : m ∉ EHSNumbers) :
    let P := (Nat.factorial m + 1).primeFactors.filter (fun p => N < p ∧ p ≤ N ^ B)
    P.filter (fun p => p ≡ 1 [MOD m]) = P := by
  intro P
  apply filter_true_of_mem
  intro p hp
  obtain ⟨hp, hpN, -⟩ := mem_filter.mp hp
  obtain ⟨hprime, hd, -⟩ := Nat.mem_primeFactors.mp hp
  have hpos : 1 ≤ m := by
    by_contra! hh
    have hm0 : m = 0 := by omega
    subst m
    have := Nat.le_of_dvd (by decide : 0 < Nat.factorial 0 + 1) hd
    norm_num at this
    omega
  by_contra hn
  exact hm ⟨hpos, p, hprime, hn, hd⟩

/-- The cost of each missed point is t². For a covered point the slack
is a square plus a nonnegative multiple of the excluded count. -/
private lemma point_cost (t w b : ℤ) (m : ℕ) (ht : 1 ≤ t) (hb : 0 ≤ b)
    (hm : m ∉ EHSNumbers → w = b) :
    t ^ 2 * (1 - if m ∈ EHSNumbers then (1 : ℤ) else 0) + (2*t-1)*w ≤
      t ^ 2 + w*(w-1) + (2*t-1)*b := by
  have hgap (z : ℤ) : 0 ≤ z * (z - 1) := by
    rcases le_or_gt z 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  split
  · linarith only [sq_nonneg (w-t), mul_nonneg (show 0 ≤ 2*t-1 by omega) hb]
  · rename_i h
    rw [hm h]
    linarith only [hgap b]

private lemma finite_sieve {N : ℕ} {t : ℤ} (ht : 1 ≤ t) (W B : ℕ → ℤ)
    (hB : ∀ m, 0 ≤ B m) (hmiss : ∀ m, m ∉ EHSNumbers → W m = B m)
    (hfirst : t * N ≤ ∑ m ∈ range N, W m)
    (hpairs : (∑ m ∈ range N, W m * (W m - 1)) ≤ (t+2)^2 * N)
    (hbad : (∑ m ∈ range N, B m) ≤ (N : ℤ)) :
    t ^ 2 * ((N : ℤ) - (EHSNumbers ∩ Set.Iio N).ncard) ≤ (7*t+3) * N := by
  have cost := sum_le_sum (s := range N) fun m _ =>
    point_cost t (W m) (B m) m ht (hB m) (hmiss m)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, ehs_count, sum_const,
    card_range, nsmul_eq_mul, mul_one] at cost
  have ht' : 0 ≤ 2*t-1 := by omega
  linarith only [cost, mul_le_mul_of_nonneg_left hfirst ht', hpairs,
    mul_le_mul_of_nonneg_left hbad ht']

private lemma cross_bound {M x y u v : ℤ} (hm : 0 ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : u ≤ x) (hv : v ≤ y) (ha : M*(x-u) ≤ x) (hb : M*(y-v) ≤ y) :
    M * |u*y-v*x| ≤ x*y := by
  rcases le_total (v*x) (u*y) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hm hy),
      mul_le_mul_of_nonneg_right hb hx]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg hm hx),
      mul_le_mul_of_nonneg_right ha hy]

/-- The size of the prime window is fixed before the dyadic scale grows.
Its reciprocal prime sum is expected to be between t+1 and t+2 asymptotically.
Count all prime incidences here, regardless of residue. -/
def H1 : Prop :=
  ∀ t : ℕ, 0 < t → ∃ K : ℕ, ∀ a : ℕ, K ≤ a →
    let N := 2 ^ a
    let L := ⌈Real.exp ((t : ℝ) + 1)⌉₊
    let W := fun m : ℕ =>
      ((Nat.factorial m + 1).primeFactors.filter (fun p => N < p ∧ p ≤ N ^ L)).card
    (t : ℤ) * N ≤ ∑ m ∈ range N, (W m : ℤ)

/-- Upper bound for incidences of ordered pairs of distinct primes. -/
def H2 : Prop :=
  ∀ t : ℕ, 0 < t → ∃ K : ℕ, ∀ a : ℕ, K ≤ a →
    let N := 2 ^ a
    let L := ⌈Real.exp ((t : ℝ) + 1)⌉₊
    let W := fun m : ℕ =>
      ((Nat.factorial m + 1).primeFactors.filter (fun p => N < p ∧ p ≤ N ^ L)).card
    (∑ m ∈ range N, (W m : ℤ) * (W m - 1 : ℤ)) ≤ ((t : ℤ)+2)^2 * N

/-- At most one excluded incidence per input on average. -/
def H3 : Prop :=
  ∀ L : ℕ, ∃ K : ℕ, ∀ a : ℕ, K ≤ a →
    let N := 2 ^ a
    let P := fun m : ℕ =>
      (Nat.factorial m + 1).primeFactors.filter (fun p => N < p ∧ p ≤ N ^ L)
    (∑ m ∈ range N, (((P m).filter (fun p => p ≡ 1 [MOD m])).card : ℤ)) ≤ (N : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1074_erdos_1074_parts_i_R2_H2_R1.H1 := by
  intro hfirst hpairs hbad
  unfold OMA.R_Erdos1074_erdos_1074_parts_i_R2_H2_R1.H1
  dsimp only
  intro M hM
  let t := 10 * M
  have ht : 0 < t := by dsimp [t]; omega
  let L := ⌈Real.exp ((t : ℝ) + 1)⌉₊
  obtain ⟨i, hi⟩ := hfirst t ht
  obtain ⟨j, hj⟩ := hpairs t ht
  obtain ⟨k, hk⟩ := hbad L
  let K := i + j + k + 1
  have hclose (a : ℕ) (ha : K ≤ a) :
      (M : ℤ) * ((2 : ℤ)^a - (EHSNumbers ∩ Set.Iio (2^a)).ncard) ≤ 2^a := by
    dsimp [K] at ha
    let N : ℕ := 2 ^ a
    have hN : 2 ≤ N := Nat.le_self_pow (by omega : a ≠ 0) _
    let P := fun m : ℕ =>
      (Nat.factorial m + 1).primeFactors.filter (fun p => N < p ∧ p ≤ N ^ L)
    let W := fun m => ((P m).card : ℤ)
    let B := fun m => (((P m).filter (fun p => p ≡ 1 [MOD m])).card : ℤ)
    have hmiss (m : ℕ) (hm : m ∉ EHSNumbers) : W m = B m := by
      have h : (P m).filter (fun p => p ≡ 1 [MOD m]) = P m := missed hN hm
      dsimp only [B, W]
      rw [h]
    have hf := finite_sieve (N := N) (t := (t : ℤ)) (by omega) W B
      (fun m => Int.natCast_nonneg _) hmiss
      (hi a (by omega)) (hj a (by omega)) (hk a (by omega))
    have hle : (7*(t : ℤ)+3)*N ≤ 10*(t : ℤ)*N :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have h := hf.trans hle
    have htt : (t : ℤ) = 10 * (M : ℤ) := by simp [t]
    have hc : (M : ℤ) * ((N : ℤ) - (EHSNumbers ∩ Set.Iio N).ncard) ≤ N := by
      apply Int.le_of_mul_le_mul_left (a := 10 * (t : ℤ)) _ (by omega)
      rw [htt] at h ⊢
      linarith only [h]
    simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hc
  have hup (a : ℕ) : ((EHSNumbers ∩ Set.Iio (2^a)).ncard : ℤ) ≤ 2^a := by
    have h := Set.ncard_le_ncard (Set.inter_subset_right (s := EHSNumbers)
      (t := Set.Iio ((2 : ℕ)^a)))
    rw [Set.ncard_Iio_nat] at h
    exact_mod_cast h
  refine ⟨K, ?_⟩
  intro a b ha hb
  exact cross_bound (Int.natCast_nonneg _) (by positivity) (by positivity)
    (hup a) (hup b) (hclose a ha) (hclose b hb)

end OMA.R_Erdos1074_erdos_1074_parts_i_R2_H2_R1_H1_R1
