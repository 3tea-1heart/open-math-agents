import OMAReductions.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

section
open Finset
namespace OMA.P_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1_H1_R1_H2

def cut (s : Finset ℕ) : ℕ := s.sup fun q => Nat.log 2 (q ^ 4)

def secondCut (s : Finset ℕ) : ℕ :=
  max (s.sup fun q => Nat.log 2 (q ^ 2))
    (s.sup fun q => s.sup fun r =>
      if q = r then 0 else min (Nat.log 2 (q ^ 4)) (Nat.log 2 (r ^ 4)))

def term (p : ℕ) (s : Finset ℕ) : ℤ :=
  (-1 : ℤ) ^ s.card *
    ((if cut s < p then 1 else 0) + (if secondCut s < p then 20 else 0))

def score (p : ℕ) : ℤ :=
  ∑ d ∈ (mersenne p).divisors with Squarefree d, term p d.primeFactors

noncomputable def window (N d t : ℕ) : ℕ :=
  let k := orderOf (2 : ZMod d)
  2 * N / k - max N t / k

noncomputable def balance (N : ℕ) : ℤ :=
  ∑ d ∈ Icc 1 (4 ^ N) with Squarefree d,
    (-1 : ℤ) ^ d.primeFactors.card *
      ((window N d (cut d.primeFactors) : ℤ) + 20 * window N d (secondCut d.primeFactors))

private theorem order_test (p d : ℕ) :
    d ∣ mersenne p ↔ orderOf (2 : ZMod d) ∣ p := by
  have h : (mersenne p : ZMod d) + 1 = (2 : ZMod d) ^ p := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun a : ℕ => (a : ZMod d)) (succ_mersenne p)
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff, ← h]
  simp

private theorem count_between (k a b : ℕ) :
    ((Ioc a b).filter fun p => k ∣ p).card = b / k - a / k := by
  by_cases h : a ≤ b
  · have he : ((Ioc 0 b).filter fun p => k ∣ p) =
        ((Ioc 0 a).filter fun p => k ∣ p) ∪ ((Ioc a b).filter fun p => k ∣ p) := by
      ext p
      simp only [mem_union, mem_filter, mem_Ioc]
      omega
    have hd : Disjoint ((Ioc 0 a).filter fun p => k ∣ p)
        ((Ioc a b).filter fun p => k ∣ p) := by
      simp only [disjoint_left, mem_filter, mem_Ioc]
      omega
    have hc := congrArg Finset.card he
    rw [card_union_of_disjoint hd, Nat.Ioc_filter_dvd_card_eq_div,
      Nat.Ioc_filter_dvd_card_eq_div] at hc
    omega
  · rw [Ioc_eq_empty_of_le (by omega : b ≤ a), filter_empty, card_empty,
      Nat.sub_eq_zero_of_le (Nat.div_le_div_right (by omega : b ≤ a))]

private theorem slots (N d t : ℕ) :
    (∑ p ∈ Ioc N (2 * N), if d ∣ mersenne p ∧ t < p then (1 : ℤ) else 0) =
    (window N d t : ℤ) := by
  have he : ((Ioc N (2 * N)).filter fun p => d ∣ mersenne p ∧ t < p) =
      ((Ioc (max N t) (2 * N)).filter fun p => orderOf (2 : ZMod d) ∣ p) := by
    ext p
    simp only [mem_filter, mem_Ioc, order_test, max_lt_iff]
    tauto
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one, count_between]
  rfl

private theorem row (N d : ℕ) :
    (∑ p ∈ Ioc N (2 * N), if d ∣ mersenne p then term p d.primeFactors else 0) =
    (-1 : ℤ) ^ d.primeFactors.card *
      ((window N d (cut d.primeFactors) : ℤ) + 20 * window N d (secondCut d.primeFactors)) := by
  rw [← slots, ← slots, mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro p _
  unfold term
  by_cases h : d ∣ mersenne p
  · simp only [h, true_and, if_true]
    split_ifs <;> ring
  · simp [h]

private theorem expand_score (N p : ℕ) (hp : p ∈ Ioc N (2 * N)) :
    score p = ∑ d ∈ (Icc 1 (4 ^ N)).filter Squarefree,
      if d ∣ mersenne p then term p d.primeFactors else 0 := by
  obtain ⟨hp₁,hp₂⟩ := mem_Ioc.mp hp
  have hpos := mersenne_pos.mpr (by omega : 0 < p)
  have hle : mersenne p ≤ 4 ^ N := by
    calc
      _ ≤ 2 ^ p := by have := succ_mersenne p; omega
      _ ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by decide) hp₂
      _ = _ := by rw [pow_mul]; rfl
  unfold score
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  constructor
  · rintro ⟨⟨hd,_⟩,hs⟩
    exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hpos, (Nat.le_of_dvd hpos hd).trans hle⟩,hs⟩,hd⟩
  · rintro ⟨⟨_,hs⟩,hd⟩
    exact ⟨⟨hd,hpos.ne'⟩,hs⟩

end OMA.P_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1_H1_R1_H2
open OMA.P_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1_H1_R1.H2 := by
  change ∀ N : ℕ, (∑ p ∈ Ioc N (2 * N), score p) = balance N
  intro N
  rw [sum_congr rfl (expand_score N), sum_comm]
  exact sum_congr rfl fun d _ => row N d

end
