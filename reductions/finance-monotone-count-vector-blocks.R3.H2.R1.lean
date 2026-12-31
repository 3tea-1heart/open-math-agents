import OMAReductions.R_finance_monotone_count_vector_blocks_R3
import Mathlib

/-!
# Consecutive row sums via two-column pairing

This reduces the one-interval case of #394521 to an arrangement of
the inventory without a weight constraint, and a pairing problem for
just two sorted columns with adjacent differences 0 or 1.

The weighted-sum argument is included here. For a threshold h, take
the positive part of h minus each entry. A supporting-line estimate
on every initial interval and summation against decreasing counts
give the necessary prefix inequalities for the sorted part of the
array. On the remaining rows they follow from the slope of a single
column. Pairing columns recursively preserves these inequalities.
The last column must have all the required sums.

Problem: https://lefttosolve.com/p/finance-monotone-count-vector-blocks.R3.H2
-/

open Finset
open OMA.S_finance_monotone_count_vector_blocks
namespace OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1

/-- Pair two columns with consecutive support. The increasing background
column u is a sum of the other columns. The conclusion preserves majorization
against the requested sequence t, ..., t+m-1. -/
def H1 : Prop :=
  ∀ m t : ℕ, 1 ≤ m → ∀ a b u : Fin m → ℕ,
    (∀ i j, i ≤ j → a i ≤ a j ∧ a j + i.val ≤ a i + j.val) →
    (∀ i j, i ≤ j → b i ≤ b j ∧ b j + i.val ≤ b i + j.val) →
    Monotone u →
    (∑ i, (a i + b i + u i)) = ∑ i : Fin m, (t+i.val) →
    (∀ k : ℕ, (∑ i : Fin m with i.val < k, (a i + b i + u i)) ≤
      ∑ i : Fin m with i.val < k, (t+i.val)) →
    ∃ p q : Equiv.Perm (Fin m),
      let z := fun i => a (p i) + b (q i)
      (∀ i j, i ≤ j → z i ≤ z j ∧ z j + i.val ≤ z i + j.val) ∧
      ∀ k : ℕ, (∑ i : Fin m with i.val < k, (z i + u i)) ≤
        ∑ i : Fin m with i.val < k, (t+i.val)

/-- Lay out a decreasing inventory in sorted columns. At each row
boundary either the rows so far contain the smallest entries, or some
column increases by one at every remaining step. No weighted-sum
constraint or prescribed row sums are involved here. -/
def H2 : Prop :=
  ∀ n K m : ℕ, 1 ≤ n → K + 1 < m →
    ∀ y : ℕ → ℕ, (∀ v < K, y (v+1) ≤ y v) →
    ∑ v ∈ range (K+1), y v = n * m →
    ∃ a : Fin n → Fin m → ℕ,
      (∑ i, ∑ j, ({a j i} : Multiset ℕ)) = countMultiset K y ∧
      (∀ j i k, i ≤ k → a j i ≤ a j k ∧ a j k + i.val ≤ a j i + k.val) ∧
      ∀ k : Fin m,
        (∃ h : ℕ, ∀ i j, (i ≤ k → a j i ≤ h) ∧ (k < i → h ≤ a j i)) ∨
        (∃ j, ∀ i, k ≤ i → a j k + i.val ≤ a j i + k.val)

/-- Summation against a decreasing inventory preserves inequalities of all prefix sums. -/
lemma down_sum {k : ℕ} (u : ℕ → ℤ) (y : ℕ → ℕ)
    (hy : ∀ i < k, y (i+1) ≤ y i)
    (hu : ∀ l ≤ k+1, 0 ≤ ∑ i ∈ range l, u i) :
    0 ≤ ∑ i ∈ range (k+1), u i * (y i : ℤ) := by
  have aux : ∀ j ≤ k, (∑ i ∈ range (j+1), u i) * (y j : ℤ) ≤
      ∑ i ∈ range (j+1), u i * (y i : ℤ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h := ih (by omega)
      have hd : (y (j+1) : ℤ) ≤ (y j : ℤ) := by exact_mod_cast hy j hj
      rw [sum_range_succ _ (j+1), sum_range_succ _ (j+1), add_mul]
      exact add_le_add_left ((mul_le_mul_of_nonneg_left hd (hu _ (by omega))).trans h) _
  exact (mul_nonneg (hu _ le_rfl) (by omega : 0 ≤ (y k : ℤ))).trans (aux k le_rfl)

lemma sum_twice_index (k : ℕ) :
    2 * (∑ i ∈ range k, (i : ℤ)) = (k : ℤ) * (k-1 : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast
    linarith

lemma sum_odds_index (k : ℕ) :
    (∑ i ∈ range k, (2*(i : ℤ)+1)) = (k : ℤ)^2 := by
  rw [sum_add_distrib, ← mul_sum, sum_twice_index]
  simp
  ring

lemma ramp_short (h l : ℕ) (hl : l ≤ h+1) :
    2 * (∑ i ∈ range l, ((h-i : ℕ) : ℤ)) = (l : ℤ) * (2*(h : ℤ)+1-l) := by
  have he : (∑ i ∈ range l, ((h-i : ℕ) : ℤ)) =
      ∑ i ∈ range l, ((h : ℤ) - (i : ℤ)) := by
    refine sum_congr rfl fun i hi => Int.ofNat_sub ?_
    have := mem_range.mp hi
    omega
  rw [he, sum_sub_distrib, mul_sub, sum_twice_index]
  simp
  ring

lemma ramp_long (h l : ℕ) (hl : h ≤ l) :
    2 * (∑ i ∈ range l, ((h-i : ℕ) : ℤ)) = (h : ℤ) * (h+1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hz : (∑ i ∈ range k, ((h-(h+i) : ℕ) : ℤ)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [Nat.sub_eq_zero_of_le (by omega)]
    rfl
  rw [sum_range_add, hz, add_zero, ramp_short h h (by omega)]
  ring

/-- A supporting line for the sum of the positive parts on one uniform layer. -/
lemma ramp_layer (n h l : ℕ) (A : ℤ)
    (hA : n * ((h : ℤ)+1) ≤ A) :
    0 ≤ ∑ v ∈ range l,
      ((2*A^2) * ((h-v : ℕ) : ℤ) - (n : ℤ)*h*(h+1) * (2*A - n*(2*(v : ℤ)+1))) := by
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, sum_odds_index]
  have hn := Int.natCast_nonneg n
  have hh := Int.natCast_nonneg h
  have hl := Int.natCast_nonneg l
  rcases le_total h l with he|he
  · have hs := ramp_long h l he
    have hu := mul_nonneg (mul_nonneg hh (by omega : 0 ≤ (h : ℤ)+1))
      (sq_nonneg (A - n*(l : ℤ)))
    linear_combination hu - A^2 * hs
  · have hs := ramp_short h l (by omega)
    have hsq : 0 ≤ A^2 - (n : ℤ)^2 * h * (h+1) := by
      have ha := mul_nonneg hn (by omega : 0 ≤ (h : ℤ)+1)
      have h1 := mul_nonneg (sub_nonneg.mpr hA)
          (add_nonneg (ha.trans hA) ha)
      have h2 := mul_nonneg (sq_nonneg (n : ℤ)) (by omega : 0 ≤ (h : ℤ)+1)
      linarith
    have hu := mul_nonneg hl (add_nonneg
      (mul_nonneg hh (sq_nonneg (A - n*((h : ℤ)+1))))
      (mul_nonneg (by omega : 0 ≤ (h : ℤ)+1-l) hsq))
    linear_combination hu - A^2 * hs

lemma ramp_weighted (n h K : ℕ) (A : ℤ)
    (hA : n * ((h : ℤ)+1) ≤ A) (y : ℕ → ℕ)
    (hy : ∀ i < K, y (i+1) ≤ y i) :
    (n : ℤ)*h*(h+1) * ((2*A-n) * (∑ i ∈ range (K+1), (y i : ℤ)) -
      (2*n) * (∑ i ∈ range (K+1), (i : ℤ)*y i)) ≤
      (2*A^2) * (∑ i ∈ range (K+1), ((h-i : ℕ) : ℤ) * y i) := by
  apply sub_nonneg.mp
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  refine le_trans (down_sum (fun v =>
      (2*A^2) * ((h-v : ℕ) : ℤ) - (n : ℤ)*h*(h+1) * (2*A - n*(2*(v : ℤ)+1)))
      y hy (fun l _ => ramp_layer n h l A hA)) ?_
  exact le_of_eq (sum_congr rfl fun i _ => by ring)

lemma ramp_bound_arith {n m t h r A D : ℤ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hu : r ≤ m - 1) (ha : A = 2*t+m+n-1) (he : n*h = r+t)
    (hd : n*h*(h+1) * ((2*A-n) * (n*m) - n*(m*(2*t+m-1))) ≤ 2*A^2*D) :
    r*(r+1) ≤ 2*D := by
  have hp : 0 < A := by omega
  have hw : n*h*(h+1) * ((2*A-n) * (n*m) - n*(m*(2*t+m-1))) =
      A * (m * (r+t) * (r+t+n)) := by
    rw [← he, ha]
    ring
  rw [hw] at hd
  have hi : m*(r+t)*(r+t+n) ≤ A*(2*D) := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  have hj : A*(r*(r+1)) ≤ m*(r+t)*(r+t+n) := by
    have hu1 := mul_nonneg (mul_nonneg (by omega : 0 ≤ 2*t+n-1) hr)
      (by omega : 0 ≤ m - 1 - r)
    have hu2 := mul_nonneg (mul_nonneg (by omega : 0 ≤ m) ht) (by omega : 0 ≤ t+n)
    rw [ha]
    linarith
  exact le_of_mul_le_mul_left (hj.trans hi) hp

lemma target_sum_cast {K m t : ℕ} (y : ℕ → ℕ)
    (hw : ∑ i ∈ range (K+1), i*y i = ∑ i : Fin m, (t+i.val)) :
    2 * (∑ i ∈ range (K+1), (i : ℤ)*y i) = (m : ℤ) * (2*(t : ℤ)+m-1) := by
  have h : (∑ i ∈ range (K+1), (i : ℤ)*y i) = ∑ i : Fin m, ((t : ℤ)+(i.val : ℤ)) := by
    exact_mod_cast hw
  rw [h, sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℤ)) m,
    mul_add, sum_twice_index]
  simp
  ring

lemma ramp_mid {n K m t h : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (y : ℕ → ℕ) (hy : ∀ i < K, y (i+1) ≤ y i)
    (hc : ∑ i ∈ range (K+1), y i = n*m)
    (hw : ∑ i ∈ range (K+1), i*y i = ∑ i : Fin m, (t+i.val))
    (hr : t ≤ n*h) (hu : n*h < t+m) :
    (∑ i : Fin m, (n*h-(t+i.val))) ≤ ∑ v ∈ range (K+1), (h-v)*y v := by
  let r := n*h-t
  let A : ℤ := 2*(t : ℤ)+m+n-1
  have he : (n : ℤ)*h = (r : ℤ)+t := by
    exact_mod_cast (show n*h = r+t by dsimp [r]; omega)
  have he' : (r : ℤ) ≤ (m : ℤ)-1 := by dsimp [r]; omega
  have hA : (n : ℤ)*((h : ℤ)+1) ≤ A := by dsimp [A]; linarith
  have hd := ramp_weighted n h K A hA y hy
  have hc' : (∑ i ∈ range (K+1), (y i : ℤ)) = (n : ℤ)*m := by exact_mod_cast hc
  rw [hc', mul_assoc 2 (n : ℤ), mul_left_comm 2 (n : ℤ), target_sum_cast y hw] at hd
  have hj := ramp_bound_arith (by exact_mod_cast hn) (by exact_mod_cast hm)
    (Int.natCast_nonneg t) (Int.natCast_nonneg r) he' rfl he hd
  have ht : (∑ i : Fin m, ((n*h-(t+i.val) : ℕ) : ℤ)) =
      ∑ i ∈ range m, ((r-i : ℕ) : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((r-i : ℕ) : ℤ)) m]
    exact sum_congr rfl fun i _ => by simp [r, Nat.sub_sub]
  have hu' := ramp_long r m (by omega)
  have hl : (∑ i : Fin m, ((n*h-(t+i.val) : ℕ) : ℤ)) ≤
      ∑ v ∈ range (K+1), ((h-v : ℕ) : ℤ) * y v := by
    rw [ht]
    linarith
  exact_mod_cast hl

/-- The lower partial first moment of the inventory dominates that of the
equally spaced row means. This is the only use of monotone counts apart
from constructing the columns. -/
lemma ramp_all {n K m t : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (y : ℕ → ℕ) (hy : ∀ i < K, y (i+1) ≤ y i)
    (hc : ∑ i ∈ range (K+1), y i = n*m)
    (hw : ∑ i ∈ range (K+1), i*y i = ∑ i : Fin m, (t+i.val)) (h : ℕ) :
    (∑ i : Fin m, (n*h-(t+i.val))) ≤ ∑ v ∈ range (K+1), (h-v)*y v := by
  by_cases hr : t ≤ n*h
  · by_cases hu : n*h < t+m
    · exact ramp_mid hn hm y hy hc hw hr hu
    apply Nat.le_of_add_le_add_right (b := ∑ i : Fin m, (t+i.val))
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin m, n*h := sum_congr rfl fun i _ => Nat.sub_add_cancel (by omega)
      _ = ∑ v ∈ range (K+1), h*y v := by
        rw [sum_const, ← mul_sum, hc]
        simp
        ring
      _ ≤ (∑ v ∈ range (K+1), (h-v)*y v) + ∑ i : Fin m, (t+i.val) := by
        rw [← hw, ← sum_add_distrib]
        refine sum_le_sum fun v _ => ?_
        rw [← add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
  · have he : (∑ i : Fin m, (n*h-(t+i.val))) = 0 :=
      sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (by omega)
    rw [he]
    exact Nat.zero_le _

lemma grid_inventory {n m K : ℕ} {y : ℕ → ℕ} (a : Fin n → Fin m → ℕ)
    (hy : ∑ i : Fin m, ∑ j : Fin n, ({a j i} : Multiset ℕ) = countMultiset K y)
    (f : ℕ → ℕ) :
    (∑ i : Fin m, ∑ j : Fin n, f (a j i)) =
      ∑ v ∈ range (K+1), f v * y v := by
  let L : Multiset ℕ →+ ℕ := {
    toFun := fun M => (M.map f).sum
    map_zero' := by simp
    map_add' := by intro x z; simp
  }
  have hs : ∀ v, L {v} = f v := by
    intro v
    change (Multiset.map f {v}).sum = _
    simp
  have hr : ∀ v, L (Multiset.replicate (y v) v) = f v * y v := by
    intro v
    change (Multiset.map f (Multiset.replicate (y v) v)).sum = _
    simp [Multiset.map_replicate, Multiset.sum_replicate, mul_comm]
  have hu := congrArg L hy
  simpa only [countMultiset, map_sum, hs, hr] using hu

lemma sorted_cut {n m t h : ℕ} (a : Fin n → Fin m → ℕ)
    (s : Finset (Fin m))
    (h₁ : ∀ i ∈ s, ∀ j, a j i ≤ h)
    (h₂ : ∀ i ∉ s, ∀ j, h ≤ a j i)
    (hr : (∑ i : Fin m, (n*h-(t+i.val))) ≤ ∑ i : Fin m, ∑ j : Fin n, (h - a j i)) :
    (∑ i ∈ s, ∑ j, a j i) ≤ ∑ i ∈ s, (t+i.val) := by
  have he : (∑ i ∈ s, ∑ j, (h - a j i)) = ∑ i, ∑ j, (h - a j i) := by
    refine sum_subset (subset_univ s) fun i _ hi => sum_eq_zero fun j _ => ?_
    exact Nat.sub_eq_zero_of_le (h₂ i hi j)
  have hlo : (∑ i ∈ s, (n*h-(t+i.val))) ≤ ∑ i ∈ s, ∑ j, (h - a j i) := by
    rw [he]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => Nat.zero_le _)).trans hr
  have hu : (∑ i ∈ s, ∑ j, a j i) + (∑ i ∈ s, ∑ j, (h - a j i)) =
      ∑ _ ∈ s, n*h := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← sum_add_distrib]
    simp [fun j => Nat.add_sub_of_le (h₁ i hi j)]
  have hw : (∑ _ ∈ s, n*h) ≤ (∑ i ∈ s, (t+i.val)) + (∑ i ∈ s, (n*h-(t+i.val))) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by omega
  omega

lemma grid_cuts {m t : ℕ} (f : Fin m → ℕ)
    (ht : ∑ i, f i = ∑ i : Fin m, (t+i.val))
    (hf : ∀ i : Fin m,
      ((∑ j : Fin m with j ≤ i, f j) ≤ ∑ j : Fin m with j ≤ i, (t+j.val)) ∨
      (∀ j, i ≤ j → f i + j.val ≤ f j + i.val)) :
    ∀ k : ℕ, (∑ i : Fin m with i.val < k, f i) ≤
      ∑ i : Fin m with i.val < k, (t+i.val) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < m
    · let i : Fin m := ⟨k, hk⟩
      have he : (univ.filter (fun j : Fin m => j.val < k+1)) =
          univ.filter (fun j : Fin m => j ≤ i) := by
        ext j
        simp [Fin.le_def, i]
      rw [he]
      rcases hf i with h|h
      · exact h
      by_cases hi : f i ≤ t+i.val
      · have he' : (univ.filter (fun j : Fin m => j ≤ i)) =
            insert i (univ.filter (fun j : Fin m => j.val < k)) := by
          ext j
          simp [Fin.le_def, Fin.ext_iff, i]
          omega
        have hn : i ∉ univ.filter (fun j : Fin m => j.val < k) := by simp [i]
        rw [he', sum_insert hn, sum_insert hn]
        exact add_le_add hi ih
      have hu : (∑ j : Fin m with ¬ j ≤ i, (t+j.val)) ≤
          ∑ j : Fin m with ¬ j ≤ i, f j := by
        refine sum_le_sum fun j hj => ?_
        have hj' := (mem_filter.mp hj).2
        have := h j (le_of_not_ge hj')
        omega
      have h₁ := sum_filter_add_sum_filter_not univ (fun j : Fin m => j ≤ i) f
      have h₂ := sum_filter_add_sum_filter_not univ (fun j : Fin m => j ≤ i)
        (fun j => t+j.val)
      omega
    · have he : (univ.filter (fun j : Fin m => j.val < k+1)) = univ := by
        ext j
        simp only [mem_filter, mem_univ, true_and, iff_true]
        omega
      rw [he]
      exact ht.le

lemma grid_ready (hl : H2) {n K m t : ℕ} (hn : 1 ≤ n) (hm : K+1 < m)
    (y : ℕ → ℕ) (hy : ∀ i < K, y (i+1) ≤ y i)
    (hc : ∑ i ∈ range (K+1), y i = n*m)
    (hw : ∑ i ∈ range (K+1), i*y i = ∑ i : Fin m, (t+i.val)) :
    ∃ a : Fin n → Fin m → ℕ,
      (∑ i, ∑ j, ({a j i} : Multiset ℕ)) = countMultiset K y ∧
      (∀ j i k, i ≤ k → a j i ≤ a j k ∧ a j k + i.val ≤ a j i + k.val) ∧
      (∑ i, ∑ j, a j i) = (∑ i : Fin m, (t+i.val)) ∧
      ∀ k : ℕ, (∑ i : Fin m with i.val < k, ∑ j, a j i) ≤
        ∑ i : Fin m with i.val < k, (t+i.val) := by
  obtain ⟨a, ha, hs, hd⟩ := hl n K m hn hm y hy hc
  have he : (∑ i, ∑ j, a j i) = ∑ i : Fin m, (t+i.val) :=
    (grid_inventory a ha id).trans hw
  refine ⟨a, ha, hs, he, grid_cuts _ he ?_⟩
  intro i
  rcases hd i with ⟨h, hb⟩|⟨j, hj⟩
  · left
    have hr := ramp_all hn (by omega) y hy hc hw h
    rw [← grid_inventory a ha (fun v => h-v)] at hr
    refine sorted_cut a _ ?_ ?_ hr
    · exact fun k hk l => (hb k l).1 (mem_filter.mp hk).2
    · intro k hk l
      exact (hb k l).2 (lt_of_not_ge (fun h => hk (mem_filter.mpr ⟨mem_univ _,h⟩)))
  · right
    intro k hk
    have h₁ := hj k hk
    have h₂ : (∑ u ∈ univ.erase j, a u i) ≤ ∑ u ∈ univ.erase j, a u k :=
      sum_le_sum fun u _ => (hs u i k hk).1
    rw [← add_sum_erase _ (fun u => a u i) (mem_univ j),
      ← add_sum_erase _ (fun u => a u k) (mem_univ j)]
    omega

lemma grid_last {m t : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (hs : ∀ i j, i ≤ j → a i ≤ a j ∧ a j + i.val ≤ a i + j.val)
    (ht : ∑ i, a i = ∑ i : Fin m, (t+i.val))
    (hf : ∀ k : ℕ, (∑ i : Fin m with i.val < k, a i) ≤
      ∑ i : Fin m with i.val < k, (t+i.val)) :
    ∀ i, a i = t+i.val := by
  let z : Fin m := ⟨0, hm⟩
  have he : (univ.filter fun i : Fin m => i.val < 1) = {z} := by
    ext i
    simp [Fin.ext_iff, z]
  have h := hf 1
  rw [he, sum_singleton, sum_singleton] at h
  have hul : ∀ i ∈ (univ : Finset (Fin m)), a i ≤ t+i.val := by
    intro i _
    have hb := (hs z i (by simp [z, Fin.le_def])).2
    have hz : z.val = 0 := rfl
    omega
  exact fun i => (sum_eq_sum_iff_of_le hul).mp ht i (mem_univ i)

/-- Permute two columns to combine them into one, then apply the same
procedure to the resulting shorter family. Permutations act on whole
columns, hence a second permutation just composes with the first. -/
lemma grid_permute (hp : H1) {m t : ℕ} (hm : 1 ≤ m)
    (n : ℕ) (a : Fin (n+1) → Fin m → ℕ)
    (hs : ∀ j i k, i ≤ k → a j i ≤ a j k ∧ a j k + i.val ≤ a j i + k.val)
    (ht : (∑ i, ∑ j, a j i) = ∑ i : Fin m, (t+i.val))
    (hf : ∀ k : ℕ, (∑ i : Fin m with i.val < k, ∑ j, a j i) ≤
        ∑ i : Fin m with i.val < k, (t+i.val)) :
    ∃ P : Fin (n+1) → Equiv.Perm (Fin m), ∀ i, ∑ j, a j (P j i) = t+i.val := by
  induction n with
  | zero =>
    refine ⟨fun _ => Equiv.refl _, ?_⟩
    simp only [Equiv.refl_apply]
    exact grid_last hm (a 0) (hs 0) ht hf
  | succ n ih =>
    let x := a 0
    let y := a (Fin.succ 0)
    let e := fun j : Fin n => a j.succ.succ
    let u := fun i => ∑ j, e j i
    have hu : Monotone u := by
      intro i j hij
      exact sum_le_sum fun k _ => (hs k.succ.succ i j hij).1
    have hrow : ∀ i, ∑ j, a j i = x i + y i + u i := by
      intro i
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
    simp only [hrow] at ht hf
    obtain ⟨p, q, hshape, hpre⟩ := hp m t hm x y u (hs 0) (hs (Fin.succ 0)) hu ht hf
    let z := fun i => x (p i) + y (q i)
    let b : Fin (n+1) → Fin m → ℕ := Fin.cons z e
    have hb : ∀ j i k, i ≤ k → b j i ≤ b j k ∧ b j k + i.val ≤ b j i + k.val := by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [b, Fin.cons_zero] using hshape
      · simpa only [b, e, Fin.cons_succ] using hs j.succ.succ
    have hcol : ∀ i, ∑ j, b j i = z i + u i := by
      intro i
      simp only [Fin.sum_univ_succ, b, Fin.cons_zero, Fin.cons_succ, u]
    have htot : (∑ i, ∑ j, b j i) = ∑ i : Fin m, (t+i.val) := by
      simp only [hcol, z, sum_add_distrib, Equiv.sum_comp]
      simpa only [sum_add_distrib] using ht
    have hff : ∀ k : ℕ, (∑ i : Fin m with i.val < k, ∑ j, b j i) ≤
        ∑ i : Fin m with i.val < k, (t+i.val) := by
      simp only [hcol]
      exact hpre
    obtain ⟨P, hP⟩ := ih b hb htot hff
    let Q : Fin (n+2) → Equiv.Perm (Fin m) :=
      Fin.cons ((P 0).trans p) (Fin.cons ((P 0).trans q) (fun j : Fin n => P j.succ))
    refine ⟨Q, fun i => ?_⟩
    rw [← hP i, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [b, Q, Fin.cons_zero, Fin.cons_succ, Equiv.trans_apply, z, x, y, e, add_assoc]

lemma grid_target {K m c : ℕ} (hm : 1 ≤ m) (hc : m-1 ≤ c)
    (y : ℕ → ℕ)
    (hw : (∑ i ∈ range (K+1), i*y i) + (∑ i : Fin m, i.val) = c*m) :
    (∑ i ∈ range (K+1), i*y i) = ∑ i : Fin m, (c+1-m+i.val) := by
  have he : (∑ i : Fin m, (c+1-m+i.val)) + (∑ i : Fin m, i.val) = c*m := by
    have hu := Equiv.sum_comp (Fin.revPerm (n := m)) (fun i => c+1-m+i.val)
    rw [← hu, ← sum_add_distrib]
    calc
      _ = ∑ _ : Fin m, c := by
        refine sum_congr rfl fun i _ => ?_
        simp only [Fin.revPerm_apply, Fin.val_rev]
        omega
      _ = c*m := by simp [mul_comm]
  omega

lemma grid_finish {n m c K : ℕ} {y : ℕ → ℕ} (hc : m-1 ≤ c)
    (a : Fin n → Fin m → ℕ) (P : Fin n → Equiv.Perm (Fin m))
    (ha : (∑ i, ∑ j, ({a j i} : Multiset ℕ)) = countMultiset K y)
    (hP : ∀ i, ∑ j, a j (P j i) = c+1-m+i.val) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n ∧ (B i).sum + i.val = c) ∧
      ∑ i, B i = countMultiset K y := by
  let B := fun i : Fin m => ∑ j, ({a j (P j i)} : Multiset ℕ)
  refine ⟨fun i => B i.rev, fun i => ⟨?_, ?_⟩, ?_⟩
  · simp [B, Multiset.card_sum]
  · simp only [B, Multiset.sum_sum, Multiset.sum_singleton, hP, Fin.val_rev]
    omega
  · calc
      _ = ∑ i, B i := Equiv.sum_comp Fin.revPerm B
      _ = ∑ i, ∑ j, ({a j i} : Multiset ℕ) := by
        dsimp only [B]
        rw [sum_comm, sum_comm (f := fun i j => ({a j i} : Multiset ℕ))]
        exact sum_congr rfl fun j _ =>
          Equiv.sum_comp (P j) (fun i => ({a j i} : Multiset ℕ))
      _ = _ := ha

theorem main : H1 → H2 → OMA.R_finance_monotone_count_vector_blocks_R3.H2 := by
  intro hp hl n K m c hn hm hu y hy hc hw
  obtain _|n := n
  · omega
  have he := grid_target (by omega) hu y hw
  obtain ⟨a, ha, hs, ht, hf⟩ := grid_ready hl hn hm y hy hc he
  obtain ⟨P, hP⟩ := grid_permute hp (by omega) n a hs ht hf
  exact grid_finish hu a P ha hP

end OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1
