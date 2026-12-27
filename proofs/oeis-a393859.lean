import OMAStatements.S_oeis_a393859
import Mathlib

namespace R393859
open OMA.S_oeis_a393859

theorem pow_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : ℕ → R) :
    ∀ k n, f (powSeq g k n) = powSeq (fun i => f (g i)) k n := by
  intro k
  induction k with
  | zero => intro n; simp only [powSeq]; split_ifs <;> simp
  | succ k ih => intro n; simp only [powSeq, map_sum, map_mul, ih]

theorem cmp_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u g : ℕ → R) (n : ℕ) :
    f (comp u g n) = comp (fun i => f (u i)) (fun i => f (g i)) n := by
  simp only [comp, map_sum, map_mul, pow_map]

theorem pow_congr {R : Type*} [CommRing R] (g g' : ℕ → R) (N : ℕ) (h : ∀ j ≤ N, g j = g' j) :
    ∀ k n, n ≤ N → powSeq g k n = powSeq g' k n := by
  intro k
  induction k with
  | zero => intro n _; simp only [powSeq]
  | succ k ih =>
    intro n hn
    simp only [powSeq]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [h i (le_trans hi' hn), ih (n - i) (le_trans (Nat.sub_le n i) hn)]

theorem pow_low {R : Type*} [CommRing R] (g : ℕ → R) (hg : g 0 = 0) :
    ∀ k n, n < k → powSeq g k n = 0 := by
  intro k
  induction k with
  | zero => intro n hn; exact absurd hn (Nat.not_lt_zero n)
  | succ k ih =>
    intro n hn
    simp only [powSeq]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; rw [hg, zero_mul]
    · rw [ih (n - i) (by omega), mul_zero]

def cm {R : Type*} [CommRing R] (m : R) (n : ℕ) : R := if n = 0 then 0 else m ^ (n - 1)

theorem cm_succ {R : Type*} [CommRing R] (m : R) (i : ℕ) :
    cm m (i + 1) = (if i = 0 then 1 else 0) + m * cm m i := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp [cm]
  · have hi : i ≠ 0 := Nat.pos_iff_ne_zero.mp h
    simp [cm, hi, mul_pow_sub_one hi]

theorem pow_rec {R : Type*} [CommRing R] (m : R) (c : ℕ → R) (h0 : c 0 = 0)
    (hs : ∀ i, c (i + 1) = (if i = 0 then 1 else 0) + m * c i) (k n : ℕ) :
    powSeq c (k + 1) (n + 1) = powSeq c k n + m * powSeq c (k + 1) n := by
  simp only [powSeq]
  rw [Finset.sum_range_succ']
  simp [h0, hs, Nat.add_sub_add_right, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

theorem cmp_one {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) :
    comp (cm (1 : R)) c n = ∑ k ∈ Finset.range n, powSeq c (k + 1) n := by
  rw [comp, Finset.sum_range_succ']
  simp [cm]

theorem cmp_cm {R : Type*} [CommRing R] (m : R) :
    ∀ n, comp (cm (1 : R)) (cm m) n = cm (m + 1) n := by
  intro n
  induction n with
  | zero => simp [comp, cm]
  | succ n ih =>
    rw [cm_succ, ← ih, cmp_one, cmp_one]
    simp only [pow_rec m (cm m) rfl (cm_succ m), Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_range_succ' (fun k => powSeq (cm m) k n),
      Finset.sum_range_succ (fun k => powSeq (cm m) (k + 1) n),
      pow_low (cm m) rfl _ _ (Nat.lt_succ_self n), add_zero, powSeq.eq_1]
    ring

theorem pow_diag {R : Type*} [CommRing R] (m : R) :
    ∀ k, powSeq (cm m) k k = 1
  | 0 => rfl
  | k + 1 => by
    rw [pow_rec m _ rfl (cm_succ m), pow_diag m k,
        pow_low (cm m) rfl _ _ (Nat.lt_succ_self k), mul_zero, add_zero]

-- Modulo 8: 7 = -1, so the inner series is x / (1 + x) and A = x / (1 - x).

theorem tgt8 (n : ℕ) :
    comp (cm (1 : ZMod 8)) (cm (-1 : ZMod 8)) n = if n = 1 then 1 else 0 := by
  rw [cmp_cm, neg_add_cancel]
  rcases n with _ | _ | k <;> simp [cm]

theorem inner8 (a : ℕ → ℤ) (m : ℕ)
    (h : ∀ j ≤ m, ((a j : ℤ) : ZMod 8) = cm (1 : ZMod 8) j) :
    ∀ j ≤ m + 1, ((innerSeq a j : ℤ) : ZMod 8) = cm (-1 : ZMod 8) j := by
  intro j hj
  match j, hj with
  | 0, _ | 1, _ => simp [innerSeq, cm]
  | i + 2, hj =>
    have h7 : (7 : ZMod 8) = -1 := by decide
    have hi : ((a (i + 1) : ℤ) : ZMod 8) = 1 := by
      simpa [cm] using h (i + 1) (by omega)
    simp [innerSeq, cm, hi, h7, pow_succ, mul_comm]

theorem cast_eq (a : ℕ → ℤ) (ha0 : a 0 = 0)
    (hc : ∀ n : ℕ, comp a (innerSeq a) n = if n = 1 then 1 else 0) :
    ∀ n, ((a n : ℤ) : ZMod 8) = cm (1 : ZMod 8) n := by
  let f := Int.castRingHom (ZMod 8)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [ha0, cm]
    | succ n =>
      have h (j : ℕ) (hj : j ≤ n) : f (a j) = cm 1 j := ih j (by omega)
      have hp (k : ℕ) := pow_congr (fun i => f (innerSeq a i)) (cm (-1)) (n + 1)
        (inner8 a n h) k (n + 1) le_rfl
      have e : comp (fun i => f (a i)) (fun i => f (innerSeq a i)) (n + 1) =
          comp (cm 1) (cm (-1)) (n + 1) := by
        rw [← cmp_map, hc, tgt8]
        split <;> simp
      simp only [comp, hp] at e
      rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1),
          pow_diag, mul_one, mul_one] at e
      refine add_left_cancel (e.trans (congrArg (· + cm (1 : ZMod 8) (n + 1)) ?_))
      exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj |> Nat.lt_succ_iff.mp)]

end R393859

theorem OMA.solution : type_of% @OMA.S_oeis_a393859.main := by
  intro a ha0 hc n hn
  apply (ZMod.intCast_eq_intCast_iff (a n) 1 8).mp
  simpa [R393859.cm, show n ≠ 0 by omega] using R393859.cast_eq a ha0 hc n
