import OMAStatements.S_oeis_a022344
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_oeis_a022344 Real
open scoped goldenRatio
namespace Wythoff

variable {F : ℤ → ℤ}
noncomputable def dd (F : ℤ → ℤ) (i : ℤ) := (F (i+1) : ℝ) - φ * F i

lemma fib2 (h : IsFibSeq F) (i : ℤ) : F (i+1+1) = F (i+1) + F i := by
  rw [add_assoc]; exact h i

lemma dd_succ (h : IsFibSeq F) (i : ℤ) : dd F (i+1) = (1-φ) * dd F i := by
  unfold dd
  rw [fib2 h]
  push_cast
  linear_combination (-(F i : ℝ)) * goldenRatio_sq

-- Minimize the sum of an adjacent positive pair. Moving back one
-- place would decrease it, so the preceding term is nonpositive.
lemma seed (h : IsFibSeq F) (hp : EventuallyPos F) :
    ∃ j, F j ≤ 0 ∧ 0 < F (j+1) ∧ 0 < F (j+1+1) := by
  obtain ⟨I,hI⟩ := hp
  let P (z : ℤ) := ∃ i, 0 < F i ∧ 0 < F (i+1) ∧ z = F i + F (i+1)
  have lo : ∃ b, ∀ z, P z → b ≤ z := by
    refine ⟨0,?_⟩; rintro z ⟨i,u,v,rfl⟩; omega
  obtain ⟨_,⟨i,u,v,rfl⟩,hm⟩ := Int.exists_least_of_bdd lo
    ⟨_,I,hI I le_rfl,hI (I+1) (by omega),rfl⟩
  refine ⟨i-1,?_⟩
  rw [sub_add_cancel]
  refine ⟨?_,u,v⟩
  by_contra! e
  have r := fib2 h (i-1)
  rw [sub_add_cancel] at r
  have := hm (F (i-1)+F i) ⟨i-1,e,by simpa using u,by simp⟩
  omega

lemma fib_eq {G H : ℤ → ℤ} (hG : IsFibSeq G) (hH : IsFibSeq H)
    (h0 : G 0 = H 0) (h1 : G 1 = H 1) (i : ℤ) : G i = H i := by
  suffices G i = H i ∧ G (i+1) = H (i+1) from this.1
  induction i using Int.induction_on with
  | zero => exact ⟨h0,h1⟩
  | succ k ih => exact ⟨ih.2,by rw [fib2 hG,fib2 hH,ih.1,ih.2]⟩
  | pred k ih =>
    have a := fib2 hG (-(k:ℤ)-1)
    have b := fib2 hH (-(k:ℤ)-1)
    rw [sub_add_cancel] at a b ⊢
    omega

lemma fib_shift {F : ℤ → ℤ} (hF : IsFibSeq F) (s : ℤ) : IsFibSeq (fun i => F (i + s)) := by
  intro i
  show F (i + 2 + s) = F (i + 1 + s) + F (i + s)
  rw [show i + 2 + s = (i + s) + 2 by ring, show i + 1 + s = (i + s) + 1 by ring]
  exact hF (i + s)

lemma fibExt_fib (a b : ℤ) : IsFibSeq (fibExt a b) := by
  intro i
  rcases i with k | k
  · show fibNat a b (k + 2) = fibNat a b (k + 1) + fibNat a b k
    rfl
  · rcases k with _ | _ | m
    · show b = a + (b - a)
      ring
    · show a = (b - a) + (2 * a - b)
      ring
    · have h2 : Int.negSucc (m + 2) + 2 = Int.negSucc m := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
      have h1 : Int.negSucc (m + 2) + 1 = Int.negSucc (m + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
      rw [h2, h1]
      show fibNeg a b m = fibNeg a b (m + 1) + (fibNeg a b m - fibNeg a b (m + 1))
      ring

def cc (F : ℤ → ℤ) (i : ℤ) : ℤ := F (i + 1) ^ 2 - F i * F (i + 2)

lemma cc_succ {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) : cc F (i + 1) = - cc F i := by
  unfold cc
  have e1 := hF i
  have e2 := hF (i + 1)
  rw [show i + 1 + 1 = i + 2 by ring] at e2 ⊢
  rw [e2, e1]
  ring


lemma cc_abs (hF : IsFibSeq F) (i : ℤ) : (cc F i).natAbs = (cc F 0).natAbs := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [cc_succ hF,Int.natAbs_neg,ih]
  | pred k ih =>
    have a := cc_succ hF (-(k:ℤ)-1)
    rw [sub_add_cancel] at a
    rw [← ih,a,Int.natAbs_neg]

lemma char_cc (F : ℤ → ℤ) : fibChar F = (cc F 0).natAbs := by
  unfold fibChar cc; norm_num

lemma row0 (n : ℕ) : wythoffRow n 0 = n := rfl
lemma row1 (n : ℕ) : wythoffRow n 1 = ⌊((n + 1 : ℕ) : ℝ) * φ⌋ := rfl
lemma row2 (n : ℕ) :
    wythoffRow n 2 = ⌊((n + 1 : ℕ) : ℝ) * φ⌋ + n := rfl

lemma floor_iff (n : ℕ) (z : ℤ) :
    ⌊((n + 1 : ℕ) : ℝ) * φ⌋ = z ↔
      (φ - 1 < (z : ℝ) - φ * n ∧
        (z : ℝ) - φ * n ≤ φ) := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith

def Good (F : ℤ → ℤ) (s : ℤ) := φ - 1 < dd F s ∧ dd F s ≤ φ

lemma appear_good {n : ℕ} {s : ℤ} (h : ∀ i, F (i+s) = wythoffRow n i) : Good F s := by
  have u := h 0
  have v := h 1
  rw [zero_add,row0] at u
  rw [add_comm,row1] at v
  unfold Good dd
  rw [u,v,Int.cast_natCast]
  exact (floor_iff n _).mp rfl

-- Once the error reaches the fundamental interval, every later error
-- stays in [-1, φ-1], disjoint from that interval.
lemma last (h : IsFibSeq F) {s b : ℤ} (hs : Good F s) (hb : Good F b) : b ≤ s := by
  by_contra! e
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, b = s+1+k := ⟨(b-s-1).toNat,by omega⟩
  suffices -1 ≤ dd F (s+1+k) ∧ dd F (s+1+k) ≤ φ-1 from (not_lt_of_ge this.2) hb.1
  clear hb e
  have q := sub_nonpos.mpr one_lt_goldenRatio.le
  induction k with
  | zero =>
    rw [Nat.cast_zero,add_zero,dd_succ h]
    constructor <;> linarith [goldenRatio_sq,one_lt_goldenRatio,
      mul_le_mul_of_nonpos_left hs.2 q,mul_le_mul_of_nonpos_left hs.1.le q]
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,dd_succ h]
    constructor <;> linarith [goldenRatio_sq,one_lt_goldenRatio,
      mul_le_mul_of_nonpos_left ih.1 q,mul_le_mul_of_nonpos_left ih.2 q]

-- Each double step above the interval decreases the error by more
-- than one, without overshooting the lower endpoint.
lemma good_exists (h : IsFibSeq F) (hp : EventuallyPos F) :
    ∃ s, Good F s ∧ 0 ≤ F s := by
  obtain ⟨j,a,u,v⟩ := seed h hp
  have p : φ-1 < dd F j := by
    have b : (1:ℝ) ≤ F (j+1) := by exact_mod_cast (show 1 ≤ F (j+1) by omega)
    unfold dd
    linarith [goldenRatio_lt_two,mul_nonpos_of_nonneg_of_nonpos goldenRatio_pos.le
      (show (F j:ℝ) ≤ 0 by exact_mod_cast a)]
  clear a
  obtain ⟨n,hn⟩ := exists_nat_gt (dd F j)
  induction n generalizing j with
  | zero => norm_num at hn; linarith [one_lt_goldenRatio]
  | succ n ih =>
    by_cases le : dd F j ≤ φ
    · refine ⟨j,⟨p,le⟩,?_⟩
      by_contra! neg
      have b : (F j:ℝ) ≤ -1 := by exact_mod_cast (show F j ≤ -1 by omega)
      unfold dd at le
      linarith [mul_le_mul_of_nonneg_left b goldenRatio_pos.le,
        show (0:ℝ) < F (j+1) by exact_mod_cast u]
    have gt := lt_of_not_ge le
    have step : dd F (j+1+1) = (2-φ)*dd F j := by
      rw [dd_succ h,dd_succ h,← mul_assoc]
      congr 1; linarith [goldenRatio_sq]
    have w := fib2 h (j+1)
    have z := fib2 h (j+1+1)
    apply ih (j+1+1) (by omega) (by omega)
    · rw [step]
      linarith [goldenRatio_sq,mul_lt_mul_of_pos_left gt (sub_pos.mpr goldenRatio_lt_two)]
    · rw [step]
      push_cast at hn
      linarith [goldenRatio_sq,mul_lt_mul_of_pos_left gt (sub_pos.mpr one_lt_goldenRatio)]

lemma appear_char {F : ℤ → ℤ} (hF : IsFibSeq F) {n : ℕ} (h : AppearsInRow F n) :
    fibChar F = a022344 n := by
  obtain ⟨s, hs⟩ := h
  rw [char_cc, ← cc_abs hF s]
  unfold cc a022344
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  rw [zero_add] at h0
  rw [add_comm] at h1 h2
  rw [h0, h1, h2, row0, row1, row2]
  congr 1
  ring

lemma part1 {F : ℤ → ℤ} (hF : IsFibSeq F) (hpos : EventuallyPos F) :
    ∃! n : ℕ, AppearsInRow F n ∧ fibChar F = a022344 n := by
  obtain ⟨s, ⟨hs1, hs2⟩, hnn⟩ := good_exists hF hpos
  have happ : AppearsInRow F (F s).toNat := by
    refine ⟨s, ?_⟩
    have hrow := fib_eq (fib_shift hF s) (fibExt_fib ((F s).toNat : ℤ)
      ⌊(((F s).toNat + 1 : ℕ) : ℝ) * φ⌋) ?_ ?_
    · exact hrow
    · show F (0 + s) = ((F s).toNat : ℤ)
      rw [zero_add, Int.toNat_of_nonneg hnn]
    · show F (1 + s) = ⌊(((F s).toNat + 1 : ℕ) : ℝ) * φ⌋
      symm
      rw [floor_iff]
      have hc : (((F s).toNat : ℕ) : ℝ) = (F s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hc, add_comm 1 s]
      unfold dd at hs1 hs2
      exact ⟨hs1, hs2⟩
  refine ⟨(F s).toNat, ⟨happ, appear_char hF happ⟩, ?_⟩
  rintro n' ⟨⟨s', hs'⟩, _⟩
  have hg := appear_good hs'
  have hss : s = s' := le_antisymm (last hF hg ⟨hs1,hs2⟩) (last hF ⟨hs1,hs2⟩ hg)
  have h0 := hs' 0
  rw [zero_add, row0, ← hss] at h0
  omega

def T3 (F1 F2 : ℤ → ℤ) (j : ℤ) : ℤ → ℤ := fun i => F1 i * F2 (j + 1) - F1 (i + 1) * F2 j

lemma T_fib {F1 : ℤ → ℤ} (hF1 : IsFibSeq F1) (F2 : ℤ → ℤ) (j : ℤ) :
    IsFibSeq (T3 F1 F2 j) := by
  intro i
  simp only [T3]
  have e1 := hF1 i
  have e2 := hF1 (i + 1)
  rw [show i + 1 + 2 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring] at e2
  rw [show i + 2 + 1 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring, e2, e1]
  ring

lemma T_shift {F1 F2 : ℤ → ℤ} (hF1 : IsFibSeq F1) (hF2 : IsFibSeq F2) (j i : ℤ) :
    T3 F1 F2 (j + 1) (i + 1) = - T3 F1 F2 j i := by
  simp only [T3]
  rw [show j + 1 + 1 = j + 2 by ring, show i + 1 + 1 = i + 2 by ring, hF1 i, hF2 j]
  ring

lemma T_cc {F1 F2 : ℤ → ℤ} (hF1 : IsFibSeq F1) (hF2 : IsFibSeq F2) (j : ℤ) :
    cc (T3 F1 F2 j) 0 = cc F1 0 * cc F2 j := by
  have a1 : F1 2 = F1 1 + F1 0 := hF1 0
  have a2 : F1 3 = F1 2 + F1 1 := hF1 1
  have b1 : F2 (j + 2) = F2 (j + 1) + F2 j := hF2 j
  simp only [cc, T3, zero_add]
  rw [show (1 : ℤ) + 1 = 2 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num, a2, a1, b1]
  ring

lemma T_rel {F1 F2 : ℤ → ℤ} (hF1 : IsFibSeq F1) (hF2 : IsFibSeq F2) (j0 j : ℤ) :
    (∃ t, ∀ i, T3 F1 F2 j (i + t) = T3 F1 F2 j0 i) ∨
    (∃ t, ∀ i, T3 F1 F2 j (i + t) = - T3 F1 F2 j0 i) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = j0 + k := ⟨j - j0, by ring⟩
  induction k using Int.induction_on with
  | zero => left; exact ⟨0, fun i => by simp⟩
  | succ k ih =>
    rcases ih with ⟨t,ht⟩ | ⟨t,ht⟩
    · right; refine ⟨t+1,fun i => ?_⟩
      rw [← add_assoc,← add_assoc,T_shift hF1 hF2,ht]
    · left; refine ⟨t+1,fun i => ?_⟩
      rw [← add_assoc,← add_assoc,T_shift hF1 hF2,ht,neg_neg]
  | pred k ih =>
    have back (t i : ℤ) : T3 F1 F2 (j0+(-(k:ℤ)-1)) (i+(t-1)) =
        -T3 F1 F2 (j0+ -(k:ℤ)) (i+t) := by
      have e := T_shift hF1 hF2 (j0+(-(k:ℤ)-1)) (i+(t-1))
      rw [add_assoc,sub_add_cancel,add_assoc i,sub_add_cancel] at e
      omega
    rcases ih with ⟨t,ht⟩ | ⟨t,ht⟩
    · right; exact ⟨t-1,fun i => by rw [back,ht]⟩
    · left; exact ⟨t-1,fun i => by rw [back,ht,neg_neg]⟩

end Wythoff

open Wythoff in
theorem OMA.solution : type_of% @OMA.S_oeis_a022344.main := by
  refine ⟨fun _ => part1, ?_⟩
  intro F1 F2 hF1 hpos1 hF2 hpos2 n m hn hm
  obtain ⟨s2,a,b,_⟩ := seed hF2 hpos2
  have hT : EventuallyPos (T3 F1 F2 s2) := by
    obtain ⟨I,hI⟩ := hpos1
    refine ⟨I,fun i hi => ?_⟩
    exact sub_pos.mpr (lt_of_le_of_lt
      (mul_nonpos_of_nonneg_of_nonpos (hI (i+1) (by omega)).le a)
      (mul_pos (hI i hi) b))
  obtain ⟨p, ⟨hpA, hpC⟩, hpU⟩ := part1 (T_fib hF1 F2 s2) hT
  have hchar : ∀ j, fibChar (T3 F1 F2 j) = a022344 n * a022344 m := by
    intro j
    rw [char_cc, T_cc hF1 hF2, Int.natAbs_mul, cc_abs hF2 j, ← char_cc,
      ← char_cc, appear_char hF1 hn, appear_char hF2 hm]
  refine ⟨p, ⟨?_, ⟨s2, T_fib hF1 F2 s2, hT, hpA, hpC⟩, fun j => ?_⟩, ?_⟩
  · rw [← hpC, hchar]
  · refine ⟨T_fib hF1 F2 j, (hchar j).trans ((hchar s2).symm.trans hpC), ?_⟩
    obtain ⟨s3, hs3⟩ := hpA
    rcases T_rel hF1 hF2 s2 j with ⟨t, ht⟩ | ⟨t, ht⟩
    · left; refine ⟨s3 + t, fun i => ?_⟩
      show T3 F1 F2 j (i + (s3 + t)) = wythoffRow p i
      rw [← add_assoc, ht, hs3]
    · right; refine ⟨s3 + t, fun i => ?_⟩
      show - T3 F1 F2 j (i + (s3 + t)) = wythoffRow p i
      rw [← add_assoc, ht, neg_neg, hs3]
  · rintro p' ⟨_, ⟨j', _, hpos', ⟨s', hs'⟩, _⟩, _⟩
    have happ' : AppearsInRow (T3 F1 F2 s2) p' := by
      rcases T_rel hF1 hF2 s2 j' with ⟨t, ht⟩ | ⟨t, ht⟩
      · refine ⟨s' - t, fun i => ?_⟩
        rw [← ht, show i + (s' - t) + t = i + s' by ring]
        exact hs' i
      · exfalso
        obtain ⟨I1, hI1⟩ := hpos'
        obtain ⟨I2, hI2⟩ := hT
        have h1 : 0 < T3 F1 F2 j' (max I1 (I2 + t)) := hI1 _ (le_max_left _ _)
        have h2 : 0 < T3 F1 F2 s2 (max I1 (I2 + t) - t) := hI2 _ (by omega)
        have h3 := ht (max I1 (I2 + t) - t)
        rw [show max I1 (I2 + t) - t + t = max I1 (I2 + t) by ring] at h3
        linarith
    exact hpU p' ⟨happ', appear_char (T_fib hF1 F2 s2) happ'⟩
