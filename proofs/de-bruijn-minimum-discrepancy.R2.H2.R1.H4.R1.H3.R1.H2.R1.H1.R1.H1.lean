import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Finite 1D difference-word certificates for 6 <= k <= 9 with a kernel-checked linear-time verifier.

namespace OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

open scoped Fin.CommRing

def Lval (k : ℕ) : ℕ := k ^ 2 - 1

lemma Lval_ge {k : ℕ} (hk : 6 ≤ k) : 35 ≤ Lval k := by
  unfold Lval
  have : 36 ≤ k ^ 2 := by nlinarith
  omega

lemma Lval_pos {k : ℕ} (hk : 6 ≤ k) : 0 < Lval k := by
  have := Lval_ge hk
  omega

def ext {k : ℕ} [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k) (n : ℕ) : Fin k :=
  w ⟨n % Lval k, Nat.mod_lt _ (Lval_pos hk)⟩ - ((n / Lval k : ℕ) : Fin k)

def stepDiff {k : ℕ} [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k) (n : ℕ) : Fin k :=
  ext hk w (n + 1) - ext hk w n

def prefCount {k : ℕ} [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k) (t : ℕ) (a : Fin k) : ℤ :=
  (((List.range t).filter fun i => ext hk w i == a).length : ℤ)

def Hr {k : ℕ} (r a : Fin k) : ℤ :=
  if a.val < r.val then 1 else if a.val = r.val then -1 else 0

def HD {k : ℕ} (i a : Fin k) : ℤ :=
  if a.val < i.val then 1 else 0

lemma prefCount_zero {k : ℕ} [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k) (a : Fin k) :
    prefCount hk w 0 a = 0 := by
  simp [prefCount]

lemma prefCount_succ {k : ℕ} [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k) (t : ℕ) (a : Fin k) :
    prefCount hk w (t + 1) a = prefCount hk w t a + if ext hk w t = a then 1 else 0 := by
  unfold prefCount
  rw [List.range_succ, List.filter_append, List.length_append, Nat.cast_add]
  congr 1
  simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
  split_ifs <;> simp

def pairIdx (k : ℕ) (p : Fin k × Fin k) : ℕ := k * p.1.val + p.2.val

lemma pairIdx_lt {k : ℕ} (p : Fin k × Fin k) : pairIdx k p < k * k := by
  unfold pairIdx
  calc k * p.1.val + p.2.val < k * p.1.val + k := Nat.add_lt_add_left p.2.isLt _
    _ = k * (p.1.val + 1) := (Nat.mul_succ _ _).symm
    _ ≤ k * k := Nat.mul_le_mul_left _ p.1.isLt

lemma pairIdx_inj {k : ℕ} {p q : Fin k × Fin k} (h : pairIdx k p = pairIdx k q) : p = q := by
  unfold pairIdx at h
  have h2 := congrArg (· % k) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt, Nat.mod_eq_of_lt q.2.isLt] at h2
  rw [h2] at h
  have hk0 : 0 < k := Nat.zero_lt_of_lt q.2.isLt
  have h1 := Nat.mul_left_cancel hk0 (Nat.add_right_cancel h)
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

def orBits {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: l => 2 ^ f x ||| orBits f l

lemma orBits_testBit_true {α : Type} {f : α → ℕ} {l : List α} {i : ℕ}
    (h : (orBits f l).testBit i = true) : ∃ x ∈ l, f x = i := by
  induction l with
  | nil => simp [orBits] at h
  | cons a l ih =>
    rw [orBits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem a hx, rfl⟩

lemma orBits_testBit_of_mem {α : Type} {f : α → ℕ} {l : List α} {x : α} (hx : x ∈ l) :
    (orBits f l).testBit (f x) = true := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [orBits, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hx with rfl | h
    · left; rw [Nat.testBit_two_pow, decide_eq_true_eq]
    · right; exact ih h

def pairMask {k : ℕ} [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k) : ℕ :=
  orBits (fun t : Fin (Lval k) => pairIdx k (stepDiff hk w t.val, stepDiff hk w (t.val + 1)))
    (List.finRange (Lval k))

def targetMask (k : ℕ) : ℕ := (2 ^ (k * k) - 1) ^^^ 2 ^ (k + 1)

lemma checkPairs_sound {k : ℕ} [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k)
    (hm : pairMask hk w = targetMask k) :
    (∀ t : Fin (Lval k), (stepDiff hk w t.val, stepDiff hk w (t.val + 1)) ≠ (1, 1)) ∧
    Function.Injective (fun t : Fin (Lval k) => (stepDiff hk w t.val, stepDiff hk w (t.val + 1))) := by
  let f : Fin (Lval k) → Fin k × Fin k := fun t => (stepDiff hk w t.val, stepDiff hk w (t.val + 1))
  have h1val : (1 : Fin k).val = 1 := by
    change 1 % k = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h11idx : pairIdx k (1, 1) = k + 1 := by
    unfold pairIdx; rw [h1val, mul_one]
  have hno : ∀ t : Fin (Lval k), f t ≠ (1, 1) := by
    intro t ht
    have hbit : (pairMask hk w).testBit (k + 1) = true := by
      have := orBits_testBit_of_mem (f := fun t => pairIdx k (f t)) (List.mem_finRange t)
      rwa [ht, h11idx] at this
    rw [hm, targetMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow] at hbit
    have hlt : k + 1 < k * k := by nlinarith
    simp [hlt] at hbit
  refine ⟨hno, ?_⟩
  let g : Fin (Lval k) → {p : Fin k × Fin k // p ≠ (1, 1)} := fun t => ⟨f t, hno t⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨p, hp⟩
    have hidx_ne : pairIdx k p ≠ k + 1 := by
      intro heq
      apply hp
      exact pairIdx_inj (heq.trans h11idx.symm)
    have hbit : (pairMask hk w).testBit (pairIdx k p) = true := by
      rw [hm, targetMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
      have hlt := pairIdx_lt p
      simp [hlt, Ne.symm hidx_ne]
    obtain ⟨t, _, ht⟩ := orBits_testBit_true hbit
    exact ⟨t, Subtype.ext (pairIdx_inj ht)⟩
  have hcard : Fintype.card (Fin (Lval k)) = Fintype.card {p : Fin k × Fin k // p ≠ (1, 1)} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_prod, Fintype.card_fin]
    unfold Lval
    rw [sq]
  have hinj_g : Function.Injective g :=
    ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, hcard⟩).1
  intro t1 t2 heq
  exact hinj_g (Subtype.ext heq)

def incAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, 0 => (x + 1) :: xs
  | x :: xs, i + 1 => x :: incAt xs i

lemma getD_incAt (l : List ℕ) (i j : ℕ) (hj : j < l.length) :
    (incAt l i).getD j 0 = l.getD j 0 + if i = j then 1 else 0 := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp [incAt]
      | succ j => simp [incAt]
    | succ i =>
      cases j with
      | zero => simp [incAt]
      | succ j =>
        simp only [incAt, List.getD_cons_succ, Nat.succ.injEq]
        exact ih i j (by simp at hj; omega)

lemma length_incAt (l : List ℕ) (i : ℕ) : (incAt l i).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp [incAt]
    | succ i => simp [incAt, ih]

def checkBoundsCnt (k : ℕ) (cnt : List ℕ) : Bool :=
  let c0 : ℤ := (cnt.getD 0 0 : ℤ)
  (List.range k).all fun v =>
    (v == 0 || (decide (0 ≤ c0 - (cnt.getD v 0 : ℤ)) && decide (c0 - (cnt.getD v 0 : ℤ) ≤ 3))) &&
    (List.range k).all fun u =>
      (!(decide (0 < u) && decide (u < v)) ||
        (decide (-1 ≤ (cnt.getD u 0 : ℤ) - (cnt.getD v 0 : ℤ)) &&
         decide ((cnt.getD u 0 : ℤ) - (cnt.getD v 0 : ℤ) ≤ 2)))

def checkFinalCnt (k : ℕ) (cnt : List ℕ) : Bool :=
  (List.range k).all fun a =>
    decide ((cnt.getD a 0 : ℤ) = (k : ℤ) + (if a = 0 then 1 else if a = k - 1 then -2 else 0))

def checkContactCnt (k : ℕ) [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k)
    (t0 : Fin (Lval k)) (m0 : Fin k) (cnt : List ℕ) : Bool :=
  decide (w t0 = ((t0.val : Fin k) - 1)) &&
  decide (stepDiff hk w t0.val = 1) &&
  (List.finRange k).all fun a =>
    (List.finRange k).all fun b =>
      decide ((Hr (-m0) a + (cnt.getD (a + m0).val 0 : ℤ)) -
              (Hr (-m0) b + (cnt.getD (b + m0).val 0 : ℤ)) =
              HD (w t0 - m0) a - HD (w t0 - m0) b)

def scanCnt {k : ℕ} [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k)
    (t0 : Fin (Lval k)) (m0 : Fin k) : ℕ → ℕ → List ℕ → Bool
  | 0, _, cnt => checkBoundsCnt k cnt && checkFinalCnt k cnt
  | r + 1, t, cnt =>
      checkBoundsCnt k cnt &&
      (if t = t0.val then checkContactCnt k hk w t0 m0 cnt else true) &&
      scanCnt hk w t0 m0 r (t + 1) (incAt cnt (ext hk w t).val)

lemma checkBoundsCnt_sound {k : ℕ} [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k)
    (t : ℕ) (cnt : List ℕ)
    (hinv : ∀ a : Fin k, (cnt.getD a.val 0 : ℤ) = prefCount hk w t a)
    (hchk : checkBoundsCnt k cnt = true) :
    (∀ v : Fin k, v ≠ 0 →
      0 ≤ prefCount hk w t 0 - prefCount hk w t v ∧
      prefCount hk w t 0 - prefCount hk w t v ≤ 3) ∧
    (∀ u v : Fin k, 0 < u.val → u.val < v.val →
      -1 ≤ prefCount hk w t u - prefCount hk w t v ∧
      prefCount hk w t u - prefCount hk w t v ≤ 2) := by
  unfold checkBoundsCnt at hchk
  rw [List.all_eq_true] at hchk
  constructor
  · intro v hv
    have h1 := hchk v.val (List.mem_range.mpr v.isLt)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
    have h2 := h1.1.resolve_left hv0
    have h0 := hinv 0
    have hvv := hinv v
    simp only [Fin.val_zero] at h0
    rw [← h0, ← hvv]
    exact h2
  · intro u v hu huv
    have h1 := hchk v.val (List.mem_range.mpr v.isLt)
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have h2 := h1.2 u.val (List.mem_range.mpr u.isLt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
      decide_eq_false_iff_not, decide_eq_true_eq] at h2
    have h3 : -1 ≤ (cnt.getD u.val 0 : ℤ) - (cnt.getD v.val 0 : ℤ) ∧
        (cnt.getD u.val 0 : ℤ) - (cnt.getD v.val 0 : ℤ) ≤ 2 := by
      rcases h2 with (h | h) | h
      · exact absurd hu h
      · exact absurd huv h
      · exact h
    rw [← hinv u, ← hinv v]
    exact h3

lemma scanCnt_sound {k : ℕ} [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k)
    (t0 : Fin (Lval k)) (m0 : Fin k) :
    ∀ (r t : ℕ) (cnt : List ℕ),
      t + r = Lval k →
      cnt.length = k →
      (∀ a : Fin k, (cnt.getD a.val 0 : ℤ) = prefCount hk w t a) →
      scanCnt hk w t0 m0 r t cnt = true →
      (∀ s, t ≤ s → s ≤ Lval k →
        (∀ v : Fin k, v ≠ 0 →
          0 ≤ prefCount hk w s 0 - prefCount hk w s v ∧
          prefCount hk w s 0 - prefCount hk w s v ≤ 3) ∧
        (∀ u v : Fin k, 0 < u.val → u.val < v.val →
          -1 ≤ prefCount hk w s u - prefCount hk w s v ∧
          prefCount hk w s u - prefCount hk w s v ≤ 2)) ∧
      (∀ a : Fin k, prefCount hk w (Lval k) a =
        (k : ℤ) + (if a.val = 0 then 1 else if a.val = k - 1 then -2 else 0)) ∧
      (t ≤ t0.val →
        w t0 = ((t0.val : Fin k) - 1) ∧
        stepDiff hk w t0.val = 1 ∧
        ∀ a b : Fin k,
          (Hr (-m0) a + prefCount hk w t0.val (a + m0)) -
            (Hr (-m0) b + prefCount hk w t0.val (b + m0)) =
          HD (w t0 - m0) a - HD (w t0 - m0) b) := by
  intro r
  induction r with
  | zero =>
    intro t cnt htr hlen hinv hscan
    have htL : t = Lval k := by omega
    subst htL
    simp only [scanCnt, Bool.and_eq_true] at hscan
    refine ⟨?_, ?_, ?_⟩
    · intro s hs1 hs2
      have hs : s = Lval k := by omega
      subst hs
      exact checkBoundsCnt_sound hk w (Lval k) cnt hinv hscan.1
    · intro a
      unfold checkFinalCnt at hscan
      rw [List.all_eq_true] at hscan
      have h1 := hscan.2 a.val (List.mem_range.mpr a.isLt)
      rw [decide_eq_true_eq] at h1
      rw [← hinv a]
      exact h1
    · intro hle
      have := t0.isLt
      omega
  | succ r ih =>
    intro t cnt htr hlen hinv hscan
    simp only [scanCnt, Bool.and_eq_true] at hscan
    have hinv_next : ∀ a : Fin k, ((incAt cnt (ext hk w t).val).getD a.val 0 : ℤ) =
        prefCount hk w (t + 1) a := by
      intro a
      rw [getD_incAt cnt (ext hk w t).val a.val (by omega), Nat.cast_add, hinv a, prefCount_succ]
      congr 1
      have hiff : (ext hk w t).val = a.val ↔ ext hk w t = a := ⟨Fin.ext, congrArg Fin.val⟩
      simp only [hiff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hrec := ih (t + 1) (incAt cnt (ext hk w t).val) (by omega)
      (by rw [length_incAt, hlen]) hinv_next hscan.2
    refine ⟨?_, hrec.2.1, ?_⟩
    · intro s hs1 hs2
      by_cases hst : s = t
      · subst s
        exact checkBoundsCnt_sound hk w t cnt hinv hscan.1.1
      · exact hrec.1 s (by omega) hs2
    · intro hle
      by_cases htt0 : t = t0.val
      · have hchk := hscan.1.2
        rw [if_pos htt0] at hchk
        unfold checkContactCnt at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        refine ⟨hchk.1.1, hchk.1.2, fun a b => ?_⟩
        have hab := hchk.2 a (List.mem_finRange a) b (List.mem_finRange b)
        rw [← htt0, ← hinv (a + m0), ← hinv (b + m0)]
        exact hab
      · exact hrec.2.2 (by omega)

def checkDiffWord {k : ℕ} [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k)
    (t0 : Fin (Lval k)) (m0 : Fin k) : Bool :=
  decide (w ⟨0, by have := Lval_ge hk; omega⟩ = 0) &&
  decide (w ⟨1, by have := Lval_ge hk; omega⟩ = 0) &&
  decide (w ⟨2, by have := Lval_ge hk; omega⟩ = 0) &&
  decide (w ⟨3, by have := Lval_ge hk; omega⟩ = 1) &&
  decide (pairMask hk w = targetMask k) &&
  scanCnt hk w t0 m0 (Lval k) 0 (List.replicate k (0 : ℕ))

lemma checkDiffWord_sound {k : ℕ} [NeZero k] (hk : 6 ≤ k) (w : Fin (Lval k) → Fin k)
    (t0 : Fin (Lval k)) (m0 : Fin k) (h : checkDiffWord hk w t0 m0 = true) :
    let L := k ^ 2 - 1
    ∃ (w' : Fin L → Fin k),
      let ext' := fun n : ℕ =>
        w' ⟨n % L, Nat.mod_lt _ (by have : 36 ≤ k ^ 2 := (by nlinarith); omega)⟩ - ((n / L : ℕ) : Fin k)
      let stepDiff' := fun n : ℕ => ext' (n + 1) - ext' n
      let prefCount' := fun (t : ℕ) (a : Fin k) =>
        (((List.range t).filter fun i => ext' i == a).length : ℤ)
      let Hr' := fun (r a : Fin k) =>
        if a.val < r.val then (1 : ℤ) else if a.val = r.val then -1 else 0
      let HD' := fun (i a : Fin k) =>
        if a.val < i.val then (1 : ℤ) else 0
      w' ⟨0, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
      w' ⟨1, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
      w' ⟨2, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
      w' ⟨3, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 1 ∧
      (∀ t : Fin L, (stepDiff' t.val, stepDiff' (t.val + 1)) ≠ (1, 1)) ∧
      Function.Injective (fun t : Fin L => (stepDiff' t.val, stepDiff' (t.val + 1))) ∧
      (∀ a : Fin k, prefCount' L a =
        (k : ℤ) + (if a.val = 0 then 1 else if a.val = k - 1 then -2 else 0)) ∧
      (∀ t ≤ L, ∀ v : Fin k, v ≠ 0 →
        0 ≤ prefCount' t 0 - prefCount' t v ∧ prefCount' t 0 - prefCount' t v ≤ 3) ∧
      (∀ t ≤ L, ∀ u v : Fin k, 0 < u.val → u.val < v.val →
        -1 ≤ prefCount' t u - prefCount' t v ∧ prefCount' t u - prefCount' t v ≤ 2) ∧
      (∃ (t : Fin L) (m : Fin k),
        w' t = ((t.val : Fin k) - 1) ∧
        stepDiff' t.val = 1 ∧
        ∀ a b : Fin k,
          (Hr' (-m) a + prefCount' t.val (a + m)) - (Hr' (-m) b + prefCount' t.val (b + m)) =
          HD' (w' t - m) a - HD' (w' t - m) b) := by
  unfold checkDiffWord at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩, hpm⟩, hsc⟩ := h
  have hp := checkPairs_sound hk w hpm
  have hinv0 : ∀ a : Fin k, ((List.replicate k (0 : ℕ)).getD a.val 0 : ℤ) = prefCount hk w 0 a := by
    intro a
    rw [prefCount_zero]
    simp [List.getD_eq_getElem?_getD, a.isLt]
  have hs := scanCnt_sound hk w t0 m0 (Lval k) 0 (List.replicate k (0 : ℕ)) (by omega)
    (List.length_replicate) hinv0 hsc
  exact ⟨w, hw0, hw1, hw2, hw3, hp.1, hp.2, hs.2.1,
    fun t ht => (hs.1 t (Nat.zero_le t) ht).1,
    fun t ht => (hs.1 t (Nat.zero_le t) ht).2,
    ⟨t0, m0, hs.2.2 (Nat.zero_le _)⟩⟩

def listToWord (k : ℕ) [NeZero k] (l : List ℕ) (t : Fin (Lval k)) : Fin k :=
  (l.getD t.val 0 : Fin k)

def w6 : List ℕ :=
  [0, 0, 0, 1, 1, 4, 3, 5, 2, 2, 1, 2, 4, 3, 0, 3, 5, 5, 3, 0, 1, 4, 2, 4, 5, 4, 3, 1, 0, 0, 2, 4, 2, 3, 1]

def w7 : List ℕ :=
  [0, 0, 0, 1, 3, 1, 6, 2, 2, 5, 4, 4, 2, 1, 3, 6, 3, 5, 4, 0, 5, 6, 5, 3, 0, 0, 2, 4, 1, 6, 6, 3, 4, 1, 5, 1, 2, 0, 2, 2, 1, 5, 4, 3, 4, 0, 3, 5]

def w8 : List ℕ :=
  [0, 0, 0, 1, 5, 1, 3, 4, 2, 2, 5, 3, 6, 7, 4, 6, 6, 0, 3, 7, 4, 2, 1, 7, 1, 5, 0, 5, 2, 3, 2, 3, 6, 0, 7, 4, 7, 6, 5, 1, 2, 4, 1, 0, 0, 5, 1, 7, 3, 3, 2, 4, 6, 4, 5, 5, 1, 0, 3, 6, 6, 4, 2]

def w9 : List ℕ :=
  [0, 0, 0, 1, 6, 1, 8, 7, 4, 2, 5, 3, 1, 6, 4, 8, 2, 5, 7, 3, 0, 2, 8, 2, 6, 1, 0, 7, 4, 3, 5, 3, 4, 3, 4, 7, 8, 5, 6, 1, 6, 7, 0, 0, 2, 4, 5, 3, 5, 8, 8, 7, 6, 1, 2, 2, 0, 0, 5, 1, 4, 3, 6, 3, 8, 7, 7, 4, 1, 1, 5, 2, 6, 6, 0, 5, 7, 2, 4, 3]

theorem cert6 : checkDiffWord (by omega : 6 ≤ 6) (listToWord 6 w6) ⟨23, by decide⟩ 0 = true := by
  decide +kernel

theorem cert7 : checkDiffWord (by omega : 6 ≤ 7) (listToWord 7 w7) ⟨20, by decide⟩ 0 = true := by
  decide +kernel

theorem cert8 : checkDiffWord (by omega : 6 ≤ 8) (listToWord 8 w8) ⟨53, by decide⟩ 0 = true := by
  decide +kernel

theorem cert9 : checkDiffWord (by omega : 6 ≤ 9) (listToWord 9 w9) ⟨31, by decide⟩ 0 = true := by
  decide +kernel

end OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro k _ hk hle
  have hcases : k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.checkDiffWord_sound
      hk _ _ _ OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.cert6
  · exact OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.checkDiffWord_sound
      hk _ _ _ OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.cert7
  · exact OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.checkDiffWord_sound
      hk _ _ _ OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.cert8
  · exact OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.checkDiffWord_sound
      hk _ _ _ OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.cert9
