import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Reduction de-bruijn-minimum-discrepancy.R2.H2.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R2 of step de-bruijn-minimum-discrepancy.R2.H2.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @Cameron-Lyons
-- Reduces the open-word target (k >= 10) to cyclic marked difference words of
-- period k^2 (eliminating the shift parameter m, asymmetric terminal counts,
-- and omitted pair (1, 1)), discharges 10 <= k <= 16 directly in the kernel,
-- and splits k >= 17 into four disjoint arithmetic classes.

namespace OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R2

open scoped Fin.CommRing

def H1 : Prop :=
  ∀ (k : ℕ) [NeZero k], 17 ≤ k → ¬(2 ∣ k) → ¬(3 ∣ k) → ¬(5 ∣ k) → ¬(7 ∣ k) →
  ∃ v : ℕ → Fin k,
    let d := fun i => v (i + 1) - v i
    let c := fun (t : ℕ) (a : Fin k) => (((List.range t).filter fun i => v i == a).length : ℤ)
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 1 ∧
    (∀ i ≥ k ^ 2, v i = 0) ∧
    Set.InjOn (fun i => (d i, d (i + 1))) (Set.Iio (k ^ 2)) ∧
    (∀ a, c (k ^ 2) a = k) ∧
    (∀ t ≤ k ^ 2,
      (∀ a ≠ 0, 0 ≤ c t 0 - c t a ∧ c t 0 - c t a ≤ 3) ∧
      (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ c t a - c t b ∧ c t a - c t b ≤ 2)) ∧
    ∃ t < k ^ 2 - 1, d t = 1 ∧ d (t + 1) = 1 ∧
      ∃ z : ℤ, ∀ a : Fin k,
        c t a = z + (if a = 0 then 1 else 0) + (if a.val < (v t).val then 1 else 0)

def H2 : Prop :=
  ∀ (k : ℕ) [NeZero k], 17 ≤ k → (6 ∣ k ∨ 9 ∣ k ∨ (k % 2 = 1 ∧ 7 ∣ k)) →
  ∃ v : ℕ → Fin k,
    let d := fun i => v (i + 1) - v i
    let c := fun (t : ℕ) (a : Fin k) => (((List.range t).filter fun i => v i == a).length : ℤ)
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 1 ∧
    (∀ i ≥ k ^ 2, v i = 0) ∧
    Set.InjOn (fun i => (d i, d (i + 1))) (Set.Iio (k ^ 2)) ∧
    (∀ a, c (k ^ 2) a = k) ∧
    (∀ t ≤ k ^ 2,
      (∀ a ≠ 0, 0 ≤ c t 0 - c t a ∧ c t 0 - c t a ≤ 3) ∧
      (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ c t a - c t b ∧ c t a - c t b ≤ 2)) ∧
    ∃ t < k ^ 2 - 1, d t = 1 ∧ d (t + 1) = 1 ∧
      ∃ z : ℤ, ∀ a : Fin k,
        c t a = z + (if a = 0 then 1 else 0) + (if a.val < (v t).val then 1 else 0)

def H3 : Prop :=
  ∀ (k : ℕ) [NeZero k], 17 ≤ k → k % 2 = 1 → (3 ∣ k ∨ 5 ∣ k) → ¬(9 ∣ k) → ¬(7 ∣ k) →
  ∃ v : ℕ → Fin k,
    let d := fun i => v (i + 1) - v i
    let c := fun (t : ℕ) (a : Fin k) => (((List.range t).filter fun i => v i == a).length : ℤ)
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 1 ∧
    (∀ i ≥ k ^ 2, v i = 0) ∧
    Set.InjOn (fun i => (d i, d (i + 1))) (Set.Iio (k ^ 2)) ∧
    (∀ a, c (k ^ 2) a = k) ∧
    (∀ t ≤ k ^ 2,
      (∀ a ≠ 0, 0 ≤ c t 0 - c t a ∧ c t 0 - c t a ≤ 3) ∧
      (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ c t a - c t b ∧ c t a - c t b ≤ 2)) ∧
    ∃ t < k ^ 2 - 1, d t = 1 ∧ d (t + 1) = 1 ∧
      ∃ z : ℤ, ∀ a : Fin k,
        c t a = z + (if a = 0 then 1 else 0) + (if a.val < (v t).val then 1 else 0)

def H4 : Prop :=
  ∀ (k : ℕ) [NeZero k], 17 ≤ k → k % 2 = 0 → ¬(6 ∣ k) →
  ∃ v : ℕ → Fin k,
    let d := fun i => v (i + 1) - v i
    let c := fun (t : ℕ) (a : Fin k) => (((List.range t).filter fun i => v i == a).length : ℤ)
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 1 ∧
    (∀ i ≥ k ^ 2, v i = 0) ∧
    Set.InjOn (fun i => (d i, d (i + 1))) (Set.Iio (k ^ 2)) ∧
    (∀ a, c (k ^ 2) a = k) ∧
    (∀ t ≤ k ^ 2,
      (∀ a ≠ 0, 0 ≤ c t 0 - c t a ∧ c t 0 - c t a ≤ 3) ∧
      (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ c t a - c t b ∧ c t a - c t b ≤ 2)) ∧
    ∃ t < k ^ 2 - 1, d t = 1 ∧ d (t + 1) = 1 ∧
      ∃ z : ℤ, ∀ a : Fin k,
        c t a = z + (if a = 0 then 1 else 0) + (if a.val < (v t).val then 1 else 0)

section CyclicToOpen

variable {k : ℕ} [NeZero k]

private def cnt (w : ℕ → Fin k) (t : ℕ) (a : Fin k) : ℤ :=
  (((List.range t).filter fun i => w i == a).length : ℤ)

private def delta (x a : Fin k) : ℤ := if a = x then 1 else 0

private def low (x a : Fin k) : ℤ := if a.val < x.val then 1 else 0

private def bal (p : Fin k → ℤ) : Prop :=
  (∀ a ≠ 0, 0 ≤ p 0 - p a ∧ p 0 - p a ≤ 3) ∧
  (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ p a - p b ∧ p a - p b ≤ 2)

private def bnd (q : Fin k → ℤ) : Prop :=
  ∀ a b : Fin k, a.val < b.val → -1 ≤ q a - q b ∧ q a - q b ≤ 2

private def prof (p : Fin k → ℤ) (x : Fin k) : Prop :=
  ∃ z : ℤ, ∀ a, p a = z + delta 0 a + low x a

private def df (w : ℕ → Fin k) (i : ℕ) : Fin k := w (i + 1) - w i

private def ed (w : ℕ → Fin k) (i : ℕ) : Fin k × Fin k := (df w i, df w (i + 1))

private def del (v : ℕ → Fin k) (t i : ℕ) : Fin k :=
  if i ≤ t then v i else v (i + 1) - 1

private def skp (t i : ℕ) : ℕ := if i < t then i else i + 1

private lemma bal_iff (p : Fin k → ℤ) :
    bal p ↔ bnd (fun a => p a - delta 0 a) := by
  have hz : (0 : Fin k).val = 0 := Fin.val_zero k
  constructor
  · rintro ⟨h0, hp⟩ a b hl
    have hb : b ≠ 0 := by omega
    by_cases ha : a = 0
    · subst a
      have := h0 b hb
      simp [delta, hb]
      omega
    · simpa only [delta, if_neg ha, if_neg hb, sub_zero] using hp a b (by omega) hl
  · intro h
    constructor
    · intro b hb
      have := h 0 b (by omega)
      simp [delta, hb] at this
      omega
    · intro a b ha hab
      have h1 : a ≠ 0 := by omega
      have h2 : b ≠ 0 := by omega
      simpa only [delta, if_neg h1, if_neg h2, sub_zero] using h a b hab

private lemma next_val (hk : 2 ≤ k) (a : Fin k) :
    (a + 1).val = if a = -1 then 0 else a.val + 1 := by
  have hz : (0 : Fin k).val = 0 := Fin.val_zero k
  have one : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt hk]
  have equiv : a = -1 ↔ a + 1 = 0 := eq_neg_iff_add_eq_zero
  have add := Fin.val_add_eq_ite a 1
  rw [one] at add
  split_ifs at * <;> omega

private lemma neg_one_val (hk : 2 ≤ k) : (-1 : Fin k).val = k - 1 := by
  have one : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt hk]
  have hq := Fin.val_add_eq_ite (-1 : Fin k) 1
  rw [neg_add_cancel, Fin.val_zero, one] at hq
  split at hq <;> omega

private lemma rotate_bal (hk : 2 ≤ k) (p q : Fin k → ℤ)
    (shift : ∀ a, p a = q (a + 1) + delta 0 a - 2 * delta (-1) a) :
    bal q → bal p := by
  rw [bal_iff, bal_iff]
  let P := fun a => p a - delta 0 a
  let Q := fun a => q a - delta 0 a
  have eqn (a : Fin k) : P a = Q (a + 1) - delta (-1) a := by
    unfold P Q
    have h := shift a
    have heq : a + 1 = 0 ↔ a = -1 := eq_neg_iff_add_eq_zero.symm
    unfold delta at *
    simp only [heq]
    omega
  have hlast := neg_one_val (k := k) hk
  change bnd Q → bnd P
  intro hQ a b hl
  rw [eqn, eqn]
  have ha := next_val hk a
  have hb := next_val hk b
  by_cases hlt : (a + 1).val < (b + 1).val
  · have := hQ (a + 1) (b + 1) hlt
    unfold delta
    split_ifs at * <;> omega
  · have hne : a + 1 ≠ b + 1 := fun he => absurd (add_right_cancel he) (by omega)
    have hgt : (b + 1).val < (a + 1).val := by omega
    have := hQ (b + 1) (a + 1) hgt
    unfold delta
    split_ifs at * <;> omega

omit [NeZero k] in
private lemma cnt_succ (w : ℕ → Fin k) (i : ℕ) (a : Fin k) :
    cnt w (i + 1) a = cnt w i a + delta (w i) a := by
  by_cases h : w i = a
  · simp [cnt, List.range_succ, delta, h]
  · simp [cnt, List.range_succ, delta, h, Ne.symm h]

private lemma boundary (hk : 2 ≤ k) (a x : Fin k) :
    low x a = low x (a + 1) + delta x (a + 1) - delta (-1) a := by
  have h := next_val hk a
  have hz : (0 : Fin k).val = 0 := Fin.val_zero k
  have hl := neg_one_val (k := k) hk
  unfold low delta
  split_ifs at * <;> omega

private lemma time_of_prof (w : ℕ → Fin k) {t : ℕ} {x : Fin k} (h : prof (cnt w t) x) :
    x = (t : Fin k) - 1 := by
  have sum (i : ℕ) : ∑ a : Fin k, cnt w i a = (i : ℤ) := by
    induction i with
    | zero => simp [cnt]
    | succ i ih =>
      simp only [cnt_succ, Finset.sum_add_distrib, ih]
      simp [delta]
  have lo : ∑ a : Fin k, low x a = (x.val : ℤ) := by
    simp only [low, ← Fin.lt_def, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    rw [show Finset.univ.filter (fun a : Fin k => a < x) = Finset.Iio x by ext; simp]
    rw [Fin.card_Iio]
  obtain ⟨z, hz⟩ := h
  have hs := sum t
  simp only [hz, Finset.sum_add_distrib, lo, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  simp [delta] at hs
  have e := congrArg (fun y : ℤ => (y : Fin k)) hs
  have hk : (k : Fin k) = 0 := by ext; simp
  push_cast at e
  rw [hk, zero_mul, zero_add] at e
  rw [← e]
  abel

private lemma contact_late (hk : 2 ≤ k) (v : ℕ → Fin k) {t : ℕ}
    (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) (hd : df v t = 1) (hx : v t = (t : Fin k) - 1) :
    3 ≤ t := by
  have hne : (0 : Fin k) ≠ 1 := by
    intro h
    have heq := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hk] at heq
    omega
  by_contra! ht
  interval_cases t
  · exact hne (by simpa [df, h0, h1] using hd)
  · exact hne (by simpa [df, h1, h2] using hd)
  · rw [h2, show ((2 : ℕ) : Fin k) = 1 + 1 by norm_num, add_sub_cancel_right] at hx
    exact hne hx

private lemma of_cyclic (k : ℕ) [NeZero k] (hk : 10 ≤ k) :
    (∃ v : ℕ → Fin k,
      let d := fun i => v (i + 1) - v i
      let c := fun (t : ℕ) (a : Fin k) => (((List.range t).filter fun i => v i == a).length : ℤ)
      v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 1 ∧
      (∀ i ≥ k ^ 2, v i = 0) ∧
      Set.InjOn (fun i => (d i, d (i + 1))) (Set.Iio (k ^ 2)) ∧
      (∀ a, c (k ^ 2) a = k) ∧
      (∀ t ≤ k ^ 2,
        (∀ a ≠ 0, 0 ≤ c t 0 - c t a ∧ c t 0 - c t a ≤ 3) ∧
        (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ c t a - c t b ∧ c t a - c t b ≤ 2)) ∧
      ∃ t < k ^ 2 - 1, d t = 1 ∧ d (t + 1) = 1 ∧
        ∃ z : ℤ, ∀ a : Fin k,
          c t a = z + (if a = 0 then 1 else 0) + (if a.val < (v t).val then 1 else 0)) →
    let L := k ^ 2 - 1
    ∃ (w : Fin L → Fin k),
      let ext := fun n : ℕ =>
        w ⟨n % L, Nat.mod_lt _ (by have : 36 ≤ k ^ 2 := (by nlinarith); omega)⟩ - ((n / L : ℕ) : Fin k)
      let stepDiff := fun n : ℕ => ext (n + 1) - ext n
      let prefCount := fun (t : ℕ) (a : Fin k) =>
        (((List.range t).filter fun i => ext i == a).length : ℤ)
      let Hr := fun (r a : Fin k) =>
        if a.val < r.val then (1 : ℤ) else if a.val = r.val then -1 else 0
      let HD := fun (i a : Fin k) =>
        if a.val < i.val then (1 : ℤ) else 0
      w ⟨0, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
      w ⟨1, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
      w ⟨2, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
      w ⟨3, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 1 ∧
      (∀ t : Fin L, (stepDiff t.val, stepDiff (t.val + 1)) ≠ (1, 1)) ∧
      Function.Injective (fun t : Fin L => (stepDiff t.val, stepDiff (t.val + 1))) ∧
      (∀ a : Fin k, prefCount L a =
        (k : ℤ) + (if a.val = 0 then 1 else if a.val = k - 1 then -2 else 0)) ∧
      (∀ t ≤ L, ∀ v : Fin k, v ≠ 0 →
        0 ≤ prefCount t 0 - prefCount t v ∧ prefCount t 0 - prefCount t v ≤ 3) ∧
      (∀ t ≤ L, ∀ u v : Fin k, 0 < u.val → u.val < v.val →
        -1 ≤ prefCount t u - prefCount t v ∧ prefCount t u - prefCount t v ≤ 2) ∧
      (∃ (t : Fin L) (m : Fin k),
        w t = ((t.val : Fin k) - 1) ∧
        stepDiff t.val = 1 ∧
        ∀ a b : Fin k,
          (Hr (-m) a + prefCount t.val (a + m)) - (Hr (-m) b + prefCount t.val (b + m)) =
          HD (w t - m) a - HD (w t - m) b) := by
  rintro ⟨v, h0, h1, h2, h3, htail, hinj, htot, hbal, t, ht, hdt, hdt1, z, hz⟩
  have hk2 : 2 ≤ k := by omega
  have hsq : 100 ≤ k ^ 2 := by nlinarith
  let L := k ^ 2 - 1
  have hL1 : L + 1 = k ^ 2 := by omega
  have hpv : prof (cnt v t) (v t) := ⟨z, hz⟩
  have hxv : v t = (t : Fin k) - 1 := time_of_prof v hpv
  have hlate : 3 ≤ t := contact_late hk2 v h0 h1 h2 hdt hxv
  let w : ℕ → Fin k := del v t
  have hleft : ∀ i ≤ t, v i = w i := fun i hi => (if_pos hi).symm
  have hright : ∀ i ≥ t, v (i + 1) = w i + 1 := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · simp only [w, del, le_refl, if_true]
      exact sub_eq_iff_eq_add'.mp hdt
    · simp [w, del, not_le.mpr hlt]
  have hdw_t : df w t = 1 := by
    simp only [df, w, del, le_refl, if_true, show ¬(t + 1 ≤ t) by omega, if_false]
    have h2' : v (t + 2) = v (t + 1) + 1 := sub_eq_iff_eq_add'.mp hdt1
    rw [h2', add_sub_cancel_right]
    exact hdt
  have hdf_le : ∀ {i}, i ≤ t → df v i = df w i := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · rw [hdw_t, df, hright i le_rfl, hleft i le_rfl, add_sub_cancel_left]
    · rw [df, df, hleft _ hi, hleft _ hlt]
  have hdf_ge : ∀ {i}, t ≤ i → df v (i + 1) = df w i := by
    intro i hi
    rw [df, df, hright _ hi, hright _ (by omega), add_sub_add_right_eq_sub]
  have hed_skp : ∀ i, ed v (skp t i) = ed w i := by
    intro i
    unfold skp
    split
    · rename_i h
      rw [ed, ed, hdf_le h.le, hdf_le h]
    · rename_i h
      rw [ed, ed, hdf_ge (by omega), hdf_ge (by omega)]
  have hskp_inj : Function.Injective (skp t) := by
    intro i j h
    unfold skp at h
    split_ifs at h <;> omega
  have hskp_ne : ∀ i, skp t i ≠ t := by
    intro i; unfold skp; split <;> omega
  have hskp_lt : ∀ i < L, skp t i < k ^ 2 := by
    intro i hi; unfold skp; split <;> omega
  have hpref_eq : ∀ {i}, i ≤ t → cnt v i = cnt w i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      funext a
      rw [cnt_succ, cnt_succ, hleft _ (by omega), ih (by omega)]
  have hpw : prof (cnt w t) (w t) := by
    rw [← hleft _ le_rfl, ← hpref_eq le_rfl]
    exact hpv
  have hsuff : ∀ {i}, t ≤ i → ∀ a, cnt w i a = cnt v (i + 1) (a + 1) + delta 0 a - 2 * delta (-1) a := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      obtain ⟨z', hz'⟩ := hpw
      intro a
      rw [cnt_succ, hleft _ le_rfl, hpref_eq le_rfl, hz', hz']
      have hd0 : delta 0 (a + 1) = delta (-1) a := by
        simp only [delta, ← eq_neg_iff_add_eq_zero]
      rw [hd0]
      have := boundary hk2 a (w t)
      omega
    | succ i hi ih =>
      intro a
      have hd1 : delta (w i + 1) (a + 1) = delta (w i) a := by simp [delta]
      rw [cnt_succ, cnt_succ v (i + 1), hright _ hi, hd1, ih a]
      ring
  have hw0 : w 0 = 0 := (hleft 0 (by omega)).symm.trans h0
  have hw1 : w 1 = 0 := (hleft 1 (by omega)).symm.trans h1
  have hw2 : w 2 = 0 := (hleft 2 (by omega)).symm.trans h2
  have hw3 : w 3 = 1 := (hleft 3 hlate).symm.trans h3
  have hwtail : ∀ i ≥ L, w i = -1 := by
    intro i hi
    have hr := hright i (by omega)
    rw [htail (i + 1) (by omega)] at hr
    exact eq_neg_iff_add_eq_zero.mpr hr.symm
  let wf : Fin L → Fin k := fun i => w i.val
  let ext := fun n : ℕ =>
    wf ⟨n % L, Nat.mod_lt _ (by have : 36 ≤ k ^ 2 := (by nlinarith); omega)⟩ - ((n / L : ℕ) : Fin k)
  have hext : ∀ n ≤ L + 1, ext n = w n := by
    intro n hn
    by_cases hlt : n < L
    · simp [ext, wf, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
    · have hdiv : n / L = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hmod : n % L = n - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hzero : w (n - L) = 0 := by
        rcases (show n - L = 0 ∨ n - L = 1 by omega) with h | h
        · simpa [h] using hw0
        · simpa [h] using hw1
      simp only [ext, wf, hmod, hdiv, hzero, Nat.cast_one, zero_sub]
      exact (hwtail n (by omega)).symm
  have hpc : ∀ s ≤ L, ∀ a, (((List.range s).filter fun i => ext i == a).length : ℤ) = cnt w s a := by
    intro s hs a
    unfold cnt
    congr 2
    apply List.filter_congr
    intro i hi
    have hilt : i < s := List.mem_range.mp hi
    rw [hext i (by omega)]
  have hstep : ∀ i ≤ L, ext (i + 1) - ext i = df w i := by
    intro i hi
    rw [df, hext (i + 1) (by omega), hext i (by omega)]
  have htot' : ∀ a : Fin k, cnt v (k ^ 2) a = (k : ℤ) := htot
  refine ⟨wf, hw0, hw1, hw2, hw3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change (ext (i.val + 1) - ext i.val, ext (i.val + 1 + 1) - ext (i.val + 1)) ≠ (1, 1)
    rw [hstep i.val (by omega), hstep (i.val + 1) (by omega)]
    intro heq
    have hm : ed v t = (1, 1) := Prod.ext hdt hdt1
    have h2' : ed v (skp t i.val) = ed v t := by rw [hed_skp, hm]; exact heq
    exact hskp_ne i.val (hinj (hskp_lt i.val i.isLt) (show t < k ^ 2 by omega) h2')
  · intro i j heq
    change (ext (i.val + 1) - ext i.val, ext (i.val + 1 + 1) - ext (i.val + 1)) =
      (ext (j.val + 1) - ext j.val, ext (j.val + 1 + 1) - ext (j.val + 1)) at heq
    rw [hstep i.val (by omega), hstep (i.val + 1) (by omega),
        hstep j.val (by omega), hstep (j.val + 1) (by omega)] at heq
    have h2' : ed v (skp t i.val) = ed v (skp t j.val) := by
      rw [hed_skp, hed_skp]; exact heq
    exact Fin.ext (hskp_inj (hinj (hskp_lt i.val i.isLt) (hskp_lt j.val j.isLt) h2'))
  · intro a
    change (((List.range L).filter fun i => ext i == a).length : ℤ) =
      (k : ℤ) + (if a.val = 0 then 1 else if a.val = k - 1 then -2 else 0)
    rw [hpc L le_rfl a, hsuff (by omega) a, hL1, htot' (a + 1)]
    have h0v : a.val = 0 ↔ a = 0 :=
      ⟨fun he => Fin.ext (he.trans (Fin.val_zero k).symm), fun he => he ▸ Fin.val_zero k⟩
    have h1v : a.val = k - 1 ↔ a = -1 :=
      ⟨fun he => Fin.ext (he.trans (neg_one_val hk2).symm), fun he => he ▸ neg_one_val hk2⟩
    have hne : (0 : Fin k) ≠ -1 := by
      intro he
      have := congrArg Fin.val he
      rw [Fin.val_zero, neg_one_val hk2] at this
      omega
    unfold delta
    simp only [h0v, h1v]
    split_ifs <;> omega
  · intro s hs b hb
    have hb' : bal (cnt w s) := by
      by_cases hst : s ≤ t
      · rw [← hpref_eq hst]; exact hbal s (by omega)
      · exact rotate_bal hk2 _ _ (hsuff (by omega)) (hbal (s + 1) (by omega))
    change 0 ≤ (((List.range s).filter fun i => ext i == 0).length : ℤ) -
        (((List.range s).filter fun i => ext i == b).length : ℤ) ∧
      (((List.range s).filter fun i => ext i == 0).length : ℤ) -
        (((List.range s).filter fun i => ext i == b).length : ℤ) ≤ 3
    rw [hpc s hs 0, hpc s hs b]
    exact hb'.1 b hb
  · intro s hs a b ha hab
    have hb' : bal (cnt w s) := by
      by_cases hst : s ≤ t
      · rw [← hpref_eq hst]; exact hbal s (by omega)
      · exact rotate_bal hk2 _ _ (hsuff (by omega)) (hbal (s + 1) (by omega))
    change -1 ≤ (((List.range s).filter fun i => ext i == a).length : ℤ) -
        (((List.range s).filter fun i => ext i == b).length : ℤ) ∧
      (((List.range s).filter fun i => ext i == a).length : ℤ) -
        (((List.range s).filter fun i => ext i == b).length : ℤ) ≤ 2
    rw [hpc s hs a, hpc s hs b]
    exact hb'.2 a b ha hab
  · refine ⟨⟨t, ht⟩, 0, ?_, ?_, ?_⟩
    · change w t = (t : Fin k) - 1
      rw [← hleft t le_rfl]
      exact hxv
    · change ext (t + 1) - ext t = 1
      rw [hstep t (by omega)]
      exact hdw_t
    · intro a b
      have ha : cnt w t a = z + (if a = 0 then 1 else 0) + (if a.val < (v t).val then 1 else 0) := by
        rw [← hpref_eq le_rfl]; exact hz a
      have hb : cnt w t b = z + (if b = 0 then 1 else 0) + (if b.val < (v t).val then 1 else 0) := by
        rw [← hpref_eq le_rfl]; exact hz b
      change ((if a.val < (-0 : Fin k).val then (1 : ℤ) else if a.val = (-0 : Fin k).val then -1 else 0) +
          (((List.range t).filter fun i => ext i == a + 0).length : ℤ)) -
        ((if b.val < (-0 : Fin k).val then (1 : ℤ) else if b.val = (-0 : Fin k).val then -1 else 0) +
          (((List.range t).filter fun i => ext i == b + 0).length : ℤ)) =
        (if a.val < (w t - 0).val then (1 : ℤ) else 0) - (if b.val < (w t - 0).val then (1 : ℤ) else 0)
      simp only [neg_zero, add_zero, sub_zero]
      rw [hpc t (by omega) a, hpc t (by omega) b, ← hleft t le_rfl]
      have ha0 : a.val = (0 : Fin k).val ↔ a = 0 := Fin.ext_iff.symm
      have hb0 : b.val = (0 : Fin k).val ↔ b = 0 := Fin.ext_iff.symm
      have ha_lt : ¬(a.val < (0 : Fin k).val) := by rw [Fin.val_zero]; omega
      have hb_lt : ¬(b.val < (0 : Fin k).val) := by rw [Fin.val_zero]; omega
      simp only [ha_lt, hb_lt, if_false, ha0, hb0]
      split_ifs at ha hb ⊢ <;> omega

end CyclicToOpen

section FiniteCerts

private def listWord (k : ℕ) [NeZero k] (L : List ℕ) (i : ℕ) : Fin k :=
  if i < k ^ 2 then (L.getD i 0 : Fin k) else 0

private def checkDistinct (k : ℕ) [NeZero k] (v : ℕ → Fin k) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, mask =>
    let idx := k * (v (n + 1) - v n).val + (v (n + 2) - v (n + 1)).val
    if mask.testBit idx then false
    else checkDistinct k v n (mask ||| (1 <<< idx))

private lemma pair_idx_inj {k : ℕ} [NeZero k] {a b c d : Fin k}
    (h : k * a.val + b.val = k * c.val + d.val) : (a, b) = (c, d) := by
  have h2 := congrArg (· % k) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt d.isLt] at h2
  rw [h2] at h
  have hk0 : 0 < k := NeZero.pos k
  have h1 := Nat.mul_left_cancel hk0 (Nat.add_right_cancel h)
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private lemma checkDistinct_sound (k : ℕ) [NeZero k] (v : ℕ → Fin k) :
    ∀ n mask, checkDistinct k v n mask = true →
      (∀ i < n, mask.testBit (k * (v (i + 1) - v i).val + (v (i + 2) - v (i + 1)).val) = false) ∧
      (∀ i < n, ∀ j < n,
        k * (v (i + 1) - v i).val + (v (i + 2) - v (i + 1)).val =
        k * (v (j + 1) - v j).val + (v (j + 2) - v (j + 1)).val → i = j)
  | 0, _, _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, mask, h => by
    unfold checkDistinct at h
    dsimp only at h
    set idxN := k * (v (n + 1) - v n).val + (v (n + 2) - v (n + 1)).val
    cases htb : mask.testBit idxN
    · rw [htb] at h
      simp only [Bool.false_eq_true, if_false] at h
      obtain ⟨hmask', hinj'⟩ := checkDistinct_sound k v n (mask ||| (1 <<< idxN)) h
      have hmask_lt : ∀ i < n, mask.testBit (k * (v (i + 1) - v i).val + (v (i + 2) - v (i + 1)).val) = false := by
        intro i hi
        have := hmask' i hi
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1
      have hne_n : ∀ i < n, k * (v (i + 1) - v i).val + (v (i + 2) - v (i + 1)).val ≠ idxN := by
        intro i hi heq
        have hbit : (1 <<< idxN).testBit idxN = true := by
          rw [Nat.testBit_shiftLeft]
          simp
        have := hmask' i hi
        rw [heq, Nat.testBit_or, hbit] at this
        simp at this
      constructor
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hmask_lt i hlt
        · exact htb
      · intro i hi j hj heq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hinj' i hi' j hj' heq
        · exact absurd heq (hne_n i hi')
        · exact absurd heq.symm (hne_n j hj')
        · rfl
    · rw [htb] at h
      simp at h

private def balRow (k : ℕ) (cs : List ℕ) : Bool :=
  let c0 := cs.getD 0 0
  (List.range k).all fun a =>
    let ca := cs.getD a 0
    if a == 0 then true
    else
      decide (ca ≤ c0 ∧ c0 ≤ ca + 3) &&
      (List.range k).all fun b =>
        if a < b then
          let cb := cs.getD b 0
          decide (cb ≤ ca + 1 ∧ ca ≤ cb + 2)
        else true

private def profRow (k : ℕ) (cs : List ℕ) (vt z : ℕ) : Bool :=
  (List.range k).all fun a =>
    cs.getD a 0 == z + (if a == 0 then 1 else 0) + (if a < vt then 1 else 0)

private def totRow (k : ℕ) (cs : List ℕ) : Bool :=
  (List.range k).all fun a => cs.getD a 0 == k

private def checkPrefixLoop (k : ℕ) [NeZero k] (v : ℕ → Fin k) (t0 z0 : ℕ) :
    ℕ → ℕ → List ℕ → Bool
  | 0, _, cs => balRow k cs && totRow k cs
  | rem + 1, i, cs =>
    if !balRow k cs then false
    else if i == t0 && !profRow k cs (v t0).val z0 then false
    else
      let a := (v i).val
      checkPrefixLoop k v t0 z0 rem (i + 1) (cs.set a (cs.getD a 0 + 1))

private lemma balRow_sound {k : ℕ} [NeZero k] {cs : List ℕ} {f : Fin k → ℤ}
    (hf : ∀ a : Fin k, (cs.getD a.val 0 : ℤ) = f a) (h : balRow k cs = true) :
    (∀ a ≠ 0, 0 ≤ f 0 - f a ∧ f 0 - f a ≤ 3) ∧
    (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ f a - f b ∧ f a - f b ≤ 2) := by
  unfold balRow at h
  simp only [List.all_eq_true, List.mem_range] at h
  constructor
  · intro a ha
    have ha0 : (a.val == 0) = false := beq_false_of_ne (fun he => ha (Fin.ext he))
    have ha' := h a.val a.isLt
    simp only [ha0, Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at ha'
    have h0 := hf 0
    have hfa := hf a
    rw [Fin.val_zero] at h0
    omega
  · intro a b ha hab
    have ha0 : (a.val == 0) = false := beq_false_of_ne (by omega)
    have ha' := h a.val a.isLt
    simp only [ha0, Bool.false_eq_true, if_false, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ha'
    have hb' := ha'.2 b.val b.isLt
    simp only [if_pos hab, decide_eq_true_eq] at hb'
    have hfa := hf a
    have hfb := hf b
    omega

private lemma profRow_sound {k : ℕ} [NeZero k] {cs : List ℕ} {f : Fin k → ℤ} {vt : Fin k} {z : ℕ}
    (hf : ∀ a : Fin k, (cs.getD a.val 0 : ℤ) = f a) (h : profRow k cs vt.val z = true) :
    ∀ a : Fin k, f a = (z : ℤ) + (if a = 0 then 1 else 0) + (if a.val < vt.val then 1 else 0) := by
  unfold profRow at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro a
  have ha := h a.val a.isLt
  have hfa := hf a
  have ha0 : a.val = 0 ↔ a = 0 :=
    ⟨fun he => Fin.ext (he.trans (Fin.val_zero k).symm), fun he => he ▸ Fin.val_zero k⟩
  rw [← hfa, ha]
  split_ifs <;> simp_all

private lemma totRow_sound {k : ℕ} [NeZero k] {cs : List ℕ} {f : Fin k → ℤ}
    (hf : ∀ a : Fin k, (cs.getD a.val 0 : ℤ) = f a) (h : totRow k cs = true) :
    ∀ a : Fin k, f a = k := by
  unfold totRow at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro a
  have ha := h a.val a.isLt
  have hfa := hf a
  omega

private lemma getD_set_eq (cs : List ℕ) (a b : ℕ) (x : ℕ) (_ha : a < cs.length) (hb : b < cs.length) :
    (cs.set a x).getD b 0 = if b = a then x else cs.getD b 0 := by
  have hlen : (cs.set a x).length = cs.length := List.length_set
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hb, List.getElem_set]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma checkPrefixLoop_sound (k : ℕ) [NeZero k] (v : ℕ → Fin k) (t0 z0 : ℕ) :
    ∀ rem i cs, cs.length = k →
      (∀ a : Fin k, (cs.getD a.val 0 : ℤ) = cnt v i a) →
      checkPrefixLoop k v t0 z0 rem i cs = true →
      (∀ t, i ≤ t → t ≤ i + rem →
        (∀ a ≠ 0, 0 ≤ cnt v t 0 - cnt v t a ∧ cnt v t 0 - cnt v t a ≤ 3) ∧
        (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ cnt v t a - cnt v t b ∧ cnt v t a - cnt v t b ≤ 2)) ∧
      (∀ a : Fin k, cnt v (i + rem) a = k) ∧
      (i ≤ t0 → t0 < i + rem →
        ∀ a : Fin k, cnt v t0 a = (z0 : ℤ) + (if a = 0 then 1 else 0) + (if a.val < (v t0).val then 1 else 0))
  | 0, i, cs, _, hcs, h => by
    unfold checkPrefixLoop at h
    simp only [Bool.and_eq_true] at h
    refine ⟨?_, ?_, fun h1 h2 => by omega⟩
    · intro t ht1 ht2
      have : t = i := by omega
      subst this
      exact balRow_sound hcs h.1
    · simpa using totRow_sound hcs h.2
  | rem + 1, i, cs, hlen, hcs, h => by
    unfold checkPrefixLoop at h
    dsimp only at h
    cases hbal : balRow k cs
    · simp [hbal] at h
    · simp only [hbal, Bool.not_true, Bool.false_eq_true, if_false] at h
      have hprof_if : i = t0 → profRow k cs (v t0).val z0 = true := by
        intro heq
        subst heq
        cases hp : profRow k cs (v i).val z0
        · simp [hp] at h
        · rfl
      have hnext : checkPrefixLoop k v t0 z0 rem (i + 1) (cs.set (v i).val (cs.getD (v i).val 0 + 1)) = true := by
        by_cases hcond : (i == t0 && !profRow k cs (v t0).val z0) = true
        · rw [if_pos hcond] at h; simp at h
        · rw [if_neg hcond] at h; exact h
      have hcs' : ∀ a : Fin k, ((cs.set (v i).val (cs.getD (v i).val 0 + 1)).getD a.val 0 : ℤ) = cnt v (i + 1) a := by
        intro a
        rw [getD_set_eq cs (v i).val a.val _ (by omega) (by omega), cnt_succ]
        by_cases heq : a = v i
        · subst heq
          simp only [if_true, Nat.cast_add, Nat.cast_one, hcs (v i), delta]
        · have hne : a.val ≠ (v i).val := fun h => heq (Fin.ext h)
          simp only [if_neg hne, hcs a, delta, if_neg heq, add_zero]
      obtain ⟨hbal_rest, htot_rest, hprof_rest⟩ :=
        checkPrefixLoop_sound k v t0 z0 rem (i + 1) _ (by simp [hlen]) hcs' hnext
      refine ⟨?_, ?_, ?_⟩
      · intro t ht1 ht2
        rcases ht1.eq_or_lt with rfl | hlt
        · exact balRow_sound hcs hbal
        · exact hbal_rest t (by omega) (by omega)
      · have heq : i + (rem + 1) = i + 1 + rem := by omega
        rw [heq]; exact htot_rest
      · intro ht1 ht2
        rcases ht1.eq_or_lt with rfl | hlt
        · exact profRow_sound hcs (hprof_if rfl)
        · exact hprof_rest (by omega) (by omega)

private def checkCyclic (k : ℕ) [NeZero k] (L : List ℕ) (t0 z0 : ℕ) : Bool :=
  let v := listWord k L
  decide (t0 < k ^ 2 - 1) &&
  (v 0 == 0) && (v 1 == 0) && (v 2 == 0) && (v 3 == 1) &&
  (v (t0 + 1) - v t0 == 1) && (v (t0 + 2) - v (t0 + 1) == 1) &&
  checkDistinct k v (k ^ 2) 0 &&
  checkPrefixLoop k v t0 z0 (k ^ 2) 0 (List.replicate k 0)

private lemma checkCyclic_sound (k : ℕ) [NeZero k] (L : List ℕ) (t0 z0 : ℕ)
    (h : checkCyclic k L t0 z0 = true) :
    ∃ v : ℕ → Fin k,
      let d := fun i => v (i + 1) - v i
      let c := fun (t : ℕ) (a : Fin k) => (((List.range t).filter fun i => v i == a).length : ℤ)
      v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 1 ∧
      (∀ i ≥ k ^ 2, v i = 0) ∧
      Set.InjOn (fun i => (d i, d (i + 1))) (Set.Iio (k ^ 2)) ∧
      (∀ a, c (k ^ 2) a = k) ∧
      (∀ t ≤ k ^ 2,
        (∀ a ≠ 0, 0 ≤ c t 0 - c t a ∧ c t 0 - c t a ≤ 3) ∧
        (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ c t a - c t b ∧ c t a - c t b ≤ 2)) ∧
      ∃ t < k ^ 2 - 1, d t = 1 ∧ d (t + 1) = 1 ∧
        ∃ z : ℤ, ∀ a : Fin k,
          c t a = z + (if a = 0 then 1 else 0) + (if a.val < (v t).val then 1 else 0) := by
  unfold checkCyclic at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht0, hv0⟩, hv1⟩, hv2⟩, hv3⟩, hd1⟩, hd2⟩, hdist⟩, hpref⟩ := h
  let v := listWord k L
  have hinit : ∀ a : Fin k, ((List.replicate k (0 : ℕ)).getD a.val 0 : ℤ) = cnt v 0 a := by
    intro a
    rw [List.getD_eq_getElem _ _ (by simp [a.isLt]), List.getElem_replicate]
    simp [cnt]
  obtain ⟨hbal, htot, hprof⟩ :=
    checkPrefixLoop_sound k v t0 z0 (k ^ 2) 0 (List.replicate k 0) (by simp) hinit hpref
  obtain ⟨_, hinj⟩ := checkDistinct_sound k v (k ^ 2) 0 hdist
  refine ⟨v, hv0, hv1, hv2, hv3, ?_, ?_, ?_, ?_, t0, ht0, hd1, hd2, (z0 : ℤ), ?_⟩
  · intro i hi
    simp [v, listWord, show ¬(i < k ^ 2) by omega]
  · intro i hi j hj heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    exact hinj i hi j hj (by rw [h1, h2])
  · intro a
    have hta := htot a
    rw [Nat.zero_add] at hta
    exact hta
  · intro t ht
    exact hbal t (Nat.zero_le _) (by omega)
  · exact hprof (Nat.zero_le _) (by omega)

private def v10 : List ℕ :=
  [0, 0, 0, 1, 8, 7, 5, 4, 3, 9, 6, 2, 1, 2, 3, 2, 4, 3, 0, 1, 7, 8, 6, 4, 5, 5, 8, 9, 2, 1,
   5, 6, 0, 9, 4, 7, 7, 6, 9, 2, 8, 1, 3, 4, 6, 9, 7, 0, 5, 3, 3, 1, 7, 5, 2, 0, 4, 6, 8, 6,
   8, 8, 0, 4, 7, 1, 5, 2, 9, 2, 9, 3, 3, 7, 5, 0, 1, 6, 1, 3, 0, 2, 8, 4, 8, 4, 9, 9, 5, 5,
   2, 7, 6, 6, 1, 7, 9, 4, 8, 3]

private def v11 : List ℕ :=
  [0, 0, 0, 1, 8, 4, 5, 7, 6, 10, 3, 9, 2, 1, 2, 3, 3, 5, 6, 4, 5, 4, 6, 2, 8, 10, 7, 0, 7, 9,
   9, 1, 1, 0, 10, 8, 8, 6, 10, 7, 9, 4, 0, 3, 2, 5, 1, 5, 3, 2, 2, 10, 4, 9, 4, 7, 5, 8, 3, 0,
   6, 1, 6, 9, 6, 7, 4, 7, 1, 5, 10, 8, 10, 8, 2, 9, 3, 0, 0, 4, 7, 8, 3, 1, 10, 5, 6, 9, 2, 2,
   9, 6, 5, 10, 1, 3, 8, 7, 4, 0, 0, 5, 6, 10, 1, 4, 7, 9, 2, 3, 8, 8, 3, 2, 9, 7, 4, 1, 10, 6, 5]

private def v12 : List ℕ :=
  [0, 0, 0, 1, 4, 5, 3, 6, 9, 7, 8, 2, 10, 11, 1, 2, 3, 3, 6, 10, 11, 7, 1, 2, 9, 0, 8, 5, 4, 5,
   2, 3, 7, 10, 4, 4, 0, 8, 11, 6, 7, 6, 9, 9, 8, 0, 11, 10, 5, 1, 1, 8, 7, 3, 2, 2, 6, 1, 5, 9,
   3, 10, 4, 7, 6, 0, 11, 9, 8, 5, 1, 11, 3, 0, 4, 4, 10, 2, 10, 2, 0, 8, 3, 1, 11, 5, 7, 6, 8, 4,
   6, 9, 11, 3, 5, 5, 7, 1, 7, 4, 2, 9, 9, 6, 0, 10, 10, 8, 10, 8, 5, 7, 9, 2, 11, 11, 4, 6, 1, 3,
   0, 3, 0, 7, 2, 11, 8, 1, 4, 9, 1, 6, 5, 10, 5, 10, 4, 9, 2, 3, 8, 6, 11, 7]

private def v13 : List ℕ :=
  [0, 0, 0, 1, 8, 9, 2, 3, 11, 12, 10, 5, 7, 6, 4, 1, 2, 3, 3, 10, 4, 2, 9, 8, 7, 1, 11, 5, 5, 4,
   6, 7, 6, 12, 12, 9, 8, 11, 0, 7, 9, 6, 3, 5, 0, 10, 10, 12, 1, 1, 4, 11, 2, 4, 8, 8, 3, 10, 5, 0,
   0, 11, 12, 1, 7, 2, 5, 6, 3, 6, 9, 9, 2, 4, 7, 6, 7, 10, 5, 4, 12, 3, 0, 8, 1, 8, 11, 9, 2, 12,
   10, 10, 1, 8, 4, 11, 3, 11, 9, 7, 6, 2, 0, 2, 0, 3, 12, 5, 4, 1, 7, 10, 3, 9, 0, 8, 4, 6, 2, 5,
   9, 8, 12, 5, 1, 11, 2, 5, 10, 12, 4, 1, 6, 0, 6, 11, 7, 2, 7, 8, 12, 3, 4, 9, 8, 0, 5, 9, 7, 11,
   3, 1, 10, 10, 6, 10, 6, 11, 11, 3, 9, 7, 12, 2, 12, 8, 4, 5, 1]

private def v14 : List ℕ :=
  [0, 0, 0, 1, 5, 6, 12, 4, 9, 10, 7, 8, 3, 11, 2, 13, 1, 2, 3, 8, 13, 5, 6, 9, 10, 12, 3, 11, 4, 5,
   1, 2, 0, 7, 12, 10, 11, 4, 2, 7, 9, 6, 3, 8, 1, 8, 5, 12, 4, 11, 13, 6, 10, 7, 13, 9, 0, 0, 5, 9,
   0, 10, 3, 13, 1, 7, 4, 8, 12, 1, 11, 6, 2, 13, 9, 5, 11, 1, 8, 2, 3, 3, 0, 12, 4, 6, 2, 6, 4, 7,
   5, 9, 8, 10, 12, 2, 4, 7, 11, 3, 1, 13, 10, 10, 0, 8, 5, 13, 3, 12, 9, 4, 11, 6, 7, 1, 11, 9, 5, 13,
   7, 2, 0, 2, 0, 8, 6, 6, 4, 3, 10, 10, 12, 12, 8, 11, 5, 7, 1, 7, 1, 4, 9, 12, 9, 8, 11, 3, 6, 13,
   2, 5, 0, 4, 0, 13, 10, 13, 1, 10, 12, 11, 3, 2, 3, 2, 7, 6, 5, 5, 8, 8, 1, 0, 9, 4, 9, 4, 7, 6,
   10, 10, 9, 7, 2, 1, 11, 11, 3, 12, 12, 6, 5, 13, 13, 8]

private def v15 : List ℕ :=
  [0, 0, 0, 1, 3, 4, 11, 12, 9, 10, 6, 7, 2, 14, 13, 5, 8, 1, 2, 3, 6, 7, 12, 13, 4, 5, 5, 8, 11, 8,
   10, 7, 4, 9, 12, 11, 14, 14, 10, 13, 9, 6, 2, 1, 0, 0, 2, 1, 3, 3, 0, 3, 5, 8, 13, 10, 14, 11, 6, 7,
   1, 4, 8, 9, 2, 5, 12, 9, 7, 10, 4, 5, 4, 12, 11, 6, 9, 0, 3, 13, 13, 12, 2, 1, 10, 7, 14, 14, 6, 5,
   6, 4, 1, 7, 11, 3, 8, 8, 13, 0, 2, 7, 12, 4, 11, 9, 10, 14, 2, 0, 14, 11, 5, 10, 1, 13, 6, 3, 3, 9,
   8, 4, 9, 5, 12, 14, 6, 2, 13, 0, 11, 0, 8, 10, 1, 12, 5, 1, 7, 9, 13, 12, 3, 10, 14, 4, 8, 6, 2, 2,
   6, 1, 3, 11, 5, 0, 7, 13, 3, 11, 1, 14, 7, 0, 4, 4, 12, 10, 8, 8, 2, 9, 2, 9, 4, 3, 7, 11, 5, 5,
   0, 6, 1, 12, 10, 12, 6, 14, 9, 13, 0, 13, 2, 8, 14, 7, 7, 5, 10, 4, 6, 1, 11, 1, 11, 9, 3, 7, 3, 13,
   6, 12, 10, 5, 14, 8, 14, 8, 4, 13, 12, 10, 2, 11, 9]

private def v16 : List ℕ :=
  [0, 0, 0, 1, 4, 11, 14, 15, 13, 2, 3, 10, 8, 9, 5, 6, 12, 7, 1, 2, 3, 8, 6, 4, 4, 2, 5, 3, 10, 11,
   6, 7, 7, 14, 5, 0, 12, 15, 9, 9, 12, 8, 13, 13, 15, 0, 10, 1, 1, 11, 9, 3, 13, 8, 6, 2, 12, 5, 10, 4,
   7, 11, 14, 14, 9, 12, 15, 10, 1, 11, 7, 5, 0, 0, 4, 14, 3, 6, 15, 13, 1, 2, 6, 4, 3, 8, 15, 11, 2, 7,
   12, 8, 4, 13, 14, 0, 3, 5, 5, 1, 9, 7, 9, 2, 6, 10, 10, 15, 3, 8, 10, 8, 1, 4, 9, 2, 12, 0, 7, 11,
   6, 12, 13, 5, 14, 14, 7, 3, 5, 15, 1, 8, 10, 0, 9, 11, 13, 2, 13, 2, 1, 15, 12, 6, 14, 3, 0, 4, 6, 10,
   9, 11, 7, 11, 4, 13, 4, 12, 3, 2, 1, 8, 14, 5, 14, 9, 11, 6, 15, 7, 8, 5, 10, 0, 5, 13, 7, 6, 1, 12,
   0, 12, 11, 4, 3, 13, 10, 8, 14, 2, 15, 0, 9, 15, 13, 5, 0, 15, 3, 9, 12, 11, 14, 4, 10, 2, 1, 1, 7, 6,
   7, 6, 2, 8, 2, 8, 10, 9, 15, 12, 3, 0, 3, 11, 13, 5, 1, 14, 4, 4, 12, 4, 10, 6, 1, 9, 13, 5, 8, 5,
   14, 11, 7, 7, 6, 3, 14, 11, 13, 10, 2, 15, 15, 12, 9, 8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma cert10 : checkCyclic 10 v10 12 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma cert11 : checkCyclic 11 v11 13 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma cert12 : checkCyclic 12 v12 14 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma cert13 : checkCyclic 13 v13 15 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma cert14 : checkCyclic 14 v14 16 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma cert15 : checkCyclic 15 v15 17 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private lemma cert16 : checkCyclic 16 v16 18 1 = true := by decide +kernel

end FiniteCerts

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 k _ hk
  apply of_cyclic k hk
  by_cases hle : k ≤ 16
  · interval_cases k
    · exact checkCyclic_sound 10 v10 12 1 cert10
    · exact checkCyclic_sound 11 v11 13 1 cert11
    · exact checkCyclic_sound 12 v12 14 1 cert12
    · exact checkCyclic_sound 13 v13 15 1 cert13
    · exact checkCyclic_sound 14 v14 16 1 cert14
    · exact checkCyclic_sound 15 v15 17 1 cert15
    · exact checkCyclic_sound 16 v16 18 1 cert16
  · by_cases heven : k % 2 = 0
    · by_cases h6 : 6 ∣ k
      · exact h2 k (by omega) (Or.inl h6)
      · exact h4 k (by omega) heven h6
    · have hodd : k % 2 = 1 := by omega
      by_cases h9 : 9 ∣ k
      · exact h2 k (by omega) (Or.inr (Or.inl h9))
      · by_cases h7 : 7 ∣ k
        · exact h2 k (by omega) (Or.inr (Or.inr ⟨hodd, h7⟩))
        · by_cases h35 : 3 ∣ k ∨ 5 ∣ k
          · exact h3 k (by omega) hodd h35 h9 h7
          · exact h1 k (by omega) (by omega) (fun h => h35 (Or.inl h)) (fun h => h35 (Or.inr h)) h7

end OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R2
