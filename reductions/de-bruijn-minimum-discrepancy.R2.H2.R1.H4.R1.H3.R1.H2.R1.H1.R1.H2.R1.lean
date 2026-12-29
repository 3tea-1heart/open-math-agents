import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1

open scoped Fin.CommRing

def H1 : Prop := ∀ (k : ℕ) [NeZero k], 10 ≤ k →
  let G (C : Finset (Fin k)) (n r : ℕ) (w : ℕ → Fin k) :=
    let p (t : ℕ) (a : Fin k) : ℤ := ((List.range t).filter fun i => w i == a).length
    let d := fun t => w (t+1) - w t
    let e := fun t => (d t, d (t+1))
    let H (r a : Fin k) : ℤ := if a.val < r.val then 1 else if a.val = r.val then -1 else 0
    let D (i a : Fin k) : ℤ := if a.val < i.val then 1 else 0
    4 ≤ n ∧ w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 1 ∧
    (∀ t ≥ n, w t = -1) ∧ Set.InjOn e (Set.Iio n) ∧
    (∀ t < n, e t ≠ (1,1)) ∧
    (∀ c ∈ C, ∀ t < n, d t + d (t+1) ≠ c ∧ d t + d (t+1) ≠ -c) ∧
    (∀ a, p n a = (r : ℤ) + if a = 0 then 1 else if a = -1 then -2 else 0) ∧
    (∀ t ≤ n, (∀ a ≠ 0, 0 ≤ p t 0-p t a ∧ p t 0-p t a ≤ 3) ∧
      (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ p t a-p t b ∧ p t a-p t b ≤ 2)) ∧
    (∃ t < n, ∃ m : Fin k, w t = (t : Fin k)-1 ∧ d t = 1 ∧ ∀ a b,
      H (-m) a + p t (a+m) - (H (-m) b + p t (b+m)) =
      D (w t-m) a - D (w t-m) b)
  ∀ (C : Finset (Fin k)) (n r : ℕ) (w : ℕ → Fin k),
    (∀ c ∈ C, IsUnit c ∧ c.val < (-c).val ∧ c ≠ 1 ∧ c ≠ -1 ∧ c ≠ 2 ∧ c ≠ -2) →
    G C n r w → ∃ W, G ∅ (n+2*k*C.card) (r+2*C.card) W

-- In the prime case only the five sums 0, ±1 and ±2 remain.
-- In the composite case the nonunit sums also remain.
def H2 : Prop := by
  classical
  exact ∀ (k : ℕ) [NeZero k], 10 ≤ k →
    let G (C : Finset (Fin k)) (n r : ℕ) (w : ℕ → Fin k) :=
      let p (t : ℕ) (a : Fin k) : ℤ := ((List.range t).filter fun i => w i == a).length
      let d := fun t => w (t+1) - w t
      let e := fun t => (d t, d (t+1))
      let H (r a : Fin k) : ℤ := if a.val < r.val then 1 else if a.val = r.val then -1 else 0
      let D (i a : Fin k) : ℤ := if a.val < i.val then 1 else 0
      4 ≤ n ∧ w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 1 ∧
      (∀ t ≥ n, w t = -1) ∧ Set.InjOn e (Set.Iio n) ∧
      (∀ t < n, e t ≠ (1,1)) ∧
      (∀ c ∈ C, ∀ t < n, d t + d (t+1) ≠ c ∧ d t + d (t+1) ≠ -c) ∧
      (∀ a, p n a = (r : ℤ) + if a = 0 then 1 else if a = -1 then -2 else 0) ∧
      (∀ t ≤ n, (∀ a ≠ 0, 0 ≤ p t 0-p t a ∧ p t 0-p t a ≤ 3) ∧
        (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ p t a-p t b ∧ p t a-p t b ≤ 2)) ∧
      (∃ t < n, ∃ m : Fin k, w t = (t : Fin k)-1 ∧ d t = 1 ∧ ∀ a b,
        H (-m) a + p t (a+m) - (H (-m) b + p t (b+m)) =
        D (w t-m) a - D (w t-m) b)
    let C : Finset (Fin k) := Finset.univ.filter fun c => IsUnit c ∧ c.val < (-c).val ∧ c ≠ 1 ∧ c ≠ -1 ∧ c ≠ 2 ∧ c ≠ -2
    ∃ n r w, n+2*k*C.card = k^2-1 ∧ r+2*C.card = k ∧ G C n r w

lemma last_val (k : ℕ) [NeZero k] (hk : 3 ≤ k) : (-1 : Fin k).val = k-1 := by
  have h : (((k-1 : ℕ) : Fin k)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (((k-1+1 : ℕ)) : Fin k) := by rw [Nat.cast_add,Nat.cast_one]
      _ = 0 := by rw [show k-1+1=k by omega, show (k : Fin k) = 0 by apply Fin.ext; simp]
  rw [← h, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma exactGoal (k : ℕ) [NeZero k] (hk : 10 ≤ k)
    :
  let G (C : Finset (Fin k)) (n r : ℕ) (w : ℕ → Fin k) :=
    let p (t : ℕ) (a : Fin k) : ℤ := ((List.range t).filter fun i => w i == a).length
    let d := fun t => w (t+1) - w t
    let e := fun t => (d t, d (t+1))
    let H (r a : Fin k) : ℤ := if a.val < r.val then 1 else if a.val = r.val then -1 else 0
    let D (i a : Fin k) : ℤ := if a.val < i.val then 1 else 0
    4 ≤ n ∧ w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 1 ∧
    (∀ t ≥ n, w t = -1) ∧ Set.InjOn e (Set.Iio n) ∧
    (∀ t < n, e t ≠ (1,1)) ∧
    (∀ c ∈ C, ∀ t < n, d t + d (t+1) ≠ c ∧ d t + d (t+1) ≠ -c) ∧
    (∀ a, p n a = (r : ℤ) + if a = 0 then 1 else if a = -1 then -2 else 0) ∧
    (∀ t ≤ n, (∀ a ≠ 0, 0 ≤ p t 0-p t a ∧ p t 0-p t a ≤ 3) ∧
      (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ p t a-p t b ∧ p t a-p t b ≤ 2)) ∧
    (∃ t < n, ∃ m : Fin k, w t = (t : Fin k)-1 ∧ d t = 1 ∧ ∀ a b,
      H (-m) a + p t (a+m) - (H (-m) b + p t (b+m)) =
      D (w t-m) a - D (w t-m) b)
    ∀ w, G ∅ (k^2-1) k w →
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
  dsimp only
  intro w ⟨long,h0,h1,h2,h3,tail,distinct,omits,avoid,total,prefixBalance,touch⟩
  let count (f : ℕ → Fin k) (t : ℕ) (a : Fin k) : ℤ :=
    ((List.range t).filter (fun i => f i == a)).length
  let localEdge (f : ℕ → Fin k) (t : ℕ) :=
    (f (t+1)-f t, f (t+2)-f (t+1))
  let hr (r a : Fin k) : ℤ := if a.val < r.val then 1 else if a.val = r.val then -1 else 0
  let hd (i a : Fin k) : ℤ := if a.val < i.val then 1 else 0
  have count_congr_lt (f g : ℕ → Fin k) (t : ℕ)
      (he : ∀ i < t, f i = g i) : count f t = count g t := by
    funext a
    unfold count
    congr 2
    apply List.filter_congr
    intro i hi
    rw [he i (List.mem_range.mp hi)]
  let L := k^2-1
  have hL : 4 ≤ L := long
  let f : Fin L → Fin k := fun t => w t.val
  let ext (t : ℕ) : Fin k := f ⟨t%L,Nat.mod_lt _ (by omega)⟩ - (t/L : ℕ)
  have e (t : ℕ) (ht : t ≤ L+1) : ext t = w t := by
    by_cases hb : t < L
    · simp [ext, f, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]
    · have hdiv : t/L = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hmod : t%L = t-L := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      have hhead : w (t-L) = 0 := by
        have hh : t-L = 0 ∨ t-L = 1 := by omega
        rcases hh with hh|hh
        · simpa only [hh] using h0
        · simpa only [hh] using h1
      simp [ext, f, hdiv, hmod, hhead, tail t (by omega)]
  have eedge (t : ℕ) (ht : t < L) : localEdge ext t = localEdge w t := by
    simp only [localEdge, e _ (by omega : t≤L+1), e _ (by omega : t+1≤L+1),
      e _ (by omega : t+2≤L+1)]
  have ec (t : ℕ) (ht : t ≤ L) : count ext t = count w t :=
    count_congr_lt _ _ _ (fun i hi => e i (by omega))
  refine ⟨f, h0, h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    change localEdge ext t.val ≠ (1,1)
    rw [eedge _ t.isLt]
    exact omits _ t.isLt
  · intro t u he
    change localEdge ext t.val = localEdge ext u.val at he
    rw [eedge _ t.isLt, eedge _ u.isLt] at he
    exact Fin.ext (distinct t.isLt u.isLt he)
  · intro a
    change count ext L a = _
    rw [ec L (by omega)]
    change count w L a = _
    rw [show count w L a = (k : ℤ) + (if a = 0 then 1 else if a = -1 then -2 else 0) from total a]
    congr 1
    have h : a = (-1 : Fin k) ↔ a.val = k-1 := by
      rw [← Fin.val_eq_val, last_val k (by omega)]
    simp [Fin.val_eq_zero_iff, h]
  · intro t ht v hv
    change 0 ≤ count ext t 0 - count ext t v ∧ count ext t 0 - count ext t v ≤ 3
    rw [ec t ht]
    exact (prefixBalance t ht).1 v hv
  · intro t ht a b ha hab
    change -1 ≤ count ext t a - count ext t b ∧ count ext t a - count ext t b ≤ 2
    rw [ec t ht]
    exact (prefixBalance t ht).2 a b ha hab
  · obtain ⟨t,ht,m,hw,hd',hh⟩ := touch
    refine ⟨⟨t,ht⟩,m,hw,?_ ,?_⟩
    · change (localEdge ext t).1 = 1
      rwa [eedge _ ht]
    · intro a b
      change (hr (-m) a + count ext t (a+m)) - (hr (-m) b + count ext t (b+m)) =
        hd (w t-m) a - hd (w t-m) b
      rw [ec t (by omega)]
      exact hh a b

theorem main : H1 → H2 → OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ k _ hk
  classical
  let C : Finset (Fin k) := Finset.univ.filter fun c => IsUnit c ∧ c.val < (-c).val ∧ c ≠ 1 ∧ c ≠ -1 ∧ c ≠ 2 ∧ c ≠ -2
  obtain ⟨n,r,w,en,er,hw⟩ := h₂ k hk
  have hc (c : Fin k) (hc : c ∈ C) : IsUnit c ∧ c.val < (-c).val ∧ c ≠ 1 ∧ c ≠ -1 ∧ c ≠ 2 ∧ c ≠ -2 :=
    (Finset.mem_filter.mp hc).2
  obtain ⟨W,hW⟩ := h₁ k hk C n r w hc hw
  change n+2*k*C.card = k^2-1 at en
  change r+2*C.card = k at er
  rw [en,er] at hW
  exact exactGoal k hk W hW

end OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
