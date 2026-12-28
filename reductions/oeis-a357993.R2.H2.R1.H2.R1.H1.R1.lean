import OMAReductions.R_oeis_a357993_R2_H2_R1_H2_R1

-- Reduction oeis-a357993.R2.H2.R1.H2.R1.H1.R1 of step oeis-a357993.R2.H2.R1.H2.R1.H1
-- Credit: @flash631

/-!
# A357993. Two counts in the surviving list

Use zero-based indices. Write H for the binary length of 3e. The entries
appended after the mark are positive and at most H. The two hypotheses
concern only the first floor(e/2) surviving entries after the mark.

* With H old entries, count codes at most three. A request of index at
  most three can stand in for one such entry.
* Immediately before a move that leaves two old entries, find one code
  at most two followed by at least 2H−6 codes at most three.

The counts refer to two different times. They need no prediction of
the future requests. Both are open here.

The proof works backwards from the last case. With two old entries and
the mark in front, index three selects the first surviving fresh entry.
Selecting a three beyond a chosen low entry therefore removes an entry
before it or selects the low entry itself. The lemma after_two counts
these requests. The lemma mid uses threes to force the old count down
to three, and descend gets the process to H using only the height bound.
The lemma sweep puts their separate time bounds together.

The starting list and the local run addition identity come from the
parent reduction. Its source for the rank conventions and run identity
is @billylubanski. The two-slot observation of @DoyeonKim3604 is also
credited there.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/be5ccc6b1a41ea597cfc4e6171d3b39fd29ac69d/reductions/oeis-a357993.R2.H2.R1.H2.R1.lean
-- Credit: @flash631
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/be5ccc6b1a41ea597cfc4e6171d3b39fd29ac69d/reductions/oeis-a357993.R2.H2.R1.lean
-- Credit: @billylubanski

namespace OMA.R_oeis_a357993_R2_H2_R1_H2_R1_H1_R1
open OMA.R_oeis_a357993_R2_H2_R1

/-- Count the codes at most three when the mark is at index H. -/
def H1 : Prop :=
  let advance (s : (ℕ × List ℕ)) : Option (ℕ × List ℕ) :=
    s.2[s.1]?.map fun w => (w, s.2.eraseIdx s.1)
  let run (k : ℕ) : (ℕ × List ℕ) → Option (ℕ × List ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × List ℕ) → Option (ℕ × List ℕ)) (fun s => some s)
      (fun _ f s => (advance s).bind f) k
  let extend (s : (ℕ × List ℕ)) (z : List ℕ) : (ℕ × List ℕ) := (s.1, s.2 ++ z)
  let raised (p : ℕ) (s : (ℕ × List ℕ)) : (ℕ × List ℕ) := (s.1+1, p :: s.2.map Nat.succ)
  let code (j : ℕ) := (Nat.digits 2 j).sum - 1
  let cover (s : (ℕ × List ℕ)) (b : ℕ) : (ℕ × List ℕ) :=
    extend s (0 :: (List.range b).map (fun j => code (j+1)+1))
  let start : ℕ × List ℕ :=
    (65,[51,55,56,53,56,59,49,60,60,50,61,61,51,61,62,52,52,56,54,62,57,53,
         58,55,56,54,59,54,57,56,55,55,58,61,56,56,57,60,57,57,58,63,58,58,
         46,60,59,59,59,59,60,60,60,61,61,61,62,62,62,62,64,63,63,65,65,66])
  let evolve (i : ℕ) (s : ℕ × List ℕ) : ℕ × List ℕ :=
    let e := 67+i
    let p := ((run (3*e) (cover s (3*e))).getD (0, [])).2.headD 0
    raised p s
  let row (e : ℕ) : ℕ × List ℕ :=
    Nat.rec (motive := fun _ => ℕ × List ℕ) start evolve (e-67)
  ∀ e : ℕ, 256 ≤ e →
    let H := Nat.log 2 (3*e) + 1
    ∀ (q i : ℕ) (a b : List ℕ), q + 2*H + 2 ≤ 2*e →
      a.length = H → i ≠ H →
      run q (cover (row e) (3*e)) = some (i, a ++ 0 :: b) →
      2*H ≤ (b.take (e/2)).countP (fun y => decide (y ≤ 3)) +
        (if i ≤ 3 then 1 else 0) + 6

/-- Before the move from three old entries to two, locate a low entry
and count the small codes after it. -/
def H2 : Prop :=
  let advance (s : (ℕ × List ℕ)) : Option (ℕ × List ℕ) :=
    s.2[s.1]?.map fun w => (w, s.2.eraseIdx s.1)
  let run (k : ℕ) : (ℕ × List ℕ) → Option (ℕ × List ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × List ℕ) → Option (ℕ × List ℕ)) (fun s => some s)
      (fun _ f s => (advance s).bind f) k
  let extend (s : (ℕ × List ℕ)) (z : List ℕ) : (ℕ × List ℕ) := (s.1, s.2 ++ z)
  let raised (p : ℕ) (s : (ℕ × List ℕ)) : (ℕ × List ℕ) := (s.1+1, p :: s.2.map Nat.succ)
  let code (j : ℕ) := (Nat.digits 2 j).sum - 1
  let cover (s : (ℕ × List ℕ)) (b : ℕ) : (ℕ × List ℕ) :=
    extend s (0 :: (List.range b).map (fun j => code (j+1)+1))
  let start : ℕ × List ℕ :=
    (65,[51,55,56,53,56,59,49,60,60,50,61,61,51,61,62,52,52,56,54,62,57,53,
         58,55,56,54,59,54,57,56,55,55,58,61,56,56,57,60,57,57,58,63,58,58,
         46,60,59,59,59,59,60,60,60,61,61,61,62,62,62,62,64,63,63,65,65,66])
  let evolve (i : ℕ) (s : ℕ × List ℕ) : ℕ × List ℕ :=
    let e := 67+i
    let p := ((run (3*e) (cover s (3*e))).getD (0, [])).2.headD 0
    raised p s
  let row (e : ℕ) : ℕ × List ℕ :=
    Nat.rec (motive := fun _ => ℕ × List ℕ) start evolve (e-67)
  ∀ e : ℕ, 256 ≤ e →
    let H := Nat.log 2 (3*e) + 1
    ∀ (q i : ℕ) (a b : List ℕ), q + 7 ≤ 2*e + e/2 →
      a.length = 3 → i < 3 →
      run q (cover (row e) (3*e)) = some (i, a ++ 0 :: b) →
      ∃ (u : List ℕ) (x : ℕ) (v : List ℕ),
        b.take (e/2) = u ++ x :: v ∧ x ≤ 2 ∧
        2*H ≤ v.countP (fun y => decide (y ≤ 3)) + 6

/-- While the old part is longer than H, any fresh move forces an old move. The allowance
for i ≤ H records a move that is already due. -/
lemma descend {H m : ℕ} (hh : H ≤ m)
    (P : ℕ → ℕ → List ℕ → Prop)
    (stop : ∀ (t i : ℕ) (l : List ℕ), l[i]? = some 0 → P t i l)
    (cut : ∀ (t i : ℕ) (a b : List ℕ), a.length = H → i ≤ m →
      (∀ x ∈ a, x ≤ m) → (∀ x ∈ b, x ≤ H) → P t i (a ++ 0 :: b))
    (go : ∀ (t i : ℕ) (l : List ℕ) (x : ℕ), l[i]? = some x →
      P t x (l.eraseIdx i) → P (t+1) i l)
    (t i : ℕ) (a b : List ℕ)
    (hi : i ≤ m) (ha : ∀ x ∈ a, x ≤ m) (hb : ∀ x ∈ b, x ≤ H)
    (hj : H ≤ a.length)
    (ht : 2*a.length ≤ t + 2*H + (if i ≤ H then 1 else 0))
    (hl : t + m ≤ a.length + 1 + b.length) :
    P t i (a ++ 0 :: b) := by
  induction t generalizing i a b with
  | zero => exact cut _ _ _ _ (by split at ht <;> omega) hi ha hb
  | succ t ih =>
    by_cases hcut : a.length = H
    · exact cut _ _ _ _ hcut hi ha hb
    rcases lt_trichotomy i a.length with h | h | h
    · refine go _ _ _ a[i] ?_ ?_
      · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]
      rw [List.eraseIdx_append_of_lt_length h]
      have hlen := List.length_eraseIdx_of_lt h
      exact ih _ _ _ (ha _ (List.getElem_mem h))
        (fun _ hy => ha _ (List.mem_of_mem_eraseIdx hy)) hb
        (by omega) (by split at ht <;> omega) (by omega)
    · apply stop
      rw [List.getElem?_append_right h.ge, h, Nat.sub_self]
      rfl
    let r := i - a.length - 1
    have hr : i - a.length = r + 1 := by unfold r; omega
    have hrb : r < b.length := by omega
    refine go _ _ _ b[r] ?_ ?_
    · rw [List.getElem?_append_right h.le, hr, List.getElem?_cons_succ,
        List.getElem?_eq_getElem hrb]
    rw [List.eraseIdx_append_of_length_le h.le, hr, List.eraseIdx_cons_succ]
    have hlen := List.length_eraseIdx_of_lt hrb
    have hx := hb _ (List.getElem_mem hrb)
    rw [if_neg (by omega : ¬i ≤ H)] at ht
    exact ih _ _ _ (hx.trans hh) ha
      (fun _ hy => hb _ (List.mem_of_mem_eraseIdx hy)) hj
      (by rw [if_pos hx]; omega) (by omega)

/-- Count entries at most three in b. A pending request of index at most three
compensates for a removed entry. The time allowance is the size of b, two moves per
old entry above three and at most one outstanding high
request. -/
lemma mid {H m : ℕ} (hH : 5 ≤ H) (hh : H ≤ m)
    (P : ℕ → ℕ → List ℕ → Prop)
    (stop : ∀ (t i : ℕ) (l : List ℕ), l[i]? = some 0 →
      P t i l)
    (three : ∀ (t i : ℕ) (a b : List ℕ), a.length = 3 → i < 3 →
      (∀ x ∈ a, x ≤ m) → (∀ x ∈ b, x ≤ H) → P t i (a ++ 0 :: b))
    (go : ∀ (t i : ℕ) (l : List ℕ) (x : ℕ), l[i]? = some x →
      P t x (l.eraseIdx i) → P (t+1) i l)
    (t i : ℕ) (a b c : List ℕ)
    (hi : i ≤ m) (ha : ∀ x ∈ a, x ≤ m)
    (hb : ∀ x ∈ b, x ≤ H) (hc : ∀ x ∈ c, x ≤ H)
    (hj : 3 ≤ a.length)
    (hu : a.length + H ≤ b.countP (fun x => decide (x ≤ 3)) +
      (if i ≤ 3 then 1 else 0) + 6)
    (ht : b.length + 2 * (a.length-3) + (if H < i then 1 else 0) ≤ t)
    (hl : t + m ≤ a.length + 1 + b.length + c.length) :
    P t i (a ++ 0 :: (b ++ c)) := by
  induction t generalizing i a b c with
  | zero =>
    have hcnt := List.countP_le_length (l := b) (p := fun x => decide (x ≤ 3))
    split at hu <;> omega
  | succ t ih =>
    rcases lt_trichotomy i a.length with h | h | h
    · by_cases hthree : a.length = 3
      · refine three _ _ _ _ hthree (by omega) ha ?_
        intro y hy
        rcases List.mem_append.mp hy with hv|hv
        · exact hb _ hv
        · exact hc _ hv
      refine go t i _ a[i] ?_ ?_
      · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]
      rw [List.eraseIdx_append_of_lt_length h]
      have hlen := List.length_eraseIdx_of_lt h
      exact ih _ _ _ _ (ha _ (List.getElem_mem h))
        (fun x hx => ha x (List.mem_of_mem_eraseIdx hx)) hb hc
        (by omega) (by split at hu <;> omega) (by split <;> omega) (by omega)
    · apply stop
      rw [List.getElem?_append_right h.ge, h, Nat.sub_self]
      rfl
    let r := i - a.length - 1
    have hr : i - a.length = r + 1 := by unfold r; omega
    have hi2 : ¬i ≤ 3 := by omega
    rw [if_neg hi2] at hu
    by_cases hrb : r < b.length
    · refine go t i _ b[r] ?_ ?_
      · rw [List.getElem?_append_right h.le, hr, List.getElem?_cons_succ,
          List.getElem?_append_left hrb, List.getElem?_eq_getElem hrb]
      rw [List.eraseIdx_append_of_length_le h.le, hr, List.eraseIdx_cons_succ,
        List.eraseIdx_append_of_lt_length hrb]
      have hlen := List.length_eraseIdx_of_lt hrb
      have hx := hb _ (List.getElem_mem hrb)
      have hcnt := congrArg (List.countP (fun x : ℕ => decide (x ≤ 3)))
        (List.take_append_drop r b)
      simp only [List.drop_eq_getElem_cons hrb, List.countP_append, List.countP_cons,
        decide_eq_true_eq] at hcnt
      refine ih _ _ _ _ (hx.trans hh) ha
        (fun x hy => hb x (List.mem_of_mem_eraseIdx hy)) hc hj ?_ ?_ ?_
      · rw [List.eraseIdx_eq_take_drop_succ, List.countP_append]
        omega
      · rw [if_neg (not_lt.mpr hx)]
        omega
      · omega
    have hcnt := List.countP_le_length (l := b) (p := fun x => decide (x ≤ 3))
    have hhi : H < i := by omega
    have hrc : r - b.length < c.length := by omega
    refine go t i _ ((c)[r - b.length]) ?_ ?_
    · rw [List.getElem?_append_right h.le, hr, List.getElem?_cons_succ,
        List.getElem?_append_right (le_of_not_gt hrb), List.getElem?_eq_getElem hrc]
    rw [List.eraseIdx_append_of_length_le h.le, hr, List.eraseIdx_cons_succ,
      List.eraseIdx_append_of_length_le (le_of_not_gt hrb)]
    have hlen := List.length_eraseIdx_of_lt hrc
    have hx := hc _ (List.getElem_mem hrc)
    rw [if_pos hhi] at ht
    refine ih _ _ _ _ (hx.trans hh) ha hb
      (fun x hy => hc x (List.mem_of_mem_eraseIdx hy)) hj (by omega) ?_ (by omega)
    rw [if_neg (not_lt.mpr hx)]
    omega

/-- The rank i sees three earlier slots, then a ++ x :: (b ++ c). A request past x of
rank at most H needs a.length ≤ H−4. From then on, every pending request of index
three pays for deleting the first fresh entry. -/
lemma after_two {H m : ℕ} (hH : 5 ≤ H) (hh : H ≤ m)
    (P : ℕ → ℕ → List ℕ → Prop)
    (stop : ∀ (t i : ℕ) (l : List ℕ), i ≤ 2 → P t i l)
    (go : ∀ (t r : ℕ) (l : List ℕ) (y : ℕ), l[r]? = some y →
      P t y (l.eraseIdx r) → P (t+1) (r+3) l)
    (t i : ℕ) (a : List ℕ) (x : ℕ) (b c : List ℕ)
    (hi : i ≤ m) (ha : ∀ y ∈ a, y ≤ H) (hx : x ≤ 2)
    (hb : ∀ y ∈ b, y ≤ H) (hc : ∀ y ∈ c, y ≤ H)
    (hu : min a.length (H-4) + H + (if H < i then 1 else 0) ≤
      b.countP (fun y => decide (y ≤ 3)) +
      (if i ≤ 3 ∧ a.length ≤ H-4 then 1 else 0) + 3)
    (ht : a.length + 1 + b.length + (if H < i then 1 else 0) ≤ t)
    (hl : t + m ≤ 3 + a.length + 1 + b.length + c.length) :
    P t i (a ++ x :: (b ++ c)) := by
  induction t generalizing i a b c with
  | zero => omega
  | succ t ih =>
    by_cases hi2 : i ≤ 2
    · exact stop _ _ _ hi2
    let r := i - 3
    have hr : i = r + 3 := by unfold r; omega
    rw [hr]
    rcases lt_trichotomy r a.length with h | h | h
    · refine go t r _ a[r] ?_ ?_
      · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]
      rw [List.eraseIdx_append_of_lt_length h]
      have hlen := List.length_eraseIdx_of_lt h
      have hy := ha _ (List.getElem_mem h)
      refine ih _ _ _ _ (hy.trans hh)
        (fun y hmem => ha y (List.mem_of_mem_eraseIdx hmem)) hb hc ?_ ?_ (by omega)
      · rw [if_neg (not_lt.mpr hy)]
        by_cases hp : i ≤ 3 ∧ a.length ≤ H - 4
        · rw [if_pos hp] at hu
          omega
        · rw [if_neg hp] at hu
          omega
      · rw [if_neg (not_lt.mpr hy)]
        omega
    · refine go t r _ x ?_ (stop _ _ _ hx)
      rw [List.getElem?_append_right h.ge, h, Nat.sub_self]
      rfl
    let j := r - a.length - 1
    have hj : r - a.length = j + 1 := by unfold j; omega
    have hp : ¬(i ≤ 3 ∧ a.length ≤ H - 4) := by omega
    rw [if_neg hp] at hu
    by_cases hjb : j < b.length
    · refine go t r _ b[j] ?_ ?_
      · rw [List.getElem?_append_right h.le, hj, List.getElem?_cons_succ,
          List.getElem?_append_left hjb, List.getElem?_eq_getElem hjb]
      rw [List.eraseIdx_append_of_length_le h.le, hj, List.eraseIdx_cons_succ,
        List.eraseIdx_append_of_lt_length hjb]
      have hlen := List.length_eraseIdx_of_lt hjb
      have hy := hb _ (List.getElem_mem hjb)
      have hcnt := congrArg (List.countP (fun y : ℕ => decide (y ≤ 3)))
        (List.take_append_drop j b)
      simp only [List.drop_eq_getElem_cons hjb, List.countP_append, List.countP_cons,
        decide_eq_true_eq] at hcnt
      refine ih _ _ _ _ (hy.trans hh) ha
        (fun y hmem => hb y (List.mem_of_mem_eraseIdx hmem)) hc ?_ ?_ (by omega)
      · rw [if_neg (not_lt.mpr hy), List.eraseIdx_eq_take_drop_succ, List.countP_append]
        by_cases hlow : b[j] ≤ 3
        · rw [if_pos hlow] at hcnt
          by_cases hhi : H < i
          · rw [if_pos hhi] at hu
            omega
          · rw [if_pos (And.intro hlow (show a.length ≤ H - 4 by omega))]
            omega
        · rw [if_neg hlow] at hcnt
          omega
      · rw [if_neg (not_lt.mpr hy)]
        omega
    have hcnt := List.countP_le_length (l := b) (p := fun y => decide (y ≤ 3))
    have hhi : H < i := by omega
    have hjc : j - b.length < c.length := by omega
    refine go t r _ ((c)[j - b.length]) ?_ ?_
    · rw [List.getElem?_append_right h.le, hj, List.getElem?_cons_succ,
        List.getElem?_append_right (le_of_not_gt hjb), List.getElem?_eq_getElem hjc]
    rw [List.eraseIdx_append_of_length_le h.le, hj, List.eraseIdx_cons_succ,
      List.eraseIdx_append_of_length_le (le_of_not_gt hjb)]
    have hlen := List.length_eraseIdx_of_lt hjc
    have hy := hc _ (List.getElem_mem hjc)
    rw [if_pos hhi] at ht
    refine ih _ _ _ _ (hy.trans hh) ha hb
      (fun y hmem => hc y (List.mem_of_mem_eraseIdx hmem)) ?_ ?_ (by omega)
    · rw [if_neg (not_lt.mpr hy)]
      omega
    · rw [if_neg (not_lt.mpr hy)]
      omega

/-- With two old slots, an index below two leaves the mark in the second position. Index
two requests it directly. -/
lemma reach_two {e H : ℕ} (hH : 5 ≤ H) (hh : H ≤ e)
    (W : ℕ → ℕ → List ℕ → Prop) (D : Prop)
    (go : ∀ (q i : ℕ) (l : List ℕ) (x : ℕ), W q i l → l[i]? = some x →
      W (q+1) x (l.eraseIdx i))
    (len : ∀ (q i : ℕ) (l : List ℕ), W q i l → l.length + q = 4*e)
    (win : ∀ (q i : ℕ) (l : List ℕ), W q i l → q+2 ≤ 3*e →
      l[i]? = some 0 ∨ (∃ (z : ℕ) (v : List ℕ), l = z :: 0 :: v) → D)
    (q i : ℕ) (a b : List ℕ) (hj : a.length = 2) (hi : i ≤ e)
    (hb : ∀ y ∈ b, y ≤ H) (hw : W q i (a ++ 0 :: b)) (hq : q + e/2 + 4 ≤ 3*e)
    (hs : ∃ (u : List ℕ) (x : ℕ) (v : List ℕ),
        b.take (e/2) = u ++ x :: v ∧ x ≤ 2 ∧
        2*H ≤ v.countP (fun y => decide (y ≤ 3)) + 6) : D := by
  let P (t r : ℕ) (l : List ℕ) : Prop :=
    ∀ k, k+t+3 ≤ 3*e → W k r (a ++ 0 :: l) → D
  have done (t r : ℕ) (l : List ℕ) (hr : r ≤ 2) : P t r l := by
    intro k hk hw'
    by_cases heq : r = 2
    · apply win _ _ _ hw' (by omega)
      left
      rw [List.getElem?_append_right (by omega : a.length ≤ r), hj, heq]
      rfl
    have hr' : r < a.length := by omega
    have hg : (a ++ 0 :: l)[r]? = some a[r] := by
      rw [List.getElem?_append_left hr', List.getElem?_eq_getElem hr']
    apply win _ _ _ (go _ _ _ _ hw' hg) (by omega)
    right
    rw [List.eraseIdx_append_of_lt_length hr']
    have hlen := List.length_eraseIdx_of_lt hr'
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp
      (show (a.eraseIdx r).length = 1 by omega)
    exact ⟨z, l, by rw [hz]; rfl⟩
  have shift (t r : ℕ) (l : List ℕ) (y : ℕ) (hy : l[r]? = some y)
      (hp : P t y (l.eraseIdx r)) : P (t+1) (r+3) l := by
    intro k hk hw'
    have hr : a.length ≤ r+3 := by omega
    have hr' : r+3-a.length = r+1 := by omega
    have hg : (a ++ 0 :: l)[r+3]? = some y := by
      rw [List.getElem?_append_right hr, hr', List.getElem?_cons_succ, hy]
    have hw'' := go _ _ _ _ hw' hg
    rw [List.eraseIdx_append_of_length_le hr, hr', List.eraseIdx_cons_succ] at hw''
    exact hp _ (by omega) hw''
  obtain ⟨u, x, v, huv, hx, hv⟩ := hs
  let z := b.drop (e/2)
  have heq : u ++ x :: (v ++ z) = b := by
    rw [← List.cons_append, ← List.append_assoc, ← huv]
    exact List.take_append_drop _ _
  have he := len _ _ _ hw
  rw [List.length_append, hj, List.length_cons] at he
  have hlu := congrArg List.length huv
  simp only [List.length_take, List.length_append, List.length_cons] at hlu
  have hlz := congrArg List.length heq
  simp only [List.length_append, List.length_cons] at hlz
  have hsub : ∀ y ∈ u ++ x :: (v ++ z), y ≤ H := by rw [heq]; exact hb
  have hreach := after_two hH hh P done shift (e/2+1) i u x v z hi
    (fun y hy => hsub y (by simp only [List.mem_append]; exact .inl hy)) hx
    (fun y hy => hsub y (by simp [hy])) (fun y hy => hsub y (by simp [hy]))
    (by split <;> omega) (by split <;> omega) (by omega)
  rw [heq] at hreach
  exact hreach q (by omega) hw

/-- The clock in P runs backwards from a fixed deadline. A and B are the latest times
allowed for the first and the second count respectively. -/
lemma sweep {e H : ℕ} (hH : 5 ≤ H) (hh : H ≤ e)
    (W : ℕ → ℕ → List ℕ → Prop) (D : Prop)
    (go : ∀ (q i : ℕ) (l : List ℕ) (x : ℕ), W q i l → l[i]? = some x →
      W (q+1) x (l.eraseIdx i))
    (len : ∀ (q i : ℕ) (l : List ℕ), W q i l → l.length + q = 4*e)
    (win : ∀ (q i : ℕ) (l : List ℕ), W q i l → q+2 ≤ 3*e →
      l[i]? = some 0 ∨ (∃ (z : ℕ) (v : List ℕ), l = z :: 0 :: v) → D)
    (first : ∀ (q i : ℕ) (a b : List ℕ), q + 2*H + 2 ≤ 2*e →
      a.length = H → i ≠ H → W q i (a ++ 0 :: b) →
      2*H ≤ (b.take (e/2)).countP (fun y => decide (y ≤ 3)) +
        (if i ≤ 3 then 1 else 0) + 6)
    (last : ∀ (q i : ℕ) (a b : List ℕ), q + 7 ≤ 2*e + e/2 →
      a.length = 3 → i < 3 → W q i (a ++ 0 :: b) →
      ∃ (u : List ℕ) (x : ℕ) (v : List ℕ),
        b.take (e/2) = u ++ x :: v ∧ x ≤ 2 ∧
        2*H ≤ v.countP (fun y => decide (y ≤ 3)) + 6)
    (r : ℕ) (u v : List ℕ) (hr : r ≤ e) (hu : ∀ y ∈ u, y ≤ e)
    (hv : ∀ y ∈ v, y ≤ H) (hl : u.length+1 = e) (hlt : H < e)
    (start : W 0 r (u ++ 0 :: v)) : D := by
  let P (T t i : ℕ) (l : List ℕ) : Prop :=
    ∀ q, q+t ≤ T → W q i l → D
  have stop (T : ℕ) (hT : T+2 ≤ 3*e) (t i : ℕ) (l : List ℕ)
      (he : l[i]? = some 0) : P T t i l := by
    intro q hq hw
    exact win _ _ _ hw (by omega) (.inl he)
  have move (T t i : ℕ) (l : List ℕ) (x : ℕ) (hx : l[i]? = some x)
      (hp : P T t x (l.eraseIdx i)) : P T (t+1) i l := by
    intro q hq hw
    exact hp (q+1) (by omega) (go _ _ _ _ hw hx)
  let A := 2*e-2*H-2
  let B := 2*e+e/2-7
  have three (t i : ℕ) (a b : List ℕ) (hj : a.length = 3) (hi : i < 3)
      (ha : ∀ y ∈ a, y ≤ e) (hb : ∀ y ∈ b, y ≤ H) : P B t i (a ++ 0 :: b) := by
    intro q hq hw
    have hq' : q+7 ≤ 2*e+e/2 := by unfold B at hq; omega
    have hi' : i < a.length := by omega
    have hg : (a ++ 0 :: b)[i]? = some a[i] := by
      rw [List.getElem?_append_left hi', List.getElem?_eq_getElem hi']
    have hw' := go _ _ _ _ hw hg
    rw [List.eraseIdx_append_of_lt_length hi'] at hw'
    have hh' := List.length_eraseIdx_of_lt hi'
    exact reach_two hH hh W D go len win _ _ _ _ (by omega)
      (ha _ (List.getElem_mem hi')) hb hw' (by omega) (last _ _ _ _ hq' hj hi hw)
  have cut (t i : ℕ) (a b : List ℕ) (hj : a.length = H) (hi : i ≤ e)
      (ha : ∀ y ∈ a, y ≤ e) (hb : ∀ y ∈ b, y ≤ H) : P A t i (a ++ 0 :: b) := by
    intro q hq hw
    have hq' : q+2*H+2 ≤ 2*e := by unfold A at hq; omega
    by_cases he : i = H
    · apply win _ _ _ hw (by omega)
      left
      rw [List.getElem?_append_right (by omega : a.length ≤ i), hj, he, Nat.sub_self]
      rfl
    have hfirst := first _ _ _ _ hq' hj he hw
    have hlen := len _ _ _ hw
    rw [List.length_append, List.length_cons] at hlen
    have hb₁ : ∀ y ∈ b.take (e/2), y ≤ H := fun _ hy => hb _ (List.mem_of_mem_take hy)
    have hb₂ : ∀ y ∈ b.drop (e/2), y ≤ H := fun _ hy => hb _ (List.mem_of_mem_drop hy)
    have hp := mid hH hh (P B) (stop B (by unfold B; omega)) three (move B)
      (e/2 + 2*H - 5) i a (b.take (e/2)) (b.drop (e/2)) hi ha hb₁ hb₂
      (by omega) (by rw [hj, ← two_mul]; exact hfirst)
      (by rw [List.length_take]; split <;> omega)
      (by rw [List.length_take, List.length_drop]; omega)
    rw [List.take_append_drop] at hp
    exact hp q (by unfold B; omega) hw
  have hlen := len _ _ _ start
  rw [List.length_append, List.length_cons] at hlen
  have hp := descend hh (P A) (stop A (by unfold A; omega)) cut (move A)
    A r u v hr hu hv (by omega) (by unfold A; omega) (by unfold A; omega)
  exact hp 0 (by omega) start

lemma power_bound {e : ℕ} (he : 67 ≤ e) : 3*e < 2^(e-1) := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [show i+1-1 = i-1+1 by omega, pow_succ]
    omega

lemma height {e : ℕ} (he : 67 ≤ e) :
    5 ≤ Nat.log 2 (3*e) + 1 ∧ Nat.log 2 (3*e) + 1 < e := by
  have h := Nat.le_log_of_pow_le (b := 2) (x := 4) (y := 3*e)
    (by decide) (by norm_num; omega)
  have h' := Nat.log_lt_of_lt_pow (by omega : 3*e ≠ 0) (power_bound he)
  omega

lemma tail_bound {n x : ℕ}
    (hx : x ∈ (List.range n).map (fun j => ((Nat.digits 2 (j+1)).sum-1)+1)) :
    x ≤ Nat.log 2 n + 1 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have ha := List.mem_range.mp hj
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hd := binary_weight_bound (j+1) (Nat.log 2 n + 1) (by omega)
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_oeis_a357993_R2_H2_R1_H2_R1.H1 := by
  let advance (s : (ℕ × List ℕ)) : Option (ℕ × List ℕ) :=
    s.2[s.1]?.map fun w => (w, s.2.eraseIdx s.1)
  let run (k : ℕ) : (ℕ × List ℕ) → Option (ℕ × List ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × List ℕ) → Option (ℕ × List ℕ)) (fun s => some s)
      (fun _ f s => (advance s).bind f) k
  let extend (s : (ℕ × List ℕ)) (z : List ℕ) : (ℕ × List ℕ) := (s.1, s.2 ++ z)
  let raised (p : ℕ) (s : (ℕ × List ℕ)) : (ℕ × List ℕ) := (s.1+1, p :: s.2.map Nat.succ)
  let code (j : ℕ) := (Nat.digits 2 j).sum - 1
  let cover (s : (ℕ × List ℕ)) (b : ℕ) : (ℕ × List ℕ) :=
    extend s (0 :: (List.range b).map (fun j => code (j+1)+1))
  let start : ℕ × List ℕ :=
    (65,[51,55,56,53,56,59,49,60,60,50,61,61,51,61,62,52,52,56,54,62,57,53,
         58,55,56,54,59,54,57,56,55,55,58,61,56,56,57,60,57,57,58,63,58,58,
         46,60,59,59,59,59,60,60,60,61,61,61,62,62,62,62,64,63,63,65,65,66])
  let evolve (i : ℕ) (s : ℕ × List ℕ) : ℕ × List ℕ :=
    let e := 67+i
    let p := ((run (3*e) (cover s (3*e))).getD (0, [])).2.headD 0
    raised p s
  let row (e : ℕ) : ℕ × List ℕ :=
    Nat.rec (motive := fun _ => ℕ × List ℕ) start evolve (e-67)

  have run_zero (s : (ℕ × List ℕ)) : run 0 s = some s := by rfl
  have run_succ (k : ℕ) (s : (ℕ × List ℕ)) : run (k+1) s = (advance s).bind (run k) := by rfl
  have run_add (i j : ℕ) (s : (ℕ × List ℕ)) :
      run (i+j) s = (run i s).bind (run j) := by
    induction i generalizing s with
    | zero => simp [run_zero]
    | succ i ih =>
      rw [Nat.succ_add, run_succ, run_succ]
      cases advance s with
      | none => rfl
      | some t => exact ih t

  have info (k : ℕ) (s u : ℕ × List ℕ) (hr : run k s = some u) :
      u.2.length + k = s.2.length ∧ ∀ x ∈ u.2, x ∈ s.2 := by
    induction k generalizing s with
    | zero =>
      rw [run_zero, Option.some.injEq] at hr
      subst s
      exact ⟨rfl, fun _ hx => hx⟩
    | succ k ih =>
      obtain ⟨r, l⟩ := s
      rw [run_succ] at hr
      change ((l[r]?.map fun x => (x, l.eraseIdx r)).bind (run k)) = some u at hr
      cases hg : l[r]? with
      | none => simp [hg] at hr
      | some x =>
        rw [hg] at hr
        obtain ⟨hl, hs⟩ := ih (x, l.eraseIdx r) hr
        have hi := (List.getElem?_eq_some_iff.mp hg).choose
        have hlen := List.length_eraseIdx_of_lt hi
        change u.2.length + k = (l.eraseIdx r).length at hl
        exact ⟨by change u.2.length + (k+1) = l.length; omega,
          fun _ hy => List.mem_of_mem_eraseIdx (hs _ hy)⟩

  have bounds (e : ℕ) (he : 67 ≤ e) :
      (row e).2.length + 1 = e ∧ (row e).1 ≤ e ∧ ∀ x ∈ (row e).2, x ≤ e := by
    induction e, he using Nat.le_induction with
    | base =>
      change start.2.length + 1 = 67 ∧ start.1 ≤ 67 ∧ ∀ x ∈ start.2, x ≤ 67
      unfold start
      decide
    | succ e he ih =>
      obtain ⟨hlen, hrank, hold⟩ := ih
      let p := ((run (3*e) (cover (row e) (3*e))).getD (0, [])).2.headD 0
      have hp : p ≤ e := by
        unfold p
        cases hg : run (3*e) (cover (row e) (3*e)) with
        | none => exact Nat.zero_le _
        | some u =>
          have hx := (info _ _ _ hg).2
          change u.2.headD 0 ≤ e
          cases hu : u.2 with
          | nil => exact Nat.zero_le _
          | cons y ys =>
            have hm := hx y (by simp [hu])
            rcases List.mem_append.mp hm with h | h
            · exact hold _ h
            rcases List.mem_cons.mp h with h | h
            · change y ≤ e
              rw [h]
              exact Nat.zero_le _
            exact (tail_bound h).trans (height he).2.le
      have heq : row (e+1) = raised p (row e) := by
        change (Nat.rec (motive := fun _ => ℕ × List ℕ) start evolve (e+1-67)) = _
        rw [show e+1-67 = (e-67)+1 by omega]
        change evolve (e-67) (row e) = _
        unfold evolve
        rw [show 67+(e-67)=e by omega]
      rw [heq]
      change (p :: (row e).2.map Nat.succ).length + 1 = e+1 ∧
        (row e).1+1 ≤ e+1 ∧ ∀ x ∈ p :: (row e).2.map Nat.succ, x ≤ e+1
      refine ⟨by rw [List.length_cons, List.length_map]; omega, by omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · omega
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact Nat.succ_le_succ (hold _ hy)

  intro hfirst hlast
  unfold OMA.R_oeis_a357993_R2_H2_R1_H2_R1.H1
  intro _advance _run _extend _raised _code _cover _start _evolve _row e he
  let H := Nat.log 2 (3*e) + 1
  let s := cover (row e) (3*e)
  let W (q i : ℕ) (l : List ℕ) := run q s = some (i,l)
  let D := ∃ (t : ℕ) (u : ℕ × List ℕ),
    t < 3*e-1 ∧ run t s = some u ∧
      (u.2[u.1]? = some 0 ∨ ∃ (z : ℕ) (l : List ℕ), u.2 = z :: 0 :: l)
  change D
  obtain ⟨hH, hlt⟩ := height (by omega : 67 ≤ e)
  obtain ⟨hlen, hr, hu⟩ := bounds e (by omega)
  let v := (List.range (3*e)).map (fun j => code (j+1)+1)
  have hv : ∀ y ∈ v, y ≤ H := fun _ hy => tail_bound hy
  have go (q i : ℕ) (l : List ℕ) (x : ℕ) (hw : W q i l) (hx : l[i]? = some x) :
      W (q+1) x (l.eraseIdx i) := by
    change run q s = some (i,l) at hw
    change run (q+1) s = _
    rw [run_add q 1, hw]
    change run (0+1) (i,l) = _
    have hadv : advance (i,l) = some (x, l.eraseIdx i) := by simp [advance, hx]
    rw [run_succ, hadv]
    rfl
  have len (q i : ℕ) (l : List ℕ) (hw : W q i l) : l.length+q = 4*e := by
    have ha := (info q s (i,l) hw).1
    change l.length + q = ((row e).2 ++ 0 :: v).length at ha
    rw [List.length_append, List.length_cons, show v.length = 3*e by simp [v]] at ha
    omega
  have win (q i : ℕ) (l : List ℕ) (hw : W q i l) (hq : q+2 ≤ 3*e)
      (hit : l[i]? = some 0 ∨ ∃ (z : ℕ) (w : List ℕ), l = z :: 0 :: w) : D :=
    ⟨q, (i,l), by omega, hw, hit⟩
  exact sweep hH hlt.le W D go len win (hfirst e he) (hlast e he)
    (row e).1 (row e).2 v hr hu hv hlen hlt rfl

end OMA.R_oeis_a357993_R2_H2_R1_H2_R1_H1_R1
