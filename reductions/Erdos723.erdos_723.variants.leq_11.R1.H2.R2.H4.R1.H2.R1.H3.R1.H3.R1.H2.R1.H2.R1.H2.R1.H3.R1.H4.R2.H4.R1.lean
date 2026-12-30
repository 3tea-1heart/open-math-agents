import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R2
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Reduction of the step with interior triples 2-7-14 and 3-6-13 (with 5-6-12, 4-7-11, 3-4-16)
-- to eight fixed systems of 37 interior triples, taken in four pairs.
-- The 19-point system has exactly 96 completions, eight orbits of 12 under relabellings of
-- the heavy lines and the points which preserve supports and fix the ten given triples.
-- Adapted from the reduction of the step with 2-7-13 and 3-6-14.
-- Credit: @denstu473 for the incidence model and third-point argument.
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private abbrev T (M : Model) (b : Fin 37) := M (.inr (.inl b))

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def g (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private abbrev ext0 (q : Fin 92) : Prop := 36 ≤ q.val ∧ q.val < 44
private abbrev ext1 (q : Fin 92) : Prop := q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50)
private abbrev ext2 (q : Fin 92) : Prop := q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56)
private abbrev ext3 (q : Fin 92) : Prop := q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62)

private def bucket (q : Fin 92) : Nat := if q.val < 36 then q.val / 6 else 6

private def Same (q r : Fin 92) : Prop :=
  bucket q = bucket r ∧ (ext0 q ↔ ext0 r) ∧ (ext1 q ↔ ext1 r) ∧
  (ext2 q ↔ ext2 r) ∧ (ext3 q ↔ ext3 r) ∧
  (q = 0 ↔ r = 0) ∧ (q = 19 ↔ r = 19) ∧ (q = 39 ↔ r = 39)

/-- The incidence model of the plane, without the choices made for rows 0 to 4. -/
private def Plane (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3) ∧
  (∀ p : Fin 19, (univ.filter fun b : Fin 37 => T M b (.inl p) = true).card + 2*(D p).card = 9) ∧
  (∀ q : Fin 92, (univ.filter fun b : Fin 37 => T M b (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
  (∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p)) ∧
  (∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p))

private def Base (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3) ∧
  (∀ p : Fin 19, (univ.filter fun b : Fin 37 => T M b (.inl p) = true).card + 2*(D p).card = 9) ∧
  (∀ q : Fin 92, (univ.filter fun b : Fin 37 => T M b (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
  (∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p)) ∧
  (∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
  (∀ p, T M 0 (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
  (∀ p, T M 1 (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
  (∀ p, T M 2 (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
  (∀ p, T M 3 (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
  (∀ q, T M 0 (.inr q) = decide (ext0 q)) ∧
  (∀ q, T M 1 (.inr q) = decide (ext1 q)) ∧
  (∀ q, T M 2 (.inr q) = decide (ext2 q)) ∧
  (∀ q, T M 3 (.inr q) = decide (ext3 q))

private def Packed (M : Model) : Prop :=
  ∀ q r : Fin 92, Same q r → q < r → T M 4 (.inr r) = true → T M 4 (.inr q) = true

private def Leaf (M : Model) : Prop :=
  (∀ p, T M 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 15)) ∧
  T M 4 (.inr 0) = true ∧
  (T M 4 (.inr 36) = true ∨ T M 4 (.inr 38) = true ∨ T M 4 (.inr 39) = true) ∧
  (∀ b p u v, 8 ≤ p.val → p.val < 11 → 2 ≤ u.val → u.val < v.val → v.val < 8 →
    T M b (.inl p) = true → T M b (.inl u) = true → T M b (.inl v) = false)

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

/-! ### The eight systems and the 12 relabellings -/

private def given : List (List (Fin 19)) :=
  [[0,17,18],[1,11,13],[1,12,15],[1,14,16],[2,5,15],[2,7,14],[5,6,12],[4,7,11],[3,6,13],[3,4,16]]

private def rest0 : List (List (Fin 19)) :=
  [[2,8,13],[2,9,16],[2,10,18],[3,8,14],[3,9,15],[3,10,17],[4,8,15],[4,9,18],[4,10,12],
   [5,8,17],[5,9,11],[5,10,16],[6,8,18],[6,9,14],[6,10,11],[7,8,12],[7,9,17],[7,10,13],
   [8,11,16],[9,12,13],[10,14,15],[11,14,17],[11,15,18],[12,14,18],[12,16,17],[13,15,17],[13,16,18]]

private def rest1 : List (List (Fin 19)) :=
  [[2,8,13],[2,9,16],[2,10,18],[3,8,14],[3,9,15],[3,10,17],[4,8,15],[4,9,18],[4,10,12],
   [5,8,17],[5,9,11],[5,10,16],[6,8,18],[6,9,14],[6,10,11],[7,8,12],[7,9,17],[7,10,13],
   [8,11,16],[9,12,13],[10,14,15],[11,14,18],[11,15,17],[12,14,17],[12,16,18],[13,15,18],[13,16,17]]

private def rest2 : List (List (Fin 19)) :=
  [[2,8,13],[2,9,16],[2,10,18],[3,8,15],[3,9,14],[3,10,17],[4,8,18],[4,9,15],[4,10,12],
   [5,8,17],[5,9,11],[5,10,16],[6,8,14],[6,9,18],[6,10,11],[7,8,12],[7,9,17],[7,10,13],
   [8,11,16],[9,12,13],[10,14,15],[11,14,17],[11,15,18],[12,14,18],[12,16,17],[13,15,17],[13,16,18]]

private def rest3 : List (List (Fin 19)) :=
  [[2,8,13],[2,9,16],[2,10,18],[3,8,15],[3,9,17],[3,10,14],[4,8,12],[4,9,18],[4,10,15],
   [5,8,16],[5,9,11],[5,10,17],[6,8,18],[6,9,14],[6,10,11],[7,8,17],[7,9,12],[7,10,13],
   [8,11,14],[9,13,15],[10,12,16],[11,15,17],[11,16,18],[12,13,18],[12,14,17],[13,16,17],[14,15,18]]

private def rest4 : List (List (Fin 19)) :=
  [[2,8,13],[2,9,16],[2,10,18],[3,8,15],[3,9,17],[3,10,14],[4,8,12],[4,9,18],[4,10,15],
   [5,8,16],[5,9,11],[5,10,17],[6,8,18],[6,9,14],[6,10,11],[7,8,17],[7,9,12],[7,10,13],
   [8,11,14],[9,13,15],[10,12,16],[11,15,18],[11,16,17],[12,13,17],[12,14,18],[13,16,18],[14,15,17]]

private def rest5 : List (List (Fin 19)) :=
  [[2,8,13],[2,9,16],[2,10,18],[3,8,15],[3,9,17],[3,10,14],[4,8,18],[4,9,12],[4,10,15],
   [5,8,17],[5,9,11],[5,10,16],[6,8,14],[6,9,18],[6,10,11],[7,8,12],[7,9,13],[7,10,17],
   [8,11,16],[9,14,15],[10,12,13],[11,14,17],[11,15,18],[12,14,18],[12,16,17],[13,15,17],[13,16,18]]

private def rest6 : List (List (Fin 19)) :=
  [[2,8,13],[2,9,16],[2,10,18],[3,8,14],[3,9,15],[3,10,17],[4,8,12],[4,9,18],[4,10,15],
   [5,8,16],[5,9,17],[5,10,11],[6,8,18],[6,9,11],[6,10,14],[7,8,17],[7,9,13],[7,10,12],
   [8,11,15],[9,12,14],[10,13,16],[11,14,17],[11,16,18],[12,13,18],[12,16,17],[13,15,17],[14,15,18]]

private def rest7 : List (List (Fin 19)) :=
  [[2,8,13],[2,9,16],[2,10,18],[3,8,14],[3,9,15],[3,10,17],[4,8,12],[4,9,18],[4,10,15],
   [5,8,16],[5,9,17],[5,10,11],[6,8,18],[6,9,11],[6,10,14],[7,8,17],[7,9,13],[7,10,12],
   [8,11,15],[9,12,14],[10,13,16],[11,14,18],[11,16,17],[12,13,17],[12,16,18],[13,15,18],[14,15,17]]

private def rests : List (List (List (Fin 19))) :=
  [rest0,rest1,rest2,rest3,rest4,rest5,rest6,rest7]

private def reps (k : Fin 8) : List (List (Fin 19)) := given ++ rests[k.val]!

private def ptTab : List (List (Fin 19)) :=
  [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
   [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15,16,17,18],
   [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15,16,17,18],
   [0,1,2,3,4,5,6,7,9,10,8,11,12,13,14,15,16,17,18],
   [0,1,2,3,4,5,6,7,10,8,9,11,12,13,14,15,16,17,18],
   [0,1,2,3,4,5,6,7,10,9,8,11,12,13,14,15,16,17,18],
   [0,1,6,7,4,5,2,3,8,9,10,16,15,14,13,12,11,17,18],
   [0,1,6,7,4,5,2,3,8,10,9,16,15,14,13,12,11,17,18],
   [0,1,6,7,4,5,2,3,9,8,10,16,15,14,13,12,11,17,18],
   [0,1,6,7,4,5,2,3,9,10,8,16,15,14,13,12,11,17,18],
   [0,1,6,7,4,5,2,3,10,8,9,16,15,14,13,12,11,17,18],
   [0,1,6,7,4,5,2,3,10,9,8,16,15,14,13,12,11,17,18]]

private def hvTab : List (List (Fin 6)) :=
  [[0,1,2,3,4,5],[0,1,2,3,4,5],[0,1,2,3,4,5],[0,1,2,3,4,5],[0,1,2,3,4,5],[0,1,2,3,4,5],
   [0,3,2,1,4,5],[0,3,2,1,4,5],[0,3,2,1,4,5],[0,3,2,1,4,5],[0,3,2,1,4,5],[0,3,2,1,4,5]]

private def pt (i : Fin 12) (p : Fin 19) : Fin 19 := (ptTab[i.val]!)[p.val]!

private def hv (i : Fin 12) (a : Fin 6) : Fin 6 := (hvTab[i.val]!)[a.val]!

private def inv (i : Fin 12) : Fin 12 := Fin.ofNat 12 (([0,1,2,4,3,5,6,7,8,10,9,11] : List Nat)[i.val]!)

private def row (k : Fin 8) (b : Fin 37) : List (Fin 19) := (reps k)[b.val]!

/-- A plane whose 37 short 3-secants meet the 19 points in the `k`-th system. -/
private def Completion (k : Fin 8) : Prop :=
  ∃ M : Model, Plane M ∧ ∀ b p, T M b (.inl p) = decide (p ∈ row k b)

/-! ### Pair masks -/

private def pm (l : List (Fin 19)) : Nat :=
  l.foldr (fun (p : Fin 19) acc => l.foldr (fun (q : Fin 19) acc =>
    if p.val < q.val then acc ||| 2 ^ (p.val * 19 + q.val) else acc) acc) 0

private theorem testBit_inner (p : Fin 19) (l : List (Fin 19)) (acc k : Nat) :
    (l.foldr (fun (q : Fin 19) acc => if p.val < q.val then acc ||| 2 ^ (p.val * 19 + q.val) else acc)
      acc).testBit k = true ↔
    acc.testBit k = true ∨ ∃ q ∈ l, p.val < q.val ∧ p.val * 19 + q.val = k := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.foldr_cons, List.mem_cons, exists_eq_or_imp]
    split
    · rename_i h
      rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
      simp only [h, true_and]
      exact or_assoc.trans (or_congr_right or_comm)
    · rename_i h
      rw [ih]
      simp only [h, false_and, false_or]

private theorem testBit_outer (m l : List (Fin 19)) (k : Nat) :
    (l.foldr (fun (p : Fin 19) acc => m.foldr (fun (q : Fin 19) acc =>
      if p.val < q.val then acc ||| 2 ^ (p.val * 19 + q.val) else acc) acc) 0).testBit k = true ↔
    ∃ p ∈ l, ∃ q ∈ m, p.val < q.val ∧ p.val * 19 + q.val = k := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldr_cons, List.mem_cons, exists_eq_or_imp]
    rw [testBit_inner, ih]
    exact Or.comm

private theorem testBit_pm (l : List (Fin 19)) (k : Nat) :
    (pm l).testBit k = true ↔ ∃ p ∈ l, ∃ q ∈ l, p.val < q.val ∧ p.val * 19 + q.val = k :=
  testBit_outer l l k

private theorem pm_congr {l m : List (Fin 19)} (h : ∀ p, p ∈ l ↔ p ∈ m) : pm l = pm m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Bool.eq_iff_iff, testBit_pm, testBit_pm]
  simp only [h]

private theorem mem_of_pm_eq {l m : List (Fin 19)} (h : pm l = pm m) (nd : m.Nodup)
    (two : 2 ≤ m.length) {x : Fin 19} (hx : x ∈ m) : x ∈ l := by
  obtain ⟨y, hy, ne⟩ : ∃ y ∈ m, y ≠ x := by
    by_contra! none
    match m, nd, two, none with
    | a :: b :: _, nd, _, none =>
      have ha := none a (by simp)
      have hb := none b (by simp)
      rw [List.nodup_cons] at nd
      exact nd.1 (by rw [ha, hb]; simp)
  have ne' : y.val ≠ x.val := fun e => ne (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne ne' with lt | lt
  · have : (pm m).testBit (y.val * 19 + x.val) = true :=
      (testBit_pm _ _).mpr ⟨y, hy, x, hx, lt, rfl⟩
    rw [← h, testBit_pm] at this
    obtain ⟨p, _, q, hq, _, e⟩ := this
    have : q = x := Fin.ext (by have := q.isLt; have := x.isLt; omega)
    exact this ▸ hq
  · have : (pm m).testBit (x.val * 19 + y.val) = true :=
      (testBit_pm _ _).mpr ⟨x, hx, y, hy, lt, rfl⟩
    rw [← h, testBit_pm] at this
    obtain ⟨p, hp, q, _, _, e⟩ := this
    have : p = x := Fin.ext (by have := q.isLt; have := y.isLt; omega)
    exact this ▸ hp

/-! ### Exhaustive search -/

private def okTriple (l : List (Fin 19)) : Bool :=
  (l.all fun p => l.all fun q => p == q || decide (Disjoint (D p) (D q))) &&
  !((l.any fun p => decide (8 ≤ p.val ∧ p.val < 11)) &&
    decide (2 ≤ (l.filter fun p => decide (2 ≤ p.val ∧ p.val < 8)).length))

private def admissible : List Nat :=
  (((List.finRange 19).sublistsLen 3).filter okTriple).map pm

/-- The codes `19 * p + q` of the pairs `p < q` with disjoint supports. -/
private def need : List Nat :=
  [17,18,30,31,32,33,34,35,43,45,46,47,48,51,52,53,54,56,61,63,65,66,67,70,71,72,73,74,83,84,85,86,87,88,91,92,94,101,103,104,105,106,107,110,111,112,122,123,124,125,126,127,128,132,141,142,143,144,145,146,147,150,163,164,165,166,167,168,169,170,182,183,184,185,186,187,188,189,201,202,203,204,205,206,207,208,222,223,224,225,226,227,241,242,243,244,245,246,262,263,264,265,281,282,283,284,302,303,321,322,341]

private theorem need_ok : ∀ k ∈ need, ∃ p q : Fin 19,
    p.val < q.val ∧ Disjoint (D p) (D q) ∧ p.val * 19 + q.val = k := by
  decide +kernel

private def images : List (List Nat) :=
  (List.finRange 8).flatMap fun k =>
    (List.finRange 12).map fun i => (reps k).map fun t => pm (t.map (pt i))

private def good (chosen : List Nat) : Bool :=
  images.any fun L => L.all fun x => chosen.contains x

/-- The pairs which lie in at least 1, 2, 3 and 4 candidates, as bit masks. -/
private def levels : List Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | [], a, b, c, d => (a, b, c, d)
  | t :: ts, a, b, c, d => levels ts (a ||| t) (b ||| (a &&& t)) (c ||| (b &&& t)) (d ||| (c &&& t))

private def needMask : Nat := need.foldr (fun k m => m ||| 2 ^ k) 0

private def choose1 (unc a next : Nat) : Nat :=
  if unc ^^^ (unc &&& a) = 0 then next else (unc ^^^ (unc &&& a)).log2

/-- An uncovered pair with few candidates, or 361 if every pair is covered.
This is only a heuristic: `walk` checks what it needs about the answer. -/
private def pick (cov : Nat) (cands : List Nat) : Nat :=
  let unc := needMask ^^^ (needMask &&& cov)
  if unc = 0 then 361 else
    match levels cands 0 0 0 0 with
    | (a, b, c, d) => choose1 unc a (choose1 unc b (choose1 unc c (choose1 unc d unc.log2)))

private def walk : Nat → Nat → List Nat → List Nat → Bool
  | 0, _, _, _ => false
  | n + 1, cov, cands, chosen =>
    let k := pick cov cands
    if k = 361 then good chosen
    else need.contains k && !cov.testBit k &&
      (cands.filter fun t => t.testBit k).all fun t =>
        walk n (cov ||| t) (cands.filter fun u => u &&& (cov ||| t) == 0) (t :: chosen)

private theorem and_zero_of {r c : Nat} (h : ∀ i, r.testBit i = true → c.testBit i = false) :
    r &&& c = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases hr : r.testBit i
  · rfl
  · rw [h i hr]; rfl

private theorem off_of_and_zero {r c : Nat} (h : r &&& c = 0) {i : Nat}
    (hr : r.testBit i = true) : c.testBit i = false := by
  have := congrArg (fun n => n.testBit i) h
  simpa [Nat.testBit_and, hr] using this

private theorem walk_sound (R : Nat → Prop)
    (lin : ∀ r s, R r → R s → r = s ∨ r &&& s = 0)
    (cover : ∀ k ∈ need, ∃ r, R r ∧ r.testBit k = true) :
    ∀ (n : Nat) (cov : Nat) (cands chosen : List Nat),
      (∀ c ∈ chosen, R c) →
      (∀ r, R r → r &&& cov = 0 ∨ ∀ i, r.testBit i = true → cov.testBit i = true) →
      (∀ r, R r → r &&& cov = 0 → r ∈ cands) →
      walk n cov cands chosen = true →
      ∃ L ∈ images, ∀ x ∈ L, R x := by
  intro n
  induction n with
  | zero => intro cov cands chosen _ _ _ h; simp [walk] at h
  | succ n ih =>
    intro cov cands chosen sub split full h
    rw [walk] at h
    generalize pick cov cands = k at h
    split at h
    · obtain ⟨L, hL, all⟩ := List.any_eq_true.mp h
      refine ⟨L, hL, fun x hx => sub x ?_⟩
      simpa using List.all_eq_true.mp all x hx
    · rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hneed, hfree⟩, hall⟩ := h
      have kneed : k ∈ need := by simpa using hneed
      have kfree : cov.testBit k = false := by simpa using hfree
      obtain ⟨r, Rr, rk⟩ := cover k kneed
      have r0 : r &&& cov = 0 := by
        rcases split r Rr with z | z
        · exact z
        · rw [z k rk] at kfree; contradiction
      have mem : r ∈ cands.filter fun t => t.testBit k :=
        List.mem_filter.mpr ⟨full r Rr r0, rk⟩
      refine ih (cov ||| r) _ (r :: chosen) ?_ ?_ ?_ (List.all_eq_true.mp hall r mem)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Rr
        · exact sub x hx
      · intro s Rs
        rcases lin s r Rs Rr with rfl | sr
        · right
          intro i hi
          simp [Nat.testBit_or, hi]
        · rcases split s Rs with z | z
          · left
            apply and_zero_of
            intro i hi
            rw [Nat.testBit_or, off_of_and_zero z hi, off_of_and_zero sr hi]
            rfl
          · right
            intro i hi
            simp [Nat.testBit_or, z i hi]
      · intro s Rs z
        refine List.mem_filter.mpr ⟨full s Rs ?_, by simpa using z⟩
        apply and_zero_of
        intro i hi
        have := off_of_and_zero z hi
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

private def givenMasks : List Nat := given.map pm

private def givenCov : Nat := givenMasks.foldr (· ||| ·) 0

private theorem walk_checked :
    walk 40 givenCov (admissible.filter fun u => u &&& givenCov == 0) givenMasks = true := by
  decide +kernel

private theorem given_bits :
    ∀ r ∈ givenMasks, r &&& givenCov = r := by
  decide +kernel

private theorem and_cov (r : Nat) (l : List Nat) (h : ∀ c ∈ l, r &&& c = 0) :
    r &&& l.foldr (· ||| ·) 0 = 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.foldr_cons, Nat.and_or_distrib_left, h c (by simp),
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    rfl

/-! ### Facts about the tables -/

private theorem pt_inv : ∀ (i : Fin 12) (p : Fin 19),
    pt (inv i) (pt i p) = p ∧ pt i (pt (inv i) p) = p := by
  decide +kernel

private def col (i : Fin 12) (q : Fin 92) : Fin 92 :=
  if q.val < 36 then Fin.ofNat 92 ((hv i (Fin.ofNat 6 (q.val / 6))).val * 6 + q.val % 6) else q

private theorem col_inv : ∀ (i : Fin 12) (q : Fin 92),
    col (inv i) (col i q) = q ∧ col i (col (inv i) q) = q := by
  decide +kernel

private def start (p : Fin 19) : Nat :=
  (((List.finRange 19).take p.val).map fun p => (D p).card + 2).sum

private def short (i : Fin 12) (c : Fin 68) : Fin 68 :=
  Fin.ofNat 68 (start (pt i (g c)) + c.val - start (g c))

private theorem short_inv : ∀ (i : Fin 12) (c : Fin 68),
    short (inv i) (short i c) = c ∧ short i (short (inv i) c) = c := by
  decide +kernel

private theorem short_g : ∀ (i : Fin 12) (c : Fin 68), g (short i c) = pt i (g c) := by
  decide +kernel

private theorem hv_inv : ∀ (i : Fin 12) (a : Fin 6),
    hv (inv i) (hv i a) = a ∧ hv i (hv (inv i) a) = a := by
  decide +kernel

private theorem D_pt : ∀ (i : Fin 12) (p : Fin 19) (a : Fin 6),
    (hv i a ∈ D (pt i p) ↔ a ∈ D p) := by
  decide +kernel

private theorem col_band : ∀ (i : Fin 12) (q : Fin 92),
    ((col i q).val < 36 ↔ q.val < 36) := by
  decide +kernel

private theorem col_heavy : ∀ (i : Fin 12) (q : Fin 92) (a : Fin 6),
    (((col i q).val < 36 ∧ (col i q).val / 6 = (hv i a).val) ↔
      (q.val < 36 ∧ q.val / 6 = a.val)) := by
  decide +kernel

private theorem rows_ok : ∀ (k : Fin 8) (b : Fin 37),
    (row k b).Nodup ∧ (row k b).length = 3 ∧ row k b ∈ reps k := by
  decide +kernel

private theorem rows_distinct : ∀ (k : Fin 8) (b c : Fin 37),
    pm (row k b) = pm (row k c) → b = c := by
  decide +kernel

/-! ### Transport -/

private theorem card_perm {α : Type} [Fintype α] [DecidableEq α] (e : Equiv.Perm α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun x => P (e x)).card = (univ.filter P).card :=
  Finset.card_equiv e (by simp)

private theorem plane_relabel {M : Model} (plane : Plane M) (i : Fin 12)
    (er : Equiv.Perm Rows) (ep : Equiv.Perm Points) (ρ : Equiv.Perm (Fin 37))
    (erH : ∀ a, er (.inl a) = .inl (hv i a))
    (erT : ∀ b, er (.inr (.inl b)) = .inr (.inl (ρ b)))
    (erS : ∀ c, er (.inr (.inr c)) = .inr (.inr (short i c)))
    (epI : ∀ p, ep (.inl p) = .inl (pt i p))
    (epE : ∀ q, ep (.inr q) = .inr (col i q)) :
    Plane (fun l p => M (er l) (ep p)) := by
  obtain ⟨rows, cols, meet, join, three, inside, outside, heavy, ext, shrt⟩ := plane
  have ptInj : Function.Injective (pt i) := fun a b h => by
    rw [← (pt_inv i a).1, ← (pt_inv i b).1, h]
  let π : Equiv.Perm (Fin 19) :=
    ⟨pt i, pt (inv i), fun p => (pt_inv i p).1, fun p => (pt_inv i p).2⟩
  let τ : Equiv.Perm (Fin 92) :=
    ⟨col i, col (inv i), fun q => (col_inv i q).1, fun q => (col_inv i q).2⟩
  have hD : ∀ p, (D (pt i p)).card = (D p).card := fun p => by
    let σ : Equiv.Perm (Fin 6) :=
      ⟨hv i, hv (inv i), fun a => (hv_inv i a).1, fun a => (hv_inv i a).2⟩
    refine (Finset.card_equiv σ (fun a => ?_)).symm
    exact (D_pt i p a).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (card_perm ep (fun p => M (er l) p = true)).trans (rows (er l))
  · intro p
    exact (card_perm er (fun l => M l (ep p) = true)).trans (cols (ep p))
  · intro l m ne
    obtain ⟨p, hp, only⟩ := meet (er l) (er m) (fun h => ne (er.injective h))
    refine ⟨ep.symm p, by simpa only [Equiv.apply_symm_apply] using hp, fun q hq => ?_⟩
    apply ep.injective
    simpa only [Equiv.apply_symm_apply] using only (ep q) hq
  · intro p q ne
    obtain ⟨l, hl, only⟩ := join (ep p) (ep q) (fun h => ne (ep.injective h))
    refine ⟨er.symm l, by simpa only [Equiv.apply_symm_apply] using hl, fun m hm => ?_⟩
    apply er.injective
    simpa only [Equiv.apply_symm_apply] using only (er m) hm
  · intro b
    change (univ.filter fun p : Fin 19 => M (er (.inr (.inl b))) (ep (.inl p)) = true).card = 3
    simp only [erT, epI]
    exact (card_perm π (fun p => T M (ρ b) (.inl p) = true)).trans (three (ρ b))
  · intro p
    change (univ.filter fun b : Fin 37 => M (er (.inr (.inl b))) (ep (.inl p)) = true).card
      + 2 * (D p).card = 9
    simp only [erT, epI]
    rw [card_perm ρ (fun b => T M b (.inl (pt i p)) = true), ← hD p]
    exact inside (pt i p)
  · intro q
    change (univ.filter fun b : Fin 37 => M (er (.inr (.inl b))) (ep (.inr q)) = true).card
      = if q.val < 36 then 2 else 4
    simp only [erT, epE]
    rw [card_perm ρ (fun b => T M b (.inr (col i q)) = true)]
    refine (outside (col i q)).trans ?_
    simp only [col_band]
  · intro a p
    change M (er (.inl a)) (ep (.inl p)) = _
    rw [erH, epI, heavy]
    exact decide_eq_decide.mpr (D_pt i p a)
  · intro a q
    change M (er (.inl a)) (ep (.inr q)) = _
    rw [erH, epE, ext]
    exact decide_eq_decide.mpr (col_heavy i q a)
  · intro c p
    change M (er (.inr (.inr c))) (ep (.inl p)) = _
    rw [erS, epI, shrt]
    refine decide_eq_decide.mpr ?_
    rw [short_g]
    exact ptInj.eq_iff

/-! ### From a model to one of the two systems -/

private theorem join_eq {M : Model} (base : Base M) {p q : Points} (ne : p ≠ q)
    {l m : Rows} (lp : M l p = true) (lq : M l q = true) (mp : M m p = true)
    (mq : M m q = true) : l = m := by
  obtain ⟨_, _, only⟩ := base.2.2.2.1 p q ne
  exact (only l ⟨lp, lq⟩).trans (only m ⟨mp, mq⟩).symm

private theorem apart_of {M : Model} (base : Base M) {b : Fin 37} {r s : Fin 19} (rs : r ≠ s)
    (hr : T M b (.inl r) = true) (hs : T M b (.inl s) = true) : Disjoint (D r) (D s) := by
  have heavy := base.2.2.2.2.2.2.2.1
  apply disjoint_left.mpr
  intro a ar as'
  have eq := join_eq base (fun h => rs (Sum.inl.inj h)) hr hs
    ((heavy a r).trans (decide_eq_true ar)) ((heavy a s).trans (decide_eq_true as'))
  cases eq

private theorem pair_row {M : Model} (base : Base M) {p q : Fin 19}
    (ne : p ≠ q) (disj : Disjoint (D p) (D q)) :
    ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true := by
  obtain ⟨l, ⟨hp, hq⟩, _⟩ := base.2.2.2.1 (.inl p) (.inl q) (fun h => ne (Sum.inl.inj h))
  have heavy := base.2.2.2.2.2.2.2.1
  have short := base.2.2.2.2.2.2.2.2.2.1
  rcases l with a | (b | c)
  · rw [heavy, decide_eq_true_eq] at hp hq
    exact (disjoint_left.mp disj hp hq).elim
  · exact ⟨b, hp, hq⟩
  · rw [short, decide_eq_true_eq] at hp hq
    exact (ne (hp.symm.trans hq)).elim

private def pts (M : Model) (b : Fin 37) : List (Fin 19) :=
  (List.finRange 19).filter fun p => T M b (.inl p)

private theorem mem_pts {M : Model} {b : Fin 37} {p : Fin 19} :
    p ∈ pts M b ↔ T M b (.inl p) = true := by
  simp [pts]

private theorem pts_nodup (M : Model) (b : Fin 37) : (pts M b).Nodup :=
  (List.nodup_finRange 19).filter _

private theorem pts_length {M : Model} (base : Base M) (b : Fin 37) : (pts M b).length = 3 := by
  rw [← List.toFinset_card_of_nodup (pts_nodup M b)]
  refine (congrArg Finset.card ?_).trans (base.2.2.2.2.1 b)
  ext p
  simp [mem_pts]

private theorem pts_admissible {M : Model} (base : Base M) (leaf : Leaf M) (b : Fin 37) :
    pm (pts M b) ∈ admissible := by
  refine List.mem_map.mpr ⟨pts M b, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · exact List.mem_sublistsLen.mpr ⟨List.filter_sublist, pts_length base b⟩
  · rw [okTriple, Bool.and_eq_true]
    constructor
    · rw [List.all_eq_true]
      intro p hp
      rw [List.all_eq_true]
      intro q hq
      rw [Bool.or_eq_true]
      by_cases e : p = q
      · exact Or.inl (by simp [e])
      · exact Or.inr (decide_eq_true (apart_of base e (mem_pts.mp hp) (mem_pts.mp hq)))
    · rw [Bool.not_eq_true', Bool.and_eq_false_iff]
      by_cases h : (pts M b).any (fun p => decide (8 ≤ p.val ∧ p.val < 11)) = true
      · right
        obtain ⟨p, hp, range⟩ := List.any_eq_true.mp h
        rw [decide_eq_true_eq] at range
        rw [decide_eq_false_iff_not]
        intro two
        set l := (pts M b).filter fun p => decide (2 ≤ p.val ∧ p.val < 8) with hl
        have nd : l.Nodup := (pts_nodup M b).filter _
        have facts : ∀ x ∈ l, T M b (.inl x) = true ∧ 2 ≤ x.val ∧ x.val < 8 := by
          intro x hx
          rw [hl, List.mem_filter, decide_eq_true_eq] at hx
          exact ⟨mem_pts.mp hx.1, hx.2⟩
        match l, nd, two, facts with
        | u :: v :: _, nd, _, facts =>
          have fu := facts u (by simp)
          have fv := facts v (by simp)
          have ne : u.val ≠ v.val := fun e => by
            rw [List.nodup_cons] at nd
            exact nd.1 (by rw [Fin.ext e]; simp)
          rcases Nat.lt_or_gt_of_ne ne with lt | lt
          · have off := leaf.2.2.2 b p u v range.1 range.2 fu.2.1 lt fv.2.2
              (mem_pts.mp hp) fu.1
            rw [off] at fv
            exact Bool.false_ne_true fv.1
          · have off := leaf.2.2.2 b p v u range.1 range.2 fv.2.1 lt fu.2.2
              (mem_pts.mp hp) fv.1
            rw [off] at fu
            exact Bool.false_ne_true fu.1
      · left
        simpa using h

private def Real (M : Model) (r : Nat) : Prop := ∃ b : Fin 37, pm (pts M b) = r

private theorem real_lin {M : Model} (base : Base M) (r s : Nat) (hr : Real M r)
    (hs : Real M s) : r = s ∨ r &&& s = 0 := by
  obtain ⟨b, rfl⟩ := hr
  obtain ⟨c, rfl⟩ := hs
  by_cases h : pm (pts M b) &&& pm (pts M c) = 0
  · exact Or.inr h
  left
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_pm, testBit_pm] at hi
  obtain ⟨⟨p, hp, q, hq, lt, e⟩, ⟨p', hp', q', hq', _, e'⟩⟩ := hi
  have eq : q' = q := Fin.ext (by have := q.isLt; have := q'.isLt; omega)
  have ep : p' = p := Fin.ext (by have := q.isLt; have := q'.isLt; omega)
  rw [ep] at hp'
  rw [eq] at hq'
  have ne : (Sum.inl p : Points) ≠ Sum.inl q := fun h => by
    have := congrArg Fin.val (Sum.inl.inj h)
    omega
  have := join_eq base ne (mem_pts.mp hp) (mem_pts.mp hq) (mem_pts.mp hp') (mem_pts.mp hq')
  rw [Sum.inl.inj (Sum.inr.inj this)]

private theorem real_cover {M : Model} (base : Base M) (k : Nat) (hk : k ∈ need) :
    ∃ r, Real M r ∧ r.testBit k = true := by
  obtain ⟨p, q, lt, disj, rfl⟩ := need_ok k hk
  have ne : p ≠ q := fun h => (ne_of_lt lt) (congrArg Fin.val h)
  obtain ⟨b, bp, bq⟩ := pair_row base ne disj
  exact ⟨_, ⟨b, rfl⟩, (testBit_pm _ _).mpr
    ⟨p, mem_pts.mpr bp, q, mem_pts.mpr bq, lt, rfl⟩⟩

private theorem given_real {M : Model} (base : Base M) (leaf : Leaf M)
    (u : Triple M 2 7 14) (v : Triple M 5 6 12) (w : Triple M 4 7 11)
    (x : Triple M 3 6 13) (y : Triple M 3 4 16) : ∀ c ∈ givenMasks, Real M c := by
  have of : ∀ (b : Fin 37) (t : List (Fin 19)), t.Nodup → t.length = 3 →
      (∀ p ∈ t, T M b (.inl p) = true) → Real M (pm t) := by
    intro b t nd len all
    refine ⟨b, pm_congr fun p => ?_⟩
    have sub : t.toFinset ⊆ (pts M b).toFinset := fun a ha => by
      rw [List.mem_toFinset] at ha ⊢
      exact mem_pts.mpr (all a ha)
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [List.toFinset_card_of_nodup nd, List.toFinset_card_of_nodup (pts_nodup M b),
        len, pts_length base b])
    rw [← List.mem_toFinset, ← eq, List.mem_toFinset]
  have fixed : ∀ (b : Fin 37) (a c d : Fin 19), [a, c, d].Nodup →
      (∀ p, T M b (.inl p) = decide (p = a ∨ p = c ∨ p = d)) → Real M (pm [a, c, d]) := by
    intro b a c d nd h
    refine of b _ nd rfl fun p hp => ?_
    rw [h]
    exact decide_eq_true (by simpa using hp)
  have tri : ∀ a c d : Fin 19, [a, c, d].Nodup → Triple M a c d → Real M (pm [a, c, d]) := by
    rintro a c d nd ⟨b, ha, hc, hd⟩
    refine of b _ nd rfl fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  obtain ⟨_, _, _, _, _, _, _, _, _, _, t0, t1, t2, t3, _⟩ := id base
  intro c hc
  simp only [givenMasks, given, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixed 0 0 17 18 (by decide) t0
  · exact fixed 1 1 11 13 (by decide) t1
  · exact fixed 2 1 12 15 (by decide) t2
  · exact fixed 3 1 14 16 (by decide) t3
  · exact fixed 4 2 5 15 (by decide) leaf.1
  · exact tri 2 7 14 (by decide) u
  · exact tri 5 6 12 (by decide) v
  · exact tri 4 7 11 (by decide) w
  · exact tri 3 6 13 (by decide) x
  · exact tri 3 4 16 (by decide) y

def H1 : Prop := ¬ (Completion 0 ∨ Completion 1)

def H2 : Prop := ¬ (Completion 2 ∨ Completion 3)

def H3 : Prop := ¬ (Completion 4 ∨ Completion 5)

def H4 : Prop := ¬ (Completion 6 ∨ Completion 7)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R2.H4 := by
  intro h1 h2 h3 h4
  change ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 14 ∧ Triple M 5 6 12 ∧
    Triple M 4 7 11 ∧ Triple M 3 6 13 ∧ Triple M 3 4 16
  rintro ⟨M, base, leaf, _, u, v, w, x, y⟩
  have sub := given_real base leaf u v w x y
  have adm : ∀ r, Real M r → r ∈ admissible := by
    rintro r ⟨b, rfl⟩
    exact pts_admissible base leaf b
  have found : ∃ L ∈ images, ∀ z ∈ L, Real M z := by
    refine walk_sound (Real M) (real_lin base) (real_cover base) 40 givenCov _
      givenMasks sub ?_ ?_ walk_checked
    · intro r hr
      by_cases z : r ∈ givenMasks
      · right
        intro i hi
        have e := given_bits r z
        rw [← e, Nat.testBit_and, Bool.and_eq_true] at hi
        exact hi.2
      · left
        refine and_cov r givenMasks fun c hc => ?_
        rcases real_lin base r c hr (sub c hc) with e | e
        · exact absurd (e ▸ hc) z
        · exact e
    · intro r hr z
      exact List.mem_filter.mpr ⟨adm r hr, by simpa using z⟩
  obtain ⟨L, hL, allReal⟩ := found
  obtain ⟨k, _, hL⟩ := List.mem_flatMap.mp hL
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hL
  have choose_row : ∀ b : Fin 37, ∃ c : Fin 37, pm (pts M c) = pm ((row k b).map (pt i)) :=
    fun b => allReal _ (List.mem_map.mpr ⟨row k b, (rows_ok k b).2.2, rfl⟩)
  choose ρ hρ using choose_row
  have ptInj : Function.Injective (pt i) := fun a b h => by
    rw [← (pt_inv i a).1, ← (pt_inv i b).1, h]
  have mem : ∀ (b : Fin 37) (p : Fin 19), T M (ρ b) (.inl (pt i p)) = decide (p ∈ row k b) := by
    intro b p
    have nd : ((row k b).map (pt i)).Nodup := (rows_ok k b).1.map ptInj
    have len : ((row k b).map (pt i)).length = 3 := by
      rw [List.length_map]; exact (rows_ok k b).2.1
    have inc : ((row k b).map (pt i)).toFinset ⊆ (pts M (ρ b)).toFinset := fun a ha => by
      rw [List.mem_toFinset] at ha ⊢
      exact mem_of_pm_eq (hρ b) nd (by omega) ha
    have eq := Finset.eq_of_subset_of_card_le inc (by
      rw [List.toFinset_card_of_nodup nd, List.toFinset_card_of_nodup (pts_nodup M (ρ b)),
        len, pts_length base])
    rw [Bool.eq_iff_iff, decide_eq_true_eq, ← mem_pts, ← List.mem_toFinset, ← eq,
      List.mem_toFinset, List.mem_map_of_injective ptInj]
  have ρInj : Function.Injective ρ := by
    intro a b h
    apply rows_distinct k
    apply pm_congr
    intro p
    have ea := mem a p
    have eb := mem b p
    rw [h] at ea
    exact decide_eq_decide.mp (ea.symm.trans eb)
  let ρe : Equiv.Perm (Fin 37) := Equiv.ofBijective ρ (Finite.injective_iff_bijective.mp ρInj)
  let σ : Equiv.Perm (Fin 6) :=
    ⟨hv i, hv (inv i), fun a => (hv_inv i a).1, fun a => (hv_inv i a).2⟩
  let κ : Equiv.Perm (Fin 68) :=
    ⟨short i, short (inv i), fun c => (short_inv i c).1, fun c => (short_inv i c).2⟩
  let π : Equiv.Perm (Fin 19) :=
    ⟨pt i, pt (inv i), fun p => (pt_inv i p).1, fun p => (pt_inv i p).2⟩
  let τ : Equiv.Perm (Fin 92) :=
    ⟨col i, col (inv i), fun q => (col_inv i q).1, fun q => (col_inv i q).2⟩
  let er : Equiv.Perm Rows := Equiv.sumCongr σ (Equiv.sumCongr ρe κ)
  let ep : Equiv.Perm Points := Equiv.sumCongr π τ
  have plane : Plane M := by
    obtain ⟨a, b, c, d, e, f, g', h, j, l, _⟩ := base
    exact ⟨a, b, c, d, e, f, g', h, j, l⟩
  have plane' := plane_relabel plane i er ep ρe (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  have done : Completion k := ⟨_, plane', fun b p => mem b p⟩
  match k, done with
  | 0, done => exact h1 (Or.inl done)
  | 1, done => exact h1 (Or.inr done)
  | 2, done => exact h2 (Or.inl done)
  | 3, done => exact h2 (Or.inr done)
  | 4, done => exact h3 (Or.inl done)
  | 5, done => exact h3 (Or.inr done)
  | 6, done => exact h4 (Or.inl done)
  | 7, done => exact h4 (Or.inr done)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1
