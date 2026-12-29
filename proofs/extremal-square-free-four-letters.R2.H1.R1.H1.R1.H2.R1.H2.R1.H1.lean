import OMAReductions.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388696
-- Credit: @winsid96 for the eight-gap formulation. We count only the
-- possible letters of a short square that crosses the insertion point.
namespace EightGaps
open Finset
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open scoped Classical

private abbrev Word := List (Fin 4)

-- Pad with five empty places so the leftmost window has no truncated indices.
private def col (w : Word) (i : ℕ) : Option (Fin 4) :=
  if i < 5 then none else w[i - 5]?

private def hit (w : Word) (i d : ℕ) : Prop :=
  5 ≤ i ∧ i+d < w.length+5 ∧ col w i = col w (i+d)

private noncomputable def mark (w : Word) (i : ℕ) : ℕ :=
  if hit w i 2 then 1 else if hit w i 3 then 2 else 0

private lemma forbid (w : Word) (hw : SquareFree w) (i d : ℕ) (hd : 1 ≤ d)
    (h : ∀ j < d, hit w (i+j) d) : False := by
  have h0 := (h 0 hd).1
  have h1 := (h (d-1) (by omega)).2.1
  apply (sf_iff w).mp hw (i-5) d hd (by omega)
  intro j lo hi
  obtain ⟨a,_,e⟩ := h (j+5-i) (by omega)
  rw [show i+(j+5-i) = j+5 by omega] at e
  simpa only [col, if_neg (show ¬ j+5 < 5 by omega),
    if_neg (show ¬ j+5+d < 5 by omega), Nat.add_sub_cancel,
    show j+5+d-5 = j+d by omega] using e

private lemma adjacent (w : Word) (hw : SquareFree w) (i : ℕ)
    (lo : 5 ≤ i) (hi : i+1 < w.length+5) : col w i ≠ col w (i+1) := by
  intro e
  apply forbid w hw i 1 le_rfl
  intro j hj
  obtain rfl : j = 0 := by omega
  exact ⟨lo,hi,e⟩

private lemma one (w : Word) (i : ℕ) : mark w i = 1 ↔ hit w i 2 := by
  unfold mark
  split_ifs <;> simp_all

private lemma two (w : Word) (hw : SquareFree w) (i : ℕ) :
    mark w i = 2 ↔ hit w i 3 := by
  by_cases h : hit w i 2
  · have no : ¬ hit w i 3 := fun h' =>
      adjacent w hw (i+2) (by have := h.1; omega) h'.2.1 (h.2.2.symm.trans h'.2.2)
    simp [mark,h,no]
  · simp [mark,h]

private lemma pair (w : Word) (hw : SquareFree w) (i : ℕ) :
    mark w (i+1) = 1 → mark w i = 0 := by
  intro hm
  have H := (one w _).mp hm
  have np : ¬ hit w i 2 := by
    intro h
    apply forbid w hw i 2 (by decide)
    intro j hj
    interval_cases j
    · exact h
    · exact H
  have nq : ¬ hit w i 3 := by
    intro h
    exact adjacent w hw i h.1 (by have := h.2.1;omega) (h.2.2.trans H.2.2.symm)
  simp [mark,np,nq]

private lemma triple (w : Word) (hw : SquareFree w) (i : ℕ) :
    mark w i = 2 → mark w (i+1) = 2 → mark w (i+2) = 2 → False := by
  intro a b c
  apply forbid w hw i 3 (by decide)
  intro j hj
  apply (two w hw _).mp
  interval_cases j
  · exact a
  · exact b
  · exact c

-- Mark 1 means equality at distance two, mark 2 at distance three.
-- The only overlap we need to subtract is the forced common letter
-- at offsets 3 and 6 when the marks at offsets 2, 3, 5 are 1, 2, 1.
private def cost (a b c d e f g : Nat) : Nat :=
  let l := c == 1 || (b == 2 && (a == 2 || d == 1))
  let r := f == 1 || (f == 2 && (g == 2 || e == 1))
  if l then if r && !(c == 1 && d == 2 && f == 1) then 2 else 1
  else if r then 1 else 0

-- Enumerate only legal extensions of a mark sequence. A 1 must follow
-- a 0 and three successive 2s would give a square of length six.
-- The two finite checks split eight gaps as three plus five.
private def fan (x y : Nat) (p : Nat → Bool) : Bool :=
  p 0 && (y != 0 || p 1) && ((x == 2 && y == 2) || p 2)

set_option maxHeartbeats 3000000 in
private theorem check3 :
   (fan 0 0 fun a =>
  fan 0 a fun b =>
  fan a b fun c =>
  fan b c fun d =>
  fan c d fun e =>
  fan d e fun f =>
  fan e f fun g =>
  fan f g fun h =>
  fan g h fun i =>
  decide (cost a b c d e f g + cost b c d e f g h + cost c d e f g h i ≤ 4)) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check5 :
   (fan 0 0 fun a =>
  fan 0 a fun b =>
  fan a b fun c =>
  fan b c fun d =>
  fan c d fun e =>
  fan d e fun f =>
  fan e f fun g =>
  fan f g fun h =>
  fan g h fun i =>
  fan h i fun j =>
  fan i j fun k =>
  decide (cost a b c d e f g + cost b c d e f g h + cost c d e f g h i + cost d e f g h i j + cost e f g h i j k ≤ 6)) = true := by decide +kernel


private lemma selectFan {x y : ℕ} {p : ℕ → Bool} (h : fan x y p = true)
    (z : ℕ) (hz : z ≤ 2) (hp : z = 1 → y = 0) (hq : x = 2 → y = 2 → z = 2 → False) :
    p z = true := by
  unfold fan at h
  have h₀ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have h₂ := (Bool.and_eq_true_iff.mp h).2
  interval_cases z
  · exact h₀
  · simpa [hp rfl] using h₁
  · by_cases a : x = 2
    · have b : y ≠ 2 := fun b => hq a b rfl
      simpa [b] using h₂
    · simpa [a] using h₂

private lemma small (w : Word) (i : ℕ) : mark w i ≤ 2 := by
  unfold mark
  split_ifs <;> decide

private noncomputable def penalty (w : Word) (i : ℕ) : ℕ :=
  cost (mark w i) (mark w (i+1)) (mark w (i+2)) (mark w (i+3)) (mark w (i+4))
    (mark w (i+5)) (mark w (i+6))

private lemma block3 (w : Word) (hw : SquareFree w) (i : ℕ) :
    penalty w (i+0) + penalty w (i+1) + penalty w (i+2) ≤ 4 := by
  have v0 := selectFan check3 _ (small w (i+0)) (fun _ => rfl) (by simp)
  have v1 := selectFan v0 _ (small w (i+1)) (pair w hw (i+0)) (by simp)
  have v2 := selectFan v1 _ (small w (i+2)) (pair w hw (i+1)) (triple w hw (i+0))
  have v3 := selectFan v2 _ (small w (i+3)) (pair w hw (i+2)) (triple w hw (i+1))
  have v4 := selectFan v3 _ (small w (i+4)) (pair w hw (i+3)) (triple w hw (i+2))
  have v5 := selectFan v4 _ (small w (i+5)) (pair w hw (i+4)) (triple w hw (i+3))
  have v6 := selectFan v5 _ (small w (i+6)) (pair w hw (i+5)) (triple w hw (i+4))
  have v7 := selectFan v6 _ (small w (i+7)) (pair w hw (i+6)) (triple w hw (i+5))
  have v8 := selectFan v7 _ (small w (i+8)) (pair w hw (i+7)) (triple w hw (i+6))
  exact of_decide_eq_true v8

private lemma block5 (w : Word) (hw : SquareFree w) (i : ℕ) :
    penalty w (i+0) + penalty w (i+1) + penalty w (i+2) + penalty w (i+3) + penalty w (i+4) ≤ 6 := by
  have v0 := selectFan check5 _ (small w (i+0)) (fun _ => rfl) (by simp)
  have v1 := selectFan v0 _ (small w (i+1)) (pair w hw (i+0)) (by simp)
  have v2 := selectFan v1 _ (small w (i+2)) (pair w hw (i+1)) (triple w hw (i+0))
  have v3 := selectFan v2 _ (small w (i+3)) (pair w hw (i+2)) (triple w hw (i+1))
  have v4 := selectFan v3 _ (small w (i+4)) (pair w hw (i+3)) (triple w hw (i+2))
  have v5 := selectFan v4 _ (small w (i+5)) (pair w hw (i+4)) (triple w hw (i+3))
  have v6 := selectFan v5 _ (small w (i+6)) (pair w hw (i+5)) (triple w hw (i+4))
  have v7 := selectFan v6 _ (small w (i+7)) (pair w hw (i+6)) (triple w hw (i+5))
  have v8 := selectFan v7 _ (small w (i+8)) (pair w hw (i+7)) (triple w hw (i+6))
  have v9 := selectFan v8 _ (small w (i+9)) (pair w hw (i+8)) (triple w hw (i+7))
  have v10 := selectFan v9 _ (small w (i+10)) (pair w hw (i+9)) (triple w hw (i+8))
  exact of_decide_eq_true v10

private lemma window (w : Word) (hw : SquareFree w) (i : ℕ) :
    ∑ t ∈ range 8, penalty w (i+t) ≤ 10 := by
  have h := Nat.add_le_add (block3 w hw i) (block5 w hw (i+3))
  simp only [sum_range_succ, sum_range_zero, zero_add]
  simp only [Nat.add_assoc, Nat.reduceAdd] at h ⊢
  exact h
-- At gap i, the symbols immediately beside the gap have padded indices
-- i+4 and i+5. Apart from those symbols, each side forbids at most one.
private noncomputable def leftOn (w : Word) (i : ℕ) : Bool :=
  mark w (i+2) == 1 || (mark w (i+1) == 2 && (mark w i == 2 || mark w (i+3) == 1))

private noncomputable def rightOn (w : Word) (i : ℕ) : Bool :=
  mark w (i+5) == 1 || (mark w (i+5) == 2 && (mark w (i+6) == 2 || mark w (i+4) == 1))

private noncomputable def leftVal (w : Word) (i : ℕ) :=
  if mark w (i+2) = 1 then col w (i+3) else col w (i+2)

private noncomputable def rightVal (w : Word) (i : ℕ) :=
  if mark w (i+5) = 1 then col w (i+6) else col w (i+7)

private noncomputable def extra (w : Word) (i : ℕ) : Finset (Option (Fin 4)) :=
  (if leftOn w i then {leftVal w i} else ∅) ∪
    (if rightOn w i then {rightVal w i} else ∅)

private noncomputable def excluded (w : Word) (i : ℕ) :=
  insert (col w (i+4)) (insert (col w (i+5)) (extra w i))

private noncomputable def good (w : Word) (i : ℕ) :=
  (univ : Finset (Fin 4)).filter (fun c => some c ∉ excluded w i)

private lemma extra_card (w : Word) (hw : SquareFree w) (i : ℕ) :
    (extra w i).card ≤ penalty w i := by
  let dup := mark w (i+2) == 1 && mark w (i+3) == 2 && mark w (i+5) == 1
  change _ ≤ if leftOn w i then (if rightOn w i && !dup then 2 else 1)
    else (if rightOn w i then 1 else 0)
  unfold extra
  cases l : leftOn w i <;> cases r : rightOn w i
  · simp
  · simp
  · simp
  · by_cases h : dup = true
    · have ⟨⟨a,b⟩,c⟩ : (mark w (i+2) = 1 ∧ mark w (i+3) = 2) ∧ mark w (i+5) = 1 := by
        simpa [dup] using h
      have e : leftVal w i = rightVal w i := by
        rw [leftVal, rightVal, if_pos a, if_pos c]
        exact ((two w hw _).mp b).2.2
      simp [h,e]
    · have h' : dup = false := by cases hd : dup <;> simp_all
      simpa [h'] using card_union_le ({leftVal w i} : Finset _) {rightVal w i}

private lemma enough (w : Word) (hw : SquareFree w) (i : ℕ) :
    2 ≤ (good w i).card + penalty w i := by
  have e : (excluded w i).card ≤ penalty w i + 2 := by
    unfold excluded
    have := card_insert_le (col w (i+4)) (insert (col w (i+5)) (extra w i))
    have := card_insert_le (col w (i+5)) (extra w i)
    have := extra_card w hw i
    omega
  let bad := (univ : Finset (Fin 4)).filter (fun c => some c ∈ excluded w i)
  have b : bad.card ≤ (excluded w i).card := by
    refine card_le_card_of_injOn some (fun c hc => (mem_filter.mp hc).2) ?_
    intro x _ y _ eq
    exact Option.some.inj eq
  have p : bad.card + (good w i).card = 4 := by
    simpa only [bad, good, card_univ, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) (fun c => some c ∈ excluded w i)
  omega

private lemma exclusions (w : Word) (hw : SquareFree w) (g : ℕ) (c : Fin 4) (hc : c ∈ good w g) :
    (some c ≠ col w (g+4)) ∧ (some c ≠ col w (g+5)) ∧
    (hit w (g+2) 2 → some c ≠ col w (g+3)) ∧
    (hit w (g+5) 2 → some c ≠ col w (g+6)) ∧
    (hit w (g+1) 3 → (hit w g 3 ∨ hit w (g+3) 2) → some c ≠ col w (g+2)) ∧
    (hit w (g+5) 3 → (hit w (g+6) 3 ∨ hit w (g+4) 2) → some c ≠ col w (g+7)) := by
  have hn := (mem_filter.mp hc).2
  simp only [excluded,mem_insert,not_or] at hn
  have l (a : leftOn w g = true) : some c ≠ leftVal w g := by
    intro e
    apply hn.2.2
    apply mem_union_left
    simp [a,e]
  have r (a : rightOn w g = true) : some c ≠ rightVal w g := by
    intro e
    apply hn.2.2
    apply mem_union_right
    simp [a,e]
  refine ⟨hn.1, hn.2.1, ?_, ?_, ?_, ?_⟩
  · intro h
    have a := (one w _).mpr h
    simpa [leftVal,a] using l (by simp [leftOn,a])
  · intro h
    have a := (one w _).mpr h
    simpa [rightVal,a] using r (by simp [rightOn,a])
  · intro h o
    have a := (two w hw _).mpr h
    have b : mark w (g+2) ≠ 1 := fun b => by
      have := pair w hw (g+1) b
      omega
    have d := l (by
      rcases o with t|t
      · simp [leftOn,a,(two w hw _).mpr t]
      · simp [leftOn,a,(one w _).mpr t])
    simpa [leftVal,b] using d
  · intro h o
    have a := (two w hw _).mpr h
    have d := r (by
      rcases o with t|t
      · simp [rightOn,a,(two w hw _).mpr t]
      · simp [rightOn,a,(one w _).mpr t])
    simpa [rightVal,a] using d
-- An old square wholly to one side is impossible. In a crossing
-- square the inserted letter lies at one of 2, 4, or 6 offsets.
set_option maxHeartbeats 1200000 in
private lemma safe_gap (w : Word) (hw : SquareFree w) (g : ℕ) (hg : g ≤ w.length)
    (c : Fin 4) (hc : c ∈ good w g) (i l : ℕ) (hl : 1 ≤ l) (hu : l < 4)
    (hi : i+2*l ≤ w.length+1)
    (sq : ∀ j, i ≤ j → j < i+l → (w.take g ++ c :: w.drop g)[j]? =
      (w.take g ++ c :: w.drop g)[j+l]?) : False := by
  by_cases after : g < i
  · apply (sf_iff w).mp hw (i-1) l hl (by omega)
    intro j lo up
    have h := sq (j+1) (by omega) (by omega)
    rw [ins_get _ _ _ hg, ins_get _ _ _ hg, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel,
      show j+1+l-1 = j+l by omega] at h
    exact h
  by_cases prior : i+2*l ≤ g
  · apply (sf_iff w).mp hw i l hl (by omega)
    intro j lo up
    have h := sq j lo up
    rw [ins_get _ _ _ hg, ins_get _ _ _ hg, if_pos (by omega), if_pos (by omega)] at h
    exact h
  let u := w.take g ++ c :: w.drop g
  have pre (j d : ℕ) (hj : j < g) (e : j+5 = g+d) : u[j]? = col w (g+d) := by
    unfold u
    rw [ins_get _ _ _ hg, if_pos hj, col, if_neg (by omega), show g+d-5 = j by omega]
  have post (j d : ℕ) (hj : g < j) (e : j+4 = g+d) : u[j]? = col w (g+d) := by
    unfold u
    rw [ins_get _ _ _ hg, if_neg (by omega), if_neg (by omega), col, if_neg (by omega),
      show g+d-5 = j-1 by omega]
  have mid (j : ℕ) (hj : j = g) : u[j]? = some c := by
    unfold u
    rw [ins_get _ _ _ hg, if_neg (by omega), if_pos hj]
  change ∀ j, i ≤ j → j < i+l → u[j]? = u[j+l]? at sq
  obtain ⟨left,right,l₂,r₂,l₃,r₃⟩ := exclusions w hw g c hc
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt after)
  have ti : t < 2*l := by omega
  interval_cases l
  · interval_cases t
    · have e0 := sq (i+0) (by omega) (by omega)
      rw [mid _ (by omega), post _ 5 (by omega) (by omega)] at e0
      exact right e0
    · have e0 := sq (i+0) (by omega) (by omega)
      rw [pre _ 4 (by omega) (by omega), mid _ (by omega)] at e0
      exact left e0.symm
  · interval_cases t
    · have e0 := sq (i+0) (by omega) (by omega)
      rw [mid _ (by omega), post _ 6 (by omega) (by omega)] at e0
      have e1 := sq (i+1) (by omega) (by omega)
      rw [post _ 5 (by omega) (by omega), post _ 7 (by omega) (by omega)] at e1
      exact r₂ (by exact ⟨by omega,by omega,e1⟩) e0
    · have e0 := sq (i+0) (by omega) (by omega)
      rw [pre _ 4 (by omega) (by omega), post _ 5 (by omega) (by omega)] at e0
      exact adjacent w hw (g+4) (by omega) (by omega) e0
    · have e1 := sq (i+1) (by omega) (by omega)
      rw [pre _ 4 (by omega) (by omega), post _ 5 (by omega) (by omega)] at e1
      exact adjacent w hw (g+4) (by omega) (by omega) e1
    · have e0 := sq (i+0) (by omega) (by omega)
      rw [pre _ 2 (by omega) (by omega), pre _ 4 (by omega) (by omega)] at e0
      have e1 := sq (i+1) (by omega) (by omega)
      rw [pre _ 3 (by omega) (by omega), mid _ (by omega)] at e1
      exact l₂ ⟨by omega,by omega,e0⟩ e1.symm
  · interval_cases t
    · have e0 := sq (i+0) (by omega) (by omega)
      rw [mid _ (by omega), post _ 7 (by omega) (by omega)] at e0
      have e1 := sq (i+1) (by omega) (by omega)
      rw [post _ 5 (by omega) (by omega), post _ 8 (by omega) (by omega)] at e1
      have e2 := sq (i+2) (by omega) (by omega)
      rw [post _ 6 (by omega) (by omega), post _ 9 (by omega) (by omega)] at e2
      exact r₃ ⟨by omega,by omega,e1⟩ (.inl ⟨by omega,by omega,e2⟩) e0
    · have e0 := sq (i+0) (by omega) (by omega)
      rw [pre _ 4 (by omega) (by omega), post _ 6 (by omega) (by omega)] at e0
      have e1 := sq (i+1) (by omega) (by omega)
      rw [mid _ (by omega), post _ 7 (by omega) (by omega)] at e1
      have e2 := sq (i+2) (by omega) (by omega)
      rw [post _ 5 (by omega) (by omega), post _ 8 (by omega) (by omega)] at e2
      exact r₃ ⟨by omega,by omega,e2⟩ (.inr ⟨by omega,by omega,e0⟩) e1
    · have e0 := sq (i+0) (by omega) (by omega)
      rw [pre _ 3 (by omega) (by omega), post _ 5 (by omega) (by omega)] at e0
      have e1 := sq (i+1) (by omega) (by omega)
      rw [pre _ 4 (by omega) (by omega), post _ 6 (by omega) (by omega)] at e1
      have avoidPair (z : col w (g+3) = col w (g+5)) (y : col w (g+4) = col w (g+6)) : False := by
        apply forbid w hw (g+3) 2 (by decide)
        intro j hj
        interval_cases j
        · exact ⟨by omega,by omega,z⟩
        · exact ⟨by omega,by omega,y⟩
      exact avoidPair e0 e1
    · have e1 := sq (i+1) (by omega) (by omega)
      rw [pre _ 3 (by omega) (by omega), post _ 5 (by omega) (by omega)] at e1
      have e2 := sq (i+2) (by omega) (by omega)
      rw [pre _ 4 (by omega) (by omega), post _ 6 (by omega) (by omega)] at e2
      have avoidPair (z : col w (g+3) = col w (g+5)) (y : col w (g+4) = col w (g+6)) : False := by
        apply forbid w hw (g+3) 2 (by decide)
        intro j hj
        interval_cases j
        · exact ⟨by omega,by omega,z⟩
        · exact ⟨by omega,by omega,y⟩
      exact avoidPair e1 e2
    · have e0 := sq (i+0) (by omega) (by omega)
      rw [pre _ 1 (by omega) (by omega), pre _ 4 (by omega) (by omega)] at e0
      have e1 := sq (i+1) (by omega) (by omega)
      rw [pre _ 2 (by omega) (by omega), mid _ (by omega)] at e1
      have e2 := sq (i+2) (by omega) (by omega)
      rw [pre _ 3 (by omega) (by omega), post _ 5 (by omega) (by omega)] at e2
      exact l₃ ⟨by omega,by omega,e0⟩ (.inr ⟨by omega,by omega,e2⟩) e1.symm
    · have e0 := sq (i+0) (by omega) (by omega)
      rw [pre _ 0 (by omega) (by omega), pre _ 3 (by omega) (by omega)] at e0
      have e1 := sq (i+1) (by omega) (by omega)
      rw [pre _ 1 (by omega) (by omega), pre _ 4 (by omega) (by omega)] at e1
      have e2 := sq (i+2) (by omega) (by omega)
      rw [pre _ 2 (by omega) (by omega), mid _ (by omega)] at e2
      exact l₃ ⟨by omega,by omega,e1⟩ (.inl ⟨by omega,by omega,e0⟩) e2.symm
end EightGaps

open Finset EightGaps

theorem OMA.solution :
    OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro w a hw _ len _
  let row (t : ℕ) := (good w (a+t)).image (fun c => (a+t,c))
  let S := (range 8).biUnion row
  have size (t : ℕ) : (row t).card = (good w (a+t)).card :=
    card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  have tot : S.card = ∑ t ∈ range 8, (good w (a+t)).card := by
    unfold S
    rw [card_biUnion]
    · exact sum_congr rfl (fun t _ => size t)
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro p hi hj
    rcases mem_image.mp hi with ⟨x,_,rfl⟩
    rcases mem_image.mp hj with ⟨y,_,e⟩
    exact ne (Nat.add_left_cancel (Prod.mk.inj e.symm).1)
  refine ⟨S,?_,?_⟩
  · have h := sum_le_sum (s := range 8) (fun t _ => enough w hw (a+t))
    rw [sum_add_distrib, ← tot, sum_const, card_range, smul_eq_mul] at h
    have := window w hw a
    omega
  · intro r hr
    obtain ⟨t,ht,hr⟩ := mem_biUnion.mp hr
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hr
    have := mem_range.mp ht
    exact ⟨Nat.le_add_right _ _,by dsimp; omega,safe_gap w hw (a+t) (by omega) c hc⟩
