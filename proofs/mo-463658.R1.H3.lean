import OMAReductions.R_mo_463658_R1
import Mathlib

namespace MO463658H3
open OMA.S_mo_463658 OMA.R_mo_463658_R1

-- ============================================================
-- Section A: Symmetry Reduction (arm → armTrue)
-- ============================================================

private def armTrue {w r : ℕ} (a : CellColouring w r) : Prop :=
  ∃ x y : ℕ, accessible a true (x, r + 1) (y, 2 * r + 1)

private def armFalse {w r : ℕ} (a : CellColouring w r) : Prop :=
  ∃ x y : ℕ, accessible a false (x, r) (y, 0)

private def flipCol {w r : ℕ} (a : CellColouring w r) : CellColouring w r :=
  fun x y => !(a x ⟨2 * r + 1 - y.1, by omega⟩)

private lemma flipCol_involutive {w r : ℕ} (a : CellColouring w r) :
    flipCol (flipCol a) = a := by
  funext x y
  simp only [flipCol, Bool.not_not]
  congr 1
  ext
  simp
  omega

private lemma colour_flipCol {w r : ℕ} (a : CellColouring w r) {p : Vertex}
    (h1 : 1 ≤ p.1) (h2 : p.1 ≤ w) (h3 : p.2 < 2 * r + 2) :
    colour (flipCol a) p.1 (2 * r + 1 - p.2) = !(colour a p.1 p.2) := by
  have hx : 0 < p.1 ∧ p.1 ≤ w := ⟨by omega, h2⟩
  have hy1 : 2 * r + 1 - p.2 < 2 * r + 2 := by omega
  have hy2 : p.2 < 2 * r + 2 := h3
  unfold colour
  rw [dif_pos hx, dif_pos hy1, dif_pos hx, dif_pos hy2]
  simp only [flipCol]
  congr 1
  apply congrArg (a ⟨p.1 - 1, _⟩)
  ext
  simp
  omega

private lemma adjacent_reflect (r : ℕ) {p q : Vertex} (hp : p.2 < 2 * r + 2) (hq : q.2 < 2 * r + 2) :
    adjacent p q → adjacent (p.1, 2 * r + 1 - p.2) (q.1, 2 * r + 1 - q.2) := by
  rintro (h | h | h | h) <;>
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩ <;> simp only [adjacent]
  · left; ext <;> omega
  · right; right; right; ext <;> omega
  · right; right; left; ext <;> omega
  · right; left; ext <;> omega

private lemma accessible_false_to_true {w r : ℕ} {a : CellColouring w r} {x y : ℕ}
    (h : accessible a false (x, r) (y, 0)) :
    accessible (flipCol a) true (x, r + 1) (y, 2 * r + 1) := by
  rcases h with ⟨hu, hv, hpath⟩
  have ref_in : ∀ {p : Vertex},
      (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = false) →
      (1 ≤ p.1 ∧ p.1 ≤ w ∧ 2 * r + 1 - p.2 < 2 * r + 2 ∧ colour (flipCol a) p.1 (2 * r + 1 - p.2) = true) := by
    intro p ⟨h1, h2, h3, hc⟩
    refine ⟨h1, h2, by omega, ?_⟩
    rw [colour_flipCol a h1 h2 h3, hc]
    rfl
  have hwalk : ∀ {v : Vertex},
      Relation.ReflTransGen (fun p q => (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = false) ∧
        (1 ≤ q.1 ∧ q.1 ≤ w ∧ q.2 < 2 * r + 2 ∧ colour a q.1 q.2 = false) ∧ adjacent p q) (x, r) v →
      Relation.ReflTransGen (fun p q => (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour (flipCol a) p.1 p.2 = true) ∧
        (1 ≤ q.1 ∧ q.1 ≤ w ∧ q.2 < 2 * r + 2 ∧ colour (flipCol a) q.1 q.2 = true) ∧ adjacent p q)
        (x, 2 * r + 1 - r) (v.1, 2 * r + 1 - v.2) := by
    intro v hv
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨hp, hq, hadj⟩
      apply Relation.ReflTransGen.tail ih
      exact ⟨ref_in hp, ref_in hq, adjacent_reflect r hp.2.2.1 hq.2.2.1 hadj⟩
  have hu' := ref_in hu
  have hv' := ref_in hv
  have hr1 : 2 * r + 1 - r = r + 1 := by omega
  have h01 : 2 * r + 1 - 0 = 2 * r + 1 := by omega
  rw [hr1] at hu'
  rw [h01] at hv'
  refine ⟨hu', hv', ?_⟩
  have hw := hwalk hpath
  rw [hr1, h01] at hw
  exact hw

private lemma accessible_true_to_false {w r : ℕ} {a : CellColouring w r} {x y : ℕ}
    (h : accessible (flipCol a) true (x, r + 1) (y, 2 * r + 1)) :
    accessible a false (x, r) (y, 0) := by
  rcases h with ⟨hu, hv, hpath⟩
  have ref_in : ∀ {p : Vertex},
      (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour (flipCol a) p.1 p.2 = true) →
      (1 ≤ p.1 ∧ p.1 ≤ w ∧ 2 * r + 1 - p.2 < 2 * r + 2 ∧ colour a p.1 (2 * r + 1 - p.2) = false) := by
    intro p ⟨h1, h2, h3, hc⟩
    refine ⟨h1, h2, by omega, ?_⟩
    have hcf := colour_flipCol (flipCol a) h1 h2 h3
    rw [flipCol_involutive, hc] at hcf
    simpa using hcf.symm
  have hwalk : ∀ {v : Vertex},
      Relation.ReflTransGen (fun p q => (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour (flipCol a) p.1 p.2 = true) ∧
        (1 ≤ q.1 ∧ q.1 ≤ w ∧ q.2 < 2 * r + 2 ∧ colour (flipCol a) q.1 q.2 = true) ∧ adjacent p q) (x, r + 1) v →
      Relation.ReflTransGen (fun p q => (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = false) ∧
        (1 ≤ q.1 ∧ q.1 ≤ w ∧ q.2 < 2 * r + 2 ∧ colour a q.1 q.2 = false) ∧ adjacent p q)
        (x, 2 * r + 1 - (r + 1)) (v.1, 2 * r + 1 - v.2) := by
    intro v hv
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨hp, hq, hadj⟩
      apply Relation.ReflTransGen.tail ih
      exact ⟨ref_in hp, ref_in hq, adjacent_reflect r hp.2.2.1 hq.2.2.1 hadj⟩
  have hu' := ref_in hu
  have hv' := ref_in hv
  have hr1 : 2 * r + 1 - (r + 1) = r := by omega
  have h01 : 2 * r + 1 - (2 * r + 1) = 0 := by omega
  rw [hr1] at hu'
  rw [h01] at hv'
  refine ⟨hu', hv', ?_⟩
  have hw := hwalk hpath
  rw [hr1, h01] at hw
  exact hw

private lemma armFalse_iff_armTrue_flipCol {w r : ℕ} (a : CellColouring w r) :
    armFalse a ↔ armTrue (flipCol a) := by
  constructor
  · rintro ⟨x, y, h⟩; exact ⟨x, y, accessible_false_to_true h⟩
  · rintro ⟨x, y, h⟩; exact ⟨x, y, accessible_true_to_false h⟩

private lemma count_arm_le_two_armTrue (w r : ℕ) :
    countEvent (@arm w r) ≤ 2 * countEvent (@armTrue w r) := by
  classical
  have hfalse : countEvent (@armFalse w r) = countEvent (@armTrue w r) := by
    unfold countEvent
    refine Finset.card_bij (fun a _ => flipCol a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact (armFalse_iff_armTrue_flipCol a).mp ha
    · intro a1 _ a2 _ h
      have h' := congrArg flipCol h
      simpa [flipCol_involutive] using h'
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨flipCol b, ?_, flipCol_involutive b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (armFalse_iff_armTrue_flipCol (flipCol b)).mpr (by simpa [flipCol_involutive] using hb)
  have hunion : countEvent (@arm w r) ≤ countEvent (@armTrue w r) + countEvent (@armFalse w r) := by
    unfold countEvent
    calc (Finset.univ.filter (@arm w r)).card
        ≤ ((Finset.univ.filter (@armTrue w r)) ∪ (Finset.univ.filter (@armFalse w r))).card := by
          apply Finset.card_le_card
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
          rcases ha with ⟨x, y, h | h⟩
          · left; exact ⟨x, y, h⟩
          · right; exact ⟨x, y, h⟩
      _ ≤ (Finset.univ.filter (@armTrue w r)).card + (Finset.univ.filter (@armFalse w r)).card :=
          Finset.card_union_le _ _
  omega

-- ============================================================
-- Section B: Lex-Min Shortest Arm Path
-- ============================================================

private def validV (w r : ℕ) (p : Vertex) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2

private def openV {w r : ℕ} (a : CellColouring w r) (p : Vertex) : Prop :=
  validV w r p ∧ colour a p.1 p.2 = true

private def isAdjList : List Vertex → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => adjacent u v ∧ isAdjList (v :: rest)

private lemma head?_append_left {α : Type*} {l1 : List α} (l2 : List α) (h : l1 ≠ []) :
    (l1 ++ l2).head? = l1.head? := by
  cases l1 with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

private lemma getLast?_append_right {α : Type*} (l1 : List α) {l2 : List α} (h : l2 ≠ []) :
    (l1 ++ l2).getLast? = l2.getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast h]
  rfl

private lemma getLast_append_right {α : Type*} (l1 : List α) {l2 : List α} (h : l2 ≠ []) :
    (l1 ++ l2).getLast (by simp [h]) = l2.getLast h := by
  cases l2 with
  | nil => exact absurd rfl h
  | cons y ys => simp

private lemma isAdjList_append_sing {l : List Vertex} {q : Vertex}
    (hne : l ≠ []) (hl : isAdjList l) (hadj : adjacent (l.getLast hne) q) :
    isAdjList (l ++ [q]) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hadj
      exact ⟨hadj, trivial⟩
    | cons b bs =>
      simp only [List.cons_append, isAdjList]
      refine ⟨hl.1, ih (List.cons_ne_nil b bs) hl.2 ?_⟩
      simpa using hadj

private lemma isAdjList_append {l1 l2 : List Vertex} (h1 : l1 ≠ []) (h2 : l2 ≠ [])
    (ha1 : isAdjList l1) (ha2 : isAdjList l2)
    (hadj : adjacent (l1.getLast h1) (l2.head h2)) :
    isAdjList (l1 ++ l2) := by
  induction l1 with
  | nil => exact absurd rfl h1
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil => exact absurd rfl h2
      | cons c cs =>
        simp only [List.getLast_singleton, List.head_cons] at hadj
        exact ⟨hadj, ha2⟩
    | cons b bs =>
      simp only [List.cons_append, isAdjList]
      exact ⟨ha1.1, ih (List.cons_ne_nil b bs) ha1.2 (by simpa using hadj)⟩

private lemma isAdjList_iff_getElem (l : List Vertex) :
    isAdjList l ↔ ∀ i (hi : i + 1 < l.length), adjacent l[i] l[i + 1] := by
  induction l with
  | nil => simp [isAdjList]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isAdjList]
    | cons b bs =>
      simp only [isAdjList, ih]
      constructor
      · rintro ⟨hab, hrest⟩ i hi
        cases i with
        | zero => exact hab
        | succ k => exact hrest k (by simpa using hi)
      · intro h
        refine ⟨h 0 (by simp), ?_⟩
        intro k hk
        exact h (k + 1) (by simpa using hk)

private lemma isAdjList_subseg {l : List Vertex} (hl : isAdjList l) (a m : ℕ) :
    isAdjList ((l.drop a).take m) := by
  rw [isAdjList_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  have hi1 : a + i + 1 < l.length := by omega
  have h1 : ((l.drop a).take m)[i]'(by simp; omega) = l[a + i]'(by omega) := by simp
  have h2 : ((l.drop a).take m)[i + 1]'(by simp; omega) = l[a + i + 1]'(by omega) := by
    simp [Nat.add_assoc]
  rw [h1, h2]
  exact hl (a + i) hi1

private lemma isAdjList_drop {l : List Vertex} (hl : isAdjList l) (a : ℕ) :
    isAdjList (l.drop a) := by
  have h := isAdjList_subseg hl a l.length
  rwa [List.take_of_length_le (by simp)] at h

private lemma isAdjList_take {l : List Vertex} (hl : isAdjList l) (m : ℕ) :
    isAdjList (l.take m) := by
  have h := isAdjList_subseg hl 0 m
  simpa using h

private def isArmPath {w r : ℕ} (a : CellColouring w r) (γ : List Vertex) : Prop :=
  γ ≠ [] ∧ (∀ p ∈ γ, openV a p) ∧ isAdjList γ ∧
  (∀ p ∈ γ.head?, p.2 = r + 1) ∧ (∀ p ∈ γ.getLast?, p.2 = 2 * r + 1)

private lemma exists_isArmPath {w r : ℕ} {a : CellColouring w r} (h : armTrue a) :
    ∃ γ, isArmPath a γ := by
  rcases h with ⟨x, y, hacc⟩
  unfold accessible at hacc
  rcases hacc with ⟨hu, _, hpath⟩
  let inside := fun p : Vertex => 1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = true
  have hinside_open : ∀ {p : Vertex}, inside p → openV a p := fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩
  have hwalk : ∀ {v : Vertex},
      Relation.ReflTransGen (fun p q => inside p ∧ inside q ∧ adjacent p q) (x, r + 1) v →
      ∃ γ : List Vertex, γ ≠ [] ∧ (∀ p ∈ γ, openV a p) ∧ isAdjList γ ∧
        γ.head? = some (x, r + 1) ∧ γ.getLast? = some v := by
    intro v hrt
    induction hrt with
    | refl =>
      refine ⟨[(x, r + 1)], by simp, ?_, trivial, rfl, rfl⟩
      intro p hp
      simp only [List.mem_singleton] at hp
      rw [hp]; exact hinside_open hu
    | @tail b c _ hbc ih =>
      rcases ih with ⟨γ, hne, hopen, hadj, hhead, hlast⟩
      refine ⟨γ ++ [c], by simp, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hopen p hp
        · simp only [List.mem_singleton] at hp
          rw [hp]; exact hinside_open hbc.2.1
      · apply isAdjList_append_sing hne hadj
        have hb : γ.getLast hne = b := by
          rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne]
          exact hlast
        rw [hb]; exact hbc.2.2
      · cases γ with
        | nil => exact absurd rfl hne
        | cons u us => simpa using hhead
      · simp
  rcases hwalk hpath with ⟨γ, hne, hopen, hadj, hhead, hlast⟩
  refine ⟨γ, hne, hopen, hadj, ?_, ?_⟩
  · intro p hp; rw [hhead] at hp; cases hp; rfl
  · intro p hp; rw [hlast] at hp; cases hp; rfl

private def vLtN (u v : Vertex) : Prop :=
  u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)

private def listLtN : List Vertex → List Vertex → Prop
  | [], _ => False
  | _, [] => False
  | u :: us, v :: vs => (u = v ∧ listLtN us vs) ∨ vLtN u v

private lemma listLtN_append_right {u v suf1 suf2 : List Vertex}
    (h : listLtN u v) :
    listLtN (u ++ suf1) (v ++ suf2) := by
  induction u generalizing v with
  | nil => cases h
  | cons a as ih =>
    cases v with
    | nil => cases h
    | cons b bs =>
      rcases h with ⟨hab, hlt⟩ | hlt
      · left; exact ⟨hab, ih hlt⟩
      · right; exact hlt

private lemma listLtN_append_left {p u v : List Vertex} (h : listLtN u v) :
    listLtN (p ++ u) (p ++ v) := by
  induction p with
  | nil => exact h
  | cons a as ih => left; exact ⟨rfl, ih⟩

private def vKey (r : ℕ) (p : Vertex) : ℕ :=
  p.1 * (2 * r + 2) + p.2

private def listKey (w r : ℕ) (γ : List Vertex) : ℕ :=
  γ.foldl (fun acc p => acc * ((w + 1) * (2 * r + 2)) + vKey r p) 0

private lemma listKey_fold_mono {w r : ℕ} :
    ∀ {l1 l2 : List Vertex} {acc1 acc2 : ℕ},
      l1.length = l2.length →
      (∀ p ∈ l1, validV w r p) →
      acc1 < acc2 →
      l1.foldl (fun acc p => acc * ((w + 1) * (2 * r + 2)) + vKey r p) acc1 <
      l2.foldl (fun acc p => acc * ((w + 1) * (2 * r + 2)) + vKey r p) acc2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 acc1 acc2 hl _ hacc
    cases l2 <;> simp_all
  | cons p1 rest1 ih =>
    intro l2 acc1 acc2 hl hv hacc
    cases l2 with
    | nil => simp at hl
    | cons p2 rest2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.foldl_cons]
      apply ih hl (fun q hq => hv q (List.mem_cons_of_mem _ hq))
      have hp1 := hv p1 List.mem_cons_self
      have hk1 : vKey r p1 < (w + 1) * (2 * r + 2) := by
        rcases hp1 with ⟨_, hpw, hpr⟩
        unfold vKey
        nlinarith
      nlinarith

private lemma listKey_strictMono_aux {w r : ℕ} :
    ∀ (l1 l2 : List Vertex) (acc : ℕ),
      l1.length = l2.length →
      (∀ p ∈ l1, validV w r p) →
      (∀ p ∈ l2, validV w r p) →
      listLtN l1 l2 →
      l1.foldl (fun a p => a * ((w + 1) * (2 * r + 2)) + vKey r p) acc <
      l2.foldl (fun a p => a * ((w + 1) * (2 * r + 2)) + vKey r p) acc := by
  intro l1
  induction l1 with
  | nil => intro l2 _ _ _ _ hlt; cases hlt
  | cons p1 rest1 ih =>
    intro l2 acc hl hv1 hv2 hlt
    cases l2 with
    | nil => cases hlt
    | cons p2 rest2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.foldl_cons]
      rcases hlt with ⟨heq, hrest⟩ | hltv
      · subst heq
        exact ih rest2 _ hl (fun q hq => hv1 q (List.mem_cons_of_mem _ hq))
          (fun q hq => hv2 q (List.mem_cons_of_mem _ hq)) hrest
      · apply listKey_fold_mono hl (fun q hq => hv1 q (List.mem_cons_of_mem _ hq))
        have hp1 := hv1 p1 List.mem_cons_self
        have hp2 := hv2 p2 List.mem_cons_self
        have hvlt : vKey r p1 < vKey r p2 := by
          rcases hp1 with ⟨_, _, h1y⟩
          rcases hp2 with ⟨_, _, h2y⟩
          unfold vKey
          rcases hltv with h1x | ⟨hx, h12y⟩
          · nlinarith
          · rw [hx]; omega
        omega

private lemma listKey_strictMono {w r : ℕ} {l1 l2 : List Vertex}
    (hl : l1.length = l2.length) (hv1 : ∀ p ∈ l1, validV w r p)
    (hv2 : ∀ p ∈ l2, validV w r p) (hlt : listLtN l1 l2) :
    listKey w r l1 < listKey w r l2 :=
  listKey_strictMono_aux l1 l2 0 hl hv1 hv2 hlt

private lemma adjacent_y_diff {u v : Vertex} (h : adjacent u v) :
    v.2 ≤ u.2 + 1 ∧ u.2 ≤ v.2 + 1 := by
  rcases h with h | h | h | h <;> rcases Prod.ext_iff.mp h with ⟨_, h2⟩ <;> omega

private lemma isAdjList_y_bound : ∀ {γ : List Vertex},
    isAdjList γ →
    ∀ hne : γ ≠ [], (γ.getLast hne).2 ≤ (γ.head hne).2 + (γ.length - 1) := by
  intro γ
  induction γ with
  | nil => intro _ h; exact absurd rfl h
  | cons a rest ih =>
    intro hadj hne
    cases rest with
    | nil => simp
    | cons b bs =>
      have hsub := ih hadj.2 (List.cons_ne_nil b bs)
      have hy := adjacent_y_diff hadj.1
      simp only [List.getLast_cons (List.cons_ne_nil b bs), List.head_cons, List.length_cons] at hsub ⊢
      omega

private lemma exists_lexMin_armPath {w r : ℕ} {a : CellColouring w r} (h : armTrue a) :
    ∃ γ : List Vertex, isArmPath a γ ∧
      (∀ γ', isArmPath a γ' → γ.length ≤ γ'.length) ∧
      (∀ γ', isArmPath a γ' → γ'.length = γ.length → ¬ listLtN γ' γ) := by
  classical
  have hex : ∃ n, ∃ γ, isArmPath a γ ∧ γ.length = n := by
    rcases exists_isArmPath h with ⟨γ, hγ⟩
    exact ⟨γ.length, γ, hγ, rfl⟩
  let minLen := Nat.find hex
  have hminLen : ∃ γ, isArmPath a γ ∧ γ.length = minLen := Nat.find_spec hex
  have hexKey : ∃ k, ∃ γ, isArmPath a γ ∧ γ.length = minLen ∧ listKey w r γ = k := by
    rcases hminLen with ⟨γ, hγ, hl⟩
    exact ⟨listKey w r γ, γ, hγ, hl, rfl⟩
  let minKey := Nat.find hexKey
  rcases Nat.find_spec hexKey with ⟨γ, hγ, hlen, hkey⟩
  refine ⟨γ, hγ, ?_, ?_⟩
  · intro γ' hγ'
    rw [hlen]
    exact Nat.find_min' hex ⟨γ', hγ', rfl⟩
  · intro γ' hγ' hlen' hlt
    have hltKey : listKey w r γ' < listKey w r γ :=
      listKey_strictMono hlen' (fun p hp => (hγ'.2.1 p hp).1) (fun p hp => (hγ.2.1 p hp).1) hlt
    have hkmin : minKey ≤ listKey w r γ' :=
      Nat.find_min' hexKey ⟨γ', hγ', hlen'.trans hlen, rfl⟩
    omega

private def l1DistN (u v : Vertex) : ℕ :=
  (if u.1 ≥ v.1 then u.1 - v.1 else v.1 - u.1) +
  (if u.2 ≥ v.2 then u.2 - v.2 else v.2 - u.2)

private lemma l1DistN_le_one_eq_or_adj {u v : Vertex} (h : l1DistN u v ≤ 1) :
    u = v ∨ adjacent u v := by
  unfold l1DistN at h
  by_cases h0 : u = v
  · left; exact h0
  · right
    simp only [adjacent]
    by_cases h1 : u.1 ≥ v.1 <;> by_cases h2 : u.2 ≥ v.2 <;> simp only [h1, h2, ↓reduceIte] at h
    · have : (u.1 = v.1 + 1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 = v.2 + 1) := by
        by_contra hcon
        have : u = v := by ext <;> omega
        exact h0 this
      rcases this with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · right; right; left; ext <;> omega
      · right; right; right; ext <;> omega
    · have : u.1 = v.1 ∧ v.2 = u.2 + 1 := by omega
      right; left; ext <;> omega
    · have : v.1 = u.1 + 1 ∧ u.2 = v.2 := by omega
      left; ext <;> omega
    · have : (v.1 = u.1 + 1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ v.2 = u.2 + 1) := by omega
      rcases this with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left; ext <;> omega
      · right; left; ext <;> omega

private lemma min_armPath_len_ge {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ) : r + 1 ≤ γ.length := by
  rcases hγ with ⟨hne, _, hadj, hhead, hlast⟩
  have h1 : (γ.head hne).2 = r + 1 := hhead _ (by simp [List.head?_eq_some_head hne])
  have h2 : (γ.getLast hne).2 = 2 * r + 1 := hlast _ (by simp [List.getLast?_eq_some_getLast hne])
  have hb := isAdjList_y_bound hadj hne
  have hpos : 1 ≤ γ.length := List.length_pos_of_ne_nil hne
  omega

private lemma isArmPath_splice_dup {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ) {i j : ℕ} (hi : i < j) (hj : j < γ.length)
    (heq : γ[i] = γ[j]) :
    ∃ γ', isArmPath a γ' ∧ γ'.length < γ.length := by
  let pre := γ.take (i + 1)
  let suf := γ.drop (j + 1)
  let γ' := pre ++ suf
  have hpre_len : pre.length = i + 1 := by simp [pre]; omega
  have hpre_ne : pre ≠ [] := by rw [← List.length_pos_iff_ne_nil, hpre_len]; omega
  have hpre_last : pre.getLast hpre_ne = γ[i] := by
    rw [List.getLast_eq_getElem]
    simp only [pre, hpre_len, Nat.add_sub_cancel, List.getElem_take]
  have hpre_head : pre.head? = γ.head? := by
    cases γ with
    | nil => exact absurd rfl hγ.1
    | cons x xs => simp [pre]
  refine ⟨γ', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [γ', hpre_ne]
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hγ.2.1 p (List.mem_of_mem_take hp)
    · exact hγ.2.1 p (List.mem_of_mem_drop hp)
  · dsimp only [γ']
    cases hsuf : suf with
    | nil =>
      simp only [List.append_nil]
      exact isAdjList_take hγ.2.2.1 (i + 1)
    | cons y ys =>
      have hsuf_ne : suf ≠ [] := by rw [hsuf]; simp
      have hsuf_adj : isAdjList suf := isAdjList_drop hγ.2.2.1 (j + 1)
      have hpre_adj : isAdjList pre := isAdjList_take hγ.2.2.1 (i + 1)
      have hj1 : j + 1 < γ.length := by
        have := congrArg List.length hsuf
        simp only [suf, List.length_drop, List.length_cons] at this
        omega
      have hsuf_head : suf.head hsuf_ne = γ[j + 1] := by
        rw [List.head_eq_getElem_zero]
        simp [suf]
      have hadj_j : adjacent γ[j] γ[j + 1] :=
        (isAdjList_iff_getElem γ).mp hγ.2.2.1 j hj1
      rw [← hsuf]
      apply isAdjList_append hpre_ne hsuf_ne hpre_adj hsuf_adj
      rw [hpre_last, heq, hsuf_head]
      exact hadj_j
  · dsimp only [γ']
    rw [head?_append_left suf hpre_ne, hpre_head]
    exact hγ.2.2.2.1
  · dsimp only [γ']
    cases hsuf : suf with
    | nil =>
      have hjend : j = γ.length - 1 := by
        have := congrArg List.length hsuf
        simp only [suf, List.length_drop, List.length_nil] at this
        omega
      have hlast_eq : γ.getLast hγ.1 = γ[i] := by
        rw [List.getLast_eq_getElem]
        calc γ[γ.length - 1] = γ[j] := by congr 1; exact hjend.symm
          _ = γ[i] := heq.symm
      have hlast_p : pre.getLast hpre_ne = γ.getLast hγ.1 := by rw [hpre_last, hlast_eq]
      simp only [List.append_nil, List.getLast?_eq_some_getLast hpre_ne, hlast_p]
      intro p hp; cases hp
      exact hγ.2.2.2.2 _ (by simp [List.getLast?_eq_some_getLast hγ.1])
    | cons y ys =>
      have hsuf_ne : suf ≠ [] := by rw [hsuf]; simp
      have hlast_eq : (pre ++ y :: ys).getLast? = suf.getLast? := by
        rw [← hsuf]; exact getLast?_append_right pre hsuf_ne
      have hsuf_last : suf.getLast? = γ.getLast? := by
        have hne_γ : γ ≠ [] := hγ.1
        rw [List.getLast?_eq_some_getLast hsuf_ne, List.getLast?_eq_some_getLast hne_γ]
        congr 1
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        have hj1 : j + 1 < γ.length := by
          have := congrArg List.length hsuf
          simp only [suf, List.length_drop, List.length_cons] at this
          omega
        simp only [suf, List.getElem_drop, List.length_drop]
        congr 1; omega
      rw [hlast_eq, hsuf_last]
      exact hγ.2.2.2.2
  · simp only [γ', pre, suf, List.length_append, List.length_take, List.length_drop]
    omega

private lemma isArmPath_splice_adj {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ) {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < γ.length)
    (hadj : adjacent (γ[i]'(by omega)) (γ[j]'hj)) :
    ∃ γ', isArmPath a γ' ∧ γ'.length < γ.length := by
  let pre := γ.take (i + 1)
  let suf := γ.drop j
  let γ' := pre ++ suf
  have hpre_len : pre.length = i + 1 := by simp [pre]; omega
  have hpre_ne : pre ≠ [] := by rw [← List.length_pos_iff_ne_nil, hpre_len]; omega
  have hsuf_ne : suf ≠ [] := by rw [← List.length_pos_iff_ne_nil]; simp [suf]; omega
  have hpre_last : pre.getLast hpre_ne = γ[i]'(by omega) := by
    rw [List.getLast_eq_getElem]
    simp only [pre, hpre_len, Nat.add_sub_cancel, List.getElem_take]
  have hsuf_head : suf.head hsuf_ne = γ[j] := by
    rw [List.head_eq_getElem_zero]
    simp [suf]
  refine ⟨γ', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [γ', hpre_ne]
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hγ.2.1 p (List.mem_of_mem_take hp)
    · exact hγ.2.1 p (List.mem_of_mem_drop hp)
  · apply isAdjList_append hpre_ne hsuf_ne (isAdjList_take hγ.2.2.1 (i + 1)) (isAdjList_drop hγ.2.2.1 j)
    rw [hpre_last, hsuf_head]
    exact hadj
  · have hpre_head : pre.head? = γ.head? := by
      cases γ with
      | nil => exact absurd rfl hγ.1
      | cons _ _ => simp [pre]
    dsimp only [γ']
    rw [head?_append_left suf hpre_ne, hpre_head]
    exact hγ.2.2.2.1
  · have hlast_eq : γ'.getLast? = suf.getLast? := getLast?_append_right pre hsuf_ne
    have hsuf_last : suf.getLast? = γ.getLast? := by
      rw [List.getLast?_eq_some_getLast hsuf_ne, List.getLast?_eq_some_getLast hγ.1]
      congr 1
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
      simp only [suf, List.getElem_drop, List.length_drop]
      congr 1; omega
    rw [hlast_eq, hsuf_last]
    exact hγ.2.2.2.2
  · simp only [γ', pre, suf, List.length_append, List.length_take, List.length_drop]
    omega

private lemma min_armPath_chordless {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ) (hmin : ∀ γ', isArmPath a γ' → γ.length ≤ γ'.length) :
    ∀ (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < γ.length), 2 ≤ l1DistN (γ[i]'(by omega)) (γ[j]'hj) := by
  intro i j hij hj
  by_contra hlt
  have hle : l1DistN (γ[i]'(by omega)) (γ[j]'hj) ≤ 1 := by omega
  rcases l1DistN_le_one_eq_or_adj hle with heq | hadj
  · rcases isArmPath_splice_dup hγ (by omega) hj heq with ⟨γ', hγ', hlen'⟩
    have := hmin γ' hγ'; omega
  · rcases isArmPath_splice_adj hγ hij hj hadj with ⟨γ', hγ', hlen'⟩
    have := hmin γ' hγ'; omega

private lemma min_armPath_nodup {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ) (hmin : ∀ γ', isArmPath a γ' → γ.length ≤ γ'.length) :
    γ.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  by_contra hne
  have hij : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  rcases hij with hlt | hlt
  · rcases isArmPath_splice_dup hγ hlt j.2 (by simpa using heq) with ⟨γ', hγ', hlen'⟩
    have := hmin γ' hγ'; omega
  · rcases isArmPath_splice_dup hγ hlt i.2 (by simpa using heq.symm) with ⟨γ', hγ', hlen'⟩
    have := hmin γ' hγ'; omega

private lemma min_armPath_len_le {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ) (hnodup : γ.Nodup) : γ.length ≤ w * (2 * r + 2) := by
  let f : Fin γ.length → Fin w × Fin (2 * r + 2) := fun i =>
    have hv := (hγ.2.1 _ (List.getElem_mem i.2)).1
    (⟨γ[i.1].1 - 1, by rcases hv with ⟨h1, h2, _⟩; omega⟩, ⟨γ[i.1].2, hv.2.2⟩)
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : γ[i.1].1 - 1 = γ[j.1].1 - 1 := congrArg (fun p => p.1.1) hij
    have h2 : γ[i.1].2 = γ[j.1].2 := congrArg (fun p => p.2.1) hij
    have hvi := (hγ.2.1 _ (List.getElem_mem i.2)).1
    have hvj := (hγ.2.1 _ (List.getElem_mem j.2)).1
    have heq : γ[i.1] = γ[j.1] := by
      rcases hvi with ⟨hi1, _, _⟩
      rcases hvj with ⟨hj1, _, _⟩
      ext <;> omega
    exact (List.nodup_iff_injective_getElem.mp hnodup) heq
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_prod] using hcard

private lemma min_detour_blocked {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ)
    (hminLen : ∀ γ', isArmPath a γ' → γ.length ≤ γ'.length)
    (hminKey : ∀ γ', isArmPath a γ' → γ'.length = γ.length → ¬ listLtN γ' γ)
    {ai bi : ℕ} (hab : ai < bi) (hbi : bi < γ.length)
    {δ : List Vertex} (hd_len : 2 ≤ δ.length)
    (hd_head : δ.head? = some γ[ai])
    (hd_last : δ.getLast? = some γ[bi])
    (hd_adj : isAdjList δ)
    (hd_val : ∀ u ∈ δ, validV w r u)
    (hd_better : δ.length < bi - ai + 1 ∨
      (δ.length = bi - ai + 1 ∧ listLtN δ ((γ.drop ai).take (bi - ai + 1)))) :
    ¬ (∀ u ∈ δ.tail.dropLast, colour a u.1 u.2 = true) := by
  intro hall
  have hall_δ : ∀ u ∈ δ, openV a u := by
    intro u hu
    refine ⟨hd_val u hu, ?_⟩
    have hne : δ ≠ [] := by intro h; rw [h] at hd_len; simp at hd_len
    have hfirst : δ[0]'(by omega) = γ[ai] := by
      have := hd_head
      rw [List.head?_eq_some_head hne, Option.some_inj, List.head_eq_getElem_zero] at this
      exact this
    have hlast : δ[δ.length - 1]'(by omega) = γ[bi] := by
      have := hd_last
      rw [List.getLast?_eq_some_getLast hne, Option.some_inj, List.getLast_eq_getElem] at this
      exact this
    rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0; rw [hfirst]; exact (hγ.2.1 _ (List.getElem_mem _)).2
    · by_cases hkend : k = δ.length - 1
      · subst hkend; rw [hlast]; exact (hγ.2.1 _ (List.getElem_mem _)).2
      · apply hall
        have hkpos : 1 ≤ k := by omega
        have hklt : k - 1 < δ.tail.dropLast.length := by
          simp only [List.length_dropLast, List.length_tail]
          omega
        have hmem := List.getElem_mem hklt
        have heq : (δ.tail.dropLast)[k - 1] = δ[k] := by
          rw [List.getElem_dropLast, List.getElem_tail]
          congr 1; omega
        rwa [← heq]
  let pre := γ.take ai
  let suf := γ.drop (bi + 1)
  let γ' := pre ++ δ ++ suf
  have hd_ne : δ ≠ [] := by intro h; rw [h] at hd_len; simp at hd_len
  have hpre_len : pre.length = ai := by simp [pre]; omega
  have hsuf_len : suf.length = γ.length - (bi + 1) := by simp [suf]
  have hd_head_val : δ.head hd_ne = γ[ai] := by
    rw [← Option.some_inj, ← List.head?_eq_some_head hd_ne]
    exact hd_head
  have hd_last_val : δ.getLast hd_ne = γ[bi] := by
    rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hd_ne]
    exact hd_last
  have hmid_adj : isAdjList (pre ++ δ) := by
    cases hpre : pre with
    | nil => simp [hd_adj]
    | cons x xs =>
      have hpre_ne : pre ≠ [] := by rw [hpre]; simp
      have haipos : 0 < ai := by
        have := congrArg List.length hpre
        rw [hpre_len] at this
        simp at this
        omega
      have hpre_last : pre.getLast hpre_ne = γ[ai - 1] := by
        rw [List.getLast_eq_getElem]
        simp only [pre, hpre_len, List.getElem_take]
      rw [← hpre]
      apply isAdjList_append hpre_ne hd_ne (isAdjList_take hγ.2.2.1 ai) hd_adj
      rw [hpre_last, hd_head_val]
      have := (isAdjList_iff_getElem γ).mp hγ.2.2.1 (ai - 1) (by omega)
      simpa [Nat.sub_add_cancel haipos] using this
  have hfull_adj : isAdjList γ' := by
    dsimp only [γ']
    cases hsuf : suf with
    | nil => simp [hmid_adj]
    | cons y ys =>
      have hsuf_ne : suf ≠ [] := by rw [hsuf]; simp
      have hmid_ne : pre ++ δ ≠ [] := by simp [hd_ne]
      have hmid_last : (pre ++ δ).getLast hmid_ne = δ.getLast hd_ne :=
        getLast_append_right pre hd_ne
      have hbi1 : bi + 1 < γ.length := by
        have := congrArg List.length hsuf
        simp only [suf, List.length_drop, List.length_cons] at this
        omega
      have hsuf_head : suf.head hsuf_ne = γ[bi + 1] := by
        rw [List.head_eq_getElem_zero]
        simp [suf]
      rw [← hsuf]
      apply isAdjList_append hmid_ne hsuf_ne hmid_adj (isAdjList_drop hγ.2.2.1 (bi + 1))
      rw [hmid_last, hd_last_val, hsuf_head]
      exact (isAdjList_iff_getElem γ).mp hγ.2.2.1 bi hbi1
  have harm' : isArmPath a γ' := by
    refine ⟨by simp [γ', hd_ne], ?_, hfull_adj, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact hγ.2.1 p (List.mem_of_mem_take hp)
        · exact hall_δ p hp
      · exact hγ.2.1 p (List.mem_of_mem_drop hp)
    · dsimp only [γ']
      rw [head?_append_left suf (by simp [hd_ne])]
      by_cases hai0 : ai = 0
      · subst hai0
        have hpre_nil : pre = [] := by simp [pre]
        rw [hpre_nil, List.nil_append, hd_head]
        have hhead0 : γ.head? = some γ[0] := by
          rw [List.head?_eq_some_head hγ.1, List.head_eq_getElem_zero]
        rw [← hhead0]
        exact hγ.2.2.2.1
      · have hpre_ne : pre ≠ [] := by rw [← List.length_pos_iff_ne_nil, hpre_len]; omega
        rw [head?_append_left δ hpre_ne]
        have hpre_head : pre.head? = γ.head? := by
          cases γ with
          | nil => exact absurd rfl hγ.1
          | cons g gs =>
            have htake : (g :: gs).take ai = g :: gs.take (ai - 1) := by
              obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hai0
              simp
            simp [pre, htake]
        rw [hpre_head]
        exact hγ.2.2.2.1
    · dsimp only [γ']
      cases hsuf : suf with
      | nil =>
        have hbiend : bi = γ.length - 1 := by
          have := congrArg List.length hsuf
          simp only [suf, List.length_drop, List.length_nil] at this
          omega
        have hmid_last : (pre ++ δ).getLast? = δ.getLast? := getLast?_append_right pre hd_ne
        simp only [List.append_nil, hmid_last, hd_last]
        have hlast_eq : γ.getLast? = some γ[bi] := by
          rw [List.getLast?_eq_some_getLast hγ.1, List.getLast_eq_getElem]
          congr 2; exact hbiend.symm
        rw [← hlast_eq]
        exact hγ.2.2.2.2
      | cons y ys =>
        have hsuf_ne : suf ≠ [] := by rw [hsuf]; simp
        have hlast_γ' : (pre ++ δ ++ y :: ys).getLast? = suf.getLast? := by
          rw [← hsuf]; exact getLast?_append_right (pre ++ δ) hsuf_ne
        have hsuf_last : suf.getLast? = γ.getLast? := by
          rw [List.getLast?_eq_some_getLast hsuf_ne, List.getLast?_eq_some_getLast hγ.1]
          congr 1; rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          have hbi1 : bi + 1 < γ.length := by
            have := congrArg List.length hsuf
            simp only [suf, List.length_drop, List.length_cons] at this
            omega
          simp only [suf, List.getElem_drop, List.length_drop]
          congr 1; omega
        rw [hlast_γ', hsuf_last]
        exact hγ.2.2.2.2
  have hlen_γ' : γ'.length = ai + δ.length + (γ.length - (bi + 1)) := by
    simp only [γ', List.length_append, hpre_len, hsuf_len]
  rcases hd_better with hshorter | ⟨heqlen, hlex⟩
  · have hlt : γ'.length < γ.length := by omega
    have := hminLen γ' harm'
    omega
  · have heqγ : γ'.length = γ.length := by omega
    have hsplit_γ : γ = pre ++ (γ.drop ai).take (bi - ai + 1) ++ suf := by
      have h1 : γ.take ai ++ γ.drop ai = γ := List.take_append_drop ai γ
      have h2 : (γ.drop ai).take (bi - ai + 1) ++ (γ.drop ai).drop (bi - ai + 1) = γ.drop ai :=
        List.take_append_drop _ _
      rw [List.drop_drop, show ai + (bi - ai + 1) = bi + 1 by omega] at h2
      rw [List.append_assoc, h2, h1]
    have hlt : listLtN γ' γ := by
      conv_rhs => rw [hsplit_γ]
      change listLtN (pre ++ δ ++ suf) (pre ++ (γ.drop ai).take (bi - ai + 1) ++ suf)
      rw [List.append_assoc pre δ suf, List.append_assoc pre ((γ.drop ai).take (bi - ai + 1)) suf]
      exact listLtN_append_left (listLtN_append_right hlex)
    exact hminKey γ' harm' heqγ hlt


private inductive Dir
  | E | W | N | S
  deriving DecidableEq

private def Dir.toNat : Dir → ℕ
  | .E => 0
  | .W => 1
  | .N => 2
  | .S => 3

private def Dir.flip : Dir → Dir
  | .E => .E
  | .W => .W
  | .N => .S
  | .S => .N

private def Dir.all : List Dir := [.E, .W, .N, .S]

private def stepZ (p : ℤ × ℤ) : Dir → ℤ × ℤ
  | .E => (p.1 + 1, p.2)
  | .W => (p.1 - 1, p.2)
  | .N => (p.1, p.2 + 1)
  | .S => (p.1, p.2 - 1)

private def walkZ (p : ℤ × ℤ) : List Dir → List (ℤ × ℤ)
  | [] => [p]
  | d :: ds => p :: walkZ (stepZ p d) ds

private def l1DistZ (u v : ℤ × ℤ) : ℕ :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs

private def noChordFrom (p : ℤ × ℤ) : List (ℤ × ℤ) → Bool
  | [] => true
  | q :: rest => decide (l1DistZ p q ≥ 2) && noChordFrom p rest

private def isChordlessPts : List (ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => noChordFrom p rest && isChordlessPts (q :: rest)

private def isChordless (ds : List Dir) : Bool :=
  isChordlessPts (walkZ (0, 0) ds)

private def zLt (u v : ℤ × ℤ) : Bool :=
  decide (u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2))

private def lexLtZ : List (ℤ × ℤ) → List (ℤ × ℤ) → Bool
  | [], _ => false
  | _, [] => false
  | u :: us, v :: vs => if u == v then lexLtZ us vs else zLt u v

private def dirCode (ds : List Dir) : ℕ :=
  ds.foldl (fun acc d => acc * 4 + d.toNat) 0

private def inBBox (pts : List (ℤ × ℤ)) (u : ℤ × ℤ) : Bool :=
  pts.any (fun p => decide (p.1 ≤ u.1)) &&
  pts.any (fun p => decide (u.1 ≤ p.1)) &&
  pts.any (fun p => decide (p.2 ≤ u.2)) &&
  pts.any (fun p => decide (u.2 ≤ p.2))

private def chainAdjZ : List (ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => decide (l1DistZ u v = 1) && chainAdjZ (v :: rest)

private structure PatCode where
  shift : ℕ
  modMask : ℕ
  patCode : ℕ
  blkLen : ℕ
  forbids : List (ℕ × ℕ × ℕ)
  deriving DecidableEq

private structure Pat where
  steps : List Dir
  ep : ℕ
  blk : List (ℤ × ℤ)
  detour : List (ℤ × ℤ)
  forbids : List (ℕ × List Dir)
  pc : PatCode
  deriving DecidableEq


private def patList : List Pat := [
  ⟨[.E, .N], 10, [(0, 1)], [(0, 0), (0, 1), (1, 1)], [], ⟨1, 16, 2, 1, []⟩⟩,
  ⟨[.E, .S], 10, [(0, -1)], [(0, 0), (0, -1), (1, -1)], [], ⟨1, 16, 3, 1, []⟩⟩,
  ⟨[.N, .W], 10, [(-1, 0)], [(0, 0), (-1, 0), (-1, 1)], [(6, [.E, .N, .N, .W])], ⟨1, 16, 9, 1, [(1, 256, 41)]⟩⟩,
  ⟨[.S, .W], 10, [(-1, 0)], [(0, 0), (-1, 0), (-1, -1)], [(6, [.E, .S, .S, .W])], ⟨1, 16, 13, 1, [(1, 256, 61)]⟩⟩,
  ⟨[.W, .N, .N, .E], 6, [(0, 1)], [(0, 0), (0, 1), (0, 2)], [(0, [.S, .W, .W, .N, .N, .E]), (2, [.W, .N, .N, .E, .E, .E, .S, .S]), (2, [.W, .N, .N, .E, .E, .S]), (2, [.W, .N, .N, .E, .N, .E, .E, .S])], ⟨256, 256, 104, 1, [(256, 4096, 3432), (1, 65536, 26639), (16, 4096, 1667), (1, 65536, 26755)]⟩⟩,
  ⟨[.W, .S, .S, .E], 6, [(0, -1)], [(0, 0), (0, -1), (0, -2)], [(0, [.N, .W, .W, .S, .S, .E]), (2, [.W, .S, .S, .E, .E, .E, .N, .N]), (2, [.W, .S, .S, .E, .E, .N]), (2, [.W, .S, .S, .E, .S, .E, .E, .N])], ⟨256, 256, 124, 1, [(256, 4096, 2428), (1, 65536, 31754), (16, 4096, 1986), (1, 65536, 31938)]⟩⟩,
  ⟨[.E, .E, .N, .N], 5, [(0, 1), (0, 2), (1, 2)], [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)], [(0, [.S, .E, .E, .N, .N]), (1, [.E, .E, .N, .N, .E, .N, .N, .W, .W]), (1, [.E, .E, .N, .N, .N, .N, .W, .W]), (1, [.E, .E, .N, .N, .N, .N, .W, .W, .S]), (1, [.E, .E, .N, .N, .N, .W]), (1, [.E, .E, .N, .N, .N, .W, .W]), (1, [.E, .E, .N, .N, .W]), (1, [.E, .E, .N, .N, .W, .N, .N, .W, .W]), (1, [.E, .E, .N, .N, .W, .N, .W]), (1, [.E, .E, .N, .N, .W, .W])], ⟨1024, 256, 10, 3, [(1024, 1024, 778), (1, 262144, 10405), (4, 65536, 2725), (1, 262144, 10903), (64, 4096, 169), (16, 16384, 677), (256, 1024, 41), (1, 262144, 10661), (16, 16384, 665), (64, 4096, 165)]⟩⟩,
  ⟨[.E, .E, .S, .S], 5, [(0, -2), (0, -1), (1, -2)], [(0, 0), (0, -1), (0, -2), (1, -2), (2, -2)], [(0, [.N, .E, .E, .S, .S]), (1, [.E, .E, .S, .S, .E, .S, .S, .W, .W]), (1, [.E, .E, .S, .S, .S, .S, .W, .W]), (1, [.E, .E, .S, .S, .S, .S, .W, .W, .N]), (1, [.E, .E, .S, .S, .S, .W]), (1, [.E, .E, .S, .S, .S, .W, .W]), (1, [.E, .E, .S, .S, .W]), (1, [.E, .E, .S, .S, .W, .S, .S, .W, .W]), (1, [.E, .E, .S, .S, .W, .S, .W]), (1, [.E, .E, .S, .S, .W, .W])], ⟨1024, 256, 15, 3, [(1024, 1024, 527), (1, 262144, 15605), (4, 65536, 4085), (1, 262144, 16342), (64, 4096, 253), (16, 16384, 1013), (256, 1024, 61), (1, 262144, 15861), (16, 16384, 989), (64, 4096, 245)]⟩⟩,
  ⟨[.N, .N, .W, .W], 6, [(-2, 0), (-2, 1), (-1, 0)], [(0, 0), (-1, 0), (-2, 0), (-2, 1), (-2, 2)], [(0, [.E, .E, .N, .N, .W, .W]), (0, [.E, .N, .N, .N, .W, .W]), (0, [.N, .E, .N, .N, .W, .W]), (1, [.E, .N, .N, .W, .W]), (2, [.N, .N, .W, .W, .S, .S]), (2, [.N, .N, .W, .W, .S, .S, .S, .E]), (2, [.N, .N, .W, .W, .S, .W, .S, .S]), (2, [.N, .N, .W, .W, .S, .W, .W, .S]), (2, [.N, .N, .W, .W, .W, .S, .S, .E]), (2, [.N, .N, .W, .W, .W, .S, .S, .S]), (2, [.N, .N, .W, .W, .W, .W, .S, .S])], ⟨256, 256, 165, 3, [(256, 4096, 165), (256, 4096, 677), (256, 4096, 2213), (256, 1024, 165), (16, 4096, 2655), (1, 65536, 42492), (1, 65536, 42463), (1, 65536, 42455), (1, 65536, 42364), (1, 65536, 42367), (1, 65536, 42335)]⟩⟩,
  ⟨[.S, .S, .W, .W], 6, [(-2, -1), (-2, 0), (-1, 0)], [(0, 0), (-1, 0), (-2, 0), (-2, -1), (-2, -2)], [(0, [.E, .E, .S, .S, .W, .W]), (0, [.E, .S, .S, .S, .W, .W]), (0, [.S, .E, .S, .S, .W, .W]), (1, [.E, .S, .S, .W, .W]), (2, [.S, .S, .W, .W, .N, .N]), (2, [.S, .S, .W, .W, .N, .N, .N, .E]), (2, [.S, .S, .W, .W, .N, .W, .N, .N]), (2, [.S, .S, .W, .W, .N, .W, .W, .N]), (2, [.S, .S, .W, .W, .W, .N, .N, .E]), (2, [.S, .S, .W, .W, .W, .N, .N, .N]), (2, [.S, .S, .W, .W, .W, .W, .N, .N])], ⟨256, 256, 245, 3, [(256, 4096, 245), (256, 4096, 1013), (256, 4096, 3317), (256, 1024, 245), (16, 4096, 3930), (1, 65536, 62888), (1, 65536, 62874), (1, 65536, 62870), (1, 65536, 62824), (1, 65536, 62826), (1, 65536, 62810)]⟩⟩,
  ⟨[.E, .E, .N, .N, .W], 5, [(0, 1), (0, 2)], [(0, 0), (0, 1), (0, 2), (1, 2)], [(0, [.E, .E, .N, .N, .W, .N, .N, .W, .W]), (0, [.E, .E, .N, .N, .W, .N, .N, .W, .W, .S]), (0, [.E, .E, .N, .N, .W, .N, .W]), (0, [.E, .E, .N, .N, .W, .W])], ⟨1024, 1024, 41, 2, [(4, 262144, 10661), (1, 1048576, 42647), (64, 16384, 665), (256, 4096, 165)]⟩⟩,
  ⟨[.E, .E, .S, .S, .W], 5, [(0, -2), (0, -1)], [(0, 0), (0, -1), (0, -2), (1, -2)], [(0, [.E, .E, .S, .S, .W, .S, .S, .W, .W]), (0, [.E, .E, .S, .S, .W, .S, .S, .W, .W, .N]), (0, [.E, .E, .S, .S, .W, .S, .W]), (0, [.E, .E, .S, .S, .W, .W])], ⟨1024, 1024, 61, 2, [(4, 262144, 15861), (1, 1048576, 63446), (64, 16384, 989), (256, 4096, 245)]⟩⟩,
  ⟨[.E, .N, .N, .W, .W], 7, [(-1, 0), (-1, 1)], [(0, 0), (-1, 0), (-1, 1), (-1, 2)], [(0, [.E, .N, .E, .N, .N, .W, .W]), (1, [.E, .E, .N, .N, .W, .W]), (2, [.E, .N, .N, .W, .W, .S, .W, .S]), (2, [.E, .N, .N, .W, .W, .S, .W, .W]), (2, [.E, .N, .N, .W, .W, .W, .S, .S])], ⟨64, 1024, 165, 2, [(64, 16384, 2213), (64, 4096, 165), (1, 65536, 10615), (1, 65536, 10613), (1, 65536, 10591)]⟩⟩,
  ⟨[.E, .S, .S, .W, .W], 7, [(-1, -1), (-1, 0)], [(0, 0), (-1, 0), (-1, -1), (-1, -2)], [(0, [.E, .S, .E, .S, .S, .W, .W]), (1, [.E, .E, .S, .S, .W, .W]), (2, [.E, .S, .S, .W, .W, .N, .W, .N]), (2, [.E, .S, .S, .W, .W, .N, .W, .W]), (2, [.E, .S, .S, .W, .W, .W, .N, .N])], ⟨64, 1024, 245, 2, [(64, 16384, 3317), (64, 4096, 245), (1, 65536, 15718), (1, 65536, 15717), (1, 65536, 15706)]⟩⟩,
  ⟨[.N, .E, .E, .S, .S], 6, [(0, -1), (1, -1)], [(0, 0), (0, -1), (1, -1), (2, -1)], [(0, [.N, .N, .E, .E, .S, .S]), (1, [.N, .E, .E, .S, .S, .E, .S, .S, .W]), (1, [.N, .E, .E, .S, .S, .S, .S, .W, .W]), (1, [.N, .E, .E, .S, .S, .S, .W]), (1, [.N, .E, .E, .S, .S, .S, .W, .W]), (1, [.N, .E, .E, .S, .S, .W]), (1, [.N, .E, .E, .S, .S, .W, .S, .S, .W]), (1, [.N, .E, .E, .S, .S, .W, .S, .W])], ⟨256, 1024, 527, 2, [(256, 4096, 2575), (1, 262144, 134973), (1, 262144, 135157), (16, 16384, 8445), (4, 65536, 33781), (64, 4096, 2109), (1, 262144, 135037), (4, 65536, 33757)]⟩⟩,
  ⟨[.S, .E, .E, .N, .N], 6, [(0, 1), (1, 1)], [(0, 0), (0, 1), (1, 1), (2, 1)], [(0, [.S, .S, .E, .E, .N, .N]), (1, [.S, .E, .E, .N, .N, .E, .N, .N, .W]), (1, [.S, .E, .E, .N, .N, .N, .N, .W, .W]), (1, [.S, .E, .E, .N, .N, .N, .W]), (1, [.S, .E, .E, .N, .N, .N, .W, .W]), (1, [.S, .E, .E, .N, .N, .W]), (1, [.S, .E, .E, .N, .N, .W, .N, .N, .W]), (1, [.S, .E, .E, .N, .N, .W, .N, .W])], ⟨256, 1024, 778, 2, [(256, 4096, 3850), (1, 262144, 199209), (1, 262144, 199333), (16, 16384, 12457), (4, 65536, 49829), (64, 4096, 3113), (1, 262144, 199273), (4, 65536, 49817)]⟩⟩,
  ⟨[.W, .N, .N, .N, .E], 7, [(0, 1), (0, 2)], [(0, 0), (0, 1), (0, 2), (0, 3)], [(0, [.S, .W, .W, .N, .N, .N, .E]), (2, [.W, .N, .N, .N, .E, .E, .E, .S]), (2, [.W, .N, .N, .N, .E, .E, .S]), (2, [.W, .N, .N, .N, .E, .E, .S, .S]), (2, [.W, .N, .N, .N, .E, .N, .E, .E])], ⟨64, 1024, 424, 2, [(64, 16384, 13736), (1, 65536, 27139), (4, 16384, 6787), (1, 65536, 27151), (1, 65536, 27168)]⟩⟩,
  ⟨[.W, .S, .S, .S, .E], 7, [(0, -2), (0, -1)], [(0, 0), (0, -1), (0, -2), (0, -3)], [(0, [.N, .W, .W, .S, .S, .S, .E]), (2, [.W, .S, .S, .S, .E, .E, .E, .N]), (2, [.W, .S, .S, .S, .E, .E, .N]), (2, [.W, .S, .S, .S, .E, .E, .N, .N]), (2, [.W, .S, .S, .S, .E, .S, .E, .E])], ⟨64, 1024, 508, 2, [(64, 16384, 9724), (1, 65536, 32514), (4, 16384, 8130), (1, 65536, 32522), (1, 65536, 32560)]⟩⟩,
  ⟨[.E, .E, .N, .N, .W, .W], 8, [(0, 1)], [(0, 0), (0, 1), (0, 2)], [], ⟨16, 4096, 165, 1, []⟩⟩,
  ⟨[.E, .E, .S, .S, .W, .W], 8, [(0, -1)], [(0, 0), (0, -1), (0, -2)], [], ⟨16, 4096, 245, 1, []⟩⟩,
  ⟨[.N, .N, .E, .E, .S, .S], 6, [(1, 0)], [(0, 0), (1, 0), (2, 0)], [(0, [.N, .N, .E, .E, .S, .S, .E, .S, .S, .W]), (0, [.N, .N, .E, .E, .S, .S, .S, .S, .W, .W]), (0, [.N, .N, .E, .E, .S, .S, .S, .W])], ⟨256, 4096, 2575, 1, [(1, 1048576, 659261), (1, 1048576, 659445), (16, 65536, 41213)]⟩⟩,
  ⟨[.S, .S, .E, .E, .N, .N], 6, [(1, 0)], [(0, 0), (1, 0), (2, 0)], [(0, [.S, .S, .E, .E, .N, .N, .E, .N, .N, .W]), (0, [.S, .S, .E, .E, .N, .N, .N, .N, .W, .W]), (0, [.S, .S, .E, .E, .N, .N, .N, .W])], ⟨256, 4096, 3850, 1, [(1, 1048576, 985641), (1, 1048576, 985765), (16, 65536, 61609)]⟩⟩,
  ⟨[.N, .N, .W, .W, .S, .S], 8, [(-1, 0)], [(0, 0), (-1, 0), (-2, 0)], [(0, [.E, .N, .N, .N, .W, .W, .S, .S]), (2, [.N, .N, .W, .W, .S, .S, .S, .E])], ⟨16, 4096, 2655, 1, [(16, 65536, 10847), (1, 65536, 42492)]⟩⟩,
  ⟨[.S, .S, .W, .W, .N, .N], 8, [(-1, 0)], [(0, 0), (-1, 0), (-2, 0)], [(0, [.E, .S, .S, .S, .W, .W, .N, .N]), (2, [.S, .S, .W, .W, .N, .N, .N, .E])], ⟨16, 4096, 3930, 1, [(16, 65536, 16218), (1, 65536, 62888)]⟩⟩,
  ⟨[.W, .W, .N, .N, .E, .E], 8, [(0, 1)], [(0, 0), (0, 1), (0, 2)], [(0, [.S, .W, .W, .W, .N, .N, .E, .E]), (2, [.W, .W, .N, .N, .E, .E, .E, .E]), (2, [.W, .W, .N, .N, .E, .E, .E, .S]), (2, [.W, .W, .N, .N, .E, .E, .N, .E])], ⟨16, 4096, 1440, 1, [(16, 65536, 54688), (1, 65536, 23040), (1, 65536, 23043), (1, 65536, 23048)]⟩⟩,
  ⟨[.W, .W, .S, .S, .E, .E], 8, [(0, -1)], [(0, 0), (0, -1), (0, -2)], [(0, [.N, .W, .W, .W, .S, .S, .E, .E]), (2, [.W, .W, .S, .S, .E, .E, .E, .E]), (2, [.W, .W, .S, .S, .E, .E, .E, .N]), (2, [.W, .W, .S, .S, .E, .E, .S, .E])], ⟨16, 4096, 1520, 1, [(16, 65536, 38384), (1, 65536, 24320), (1, 65536, 24322), (1, 65536, 24332)]⟩⟩,
  ⟨[.E, .E, .N, .N, .N, .W, .W], 7, [(0, 1), (0, 2)], [(0, 0), (0, 1), (0, 2), (0, 3)], [], ⟨64, 16384, 677, 2, []⟩⟩,
  ⟨[.E, .E, .S, .S, .S, .W, .W], 7, [(0, -2), (0, -1)], [(0, 0), (0, -1), (0, -2), (0, -3)], [], ⟨64, 16384, 1013, 2, []⟩⟩,
  ⟨[.E, .E, .E, .N, .N, .W, .W, .W], 9, [(0, 1)], [(0, 0), (0, 1), (0, 2)], [], ⟨4, 65536, 661, 1, []⟩⟩,
  ⟨[.E, .E, .E, .S, .S, .W, .W, .W], 9, [(0, -1)], [(0, 0), (0, -1), (0, -2)], [], ⟨4, 65536, 981, 1, []⟩⟩
]


private def vTable (i : ℕ) : ℕ := 0xcbc00000000000000002fe0000000000000000000000000000000000000011538200000000000000e08000000000000000000000000000000e1b44000000000000000000000054e0000020c00000000000000454003106520000000000000000000000001838000005040000000000000189318c3d9490256a85d83b9e42e564712814a415ce31ce2949915a24f3245ed7e1025d685d41153504c5d5a39e2c49ecf2aa14ce7d4b72a12947e9cf37846abe0dd934586d9c8620682a751511d54bc550c5ab2362a84ff1e573ca85a5aa33e685e3bb832a84dcfeaeb544d9d593104a068153a6752ae0d499a0646a64e141551a4c8a4a25474cbce198952aa9c633108e4d9ce0c77778be14a2b63869115b1892fe2517f1a141903c621a042ecbdcf1b12b4940b69d43fa9ed5faf84611ed94b10418cbd2f30f52aa5597b447f4bf9853173f499d55b9e2fe941fa2d254ee799491173c3ed4998b2643511e3835a4a84c125060ede1bc1c25f0d95d519254285d511f568862d51b782a43c1411c38f71ec7ab44680d9d7f3786ce649ac95133885c602177fe5451910c222a086d31365e7f4cbac3754badd5367646be0c53104a07f55fa956cec1cf9c776803117f0c652aa549f0c46527958810238270d282826cec291d2a165ea554aaa747885d0bb406f02b0e09bb5a6a8d519bc62e7e94aa1b376b4d282f83f4a8cd039e4f67e950a5e546a8d2839e2187e98ba1d5d6a850bb786ce6f1fd24f1fa660d895a42e7ce3baeb646c5cb13405364c8521111ae85c8f16235a818fa9327f479188367316bad091fd460e0d0b9d219a4dd8829537a4315919743a920cc131386940fac7b688bf8e1a8d6463d63db444a11eda01d48eed2cd647242ed9d94aa3474cbd18197474e0e390ff546de14aa308f664997aa152a545593aa60ea81282d33f6be0c547b37ac1d2240f5d6a85b3b4073c31984a5037675151b783846ed7c3eb5f8705063aa7f4941d51e5330a54863e842e876394775d6d9dbc2f85d6bf91ab785f09113da5073c2b15924462085d2f367528e0cd6a508f6a8d851c4646cbd1d1515fc4455094e8f6d9d1d1f38ee6c4b723c6cf1c94a2176ced2d1e2178dad2c4310c528a8591aa36f0d9d7c1526f04c9a22fe474badd52174888f07e8a75d64c52223c6f0ae1b3a5e4a11ee39212204808c91983f49f50126754e784fd2444a09a989c723fa4790da446463ed53a955f485e0ab4b3c8c42079c1478c5d2e2eb680cbc9da9b3c893d0ba50540afdf5a7d5447d5fd20c57e4c91d23a6810557d1d54a0ca63ba17218ac86221d5648194d88b5a45b52223c4a07f51e4724f6a08a4b445fca55c1a508f69d1c194a1ff1808021748869997ac36ce64905a6b6cebe0c51ac58685d7c2eb6ce7ce3bafe22293cddc7b42ee0da59fd52a85e3db23546cbd50afa382a6d97a9552a940febaa4a06811d4774a09a921b833405fc34aa042eb89a5a174044451e244478cbd509fa75494150aa3546bf85e2676ced017f2bf6ce941cf15462ec5d339a64a0d2db3a1749eafdb3a354a07d63d9d45422dd518ac53e2f23db678f66494f8bc4a09423d9515651c975b675f51ed1e23a8eed9db38da754fe8d01416cee79880ac40d1ecea3095a46ec993785f09423da50754fe90bad2474de23bb445fc85d69a502a2be0c52fe178a8cd01c36cebad2826b6ce5f0d02fa5d6d9d55b674791c935b671889111e2507e8be9c1a7b3faffd501fd6a51ed64b4b52a85ca51f543f1c8fd2a1404a8cbf86965effd362a35f0d11281c2754609a5abf42ebf85e1d4200d757f0bc540b0d282173aabe90ba6b57ed9db3c7b5429415030a54087d1d2504a0ea96c2fe34099d2847b4a0e795c2a262e978ff23a4791c95fa505d6d9dbc2f83eafe98bbaa43e81975b675fc528fab6e82ac6575b676a4705bc294376b05063785f07e98bb405fc430782b429286d5931754099d0fa504a11ed4d2eb6a5115692b64a11edc923c3aaac86241588a85ce0a174d6d9da02fe3e71dd4aab25fca6d61a3a5827f91d36742ea855fb67546bf85e340546a68be3445fc4450ba508f6941bc36737694151b8343e8c18ba6b6ce941d51f38ee681c1baa3fabf888a4414ea4d97b7852a8f2392502dad9e22c7242e75197b4b52b1dd592eb3403f92223c696c41a58ff42e5b9c1ab43facbd26b835467f63da5e5f07e9b3ac973ca5550b2f546a55bc2f83f481a3da176ceca58bbeb4365517123a42ea85a5b402187ce3ba506f0be150be84a0c64c5aa17d6a8e0aabf42e9411d23a5d6d9d2e1f7490de17c1bb7d0941d520252ac5cf0a1f5fc445882a3382badb3a444788f2392fc646be0fd32f5f4a89bc2f86b31155121740c5fd7c1fa4a0ac9cf2a0688bf9949fa42e9409c2505f0629b3a67754d9dfd1514d6d9dbc2f82c4b617f2a06ce9423db238e46814a2a16f0be197a174a099db3a1f4748ea3ba485f8de17c1bb5d6941d514a3eac5d2f21f696a357f1118f6bae3dafe1891dd509112a4de14a17b53e2f17d1828f7115ffa1757ec5da02fe460c41d51c15f5055a5a178eecbd0ba95688aca3da484a0c8c9f1fa324809592174bcb617f26c5869423d9fe474ca5bc2173f4d1153b40542a855a2a36f0be0fd1fd4a0e7930a1762e5890da955828f1224725d6d9cfe8da3eafea0abaa3c8941219c314ec8d2e1d282ac1d0ba17754941d54724b86812424f564c41b39c11b4ad90b97f754cbd50a9522229dbc2f83145f1283aa688bf888a504a11ec002323408c175b670009111e4724d6d9c000003e71de3dc7b632d2c0021700000000295000a8622aa38f670d4a1c1253054001d50007d5fd000120978c4a504888e9c197b582409a02fe17800197b29706de0fe9bb8ef1155721765e9d14ab6765e000001bb0009409723a42e001a5800564000002a20007195094a696e490b9d50000000000049ab4d5181c3860e0084ef2d41ac52000376000000000000002200c0153f8020002b40944a0041240dc140552a414c460003620000204d04412c42016352002c1800b040001257f0440000000e0000318e00087e0000000002c0400a3e1af72ee62b199941440604e01545c2604ea78132658009b20740057a0ac2ca19cbd8634b4088002255cc2642809526c1a50a9352602251c8413c01602ea380b057ca515b4b29502676b1cd6e49d7febb80002e1e4228163a16b00a50e50004d3f87d8174d29c10e002a2149294c170151fa838001b53b80a4658085de7700e1a48d4060977f73e27ebda9c937a620047d000000359a1c64c004df0080d0004f70000140237b000008000000053d0063cd9de214af0000005ec004bc42e0000600000014438877a14f88004dc000000a500000000000000a0b4100032f0140003480800001400004006000000000040040000000000000000000000000000000000000000000000000000000002be001465e9817000000c9a240005e83886906200000003001508004840a409428000052090002430000840000000003000017084000000000000040001300000000000000094001b40000ecb180461ccfc20cd39b211404ce40013640a85f000000a985f09a04418c9e0000000e00000090c00aadaa6064009301462b033a0523027a8448a136b78ed9f903ae26353da4e81600bc080e41519ace90653e13e007a0ab553e0159e2230709568d23f67407c516af9df9d9918da5a903a7380e01b8360a50f8f98130253600001f155150000179ce1b2868a7678bcc0000f4d6cc62732c6506dc0d8b41ce1480bb9187213a6a42e9ac2bd11048a2c314058440861305084007e2f50b03c74866d094ada4673d8938c83102cdb8304a6ff8d9aff9610b60f38a9a7051cdcf99d80b25c98593ac1a441bb906bc662979986c25f535a2f00480881001f1f15aa4f43668dfa9726c4954fe0c41c80303080010c1f4eb18c4168f99f959818ba56921e638f2cbb980426ef8b9abf8e0d7def2bf222f529347d77cb62468275789ce243bf738ea242aac5504de293b023ef5418aad67013662ba40891e987c501511a4de1f9502f141092508c0f40eb318811a97fbba961164d628d1292040894006c46006bcb064d769c451a20f40ce2d36fcd54009f2a8803a0bc730f82016f91a012e78004be9be404004698e90ae99bb6a78ee5baa7f5c4ee4be455980a622b10e93ea8c21bd30b8e268526a558ea55ca4d0011041b8368a8c4593204062c7557b1f118c754f29367c321539c904a9e1eba21624102210da0f91180d9b97861b00ba5102a1a00682b03831404c364f8de4058ef012cc80380600acb9509d40522d40c22a4d82c5fc38c1e6539a22201b45299d2e2148000ff8000271966e8109c0000080200e40e14086f644128f7cd32df156270825371858486311111d389236242165f073478205889823e6bc8830ab0f0decf391321a1d6570f44581c580a853c63dc7b09b5ec3cc4c90371a068dfc4f27f0964e823940044083b206459a74304936028d781725f0540d17537c151bb1a24648e5a12186d2114f942d3e26c568a473e305c6306b450824d38d317120cf12fb0bc0c5609323460445b05b0500342cc16150148d882721a305c28a4a80844d48f31062e46b80f7f0258000eb0002c40000000000000000000000000000007e4c88db0d6285b2815a407c4c492b1ca90a6c41f7b0028179236328e98294803d2fc001800720001c0005c6014000030ea004000100324340b90b18a4248885b770158079da15e3a4000f527c000001ce16a1380016b148000024bd0aa184000000806c4a4b9d638164fa8027300d80008b0ea1440183b0016ec0e08307a0780000302c6649894611ac5182824980644948738807882b9f56f00582a19a0aa7680481b00566c0012e0560a68e80c14a5e488926046086348c49405c4848ab / 2 ^ (11 * i) % 2048

private def vFast (c : ℕ) : ℕ := 6 * vTable (1025 + vTable (c % 1025) + c / 1025)

private def ewK_2 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 256) % 1024) 778 && !(Nat.beq ((c / 256) % 4096) 3850) && !(Nat.beq ((c / 1) % 262144) 199209) && !(Nat.beq ((c / 1) % 262144) 199333) && !(Nat.beq ((c / 16) % 16384) 12457) && !(Nat.beq ((c / 4) % 65536) 49829) && !(Nat.beq ((c / 64) % 4096) 3113) && !(Nat.beq ((c / 1) % 262144) 199273) && !(Nat.beq ((c / 4) % 65536) 49817)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 16) % 4096) 165) (acc.1 * 1, acc.2 * 2) acc
  let acc := cond (Nat.beq ((c / 256) % 4096) 3850 && !(Nat.beq ((c / 1) % 1048576) 985641) && !(Nat.beq ((c / 1) % 1048576) 985765) && !(Nat.beq ((c / 16) % 65536) 61609)) (acc.1 * 1, acc.2 * 2) acc
  let acc := cond (Nat.beq ((c / 4) % 65536) 661) (acc.1 * 1, acc.2 * 2) acc
  acc
private def ewK_3 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 256) % 1024) 527 && !(Nat.beq ((c / 256) % 4096) 2575) && !(Nat.beq ((c / 1) % 262144) 134973) && !(Nat.beq ((c / 1) % 262144) 135157) && !(Nat.beq ((c / 16) % 16384) 8445) && !(Nat.beq ((c / 4) % 65536) 33781) && !(Nat.beq ((c / 64) % 4096) 2109) && !(Nat.beq ((c / 1) % 262144) 135037) && !(Nat.beq ((c / 4) % 65536) 33757)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 16) % 4096) 245) (acc.1 * 1, acc.2 * 2) acc
  let acc := cond (Nat.beq ((c / 256) % 4096) 2575 && !(Nat.beq ((c / 1) % 1048576) 659261) && !(Nat.beq ((c / 1) % 1048576) 659445) && !(Nat.beq ((c / 16) % 65536) 41213)) (acc.1 * 1, acc.2 * 2) acc
  let acc := cond (Nat.beq ((c / 4) % 65536) 981) (acc.1 * 1, acc.2 * 2) acc
  acc
private def ewK_6 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 16) % 4096) 1440 && !(Nat.beq ((c / 16) % 65536) 54688) && !(Nat.beq ((c / 1) % 65536) 23040) && !(Nat.beq ((c / 1) % 65536) 23043) && !(Nat.beq ((c / 1) % 65536) 23048)) (acc.1 * 1, acc.2 * 2) acc
  acc
private def ewK_7 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 16) % 4096) 1520 && !(Nat.beq ((c / 16) % 65536) 38384) && !(Nat.beq ((c / 1) % 65536) 24320) && !(Nat.beq ((c / 1) % 65536) 24322) && !(Nat.beq ((c / 1) % 65536) 24332)) (acc.1 * 1, acc.2 * 2) acc
  acc
private def ewK_9 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 256) % 256) 165 && !(Nat.beq ((c / 256) % 4096) 165) && !(Nat.beq ((c / 256) % 4096) 677) && !(Nat.beq ((c / 256) % 4096) 2213) && !(Nat.beq ((c / 256) % 1024) 165) && !(Nat.beq ((c / 16) % 4096) 2655) && !(Nat.beq ((c / 1) % 65536) 42492) && !(Nat.beq ((c / 1) % 65536) 42463) && !(Nat.beq ((c / 1) % 65536) 42455) && !(Nat.beq ((c / 1) % 65536) 42364) && !(Nat.beq ((c / 1) % 65536) 42367) && !(Nat.beq ((c / 1) % 65536) 42335)) (acc.1 * 7, acc.2 * 8) acc
  let acc := cond (Nat.beq ((c / 1024) % 1024) 41 && !(Nat.beq ((c / 4) % 262144) 10661) && !(Nat.beq ((c / 1) % 1048576) 42647) && !(Nat.beq ((c / 64) % 16384) 665) && !(Nat.beq ((c / 256) % 4096) 165)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 16) % 4096) 2655 && !(Nat.beq ((c / 16) % 65536) 10847) && !(Nat.beq ((c / 1) % 65536) 42492)) (acc.1 * 1, acc.2 * 2) acc
  acc
private def ewK_10 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 256) % 256) 104 && !(Nat.beq ((c / 256) % 4096) 3432) && !(Nat.beq ((c / 1) % 65536) 26639) && !(Nat.beq ((c / 16) % 4096) 1667) && !(Nat.beq ((c / 1) % 65536) 26755)) (acc.1 * 1, acc.2 * 2) acc
  let acc := cond (Nat.beq ((c / 1024) % 256) 10 && !(Nat.beq ((c / 1024) % 1024) 778) && !(Nat.beq ((c / 1) % 262144) 10405) && !(Nat.beq ((c / 4) % 65536) 2725) && !(Nat.beq ((c / 1) % 262144) 10903) && !(Nat.beq ((c / 64) % 4096) 169) && !(Nat.beq ((c / 16) % 16384) 677) && !(Nat.beq ((c / 256) % 1024) 41) && !(Nat.beq ((c / 1) % 262144) 10661) && !(Nat.beq ((c / 16) % 16384) 665) && !(Nat.beq ((c / 64) % 4096) 165)) (acc.1 * 7, acc.2 * 8) acc
  let acc := cond (Nat.beq ((c / 64) % 1024) 165 && !(Nat.beq ((c / 64) % 16384) 2213) && !(Nat.beq ((c / 64) % 4096) 165) && !(Nat.beq ((c / 1) % 65536) 10615) && !(Nat.beq ((c / 1) % 65536) 10613) && !(Nat.beq ((c / 1) % 65536) 10591)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 64) % 1024) 424 && !(Nat.beq ((c / 64) % 16384) 13736) && !(Nat.beq ((c / 1) % 65536) 27139) && !(Nat.beq ((c / 4) % 16384) 6787) && !(Nat.beq ((c / 1) % 65536) 27151) && !(Nat.beq ((c / 1) % 65536) 27168)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 64) % 16384) 677) (acc.1 * 3, acc.2 * 4) acc
  acc
private def ewK_13 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 256) % 256) 245 && !(Nat.beq ((c / 256) % 4096) 245) && !(Nat.beq ((c / 256) % 4096) 1013) && !(Nat.beq ((c / 256) % 4096) 3317) && !(Nat.beq ((c / 256) % 1024) 245) && !(Nat.beq ((c / 16) % 4096) 3930) && !(Nat.beq ((c / 1) % 65536) 62888) && !(Nat.beq ((c / 1) % 65536) 62874) && !(Nat.beq ((c / 1) % 65536) 62870) && !(Nat.beq ((c / 1) % 65536) 62824) && !(Nat.beq ((c / 1) % 65536) 62826) && !(Nat.beq ((c / 1) % 65536) 62810)) (acc.1 * 7, acc.2 * 8) acc
  let acc := cond (Nat.beq ((c / 1024) % 1024) 61 && !(Nat.beq ((c / 4) % 262144) 15861) && !(Nat.beq ((c / 1) % 1048576) 63446) && !(Nat.beq ((c / 64) % 16384) 989) && !(Nat.beq ((c / 256) % 4096) 245)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 16) % 4096) 3930 && !(Nat.beq ((c / 16) % 65536) 16218) && !(Nat.beq ((c / 1) % 65536) 62888)) (acc.1 * 1, acc.2 * 2) acc
  acc
private def ewK_15 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 256) % 256) 124 && !(Nat.beq ((c / 256) % 4096) 2428) && !(Nat.beq ((c / 1) % 65536) 31754) && !(Nat.beq ((c / 16) % 4096) 1986) && !(Nat.beq ((c / 1) % 65536) 31938)) (acc.1 * 1, acc.2 * 2) acc
  let acc := cond (Nat.beq ((c / 1024) % 256) 15 && !(Nat.beq ((c / 1024) % 1024) 527) && !(Nat.beq ((c / 1) % 262144) 15605) && !(Nat.beq ((c / 4) % 65536) 4085) && !(Nat.beq ((c / 1) % 262144) 16342) && !(Nat.beq ((c / 64) % 4096) 253) && !(Nat.beq ((c / 16) % 16384) 1013) && !(Nat.beq ((c / 256) % 1024) 61) && !(Nat.beq ((c / 1) % 262144) 15861) && !(Nat.beq ((c / 16) % 16384) 989) && !(Nat.beq ((c / 64) % 4096) 245)) (acc.1 * 7, acc.2 * 8) acc
  let acc := cond (Nat.beq ((c / 64) % 1024) 245 && !(Nat.beq ((c / 64) % 16384) 3317) && !(Nat.beq ((c / 64) % 4096) 245) && !(Nat.beq ((c / 1) % 65536) 15718) && !(Nat.beq ((c / 1) % 65536) 15717) && !(Nat.beq ((c / 1) % 65536) 15706)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 64) % 1024) 508 && !(Nat.beq ((c / 64) % 16384) 9724) && !(Nat.beq ((c / 1) % 65536) 32514) && !(Nat.beq ((c / 4) % 16384) 8130) && !(Nat.beq ((c / 1) % 65536) 32522) && !(Nat.beq ((c / 1) % 65536) 32560)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 64) % 16384) 1013) (acc.1 * 3, acc.2 * 4) acc
  acc

private def ewNonW (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  match (c / 1024) % 16 with
  | 2 => ewK_2 c acc
  | 3 => ewK_3 c acc
  | 6 => ewK_6 c acc
  | 7 => ewK_7 c acc
  | 9 => ewK_9 c acc
  | 10 => ewK_10 c acc
  | 13 => ewK_13 c acc
  | 15 => ewK_15 c acc
  | _ => acc

private def ewW_2 (c : ℕ) : ℕ × ℕ := cond (Nat.beq ((c / 1) % 16) 2) ((1, 2).1 * 1, (1, 2).2 * 2) (1, 2)
private def ewW_3 (c : ℕ) : ℕ × ℕ := cond (Nat.beq ((c / 1) % 16) 3) ((1, 2).1 * 1, (1, 2).2 * 2) (1, 2)
private def ewW_9 (c : ℕ) : ℕ × ℕ := cond (Nat.beq ((c / 1) % 16) 9 && !(Nat.beq ((c / 1) % 256) 41)) ((1, 2).1 * 1, (1, 2).2 * 2) (1, 2)
private def ewW_13 (c : ℕ) : ℕ × ℕ := cond (Nat.beq ((c / 1) % 16) 13 && !(Nat.beq ((c / 1) % 256) 61)) ((1, 2).1 * 1, (1, 2).2 * 2) (1, 2)

private def ewW (c : ℕ) : ℕ × ℕ :=
  match c % 16 with
  | 2 => ewW_2 c
  | 3 => ewW_3 c
  | 9 => ewW_9 c
  | 13 => ewW_13 c
  | _ => (1, 2)

private def ewFastPair (c : ℕ) : ℕ × ℕ := ewNonW c (ewW c)

-- 15 canonical chordless 3-step prefixes for sequential perron_all check:
-- p3[0] EEE: seen=false code=0 cur=(13,10) rev=[(13, 10), (12, 10), (11, 10), (10, 10)]
-- p3[1] EEN: seen=true code=2 cur=(12,11) rev=[(12, 11), (12, 10), (11, 10), (10, 10)]
-- p3[2] ENE: seen=true code=8 cur=(12,11) rev=[(12, 11), (11, 11), (11, 10), (10, 10)]
-- p3[3] ENN: seen=true code=10 cur=(11,12) rev=[(11, 12), (11, 11), (11, 10), (10, 10)]
-- p3[4] WWW: seen=false code=21 cur=(7,10) rev=[(7, 10), (8, 10), (9, 10), (10, 10)]
-- p3[5] WWN: seen=true code=22 cur=(8,11) rev=[(8, 11), (8, 10), (9, 10), (10, 10)]
-- p3[6] WNW: seen=true code=25 cur=(8,11) rev=[(8, 11), (9, 11), (9, 10), (10, 10)]
-- p3[7] WNN: seen=true code=26 cur=(9,12) rev=[(9, 12), (9, 11), (9, 10), (10, 10)]
-- p3[8] NEE: seen=true code=32 cur=(12,11) rev=[(12, 11), (11, 11), (10, 11), (10, 10)]
-- p3[9] NEN: seen=true code=34 cur=(11,12) rev=[(11, 12), (11, 11), (10, 11), (10, 10)]
-- p3[10] NWW: seen=true code=37 cur=(8,11) rev=[(8, 11), (9, 11), (10, 11), (10, 10)]
-- p3[11] NWN: seen=true code=38 cur=(9,12) rev=[(9, 12), (9, 11), (10, 11), (10, 10)]
-- p3[12] NNE: seen=true code=40 cur=(11,12) rev=[(11, 12), (10, 12), (10, 11), (10, 10)]
-- p3[13] NNW: seen=true code=41 cur=(9,12) rev=[(9, 12), (10, 12), (10, 11), (10, 10)]
-- p3[14] NNN: seen=true code=42 cur=(10,13) rev=[(10, 13), (10, 12), (10, 11), (10, 10)]

private def patArr (p : Fin 30) : Pat :=
  patList.get ⟨p.1, Nat.lt_of_lt_of_eq p.2 (by decide)⟩

private def checkPatValid (pat : Pat) : Bool :=
  let pts := walkZ (0, 0) pat.steps
  let det := pat.detour
  decide (pat.steps.length ≥ 2) &&
  decide (pat.steps.length ≤ pat.ep) &&
  decide (pat.ep ≤ 10) &&
  isChordless pat.steps &&
  decide pat.blk.Nodup &&
  decide (1 ≤ pat.blk.length) &&
  decide (pat.blk.length ≤ 3) &&
  pat.blk.all (inBBox pts) &&
  decide (det.length ≥ 2) &&
  decide (det.head? = some (0, 0)) &&
  decide (det.getLast? = pts.getLast?) &&
  chainAdjZ det &&
  det.all (inBBox pts) &&
  det.tail.dropLast.all (fun u => pat.blk.contains u) &&
  (decide (det.length < pts.length) || (decide (det.length = pts.length) && lexLtZ det pts)) &&
  pat.forbids.all (fun fb => decide (fb.1 + fb.2.length ≤ 10)) &&
  decide (pat.pc = {
    shift := 4 ^ (10 - pat.ep),
    modMask := 4 ^ pat.steps.length,
    patCode := dirCode pat.steps,
    blkLen := pat.blk.length,
    forbids := pat.forbids.map (fun fb => (4 ^ (10 - (fb.1 + fb.2.length)), 4 ^ fb.2.length, dirCode fb.2))
  })

private def shiftPts (dxdy : ℤ × ℤ) (pts : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  pts.map (fun p => (p.1 + dxdy.1, p.2 + dxdy.2))

private def checkNoDistant (p1 p2 : Pat) : Bool :=
  let pts1 := walkZ (0, 0) p1.steps
  let pts2 := walkZ (0, 0) p2.steps
  p1.blk.all fun b1 =>
    p2.blk.all fun b2 =>
      let dx := b1.1 - b2.1
      let dy := b1.2 - b2.2
      pts1.any fun u1 =>
        pts2.any fun u2 =>
          decide (l1DistZ u1 (u2.1 + dx, u2.2 + dy) ≤ 1)

private def matchesForbid (pat : Pat) (a_p : ℕ) (comb : List Dir) : Bool :=
  let L := pat.steps.length
  let ep := pat.ep
  pat.forbids.any fun (e_lo, sub) =>
    decide (e_lo + L + a_p ≥ ep) &&
    let c_lo := e_lo + L + a_p - ep
    decide (c_lo + sub.length ≤ comb.length) &&
    decide ((comb.drop c_lo).take sub.length = sub)

private def checkTouchingPair (p1 p2 : Fin 30) : Bool :=
  let pat1 := patArr p1
  let pat2 := patArr p2
  let s1 := pat1.steps
  let s2 := pat2.steps
  let L1 := s1.length
  let L2 := s2.length
  let okOverlap := (List.range (L1 + 1)).all fun off =>
    if off = 0 ∧ p2.1 ≤ p1.1 then true
    else
      let ov := min L1 (off + L2) - off
      if (s1.drop off).take ov ≠ s2.take ov then true
      else
        let comb := if off + L2 > L1 then s1 ++ s2.drop ov else s1
        let cpts := walkZ (0, 0) comb
        if !isChordlessPts cpts then true
        else
          let x0 := cpts.headD (0, 0)
          let xoff := cpts.getD off (0, 0)
          let bx1 := shiftPts x0 pat1.blk
          let bx2 := shiftPts xoff pat2.blk
          if !(bx1.any fun u => bx2.contains u) then true
          else matchesForbid pat1 0 comb || matchesForbid pat2 off comb
  let okGap := Dir.all.all fun d =>
    let comb := s1 ++ d :: s2
    let cpts := walkZ (0, 0) comb
    if !isChordlessPts cpts then true
    else
      let x0 := cpts.headD (0, 0)
      let xoff := cpts.getD (L1 + 1) (0, 0)
      let bx1 := shiftPts x0 pat1.blk
      let bx2 := shiftPts xoff pat2.blk
      if !(bx1.any fun u => bx2.contains u) then true
      else matchesForbid pat1 0 comb || matchesForbid pat2 (L1 + 1) comb
  okOverlap && okGap


private def stepN (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (p.1 + 1, p.2)
  | 1 => (p.1 - 1, p.2)
  | 2 => (p.1, p.2 + 1)
  | _ => (p.1, p.2 - 1)

private def absDiff (a b : ℕ) : ℕ := (a - b) + (b - a)

private def noChordN (p : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | q :: rest => Nat.ble 2 (absDiff p.1 q.1 + absDiff p.2 q.2) && noChordN p rest

private def hasSFirst9 (c : ℕ) : Bool :=
  go c 9
where
  go (c : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    let d := (c / (4 ^ k)) % 4
    cond (Nat.beq d 2) false (cond (Nat.beq d 3) true (go c k))

private def flipCode9 (c : ℕ) : ℕ :=
  go 9 c
where
  go : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, c =>
    let d := c % 4
    let fd := cond (Nat.beq d 2) 3 (cond (Nat.beq d 3) 2 d)
    go k (c / 4) * 4 + fd

private def canonCode9 (c : ℕ) : ℕ :=
  cond (hasSFirst9 c) (flipCode9 c) c

private def checkLeaf (code9 : ℕ) (cur : ℕ × ℕ) (tailPts : List (ℕ × ℕ)) : Bool :=
  let vs := vFast code9
  Nat.ble 500 vs && Nat.ble vs 7000 &&
  let stepD := fun (d : ℕ) (st : Bool × ℕ) =>
    let nxt := stepN cur d
    cond (noChordN nxt tailPts)
      (let extCode := code9 * 4 + d
       let p := ewFastPair extCode
       let w32 := (32 / p.2) * p.1
       let vn := vFast (canonCode9 (extCode % 262144))
       (st.1 && Nat.beq (32 % p.2) 0, st.2 + w32 * vn))
      st
  let res := stepD 3 (stepD 2 (stepD 1 (stepD 0 (true, 0))))
  res.1 && Nat.ble (1000 * res.2) (999 * 32 * vs)

private def checkStep (nextCheck : Bool → ℕ → ℕ × ℕ → List (ℕ × ℕ) → Bool)
    (seenNS : Bool) (code : ℕ) (cur : ℕ × ℕ) (revPts : List (ℕ × ℕ)) : Bool :=
  let tl := revPts.tail
  let goD := fun (d : ℕ) =>
    let nxt := stepN cur d
    cond (noChordN nxt tl)
      (nextCheck (seenNS || Nat.beq d 2) (code * 4 + d) nxt (nxt :: revPts))
      true
  goD 0 && goD 1 && goD 2 && cond seenNS (goD 3) true

private def checkCanon : ℕ → Bool → ℕ → ℕ × ℕ → List (ℕ × ℕ) → Bool
  | 0, _, code, cur, revPts => checkLeaf code cur revPts.tail
  | k + 1, seenNS, code, cur, revPts => checkStep (checkCanon k) seenNS code cur revPts


private def p3List : List (Bool × ℕ × (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (false, 0, (13, 10), [(13, 10), (12, 10), (11, 10), (10, 10)]),
  (true, 2, (12, 11), [(12, 11), (12, 10), (11, 10), (10, 10)]),
  (true, 8, (12, 11), [(12, 11), (11, 11), (11, 10), (10, 10)]),
  (true, 10, (11, 12), [(11, 12), (11, 11), (11, 10), (10, 10)]),
  (false, 21, (7, 10), [(7, 10), (8, 10), (9, 10), (10, 10)]),
  (true, 22, (8, 11), [(8, 11), (8, 10), (9, 10), (10, 10)]),
  (true, 25, (8, 11), [(8, 11), (9, 11), (9, 10), (10, 10)]),
  (true, 26, (9, 12), [(9, 12), (9, 11), (9, 10), (10, 10)]),
  (true, 32, (12, 11), [(12, 11), (11, 11), (10, 11), (10, 10)]),
  (true, 34, (11, 12), [(11, 12), (11, 11), (10, 11), (10, 10)]),
  (true, 37, (8, 11), [(8, 11), (9, 11), (10, 11), (10, 10)]),
  (true, 38, (9, 12), [(9, 12), (9, 11), (10, 11), (10, 10)]),
  (true, 40, (11, 12), [(11, 12), (10, 12), (10, 11), (10, 10)]),
  (true, 41, (9, 12), [(9, 12), (10, 12), (10, 11), (10, 10)]),
  (true, 42, (10, 13), [(10, 13), (10, 12), (10, 11), (10, 10)])
]


private def hasSFirstList : List Dir → Bool
  | [] => false
  | .N :: _ => false
  | .S :: _ => true
  | _ :: ds => hasSFirstList ds

private def stepNP (p : ℕ × ℕ) : Dir → ℕ × ℕ
  | .E => (p.1 + 1, p.2)
  | .W => (p.1 - 1, p.2)
  | .N => (p.1, p.2 + 1)
  | .S => (p.1, p.2 - 1)

private def revWalkN (cur : ℕ × ℕ) (revAcc : List (ℕ × ℕ)) : List Dir → ℕ × ℕ × List (ℕ × ℕ)
  | [] => (cur.1, cur.2, revAcc)
  | d :: ds =>
    let nxt := stepNP cur d
    revWalkN nxt (nxt :: revAcc) ds


private def patCodeList : List PatCode := patList.map Pat.pc

-- 1. dirCode lemmas
private lemma dirCode_cons_fold (acc : ℕ) (ds : List Dir) :
    ds.foldl (fun a d => a * 4 + d.toNat) acc = acc * 4 ^ ds.length + dirCode ds := by
  induction ds generalizing acc with
  | nil => simp [dirCode]
  | cons d ds ih =>
    simp only [dirCode, List.foldl_cons, List.length_cons]
    rw [ih (acc * 4 + d.toNat), ih (0 * 4 + d.toNat)]
    simp [pow_succ]
    ring

private lemma dirCode_append (l1 l2 : List Dir) :
    dirCode (l1 ++ l2) = dirCode l1 * 4 ^ l2.length + dirCode l2 := by
  simp only [dirCode, List.foldl_append]
  exact dirCode_cons_fold _ l2

private lemma dirCode_cons (d : Dir) (ds : List Dir) :
    dirCode (d :: ds) = d.toNat * 4 ^ ds.length + dirCode ds := by
  rw [show d :: ds = [d] ++ ds by rfl, dirCode_append]
  have h1 : dirCode [d] = d.toNat := by cases d <;> rfl
  rw [h1]

private lemma dirCode_lt (ds : List Dir) : dirCode ds < 4 ^ ds.length := by
  induction ds with
  | nil => simp [dirCode]
  | cons d ds ih =>
    rw [dirCode_cons, List.length_cons, pow_succ']
    have hd : d.toNat < 4 := by cases d <;> decide
    nlinarith

private lemma dirCode_slice (l : List Dir) (a len : ℕ) (h : a + len ≤ l.length) :
    (dirCode l / 4 ^ (l.length - (a + len))) % 4 ^ len = dirCode ((l.drop a).take len) := by
  have hsplit : l = l.take a ++ (l.drop a).take len ++ l.drop (a + len) := by
    have h1 : l.take a ++ l.drop a = l := List.take_append_drop a l
    have h2 : (l.drop a).take len ++ (l.drop a).drop len = l.drop a := List.take_append_drop len (l.drop a)
    rw [List.drop_drop] at h2
    rw [List.append_assoc, h2, h1]
  have hlen_mid : ((l.drop a).take len).length = len := by simp; omega
  have hlen_suf : (l.drop (a + len)).length = l.length - (a + len) := by simp
  conv_lhs => rw [hsplit, dirCode_append, dirCode_append, hlen_suf, hlen_mid]
  set p := dirCode (l.take a)
  set m := dirCode ((l.drop a).take len)
  set q := dirCode (l.drop (a + len))
  have hB : 0 < 4 ^ (l.length - (a + len)) := by positivity
  have hq : q < 4 ^ (l.length - (a + len)) := by rw [← hlen_suf]; exact dirCode_lt _
  have hm : m < 4 ^ len := by rw [← hlen_mid]; exact dirCode_lt _
  have hdiv : ((p * 4 ^ len + m) * 4 ^ (l.length - (a + len)) + q) / 4 ^ (l.length - (a + len)) = p * 4 ^ len + m := by
    rw [mul_comm (p * 4 ^ len + m) _, Nat.mul_add_div hB, Nat.div_eq_of_lt hq, add_zero]
  have hlen_sum : (l.take a ++ (l.drop a).take len ++ l.drop (a + len)).length = l.length := by rw [← hsplit]
  rw [hlen_sum, hdiv, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

private lemma dirCode_inj : ∀ {l1 l2 : List Dir},
    l1.length = l2.length → dirCode l1 = dirCode l2 → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 hl _
    cases l2 <;> simp_all
  | cons d1 ds1 ih =>
    intro l2 hl hc
    cases l2 with
    | nil => simp at hl
    | cons d2 ds2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [dirCode_cons, dirCode_cons, hl] at hc
      have hlt1 := dirCode_lt ds1
      have hlt2 := dirCode_lt ds2
      rw [hl] at hlt1
      have hd1 : d1.toNat = d2.toNat := by
        have hq1 : (d1.toNat * 4 ^ ds2.length + dirCode ds1) / 4 ^ ds2.length = d1.toNat := by
          rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt1, zero_add]
        have hq2 : (d2.toNat * 4 ^ ds2.length + dirCode ds2) / 4 ^ ds2.length = d2.toNat := by
          rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt2, zero_add]
        rw [← hq1, ← hq2, hc]
      have hd : d1 = d2 := by cases d1 <;> cases d2 <;> simp_all [Dir.toNat]
      subst hd
      have hds : dirCode ds1 = dirCode ds2 := Nat.add_left_cancel hc
      rw [ih hl hds]

-- 2. Bridge ewFastPair = ewSlow
private def firesCode (pc : PatCode) (c10 : ℕ) : Bool :=
  Nat.beq ((c10 / pc.shift) % pc.modMask) pc.patCode &&
  !(pc.forbids.any fun fb => Nat.beq ((c10 / fb.1) % fb.2.1) fb.2.2)

private def stepPatCode (c : ℕ) (acc : ℕ × ℕ) (pc : PatCode) : ℕ × ℕ :=
  if firesCode pc c then (acc.1 * (2 ^ pc.blkLen - 1), acc.2 * 2 ^ pc.blkLen) else acc

private def ewSlow (c : ℕ) : ℕ × ℕ :=
  patCodeList.foldl (stepPatCode c) (1, 2)

private lemma nat_div_mod_slice (c s t m r : ℕ) (ht : 0 < t) (hm : 0 < m) (hr : 0 < r) :
    ((c / s) % (t * m * r)) / t % m = (c / (s * t)) % m := by
  have ht0 : 0 < t * (m * r) := Nat.mul_pos ht (Nat.mul_pos hm hr)
  have h1 : (c / s) % (t * (m * r)) / t = ((c / s) / t) % (m * r) := by
    set x := c / s
    have hx : x = x % (t * (m * r)) + t * (m * r) * (x / (t * (m * r))) :=
      (Nat.mod_add_div x (t * (m * r))).symm
    have hdiv : x / t = (x % (t * (m * r))) / t + (m * r) * (x / (t * (m * r))) := by
      conv_lhs => rw [hx, mul_assoc, Nat.add_mul_div_left _ _ ht]
    have hmodlt : (x % (t * (m * r))) / t < m * r :=
      (Nat.div_lt_iff_lt_mul ht).mpr (by rw [mul_comm (m * r) t]; exact Nat.mod_lt x ht0)
    rw [hdiv, mul_comm (m * r) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmodlt]
  rw [show t * m * r = t * (m * r) by ring, h1, Nat.div_div_eq_div_mul]
  exact Nat.mod_mod_of_dvd _ (dvd_mul_right m r)

private def k34Of (pc : PatCode) : ℕ :=
  let t := 1024 / pc.shift
  (pc.patCode / t) % 16

private def nonWMetaOk (pc : PatCode) : Bool :=
  let t := 1024 / pc.shift
  let r := pc.modMask / (t * 16)
  decide (0 < pc.shift) && decide (0 < t) && decide (0 < r) &&
  decide (pc.shift * t = 1024) && decide (pc.modMask = t * 16 * r)

private theorem nonW_all_metaOk : (patCodeList.drop 4).all nonWMetaOk = true := by
  decide

private lemma firesCode_false_of_k34 {c : ℕ} {pc : PatCode} (hmeta : nonWMetaOk pc = true)
    (hne : k34Of pc ≠ (c / 1024) % 16) : firesCode pc c = false := by
  simp only [nonWMetaOk, Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨_, ht⟩, hr⟩, hmul⟩, hmask⟩
  rw [firesCode]
  suffices h : Nat.beq ((c / pc.shift) % pc.modMask) pc.patCode = false by simp [h]
  apply Bool.eq_false_iff.mpr
  intro hbeq
  rw [Nat.beq_eq] at hbeq
  apply hne
  rw [k34Of]
  have hslice := nat_div_mod_slice c pc.shift (1024 / pc.shift) 16 (pc.modMask / (1024 / pc.shift * 16)) ht (by decide) hr
  rw [hmul, ← hmask, hbeq] at hslice
  exact hslice

private lemma foldl_stepPatCode_filter (c k : ℕ) (hk : (c / 1024) % 16 = k)
    (l : List PatCode) (hl : l.all nonWMetaOk = true) (acc : ℕ × ℕ) :
    l.foldl (stepPatCode c) acc = (l.filter (fun pc => Nat.beq (k34Of pc) k)).foldl (stepPatCode c) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons pc rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hkpc : Nat.beq (k34Of pc) k = true
    · simp only [hkpc, ↓reduceIte, List.foldl_cons]
      exact ih hl.2 _
    · have hne : k34Of pc ≠ (c / 1024) % 16 := by
        rw [hk]
        intro heq
        apply hkpc
        simp [heq]
      have hff := firesCode_false_of_k34 hl.1 hne
      have hstep : stepPatCode c acc pc = acc := by simp [stepPatCode, hff]
      simp only [hkpc, Bool.false_eq_true, ↓reduceIte, hstep]
      exact ih hl.2 acc

private lemma ewW_eq (c : ℕ) : ewW c = (patCodeList.take 4).foldl (stepPatCode c) (1, 2) := by
  by_cases h2 : c % 16 = 2
  · simp [ewW, h2, ewW_2, patCodeList, patList, stepPatCode, firesCode, Bool.cond_eq_ite]
  by_cases h3 : c % 16 = 3
  · simp [ewW, h3, ewW_3, patCodeList, patList, stepPatCode, firesCode, Bool.cond_eq_ite]
  by_cases h9 : c % 16 = 9
  · simp [ewW, h9, ewW_9, patCodeList, patList, stepPatCode, firesCode, Bool.cond_eq_ite]
  by_cases h13 : c % 16 = 13
  · simp [ewW, h13, ewW_13, patCodeList, patList, stepPatCode, firesCode, Bool.cond_eq_ite]
  have hlt : c % 16 < 16 := Nat.mod_lt c (by decide)
  interval_cases h : c % 16
  all_goals first
    | contradiction
    | simp [ewW, h, patCodeList, patList, stepPatCode, firesCode]

private lemma ewNonW_eq (c : ℕ) (acc : ℕ × ℕ) :
    ewNonW c acc = (patCodeList.drop 4).foldl (stepPatCode c) acc := by
  rw [foldl_stepPatCode_filter c ((c / 1024) % 16) rfl (patCodeList.drop 4) nonW_all_metaOk acc]
  have hlt : (c / 1024) % 16 < 16 := Nat.mod_lt _ (by decide)
  interval_cases h : (c / 1024) % 16
  all_goals
    first
    | (simp [ewNonW, h, patCodeList, patList, k34Of]; done)
    | simp [ewNonW, h, ewK_2, ewK_3, ewK_6, ewK_7, ewK_9, ewK_10, ewK_13, ewK_15,
        patCodeList, patList, k34Of, stepPatCode, firesCode, Bool.cond_eq_ite,
        Bool.not_or, Bool.and_assoc]

theorem ewFastPair_eq_ewSlow (c : ℕ) : ewFastPair c = ewSlow c := by
  rw [ewFastPair, ewW_eq, ewNonW_eq, ewSlow]
  have hp : patCodeList = patCodeList.take 4 ++ patCodeList.drop 4 := (List.take_append_drop 4 patCodeList).symm
  conv_rhs => rw [hp, List.foldl_append]

private def checkPairsFlip : List Pat → Bool
  | [] => true
  | [_] => false
  | p1 :: p2 :: rest =>
    decide (p2.steps = p1.steps.map Dir.flip) &&
    decide (p2.ep = p1.ep) &&
    decide (p2.blk.length = p1.blk.length) &&
    decide (p2.forbids = p1.forbids.map (fun fb => (fb.1, fb.2.map Dir.flip))) &&
    checkPairsFlip rest

theorem t_pairs_flip : checkPairsFlip patList = true := by
  decide



-- ============================================================
-- Checks Bundle (passed in test; proved by decide +kernel in final)
-- ============================================================

private structure PerronChecks : Prop where
  pats_valid : ∀ p : Fin 30, checkPatValid (patArr p) = true
  no_distant : ∀ p1 p2 : Fin 30, checkNoDistant (patArr p1) (patArr p2) = true
  touching : ∀ p1 p2 : Fin 30, checkTouchingPair p1 p2 = true
  perron_p3List : p3List.all (fun t => checkCanon 6 t.1 t.2.1 t.2.2.1 t.2.2.2) = true

-- ============================================================
-- Section B2: Path <-> Directions & Chordless Subsegments
-- ============================================================

private lemma Dir.mem_all (d : Dir) : d ∈ Dir.all := by
  cases d <;> simp [Dir.all]

private lemma Dir.flip_flip (d : Dir) : d.flip.flip = d := by
  cases d <;> rfl

private lemma Dir.all_nodup : Dir.all.Nodup := by
  decide

private def vToZ (u : Vertex) : ℤ × ℤ :=
  ((u.1 : ℤ), (u.2 : ℤ))

private lemma vToZ_inj : Function.Injective vToZ := by
  intro u v h
  simp only [vToZ, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

private lemma int_natAbs_sub (a b : ℕ) :
    ((a : ℤ) - (b : ℤ)).natAbs = if a ≥ b then a - b else b - a := by
  by_cases h : a ≥ b
  · simp only [h, ↓reduceIte]
    rw [← Nat.cast_sub h]
    simp
  · have hlt : a ≤ b := by omega
    simp only [h, ↓reduceIte]
    rw [show (a : ℤ) - (b : ℤ) = -((b : ℤ) - (a : ℤ)) by ring, Int.natAbs_neg, ← Nat.cast_sub hlt]
    simp

private lemma l1DistZ_vToZ (u v : Vertex) : l1DistZ (vToZ u) (vToZ v) = l1DistN u v := by
  simp only [l1DistZ, l1DistN, vToZ, int_natAbs_sub]

private lemma l1DistZ_comm (u v : ℤ × ℤ) : l1DistZ u v = l1DistZ v u := by
  simp only [l1DistZ]
  rw [show u.1 - v.1 = -(v.1 - u.1) by ring, show u.2 - v.2 = -(v.2 - u.2) by ring,
    Int.natAbs_neg, Int.natAbs_neg]

private lemma zLt_vToZ (u v : Vertex) : zLt (vToZ u) (vToZ v) = true ↔ vLtN u v := by
  simp [zLt, vLtN, vToZ]

private lemma lexLtZ_vToZ : ∀ (u v : List Vertex),
    lexLtZ (u.map vToZ) (v.map vToZ) = true ↔ listLtN u v
  | [], _ => by simp [lexLtZ, listLtN]
  | _ :: _, [] => by simp [lexLtZ, listLtN]
  | a :: as, b :: bs => by
    simp only [List.map_cons, lexLtZ, listLtN]
    by_cases heq : a = b
    · subst heq
      have hna : ¬ vLtN a a := by simp [vLtN]
      simp [lexLtZ_vToZ as bs, hna]
    · have hne : (vToZ a == vToZ b) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        exact heq (vToZ_inj h)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, zLt_vToZ]
      constructor
      · intro h; right; exact h
      · intro h
        rcases h with ⟨h1, _⟩ | h2
        · exact absurd h1 heq
        · exact h2

private def dirOfStep (u v : Vertex) : Dir :=
  if v = (u.1 + 1, u.2) then .E
  else if v = (u.1, u.2 + 1) then .N
  else if u = (v.1 + 1, v.2) then .W
  else .S

private def stepsOf : List Vertex → List Dir
  | [] => []
  | [_] => []
  | u :: v :: rest => dirOfStep u v :: stepsOf (v :: rest)

private lemma stepsOf_length (γ : List Vertex) (hne : γ ≠ []) :
    (stepsOf γ).length + 1 = γ.length := by
  induction γ with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [stepsOf]
    | cons b bs =>
      simp only [stepsOf, List.length_cons]
      have h := ih (List.cons_ne_nil b bs)
      simp only [List.length_cons] at h
      omega

private lemma adjacent_stepZ {u v : Vertex} (h : adjacent u v) :
    vToZ v = stepZ (vToZ u) (dirOfStep u v) := by
  rw [dirOfStep]
  split_ifs with h1 h2 h3
  · rw [h1]; simp [vToZ, stepZ]
  · rw [h2]; simp [vToZ, stepZ]
  · rw [h3]; simp [vToZ, stepZ]
  · have h4 : u = (v.1, v.2 + 1) := by
      rcases h with h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
      · exact h
    rw [h4]; simp [vToZ, stepZ]

private lemma walkZ_stepsOf : ∀ {γ : List Vertex} (hne : γ ≠ []) (_hadj : isAdjList γ),
    walkZ (vToZ (γ.head hne)) (stepsOf γ) = γ.map vToZ
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp [stepsOf, walkZ, vToZ]
  | u :: v :: rest, _, hadj => by
    simp only [stepsOf, List.head_cons, walkZ, List.map_cons]
    congr 1
    rw [← adjacent_stepZ hadj.1]
    exact walkZ_stepsOf (List.cons_ne_nil v rest) hadj.2

private lemma walkZ_length (p : ℤ × ℤ) (ds : List Dir) :
    (walkZ p ds).length = ds.length + 1 := by
  induction ds generalizing p with
  | nil => simp [walkZ]
  | cons d ds ih => simp [walkZ, ih]

private lemma walkZ_ne_nil (p : ℤ × ℤ) (ds : List Dir) : walkZ p ds ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, walkZ_length]
  omega

private lemma walkZ_shift (dxdy p : ℤ × ℤ) (ds : List Dir) :
    walkZ (p.1 + dxdy.1, p.2 + dxdy.2) ds = shiftPts dxdy (walkZ p ds) := by
  induction ds generalizing p with
  | nil => simp [walkZ, shiftPts]
  | cons d ds ih =>
    simp only [walkZ, shiftPts, List.map_cons]
    congr 1
    have hstep : stepZ (p.1 + dxdy.1, p.2 + dxdy.2) d =
        ((stepZ p d).1 + dxdy.1, (stepZ p d).2 + dxdy.2) := by
      cases d <;> simp [stepZ] <;> ring
    rw [hstep]
    exact ih (stepZ p d)

private lemma walkZ_take (q : ℤ × ℤ) (l : List Dir) (len : ℕ) :
    (walkZ q l).take (len + 1) = walkZ q (l.take len) := by
  induction l generalizing q len with
  | nil => simp [walkZ]
  | cons d ds ih =>
    cases len with
    | zero => simp [walkZ]
    | succ m =>
      simp only [walkZ, List.take_succ_cons]
      congr 1
      exact ih (stepZ q d) m

private lemma walkZ_drop (p : ℤ × ℤ) (ds : List Dir) (a : ℕ) (ha : a ≤ ds.length) :
    (walkZ p ds).drop a =
      walkZ ((walkZ p ds)[a]'(by rw [walkZ_length]; omega)) (ds.drop a) := by
  induction a generalizing p ds with
  | zero => cases ds <;> simp [walkZ]
  | succ k ih =>
    cases ds with
    | nil => simp at ha
    | cons d rest =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at ha
      simp only [walkZ, List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (stepZ p d) rest ha

private lemma walkZ_subseg (p : ℤ × ℤ) (ds : List Dir) (a len : ℕ) (ha : a ≤ ds.length) :
    ((walkZ p ds).drop a).take (len + 1) =
      shiftPts ((walkZ p ds)[a]'(by rw [walkZ_length]; omega)) (walkZ (0, 0) ((ds.drop a).take len)) := by
  rw [walkZ_drop p ds a ha, walkZ_take]
  have hshift := walkZ_shift ((walkZ p ds)[a]'(by rw [walkZ_length]; omega)) (0, 0) ((ds.drop a).take len)
  simp only [zero_add] at hshift
  rw [← hshift]

private lemma walkZ_subseg_vToZ {p : ℤ × ℤ} {ds : List Dir} {γ : List Vertex}
    (hw : walkZ p ds = γ.map vToZ) (hγ_len : γ.length = ds.length + 1)
    {a len : ℕ} (ha : a ≤ ds.length) :
    shiftPts (vToZ (γ[a]'(by omega))) (walkZ (0, 0) ((ds.drop a).take len)) =
      ((γ.drop a).take (len + 1)).map vToZ := by
  have hsub := walkZ_subseg p ds a len ha
  have hpt : (walkZ p ds)[a]'(by rw [walkZ_length]; omega) = vToZ (γ[a]'(by omega)) := by
    have h1 := congrArg (fun l : List (ℤ × ℤ) => l[a]?) hw
    have ha_w : a < (walkZ p ds).length := by rw [walkZ_length]; omega
    have ha_m : a < (γ.map vToZ).length := by simp [hγ_len]; omega
    rw [List.getElem?_eq_getElem ha_w, List.getElem?_eq_getElem ha_m, Option.some_inj] at h1
    simpa using h1
  rw [hpt] at hsub
  rw [← hsub, hw, ← List.map_drop, ← List.map_take]

private lemma l1DistZ_shift (dxy u v : ℤ × ℤ) :
    l1DistZ (u.1 + dxy.1, u.2 + dxy.2) (v.1 + dxy.1, v.2 + dxy.2) = l1DistZ u v := by
  simp only [l1DistZ]
  congr 2 <;> ring_nf

private lemma noChordFrom_iff (p : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    noChordFrom p l = true ↔ ∀ q ∈ l, 2 ≤ l1DistZ p q := by
  induction l with
  | nil => simp [noChordFrom]
  | cons q rest ih =>
    simp only [noChordFrom, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro ⟨hpq, hrest⟩ r (rfl | hr)
      · exact hpq
      · exact hrest r hr
    · intro h
      exact ⟨h q (Or.inl rfl), fun r hr => h r (Or.inr hr)⟩

private lemma isChordlessPts_iff : ∀ (pts : List (ℤ × ℤ)),
    isChordlessPts pts = true ↔
      ∀ (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < pts.length),
        2 ≤ l1DistZ (pts[i]'(Nat.lt_of_lt_of_le (by omega) hj)) (pts[j]'hj)
  | [] => by simp [isChordlessPts]
  | [p] => by
    simp only [isChordlessPts, List.length_singleton, true_iff]
    intro i j hij hj
    omega
  | p :: q :: rest => by
    simp only [isChordlessPts, Bool.and_eq_true, noChordFrom_iff, isChordlessPts_iff (q :: rest)]
    constructor
    · rintro ⟨hhead, htail⟩ i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j1 =>
          cases j1 with
          | zero => omega
          | succ j2 =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            apply hhead
            exact List.getElem_mem (by simp only [List.length_cons] at hj; omega)
      | succ i1 =>
        cases j with
        | zero => omega
        | succ j1 =>
          simp only [List.getElem_cons_succ]
          exact htail i1 j1 (by omega) (by simp only [List.length_cons] at hj ⊢; omega)
    · intro h
      refine ⟨?_, ?_⟩
      · intro r hr
        rcases List.mem_iff_getElem.mp hr with ⟨k, hk, rfl⟩
        have hj : k + 2 < (p :: q :: rest).length := by simp; omega
        simpa using h 0 (k + 2) (by omega) hj
      · intro i j hij hj
        have h1 := h (i + 1) (j + 1) (by omega) (by simp only [List.length_cons] at hj ⊢; omega)
        simpa only [List.getElem_cons_succ] using h1

private lemma isChordlessPts_shift (dxy : ℤ × ℤ) (pts : List (ℤ × ℤ)) :
    isChordlessPts (shiftPts dxy pts) = isChordlessPts pts := by
  apply Bool.eq_iff_iff.mpr
  rw [isChordlessPts_iff, isChordlessPts_iff]
  constructor
  · intro h i j hij hj
    have hj' : j < (shiftPts dxy pts).length := by simpa [shiftPts] using hj
    have := h i j hij hj'
    simpa [shiftPts, l1DistZ_shift] using this
  · intro h i j hij hj
    have hj' : j < pts.length := by simpa [shiftPts] using hj
    have := h i j hij hj'
    simpa [shiftPts, l1DistZ_shift] using this

private lemma isChordless_subseg_of_chordless {γ : List Vertex} (hγ_adj : isAdjList γ) (hne : γ ≠ [])
    (hchord : ∀ (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < γ.length),
      2 ≤ l1DistN (γ[i]'(Nat.lt_of_lt_of_le (by omega) hj)) (γ[j]'hj))
    (a len : ℕ) (ha : a ≤ (stepsOf γ).length) :
    isChordless (((stepsOf γ).drop a).take len) = true := by
  rw [isChordless]
  have hw := walkZ_stepsOf hne hγ_adj
  have hsteps := stepsOf_length γ hne
  have hsub := walkZ_subseg_vToZ hw (by omega) (a := a) (len := len) ha
  rw [← isChordlessPts_shift (vToZ (γ[a]'(by omega))), hsub, isChordlessPts_iff]
  intro i j hij hj
  simp only [List.length_map, List.length_take, List.length_drop] at hj
  have hga : a + j < γ.length := by omega
  have heq_i : (((γ.drop a).take (len + 1)).map vToZ)[i]'(by simp; omega) =
      vToZ (γ[a + i]'(by omega)) := by simp
  have heq_j : (((γ.drop a).take (len + 1)).map vToZ)[j]'(by simp; omega) =
      vToZ (γ[a + j]'hga) := by simp
  rw [heq_i, heq_j, l1DistZ_vToZ]
  exact hchord (a + i) (a + j) (by omega) hga

private lemma inBBox_shift (dxy : ℤ × ℤ) (pts : List (ℤ × ℤ)) (z : ℤ × ℤ) :
    inBBox (shiftPts dxy pts) (z.1 + dxy.1, z.2 + dxy.2) = inBBox pts z := by
  simp only [inBBox, shiftPts, List.any_map]
  congr 1
  · congr 1
    · congr 1
      · apply Bool.eq_iff_iff.mpr; simp [Function.comp_def]
      · apply Bool.eq_iff_iff.mpr; simp [Function.comp_def]
    · apply Bool.eq_iff_iff.mpr; simp [Function.comp_def]
  · apply Bool.eq_iff_iff.mpr; simp [Function.comp_def]

private lemma validV_of_inBBox {w r : ℕ} {pts : List (ℤ × ℤ)}
    (hpts_val : ∀ p ∈ pts, ∃ u : Vertex, validV w r u ∧ vToZ u = p)
    {z : ℤ × ℤ} (hz : inBBox pts z = true) :
    1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (2 * r + 2 : ℤ) := by
  simp only [inBBox, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hz
  rcases hz with ⟨⟨⟨⟨p1, hp1, h1⟩, ⟨p2, hp2, h2⟩⟩, ⟨p3, hp3, h3⟩⟩, ⟨p4, hp4, h4⟩⟩
  rcases hpts_val p1 hp1 with ⟨u1, hu1, rfl⟩
  rcases hpts_val p2 hp2 with ⟨u2, hu2, rfl⟩
  rcases hpts_val p3 hp3 with ⟨u3, hu3, rfl⟩
  rcases hpts_val p4 hp4 with ⟨u4, hu4, rfl⟩
  simp only [vToZ] at h1 h2 h3 h4
  rcases hu1 with ⟨hu11, _, _⟩
  rcases hu2 with ⟨_, hu22, _⟩
  rcases hu3 with ⟨_, _, hu33⟩
  rcases hu4 with ⟨_, _, hu44⟩
  omega

private lemma validV_toNat_eq {w r : ℕ} {z : ℤ × ℤ}
    (hz : 1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (2 * r + 2 : ℤ)) :
    validV w r (z.1.toNat, z.2.toNat) ∧ vToZ (z.1.toNat, z.2.toNat) = z := by
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  ext <;> simp [vToZ] <;> omega

private noncomputable def lexMinArmPath {w r : ℕ} (a : CellColouring w r) : Option (List Vertex) := by
  classical
  exact if h : armTrue a then some (Classical.choose (exists_lexMin_armPath h)) else none

private noncomputable def armPathCoords {w r : ℕ} (a : CellColouring w r) : Option (Fin w × List Dir) := by
  classical
  exact match lexMinArmPath a with
  | none => none
  | some γ =>
    if h : isArmPath a γ then
      let hne := h.1
      let u0 := γ.head hne
      let hv := (h.2.1 u0 (List.head_mem hne)).1
      some (⟨u0.1 - 1, by rcases hv with ⟨h1, h2, _⟩; omega⟩, stepsOf γ)
    else none

private lemma armPathCoords_some_of_armTrue {w r : ℕ} {a : CellColouring w r} (h : armTrue a) :
    ∃ x0 ds, armPathCoords a = some (x0, ds) := by
  let γ := Classical.choose (exists_lexMin_armPath h)
  have hlex : lexMinArmPath a = some γ := by
    simp [lexMinArmPath, h, γ]
  have hspec := Classical.choose_spec (exists_lexMin_armPath h)
  have harm : isArmPath a γ := hspec.1
  have hv := (harm.2.1 (γ.head harm.1) (List.head_mem harm.1)).1
  let x0 : Fin w := ⟨(γ.head harm.1).1 - 1, by rcases hv with ⟨h1, h2, _⟩; omega⟩
  refine ⟨x0, stepsOf γ, ?_⟩
  simp [armPathCoords, hlex, harm, x0]

private lemma armPathCoords_spec {w r : ℕ} {a : CellColouring w r} {x0 : Fin w} {ds : List Dir}
    (h : armPathCoords a = some (x0, ds)) :
    ∃ γ : List Vertex,
      isArmPath a γ ∧
      (∀ γ', isArmPath a γ' → γ.length ≤ γ'.length) ∧
      (∀ γ', isArmPath a γ' → γ'.length = γ.length → ¬ listLtN γ' γ) ∧
      γ.Nodup ∧
      stepsOf γ = ds ∧
      γ.length = ds.length + 1 ∧
      r ≤ ds.length ∧
      ds.length < w * (2 * r + 2) ∧
      walkZ ((x0.1 + 1 : ℕ), r + 1) ds = γ.map vToZ ∧
      (∀ (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < γ.length),
        2 ≤ l1DistN (γ[i]'(Nat.lt_of_lt_of_le (by omega) hj)) (γ[j]'hj)) := by
  rw [armPathCoords] at h
  by_cases ha : armTrue a
  · let γ := Classical.choose (exists_lexMin_armPath ha)
    have hlex : lexMinArmPath a = some γ := by
      simp [lexMinArmPath, ha, γ]
    rw [hlex] at h
    dsimp only at h
    have hspec := Classical.choose_spec (exists_lexMin_armPath ha)
    have harm : isArmPath a γ := hspec.1
    rw [dif_pos harm, Option.some_inj, Prod.mk.injEq] at h
    rcases h with ⟨hx0, hds⟩
    have hne := harm.1
    have hnodup := min_armPath_nodup harm hspec.2.1
    have hlen_ge := min_armPath_len_ge harm
    have hlen_le := min_armPath_len_le harm hnodup
    have hsteps_len := stepsOf_length γ hne
    have hhead_v := (harm.2.1 _ (List.head_mem hne)).1
    have hhead_y : (γ.head hne).2 = r + 1 := harm.2.2.2.1 _ (by simp [List.head?_eq_some_head hne])
    have hx0_eq : x0.1 + 1 = (γ.head hne).1 := by
      have : x0.1 = (γ.head hne).1 - 1 := congrArg Fin.val hx0 |>.symm
      rcases hhead_v with ⟨h1, _, _⟩
      omega
    have hhead_z : (((x0.1 + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ)) = vToZ (γ.head hne) := by
      simp [vToZ, hx0_eq, hhead_y]
    have hwalk : walkZ ((x0.1 + 1 : ℕ), r + 1) ds = γ.map vToZ := by
      have htmp := walkZ_stepsOf hne harm.2.2.1
      rw [← hhead_z, hds] at htmp
      simpa using htmp
    have hlen_ds : γ.length = ds.length + 1 := by rw [← hds, hsteps_len]
    exact ⟨γ, harm, hspec.2.1, hspec.2.2, hnodup, hds, hlen_ds, by omega, by omega,
      hwalk, min_armPath_chordless harm hspec.2.1⟩
  · have hlex : lexMinArmPath a = none := by simp [lexMinArmPath, ha]
    rw [hlex] at h
    simp at h

-- ============================================================
-- Section C2: Perron Check Soundness & Flip Invariance
-- ============================================================

private lemma list_any_eq_of_forall {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private lemma mem_p3List_check :
    Dir.all.all (fun d0 =>
      Dir.all.all (fun d1 =>
        Dir.all.all (fun d2 =>
          cond (!hasSFirstList [d0, d1, d2] && isChordless [d0, d1, d2])
            (let rw := revWalkN (10, 10) [(10, 10)] [d0, d1, d2]
             p3List.contains (decide (Dir.N ∈ [d0, d1, d2]), dirCode [d0, d1, d2], (rw.1, rw.2.1), rw.2.2))
            true))) = true := by
  decide

private lemma mem_p3List_of_valid : ∀ d0 d1 d2 : Dir,
    hasSFirstList [d0, d1, d2] = false → isChordless [d0, d1, d2] = true →
    (let rw := revWalkN (10, 10) [(10, 10)] [d0, d1, d2]
     (decide (Dir.N ∈ [d0, d1, d2]), dirCode [d0, d1, d2], (rw.1, rw.2.1), rw.2.2) ∈ p3List) := by
  intro d0 d1 d2 hsf hch
  have h := List.all_eq_true.mp mem_p3List_check d0 (Dir.mem_all d0)
  have h1 := List.all_eq_true.mp h d1 (Dir.mem_all d1)
  have h2 := List.all_eq_true.mp h1 d2 (Dir.mem_all d2)
  simp only [hsf, hch, Bool.not_false, Bool.and_self, cond_true, List.contains_eq_mem,
    decide_eq_true_eq] at h2
  exact h2

private lemma patList_eq_map_finRange :
    patList = (List.finRange 30).map patArr := by
  decide

private def firesList (pat : Pat) (ext : List Dir) : Bool :=
  let L := pat.steps.length
  let a := pat.ep - L
  decide (pat.ep ≤ 10) &&
  decide (L ≤ pat.ep) &&
  decide ((ext.drop a).take L = pat.steps) &&
  !(pat.forbids.any fun fb =>
    decide (fb.1 + fb.2.length ≤ 10) &&
    decide ((ext.drop fb.1).take fb.2.length = fb.2))

private def stepPatList (ext : List Dir) (acc : ℕ × ℕ) (pat : Pat) : ℕ × ℕ :=
  if firesList pat ext then (acc.1 * (2 ^ pat.blk.length - 1), acc.2 * 2 ^ pat.blk.length) else acc

private def edgeNumDenList (ext : List Dir) : ℕ × ℕ :=
  patList.foldl (stepPatList ext) (1, 2)

private lemma firesList_eq_firesCode {pat : Pat} (hpat : checkPatValid pat = true)
    {ext : List Dir} (hext : ext.length = 10) :
    firesList pat ext = firesCode pat.pc (dirCode ext) := by
  simp only [checkPatValid, Bool.and_eq_true, decide_eq_true_eq] at hpat
  rcases hpat with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hLep⟩, hep10⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hfb⟩, hpc⟩
  rw [firesList, firesCode, hpc]
  dsimp only
  simp only [hep10, decide_true, Bool.true_and, hLep]
  have hmain : decide ((ext.drop (pat.ep - pat.steps.length)).take pat.steps.length = pat.steps) =
      Nat.beq ((dirCode ext / 4 ^ (10 - pat.ep)) % 4 ^ pat.steps.length) (dirCode pat.steps) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Nat.beq_eq]
    have hslice := dirCode_slice ext (pat.ep - pat.steps.length) pat.steps.length (by omega)
    rw [hext, show (pat.ep - pat.steps.length) + pat.steps.length = pat.ep by omega] at hslice
    rw [hslice]
    constructor
    · intro h; rw [h]
    · intro hc
      apply dirCode_inj
      · simp; omega
      · exact hc
  rw [hmain]
  congr 2
  rw [List.any_map]
  apply list_any_eq_of_forall
  intro fb hf
  have hfb10 : fb.1 + fb.2.length ≤ 10 := by
    have := List.all_eq_true.mp hfb fb hf
    simpa using this
  simp only [hfb10, decide_true, Bool.true_and, Function.comp_apply]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Nat.beq_eq]
  have hslice := dirCode_slice ext fb.1 fb.2.length (by omega)
  rw [hext] at hslice
  rw [hslice]
  constructor
  · intro h; rw [h]
  · intro hc
    apply dirCode_inj
    · simp; omega
    · exact hc

private lemma edgeNumDenList_eq_ewSlow (hc : ∀ p : Fin 30, checkPatValid (patArr p) = true)
    {ext : List Dir} (hext : ext.length = 10) :
    edgeNumDenList ext = ewSlow (dirCode ext) := by
  rw [edgeNumDenList, ewSlow, patCodeList, List.foldl_map]
  suffices h : ∀ (l : List Pat) (_hl : ∀ pat ∈ l, checkPatValid pat = true) (acc : ℕ × ℕ),
      l.foldl (stepPatList ext) acc =
        l.foldl (fun acc pat => stepPatCode (dirCode ext) acc pat.pc) acc by
    apply h
    intro pat hpat
    rw [patList_eq_map_finRange, List.mem_map] at hpat
    rcases hpat with ⟨p, _, rfl⟩
    exact hc p
  intro l hl acc
  induction l generalizing acc with
  | nil => simp
  | cons pat rest ih =>
    simp only [List.foldl_cons, stepPatList, stepPatCode]
    have hpat : checkPatValid pat = true := hl pat (by simp)
    have hvalid_pc := hpat
    simp only [checkPatValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid_pc
    have hblk : pat.pc.blkLen = pat.blk.length := by rw [hvalid_pc.2]
    rw [firesList_eq_firesCode hpat hext, hblk]
    exact ih (fun q hq => hl q (by simp [hq])) _

private lemma dir_list_flip_involutive (l : List Dir) :
    (l.map Dir.flip).map Dir.flip = l := by
  induction l with
  | nil => rfl
  | cons d ds ih => simp [Dir.flip_flip, ih]

private lemma list_slice_flip (ext : List Dir) (a len : ℕ) :
    ((ext.map Dir.flip).drop a).take len = ((ext.drop a).take len).map Dir.flip := by
  rw [← List.map_drop, ← List.map_take]

private lemma list_map_flip_eq_iff (l1 l2 : List Dir) :
    l1.map Dir.flip = l2.map Dir.flip ↔ l1 = l2 := by
  constructor
  · intro h
    have h1 := congrArg (List.map Dir.flip) h
    rw [dir_list_flip_involutive, dir_list_flip_involutive] at h1
    exact h1
  · intro h; rw [h]

private lemma firesList_flip (p1 p2 : Pat)
    (hsteps : p2.steps = p1.steps.map Dir.flip)
    (hep : p2.ep = p1.ep)
    (hfb : p2.forbids = p1.forbids.map (fun fb => (fb.1, fb.2.map Dir.flip)))
    (ext : List Dir) :
    firesList p2 (ext.map Dir.flip) = firesList p1 ext := by
  rw [firesList, firesList]
  have hL : p2.steps.length = p1.steps.length := by rw [hsteps, List.length_map]
  rw [hL, hep, hsteps, list_slice_flip]
  simp only [list_map_flip_eq_iff]
  congr 2
  rw [hfb, List.any_map]
  apply list_any_eq_of_forall
  intro fb _
  simp only [Function.comp_apply, List.length_map, list_slice_flip, list_map_flip_eq_iff]

private lemma stepPatList_swap (ext : List Dir) (p1 p2 : Pat)
    (h12 : firesList p2 (ext.map Dir.flip) = firesList p1 ext)
    (h21 : firesList p1 (ext.map Dir.flip) = firesList p2 ext)
    (hblk : p2.blk.length = p1.blk.length)
    (acc : ℕ × ℕ) :
    (stepPatList (ext.map Dir.flip) (stepPatList (ext.map Dir.flip) acc p1) p2) =
      (stepPatList ext (stepPatList ext acc p1) p2) := by
  simp only [stepPatList, h12, h21, hblk]
  by_cases c1 : firesList p1 ext = true <;> by_cases c2 : firesList p2 ext = true
  · simp only [c1, c2, ↓reduceIte]
  · simp [c1, c2]
  · simp [c1, c2]
  · simp [c1, c2]

private lemma foldl_pairs_flip (ext : List Dir) : ∀ (l : List Pat)
    (_hp : checkPairsFlip l = true) (acc : ℕ × ℕ),
    l.foldl (stepPatList (ext.map Dir.flip)) acc = l.foldl (stepPatList ext) acc
  | [], _, acc => by simp
  | [_], hp, _ => by simp [checkPairsFlip] at hp
  | p1 :: p2 :: rest, hp, acc => by
    simp only [checkPairsFlip, Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with ⟨⟨⟨⟨hsteps, hep⟩, hblk⟩, hfb⟩, hrest⟩
    have hsteps' : p1.steps = p2.steps.map Dir.flip := by
      rw [hsteps, dir_list_flip_involutive]
    have hfb' : p1.forbids = p2.forbids.map (fun fb => (fb.1, fb.2.map Dir.flip)) := by
      rw [hfb]
      symm
      induction p1.forbids with
      | nil => rfl
      | cons fb fbs ihf =>
        simp only [List.map_cons, ihf]
        congr 1
        exact Prod.ext rfl (dir_list_flip_involutive fb.2)
    have h12 := firesList_flip p1 p2 hsteps hep hfb ext
    have h21 := firesList_flip p2 p1 hsteps' hep.symm hfb' ext
    simp only [List.foldl_cons]
    rw [stepPatList_swap ext p1 p2 h12 h21 hblk acc]
    exact foldl_pairs_flip ext rest hrest _

private lemma edgeNumDenList_flip (ext : List Dir) :
    edgeNumDenList (ext.map Dir.flip) = edgeNumDenList ext :=
  foldl_pairs_flip ext patList t_pairs_flip (1, 2)

private lemma hasSFirst9_go_shift : ∀ (k m c hi : ℕ), k ≤ m →
    hasSFirst9.go (hi * 4 ^ m + c) k = hasSFirst9.go c k
  | 0, _, _, _, _ => by simp [hasSFirst9.go]
  | k + 1, m, c, hi, hk => by
    have ih := hasSFirst9_go_shift k m c hi (by omega)
    simp only [hasSFirst9.go]
    have hm : 4 ^ m = 4 * 4 ^ (m - k - 1) * 4 ^ k := by
      rw [mul_assoc, ← pow_add, ← pow_succ']
      congr 1; omega
    have hdiv : (hi * 4 ^ m + c) / 4 ^ k = (hi * 4 ^ (m - k - 1)) * 4 + c / 4 ^ k := by
      rw [hm]
      have hpos : 0 < 4 ^ k := by positivity
      calc (hi * (4 * 4 ^ (m - k - 1) * 4 ^ k) + c) / 4 ^ k
          = (c + (hi * 4 * 4 ^ (m - k - 1)) * 4 ^ k) / 4 ^ k := by ring_nf
        _ = c / 4 ^ k + hi * 4 * 4 ^ (m - k - 1) := Nat.add_mul_div_right _ _ hpos
        _ = (hi * 4 ^ (m - k - 1)) * 4 + c / 4 ^ k := by ring
    have hmod : ((hi * 4 ^ m + c) / 4 ^ k) % 4 = (c / 4 ^ k) % 4 := by
      rw [hdiv, add_comm, Nat.add_mul_mod_self_right]
    rw [hmod, ih]

private lemma hasSFirst9_go_dirCode : ∀ (ds : List Dir),
    hasSFirst9.go (dirCode ds) ds.length = hasSFirstList ds
  | [] => by simp [hasSFirst9.go, hasSFirstList]
  | d :: ds => by
    rw [List.length_cons, dirCode_cons]
    simp only [hasSFirst9.go]
    have hlt := dirCode_lt ds
    have hpos : 0 < 4 ^ ds.length := by positivity
    have hdlt : d.toNat < 4 := by cases d <;> decide
    have hq : (d.toNat * 4 ^ ds.length + dirCode ds) / 4 ^ ds.length = d.toNat := by
      rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
    have hmod : ((d.toNat * 4 ^ ds.length + dirCode ds) / 4 ^ ds.length) % 4 = d.toNat := by
      rw [hq, Nat.mod_eq_of_lt hdlt]
    rw [hmod]
    have hshift : hasSFirst9.go (d.toNat * 4 ^ ds.length + dirCode ds) ds.length =
        hasSFirst9.go (dirCode ds) ds.length :=
      hasSFirst9_go_shift ds.length ds.length (dirCode ds) d.toNat le_rfl
    rw [hshift, hasSFirst9_go_dirCode ds]
    cases d <;> simp [Dir.toNat, hasSFirstList,
      show Nat.beq 0 2 = false from rfl, show Nat.beq 0 3 = false from rfl,
      show Nat.beq 1 2 = false from rfl, show Nat.beq 1 3 = false from rfl,
      show Nat.beq 3 2 = false from rfl]

private lemma hasSFirst9_dirCode {s : List Dir} (hs : s.length = 9) :
    hasSFirst9 (dirCode s) = hasSFirstList s := by
  rw [hasSFirst9, ← hs, hasSFirst9_go_dirCode]

private lemma flipCode9_go_dirCode (ds : List Dir) :
    flipCode9.go ds.length (dirCode ds) = dirCode (ds.map Dir.flip) := by
  induction ds using List.reverseRecOn with
  | nil => simp [flipCode9.go, dirCode]
  | append_singleton pref d ih =>
    rw [List.length_append, List.length_singleton, List.map_append, List.map_singleton]
    rw [dirCode_append, dirCode_append]
    have h1 : dirCode [d] = d.toNat := by cases d <;> rfl
    have h2 : dirCode [d.flip] = d.flip.toNat := by cases d <;> rfl
    rw [List.length_singleton, pow_one, h1, h2]
    simp only [flipCode9.go]
    have hdlt : d.toNat < 4 := by cases d <;> decide
    have hmod : (dirCode pref * 4 + d.toNat) % 4 = d.toNat := by
      rw [add_comm, mul_comm (dirCode pref) 4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdlt]
    have hdiv : (dirCode pref * 4 + d.toNat) / 4 = dirCode pref := by
      rw [add_comm, mul_comm (dirCode pref) 4, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hdlt, zero_add]
    have hfd : cond (Nat.beq d.toNat 2) 3 (cond (Nat.beq d.toNat 3) 2 d.toNat) = d.flip.toNat := by
      cases d <;> decide
    rw [hmod, hdiv, hfd, ih, List.length_singleton, pow_one]

private lemma flipCode9_dirCode {s : List Dir} (hs : s.length = 9) :
    flipCode9 (dirCode s) = dirCode (s.map Dir.flip) := by
  rw [flipCode9, ← hs, flipCode9_go_dirCode]

private def vVal (s : List Dir) : ℕ :=
  vFast (canonCode9 (dirCode s))

private lemma hasSFirstList_flip_false : ∀ {s : List Dir},
    hasSFirstList s = true → hasSFirstList (s.map Dir.flip) = false
  | [], h => by simp [hasSFirstList] at h
  | .N :: _, h => by simp [hasSFirstList] at h
  | .S :: _, _ => by simp [Dir.flip, hasSFirstList]
  | .E :: ds, h => by simp only [List.map_cons, Dir.flip, hasSFirstList]; exact hasSFirstList_flip_false h
  | .W :: ds, h => by simp only [List.map_cons, Dir.flip, hasSFirstList]; exact hasSFirstList_flip_false h

private lemma flip_eq_self_of_both_false : ∀ {s : List Dir},
    hasSFirstList s = false → hasSFirstList (s.map Dir.flip) = false → s.map Dir.flip = s
  | [], _, _ => rfl
  | .N :: _, _, hf => by simp [Dir.flip, hasSFirstList] at hf
  | .S :: _, h, _ => by simp [hasSFirstList] at h
  | .E :: ds, h, hf => by
    simp only [List.map_cons, Dir.flip] at hf ⊢
    congr 1
    exact flip_eq_self_of_both_false h hf
  | .W :: ds, h, hf => by
    simp only [List.map_cons, Dir.flip] at hf ⊢
    congr 1
    exact flip_eq_self_of_both_false h hf

private lemma vVal_flip {s : List Dir} (hs : s.length = 9) :
    vVal (s.map Dir.flip) = vVal s := by
  simp only [vVal, canonCode9]
  have hs' : (s.map Dir.flip).length = 9 := by simpa using hs
  rw [hasSFirst9_dirCode hs, hasSFirst9_dirCode hs', flipCode9_dirCode hs, flipCode9_dirCode hs',
    dir_list_flip_involutive]
  by_cases h1 : hasSFirstList s = true
  · have h2 := hasSFirstList_flip_false h1
    simp [h1, h2]
  · simp only [Bool.not_eq_true] at h1
    by_cases h2 : hasSFirstList (s.map Dir.flip) = true
    · simp [h1, h2]
    · simp only [Bool.not_eq_true] at h2
      have heq := flip_eq_self_of_both_false h1 h2
      simp [h1, heq]

private lemma walkZ_flip (p : ℤ × ℤ) (ds : List Dir) :
    walkZ (p.1, -p.2) (ds.map Dir.flip) = (walkZ p ds).map (fun q => (q.1, -q.2)) := by
  induction ds generalizing p with
  | nil => simp [walkZ]
  | cons d rest ih =>
    simp only [List.map_cons, walkZ]
    congr 1
    have hstep : stepZ (p.1, -p.2) d.flip = ((stepZ p d).1, -(stepZ p d).2) := by
      cases d <;> simp [Dir.flip, stepZ] <;> ring
    rw [hstep]
    exact ih (stepZ p d)

private lemma isChordless_flip (ds : List Dir) :
    isChordless (ds.map Dir.flip) = isChordless ds := by
  simp only [isChordless]
  have hw := walkZ_flip (0, 0) ds
  simp only [neg_zero] at hw
  rw [hw]
  apply Bool.eq_iff_iff.mpr
  rw [isChordlessPts_iff, isChordlessPts_iff]
  have hdist : ∀ u v : ℤ × ℤ, l1DistZ (u.1, -u.2) (v.1, -v.2) = l1DistZ u v := by
    intro u v
    simp only [l1DistZ]
    congr 1
    rw [show -u.2 - -v.2 = -(u.2 - v.2) by ring, Int.natAbs_neg]
  constructor
  · intro h i j hij hj
    have := h i j hij (by simpa using hj)
    simpa [hdist] using this
  · intro h i j hij hj
    have hj' : j < (walkZ (0, 0) ds).length := by simpa using hj
    have := h i j hij hj'
    simpa [hdist] using this

private lemma dir_not_N_S_hasSFirst_append {pref : List Dir}
    (hsf : hasSFirstList pref = false) (hn : Dir.N ∉ pref) (d : Dir) :
    hasSFirstList (pref ++ [d]) = decide (d = .S) := by
  induction pref with
  | nil => cases d <;> simp [hasSFirstList]
  | cons x xs ih =>
    cases x with
    | N => simp at hn
    | S => simp [hasSFirstList] at hsf
    | E =>
      simp only [List.cons_append, hasSFirstList]
      exact ih hsf (fun h => hn (by simp [h]))
    | W =>
      simp only [List.cons_append, hasSFirstList]
      exact ih hsf (fun h => hn (by simp [h]))

private lemma hasSFirst_append_of_N_mem {pref : List Dir}
    (hsf : hasSFirstList pref = false) (hn : Dir.N ∈ pref) (d : Dir) :
    hasSFirstList (pref ++ [d]) = false := by
  induction pref with
  | nil => simp at hn
  | cons x xs ih =>
    cases x with
    | N => simp [hasSFirstList]
    | S => simp [hasSFirstList] at hsf
    | E =>
      simp only [List.cons_append, hasSFirstList]
      exact ih hsf (by simpa using hn)
    | W =>
      simp only [List.cons_append, hasSFirstList]
      exact ih hsf (by simpa using hn)

private lemma hasSFirstList_append_true : ∀ (l1 l2 : List Dir),
    hasSFirstList l1 = true → hasSFirstList (l1 ++ l2) = true
  | [], _, h => by simp [hasSFirstList] at h
  | .N :: _, _, h => by simp [hasSFirstList] at h
  | .S :: _, _, _ => by simp [hasSFirstList]
  | .E :: ds, l2, h => by simp only [List.cons_append, hasSFirstList]; exact hasSFirstList_append_true ds l2 h
  | .W :: ds, l2, h => by simp only [List.cons_append, hasSFirstList]; exact hasSFirstList_append_true ds l2 h

private lemma isChordless_take {ds : List Dir} (h : isChordless ds = true) (m : ℕ) :
    isChordless (ds.take m) = true := by
  simp only [isChordless] at h ⊢
  rw [← walkZ_take, isChordlessPts_iff]
  rw [isChordlessPts_iff] at h
  intro i j hij hj
  simp only [List.length_take] at hj
  have hj' : j < (walkZ (0, 0) ds).length := by omega
  have := h i j hij hj'
  simpa [List.getElem_take] using this

private lemma walkZ_pos_of_len_le {ds : List Dir} (h : ds.length ≤ 9) :
    ∀ p ∈ walkZ ((10 : ℤ), (10 : ℤ)) ds, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  suffices gen : ∀ (x y : ℤ) (l : List Dir), (l.length : ℤ) < x → (l.length : ℤ) < y →
      ∀ p ∈ walkZ (x, y) l, 1 ≤ p.1 ∧ 1 ≤ p.2 by
    exact gen 10 10 ds (by omega) (by omega)
  intro x y l
  induction l generalizing x y with
  | nil =>
    intro hx hy p hp
    simp only [walkZ, List.mem_singleton] at hp
    subst hp
    omega
  | cons d rest ih =>
    intro hx hy p hp
    simp only [walkZ, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [List.length_cons] at hx hy; omega
    · apply ih (stepZ (x, y) d).1 (stepZ (x, y) d).2 _ _ _ hp <;>
      · cases d <;> simp only [stepZ, List.length_cons] at * <;> omega

private lemma stepZ_to_stepN {u : ℕ × ℕ} (hu : 1 ≤ u.1 ∧ 1 ≤ u.2) (d : Dir) :
    vToZ (stepN u d.toNat) = stepZ (vToZ u) d := by
  cases d <;> simp [Dir.toNat, stepN, stepZ, vToZ] <;> omega

private lemma stepNP_eq_stepN (u : ℕ × ℕ) (d : Dir) : stepNP u d = stepN u d.toNat := by
  cases d <;> rfl

private lemma revWalkN_append_sing (cur : ℕ × ℕ) (revAcc : List (ℕ × ℕ)) (l : List Dir) (d : Dir) :
    revWalkN cur revAcc (l ++ [d]) =
      (let r := revWalkN cur revAcc l
       let nxt := stepN (r.1, r.2.1) d.toNat
       (nxt.1, nxt.2, nxt :: r.2.2)) := by
  induction l generalizing cur revAcc with
  | nil => simp [revWalkN, stepNP_eq_stepN]
  | cons y ys ih => exact ih _ _

private lemma walkZ_append_sing (p : ℤ × ℤ) (l : List Dir) (d : Dir) :
    walkZ p (l ++ [d]) =
      walkZ p l ++ [stepZ ((walkZ p l).getLast (walkZ_ne_nil p l)) d] := by
  induction l generalizing p with
  | nil => simp [walkZ]
  | cons y ys ih =>
    simp only [List.cons_append, walkZ, ih (stepZ p y)]
    have hgl : (p :: walkZ (stepZ p y) ys).getLast (walkZ_ne_nil p (y :: ys)) =
        (walkZ (stepZ p y) ys).getLast (walkZ_ne_nil (stepZ p y) ys) :=
      getLast_append_right [p] (walkZ_ne_nil (stepZ p y) ys)
    rw [hgl]

private lemma revWalkN_inv (pref : List Dir) (h : pref.length ≤ 9) :
    let rw := revWalkN (10, 10) [(10, 10)] pref
    (1 ≤ rw.1 ∧ 1 ≤ rw.2.1) ∧
    rw.2.2 ≠ [] ∧
    rw.2.2.head? = some (rw.1, rw.2.1) ∧
    rw.2.2.map vToZ = (walkZ ((10 : ℤ), (10 : ℤ)) pref).reverse := by
  induction pref using List.reverseRecOn with
  | nil => simp [revWalkN, walkZ, vToZ]
  | append_singleton xs d ih =>
    have hxs : xs.length ≤ 9 := by simp at h; omega
    rcases ih hxs with ⟨hcur, hne, hhead, hmap⟩
    have hlast_z : (walkZ ((10 : ℤ), (10 : ℤ)) xs).getLast (walkZ_ne_nil (10, 10) xs) =
        vToZ ((revWalkN (10, 10) [(10, 10)] xs).1, (revWalkN (10, 10) [(10, 10)] xs).2.1) := by
      have hwne := walkZ_ne_nil ((10 : ℤ), (10 : ℤ)) xs
      have h1 : (walkZ ((10 : ℤ), (10 : ℤ)) xs).reverse.head? =
          some ((walkZ ((10 : ℤ), (10 : ℤ)) xs).getLast hwne) := by
        rw [List.head?_reverse, List.getLast?_eq_some_getLast hwne]
      rw [← hmap, List.head?_map, hhead] at h1
      simpa using h1.symm
    have hwalk_app : walkZ ((10 : ℤ), (10 : ℤ)) (xs ++ [d]) =
        walkZ ((10 : ℤ), (10 : ℤ)) xs ++
          [stepZ (vToZ ((revWalkN (10, 10) [(10, 10)] xs).1, (revWalkN (10, 10) [(10, 10)] xs).2.1)) d] := by
      rw [walkZ_append_sing, hlast_z]
    have hpos_nxt : 1 ≤ (stepZ (vToZ ((revWalkN (10, 10) [(10, 10)] xs).1, (revWalkN (10, 10) [(10, 10)] xs).2.1)) d).1 ∧
        1 ≤ (stepZ (vToZ ((revWalkN (10, 10) [(10, 10)] xs).1, (revWalkN (10, 10) [(10, 10)] xs).2.1)) d).2 := by
      apply walkZ_pos_of_len_le h
      rw [hwalk_app]
      simp
    rw [revWalkN_append_sing]
    dsimp only
    have hz_eq := stepZ_to_stepN
      (u := ((revWalkN (10, 10) [(10, 10)] xs).1, (revWalkN (10, 10) [(10, 10)] xs).2.1)) hcur d
    rw [← hz_eq] at hpos_nxt
    simp only [vToZ] at hpos_nxt
    refine ⟨⟨by omega, by omega⟩, by simp, rfl, ?_⟩
    · rw [List.map_cons, hz_eq, hwalk_app, List.reverse_append, List.reverse_singleton,
        List.singleton_append, hmap]

private lemma noChordN_eq (nxt : ℕ × ℕ) (ptsN : List (ℕ × ℕ)) :
    noChordN nxt ptsN = noChordFrom (vToZ nxt) (ptsN.map vToZ) := by
  induction ptsN with
  | nil => simp [noChordN, noChordFrom]
  | cons q rest ih =>
    simp only [noChordN, List.map_cons, noChordFrom, ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.ble_eq, decide_eq_true_eq, l1DistZ, absDiff, vToZ, int_natAbs_sub]
    split_ifs <;> omega

private lemma isChordless_append_sing {ds : List Dir} (hchord : isChordless ds = true)
    (hle : ds.length ≤ 9) (d : Dir) :
    let rw := revWalkN (10, 10) [(10, 10)] ds
    noChordN (stepN (rw.1, rw.2.1) d.toNat) rw.2.2.tail = isChordless (ds ++ [d]) := by
  intro rw
  have hinv := revWalkN_inv ds hle
  rcases hinv with ⟨hcur, _, hhead, hmap⟩
  rw [noChordN_eq, stepZ_to_stepN hcur d]
  have htail_map : rw.2.2.tail.map vToZ = (walkZ ((10 : ℤ), (10 : ℤ)) ds).dropLast.reverse := by
    have hw_rev : ∀ l : List (ℤ × ℤ), l.reverse.tail = l.dropLast.reverse := by
      intro l
      cases l using List.reverseRecOn with
      | nil => simp
      | append_singleton ys y => simp
    rw [List.map_tail, hmap, hw_rev]
  rw [htail_map]
  have hlast_z : (walkZ ((10 : ℤ), (10 : ℤ)) ds).getLast (walkZ_ne_nil (10, 10) ds) = vToZ (rw.1, rw.2.1) := by
    have hwne := walkZ_ne_nil ((10 : ℤ), (10 : ℤ)) ds
    have h1 : (walkZ ((10 : ℤ), (10 : ℤ)) ds).reverse.head? =
        some ((walkZ ((10 : ℤ), (10 : ℤ)) ds).getLast hwne) := by
      rw [List.head?_reverse, List.getLast?_eq_some_getLast hwne]
    rw [← hmap, List.head?_map, hhead] at h1
    simpa using h1.symm
  have hstep_app : walkZ ((10 : ℤ), (10 : ℤ)) (ds ++ [d]) =
      walkZ ((10 : ℤ), (10 : ℤ)) ds ++ [stepZ (vToZ (rw.1, rw.2.1)) d] := by
    rw [walkZ_append_sing, hlast_z]
  have hshift_pts : walkZ ((10 : ℤ), (10 : ℤ)) ds = shiftPts (10, 10) (walkZ (0, 0) ds) := by
    simpa [add_comm] using walkZ_shift (10, 10) (0, 0) ds
  have hshift_app : walkZ ((10 : ℤ), (10 : ℤ)) (ds ++ [d]) =
      shiftPts (10, 10) (walkZ (0, 0) (ds ++ [d])) := by
    simpa [add_comm] using walkZ_shift (10, 10) (0, 0) (ds ++ [d])
  apply Bool.eq_iff_iff.mpr
  rw [noChordFrom_iff, isChordless, ← isChordlessPts_shift (10, 10), ← hshift_app, isChordlessPts_iff]
  have hchord_10 : isChordlessPts (walkZ ((10 : ℤ), (10 : ℤ)) ds) = true := by
    rw [hshift_pts, isChordlessPts_shift]
    exact hchord
  rw [isChordlessPts_iff] at hchord_10
  rw [hstep_app]
  set pts := walkZ ((10 : ℤ), (10 : ℤ)) ds
  have hpts_len : 1 ≤ pts.length := by simp [pts, walkZ_length]
  constructor
  · intro h i j hij hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < pts.length
    · have hi' : i < pts.length := by omega
      simpa [List.getElem_append_left hi', List.getElem_append_left hlt] using hchord_10 i j hij hlt
    · have hj_eq : j = pts.length := by omega
      subst hj_eq
      have hi' : i < pts.length - 1 := by omega
      have hmem : pts[i]'(by omega) ∈ pts.dropLast.reverse := by
        rw [List.mem_reverse, List.mem_iff_getElem]
        refine ⟨i, by simp [List.length_dropLast]; omega, by simp [List.getElem_dropLast]⟩
      have hd := h (pts[i]'(by omega)) hmem
      have hi1 : i < pts.length := by omega
      rw [List.getElem_append_left hi1, List.getElem_append_right (le_refl _)]
      simpa [l1DistZ_comm] using hd
  · intro h q hq
    rw [List.mem_reverse] at hq
    rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
    simp only [List.length_dropLast] at hi
    rw [List.getElem_dropLast]
    have hd := h i pts.length (by omega) (by simp)
    have hi1 : i < pts.length := by omega
    rw [List.getElem_append_left hi1, List.getElem_append_right (le_refl _)] at hd
    simpa [l1DistZ_comm] using hd

private lemma checkCanon_sound : ∀ (k : ℕ) (pref : List Dir)
    (_hlen : pref.length + k = 9)
    (_hsf : hasSFirstList pref = false)
    (_hchord : isChordless pref = true),
    let rw := revWalkN (10, 10) [(10, 10)] pref
    checkCanon k (decide (Dir.N ∈ pref)) (dirCode pref) (rw.1, rw.2.1) rw.2.2 = true →
    ∀ (s : List Dir), s.length = 9 → s.take pref.length = pref →
      hasSFirstList s = false → isChordless s = true →
      checkLeaf (dirCode s)
        ((revWalkN (10, 10) [(10, 10)] s).1, (revWalkN (10, 10) [(10, 10)] s).2.1)
        (revWalkN (10, 10) [(10, 10)] s).2.2.tail = true
  | 0, pref, hlen, _, _, hchk, s, hs9, htake, _, _ => by
    have hp9 : pref.length = 9 := by omega
    have hsp : s = pref := by
      have : s.take 9 = s := List.take_of_length_le (by omega)
      rw [← hp9, htake] at this
      exact this.symm
    subst hsp
    simpa [checkCanon] using hchk
  | k + 1, pref, hlen, hsf, hchord, hchk, s, hs9, htake, hsf_s, hchord_s => by
    simp only [checkCanon, checkStep, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    have hlt : pref.length < s.length := by omega
    let d := s[pref.length]'hlt
    have htake1 : s.take (pref.length + 1) = pref ++ [d] := by
      rw [List.take_succ_eq_append_getElem hlt, htake]
    have hchord_p1 : isChordless (pref ++ [d]) = true := by
      rw [← htake1]
      exact isChordless_take hchord_s (pref.length + 1)
    have hnoChord : noChordN
        (stepN ((revWalkN (10, 10) [(10, 10)] pref).1, (revWalkN (10, 10) [(10, 10)] pref).2.1) d.toNat)
        (revWalkN (10, 10) [(10, 10)] pref).2.2.tail = true := by
      rw [isChordless_append_sing hchord (by omega) d]
      exact hchord_p1
    have hchk_next :
        let rw1 := revWalkN (10, 10) [(10, 10)] (pref ++ [d])
        checkCanon k (decide (Dir.N ∈ pref ++ [d])) (dirCode (pref ++ [d])) (rw1.1, rw1.2.1) rw1.2.2 = true := by
      have hstep_rev : revWalkN (10, 10) [(10, 10)] (pref ++ [d]) =
          (let r := revWalkN (10, 10) [(10, 10)] pref
           let nxt := stepN (r.1, r.2.1) d.toNat
           (nxt.1, nxt.2, nxt :: r.2.2)) :=
        revWalkN_append_sing (10, 10) [(10, 10)] pref d
      have hcode_app : dirCode (pref ++ [d]) = dirCode pref * 4 + d.toNat := by
        rw [dirCode_append, List.length_singleton, pow_one]
        have hd : dirCode [d] = d.toNat := by cases d <;> rfl
        rw [hd]
      have hseen : decide (Dir.N ∈ pref ++ [d]) = (decide (Dir.N ∈ pref) || Nat.beq d.toNat 2) := by
        cases d <;> simp [Dir.toNat]
      rw [hstep_rev, hcode_app, hseen]
      cases hd : d with
      | E =>
        have hnc0 : noChordN (stepN ((revWalkN (10, 10) [(10, 10)] pref).1, (revWalkN (10, 10) [(10, 10)] pref).2.1) 0)
            (revWalkN (10, 10) [(10, 10)] pref).2.2.tail = true := by
          simpa [hd, Dir.toNat] using hnoChord
        simpa [Dir.toNat, hnc0] using h0
      | W =>
        have hnc1 : noChordN (stepN ((revWalkN (10, 10) [(10, 10)] pref).1, (revWalkN (10, 10) [(10, 10)] pref).2.1) 1)
            (revWalkN (10, 10) [(10, 10)] pref).2.2.tail = true := by
          simpa [hd, Dir.toNat] using hnoChord
        simpa [Dir.toNat, hnc1] using h1
      | N =>
        have hnc2 : noChordN (stepN ((revWalkN (10, 10) [(10, 10)] pref).1, (revWalkN (10, 10) [(10, 10)] pref).2.1) 2)
            (revWalkN (10, 10) [(10, 10)] pref).2.2.tail = true := by
          simpa [hd, Dir.toNat] using hnoChord
        simpa [Dir.toNat, hnc2] using h2
      | S =>
        have hN : Dir.N ∈ pref := by
          by_contra hnot
          have hsf1 : hasSFirstList (pref ++ [.S]) = true := by
            rw [dir_not_N_S_hasSFirst_append hsf hnot .S]; rfl
          have hsf_s' := hasSFirstList_append_true (pref ++ [.S]) (s.drop (pref.length + 1)) hsf1
          rw [← hd, ← htake1, List.take_append_drop] at hsf_s'
          rw [hsf_s'] at hsf_s
          simp at hsf_s
        have hnc3 : noChordN (stepN ((revWalkN (10, 10) [(10, 10)] pref).1, (revWalkN (10, 10) [(10, 10)] pref).2.1) 3)
            (revWalkN (10, 10) [(10, 10)] pref).2.2.tail = true := by
          simpa [hd, Dir.toNat] using hnoChord
        simpa [Dir.toNat, hN, hnc3] using h3
    have hsf_p1 : hasSFirstList (pref ++ [d]) = false := by
      by_cases hN : Dir.N ∈ pref
      · exact hasSFirst_append_of_N_mem hsf hN d
      · by_cases hdS : d = .S
        · exfalso
          have hsf1 : hasSFirstList (pref ++ [.S]) = true := by
            rw [dir_not_N_S_hasSFirst_append hsf hN .S]; rfl
          have hsf_s' := hasSFirstList_append_true (pref ++ [.S]) (s.drop (pref.length + 1)) hsf1
          rw [← hdS, ← htake1, List.take_append_drop] at hsf_s'
          rw [hsf_s'] at hsf_s
          simp at hsf_s
        · rw [dir_not_N_S_hasSFirst_append hsf hN d]
          simp [hdS]
    exact checkCanon_sound k (pref ++ [d]) (by simp; omega) hsf_p1 hchord_p1 hchk_next
      s hs9 (by simpa using htake1) hsf_s hchord_s

private def perronStepDir (s : List Dir) (d : Dir) (st : Bool × ℕ) : Bool × ℕ :=
  if isChordless (s ++ [d]) then
    let p := edgeNumDenList (s ++ [d])
    (st.1 && Nat.beq (32 % p.2) 0, st.2 + ((32 / p.2) * p.1) * vVal ((s ++ [d]).tail))
  else st

private lemma perron_canon_bound (hc : PerronChecks) {s : List Dir}
    (hs9 : s.length = 9) (hsf : hasSFirstList s = false) (hchord : isChordless s = true) :
    500 ≤ vVal s ∧ vVal s ≤ 7000 ∧
    (∀ d : Dir, isChordless (s ++ [d]) = true →
      (edgeNumDenList (s ++ [d])).2 ∣ 32 ∧ 0 < (edgeNumDenList (s ++ [d])).2) ∧
    1000 * (Dir.all.map fun d =>
      if isChordless (s ++ [d]) then
        let p := edgeNumDenList (s ++ [d])
        ((32 / p.2) * p.1) * vVal ((s ++ [d]).tail)
      else 0).sum ≤ 999 * 32 * vVal s := by
  have hs3 : 3 ≤ s.length := by omega
  let pref := s.take 3
  have hpref_len : pref.length = 3 := by simp [pref]; omega
  have hpref_eq : pref = [s[0]'(by omega), s[1]'(by omega), s[2]'(by omega)] := by
    have : s = s[0]'(by omega) :: s[1]'(by omega) :: s[2]'(by omega) :: s.drop 3 := by
      cases s with
      | nil => simp at hs9
      | cons a s1 => cases s1 with
        | nil => simp at hs9
        | cons b s2 => cases s2 with
          | nil => simp at hs9
          | cons c s3 => rfl
    dsimp only [pref]
    conv_lhs => rw [this]
    rfl
  have hpref_sf : hasSFirstList pref = false := by
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    have hsf_s := hasSFirstList_append_true pref (s.drop 3) htr
    simp only [pref, List.take_append_drop] at hsf_s
    rw [hsf_s] at hsf; simp at hsf
  have hpref_ch : isChordless pref = true := isChordless_take hchord 3
  have hmem := mem_p3List_of_valid (s[0]'(by omega)) (s[1]'(by omega)) (s[2]'(by omega))
    (by rwa [← hpref_eq]) (by rwa [← hpref_eq])
  rw [← hpref_eq] at hmem
  have hchk_pref := List.all_eq_true.mp hc.perron_p3List _ hmem
  dsimp only at hchk_pref
  have hleaf := checkCanon_sound 6 pref (by omega) hpref_sf hpref_ch hchk_pref
    s hs9 (by simp [pref]) hsf hchord
  simp only [checkLeaf, Bool.and_eq_true, Nat.ble_eq] at hleaf
  rcases hleaf with ⟨⟨hvs_lo, hvs_hi⟩, hres⟩
  have hv_canon : vVal s = vFast (dirCode s) := by
    simp only [vVal, canonCode9, hasSFirst9_dirCode hs9, hsf, cond_false]
  rw [← hv_canon] at hvs_lo hvs_hi hres
  have hstep_eq : ∀ (d : Dir) (st : Bool × ℕ),
      (bif noChordN (stepN ((revWalkN (10, 10) [(10, 10)] s).1, (revWalkN (10, 10) [(10, 10)] s).2.1) d.toNat)
          (revWalkN (10, 10) [(10, 10)] s).2.2.tail then
        (st.1 && (32 % (ewFastPair (dirCode s * 4 + d.toNat)).2).beq 0,
         st.2 + 32 / (ewFastPair (dirCode s * 4 + d.toNat)).2 * (ewFastPair (dirCode s * 4 + d.toNat)).1 *
           vFast (canonCode9 ((dirCode s * 4 + d.toNat) % 262144)))
       else st) = perronStepDir s d st := by
    intro d st
    dsimp only [perronStepDir]
    rw [isChordless_append_sing hchord (by omega) d]
    by_cases hch : isChordless (s ++ [d]) = true
    · simp only [hch, cond_true, ↓reduceIte]
      have hcode : dirCode s * 4 + d.toNat = dirCode (s ++ [d]) := by
        rw [dirCode_append, List.length_singleton, pow_one]
        have hd : dirCode [d] = d.toNat := by cases d <;> rfl
        rw [hd]
      have hew : ewFastPair (dirCode (s ++ [d])) = edgeNumDenList (s ++ [d]) := by
        rw [ewFastPair_eq_ewSlow, edgeNumDenList_eq_ewSlow hc.pats_valid (by simp [hs9])]
      have htail : (dirCode (s ++ [d])) % 262144 = dirCode ((s ++ [d]).tail) := by
        have hslice := dirCode_slice (s ++ [d]) 1 9 (by simp [hs9])
        have hlen10 : (s ++ [d]).length = 10 := by simp [hs9]
        rw [hlen10] at hslice
        have htake9 : (s ++ [d]).tail.take 9 = (s ++ [d]).tail :=
          List.take_of_length_le (by simp [hs9])
        simpa [List.drop_one, htake9] using hslice
      rw [hcode, hew, htail]
      rfl
    · simp only [hch, cond_false, Bool.false_eq_true, ↓reduceIte]
  have e0 : (bif noChordN (stepN ((revWalkN (10, 10) [(10, 10)] s).1, (revWalkN (10, 10) [(10, 10)] s).2.1) 0)
          (revWalkN (10, 10) [(10, 10)] s).2.2.tail then
        (true && (32 % (ewFastPair (dirCode s * 4 + 0)).2).beq 0,
         0 + 32 / (ewFastPair (dirCode s * 4 + 0)).2 * (ewFastPair (dirCode s * 4 + 0)).1 *
           vFast (canonCode9 ((dirCode s * 4 + 0) % 262144)))
       else (true, 0)) = perronStepDir s .E (true, 0) := by
    simpa [Dir.toNat] using hstep_eq .E (true, 0)
  have e1 := fun st => hstep_eq .W st
  have e2 := fun st => hstep_eq .N st
  have e3 := fun st => hstep_eq .S st
  simp only [Dir.toNat] at e1 e2 e3
  rw [e0, e1, e2, e3] at hres
  have hstep_b : ∀ (st : Bool × ℕ) (d : Dir),
      (perronStepDir s d st).1 =
        (st.1 && if isChordless (s ++ [d]) then Nat.beq (32 % (edgeNumDenList (s ++ [d])).2) 0 else true) := by
    intro st d; simp only [perronStepDir]; split_ifs <;> simp
  have hstep_n : ∀ (st : Bool × ℕ) (d : Dir),
      (perronStepDir s d st).2 =
        st.2 + (if isChordless (s ++ [d]) then
          ((32 / (edgeNumDenList (s ++ [d])).2) * (edgeNumDenList (s ++ [d])).1) * vVal ((s ++ [d]).tail) else 0) := by
    intro st d; simp only [perronStepDir]; split_ifs <;> simp
  rcases hres with ⟨hb_all, hn_le⟩
  rw [hstep_b, hstep_b, hstep_b, hstep_b] at hb_all
  simp only [Bool.and_eq_true] at hb_all
  rw [hstep_n, hstep_n, hstep_n, hstep_n] at hn_le
  refine ⟨hvs_lo, hvs_hi, ?_, ?_⟩
  · intro d hch
    have hmod : Nat.beq (32 % (edgeNumDenList (s ++ [d])).2) 0 = true := by
      cases d
      · simpa [hch] using hb_all.1.1.1.2
      · simpa [hch] using hb_all.1.1.2
      · simpa [hch] using hb_all.1.2
      · simpa [hch] using hb_all.2
    rw [Nat.beq_eq] at hmod
    have hpos : 0 < (edgeNumDenList (s ++ [d])).2 := by
      by_contra h0
      have hz : (edgeNumDenList (s ++ [d])).2 = 0 := by omega
      rw [hz] at hmod; simp at hmod
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, hpos⟩
  · simp only [Dir.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega

private lemma perron_any_bound (hc : PerronChecks) {s : List Dir}
    (hs9 : s.length = 9) (hchord : isChordless s = true) :
    500 ≤ vVal s ∧ vVal s ≤ 7000 ∧
    (∀ d : Dir, isChordless (s ++ [d]) = true →
      (edgeNumDenList (s ++ [d])).2 ∣ 32 ∧ 0 < (edgeNumDenList (s ++ [d])).2) ∧
    1000 * (Dir.all.map fun d =>
      if isChordless (s ++ [d]) then
        let p := edgeNumDenList (s ++ [d])
        ((32 / p.2) * p.1) * vVal ((s ++ [d]).tail)
      else 0).sum ≤ 999 * 32 * vVal s := by
  by_cases hsf : hasSFirstList s = false
  · exact perron_canon_bound hc hs9 hsf hchord
  · simp only [Bool.not_eq_false] at hsf
    let s' := s.map Dir.flip
    have hs'9 : s'.length = 9 := by simp [s', hs9]
    have hsf' : hasSFirstList s' = false := hasSFirstList_flip_false hsf
    have hch' : isChordless s' = true := by rw [← isChordless_flip] at hchord; exact hchord
    have hpb := perron_canon_bound hc hs'9 hsf' hch'
    have hv : vVal s' = vVal s := vVal_flip hs9
    have hext_eq : ∀ d : Dir, s' ++ [d.flip] = (s ++ [d]).map Dir.flip := by
      intro d; simp [s']
    have hch_d : ∀ d : Dir, isChordless (s' ++ [d.flip]) = isChordless (s ++ [d]) := by
      intro d; rw [hext_eq, isChordless_flip]
    have hed_d : ∀ d : Dir, edgeNumDenList (s' ++ [d.flip]) = edgeNumDenList (s ++ [d]) := by
      intro d; rw [hext_eq, edgeNumDenList_flip]
    have htl_v : ∀ d : Dir, vVal ((s' ++ [d.flip]).tail) = vVal ((s ++ [d]).tail) := by
      intro d
      rw [hext_eq, ← List.map_tail]
      exact vVal_flip (by simp [hs9])
    rcases hpb with ⟨hlo, hhi, hdvd, hsum⟩
    rw [hv] at hlo hhi hsum
    refine ⟨hlo, hhi, ?_, ?_⟩
    · intro d hchd
      rw [← hch_d] at hchd
      simpa [hed_d] using hdvd d.flip hchd
    · simp only [Dir.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum ⊢
      have fE := hch_d .E; have fW := hch_d .W; have fN := hch_d .N; have fS := hch_d .S
      have eE := hed_d .E; have eW := hed_d .W; have eN := hed_d .N; have eS := hed_d .S
      have vE := htl_v .E; have vW := htl_v .W; have vN := htl_v .N; have vS := htl_v .S
      simp only [Dir.flip] at fE fW fN fS eE eW eN eS vE vW vN vS
      rw [fE, fW, fN, fS, eE, eW, eN, eS, vE, vW, vN, vS] at hsum
      omega

-- ============================================================
-- Section D: Global Disjointness, Validity, and Block Blocking
-- ============================================================

private def toU? (w r : ℕ) (z : ℤ × ℤ) : Option (Fin w × Fin (2 * r + 2)) :=
  if h : 1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (2 * r + 2 : ℤ) then
    some (⟨z.1.toNat - 1, by omega⟩, ⟨z.2.toNat, by omega⟩)
  else none

private lemma toU?_inj {w r : ℕ} {z1 z2 : ℤ × ℤ} {u : Fin w × Fin (2 * r + 2)}
    (h1 : toU? w r z1 = some u) (h2 : toU? w r z2 = some u) : z1 = z2 := by
  simp only [toU?] at h1 h2
  split_ifs at h1 h2 with hb1 hb2
  rw [Option.some_inj] at h1 h2
  have eq1 : u = (⟨z1.1.toNat - 1, by omega⟩, ⟨z1.2.toNat, by omega⟩) := h1.symm
  have eq2 : u = (⟨z2.1.toNat - 1, by omega⟩, ⟨z2.2.toNat, by omega⟩) := h2.symm
  rw [eq1, Prod.mk.injEq] at eq2
  have hx : z1.1.toNat - 1 = z2.1.toNat - 1 := congrArg Fin.val eq2.1
  have hy : z1.2.toNat = z2.2.toNat := congrArg Fin.val eq2.2
  ext <;> omega

private lemma toU?_vToZ {w r : ℕ} {u : Vertex} (hu : validV w r u) :
    toU? w r (vToZ u) = some (⟨u.1 - 1, by rcases hu with ⟨_, h2, _⟩; omega⟩, ⟨u.2, hu.2.2⟩) := by
  have hb : 1 ≤ (vToZ u).1 ∧ (vToZ u).1 ≤ (w : ℤ) ∧ 0 ≤ (vToZ u).2 ∧ (vToZ u).2 < (2 * r + 2 : ℤ) := by
    rcases hu with ⟨h1, h2, h3⟩; simp [vToZ]; omega
  rw [toU?, dif_pos hb]
  simp [vToZ]

private def zListToFinset (w r : ℕ) (zs : List (ℤ × ℤ)) : Finset (Fin w × Fin (2 * r + 2)) :=
  (zs.filterMap (toU? w r)).toFinset

private lemma zListToFinset_disjoint {w r : ℕ} {zs1 zs2 : List (ℤ × ℤ)}
    (h : ∀ z ∈ zs1, z ∉ zs2) :
    Disjoint (zListToFinset w r zs1) (zListToFinset w r zs2) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  simp only [zListToFinset, List.mem_toFinset, List.mem_filterMap] at hu1 hu2
  rcases hu1 with ⟨z1, hz1, h1⟩
  rcases hu2 with ⟨z2, hz2, h2⟩
  have heq := toU?_inj h1 h2
  subst heq
  exact h z1 hz1 hz2

private lemma filterMap_toU?_length_of_valid {w r : ℕ} : ∀ (zs : List (ℤ × ℤ)),
    (∀ z ∈ zs, ∃ u : Vertex, validV w r u ∧ vToZ u = z) →
    (zs.filterMap (toU? w r)).length = zs.length
  | [], _ => rfl
  | z :: rest, hval => by
    rcases hval z (by simp) with ⟨u, hu, rfl⟩
    simp only [List.filterMap_cons, toU?_vToZ hu, List.length_cons]
    congr 1
    exact filterMap_toU?_length_of_valid rest (fun y hy => hval y (by simp [hy]))

private lemma zListToFinset_card_of_valid {w r : ℕ} {zs : List (ℤ × ℤ)}
    (hnodup : zs.Nodup)
    (hval : ∀ z ∈ zs, ∃ u : Vertex, validV w r u ∧ vToZ u = z) :
    (zListToFinset w r zs).card = zs.length := by
  have hnd : (zs.filterMap (toU? w r)).Nodup := by
    clear hval
    induction zs with
    | nil => simp
    | cons z rest ih =>
      simp only [List.nodup_cons] at hnodup
      cases htu : toU? w r z with
      | none =>
        simp only [List.filterMap_cons, htu]
        exact ih hnodup.2
      | some u =>
        simp only [List.filterMap_cons, htu, List.nodup_cons, List.mem_filterMap]
        refine ⟨?_, ih hnodup.2⟩
        rintro ⟨z', hz', htu'⟩
        have := toU?_inj htu htu'
        subst this
        exact hnodup.1 hz'
  rw [zListToFinset, List.toFinset_card_of_nodup hnd]
  exact filterMap_toU?_length_of_valid zs hval

private def pathZ (w r : ℕ) (x0 : Fin w) (ds : List Dir) : List (ℤ × ℤ) :=
  walkZ ((x0.1 + 1 : ℕ), r + 1) ds

private def pathFinset (w r : ℕ) (x0 : Fin w) (ds : List Dir) : Finset (Fin w × Fin (2 * r + 2)) :=
  zListToFinset w r (pathZ w r x0 ds)

private def blockZ (w r : ℕ) (x0 : Fin w) (ds : List Dir) (t : ℕ) (p : Fin 30) : List (ℤ × ℤ) :=
  let pat := patArr p
  let a := t + pat.ep - pat.steps.length
  let pts := pathZ w r x0 ds
  shiftPts (pts.getD a (0, 0)) pat.blk

private def blockAt (w r : ℕ) (x0 : Fin w) (ds : List Dir) (t : ℕ) (p : Fin 30) :
    Finset (Fin w × Fin (2 * r + 2)) :=
  zListToFinset w r (blockZ w r x0 ds t p)

private lemma pathZ_getD_eq {w r : ℕ} {x0 : Fin w} {ds : List Dir} {γ : List Vertex}
    (hwalk : pathZ w r x0 ds = γ.map vToZ) {k : ℕ} (hk : k < γ.length) :
    (pathZ w r x0 ds).getD k (0, 0) = vToZ (γ[k]'hk) := by
  have h1 := congrArg (fun l : List (ℤ × ℤ) => l[k]?) hwalk
  have hkm : k < (γ.map vToZ).length := by simp [hk]
  have hkp : k < (pathZ w r x0 ds).length := by rw [hwalk]; exact hkm
  rw [List.getElem?_eq_getElem hkm, List.getElem_map] at h1
  rw [List.getD_eq_getElem?_getD, h1, Option.getD_some]

private lemma matchesForbid_not_firesList {pat : Pat} (hp : checkPatValid pat = true)
    {ds : List Dir} {t a0 a_p m : ℕ}
    (ht : t + 10 ≤ ds.length)
    (ha : t + pat.ep - pat.steps.length = a0 + a_p)
    (hmatch : matchesForbid pat a_p ((ds.drop a0).take m) = true) :
    firesList pat ((ds.drop t).take 10) = false := by
  simp only [matchesForbid, List.any_eq_true] at hmatch
  rcases hmatch with ⟨fb, hfb_mem, hrest⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
  rcases hrest with ⟨hge, hc_len, hsub⟩
  simp only [List.length_take, List.length_drop] at hc_len
  have hfb10 : fb.1 + fb.2.length ≤ 10 := by
    simp only [checkPatValid, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hp.1.2 fb hfb_mem)
  have hLep : pat.steps.length ≤ pat.ep := by
    simp only [checkPatValid, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hid : a0 + (fb.1 + pat.steps.length + a_p - pat.ep) = t + fb.1 := by omega
  have hsub_len : a0 + (fb.1 + pat.steps.length + a_p - pat.ep) + fb.2.length ≤ ds.length ∧
      (fb.1 + pat.steps.length + a_p - pat.ep) + fb.2.length ≤ m := by omega
  have hdrop : (ds.drop (t + fb.1)).take fb.2.length = fb.2 := by
    rw [← hid]
    have h1 := hsub
    rw [List.drop_take, List.drop_drop, List.take_take] at h1
    have hmin : min fb.2.length (m - (fb.1 + pat.steps.length + a_p - pat.ep)) = fb.2.length := by
      omega
    rwa [hmin] at h1
  have hslice10 : (((ds.drop t).take 10).drop fb.1).take fb.2.length = fb.2 := by
    rw [List.drop_take, List.drop_drop, List.take_take]
    have hmin : min fb.2.length (10 - fb.1) = fb.2.length := by omega
    rw [hmin]
    exact hdrop
  rw [firesList]
  have hany : (pat.forbids.any fun fb =>
      decide (fb.1 + fb.2.length ≤ 10) &&
      decide ((((ds.drop t).take 10).drop fb.1).take fb.2.length = fb.2)) = true := by
    rw [List.any_eq_true]
    refine ⟨fb, hfb_mem, ?_⟩
    simp [hfb10, hslice10]
  simp [hany]

private lemma firesList_pat_slice {pat : Pat} (hp : checkPatValid pat = true)
    {ds : List Dir} {t : ℕ} (ht : t + 10 ≤ ds.length)
    (hfire : firesList pat ((ds.drop t).take 10) = true) :
    2 ≤ pat.steps.length ∧
    pat.steps.length ≤ pat.ep ∧
    pat.ep ≤ 10 ∧
    (t + pat.ep - pat.steps.length) + pat.steps.length ≤ ds.length ∧
    (ds.drop (t + pat.ep - pat.steps.length)).take pat.steps.length = pat.steps := by
  simp only [checkPatValid, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hL2 : 2 ≤ pat.steps.length := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hLep : pat.steps.length ≤ pat.ep := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hep10 : pat.ep ≤ 10 := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [firesList, Bool.and_eq_true, decide_eq_true_eq] at hfire
  have hslice := hfire.1.2
  rw [List.drop_take, List.drop_drop, List.take_take] at hslice
  have hmin : min pat.steps.length (10 - (pat.ep - pat.steps.length)) = pat.steps.length := by omega
  have hadd : t + (pat.ep - pat.steps.length) = t + pat.ep - pat.steps.length := by omega
  rw [hmin, hadd] at hslice
  exact ⟨hL2, hLep, hep10, by omega, hslice⟩

private lemma blockAt_disjoint_ordered (hc : PerronChecks) {w r : ℕ} {a : CellColouring w r}
    {x0 : Fin w} {ds : List Dir} (hcoords : armPathCoords a = some (x0, ds))
    {t1 t2 : ℕ} {p1 p2 : Fin 30}
    (ht1 : t1 + 10 ≤ ds.length) (ht2 : t2 + 10 ≤ ds.length)
    (hf1 : firesList (patArr p1) ((ds.drop t1).take 10) = true)
    (hf2 : firesList (patArr p2) ((ds.drop t2).take 10) = true)
    (hord : (t1 + (patArr p1).ep - (patArr p1).steps.length < t2 + (patArr p2).ep - (patArr p2).steps.length) ∨
      (t1 + (patArr p1).ep - (patArr p1).steps.length = t2 + (patArr p2).ep - (patArr p2).steps.length ∧ p1.1 < p2.1)) :
    Disjoint (blockAt w r x0 ds t1 p1) (blockAt w r x0 ds t2 p2) := by
  rcases armPathCoords_spec hcoords with
    ⟨γ, harm, _, _, _, hds_eq, hγ_len, _, _, hwalk, hchord⟩
  apply zListToFinset_disjoint
  intro z hz1 hz2
  simp only [blockZ, shiftPts, List.mem_map] at hz1 hz2
  rcases hz1 with ⟨b1, hb1, rfl⟩
  rcases hz2 with ⟨b2, hb2, heq_z⟩
  have hs1 := firesList_pat_slice (hc.pats_valid p1) ht1 hf1
  have hs2 := firesList_pat_slice (hc.pats_valid p2) ht2 hf2
  rcases hs1 with ⟨hL1_2, hL1_ep, hep1_10, ha1_len, hslice1⟩
  rcases hs2 with ⟨hL2_2, hL2_ep, hep2_10, ha2_len, hslice2⟩
  have ha1_ds : t1 + (patArr p1).ep - (patArr p1).steps.length ≤ ds.length := by omega
  have ha2_ds : t2 + (patArr p2).ep - (patArr p2).steps.length ≤ ds.length := by omega
  have ha1_γ : t1 + (patArr p1).ep - (patArr p1).steps.length < γ.length := by omega
  have ha2_γ : t2 + (patArr p2).ep - (patArr p2).steps.length < γ.length := by omega
  have hpts_getD1 := pathZ_getD_eq (w := w) (r := r) (x0 := x0) (ds := ds) hwalk ha1_γ
  have hpts_getD2 := pathZ_getD_eq (w := w) (r := r) (x0 := x0) (ds := ds) hwalk ha2_γ
  rw [hpts_getD1, hpts_getD2] at heq_z
  set pat1 := patArr p1
  set pat2 := patArr p2
  set L1 := pat1.steps.length
  set L2 := pat2.steps.length
  set a1 := t1 + pat1.ep - L1
  set a2 := t2 + pat2.ep - L2
  change t1 + pat1.ep - L1 ≤ ds.length at ha1_ds
  change t2 + pat2.ep - L2 ≤ ds.length at ha2_ds
  change t1 + pat1.ep - L1 + L1 ≤ ds.length at ha1_len
  change t2 + pat2.ep - L2 + L2 ≤ ds.length at ha2_len
  change t1 + pat1.ep - L1 < γ.length at ha1_γ
  change t2 + pat2.ep - L2 < γ.length at ha2_γ
  have heq_z' : (b1.1 + (vToZ (γ[a1]'ha1_γ)).1, b1.2 + (vToZ (γ[a1]'ha1_γ)).2) =
      (b2.1 + (vToZ (γ[a2]'ha2_γ)).1, b2.2 + (vToZ (γ[a2]'ha2_γ)).2) := heq_z.symm
  by_cases hfar : a1 + L1 + 1 < a2
  · have hnd := hc.no_distant p1 p2
    simp only [checkNoDistant, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hnd
    rcases hnd b1 hb1 b2 hb2 with ⟨u1, hu1, u2, hu2, hdist⟩
    rcases List.mem_iff_getElem.mp hu1 with ⟨k1, hk1, rfl⟩
    rcases List.mem_iff_getElem.mp hu2 with ⟨k2, hk2, rfl⟩
    rw [walkZ_length] at hk1 hk2
    have hk1_le : k1 ≤ L1 := by change k1 < pat1.steps.length + 1 at hk1; omega
    have hk2_le : k2 ≤ L2 := by change k2 < pat2.steps.length + 1 at hk2; omega
    have hak1_lt : a1 + k1 < γ.length := by omega
    have hak2_lt : a2 + k2 < γ.length := by omega
    have hsub1 := walkZ_subseg_vToZ hwalk hγ_len (a := a1) (len := L1) ha1_ds
    have hsub2 := walkZ_subseg_vToZ hwalk hγ_len (a := a2) (len := L2) ha2_ds
    rw [hslice1] at hsub1
    rw [hslice2] at hsub2
    have hv1 : vToZ (γ[a1 + k1]'hak1_lt) =
        ((walkZ (0, 0) (patArr p1).steps)[k1].1 + (vToZ (γ[a1]'ha1_γ)).1,
         (walkZ (0, 0) (patArr p1).steps)[k1].2 + (vToZ (γ[a1]'ha1_γ)).2) := by
      have htmp := congrArg (fun l : List (ℤ × ℤ) => l[k1]?) hsub1
      have hk1' : k1 < (shiftPts (vToZ (γ[a1]'ha1_γ)) (walkZ (0, 0) pat1.steps)).length := by
        simp [shiftPts, walkZ_length]; omega
      have hL_len : k1 < (((γ.drop a1).take (L1 + 1)).map vToZ).length := by simp; omega
      rw [List.getElem?_eq_getElem hk1', List.getElem?_eq_getElem hL_len, Option.some_inj] at htmp
      simpa [shiftPts, Nat.add_assoc, pat1] using htmp.symm
    have hv2 : vToZ (γ[a2 + k2]'hak2_lt) =
        ((walkZ (0, 0) (patArr p2).steps)[k2].1 + (vToZ (γ[a2]'ha2_γ)).1,
         (walkZ (0, 0) (patArr p2).steps)[k2].2 + (vToZ (γ[a2]'ha2_γ)).2) := by
      have htmp := congrArg (fun l : List (ℤ × ℤ) => l[k2]?) hsub2
      have hk2' : k2 < (shiftPts (vToZ (γ[a2]'ha2_γ)) (walkZ (0, 0) pat2.steps)).length := by
        simp [shiftPts, walkZ_length]; omega
      have hL_len : k2 < (((γ.drop a2).take (L2 + 1)).map vToZ).length := by simp; omega
      rw [List.getElem?_eq_getElem hk2', List.getElem?_eq_getElem hL_len, Option.some_inj] at htmp
      simpa [shiftPts, Nat.add_assoc, pat2] using htmp.symm
    have hdiff1 : (vToZ (γ[a2]'ha2_γ)).1 - (vToZ (γ[a1]'ha1_γ)).1 = b1.1 - b2.1 := by
      have := congrArg Prod.fst heq_z'; dsimp at this; omega
    have hdiff2 : (vToZ (γ[a2]'ha2_γ)).2 - (vToZ (γ[a1]'ha1_γ)).2 = b1.2 - b2.2 := by
      have := congrArg Prod.snd heq_z'; dsimp at this; omega
    have hsub_eq1 :
        ((walkZ (0, 0) (patArr p1).steps)[k1].1 + (vToZ (γ[a1]'ha1_γ)).1) -
          ((walkZ (0, 0) (patArr p2).steps)[k2].1 + (vToZ (γ[a2]'ha2_γ)).1) =
        (walkZ (0, 0) (patArr p1).steps)[k1].1 -
          ((walkZ (0, 0) (patArr p2).steps)[k2].1 + (b1.1 - b2.1)) := by omega
    have hsub_eq2 :
        ((walkZ (0, 0) (patArr p1).steps)[k1].2 + (vToZ (γ[a1]'ha1_γ)).2) -
          ((walkZ (0, 0) (patArr p2).steps)[k2].2 + (vToZ (γ[a2]'ha2_γ)).2) =
        (walkZ (0, 0) (patArr p1).steps)[k1].2 -
          ((walkZ (0, 0) (patArr p2).steps)[k2].2 + (b1.2 - b2.2)) := by omega
    have hdist_γ : l1DistN (γ[a1 + k1]'hak1_lt) (γ[a2 + k2]'hak2_lt) ≤ 1 := by
      rw [← l1DistZ_vToZ, hv1, hv2, l1DistZ, hsub_eq1, hsub_eq2]
      exact hdist
    have hch_γ := hchord (a1 + k1) (a2 + k2) (by omega) hak2_lt
    omega
  · have hle_gap : a2 ≤ a1 + L1 + 1 := by omega
    have ha1_le_a2 : a1 ≤ a2 := by rcases hord with h | ⟨h, _⟩ <;> omega
    set off := a2 - a1
    have htouch := hc.touching p1 p2
    simp only [checkTouchingPair, Bool.and_eq_true] at htouch
    rcases htouch with ⟨hokOv, hokGap⟩
    by_cases hoff_le : off ≤ L1
    · have hmem_off : off ∈ List.range (L1 + 1) := List.mem_range.mpr (by omega)
      have hrow := List.all_eq_true.mp hokOv off hmem_off
      have hnot_eq0 : ¬ (off = 0 ∧ p2.1 ≤ p1.1) := by
        rintro ⟨hoff0, hp21⟩
        rcases hord with hlt | ⟨_, h12⟩
        · change a1 < a2 at hlt; omega
        · omega
      simp only [hnot_eq0, ↓reduceIte] at hrow
      set ov := min L1 (off + L2) - off
      have hcomb_slice : ∀ (m : ℕ), m = max L1 (off + L2) →
          (ds.drop a1).take m = if off + L2 > L1 then pat1.steps ++ pat2.steps.drop ov else pat1.steps := by
        intro m hm
        split_ifs with hgt
        · have hm' : m = off + L2 := by omega
          rw [hm', show off + L2 = L1 + (off + L2 - L1) by omega,
            ← List.take_append_drop L1 ((ds.drop a1).take (L1 + (off + L2 - L1))),
            List.take_take, min_eq_left (by omega), hslice1]
          congr 1
          rw [List.drop_take, List.drop_drop]
          have : L2 - ov = off + L2 - L1 := by simp [ov]; omega
          have hadd : a1 + L1 = a2 + ov := by simp [ov, off]; omega
          rw [hadd, show off + L2 - L1 = L2 - ov by omega, ← hslice2, List.drop_take, List.drop_drop, show L1 + (L2 - ov) - L1 = L2 - ov by omega]
        · have hm' : m = L1 := by omega
          rw [hm', hslice1]
      have hov_eq : (pat1.steps.drop off).take ov = pat2.steps.take ov := by
        rw [← hslice1, ← hslice2, List.drop_take, List.drop_drop, List.take_take, List.take_take]
        have hmin1 : min ov (L1 - off) = ov := by simp [ov]; omega
        have hmin2 : min ov L2 = ov := by simp [ov]; omega
        rw [hmin1, hmin2, show a1 + off = a2 by omega]
      have hov_eq' : List.take ov (List.drop off (patArr p1).steps) = List.take ov (patArr p2).steps := hov_eq
      rw [if_neg (by simp [hov_eq'])] at hrow
      let comb := if off + L2 > L1 then pat1.steps ++ pat2.steps.drop ov else pat1.steps
      have hcomb_eq : comb = (ds.drop a1).take (max L1 (off + L2)) := (hcomb_slice _ rfl).symm
      have hch_comb : isChordlessPts (walkZ (0, 0) comb) = true := by
        have := isChordless_subseg_of_chordless harm.2.2.1 harm.1 hchord a1 (max L1 (off + L2))
          (by rw [hds_eq]; exact ha1_ds)
        rwa [isChordless, hds_eq, ← hcomb_eq] at this
      have hch_comb' : (!isChordlessPts (walkZ (0, 0) (if off + (patArr p2).steps.length > (patArr p1).steps.length then (patArr p1).steps ++ List.drop ov (patArr p2).steps else (patArr p1).steps))) = false := by
        change (!isChordlessPts (walkZ (0, 0) comb)) = false
        simp [hch_comb]
      rw [hch_comb', if_neg (by decide)] at hrow
      have hsub_c := walkZ_subseg_vToZ hwalk hγ_len (a := a1) (len := max L1 (off + L2)) ha1_ds
      rw [← hcomb_eq] at hsub_c
      have hx0_eq : (walkZ (0, 0) comb).headD (0, 0) = (0, 0) := by
        cases comb <;> simp [walkZ]
      have hxoff_eq : (walkZ (0, 0) comb).getD off (0, 0) =
          ((vToZ (γ[a2]'ha2_γ)).1 - (vToZ (γ[a1]'ha1_γ)).1,
           (vToZ (γ[a2]'ha2_γ)).2 - (vToZ (γ[a1]'ha1_γ)).2) := by
        have hlen_c : off < (walkZ (0, 0) comb).length := by
          rw [walkZ_length, hcomb_eq, List.length_take, List.length_drop]
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_c, Option.getD_some]
        have htmp := congrArg (fun l : List (ℤ × ℤ) => l[off]?) hsub_c
        have hoff_len : off < (((γ.drop a1).take (max L1 (off + L2) + 1)).map vToZ).length := by
          simp; omega
        have hoff_len' : off < (shiftPts (vToZ (γ[a1]'ha1_γ)) (walkZ (0, 0) comb)).length := by
          simpa [shiftPts] using hlen_c
        rw [List.getElem?_eq_getElem hoff_len', List.getElem?_eq_getElem hoff_len, Option.some_inj] at htmp
        simp only [shiftPts, List.getElem_map, List.getElem_take, List.getElem_drop,
          show a1 + off = a2 by omega] at htmp
        ext
        · have := congrArg Prod.fst htmp; omega
        · have := congrArg Prod.snd htmp; omega
      have hbx_any : ((shiftPts ((walkZ (0, 0) comb).headD (0, 0)) pat1.blk).any
          (fun u => (shiftPts ((walkZ (0, 0) comb).getD off (0, 0)) pat2.blk).contains u)) = true := by
        rw [List.any_eq_true]
        refine ⟨b1, by rw [hx0_eq, shiftPts, List.mem_map]; exact ⟨b1, hb1, by ext <;> simp⟩, ?_⟩
        rw [List.contains_eq_mem, decide_eq_true_eq, hxoff_eq, shiftPts, List.mem_map]
        refine ⟨b2, hb2, ?_⟩
        ext
        · have := congrArg Prod.fst heq_z'; dsimp at this ⊢; omega
        · have := congrArg Prod.snd heq_z'; dsimp at this ⊢; omega
      have hbx_any' : (!(shiftPts ((walkZ (0, 0) comb).headD (0, 0)) (patArr p1).blk).any
          (fun u => (shiftPts ((walkZ (0, 0) comb).getD off (0, 0)) (patArr p2).blk).contains u)) = false := by
        simpa using hbx_any
      change (if (!_) = true then true else matchesForbid (patArr p1) 0 comb || matchesForbid (patArr p2) off comb) = true at hrow
      rw [hbx_any', if_neg (by decide), Bool.or_eq_true] at hrow
      rcases hrow with hm1 | hm2
      · have hff := matchesForbid_not_firesList (hc.pats_valid p1) ht1 (a0 := a1) (a_p := 0)
          rfl (by rwa [← hcomb_eq])
        rw [hff] at hf1; simp at hf1
      · have hff := matchesForbid_not_firesList (hc.pats_valid p2) ht2 (a0 := a1) (a_p := off)
          (by change a2 = a1 + off; omega) (by rwa [← hcomb_eq])
        rw [hff] at hf2; simp at hf2
    · have hoff_eq : a2 = a1 + L1 + 1 := by omega
      have ha1_L1_lt : a1 + L1 < ds.length := by omega
      let d := ds[a1 + L1]'ha1_L1_lt
      have hrow := List.all_eq_true.mp hokGap d (Dir.mem_all d)
      let comb := pat1.steps ++ d :: pat2.steps
      have hcomb_eq : comb = (ds.drop a1).take (L1 + 1 + L2) := by
        dsimp only [comb]
        rw [show L1 + 1 + L2 = L1 + (1 + L2) by omega,
          ← List.take_append_drop L1 ((ds.drop a1).take (L1 + (1 + L2))),
          List.take_take, min_eq_left (by omega), hslice1]
        congr 1
        rw [List.drop_take, List.drop_drop]
        have hadd : (ds.drop (a1 + L1)).take (1 + L2) =
            ds[a1 + L1]'ha1_L1_lt :: (ds.drop (a1 + L1 + 1)).take L2 := by
          rw [List.drop_eq_getElem_cons ha1_L1_lt, show 1 + L2 = L2 + 1 by omega, List.take_succ_cons]
        rw [show (L1 + (1 + L2)) - L1 = 1 + L2 by omega, hadd, ← hoff_eq, hslice2]
      have hch_comb : isChordlessPts (walkZ (0, 0) comb) = true := by
        have := isChordless_subseg_of_chordless harm.2.2.1 harm.1 hchord a1 (L1 + 1 + L2)
          (by rw [hds_eq]; exact ha1_ds)
        rwa [isChordless, hds_eq, ← hcomb_eq] at this
      have hch_comb' : (!isChordlessPts (walkZ (0, 0) ((patArr p1).steps ++ d :: (patArr p2).steps))) = false := by
        change (!isChordlessPts (walkZ (0, 0) comb)) = false
        simp [hch_comb]
      rw [hch_comb', if_neg (by decide)] at hrow
      have hsub_c := walkZ_subseg_vToZ hwalk hγ_len (a := a1) (len := L1 + 1 + L2) ha1_ds
      rw [← hcomb_eq] at hsub_c
      have hx0_eq : (walkZ (0, 0) comb).headD (0, 0) = (0, 0) := by
        cases comb <;> simp [walkZ]
      have hxoff_eq : (walkZ (0, 0) comb).getD (L1 + 1) (0, 0) =
          ((vToZ (γ[a2]'ha2_γ)).1 - (vToZ (γ[a1]'ha1_γ)).1,
           (vToZ (γ[a2]'ha2_γ)).2 - (vToZ (γ[a1]'ha1_γ)).2) := by
        have hlen_c : L1 + 1 < (walkZ (0, 0) comb).length := by
          rw [walkZ_length, hcomb_eq, List.length_take, List.length_drop]
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_c, Option.getD_some]
        have htmp := congrArg (fun l : List (ℤ × ℤ) => l[L1 + 1]?) hsub_c
        have hoff_len : L1 + 1 < (((γ.drop a1).take (L1 + 1 + L2 + 1)).map vToZ).length := by
          simp; omega
        have hoff_len' : L1 + 1 < (shiftPts (vToZ (γ[a1]'ha1_γ)) (walkZ (0, 0) comb)).length := by
          simpa [shiftPts] using hlen_c
        rw [List.getElem?_eq_getElem hoff_len', List.getElem?_eq_getElem hoff_len, Option.some_inj] at htmp
        simp only [shiftPts, List.getElem_map, List.getElem_take, List.getElem_drop] at htmp
        have hidx_eq : a1 + (L1 + 1) = a2 := by omega
        simp only [hidx_eq] at htmp
        ext
        · have := congrArg Prod.fst htmp; omega
        · have := congrArg Prod.snd htmp; omega
      have hbx_any : ((shiftPts ((walkZ (0, 0) comb).headD (0, 0)) (patArr p1).blk).any
          (fun u => (shiftPts ((walkZ (0, 0) comb).getD ((patArr p1).steps.length + 1) (0, 0)) (patArr p2).blk).contains u)) = true := by
        rw [List.any_eq_true]
        refine ⟨b1, by rw [hx0_eq, shiftPts, List.mem_map]; exact ⟨b1, hb1, by ext <;> simp⟩, ?_⟩
        rw [List.contains_eq_mem, decide_eq_true_eq]
        change b1 ∈ shiftPts ((walkZ (0, 0) comb).getD (L1 + 1) (0, 0)) pat2.blk
        rw [hxoff_eq, shiftPts, List.mem_map]
        refine ⟨b2, hb2, ?_⟩
        ext
        · have := congrArg Prod.fst heq_z'; dsimp at this ⊢; omega
        · have := congrArg Prod.snd heq_z'; dsimp at this ⊢; omega
      have hbx_any' : (!(shiftPts ((walkZ (0, 0) ((patArr p1).steps ++ d :: (patArr p2).steps)).headD (0, 0)) (patArr p1).blk).any
          (fun u => (shiftPts ((walkZ (0, 0) ((patArr p1).steps ++ d :: (patArr p2).steps)).getD ((patArr p1).steps.length + 1) (0, 0)) (patArr p2).blk).contains u)) = false := by
        change (!(shiftPts ((walkZ (0, 0) comb).headD (0, 0)) (patArr p1).blk).any
          (fun u => (shiftPts ((walkZ (0, 0) comb).getD ((patArr p1).steps.length + 1) (0, 0)) (patArr p2).blk).contains u)) = false
        simp only [hbx_any, Bool.not_true]
      rw [hbx_any', if_neg (by decide), Bool.or_eq_true] at hrow
      rcases hrow with hm1 | hm2
      · have hff := matchesForbid_not_firesList (hc.pats_valid p1) ht1 (a0 := a1) (a_p := 0)
          rfl (by rwa [← hcomb_eq])
        rw [hff] at hf1; simp at hf1
      · have hff := matchesForbid_not_firesList (hc.pats_valid p2) ht2 (a0 := a1) (a_p := L1 + 1)
          (by change a2 = a1 + (L1 + 1); omega) (by rwa [← hcomb_eq])
        rw [hff] at hf2; simp at hf2

private lemma blockAt_disjoint (hc : PerronChecks) {w r : ℕ} {a : CellColouring w r}
    {x0 : Fin w} {ds : List Dir} (hcoords : armPathCoords a = some (x0, ds))
    {t1 t2 : ℕ} {p1 p2 : Fin 30}
    (ht1 : t1 + 10 ≤ ds.length) (ht2 : t2 + 10 ≤ ds.length)
    (hf1 : firesList (patArr p1) ((ds.drop t1).take 10) = true)
    (hf2 : firesList (patArr p2) ((ds.drop t2).take 10) = true)
    (hne : (t1, p1) ≠ (t2, p2)) :
    Disjoint (blockAt w r x0 ds t1 p1) (blockAt w r x0 ds t2 p2) := by
  set a1 := t1 + (patArr p1).ep - (patArr p1).steps.length
  set a2 := t2 + (patArr p2).ep - (patArr p2).steps.length
  have h1 := firesList_pat_slice (hc.pats_valid p1) ht1 hf1
  have h2 := firesList_pat_slice (hc.pats_valid p2) ht2 hf2
  by_cases hlt : a1 < a2
  · exact blockAt_disjoint_ordered hc hcoords ht1 ht2 hf1 hf2 (Or.inl hlt)
  · by_cases hgt : a2 < a1
    · exact (blockAt_disjoint_ordered hc hcoords ht2 ht1 hf2 hf1 (Or.inl hgt)).symm
    · have ha_eq : a1 = a2 := by omega
      have hp_ne : p1 ≠ p2 := by
        intro hp
        apply hne
        ext
        · have he1 : (patArr p1).ep = (patArr p2).ep := by rw [hp]
          have hl1 : (patArr p1).steps.length = (patArr p2).steps.length := by rw [hp]
          have ha1' : t1 + (patArr p1).ep - (patArr p1).steps.length =
              t2 + (patArr p2).ep - (patArr p2).steps.length := ha_eq
          rw [he1, hl1] at ha1'
          have : (patArr p2).steps.length ≤ (patArr p2).ep := h2.2.1
          omega
        · exact congrArg Fin.val hp
      have hp_val_ne : p1.1 ≠ p2.1 := fun h => hp_ne (Fin.ext h)
      rcases lt_or_gt_of_ne hp_val_ne with h12 | h21
      · exact blockAt_disjoint_ordered hc hcoords ht1 ht2 hf1 hf2 (Or.inr ⟨ha_eq, h12⟩)
      · exact (blockAt_disjoint_ordered hc hcoords ht2 ht1 hf2 hf1 (Or.inr ⟨ha_eq.symm, h21⟩)).symm

private lemma l1DistN_eq_one_adjacent {u v : Vertex} (h : l1DistN u v = 1) : adjacent u v := by
  have hle : l1DistN u v ≤ 1 := by omega
  rcases l1DistN_le_one_eq_or_adj hle with heq | hadj
  · subst heq; simp [l1DistN] at h
  · exact hadj

private lemma chainAdjZ_to_isAdjList {w r : ℕ} {zs : List (ℤ × ℤ)}
    (hch : chainAdjZ zs = true)
    (hval : ∀ z ∈ zs, 1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (2 * r + 2 : ℤ)) :
    isAdjList (zs.map (fun z => (z.1.toNat, z.2.toNat))) := by
  induction zs with
  | nil => simp [isAdjList]
  | cons z rest ih =>
    cases rest with
    | nil => simp [isAdjList]
    | cons z2 rest2 =>
      simp only [chainAdjZ, Bool.and_eq_true, decide_eq_true_eq] at hch
      simp only [List.map_cons, isAdjList]
      refine ⟨?_, ih hch.2 (fun y hy => hval y (by simp [hy]))⟩
      apply l1DistN_eq_one_adjacent
      have hv1 := validV_toNat_eq (hval z (by simp))
      have hv2 := validV_toNat_eq (hval z2 (by simp))
      rw [← l1DistZ_vToZ, hv1.2, hv2.2]
      exact hch.1

private lemma zLt_shift (dxy u v : ℤ × ℤ) :
    zLt (u.1 + dxy.1, u.2 + dxy.2) (v.1 + dxy.1, v.2 + dxy.2) = zLt u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [zLt, decide_eq_true_eq]
  omega

private lemma lexLtZ_shift (dxy : ℤ × ℤ) : ∀ (us vs : List (ℤ × ℤ)),
    lexLtZ (shiftPts dxy us) (shiftPts dxy vs) = lexLtZ us vs
  | [], _ => by simp [shiftPts, lexLtZ]
  | _ :: _, [] => by simp [shiftPts, lexLtZ]
  | u :: us, v :: vs => by
    simp only [shiftPts, List.map_cons, lexLtZ]
    have heq : ((u.1 + dxy.1, u.2 + dxy.2) == (v.1 + dxy.1, v.2 + dxy.2)) = (u == v) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Prod.ext_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
    rw [heq]
    by_cases huv : (u == v) = true
    · simp only [huv, ↓reduceIte]
      exact lexLtZ_shift dxy us vs
    · simp only [huv, Bool.false_eq_true, ↓reduceIte]
      exact zLt_shift dxy u v

private lemma map_toNat_vToZ {w r : ℕ} : ∀ (zs : List (ℤ × ℤ)),
    (∀ z ∈ zs, 1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (2 * r + 2 : ℤ)) →
    (zs.map (fun z => (z.1.toNat, z.2.toNat))).map vToZ = zs
  | [], _ => rfl
  | z :: rest, hz => by
    simp only [List.map_cons]
    congr 1
    · exact (validV_toNat_eq (hz z (by simp))).2
    · exact map_toNat_vToZ rest (fun y hy => hz y (by simp [hy]))

private lemma chainAdjZ_shift (dxy : ℤ × ℤ) : ∀ (zs : List (ℤ × ℤ)),
    chainAdjZ (shiftPts dxy zs) = chainAdjZ zs
  | [] => rfl
  | [_] => rfl
  | z1 :: z2 :: rest => by
    simp only [shiftPts, List.map_cons, chainAdjZ]
    have h1 := chainAdjZ_shift dxy (z2 :: rest)
    simp only [shiftPts, List.map_cons] at h1
    rw [h1]
    simp only [l1DistZ_shift]

private lemma blockAt_valid_and_blocked (hc : PerronChecks) {w r : ℕ} {a : CellColouring w r}
    {x0 : Fin w} {ds : List Dir} (hcoords : armPathCoords a = some (x0, ds))
    {t : ℕ} {p : Fin 30}
    (ht : t + 10 ≤ ds.length) (hf : firesList (patArr p) ((ds.drop t).take 10) = true) :
    (blockAt w r x0 ds t p).card = (patArr p).blk.length ∧
    ∃ u ∈ blockAt w r x0 ds t p, a u.1 u.2 = false := by
  rcases armPathCoords_spec hcoords with
    ⟨γ, harm, hminLen, hminKey, _, hds_eq, hγ_len, _, _, hwalk, _⟩
  have hpv := hc.pats_valid p
  simp only [checkPatValid, Bool.and_eq_true, decide_eq_true_eq] at hpv
  rcases hpv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL2, hLep⟩, hep10⟩, _⟩, hblk_nd⟩, _⟩, _⟩, hblk_box⟩,
    hdet_len⟩, hdet_head⟩, hdet_last⟩, hdet_adj⟩, hdet_box⟩, hdet_blk⟩, hdet_bet⟩, _⟩, _⟩
  rcases firesList_pat_slice (hc.pats_valid p) ht hf with ⟨_, _, _, ha_len, hslice⟩
  have ha_ds : t + (patArr p).ep - (patArr p).steps.length ≤ ds.length := by omega
  have ha_γ : t + (patArr p).ep - (patArr p).steps.length < γ.length := by omega
  have hpts_getD := pathZ_getD_eq (w := w) (r := r) (x0 := x0) (ds := ds) hwalk ha_γ
  set pat := patArr p
  set L := pat.steps.length
  set a_idx := t + pat.ep - L
  change t + pat.ep - L ≤ ds.length at ha_ds
  change t + pat.ep - L + L ≤ ds.length at ha_len
  change t + pat.ep - L < γ.length at ha_γ
  have hsub_seg := walkZ_subseg_vToZ hwalk hγ_len (a := a_idx) (len := L) ha_ds
  rw [hslice] at hsub_seg
  have hseg_val : ∀ z ∈ walkZ (0, 0) pat.steps,
      ∃ u : Vertex, validV w r u ∧
        vToZ u = (z.1 + (vToZ (γ[a_idx]'ha_γ)).1, z.2 + (vToZ (γ[a_idx]'ha_γ)).2) := by
    intro z hz
    have hz' : (z.1 + (vToZ (γ[a_idx]'ha_γ)).1, z.2 + (vToZ (γ[a_idx]'ha_γ)).2) ∈
        ((γ.drop a_idx).take (L + 1)).map vToZ := by
      rw [← hsub_seg, shiftPts, List.mem_map]
      exact ⟨z, hz, rfl⟩
    rw [List.mem_map] at hz'
    rcases hz' with ⟨u, hu, hu_eq⟩
    refine ⟨u, (harm.2.1 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))).1, hu_eq⟩
  have hinj_shift : Function.Injective (fun z : ℤ × ℤ =>
      (z.1 + (vToZ (γ[a_idx]'ha_γ)).1, z.2 + (vToZ (γ[a_idx]'ha_γ)).2)) := by
    intro u v h
    ext
    · have := congrArg Prod.fst h; dsimp at this; omega
    · have := congrArg Prod.snd h; dsimp at this; omega
  have hblk_val : ∀ z ∈ blockZ w r x0 ds t p, ∃ u : Vertex, validV w r u ∧ vToZ u = z := by
    intro z hz
    simp only [blockZ, hpts_getD, shiftPts, List.mem_map] at hz
    rcases hz with ⟨b, hb, rfl⟩
    have hbox := List.all_eq_true.mp hblk_box b hb
    have hbox' : inBBox (shiftPts (vToZ (γ[a_idx]'ha_γ)) (walkZ (0, 0) pat.steps))
        (b.1 + (vToZ (γ[a_idx]'ha_γ)).1, b.2 + (vToZ (γ[a_idx]'ha_γ)).2) = true := by
      rwa [inBBox_shift]
    have hbounds := validV_of_inBBox (pts := shiftPts (vToZ (γ[a_idx]'ha_γ)) (walkZ (0, 0) pat.steps))
      (fun q hq => by
        rw [shiftPts, List.mem_map] at hq
        rcases hq with ⟨w0, hw0, rfl⟩
        exact hseg_val w0 hw0)
      hbox'
    exact ⟨_, validV_toNat_eq hbounds⟩
  have hblkZ_nd : (blockZ w r x0 ds t p).Nodup := by
    simp only [blockZ, hpts_getD, shiftPts]
    exact List.nodup_map_iff hinj_shift |>.mpr hblk_nd
  have hcard : (blockAt w r x0 ds t p).card = (patArr p).blk.length := by
    rw [blockAt, zListToFinset_card_of_valid hblkZ_nd hblk_val]
    simp [blockZ, shiftPts]
  refine ⟨hcard, ?_⟩
  let δZ := shiftPts (vToZ (γ[a_idx]'ha_γ)) pat.detour
  have hdet_bounds : ∀ z ∈ δZ, 1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (2 * r + 2 : ℤ) := by
    intro z hz
    simp only [δZ, shiftPts, List.mem_map] at hz
    rcases hz with ⟨d0, hd0, rfl⟩
    have hbox := List.all_eq_true.mp hdet_box d0 hd0
    have hbox' : inBBox (shiftPts (vToZ (γ[a_idx]'ha_γ)) (walkZ (0, 0) pat.steps))
        (d0.1 + (vToZ (γ[a_idx]'ha_γ)).1, d0.2 + (vToZ (γ[a_idx]'ha_γ)).2) = true := by
      rwa [inBBox_shift]
    exact validV_of_inBBox (pts := shiftPts (vToZ (γ[a_idx]'ha_γ)) (walkZ (0, 0) pat.steps))
      (fun q hq => by
        rw [shiftPts, List.mem_map] at hq
        rcases hq with ⟨w0, hw0, rfl⟩
        exact hseg_val w0 hw0)
      hbox'
  let δ : List Vertex := δZ.map (fun z => (z.1.toNat, z.2.toNat))
  have hδ_map : δ.map vToZ = δZ := map_toNat_vToZ δZ hdet_bounds
  have hδ_val : ∀ u ∈ δ, validV w r u := by
    intro u hu
    simp only [δ, List.mem_map] at hu
    rcases hu with ⟨z, hz, rfl⟩
    exact (validV_toNat_eq (hdet_bounds z hz)).1
  have hδ_adj : isAdjList δ := by
    have hch_s : chainAdjZ δZ = true := by
      dsimp only [δZ]
      rw [chainAdjZ_shift]
      exact hdet_adj
    exact chainAdjZ_to_isAdjList hch_s hdet_bounds
  have hδ_head : δ.head? = some (γ[a_idx]'ha_γ) := by
    have hhm : δ.head?.map vToZ = δZ.head? := by rw [← List.head?_map, hδ_map]
    rw [show δZ.head? = some (vToZ (γ[a_idx]'ha_γ)) by
      simp [δZ, shiftPts, List.head?_map, hdet_head]] at hhm
    cases hh : δ.head? with
    | none => simp [hh] at hhm
    | some u => simp only [hh, Option.map_some, Option.some_inj] at hhm; rw [vToZ_inj hhm]
  have hbi_γ : a_idx + L < γ.length := by change t + pat.ep - L + L < γ.length; omega
  have hδ_last : δ.getLast? = some (γ[a_idx + L]'hbi_γ) := by
    have hhm : δ.getLast?.map vToZ = δZ.getLast? := by rw [← List.getLast?_map, hδ_map]
    have hpts_last : (walkZ (0, 0) pat.steps).getLast? =
        some ((walkZ (0, 0) pat.steps)[L]'(by rw [walkZ_length]; omega)) := by
      have hwne := walkZ_ne_nil (0, 0) pat.steps
      rw [List.getLast?_eq_some_getLast hwne, List.getLast_eq_getElem]
      congr 2; rw [walkZ_length]; simp [L]
    have hshift_last :
        (((walkZ (0, 0) pat.steps)[L]'(by rw [walkZ_length]; omega)).1 + (vToZ (γ[a_idx]'ha_γ)).1,
         ((walkZ (0, 0) pat.steps)[L]'(by rw [walkZ_length]; omega)).2 + (vToZ (γ[a_idx]'ha_γ)).2) =
        vToZ (γ[a_idx + L]'hbi_γ) := by
      have htmp := congrArg (fun l : List (ℤ × ℤ) => l[L]?) hsub_seg
      have hlen_l : L < (shiftPts (vToZ (γ[a_idx]'ha_γ)) (walkZ (0, 0) pat.steps)).length := by
        simp [shiftPts, walkZ_length, L]
      have hlen_r : L < (((γ.drop a_idx).take (L + 1)).map vToZ).length := by simp; omega
      rw [List.getElem?_eq_getElem hlen_l, List.getElem?_eq_getElem hlen_r, Option.some_inj] at htmp
      simpa [shiftPts, Nat.add_assoc] using htmp
    rw [show δZ.getLast? = some (vToZ (γ[a_idx + L]'hbi_γ)) by
      simp only [δZ, shiftPts, List.getLast?_map, hdet_last, hpts_last, Option.map_some]
      exact congrArg some hshift_last] at hhm
    cases hl : δ.getLast? with
    | none => simp [hl] at hhm
    | some u => simp only [hl, Option.map_some, Option.some_inj] at hhm; rw [vToZ_inj hhm]
  have hδ_better : δ.length < (a_idx + L) - a_idx + 1 ∨
      (δ.length = (a_idx + L) - a_idx + 1 ∧ listLtN δ ((γ.drop a_idx).take ((a_idx + L) - a_idx + 1))) := by
    have hlen_eq : (a_idx + L) - a_idx + 1 = L + 1 := by omega
    rw [hlen_eq]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdet_bet
    have hδlen : δ.length = pat.detour.length := by simp [δ, δZ, shiftPts]
    have hptslen : (walkZ (0, 0) pat.steps).length = L + 1 := walkZ_length _ _
    rcases hdet_bet with hlt | ⟨heq_len, hlex⟩
    · left; omega
    · right
      refine ⟨by omega, ?_⟩
      rw [← lexLtZ_vToZ, hδ_map, ← hsub_seg]
      dsimp only [δZ]
      rwa [lexLtZ_shift]
  have hai_lt : a_idx < a_idx + L := by change t + pat.ep - L < t + pat.ep - L + L; omega
  have hδ_len2 : 2 ≤ δ.length := by simp [δ, δZ, shiftPts]; omega
  have hnot_open := min_detour_blocked harm hminLen hminKey hai_lt hbi_γ
    hδ_len2 hδ_head hδ_last hδ_adj hδ_val hδ_better
  simp only [not_forall, Bool.not_eq_true] at hnot_open
  rcases hnot_open with ⟨u, hu_mem, hu_col⟩
  have hu_val : validV w r u := hδ_val u (List.mem_of_mem_tail (List.mem_of_mem_dropLast hu_mem))
  have huv : vToZ u ∈ δZ.tail.dropLast := by
    rw [← hδ_map]
    have hmap_td : (δ.map vToZ).tail.dropLast = (δ.tail.dropLast).map vToZ := by
      cases δ with
      | nil => simp
      | cons _ xs => simp [List.map_dropLast]
    rw [hmap_td]
    exact List.mem_map_of_mem hu_mem
  have huv' : vToZ u ∈ blockZ w r x0 ds t p := by
    have htd : δZ.tail.dropLast = shiftPts (vToZ (γ[a_idx]'ha_γ)) (pat.detour.tail.dropLast) := by
      simp [δZ, shiftPts, List.map_dropLast, List.map_tail]
    rw [htd, shiftPts, List.mem_map] at huv
    rcases huv with ⟨d0, hd0, hd0_eq⟩
    have hb_mem := List.all_eq_true.mp hdet_blk d0 hd0
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hb_mem
    simp only [blockZ, hpts_getD, shiftPts, List.mem_map]
    exact ⟨d0, hb_mem, hd0_eq⟩
  let uFin : Fin w × Fin (2 * r + 2) :=
    (⟨u.1 - 1, by rcases hu_val with ⟨_, h2, _⟩; omega⟩, ⟨u.2, hu_val.2.2⟩)
  refine ⟨uFin, ?_, ?_⟩
  · simp only [blockAt, zListToFinset, List.mem_toFinset, List.mem_filterMap]
    exact ⟨vToZ u, huv', toU?_vToZ hu_val⟩
  · have hcol_eq : colour a u.1 u.2 = a uFin.1 uFin.2 := by
      rcases hu_val with ⟨h1, h2, h3⟩
      have h0 : 0 < u.1 := by omega
      simp [colour, h0, h2, h3, uFin]
    rwa [← hcol_eq]



-- ============================================================
-- Section E: Coordinate Factorization & Per-Trajectory Fiber Bound
-- ============================================================

private noncomputable def bitCard {U : Type*} [Fintype U] [DecidableEq U] (P : (U → Bool) → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

private lemma bitCard_eq_card {U : Type*} [Fintype U] [DecidableEq U] (P : (U → Bool) → Prop)
    [DecidablePred P] : bitCard P = (Finset.univ.filter P).card := by
  simp only [bitCard]
  congr 1; ext f; simp

private lemma bitCard_mono {U : Type*} [Fintype U] [DecidableEq U] {P Q : (U → Bool) → Prop}
    (h : ∀ a, P a → Q a) : bitCard P ≤ bitCard Q := by
  classical
  simp only [bitCard]
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact h a ha

private lemma bitCard_split_coord {U : Type*} [Fintype U] [DecidableEq U]
    (u : U) (P : (U → Bool) → Prop)
    (hP : ∀ f : U → Bool, P (Function.update f u true) ↔ P f)
    (hP' : ∀ f : U → Bool, P (Function.update f u false) ↔ P f) :
    2 * bitCard (fun f => P f ∧ f u = true) = bitCard P := by
  classical
  let sT := Finset.univ.filter (fun f : U → Bool => P f ∧ f u = true)
  let sF := Finset.univ.filter (fun f : U → Bool => P f ∧ f u = false)
  have hdisj : Disjoint sT sF := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    simp only [sT, sF, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2
    simp at h2
  have hunion : sT ∪ sF = Finset.univ.filter P := by
    ext f
    simp only [sT, sF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfu : f u <;> simp
  have hbij : sT.card = sF.card := by
    apply Finset.card_bij (fun f _ => Function.update f u false)
    · intro f hf
      simp only [sT, sF, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact ⟨(hP' f).mpr hf.1, by simp⟩
    · intro f1 hf1 f2 hf2 heq
      simp only [sT, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
      ext v
      by_cases hv : v = u
      · subst hv; rw [hf1.2, hf2.2]
      · have := congrFun heq v
        simpa [Function.update, hv] using this
    · intro g hg
      simp only [sT, sF, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      refine ⟨Function.update g u true, ⟨(hP g).mpr hg.1, by simp⟩, ?_⟩
      ext v
      by_cases hv : v = u
      · subst hv; simp [hg.2]
      · simp [Function.update, hv]
  rw [bitCard_eq_card, bitCard_eq_card]
  have hcard_union := Finset.card_union_of_disjoint hdisj
  rw [hunion, ← hbij] at hcard_union
  change (Finset.univ.filter P).card = sT.card + sT.card at hcard_union
  change 2 * sT.card = (Finset.univ.filter P).card
  omega

private lemma bitCard_all_true_of_outside {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (P : (U → Bool) → Prop)
    (hP : ∀ u ∈ S, ∀ (f : U → Bool) (b : Bool), P (Function.update f u b) ↔ P f) :
    2 ^ S.card * bitCard (fun f => P f ∧ ∀ u ∈ S, f u = true) = bitCard P := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul]
    congr 1; ext f; simp
  | @insert u S hu ih =>
    have hsplit : bitCard (fun f => P f ∧ ∀ v ∈ insert u S, f v = true) =
        bitCard (fun f => (P f ∧ ∀ v ∈ S, f v = true) ∧ f u = true) := by
      congr 1; ext f; simp only [Finset.mem_insert, forall_eq_or_imp]; tauto
    have hQ : ∀ (f : U → Bool) (b : Bool),
        (P (Function.update f u b) ∧ ∀ v ∈ S, (Function.update f u b) v = true) ↔
          (P f ∧ ∀ v ∈ S, f v = true) := by
      intro f b
      refine and_congr (hP u (Finset.mem_insert_self u S) f b) ?_
      constructor
      · intro h v hv
        have hne : v ≠ u := fun he => hu (he ▸ hv)
        simpa [Function.update, hne] using h v hv
      · intro h v hv
        have hne : v ≠ u := fun he => hu (he ▸ hv)
        simpa [Function.update, hne] using h v hv
    have hstep := bitCard_split_coord u (fun f => P f ∧ ∀ v ∈ S, f v = true)
      (fun f => hQ f true) (fun f => hQ f false)
    have ih' := ih P (fun v hv => hP v (Finset.mem_insert_of_mem hv))
    rw [Finset.card_insert_of_notMem hu, pow_succ, hsplit]
    rw [mul_assoc, hstep, ih']

private lemma bitCard_ex_false_prod {U : Type*} [Fintype U] [DecidableEq U] :
    ∀ (bs : List (Finset U)) (_hpw : bs.Pairwise Disjoint),
      (bs.map fun B => 2 ^ B.card).prod *
        bitCard (fun f => ∀ B ∈ bs, ∃ u ∈ B, f u = false) =
      (bs.map fun B => 2 ^ B.card - 1).prod * Fintype.card (U → Bool)
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, one_mul, List.not_mem_nil, false_implies,
      forall_const, bitCard]
    simp
  | B :: rest, hpw => by
    simp only [List.pairwise_cons] at hpw
    rcases hpw with ⟨hdisj, hpw_rest⟩
    let Q : (U → Bool) → Prop := fun f => ∀ R ∈ rest, ∃ u ∈ R, f u = false
    have hQ_inv : ∀ u ∈ B, ∀ (f : U → Bool) (b : Bool), Q (Function.update f u b) ↔ Q f := by
      intro u huB f b
      simp only [Q]
      constructor
      · intro h R hR
        rcases h R hR with ⟨v, hvR, hv_eq⟩
        have hne : v ≠ u := by
          intro heq
          subst heq
          exact Finset.disjoint_left.mp (hdisj R hR) huB hvR
        exact ⟨v, hvR, by simpa [Function.update, hne] using hv_eq⟩
      · intro h R hR
        rcases h R hR with ⟨v, hvR, hv_eq⟩
        have hne : v ≠ u := by
          intro heq
          subst heq
          exact Finset.disjoint_left.mp (hdisj R hR) huB hvR
        exact ⟨v, hvR, by simpa [Function.update, hne] using hv_eq⟩
    have hT := bitCard_all_true_of_outside B Q hQ_inv
    have hsum : bitCard (fun f => (∃ u ∈ B, f u = false) ∧ Q f) +
        bitCard (fun f => Q f ∧ ∀ u ∈ B, f u = true) = bitCard Q := by
      classical
      rw [bitCard_eq_card, bitCard_eq_card, bitCard_eq_card]
      let s1 := Finset.univ.filter (fun f : U → Bool => (∃ u ∈ B, f u = false) ∧ Q f)
      let s2 := Finset.univ.filter (fun f : U → Bool => Q f ∧ ∀ u ∈ B, f u = true)
      have hds : Disjoint s1 s2 := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
        rcases hf1.1 with ⟨u, huB, hfu⟩
        rw [hf2.2 u huB] at hfu
        simp at hfu
      have hun : s1 ∪ s2 = Finset.univ.filter Q := by
        ext f
        simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hall : ∀ u ∈ B, f u = true
          · exact Or.inr ⟨h, hall⟩
          · push Not at hall
            rcases hall with ⟨u, huB, hfu⟩
            exact Or.inl ⟨⟨u, huB, Bool.eq_false_iff.mpr hfu⟩, h⟩
      exact (Finset.card_union_of_disjoint hds).symm.trans (congrArg Finset.card hun)
    have hmul_step : 2 ^ B.card * bitCard (fun f => (∃ u ∈ B, f u = false) ∧ Q f) =
        (2 ^ B.card - 1) * bitCard Q := by
      have h1pos : 1 ≤ 2 ^ B.card := Nat.one_le_two_pow
      zify [h1pos] at hT hsum ⊢
      nlinarith
    have ih := bitCard_ex_false_prod rest hpw_rest
    have hmem_eq : bitCard (fun f => ∀ B1 ∈ B :: rest, ∃ u ∈ B1, f u = false) =
        bitCard (fun f => (∃ u ∈ B, f u = false) ∧ Q f) := by
      congr 1; ext f; simp [Q]
    simp only [List.map_cons, List.prod_cons, hmem_eq]
    calc (2 ^ B.card * (rest.map fun x => 2 ^ x.card).prod) *
          bitCard (fun f => (∃ u ∈ B, f u = false) ∧ Q f)
        = (rest.map fun x => 2 ^ x.card).prod *
            (2 ^ B.card * bitCard (fun f => (∃ u ∈ B, f u = false) ∧ Q f)) := by ring
      _ = (rest.map fun x => 2 ^ x.card).prod * ((2 ^ B.card - 1) * bitCard Q) := by rw [hmul_step]
      _ = (2 ^ B.card - 1) * ((rest.map fun x => 2 ^ x.card).prod * bitCard Q) := by ring
      _ = (2 ^ B.card - 1) * ((rest.map fun x => 2 ^ x.card - 1).prod * Fintype.card (U → Bool)) := by
          rw [ih]
      _ = ((2 ^ B.card - 1) * (rest.map fun x => 2 ^ x.card - 1).prod) * Fintype.card (U → Bool) := by
          ring

private lemma bitCard_OB_bound {U : Type*} [Fintype U] [DecidableEq U]
    (O : Finset U) (bs : List (Finset U)) (hpw : bs.Pairwise Disjoint) :
    (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B ∈ bs, ∃ u ∈ B, f u = false)) : ℝ) ≤
      (Fintype.card (U → Bool) : ℝ) * (1 / 2 : ℝ) ^ O.card *
        (bs.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod := by
  let bs' := bs.map (fun B => B \ O)
  have hpw' : bs'.Pairwise Disjoint := by
    simp only [bs', List.pairwise_map]
    refine hpw.imp (fun {A B} h => ?_)
    exact h.mono Finset.sdiff_subset Finset.sdiff_subset
  have hle_bits : bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B ∈ bs, ∃ u ∈ B, f u = false)) ≤
      bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) := by
    apply bitCard_mono
    rintro f ⟨hO, hB⟩
    refine ⟨hO, ?_⟩
    intro B' hB'
    simp only [bs', List.mem_map] at hB'
    rcases hB' with ⟨B, hBm, rfl⟩
    rcases hB B hBm with ⟨u, huB, hfu⟩
    refine ⟨u, Finset.mem_sdiff.mpr ⟨huB, ?_⟩, hfu⟩
    intro huO
    rw [hO u huO] at hfu
    simp at hfu
  have hQ_inv : ∀ u ∈ O, ∀ (f : U → Bool) (b : Bool),
      (∀ B' ∈ bs', ∃ v ∈ B', (Function.update f u b) v = false) ↔
        (∀ B' ∈ bs', ∃ v ∈ B', f v = false) := by
    intro u huO f b
    constructor <;> intro h B' hB'
    · rcases h B' hB' with ⟨v, hvB', hv_eq⟩
      have hvnotO : v ∉ O := by
        simp only [bs', List.mem_map] at hB'
        rcases hB' with ⟨B, _, rfl⟩
        exact (Finset.mem_sdiff.mp hvB').2
      have hne : v ≠ u := fun heq => hvnotO (heq ▸ huO)
      exact ⟨v, hvB', by simpa [Function.update, hne] using hv_eq⟩
    · rcases h B' hB' with ⟨v, hvB', hv_eq⟩
      have hvnotO : v ∉ O := by
        simp only [bs', List.mem_map] at hB'
        rcases hB' with ⟨B, _, rfl⟩
        exact (Finset.mem_sdiff.mp hvB').2
      have hne : v ≠ u := fun heq => hvnotO (heq ▸ huO)
      exact ⟨v, hvB', by simpa [Function.update, hne] using hv_eq⟩
  have hO_eq := bitCard_all_true_of_outside O (fun f => ∀ B' ∈ bs', ∃ u ∈ B', f u = false) hQ_inv
  have hO_comm : bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) =
      bitCard (fun f : U → Bool => (∀ B' ∈ bs', ∃ u ∈ B', f u = false) ∧ (∀ u ∈ O, f u = true)) := by
    congr 1; ext f; rw [and_comm]
  rw [← hO_comm] at hO_eq
  have hbs_eq := bitCard_ex_false_prod bs' hpw'
  have hnat_eq : 2 ^ O.card * (bs'.map fun B => 2 ^ B.card).prod *
      bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) =
      (bs'.map fun B => 2 ^ B.card - 1).prod * Fintype.card (U → Bool) := by
    calc 2 ^ O.card * (bs'.map fun B => 2 ^ B.card).prod *
          bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false))
        = (bs'.map fun B => 2 ^ B.card).prod *
            (2 ^ O.card * bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false))) := by ring
      _ = (bs'.map fun B => 2 ^ B.card).prod * bitCard (fun f => ∀ B' ∈ bs', ∃ u ∈ B', f u = false) := by rw [hO_eq]
      _ = (bs'.map fun B => 2 ^ B.card - 1).prod * Fintype.card (U → Bool) := hbs_eq
  have h_one_mono : ∀ {a b : ℕ}, a ≤ b →
      ((2 ^ a - 1 : ℕ) : ℝ) / (2 ^ a : ℝ) ≤ ((2 ^ b - 1 : ℕ) : ℝ) / (2 ^ b : ℝ) := by
    intro a b hab
    have ha : (1 : ℕ) ≤ 2 ^ a := Nat.one_le_two_pow
    have hb : (1 : ℕ) ≤ 2 ^ b := Nat.one_le_two_pow
    rw [Nat.cast_sub ha, Nat.cast_sub hb]
    push_cast
    have h2ab : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) hab
    have hpa : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    have hpb : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    rw [sub_div, div_self hpa.ne', sub_div, div_self hpb.ne']
    linarith [one_div_le_one_div_of_le hpa h2ab]
  have hprod_le : (bs'.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod ≤
      (bs.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod := by
    clear hO_eq hO_comm hbs_eq hnat_eq hle_bits hQ_inv hpw hpw'
    induction bs with
    | nil => simp [bs']
    | cons B rest ih =>
      simp only [bs', List.map_cons, List.prod_cons] at ih ⊢
      apply mul_le_mul (h_one_mono (Finset.card_le_card Finset.sdiff_subset)) ih
      · apply List.prod_nonneg
        intro x hx
        simp only [List.mem_map] at hx
        rcases hx with ⟨_, _, rfl⟩
        positivity
      · positivity
  have hden_pos : ∀ l : List (Finset U), 0 < (((l.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ) := by
    intro l
    have hN : 0 < (l.map fun B => (2 ^ B.card : ℕ)).prod := by
      induction l with
      | nil => simp
      | cons B rest ih => simp only [List.map_cons, List.prod_cons]; positivity
    exact_mod_cast hN
  have hratio : (((bs'.map fun B => (2 ^ B.card - 1 : ℕ)).prod : ℕ) : ℝ) /
      (((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ) =
      (bs'.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod := by
    clear hO_eq hO_comm hbs_eq hnat_eq hle_bits hQ_inv hpw hpw' hprod_le
    induction bs' with
    | nil => simp
    | cons B rest ih =>
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      rw [← ih, div_mul_div_comm]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hle_real : (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B ∈ bs, ∃ u ∈ B, f u = false)) : ℝ) ≤
      (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ) := by
    exact_mod_cast hle_bits
  have hnat_real : (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ) =
      (Fintype.card (U → Bool) : ℝ) * (1 / 2 : ℝ) ^ O.card *
        ((((bs'.map fun B => (2 ^ B.card - 1 : ℕ)).prod : ℕ) : ℝ) /
          (((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ)) := by
    have hcast : (2 : ℝ) ^ O.card * (((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ) *
        (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ) =
        (((bs'.map fun B => (2 ^ B.card - 1 : ℕ)).prod : ℕ) : ℝ) * (Fintype.card (U → Bool) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (Nat.cast (R := ℝ)) hnat_eq
    have hp1 : (0 : ℝ) < (2 : ℝ) ^ O.card := by positivity
    have hp2 := hden_pos bs'
    have hscaled := congrArg (fun x : ℝ =>
      x * ((2 : ℝ) ^ O.card)⁻¹ * ((((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ))⁻¹) hcast
    have hL : ((2 : ℝ) ^ O.card * (((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ) *
        (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ)) *
        ((2 : ℝ) ^ O.card)⁻¹ * ((((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ))⁻¹ =
        (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ) := by
      calc _ = ((2 : ℝ) ^ O.card * ((2 : ℝ) ^ O.card)⁻¹) *
            ((((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ) *
              ((((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ))⁻¹) *
            (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ) := by ring
        _ = 1 * 1 * _ := by rw [mul_inv_cancel₀ hp1.ne', mul_inv_cancel₀ hp2.ne']
        _ = _ := by ring
    rw [hL] at hscaled
    rw [hscaled, one_div, inv_pow, div_eq_mul_inv]
    ring
  rw [hratio] at hnat_real
  calc (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B ∈ bs, ∃ u ∈ B, f u = false)) : ℝ)
      ≤ (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ) := hle_real
    _ = (Fintype.card (U → Bool) : ℝ) * (1 / 2 : ℝ) ^ O.card *
          (bs'.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod := hnat_real
    _ ≤ (Fintype.card (U → Bool) : ℝ) * (1 / 2 : ℝ) ^ O.card *
          (bs.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod := by
        apply mul_le_mul_of_nonneg_left hprod_le
        positivity

private noncomputable def patFactor (pat : Pat) : ℝ :=
  ((2 ^ pat.blk.length - 1 : ℕ) : ℝ) / (2 ^ pat.blk.length : ℝ)

private noncomputable def edgeFactor (ext : List Dir) : ℝ :=
  let p := edgeNumDenList ext
  (p.1 : ℝ) / (p.2 : ℝ)

private lemma edgeFactor_nonneg (ext : List Dir) : 0 ≤ edgeFactor ext := by
  simp only [edgeFactor]
  positivity

private lemma foldl_stepPatList_prod (ext : List Dir) :
    ∀ (l : List Pat) (acc : ℕ × ℕ), 0 < acc.2 →
      0 < (l.foldl (stepPatList ext) acc).2 ∧
      ((l.foldl (stepPatList ext) acc).1 : ℝ) / ((l.foldl (stepPatList ext) acc).2 : ℝ) =
        ((acc.1 : ℝ) / (acc.2 : ℝ)) *
          ((l.filter (fun pat => firesList pat ext)).map patFactor).prod
  | [], acc, hacc => by simp [hacc]
  | pat :: rest, acc, hacc => by
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hfire : firesList pat ext = true
    · have hstep : stepPatList ext acc pat =
          (acc.1 * (2 ^ pat.blk.length - 1), acc.2 * 2 ^ pat.blk.length) := by
        simp [stepPatList, hfire]
      rw [hstep]
      have hpos2 : 0 < acc.2 * 2 ^ pat.blk.length := by positivity
      have ih := foldl_stepPatList_prod ext rest (acc.1 * (2 ^ pat.blk.length - 1), acc.2 * 2 ^ pat.blk.length) hpos2
      refine ⟨ih.1, ?_⟩
      simp only [hfire, ↓reduceIte, List.map_cons, List.prod_cons]
      rw [ih.2, patFactor]
      push_cast
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ pat.blk.length := by positivity
      have ha2pos : (0 : ℝ) < (acc.2 : ℝ) := by exact_mod_cast hacc
      field_simp [h2pos.ne', ha2pos.ne']
    · have hstep : stepPatList ext acc pat = acc := by simp [stepPatList, hfire]
      rw [hstep]
      have ih := foldl_stepPatList_prod ext rest acc hacc
      simpa [hfire] using ih

private lemma edgeFactor_eq_prod (ext : List Dir) :
    edgeFactor ext =
      (1 / 2 : ℝ) * (((List.finRange 30).filter (fun p => firesList (patArr p) ext)).map
        (fun p => patFactor (patArr p))).prod := by
  have h := foldl_stepPatList_prod ext patList (1, 2) (by omega)
  have heq : edgeFactor ext = ((patList.foldl (stepPatList ext) (1, 2)).1 : ℝ) /
      ((patList.foldl (stepPatList ext) (1, 2)).2 : ℝ) := rfl
  rw [heq, h.2]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  congr 2
  rw [patList_eq_map_finRange, List.filter_map, List.map_map]
  rfl

private def firingPairs (ds : List Dir) : List (ℕ × Fin 30) :=
  (List.range (ds.length - 9)).flatMap
    (fun t => ((List.finRange 30).filter (fun p => firesList (patArr p) ((ds.drop t).take 10))).map
      (fun p => (t, p)))

private lemma list_nodup_flatMap_pair {α β : Type*} (l : List α) (g : α → List β)
    (hl : l.Nodup) (hg : ∀ a, (g a).Nodup) :
    (l.flatMap (fun a => (g a).map (fun b => (a, b)))).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hl.2, ?_⟩
    · exact (hg a).map (fun b1 b2 h => by simpa using congrArg Prod.snd h)
    · intro x hx y hy hxy
      simp only [List.mem_map, List.mem_flatMap] at hx hy
      rcases hx with ⟨b1, _, rfl⟩
      rcases hy with ⟨a2, ha2, b2, _, rfl⟩
      have := congrArg Prod.fst hxy
      dsimp at this
      rw [← this] at ha2
      exact hl.1 ha2

private lemma firingPairs_nodup (ds : List Dir) : (firingPairs ds).Nodup := by
  apply list_nodup_flatMap_pair
  · exact List.nodup_range
  · intro t; exact List.Nodup.filter _ (List.nodup_finRange 30)

private lemma list_prod_flatMap_map {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).prod = (l.map fun a => ((g a).map f).prod).prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]

private lemma finset_prod_range_eq_list_map (n : ℕ) (f : ℕ → ℝ) :
    (Finset.range n).prod f = ((List.range n).map f).prod := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ih]

private lemma half_pow_mul_list_prod (l : List ℕ) (g : ℕ → ℝ) :
    (1 / 2 : ℝ) ^ l.length * (l.map g).prod = (l.map fun t => (1 / 2 : ℝ) * g t).prod := by
  induction l with
  | nil => simp
  | cons t rest ih =>
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    calc (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ rest.length * (g t * (rest.map g).prod)
        = ((1 / 2 : ℝ) * g t) * ((1 / 2 : ℝ) ^ rest.length * (rest.map g).prod) := by ring
      _ = ((1 / 2 : ℝ) * g t) * (rest.map fun x => (1 / 2 : ℝ) * g x).prod := by rw [ih]

private lemma fiber_card_bound (hc : PerronChecks) (w r : ℕ) (x0 : Fin w) (ds : List Dir)
    (hds9 : 9 ≤ ds.length) :
    ((Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds))).card : ℝ) ≤
      (Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 *
        (Finset.range (ds.length - 9)).prod (fun t => edgeFactor ((ds.drop t).take 10)) := by
  by_cases hne : (Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds))).Nonempty
  · rcases hne with ⟨a0, ha0⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha0
    rcases armPathCoords_spec ha0 with ⟨γ0, harm0, _, _, hnd0, _, hlen0, _, _, hwalk0, _⟩
    let O := pathFinset w r x0 ds
    let bs := (firingPairs ds).map (fun tp => blockAt w r x0 ds tp.1 tp.2)
    have hpath_nd : (pathZ w r x0 ds).Nodup := by
      rw [pathZ, hwalk0]
      exact hnd0.map vToZ_inj
    have hpath_val : ∀ z ∈ pathZ w r x0 ds, ∃ u : Vertex, validV w r u ∧ vToZ u = z := by
      intro z hz
      rw [pathZ, hwalk0, List.mem_map] at hz
      rcases hz with ⟨u, hu, rfl⟩
      exact ⟨u, (harm0.2.1 u hu).1, rfl⟩
    have hO_card : O.card = ds.length + 1 := by
      dsimp only [O]
      rw [pathFinset, zListToFinset_card_of_valid hpath_nd hpath_val, pathZ, walkZ_length]
    have hpw : bs.Pairwise Disjoint := by
      dsimp only [bs]
      rw [List.pairwise_map]
      have himp : ∀ {l : List (ℕ × Fin 30)}, l.Nodup → (∀ x ∈ l, x.1 + 9 < ds.length ∧
          firesList (patArr x.2) ((ds.drop x.1).take 10) = true) →
          l.Pairwise (fun tp1 tp2 => Disjoint (blockAt w r x0 ds tp1.1 tp1.2) (blockAt w r x0 ds tp2.1 tp2.2)) := by
        intro l hnd hok
        induction l with
        | nil => simp
        | cons a rest ih =>
          simp only [List.nodup_cons, List.pairwise_cons] at hnd ⊢
          refine ⟨fun b hb => ?_, ih hnd.2 (fun x hx => hok x (List.mem_cons_of_mem _ hx))⟩
          have ha := hok a (List.mem_cons_self ..)
          have hbm := hok b (List.mem_cons_of_mem _ hb)
          have hne : a ≠ b := fun he => hnd.1 (he ▸ hb)
          exact blockAt_disjoint hc ha0 ha.1 hbm.1 ha.2 hbm.2 hne
      refine himp (firingPairs_nodup ds) (fun x hx => ?_)
      simp only [firingPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hx
      rcases hx with ⟨t, ht, p, ⟨_, hf⟩, rfl⟩
      exact ⟨by omega, hf⟩
    let equivU : CellColouring w r ≃ (Fin w × Fin (2 * r + 2) → Bool) :=
      { toFun := fun a u => a u.1 u.2
        invFun := fun f x y => f (x, y)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard_fintype : Fintype.card (CellColouring w r) =
        Fintype.card (Fin w × Fin (2 * r + 2) → Bool) := Fintype.card_congr equivU
    let P_U : (Fin w × Fin (2 * r + 2) → Bool) → Prop :=
      fun f => (∀ u ∈ O, f u = true) ∧ (∀ B ∈ bs, ∃ u ∈ B, f u = false)
    have hsub : Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds)) ⊆
        Finset.univ.filter (fun a : CellColouring w r => P_U (equivU a)) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rcases armPathCoords_spec ha with ⟨γ, harm, _, _, _, _, _, _, _, hwalk, _⟩
      refine ⟨?_, ?_⟩
      · intro u hu
        simp only [O, pathFinset, zListToFinset, List.mem_toFinset, List.mem_filterMap] at hu
        rcases hu with ⟨z, hz, htu⟩
        rw [pathZ, hwalk, List.mem_map] at hz
        rcases hz with ⟨v, hv, rfl⟩
        have hv_open := harm.2.1 v hv
        have heqv := toU?_vToZ hv_open.1
        rw [heqv, Option.some_inj] at htu
        subst htu
        rcases hv_open.1 with ⟨h1, h2, h3⟩
        have hcol := hv_open.2
        have h0 : 0 < v.1 := by omega
        simpa [equivU, colour, h0, h2, h3] using hcol
      · intro B hB
        simp only [bs, List.mem_map, firingPairs, List.mem_flatMap, List.mem_range,
          List.mem_filter] at hB
        rcases hB with ⟨tp, ⟨t, htr, p, ⟨_, hfp⟩, rfl⟩, rfl⟩
        rcases (blockAt_valid_and_blocked hc ha (by omega) hfp).2 with ⟨u, huB, hua⟩
        exact ⟨u, huB, hua⟩
    have hcard_le : (Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds))).card ≤
        bitCard P_U := by
      calc (Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds))).card
          ≤ (Finset.univ.filter (fun a : CellColouring w r => P_U (equivU a))).card := Finset.card_le_card hsub
        _ = bitCard P_U := by
            classical
            apply Finset.card_bij (fun a _ => equivU a)
            · intro a ha; simpa using ha
            · intro a1 _ a2 _ h; exact equivU.injective h
            · intro f hf
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
              exact ⟨equivU.symm f, by simpa using hf, by simp⟩
    have hOB := bitCard_OB_bound O bs hpw
    have hbs_prod : (bs.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod =
        ((List.range (ds.length - 9)).map fun t =>
          (((List.finRange 30).filter (fun p => firesList (patArr p) ((ds.drop t).take 10))).map
            (fun p => patFactor (patArr p))).prod).prod := by
      simp only [bs, firingPairs, List.map_map]
      rw [list_prod_flatMap_map]
      congr 1
      apply List.map_congr_left
      intro t htr
      rw [List.mem_range] at htr
      rw [List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro p hp
      rw [List.mem_filter] at hp
      simp only [Function.comp_apply, patFactor]
      have hbc := (blockAt_valid_and_blocked hc ha0 (by omega) hp.2).1
      rw [hbc]
    have hpow_split : (1 / 2 : ℝ) ^ O.card = (1 / 2 : ℝ) ^ 10 * (1 / 2 : ℝ) ^ (ds.length - 9) := by
      rw [hO_card, show ds.length + 1 = 10 + (ds.length - 9) by omega, pow_add]
    have hcomb_prod : (1 / 2 : ℝ) ^ (ds.length - 9) *
        (bs.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod =
        (Finset.range (ds.length - 9)).prod (fun t => edgeFactor ((ds.drop t).take 10)) := by
      rw [hbs_prod, finset_prod_range_eq_list_map]
      have hhl := half_pow_mul_list_prod (List.range (ds.length - 9)) (fun t =>
        (((List.finRange 30).filter (fun p => firesList (patArr p) ((ds.drop t).take 10))).map
          (fun p => patFactor (patArr p))).prod)
      rw [List.length_range] at hhl
      rw [hhl]
      congr 1
      apply List.map_congr_left
      intro t _
      exact (edgeFactor_eq_prod _).symm
    have hcard_le_real : ((Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds))).card : ℝ) ≤
        (bitCard P_U : ℝ) := by exact_mod_cast hcard_le
    calc ((Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds))).card : ℝ)
        ≤ (bitCard P_U : ℝ) := hcard_le_real
      _ ≤ (Fintype.card (Fin w × Fin (2 * r + 2) → Bool) : ℝ) * (1 / 2 : ℝ) ^ O.card *
            (bs.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod := hOB
      _ = (Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 *
            (Finset.range (ds.length - 9)).prod (fun t => edgeFactor ((ds.drop t).take 10)) := by
          rw [hcard_fintype, hpow_split, ← hcomb_prod]
          ring
  · simp only [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    have hp : (0 : ℝ) ≤ (Finset.range (ds.length - 9)).prod (fun t => edgeFactor ((ds.drop t).take 10)) := by
      apply Finset.prod_nonneg
      intro t _
      exact edgeFactor_nonneg _
    positivity

-- ============================================================
-- Section F: Perron Induction & Global H3 Exponential Bound
-- ============================================================

private def toDir : Fin 4 → Dir
  | ⟨0, _⟩ => .E
  | ⟨1, _⟩ => .W
  | ⟨2, _⟩ => .N
  | _ => .S

private def ofDir : Dir → Fin 4
  | .E => 0
  | .W => 1
  | .N => 2
  | .S => 3

private lemma toDir_ofDir (d : Dir) : toDir (ofDir d) = d := by
  cases d <;> rfl

private lemma sum_fin4_eq_dir_all (F : Dir → ℝ) :
    (∑ i : Fin 4, F (toDir i)) = (Dir.all.map F).sum := by
  rw [Fin.sum_univ_four, show toDir 0 = .E from rfl, show toDir 1 = .W from rfl,
    show toDir 2 = .N from rfl, show toDir 3 = .S from rfl]
  simp only [Dir.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private lemma isChordlessPts_cons_tl {p : ℤ × ℤ} {pts : List (ℤ × ℤ)}
    (h : isChordlessPts (p :: pts) = true) : isChordlessPts pts = true := by
  cases pts with
  | nil => rfl
  | cons q tl =>
    simp only [isChordlessPts, Bool.and_eq_true] at h
    exact h.2

private lemma isChordless_tail {ds : List Dir} (h : isChordless ds = true) :
    isChordless ds.tail = true := by
  cases ds with
  | nil => rfl
  | cons d rest =>
    simp only [isChordless, List.tail_cons] at h ⊢
    rw [walkZ] at h
    have hshift := walkZ_shift (stepZ (0, 0) d) (0, 0) rest
    simp only [zero_add] at hshift
    rw [hshift] at h
    have h1 := isChordlessPts_cons_tl h
    rwa [isChordlessPts_shift] at h1

private lemma perron_real_step (hc : PerronChecks) {s : List Dir}
    (hs9 : s.length = 9) (hchord : isChordless s = true) :
    (500 : ℝ) ≤ (vVal s : ℝ) ∧ (vVal s : ℝ) ≤ 7000 ∧
    (Dir.all.map fun d =>
      if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * (vVal ((s ++ [d]).tail) : ℝ)
      else 0).sum ≤ (999 / 1000 : ℝ) * (vVal s : ℝ) := by
  rcases perron_any_bound hc hs9 hchord with ⟨hlo, hhi, hdvd, hnat⟩
  refine ⟨by exact_mod_cast hlo, by exact_mod_cast hhi, ?_⟩
  have hcast : (1000 : ℝ) * ((Dir.all.map fun d =>
      if isChordless (s ++ [d]) then
        ((edgeNumDenList (s ++ [d])).2 |> fun q => ((32 / q) * (edgeNumDenList (s ++ [d])).1)) *
          vVal ((s ++ [d]).tail)
      else 0).sum : ℕ) ≤ 999 * 32 * (vVal s : ℝ) := by
    exact_mod_cast hnat
  have hterm : ∀ d : Dir,
      (((if isChordless (s ++ [d]) then
        ((edgeNumDenList (s ++ [d])).2 |> fun q => ((32 / q) * (edgeNumDenList (s ++ [d])).1)) *
          vVal ((s ++ [d]).tail)
      else 0) : ℕ) : ℝ) =
      32 * (if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * (vVal ((s ++ [d]).tail) : ℝ) else 0) := by
    intro d
    by_cases hch : isChordless (s ++ [d]) = true
    · simp only [hch, ↓reduceIte]
      rcases hdvd d hch with ⟨hqdvd, hqpos⟩
      have hmul32 : ((32 / (edgeNumDenList (s ++ [d])).2 : ℕ) : ℝ) * ((edgeNumDenList (s ++ [d])).2 : ℝ) = 32 := by
        exact_mod_cast Nat.div_mul_cancel hqdvd
      have hqposR : (0 : ℝ) < ((edgeNumDenList (s ++ [d])).2 : ℝ) := by exact_mod_cast hqpos
      simp only [edgeFactor]
      push_cast
      calc ((32 / (edgeNumDenList (s ++ [d])).2 : ℕ) : ℝ) * ((edgeNumDenList (s ++ [d])).1 : ℝ) *
            (vVal (s ++ [d]).tail : ℝ)
          = ((32 / (edgeNumDenList (s ++ [d])).2 : ℕ) : ℝ) * ((edgeNumDenList (s ++ [d])).2 : ℝ) *
              (((edgeNumDenList (s ++ [d])).1 : ℝ) / ((edgeNumDenList (s ++ [d])).2 : ℝ)) *
              (vVal (s ++ [d]).tail : ℝ) := by field_simp [hqposR.ne']
        _ = 32 * (((edgeNumDenList (s ++ [d])).1 : ℝ) / ((edgeNumDenList (s ++ [d])).2 : ℝ) *
              (vVal (s ++ [d]).tail : ℝ)) := by rw [hmul32]; ring
    · simp [hch]
  have hsum_cast : ((Dir.all.map fun d =>
      if isChordless (s ++ [d]) then
        ((edgeNumDenList (s ++ [d])).2 |> fun q => ((32 / q) * (edgeNumDenList (s ++ [d])).1)) *
          vVal ((s ++ [d]).tail)
      else 0).sum : ℝ) =
      32 * (Dir.all.map fun d =>
        if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * (vVal ((s ++ [d]).tail) : ℝ) else 0).sum := by
    simp only [Dir.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add]
    rw [hterm .E, hterm .W, hterm .N, hterm .S]
    ring
  rw [hsum_cast] at hcast
  linarith

private noncomputable def W_tail : List Dir → ℕ → ℝ
  | _, 0 => 1
  | s, m + 1 =>
    (Dir.all.map fun d =>
      if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * W_tail (s ++ [d]).tail m else 0).sum

private lemma W_tail_bound (hc : PerronChecks) :
    ∀ (m : ℕ) (s : List Dir), s.length = 9 → isChordless s = true →
      500 * W_tail s m ≤ (999 / 1000 : ℝ) ^ m * (vVal s : ℝ)
  | 0, s, hs9, hchord => by
    have hp := perron_real_step hc hs9 hchord
    simp only [W_tail, pow_zero, one_mul, mul_one]
    exact hp.1
  | m + 1, s, hs9, hchord => by
    have hp := perron_real_step hc hs9 hchord
    have hstep_le : ∀ d : Dir,
        (if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * (500 * W_tail (s ++ [d]).tail m) else 0) ≤
        (999 / 1000 : ℝ) ^ m *
          (if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * (vVal (s ++ [d]).tail : ℝ) else 0) := by
      intro d
      by_cases hch : isChordless (s ++ [d]) = true
      · simp only [hch, ↓reduceIte]
        have htl9 : (s ++ [d]).tail.length = 9 := by simp [hs9]
        have htlch : isChordless (s ++ [d]).tail = true := isChordless_tail hch
        have ih := W_tail_bound hc m (s ++ [d]).tail htl9 htlch
        have hef := edgeFactor_nonneg (s ++ [d])
        nlinarith [mul_le_mul_of_nonneg_left ih hef]
      · simp [hch]
    have hsum : 500 * W_tail s (m + 1) ≤
        (999 / 1000 : ℝ) ^ m * (Dir.all.map fun d =>
          if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * (vVal (s ++ [d]).tail : ℝ) else 0).sum := by
      simp only [W_tail, Dir.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have eE := hstep_le .E
      have eW := hstep_le .W
      have eN := hstep_le .N
      have eS := hstep_le .S
      simp only [Dir.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at *
      have hfactor : ∀ b : Bool, ∀ a c : ℝ,
          500 * (if b = true then a * c else 0) = if b = true then a * (500 * c) else 0 := by
        intro b a c; cases b <;> simp; ring
      have hlhs : 500 * ((if isChordless (s ++ [Dir.E]) = true then edgeFactor (s ++ [Dir.E]) * W_tail (s ++ [Dir.E]).tail m else 0) +
          ((if isChordless (s ++ [Dir.W]) = true then edgeFactor (s ++ [Dir.W]) * W_tail (s ++ [Dir.W]).tail m else 0) +
          ((if isChordless (s ++ [Dir.N]) = true then edgeFactor (s ++ [Dir.N]) * W_tail (s ++ [Dir.N]).tail m else 0) +
          (if isChordless (s ++ [Dir.S]) = true then edgeFactor (s ++ [Dir.S]) * W_tail (s ++ [Dir.S]).tail m else 0)))) =
          (if isChordless (s ++ [Dir.E]) = true then edgeFactor (s ++ [Dir.E]) * (500 * W_tail (s ++ [Dir.E]).tail m) else 0) +
          ((if isChordless (s ++ [Dir.W]) = true then edgeFactor (s ++ [Dir.W]) * (500 * W_tail (s ++ [Dir.W]).tail m) else 0) +
          ((if isChordless (s ++ [Dir.N]) = true then edgeFactor (s ++ [Dir.N]) * (500 * W_tail (s ++ [Dir.N]).tail m) else 0) +
          (if isChordless (s ++ [Dir.S]) = true then edgeFactor (s ++ [Dir.S]) * (500 * W_tail (s ++ [Dir.S]).tail m) else 0))) := by
        rw [mul_add, mul_add, mul_add, hfactor, hfactor, hfactor, hfactor]
      rw [hlhs]
      linarith [eE, eW, eN, eS]
    have hp_mul := mul_le_mul_of_nonneg_left hp.2.2 (by positivity : (0 : ℝ) ≤ (999 / 1000 : ℝ) ^ m)
    rw [pow_succ']
    linarith

private lemma W_tail_le_14 (hc : PerronChecks) (m : ℕ) (s : List Dir)
    (hs9 : s.length = 9) (hchord : isChordless s = true) :
    W_tail s m ≤ 14 * (999 / 1000 : ℝ) ^ m := by
  have hb := W_tail_bound hc m s hs9 hchord
  have hhi := (perron_real_step hc hs9 hchord).2.1
  have hnonneg : (0 : ℝ) ≤ (999 / 1000 : ℝ) ^ m := by positivity
  nlinarith

private def finSuccEquiv4 (m : ℕ) : (Fin (m + 1) → Fin 4) ≃ Fin 4 × (Fin m → Fin 4) where
  toFun f := (f 0, fun i => f i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv f := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  right_inv x := Prod.ext rfl (by ext i; simp)

private lemma prod_range_succ_zero (m : ℕ) (g : ℕ → ℝ) :
    (Finset.range (m + 1)).prod g = g 0 * (Finset.range m).prod (fun k => g (k + 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_range_succ (fun j => g (j + 1)) k]
    ring

private lemma sum_chordless_tail :
    ∀ (m : ℕ) (s : List Dir), s.length = 9 →
      ∑ f : Fin m → Fin 4,
        (if isChordless (s ++ List.ofFn (fun i => toDir (f i))) then
          (Finset.range m).prod (fun t => edgeFactor (((s ++ List.ofFn (fun i => toDir (f i))).drop t).take 10))
         else 0) ≤ W_tail s m
  | 0, s, _ => by
    simp only [W_tail, Fintype.sum_unique, List.ofFn_zero, List.append_nil]
    split_ifs <;> norm_num
  | m + 1, s, hs9 => by
    rw [Fintype.sum_equiv (finSuccEquiv4 m) _
      (fun x =>
        let ds := s ++ toDir x.1 :: List.ofFn (fun i => toDir (x.2 i))
        if isChordless ds then
          (Finset.range (m + 1)).prod (fun t => edgeFactor ((ds.drop t).take 10))
        else 0)
      (fun f => by
        simp only [finSuccEquiv4, Equiv.coe_fn_mk]
        have hof : List.ofFn (fun i => toDir (f i)) = toDir (f 0) :: List.ofFn (fun i => toDir (f i.succ)) :=
          List.ofFn_succ
        rw [hof]; rfl)]
    rw [Fintype.sum_prod_type]
    have hsplit_inner : ∀ (d0 : Fin 4),
        (∑ g : Fin m → Fin 4,
          if isChordless (s ++ toDir d0 :: List.ofFn (fun i => toDir (g i))) = true then
            (Finset.range (m + 1)).prod (fun t =>
              edgeFactor (((s ++ toDir d0 :: List.ofFn (fun i => toDir (g i))).drop t).take 10))
          else 0) ≤
        if isChordless (s ++ [toDir d0]) then
          edgeFactor (s ++ [toDir d0]) * W_tail (s ++ [toDir d0]).tail m
        else 0 := by
      intro d0
      set d := toDir d0
      have hterm_le : ∀ (g : Fin m → Fin 4),
          (if isChordless (s ++ d :: List.ofFn (fun i => toDir (g i))) = true then
            (Finset.range (m + 1)).prod (fun t =>
              edgeFactor (((s ++ d :: List.ofFn (fun i => toDir (g i))).drop t).take 10))
           else 0) ≤
          if isChordless (s ++ [d]) then
            edgeFactor (s ++ [d]) *
              (if isChordless ((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))) = true then
                (Finset.range m).prod (fun k =>
                  edgeFactor ((((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))).drop k).take 10))
               else 0)
          else 0 := by
        intro g
        by_cases hfull : isChordless (s ++ d :: List.ofFn (fun i => toDir (g i))) = true
        · have hpre : isChordless (s ++ [d]) = true := by
            have h1 := isChordless_take hfull 10
            have htake10 : (s ++ d :: List.ofFn (fun i => toDir (g i))).take 10 = s ++ [d] := by
              rw [show s ++ d :: List.ofFn (fun i => toDir (g i)) = (s ++ [d]) ++ List.ofFn (fun i => toDir (g i)) by simp,
                List.take_left' (by simp [hs9])]
            rwa [htake10] at h1
          have htl_eq : (s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i)) =
              (s ++ d :: List.ofFn (fun i => toDir (g i))).tail := by
            cases s with
            | nil => simp at hs9
            | cons x xs => simp
          have htl : isChordless ((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))) = true := by
            rw [htl_eq]
            exact isChordless_tail hfull
          simp only [hfull, hpre, htl, ↓reduceIte]
          rw [prod_range_succ_zero]
          have h0 : ((s ++ d :: List.ofFn (fun i => toDir (g i))).drop 0).take 10 = s ++ [d] := by
            simp only [List.drop_zero]
            rw [show s ++ d :: List.ofFn (fun i => toDir (g i)) = (s ++ [d]) ++ List.ofFn (fun i => toDir (g i)) by simp,
              List.take_left' (by simp [hs9])]
          have hrest : ∀ k, ((s ++ d :: List.ofFn (fun i => toDir (g i))).drop (k + 1)).take 10 =
              (((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))).drop k).take 10 := by
            intro k
            rw [htl_eq, ← List.drop_one, List.drop_drop, Nat.add_comm 1 k]
          rw [h0]
          apply le_of_eq
          congr 1
          apply Finset.prod_congr rfl
          intro k _
          rw [hrest k]
        · simp only [hfull, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · apply mul_nonneg (edgeFactor_nonneg _)
            apply Finset.prod_nonneg
            intro k _
            exact edgeFactor_nonneg _
          · simp
          · exact le_rfl
      calc (∑ g : Fin m → Fin 4,
            if isChordless (s ++ d :: List.ofFn (fun i => toDir (g i))) = true then
              (Finset.range (m + 1)).prod (fun t =>
                edgeFactor (((s ++ d :: List.ofFn (fun i => toDir (g i))).drop t).take 10))
            else 0)
          ≤ ∑ g : Fin m → Fin 4,
              if isChordless (s ++ [d]) then
                edgeFactor (s ++ [d]) *
                  (if isChordless ((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))) = true then
                    (Finset.range m).prod (fun k =>
                      edgeFactor ((((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))).drop k).take 10))
                   else 0)
              else 0 := Finset.sum_le_sum (fun g _ => hterm_le g)
        _ = if isChordless (s ++ [d]) then
              edgeFactor (s ++ [d]) * (∑ g : Fin m → Fin 4,
                if isChordless ((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))) = true then
                  (Finset.range m).prod (fun k =>
                    edgeFactor ((((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))).drop k).take 10))
                else 0)
            else 0 := by
              by_cases hch : isChordless (s ++ [d]) = true
              · simp [hch, Finset.mul_sum]
              · simp [hch]
        _ ≤ if isChordless (s ++ [d]) then
              edgeFactor (s ++ [d]) * W_tail (s ++ [d]).tail m
            else 0 := by
              by_cases hch : isChordless (s ++ [d]) = true
              · simp only [hch, ↓reduceIte]
                apply mul_le_mul_of_nonneg_left _ (edgeFactor_nonneg _)
                exact sum_chordless_tail m (s ++ [d]).tail (by simp [hs9])
              · simp [hch]
    have hsum4 : (∑ d0 : Fin 4, ∑ g : Fin m → Fin 4,
        if isChordless (s ++ toDir d0 :: List.ofFn (fun i => toDir (g i))) = true then
          (Finset.range (m + 1)).prod (fun t =>
            edgeFactor (((s ++ toDir d0 :: List.ofFn (fun i => toDir (g i))).drop t).take 10))
        else 0) ≤
        ∑ d0 : Fin 4,
          if isChordless (s ++ [toDir d0]) then
            edgeFactor (s ++ [toDir d0]) * W_tail (s ++ [toDir d0]).tail m
          else 0 := Finset.sum_le_sum (fun d0 _ => hsplit_inner d0)
    rw [W_tail, ← sum_fin4_eq_dir_all]
    exact hsum4

private def appendFinEquiv (a b : ℕ) : (Fin a → Fin 4) × (Fin b → Fin 4) ≃ (Fin (a + b) → Fin 4) where
  toFun x i :=
    if h : i.1 < a then x.1 ⟨i.1, h⟩
    else x.2 ⟨i.1 - a, by omega⟩
  invFun f := (fun i => f ⟨i.1, by omega⟩, fun j => f ⟨a + j.1, by omega⟩)
  left_inv x := by
    ext i
    · simp
    · simp
  right_inv f := by
    funext i
    dsimp
    split_ifs with h
    · rfl
    · apply congrArg f; apply Fin.ext; dsimp; omega

private lemma ofFn_appendFinEquiv (a b : ℕ) (f1 : Fin a → Fin 4) (f2 : Fin b → Fin 4) :
    List.ofFn (fun i => toDir (appendFinEquiv a b (f1, f2) i)) =
      List.ofFn (fun i => toDir (f1 i)) ++ List.ofFn (fun i => toDir (f2 i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, appendFinEquiv, Equiv.coe_fn_mk]
    split_ifs with h
    · rw [List.getElem_append_left (by simp [h])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp

private lemma armTrue_card_fixed_len (hc : PerronChecks) (w r : ℕ) (x0 : Fin w) (L : ℕ) (hL9 : 9 ≤ L) :
    ∑ f : Fin L → Fin 4,
      (if isChordless (List.ofFn (fun i => toDir (f i))) then
        ((Finset.univ.filter (fun a : CellColouring w r =>
          armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card : ℝ)
       else 0) ≤
      (Fintype.card (CellColouring w r) : ℝ) * 3584 * (999 / 1000 : ℝ) ^ (L - 9) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = 9 + m := ⟨L - 9, by omega⟩
  simp only [Nat.add_sub_cancel_left]
  rw [Fintype.sum_equiv (appendFinEquiv 9 m).symm _
    (fun x : (Fin 9 → Fin 4) × (Fin m → Fin 4) =>
      let s := List.ofFn (fun i => toDir (x.1 i))
      let tail := List.ofFn (fun i => toDir (x.2 i))
      if isChordless (s ++ tail) then
        ((Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, s ++ tail))).card : ℝ)
      else 0)
    (fun f => by
      dsimp only
      simp only [appendFinEquiv, Equiv.coe_fn_symm_mk]
      have heq_f : List.ofFn (fun i => toDir (f i)) =
          List.ofFn (fun i : Fin 9 => toDir (f ⟨i.1, by have := i.isLt; omega⟩)) ++
          List.ofFn (fun j : Fin m => toDir (f ⟨9 + j.1, by have := j.isLt; omega⟩)) := by
        rw [← ofFn_appendFinEquiv]
        congr 1; funext i
        dsimp [appendFinEquiv]
        split_ifs with h
        · rfl
        · exact congrArg (fun k => toDir (f k)) (Fin.ext (by dsimp; omega))
      rw [heq_f]; rfl)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ f9 : Fin 9 → Fin 4,
      (∑ fm : Fin m → Fin 4,
        if isChordless (List.ofFn (fun i => toDir (f9 i)) ++ List.ofFn (fun i => toDir (fm i))) then
          ((Finset.univ.filter (fun a : CellColouring w r =>
            armPathCoords a = some (x0, List.ofFn (fun i => toDir (f9 i)) ++
              List.ofFn (fun i => toDir (fm i))))).card : ℝ)
        else 0) ≤
      (Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 * (14 * (999 / 1000 : ℝ) ^ m) := by
    intro f9
    set s := List.ofFn (fun i => toDir (f9 i))
    have hs9 : s.length = 9 := by simp [s]
    by_cases hch_s : isChordless s = true
    · have hterm : ∀ fm : Fin m → Fin 4,
          (if isChordless (s ++ List.ofFn (fun i => toDir (fm i))) then
            ((Finset.univ.filter (fun a : CellColouring w r =>
              armPathCoords a = some (x0, s ++ List.ofFn (fun i => toDir (fm i))))).card : ℝ)
           else 0) ≤
          ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10) *
            (if isChordless (s ++ List.ofFn (fun i => toDir (fm i))) then
              (Finset.range m).prod (fun t =>
                edgeFactor (((s ++ List.ofFn (fun i => toDir (fm i))).drop t).take 10))
             else 0) := by
        intro fm
        by_cases hch : isChordless (s ++ List.ofFn (fun i => toDir (fm i))) = true
        · simp only [hch, ↓reduceIte]
          have hfib := fiber_card_bound hc w r x0 (s ++ List.ofFn (fun i => toDir (fm i))) (by simp [s])
          simpa [s, hs9, mul_assoc] using hfib
        · simp [hch]
      calc (∑ fm : Fin m → Fin 4,
            if isChordless (s ++ List.ofFn (fun i => toDir (fm i))) then
              ((Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, s ++ List.ofFn (fun i => toDir (fm i))))).card : ℝ)
            else 0)
          ≤ ∑ fm : Fin m → Fin 4,
              ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10) *
                (if isChordless (s ++ List.ofFn (fun i => toDir (fm i))) then
                  (Finset.range m).prod (fun t =>
                    edgeFactor (((s ++ List.ofFn (fun i => toDir (fm i))).drop t).take 10))
                 else 0) := Finset.sum_le_sum (fun fm _ => hterm fm)
        _ = ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10) *
              (∑ fm : Fin m → Fin 4,
                if isChordless (s ++ List.ofFn (fun i => toDir (fm i))) then
                  (Finset.range m).prod (fun t =>
                    edgeFactor (((s ++ List.ofFn (fun i => toDir (fm i))).drop t).take 10))
                 else 0) := by rw [← Finset.mul_sum]
        _ ≤ ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10) * W_tail s m := by
            apply mul_le_mul_of_nonneg_left (sum_chordless_tail m s hs9) (by positivity)
        _ ≤ ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10) * (14 * (999 / 1000 : ℝ) ^ m) := by
            apply mul_le_mul_of_nonneg_left (W_tail_le_14 hc m s hs9 hch_s) (by positivity)
        _ = (Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 * (14 * (999 / 1000 : ℝ) ^ m) := by
            ring
    · have hzero : ∀ fm : Fin m → Fin 4,
          isChordless (s ++ List.ofFn (fun i => toDir (fm i))) = false := by
        intro fm
        apply Bool.eq_false_iff.mpr
        intro htr
        have h1 := isChordless_take htr 9
        rw [List.take_left' hs9] at h1
        exact hch_s h1
      simp only [hzero, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
      positivity
  have houter : (∑ x : Fin 9 → Fin 4, ∑ y : Fin m → Fin 4,
        if isChordless (List.ofFn (fun i => toDir (x i)) ++ List.ofFn (fun i => toDir (y i))) = true then
          ((Finset.univ.filter (fun a : CellColouring w r =>
            armPathCoords a = some (x0, List.ofFn (fun i => toDir (x i)) ++
              List.ofFn (fun i => toDir (y i))))).card : ℝ)
        else 0) ≤
      (4 : ℝ) ^ 9 * ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 *
        (14 * (999 / 1000 : ℝ) ^ m)) := by
    calc _ ≤ ∑ _f9 : Fin 9 → Fin 4,
          ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 * (14 * (999 / 1000 : ℝ) ^ m)) :=
            Finset.sum_le_sum (fun f9 _ => hinner f9)
      _ = ((Fintype.card (Fin 9 → Fin 4) : ℕ) : ℝ) *
          ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 * (14 * (999 / 1000 : ℝ) ^ m)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (4 : ℝ) ^ 9 * ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 *
          (14 * (999 / 1000 : ℝ) ^ m)) := by
            congr 1
            simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  calc (∑ x : Fin 9 → Fin 4, ∑ y : Fin m → Fin 4,
        if isChordless (List.ofFn (fun i => toDir (x i)) ++ List.ofFn (fun i => toDir (y i))) = true then
          ((Finset.univ.filter (fun a : CellColouring w r =>
            armPathCoords a = some (x0, List.ofFn (fun i => toDir (x i)) ++
              List.ofFn (fun i => toDir (y i))))).card : ℝ)
        else 0)
      ≤ (4 : ℝ) ^ 9 * ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 *
          (14 * (999 / 1000 : ℝ) ^ m)) := houter
    _ = (Fintype.card (CellColouring w r) : ℝ) * 3584 * (999 / 1000 : ℝ) ^ m := by ring

private lemma geom_999_bound (n : ℕ) :
    ∑ k ∈ Finset.range n, (999 / 1000 : ℝ) ^ k ≤ 1000 := by
  have heq : ∀ k : ℕ, ∑ j ∈ Finset.range k, (999 / 1000 : ℝ) ^ j = 1000 * (1 - (999 / 1000 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq n]
  have hnonneg : (0 : ℝ) ≤ (999 / 1000 : ℝ) ^ n := by positivity
  linarith

private lemma armTrue_card_bound (hc : PerronChecks) (w r : ℕ) (_hw : 1 ≤ w) (hr : 9 ≤ r) :
    (countEvent (@armTrue w r) : ℝ) ≤
      (Fintype.card (CellColouring w r) : ℝ) * (7168000 * (w : ℝ) * (999 / 1000 : ℝ) ^ r) := by
  classical
  have hcover : Finset.univ.filter (@armTrue w r) ⊆
      Finset.univ.biUnion fun x0 : Fin w =>
        (Finset.Ico r (w * (2 * r + 2))).biUnion fun L =>
          Finset.univ.biUnion fun f : Fin L → Fin 4 =>
            Finset.univ.filter (fun a : CellColouring w r =>
              armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i)))) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases armPathCoords_some_of_armTrue ha with ⟨x0, ds, hcoords⟩
    rcases armPathCoords_spec hcoords with ⟨_, _, _, _, _, _, _, hr_le, h_lt, _, _⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_Ico, Finset.mem_filter, true_and]
    refine ⟨x0, ds.length, ⟨hr_le, h_lt⟩, fun i => ofDir ds[i.1], ?_⟩
    have hof : List.ofFn (fun i : Fin ds.length => toDir (ofDir ds[i.1])) = ds := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [toDir_ofDir]
    rwa [hof]
  have hcard_all : (Finset.univ.filter (@armTrue w r)).card ≤
      ∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
        ∑ f : Fin L → Fin 4,
          (if isChordless (List.ofFn (fun i => toDir (f i))) then
            (Finset.univ.filter (fun a : CellColouring w r =>
              armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card
           else 0) := by
    calc (Finset.univ.filter (@armTrue w r)).card
        ≤ _ := Finset.card_le_card hcover
      _ ≤ ∑ x0 : Fin w, ((Finset.Ico r (w * (2 * r + 2))).biUnion fun L =>
            Finset.univ.biUnion fun f : Fin L → Fin 4 =>
              Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card := Finset.card_biUnion_le
      _ ≤ ∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
            (Finset.univ.biUnion fun f : Fin L → Fin 4 =>
              Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
            ∑ f : Fin L → Fin 4,
              (Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card :=
          Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
      _ = ∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
            ∑ f : Fin L → Fin 4,
              if isChordless (List.ofFn (fun i => toDir (f i))) then
                (Finset.univ.filter (fun a : CellColouring w r =>
                  armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card
              else 0 := by
          congr 1; funext x0
          congr 1; funext L
          congr 1; funext f
          by_cases hch : isChordless (List.ofFn (fun i => toDir (f i))) = true
          · simp [hch]
          · simp only [hch, Bool.false_eq_true, ↓reduceIte]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a _ hcoords
            rcases armPathCoords_spec hcoords with ⟨γ, harm, _, _, _, hds_eq, _, _, _, _, hchord⟩
            have hch' := isChordless_subseg_of_chordless harm.2.2.1 harm.1 hchord 0 (stepsOf γ).length (Nat.zero_le _)
            simp only [List.drop_zero, List.take_length, hds_eq] at hch'
            rw [hch'] at hch
            simp at hch
  have hcast_all : (countEvent (@armTrue w r) : ℝ) ≤
      ∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
        ∑ f : Fin L → Fin 4,
          (if isChordless (List.ofFn (fun i => toDir (f i))) then
            ((Finset.univ.filter (fun a : CellColouring w r =>
              armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card : ℝ)
           else 0) := by
    have h1 : (countEvent (@armTrue w r) : ℝ) = ((Finset.univ.filter (@armTrue w r)).card : ℝ) := by
      simp [countEvent]
    rw [h1]
    have hcR : ((Finset.univ.filter (@armTrue w r)).card : ℝ) ≤
        ((∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
          ∑ f : Fin L → Fin 4,
            (if isChordless (List.ofFn (fun i => toDir (f i))) then
              (Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card
             else 0) : ℕ) : ℝ) := by
      exact_mod_cast hcard_all
    simpa [Nat.cast_sum, apply_ite (Nat.cast (R := ℝ)), Nat.cast_zero] using hcR
  have hlen_sum : ∀ x0 : Fin w,
      (∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
        ∑ f : Fin L → Fin 4,
          if isChordless (List.ofFn (fun i => toDir (f i))) then
            ((Finset.univ.filter (fun a : CellColouring w r =>
              armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card : ℝ)
          else 0) ≤
      (Fintype.card (CellColouring w r) : ℝ) * (7168000 * (999 / 1000 : ℝ) ^ r) := by
    intro x0
    calc (∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
          ∑ f : Fin L → Fin 4,
            if isChordless (List.ofFn (fun i => toDir (f i))) then
              ((Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card : ℝ)
            else 0)
        ≤ ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
            ((Fintype.card (CellColouring w r) : ℝ) * 3584 * (999 / 1000 : ℝ) ^ (L - 9)) := by
            apply Finset.sum_le_sum
            intro L hL
            rw [Finset.mem_Ico] at hL
            exact armTrue_card_fixed_len hc w r x0 L (by omega)
      _ = ((Fintype.card (CellColouring w r) : ℝ) * 3584) *
            ∑ L ∈ Finset.Ico r (w * (2 * r + 2)), (999 / 1000 : ℝ) ^ (L - 9) := by
            simp only [mul_assoc, ← Finset.mul_sum]
      _ = ((Fintype.card (CellColouring w r) : ℝ) * 3584) *
            ∑ k ∈ Finset.range (w * (2 * r + 2) - r), (999 / 1000 : ℝ) ^ ((r + k) - 9) := by
            congr 1
            rw [Finset.sum_Ico_eq_sum_range]
      _ = ((Fintype.card (CellColouring w r) : ℝ) * 3584 * (999 / 1000 : ℝ) ^ (r - 9)) *
            ∑ k ∈ Finset.range (w * (2 * r + 2) - r), (999 / 1000 : ℝ) ^ k := by
            have hpow_k : ∀ k : ℕ, (999 / 1000 : ℝ) ^ ((r + k) - 9) =
                (999 / 1000 : ℝ) ^ (r - 9) * (999 / 1000 : ℝ) ^ k := by
              intro k
              rw [show (r + k) - 9 = (r - 9) + k by omega, pow_add]
            simp only [hpow_k, ← Finset.mul_sum]
            ring
      _ ≤ ((Fintype.card (CellColouring w r) : ℝ) * 3584 * (2 * (999 / 1000 : ℝ) ^ r)) * 1000 := by
            apply mul_le_mul _ (geom_999_bound _) (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h2pow9 : (1 : ℝ) ≤ 2 * (999 / 1000 : ℝ) ^ 9 := by norm_num
            calc (999 / 1000 : ℝ) ^ (r - 9)
                = (999 / 1000 : ℝ) ^ (r - 9) * 1 := (mul_one _).symm
              _ ≤ (999 / 1000 : ℝ) ^ (r - 9) * (2 * (999 / 1000 : ℝ) ^ 9) :=
                  mul_le_mul_of_nonneg_left h2pow9 (by positivity)
              _ = 2 * ((999 / 1000 : ℝ) ^ (r - 9) * (999 / 1000 : ℝ) ^ 9) := by ring
              _ = 2 * (999 / 1000 : ℝ) ^ r := by rw [← pow_add, show r - 9 + 9 = r by omega]
      _ = (Fintype.card (CellColouring w r) : ℝ) * (7168000 * (999 / 1000 : ℝ) ^ r) := by ring
  have houter := Finset.sum_le_sum (fun x0 (_ : x0 ∈ Finset.univ) => hlen_sum x0)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at houter
  calc (countEvent (@armTrue w r) : ℝ)
      ≤ ∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
          ∑ f : Fin L → Fin 4,
            if isChordless (List.ofFn (fun i => toDir (f i))) then
              ((Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card : ℝ)
            else 0 := hcast_all
    _ ≤ (w : ℝ) * ((Fintype.card (CellColouring w r) : ℝ) * (7168000 * (999 / 1000 : ℝ) ^ r)) := houter
    _ = (Fintype.card (CellColouring w r) : ℝ) * (7168000 * (w : ℝ) * (999 / 1000 : ℝ) ^ r) := by ring

private lemma arm_false_of_w_zero {r : ℕ} (a : CellColouring 0 r) : ¬ arm a := by
  rintro ⟨x, y, (⟨⟨_, hx, _⟩, _, _⟩ | ⟨⟨_, hx, _⟩, _, _⟩)⟩ <;> omega

private theorem solution_of_checks (hc : PerronChecks) :
    ∃ C : ℝ, 0 < C ∧ ∀ w r : ℕ,
      (countEvent (@arm w r) : ℝ) ≤
        (Fintype.card (CellColouring w r) : ℝ) * (C * (w : ℝ) * Real.exp (-(r : ℝ) / C)) := by
  refine ⟨20000000, by norm_num, fun w r => ?_⟩
  by_cases hw : w = 0
  · subst hw
    have hc0 : countEvent (@arm 0 r) = 0 := by
      classical
      rw [countEvent, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _
      exact arm_false_of_w_zero a
    simp [hc0]
  · have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr hw
    have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
    by_cases hr : r < 9
    · have hc_le : (countEvent (@arm w r) : ℝ) ≤ (Fintype.card (CellColouring w r) : ℝ) := by
        classical
        exact_mod_cast Finset.card_filter_le (Finset.univ : Finset (CellColouring w r)) (@arm w r)
      have hrR : (r : ℝ) ≤ 8 := by exact_mod_cast (show r ≤ 8 by omega)
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(r : ℝ) / 20000000) := by
        have h1 : (1 / 2 : ℝ) ≤ (-1 / 2 : ℝ) + 1 := by norm_num
        have h2 : (-1 / 2 : ℝ) + 1 ≤ Real.exp (-1 / 2 : ℝ) := Real.add_one_le_exp (-1 / 2)
        have h3 : Real.exp (-1 / 2 : ℝ) ≤ Real.exp (-(r : ℝ) / 20000000) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hC_ge : (1 : ℝ) ≤ 20000000 * (w : ℝ) * Real.exp (-(r : ℝ) / 20000000) := by
        calc (1 : ℝ) ≤ 10000000 * (w : ℝ) := by linarith
          _ = 20000000 * (w : ℝ) * (1 / 2 : ℝ) := by ring
          _ ≤ 20000000 * (w : ℝ) * Real.exp (-(r : ℝ) / 20000000) := by
              apply mul_le_mul_of_nonneg_left hexp (by positivity)
      calc (countEvent (@arm w r) : ℝ)
          ≤ (Fintype.card (CellColouring w r) : ℝ) * 1 := by simpa using hc_le
        _ ≤ (Fintype.card (CellColouring w r) : ℝ) * (20000000 * (w : ℝ) * Real.exp (-(r : ℝ) / 20000000)) :=
            mul_le_mul_of_nonneg_left hC_ge (by positivity)
    · have hr9 : 9 ≤ r := by omega
      have h2 := count_arm_le_two_armTrue w r
      have h2R : (countEvent (@arm w r) : ℝ) ≤ 2 * (countEvent (@armTrue w r) : ℝ) := by
        exact_mod_cast h2
      have hb := armTrue_card_bound hc w r hw1 hr9
      have hexp_step : (999 / 1000 : ℝ) ≤ Real.exp (-1 / 1000 : ℝ) := by
        have := Real.add_one_le_exp (-1 / 1000 : ℝ)
        linarith
      have hexp_r : (999 / 1000 : ℝ) ^ r ≤ Real.exp (-(r : ℝ) / 20000000) := by
        calc (999 / 1000 : ℝ) ^ r
            ≤ (Real.exp (-1 / 1000 : ℝ)) ^ r := pow_le_pow_left₀ (by norm_num) hexp_step r
          _ = Real.exp ((r : ℝ) * (-1 / 1000 : ℝ)) := (Real.exp_nat_mul (-1 / 1000 : ℝ) r).symm
          _ ≤ Real.exp (-(r : ℝ) / 20000000) :=
              Real.exp_le_exp.mpr (by
                have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
                linarith)
      calc (countEvent (@arm w r) : ℝ)
          ≤ 2 * (countEvent (@armTrue w r) : ℝ) := h2R
        _ ≤ 2 * ((Fintype.card (CellColouring w r) : ℝ) * (7168000 * (w : ℝ) * (999 / 1000 : ℝ) ^ r)) := by
            linarith
        _ = (Fintype.card (CellColouring w r) : ℝ) * (14336000 * (w : ℝ) * (999 / 1000 : ℝ) ^ r) := by ring
        _ ≤ (Fintype.card (CellColouring w r) : ℝ) * (20000000 * (w : ℝ) * Real.exp (-(r : ℝ) / 20000000)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc 14336000 * (w : ℝ) * (999 / 1000 : ℝ) ^ r
                ≤ 14336000 * (w : ℝ) * Real.exp (-(r : ℝ) / 20000000) := by
                    apply mul_le_mul_of_nonneg_left hexp_r (by positivity)
              _ ≤ 20000000 * (w : ℝ) * Real.exp (-(r : ℝ) / 20000000) := by
                    have hwe : 0 ≤ (w : ℝ) * Real.exp (-(r : ℝ) / 20000000) := by positivity
                    linarith

private theorem t_pats_valid : ∀ p : Fin 30, checkPatValid (patArr p) = true := by
  decide +kernel

private theorem t_no_distant : ∀ p1 p2 : Fin 30, checkNoDistant (patArr p1) (patArr p2) = true := by
  decide +kernel

private theorem t_touching : ∀ p1 p2 : Fin 30, checkTouchingPair p1 p2 = true := by
  decide +kernel

private theorem perron_p3_0 : checkCanon 6 false 0 (13, 10) [(13, 10), (12, 10), (11, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_1 : checkCanon 6 true 2 (12, 11) [(12, 11), (12, 10), (11, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_2 : checkCanon 6 true 8 (12, 11) [(12, 11), (11, 11), (11, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_3 : checkCanon 6 true 10 (11, 12) [(11, 12), (11, 11), (11, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_4 : checkCanon 6 false 21 (7, 10) [(7, 10), (8, 10), (9, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_5 : checkCanon 6 true 22 (8, 11) [(8, 11), (8, 10), (9, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_6 : checkCanon 6 true 25 (8, 11) [(8, 11), (9, 11), (9, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_7 : checkCanon 6 true 26 (9, 12) [(9, 12), (9, 11), (9, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_8 : checkCanon 6 true 32 (12, 11) [(12, 11), (11, 11), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_9 : checkCanon 6 true 34 (11, 12) [(11, 12), (11, 11), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_10 : checkCanon 6 true 37 (8, 11) [(8, 11), (9, 11), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_11 : checkCanon 6 true 38 (9, 12) [(9, 12), (9, 11), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_12 : checkCanon 6 true 40 (11, 12) [(11, 12), (10, 12), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_13 : checkCanon 6 true 41 (9, 12) [(9, 12), (10, 12), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_14 : checkCanon 6 true 42 (10, 13) [(10, 13), (10, 12), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3List :
    p3List.all (fun t => checkCanon 6 t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  simp only [p3List, List.all_cons, List.all_nil, Bool.and_true, perron_p3_0, perron_p3_1, perron_p3_2, perron_p3_3, perron_p3_4, perron_p3_5, perron_p3_6, perron_p3_7, perron_p3_8, perron_p3_9, perron_p3_10, perron_p3_11, perron_p3_12, perron_p3_13, perron_p3_14]

theorem solution : OMA.R_mo_463658_R1.H3 :=
  solution_of_checks ⟨t_pats_valid, t_no_distant, t_touching, perron_p3List⟩

end MO463658H3

theorem OMA.solution : OMA.R_mo_463658_R1.H3 := MO463658H3.solution
