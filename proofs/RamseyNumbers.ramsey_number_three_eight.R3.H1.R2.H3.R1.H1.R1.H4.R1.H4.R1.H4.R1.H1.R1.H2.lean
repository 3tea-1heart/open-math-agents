import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

-- Credit: @lfzax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H1.lean

namespace R38Unit21Proof

open Finset SimpleGraph
open scoped Classical

private def row7 (p : Nat) (i : Fin 21) : Nat :=
  (p >>> (7 * i.val)) &&& 127

private def row21 (m : Nat) (i : Fin 21) : Nat :=
  (m >>> (21 * i.val)) &&& 2097151

private def rows (p : Nat) (i : Fin 21) : Finset (Fin 7) :=
  univ.filter fun x => (row7 p i).testBit x.val

private def Impossible (p : Nat) : Prop :=
  ∀ G : SimpleGraph (Fin 21), G.CliqueFree 3 →
    (∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j)) →
    (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion (rows p)).card) → False

private def vertices : List (Fin 21) := List.finRange 21

private def pop7 (b : Nat) : Nat :=
  (b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 3) &&& 1) +
  ((b >>> 4) &&& 1) + ((b >>> 5) &&& 1) + ((b >>> 6) &&& 1)

private def labelBits (p : Nat) (s : List (Fin 21)) : Nat :=
  s.foldr (fun i a => row7 p i ||| a) 0

private def addEdge (m : Nat) (i j : Fin 21) : Nat :=
  m ||| (1 <<< (21 * i.val + j.val)) ||| (1 <<< (21 * j.val + i.val))

private theorem bitAt_eq_testBit (n k : Nat) :
    ((n >>> k) &&& 1) = if n.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  cases h : n.testBit k
  · simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h
    simp; omega
  · simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
    simp [h]

private theorem pop7_eq_card (b : Nat) :
    pop7 b = (univ.filter fun x : Fin 7 => b.testBit x.val = true).card := by
  have hmod : ∀ n : Fin 128, pop7 n.val = (univ.filter fun x : Fin 7 => n.val.testBit x.val = true).card := by
    decide +kernel
  have hbit (k : Nat) (hk : k < 7) : b.testBit k = (b % 2 ^ 7).testBit k := by
    rw [Nat.testBit_mod_two_pow]; simp [hk]
  have h1 : pop7 b = pop7 (b % 2 ^ 7) := by
    have hb (k : Nat) (hk : k < 7) : ((b >>> k) &&& 1) = (((b % 2 ^ 7) >>> k) &&& 1) := by
      rw [bitAt_eq_testBit, bitAt_eq_testBit, hbit k hk]
    unfold pop7
    have h0 : (b &&& 1) = ((b % 2 ^ 7) &&& 1) := by
      have := hb 0 (by omega)
      simpa only [Nat.shiftRight_zero] using this
    rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), hb 5 (by omega), hb 6 (by omega)]
  have h2 : (univ.filter fun x : Fin 7 => b.testBit x.val = true) =
      (univ.filter fun x : Fin 7 => (b % 2 ^ 7).testBit x.val = true) := by
    ext x
    simp [hbit x.val x.isLt]
  rw [h1, h2]
  exact hmod ⟨b % 2 ^ 7, Nat.mod_lt b (by decide)⟩

private theorem labels_bound (p : Nat) (s : List (Fin 21)) :
    (s.toFinset.biUnion (rows p)).card ≤ pop7 (labelBits p s) := by
  rw [pop7_eq_card]
  apply card_le_card
  intro x hx0
  obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx0
  have hit : (row7 p i).testBit x.val = true := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ x, ?_⟩
  have mem := List.mem_toFinset.mp hi
  clear hi hx hx0
  unfold labelBits
  induction s with
  | nil => simp at mem
  | cons j s ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Or.inl hit
    · exact Or.inr (ih tail)

private def Known (G : SimpleGraph (Fin 21)) (m : Nat) : Prop :=
  ∀ i j : Fin 21, m.testBit (21 * i.val + j.val) = true → G.Adj i j

private theorem add_sound {G : SimpleGraph (Fin 21)} {m : Nat} (kn : Known G m)
    {i j : Fin 21} (e : G.Adj i j) : Known G (addEdge m i j) := by
  intro x y hit
  simp only [addEdge, Nat.shiftLeft_eq, one_mul, Nat.testBit_or, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hit
  rcases hit with (old | fwd) | rev
  · exact kn x y old
  · rw [show x = i by omega, show y = j by omega]; exact e
  · rw [show x = j by omega, show y = i by omega]; exact e.symm

private theorem row7_eq_mod (p : Nat) (i : Fin 21) :
    row7 p i = (p >>> (7 * i.val)) % 2 ^ 7 := by
  unfold row7
  exact Nat.and_two_pow_sub_one_eq_mod (p >>> (7 * i.val)) 7

private theorem row21_eq_mod (m : Nat) (i : Fin 21) :
    row21 m i = (m >>> (21 * i.val)) % 2 ^ 21 := by
  unfold row21
  exact Nat.and_two_pow_sub_one_eq_mod (m >>> (21 * i.val)) 21

private theorem possible_of_edge {G : SimpleGraph (Fin 21)} {p m : Nat}
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j))
    (kn : Known G m) {i j : Fin 21} (e : G.Adj i j) :
    row7 p i &&& row7 p j = 0 ∧ row21 m i &&& row21 m j = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 7
    · apply Bool.eq_false_iff.mpr
      intro h
      rw [Bool.and_eq_true] at h
      exact disjoint_left.mp (apart i j e)
        (mem_filter.mpr ⟨mem_univ (⟨k, hk⟩ : Fin 7), h.1⟩)
        (mem_filter.mpr ⟨mem_univ (⟨k, hk⟩ : Fin 7), h.2⟩)
    · rw [row7_eq_mod p i, Nat.testBit_mod_two_pow]
      simp [hk]
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 21
    · apply Bool.eq_false_iff.mpr
      intro h
      rw [Bool.and_eq_true, row21_eq_mod, row21_eq_mod,
        Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight] at h
      simp only [hk, decide_true, Bool.true_and] at h
      exact tri {i, j, ⟨k, hk⟩} (is3Clique_triple_iff.mpr ⟨e, kn i ⟨k, hk⟩ h.1, kn j ⟨k, hk⟩ h.2⟩)
    · rw [row21_eq_mod m i, Nat.testBit_mod_two_pow]
      simp [hk]

private def markedVertices : List (Fin 21) → Nat → List (Fin 21)
  | [], _ => []
  | i :: is, a =>
    if a == 0 then []
    else if a &&& 1 == 1 then i :: markedVertices is (a >>> 1)
    else markedVertices is (a >>> 1)

private theorem markedVertices_sublist : ∀ (is : List (Fin 21)) (a : Nat),
    (markedVertices is a).Sublist is
  | [], _ => .slnil
  | i :: is, a => by
    unfold markedVertices
    split
    · exact List.nil_sublist _
    · split
      · exact .cons_cons i (markedVertices_sublist is (a >>> 1))
      · exact .cons i (markedVertices_sublist is (a >>> 1))

private theorem markedVertices_nodup (a : Nat) : (markedVertices vertices a).Nodup :=
  (List.nodup_finRange 21).sublist (markedVertices_sublist vertices a)

private def walkInner (p m : Nat) (go : Fin 21 → Fin 21 → Nat → Option Nat)
    (i : Fin 21) (pi mi : Nat) : List (Fin 21) → Nat → Option Nat
  | [], w => some w
  | j :: js, w =>
    if (pi &&& row7 p j == 0) && (mi &&& row21 m j == 0) then
      match go i j w with
      | none => none
      | some q => walkInner p m go i pi mi js q
    else walkInner p m go i pi mi js w

private theorem walkInner_ok {p m : Nat} {go : Fin 21 → Fin 21 → Nat → Option Nat}
    {i : Fin 21} {pi mi : Nat} {s : List (Fin 21)} {w out : Nat}
    (ok : walkInner p m go i pi mi s w = some out) :
    ∀ j ∈ s, pi &&& row7 p j = 0 → mi &&& row21 m j = 0 → ∃ q r, go i j q = some r := by
  induction s generalizing w with
  | nil => simp
  | cons x xs ih =>
    rw [walkInner] at ok
    split at ok
    · rename_i hcond
      split at ok
      · contradiction
      · rename_i q hgo
        intro j hj h1 h2
        rcases List.mem_cons.mp hj with rfl | tail
        · exact ⟨w, q, hgo⟩
        · exact ih ok j tail h1 h2
    · rename_i hcond
      intro j hj h1 h2
      rcases List.mem_cons.mp hj with rfl | tail
      · simp [h1, h2] at hcond
      · exact ih ok j tail h1 h2

private def walkPairs (p m : Nat) (go : Fin 21 → Fin 21 → Nat → Option Nat) :
    List (Fin 21) → Nat → Option Nat
  | [], w => some w
  | i :: s, w =>
    match walkInner p m go i (row7 p i) (row21 m i) s w with
    | none => none
    | some q => walkPairs p m go s q

private theorem walkPairs_indep {G : SimpleGraph (Fin 21)} {p m : Nat}
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j))
    (kn : Known G m) {go : Fin 21 → Fin 21 → Nat → Option Nat}
    {s : List (Fin 21)} {w out : Nat}
    (ok : walkPairs p m go s w = some out)
    (no : ∀ i j q r, go i j q = some r → ¬ G.Adj i j) : Gᶜ.IsClique s.toFinset := by
  induction s generalizing w with
  | nil => simp
  | cons i s ih =>
    rw [walkPairs] at ok
    split at ok
    · contradiction
    · rename_i q hinner
      have miss (j : Fin 21) (hj : j ∈ s) (e : G.Adj i j) : False := by
        have hposs := possible_of_edge tri apart kn e
        obtain ⟨q0, r0, hgo⟩ := walkInner_ok hinner j hj hposs.1 hposs.2
        exact no i j q0 r0 hgo e
      have tail := ih ok
      intro x hx y hy ne
      rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | xs
      · rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | ys
        · exact (ne rfl).elim
        · exact ⟨ne, miss _ ys⟩
      · rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | ys
        · exact ⟨ne, fun e => miss _ xs e.symm⟩
        · exact tail (List.mem_toFinset.mpr xs) (List.mem_toFinset.mpr ys) ne

private def walk (p : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | k + 1, w, m =>
    let s := markedVertices vertices (w &&& 2097151)
    if pop7 (labelBits p s) < s.length then
      walkPairs p m (fun i j q => walk p k q (addEdge m i j)) s (w >>> 21)
    else none

private theorem walk_sound {G : SimpleGraph (Fin 21)} {p m : Nat}
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion (rows p)).card)
    {k w out : Nat} (kn : Known G m) (ok : walk p k w m = some out) : False := by
  induction k generalizing w m out with
  | zero => simp [walk] at ok
  | succ k ih =>
    rw [walk] at ok
    split at ok
    · rename_i test
      let s := markedVertices vertices (w &&& 2097151)
      have hind := walkPairs_indep tri apart kn ok (fun i j q r hgo edge => ih (add_sound kn edge) hgo)
      have bound := (hall _ hind).trans (labels_bound p s)
      have nd : s.Nodup := markedVertices_nodup (w &&& 2097151)
      rw [List.toFinset_card_of_nodup nd] at bound
      exact (not_lt_of_ge bound) test
    · contradiction

private def valid (x : Nat × Nat) : Bool := decide (walk x.1 64 x.2 0 = some 0)

private theorem sound (x : Nat × Nat) (ok : valid x = true) : Impossible x.1 := by
  intro G tri apart hall
  exact walk_sound tri apart hall (fun _ _ h => by simp at h) (of_decide_eq_true ok)

private theorem of_valid (xs : List (Nat × Nat)) (ok : xs.all valid = true) :
    ∀ p ∈ xs.map Prod.fst, Impossible p := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact sound e (List.all_eq_true.mp ok e he)

-- Fast BST membership check for certified p values
private inductive SetTree where
  | empty
  | node (v : Nat) (l r : SetTree)

private def SetTree.mem (x : Nat) : SetTree → Bool
  | .empty => false
  | .node v l r =>
    if x == v then true
    else if x < v then l.mem x
    else r.mem x

private def SetTree.All (P : Nat → Prop) : SetTree → Prop
  | .empty => True
  | .node v l r => P v ∧ l.All P ∧ r.All P

private theorem SetTree.mem_all {P : Nat → Prop} {t : SetTree} (ht : t.All P) {x : Nat}
    (hx : t.mem x = true) : P x := by
  induction t with
  | empty => simp [SetTree.mem] at hx
  | node v l r ihl ihr =>
    unfold SetTree.mem at hx
    split at hx
    · rename_i heq
      exact (beq_iff_eq.mp heq) ▸ ht.1
    · split at hx
      · exact ihl ht.2.1 hx
      · exact ihr ht.2.2 hx

private def buildTreeAux : Nat → List Nat → SetTree
  | 0, _ => .empty
  | _ + 1, [] => .empty
  | fuel + 1, xs =>
    let mid := xs.length / 2
    match xs.drop mid with
    | [] => .empty
    | v :: right => .node v (buildTreeAux fuel (xs.take mid)) (buildTreeAux fuel right)

private theorem buildTreeAux_all {P : Nat → Prop} :
    ∀ (fuel : Nat) (xs : List Nat), (∀ x ∈ xs, P x) → (buildTreeAux fuel xs).All P
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | fuel + 1, x :: xs, h => by
    unfold buildTreeAux
    dsimp only
    cases hdrop : (x :: xs).drop ((x :: xs).length / 2) with
    | nil => trivial
    | cons v right =>
      have hv_mem : v ∈ x :: xs := by
        have : v ∈ (x :: xs).drop ((x :: xs).length / 2) := by rw [hdrop]; simp
        exact List.mem_of_mem_drop this
      have hleft : ∀ y ∈ (x :: xs).take ((x :: xs).length / 2), P y :=
        fun y hy => h y (List.mem_of_mem_take hy)
      have hright : ∀ y ∈ right, P y := fun y hy => by
        have : y ∈ (x :: xs).drop ((x :: xs).length / 2) := by rw [hdrop]; exact List.mem_cons_of_mem v hy
        exact h y (List.mem_of_mem_drop this)
      exact ⟨h v hv_mem, buildTreeAux_all fuel _ hleft, buildTreeAux_all fuel _ hright⟩

-- Bitmask <-> Finset (Fin 7) bridge
private def ofMask (m : Nat) : Finset (Fin 7) :=
  univ.filter fun a : Fin 7 => m.testBit a.val = true

private lemma ofMask_lt_inj {m1 m2 : Nat} (h1 : m1 < 128) (h2 : m2 < 128)
    (heq : ofMask m1 = ofMask m2) : m1 = m2 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · have h := Finset.ext_iff.mp heq ⟨k, hk⟩
    simp only [ofMask, mem_filter, mem_univ, true_and] at h
    exact Bool.eq_iff_iff.mpr h
  · have hm1 : m1.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ k)))
    have hm2 : m2.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ k)))
    rw [hm1, hm2]

private def pack21Aux : Nat → List Nat → Nat
  | _, [] => 0
  | shift, m :: ms => (m <<< shift) ||| pack21Aux (shift + 7) ms

private def pack21 (ms : List Nat) : Nat := pack21Aux 0 ms

private lemma testBit_pack21Aux :
    ∀ (ms : List Nat) (shift idx k : Nat), (∀ m ∈ ms, m < 128) → (hidx : idx < ms.length) → k < 7 →
      (pack21Aux shift ms).testBit (shift + 7 * idx + k) = (ms[idx]'hidx).testBit k
  | [], _, _, _, _, hlt, _ => by simp at hlt
  | m :: ms, shift, idx, k, hlt128, hidx, hk => by
    cases idx with
    | zero =>
      simp only [pack21Aux, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_zero, Nat.add_zero]
      have hge : shift ≤ shift + k := by omega
      have hsub : shift + k - shift = k := by omega
      have htail : (pack21Aux (shift + 7) ms).testBit (shift + k) = false := by
        have hlow : ∀ (l : List Nat) (s pos : Nat), pos < s → (pack21Aux s l).testBit pos = false := by
          intro l
          induction l with
          | nil => intro _ _ _; simp [pack21Aux]
          | cons a as iha =>
            intro s pos hpos
            simp only [pack21Aux, Nat.testBit_or, Nat.testBit_shiftLeft]
            have h1 : decide (s ≤ pos) = false := decide_eq_false (by omega)
            rw [h1, Bool.false_and, iha (s + 7) pos (by omega), Bool.false_or]
        exact hlow ms (shift + 7) (shift + k) (by omega)
      simp [hge, hsub, htail]
    | succ j =>
      simp only [pack21Aux, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1 : m.testBit (shift + 7 * (j + 1) + k - shift) = false := by
        apply Nat.testBit_lt_two_pow
        have hm : m < 2 ^ 7 := hlt128 m List.mem_cons_self
        exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ shift + 7 * (j + 1) + k - shift))
      rw [h1, Bool.and_false, Bool.false_or]
      have hpos : shift + 7 * (j + 1) + k = (shift + 7) + 7 * j + k := by omega
      rw [hpos]
      exact testBit_pack21Aux ms (shift + 7) j k
        (fun x hx => hlt128 x (List.mem_cons_of_mem m hx)) (by simp at hidx; omega) hk

private lemma row7_pack21 {ms : List Nat} (hlen : ms.length = 21) (hlt : ∀ m ∈ ms, m < 128)
    (i : Fin 21) : row7 (pack21 ms) i = ms[i.val]'(by omega) := by
  rw [row7_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
      Nat.testBit_shiftRight, pack21]
    have h := testBit_pack21Aux ms 0 i.val k hlt (by omega) hk
    simpa only [Nat.zero_add] using h
  · simp only [Nat.testBit_mod_two_pow, hk, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_lt_two_pow
    have hm : ms[i.val]'(by omega) < 2 ^ 7 := hlt _ (List.getElem_mem _)
    exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ k))

private lemma rows_pack21 {ms : List Nat} (hlen : ms.length = 21) (hlt : ∀ m ∈ ms, m < 128)
    (i : Fin 21) : rows (pack21 ms) i = ofMask (ms[i.val]'(by omega)) := by
  simp only [rows, ofMask, row7_pack21 hlen hlt i]

-- Symmetry permutation of a 7-bit mask
private def permMask (σ : Equiv.Perm (Fin 7)) (m : Nat) : Nat :=
  (List.finRange 7).foldl (fun acc a => if m.testBit a.val then acc ||| (1 <<< (σ a).val) else acc) 0

private lemma permMask_lt (σ : Equiv.Perm (Fin 7)) (m : Nat) : permMask σ m < 128 := by
  have haux : ∀ (l : List (Fin 7)) (acc : Nat), acc < 128 →
      (l.foldl (fun acc a => if m.testBit a.val then acc ||| (1 <<< (σ a).val) else acc) acc) < 128 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a as ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · apply Nat.or_lt_two_pow (n := 7) hacc
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) (σ a).isLt
      · exact hacc
  exact haux _ 0 (by omega)

private lemma testBit_permMask (σ : Equiv.Perm (Fin 7)) (m : Nat) (b : Fin 7) :
    (permMask σ m).testBit b.val = m.testBit (σ.symm b).val := by
  have hfold : ∀ (l : List (Fin 7)) (acc : Nat),
      (l.foldl (fun acc a => if m.testBit a.val then acc ||| (1 <<< (σ a).val) else acc) acc).testBit b.val =
        (acc.testBit b.val || decide (∃ a ∈ l, m.testBit a.val = true ∧ σ a = b)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a as ih =>
      intro acc
      rw [List.foldl_cons, ih]
      by_cases hm : m.testBit a.val = true
      · simp only [hm, ite_true, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases hab : σ a = b
        · simp [hab, hm]
        · have hne : (σ a).val ≠ b.val := fun h => hab (Fin.ext h)
          simp [hab, hne]
      · have hmf : m.testBit a.val = false := Bool.eq_false_iff.mpr hm
        simp [hmf]
  unfold permMask
  rw [hfold, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, hm, rfl⟩
    simpa only [Equiv.symm_apply_apply] using hm
  · intro hm
    exact ⟨σ.symm b, List.mem_finRange _, hm, σ.apply_symm_apply b⟩

private lemma ofMask_permMask (σ : Equiv.Perm (Fin 7)) (m : Nat) :
    ofMask (permMask σ m) = (ofMask m).map σ.toEmbedding := by
  ext b
  simp only [ofMask, mem_filter, mem_univ, true_and, mem_map_equiv, testBit_permMask]

-- Sorting a list of Nats (insertion sort, trivial permutation + nodup proofs)
private def insSort : Nat → List Nat → List Nat
  | x, [] => [x]
  | x, y :: ys => if x ≤ y then x :: y :: ys else y :: insSort x ys

private def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insSort x (sortNat xs)

private lemma mem_insSort {x y : Nat} {ys : List Nat} : y ∈ insSort x ys ↔ y = x ∨ y ∈ ys := by
  induction ys with
  | nil => simp [insSort]
  | cons z zs ih =>
    unfold insSort
    split
    · simp
    · simp only [List.mem_cons, ih]; tauto

private lemma mem_sortNat {x : Nat} {xs : List Nat} : x ∈ sortNat xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons a as ih => simp only [sortNat, mem_insSort, ih, List.mem_cons]

private lemma length_insSort (x : Nat) (ys : List Nat) : (insSort x ys).length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons z zs ih => unfold insSort; split <;> simp [ih]

private lemma length_sortNat (xs : List Nat) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [sortNat, length_insSort, ih]

private lemma nodup_insSort {x : Nat} {ys : List Nat} (hx : x ∉ ys) (hys : ys.Nodup) :
    (insSort x ys).Nodup := by
  induction ys with
  | nil => simp [insSort]
  | cons z zs ih =>
    unfold insSort
    split
    · exact List.nodup_cons.mpr ⟨hx, hys⟩
    · rw [List.nodup_cons] at hys
      simp only [List.mem_cons, not_or] at hx
      exact List.nodup_cons.mpr ⟨fun h => hx.1 (mem_insSort.mp h |>.elim Eq.symm (fun hz => (hys.1 hz).elim)), ih hx.2 hys.2⟩

private lemma nodup_sortNat {xs : List Nat} (h : xs.Nodup) : (sortNat xs).Nodup := by
  induction xs with
  | nil => simp [sortNat]
  | cons a as ih =>
    rw [List.nodup_cons] at h
    exact nodup_insSort (fun hm => h.1 (mem_sortNat.mp hm)) (ih h.2)

-- Transport (G, L) along σ and an injective row-matching f : Fin 21 → Fin 21
private theorem transport_impossible
    {G : SimpleGraph (Fin 21)} {L : Fin 21 → Finset (Fin 7)}
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (L i) (L j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card)
    {S : Finset (Finset (Fin 7))} (hcov : ∀ r ∈ S, ∃ i, L i = r)
    (σ : Equiv.Perm (Fin 7)) {p : Nat}
    (hmem : ∀ i : Fin 21, rows p i ∈ S.image (fun r => r.map σ.toEmbedding))
    (hinj : ∀ i j : Fin 21, rows p i = rows p j → i = j)
    (himp : Impossible p) : False := by
  have hex : ∀ i : Fin 21, ∃ j : Fin 21, (L j).map σ.toEmbedding = rows p i := by
    intro i
    obtain ⟨r, hr, heq⟩ := mem_image.mp (hmem i)
    obtain ⟨j, hj⟩ := hcov r hr
    exact ⟨j, hj.symm ▸ heq⟩
  choose f hf using hex
  have f_inj : Function.Injective f := by
    intro a b hab
    apply hinj
    rw [← hf a, ← hf b, hab]
  let G' : SimpleGraph (Fin 21) := G.comap f
  have emb : G' ↪g G := SimpleGraph.Embedding.comap ⟨f, f_inj⟩ G
  apply himp G'
  · exact tri.comap emb.isContained
  · intro i j hij
    have hd : Disjoint (L (f i)) (L (f j)) := apart (f i) (f j) hij
    rw [← hf i, ← hf j]
    exact Finset.disjoint_map σ.toEmbedding |>.mpr hd
  · intro I hI
    have hIc : Gᶜ.IsClique (I.image f) := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      have hab : a ≠ b := fun h => hxy (congrArg f h)
      exact ⟨hxy, (hI ha hb hab).2⟩
    have h1 := hall (I.image f) hIc
    rw [card_image_of_injective I f_inj] at h1
    have h2 : ((I.image f).biUnion L).map σ.toEmbedding = I.biUnion (rows p) := by
      ext x
      simp only [mem_map, mem_biUnion, mem_image, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, ⟨j, ⟨i, hi, rfl⟩, hy⟩, rfl⟩
        exact ⟨i, hi, by rw [← hf i]; exact mem_map.mpr ⟨y, hy, rfl⟩⟩
      · rintro ⟨i, hi, hx⟩
        rw [← hf i] at hx
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        exact ⟨y, ⟨f i, ⟨i, hi, rfl⟩, hy⟩, rfl⟩
    rw [← h2, card_map]
    exact h1

-- Subset enumerator with exact degree-vector pruning on U = {0,1,2,3,4}
private def countBit (xs : List Nat) (b : Nat) : Nat :=
  xs.countP (fun m => m.testBit b)

private lemma countBit_nil (b : Nat) : countBit [] b = 0 := rfl

private lemma countBit_cons (m : Nat) (ms : List Nat) (b : Nat) :
    countBit (m :: ms) b = (if m.testBit b then 1 else 0) + countBit ms b := by
  simp only [countBit, List.countP_cons]
  split <;> omega

private lemma countBit_append (xs ys : List Nat) (b : Nat) :
    countBit (xs ++ ys) b = countBit xs b + countBit ys b := by
  simp only [countBit, List.countP_append]

private def chooseList : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (chooseList xs k).map (x :: ·) ++ chooseList xs (k + 1)

private lemma mem_chooseList {pool picked : List Nat} {k : Nat}
    (hsub : picked.Sublist pool) (hlen : picked.length = k) :
    picked ∈ chooseList pool k := by
  induction hsub generalizing k with
  | slnil =>
    simp only [List.length_nil] at hlen
    subst hlen; simp [chooseList]
  | cons a h ih =>
    cases k with
    | zero =>
      have hnil := List.length_eq_zero_iff.mp hlen
      subst hnil; simp [chooseList]
    | succ k' =>
      exact List.mem_append_right _ (ih hlen)
  | cons_cons a h ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih hlen, rfl⟩)

private def degStep (m d0 d1 d2 d3 d4 : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  let b0 := if m.testBit 0 then 1 else 0
  let b1 := if m.testBit 1 then 1 else 0
  let b2 := if m.testBit 2 then 1 else 0
  let b3 := if m.testBit 3 then 1 else 0
  let b4 := if m.testBit 4 then 1 else 0
  if b0 ≤ d0 && b1 ≤ d1 && b2 ≤ d2 && b3 ≤ d3 && b4 ≤ d4 then
    some (d0 - b0, d1 - b1, d2 - b2, d3 - b3, d4 - b4)
  else none

private def genSubsets : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → List (List Nat)
  | [], 0, 0, 0, 0, 0, 0 => [[]]
  | [], _, _, _, _, _, _ => []
  | m :: ms, k, d0, d1, d2, d3, d4 =>
    let without := genSubsets ms k d0 d1 d2 d3 d4
    match k with
    | 0 => without
    | k' + 1 =>
      match degStep m d0 d1 d2 d3 d4 with
      | none => without
      | some (r0, r1, r2, r3, r4) =>
        (genSubsets ms k' r0 r1 r2 r3 r4).map (m :: ·) ++ without

private lemma mem_genSubsets {pool picked : List Nat} {k d0 d1 d2 d3 d4 : Nat}
    (hsub : picked.Sublist pool) (hlen : picked.length = k)
    (h0 : countBit picked 0 = d0) (h1 : countBit picked 1 = d1)
    (h2 : countBit picked 2 = d2) (h3 : countBit picked 3 = d3)
    (h4 : countBit picked 4 = d4) :
    picked ∈ genSubsets pool k d0 d1 d2 d3 d4 := by
  induction hsub generalizing k d0 d1 d2 d3 d4 with
  | slnil =>
    simp only [List.length_nil] at hlen
    simp only [countBit_nil] at h0 h1 h2 h3 h4
    subst hlen; subst h0; subst h1; subst h2; subst h3; subst h4
    simp [genSubsets]
  | cons a h ih =>
    unfold genSubsets
    cases k with
    | zero => exact ih hlen h0 h1 h2 h3 h4
    | succ k' =>
      cases degStep a d0 d1 d2 d3 d4 with
      | none => exact ih hlen h0 h1 h2 h3 h4
      | some _ => exact List.mem_append_right _ (ih hlen h0 h1 h2 h3 h4)
  | cons_cons a h ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [countBit_cons] at h0 h1 h2 h3 h4
      unfold genSubsets
      have hstep : degStep a d0 d1 d2 d3 d4 =
          some (d0 - (if a.testBit 0 then 1 else 0),
                d1 - (if a.testBit 1 then 1 else 0),
                d2 - (if a.testBit 2 then 1 else 0),
                d3 - (if a.testBit 3 then 1 else 0),
                d4 - (if a.testBit 4 then 1 else 0)) := by
        unfold degStep
        have : ((if a.testBit 0 then 1 else 0) ≤ d0 &&
                (if a.testBit 1 then 1 else 0) ≤ d1 &&
                (if a.testBit 2 then 1 else 0) ≤ d2 &&
                (if a.testBit 3 then 1 else 0) ≤ d3 &&
                (if a.testBit 4 then 1 else 0) ≤ d4) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          omega
        simp only [this, ite_true]
      rw [hstep]
      apply List.mem_append_left
      refine List.mem_map.mpr ⟨_, ih hlen (by omega) (by omega) (by omega) (by omega) (by omega), rfl⟩

-- Filter pool helper
private def filterPool (pool : List Nat) (S : Finset (Finset (Fin 7))) : List Nat :=
  pool.filter fun m => decide (ofMask m ∈ S)

private lemma filterPool_sublist (pool : List Nat) (S : Finset (Finset (Fin 7))) :
    (filterPool pool S).Sublist pool :=
  List.filter_sublist

private lemma filterPool_nodup {pool : List Nat} (hnd : pool.Nodup) (S : Finset (Finset (Fin 7))) :
    (filterPool pool S).Nodup :=
  hnd.filter _

private lemma filterPool_toFinset {pool : List Nat} (S : Finset (Finset (Fin 7)))
    (hsub : S ⊆ (pool.map ofMask).toFinset) :
    ((filterPool pool S).map ofMask).toFinset = S := by
  ext s
  simp only [List.mem_toFinset, List.mem_map, filterPool, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨m, ⟨_, hm⟩, rfl⟩; exact hm
  · intro hs
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hsub hs))
    exact ⟨m, ⟨hm, hs⟩, rfl⟩

private lemma filterPool_length {pool : List Nat} (hnd : pool.Nodup) (hlt : ∀ m ∈ pool, m < 128)
    {S : Finset (Finset (Fin 7))} (hsub : S ⊆ (pool.map ofMask).toFinset) :
    (filterPool pool S).length = S.card := by
  have hmap_nd : ((filterPool pool S).map ofMask).Nodup := by
    apply List.Nodup.map_on _ (filterPool_nodup hnd S)
    intro x hx y hy heq
    exact ofMask_lt_inj (hlt x (List.mem_of_mem_filter hx)) (hlt y (List.mem_of_mem_filter hy)) heq
  calc (filterPool pool S).length
      = ((filterPool pool S).map ofMask).length := (List.length_map _).symm
    _ = ((filterPool pool S).map ofMask).toFinset.card := (List.toFinset_card_of_nodup hmap_nd).symm
    _ = S.card := by rw [filterPool_toFinset S hsub]

private lemma filterPool_countBit {pool : List Nat} (hnd : pool.Nodup) (hlt : ∀ m ∈ pool, m < 128)
    {S : Finset (Finset (Fin 7))} (hsub : S ⊆ (pool.map ofMask).toFinset) (a : Fin 7) :
    countBit (filterPool pool S) a.val = (S.filter (fun t => a ∈ t)).card := by
  have hmap_nd : ((filterPool pool S).map ofMask).Nodup := by
    apply List.Nodup.map_on _ (filterPool_nodup hnd S)
    intro x hx y hy heq
    exact ofMask_lt_inj (hlt x (List.mem_of_mem_filter hx)) (hlt y (List.mem_of_mem_filter hy)) heq
  have hfilt_nd : (((filterPool pool S).filter (fun m => m.testBit a.val)).map ofMask).Nodup :=
    hmap_nd.sublist (List.Sublist.map _ List.filter_sublist)
  have hset : (((filterPool pool S).filter (fun m => m.testBit a.val)).map ofMask).toFinset =
      S.filter (fun t => a ∈ t) := by
    ext t
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, filterPool, decide_eq_true_eq, mem_filter]
    constructor
    · rintro ⟨m, ⟨⟨_, hmS⟩, hbit⟩, rfl⟩
      exact ⟨hmS, by simp [ofMask, hbit]⟩
    · rintro ⟨htS, hat⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hsub htS))
      have hbit : m.testBit a.val = true := by simpa [ofMask] using hat
      exact ⟨m, ⟨⟨hm, htS⟩, hbit⟩, rfl⟩
  rw [← hset, List.toFinset_card_of_nodup hfilt_nd, List.length_map, countBit, List.countP_eq_length_filter]

-- Problem-specific pools and symmetries
private def pMasks : List Nat := [33, 65, 6, 24]
private def base12 : List Nat := [127, 1, 2, 4, 8, 16, 32, 64] ++ pMasks
private def poolA : List Nat := [97, 98, 100, 104, 112]
private def poolD : List Nat := [7, 11, 19, 13, 21, 25, 14, 22, 26, 28]
private def poolY : List Nat := [35, 37, 41, 49, 38, 42, 50, 44, 52, 56]
private def poolZ : List Nat := [67, 69, 73, 81, 70, 74, 82, 76, 84, 88]

private def symFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 2, 3, 4, 6, 5]
  | 2 => ![0, 3, 4, 1, 2, 5, 6]
  | 3 => ![0, 3, 4, 1, 2, 6, 5]
  | 4 => ![0, 1, 2, 4, 3, 5, 6]
  | 5 => ![0, 1, 2, 4, 3, 6, 5]
  | 6 => ![0, 4, 3, 1, 2, 5, 6]
  | 7 => ![0, 4, 3, 1, 2, 6, 5]
  | 8 => ![0, 2, 1, 3, 4, 5, 6]
  | 9 => ![0, 2, 1, 3, 4, 6, 5]
  | 10 => ![0, 3, 4, 2, 1, 5, 6]
  | 11 => ![0, 3, 4, 2, 1, 6, 5]
  | 12 => ![0, 2, 1, 4, 3, 5, 6]
  | 13 => ![0, 2, 1, 4, 3, 6, 5]
  | 14 => ![0, 4, 3, 2, 1, 5, 6]
  | 15 => ![0, 4, 3, 2, 1, 6, 5]
  | _ => id

private def symInvFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 2, 3, 4, 6, 5]
  | 2 => ![0, 3, 4, 1, 2, 5, 6]
  | 3 => ![0, 3, 4, 1, 2, 6, 5]
  | 4 => ![0, 1, 2, 4, 3, 5, 6]
  | 5 => ![0, 1, 2, 4, 3, 6, 5]
  | 6 => ![0, 3, 4, 2, 1, 5, 6]
  | 7 => ![0, 3, 4, 2, 1, 6, 5]
  | 8 => ![0, 2, 1, 3, 4, 5, 6]
  | 9 => ![0, 2, 1, 3, 4, 6, 5]
  | 10 => ![0, 4, 3, 1, 2, 5, 6]
  | 11 => ![0, 4, 3, 1, 2, 6, 5]
  | 12 => ![0, 2, 1, 4, 3, 5, 6]
  | 13 => ![0, 2, 1, 4, 3, 6, 5]
  | 14 => ![0, 4, 3, 2, 1, 5, 6]
  | 15 => ![0, 4, 3, 2, 1, 6, 5]
  | _ => id

private def symPerm (k : Nat) : Equiv.Perm (Fin 7) :=
  match k with
  | 0 => ⟨symFun 0, symInvFun 0, by decide, by decide⟩
  | 1 => ⟨symFun 1, symInvFun 1, by decide, by decide⟩
  | 2 => ⟨symFun 2, symInvFun 2, by decide, by decide⟩
  | 3 => ⟨symFun 3, symInvFun 3, by decide, by decide⟩
  | 4 => ⟨symFun 4, symInvFun 4, by decide, by decide⟩
  | 5 => ⟨symFun 5, symInvFun 5, by decide, by decide⟩
  | 6 => ⟨symFun 6, symInvFun 6, by decide, by decide⟩
  | 7 => ⟨symFun 7, symInvFun 7, by decide, by decide⟩
  | 8 => ⟨symFun 8, symInvFun 8, by decide, by decide⟩
  | 9 => ⟨symFun 9, symInvFun 9, by decide, by decide⟩
  | 10 => ⟨symFun 10, symInvFun 10, by decide, by decide⟩
  | 11 => ⟨symFun 11, symInvFun 11, by decide, by decide⟩
  | 12 => ⟨symFun 12, symInvFun 12, by decide, by decide⟩
  | 13 => ⟨symFun 13, symInvFun 13, by decide, by decide⟩
  | 14 => ⟨symFun 14, symInvFun 14, by decide, by decide⟩
  | 15 => ⟨symFun 15, symInvFun 15, by decide, by decide⟩
  | _ => Equiv.refl _

private def permMaskFast (f : Fin 7 → Fin 7) (m : Nat) : Nat :=
  (if m.testBit 0 then 1 <<< (f 0).val else 0) |||
  (if m.testBit 1 then 1 <<< (f 1).val else 0) |||
  (if m.testBit 2 then 1 <<< (f 2).val else 0) |||
  (if m.testBit 3 then 1 <<< (f 3).val else 0) |||
  (if m.testBit 4 then 1 <<< (f 4).val else 0) |||
  (if m.testBit 5 then 1 <<< (f 5).val else 0) |||
  (if m.testBit 6 then 1 <<< (f 6).val else 0)

private lemma testBit_bitIf (c : Bool) (n b : Nat) :
    (if c then 1 <<< n else 0).testBit b = (c && decide (n = b)) := by
  cases c <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

private lemma permMaskFast_eq (k : Nat) (hk : k < 16) (m : Nat) :
    permMaskFast (symFun k) m = permMask (symPerm k) m := by
  have hfn : ∀ a : Fin 7, symFun k a = symPerm k a := by
    have h : ∀ j : Fin 16, ∀ a : Fin 7, symFun j.val a = symPerm j.val a := by decide +kernel
    exact h ⟨k, hk⟩
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 7
  · rw [testBit_permMask (symPerm k) m ⟨b, hb⟩]
    have heq (i : Fin 7) : decide ((symFun k i).val = b) = decide (i = (symPerm k).symm ⟨b, hb⟩) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, hfn i]
      constructor
      · intro h; exact (Equiv.eq_symm_apply _).mpr (Fin.ext h)
      · intro h; subst h; simp
    unfold permMaskFast
    simp only [Nat.testBit_or, testBit_bitIf, heq]
    generalize (symPerm k).symm ⟨b, hb⟩ = c
    fin_cases c <;> simp
  · have hlt1 : permMask (symPerm k) m < 2 ^ 7 := permMask_lt (symPerm k) m
    have hlt2 : permMaskFast (symFun k) m < 2 ^ 7 := by
      unfold permMaskFast
      have hb_lt (a : Fin 7) : (if m.testBit a.val then 1 <<< (symFun k a).val else 0) < 2 ^ 7 := by
        split
        · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (symFun k a).isLt
        · omega
      exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
        (Nat.or_lt_two_pow (Nat.or_lt_two_pow (hb_lt 0) (hb_lt 1)) (hb_lt 2)) (hb_lt 3)) (hb_lt 4)) (hb_lt 5)) (hb_lt 6)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ b))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ b)))]

private def permMasks (k : Nat) (ts : List Nat) : List Nat :=
  sortNat (ts.map (permMaskFast (symFun k)))

private def canonPack (ts : List Nat) : Nat × Nat :=
  let cands := (List.range 16).map fun k => (k, pack21 (base12 ++ permMasks k ts))
  cands.foldl (fun best cur => if cur.2 < best.2 then cur else best) (0, pack21 (base12 ++ permMasks 0 ts))

private lemma canonPack_spec (ts : List Nat) :
    ∃ k < 16, (canonPack ts).1 = k ∧ (canonPack ts).2 = pack21 (base12 ++ permMasks k ts) := by
  have hfold : ∀ (l : List (Nat × Nat)) (acc : Nat × Nat),
      (∀ x ∈ l, ∃ k < 16, x.1 = k ∧ x.2 = pack21 (base12 ++ permMasks k ts)) →
      (∃ k < 16, acc.1 = k ∧ acc.2 = pack21 (base12 ++ permMasks k ts)) →
      ∃ k < 16, (l.foldl (fun best cur => if cur.2 < best.2 then cur else best) acc).1 = k ∧
        (l.foldl (fun best cur => if cur.2 < best.2 then cur else best) acc).2 = pack21 (base12 ++ permMasks k ts) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih
      · intro y hy; exact hl y (List.mem_cons_of_mem x hy)
      · split
        · exact hl x List.mem_cons_self
        · exact hacc
  apply hfold
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact ⟨k, List.mem_range.mp hk, rfl, rfl⟩
  · exact ⟨0, by omega, rfl, rfl⟩

-- Certified Unit21 proofs
private def b0 : List (Nat × Nat) := [
  (0x62951a1b868b0c95301a0a1808080808080ff, 0x282201409072100390401c81000418000a08002840040c),
  (0x62951a2b864b0c95301a0a1808080808080ff, 0x42180210a0028120843000a08bd88029f8010bc0807e083888081790000418000a08002840040c),
  (0x62951a2b868a8c95301a0a1808080808080ff, 0x1b82000418000a08002840040c),
  (0x62951a2b868b0c93301a0a1808080808080ff, 0x282201409072100390401c81000418000a08002840040c),
  (0x62951a2b868c8c8d301a0a1808080808080ff, 0x210c01085001411042140050254c4040dc80385021c2500e160000418000a08002840040c),
  (0x62952633464b0c95301a0a1808080808080ff, 0x40586020d00509808234808a42115020025040909200c89c03028105040910c041a40452480322408913806000a13281053489000411a2144810a24040910800940208d10888830890c78113b880b018280284c0411a40452108a810012820484900644e018140829384401030307f00180834014260208d202290855008009410242480322700c0a04141024430106901149200c8902244e01800284ca0414d2240010468851202048821540081220409081f5000c22431e044ee20242a202fc0095cc038058017810088a430005800780402120202c020192700c1080e09006428105032a4019508e016005e04085120204884004a01046822290c0016001e0010160200d008064201090040a82e2101110a0081502019040911000c40a42405e080080b01006804032100740007801f500f214005e0802e2041112210244200250290a0428902111100a0888052002812de2004e1013488081790000418000a08002840040c),
  (0x6295263386898c95301a0a1808080808080ff, 0x12440400418000a08002840040c),
  (0x62991a1b864b0c95301a0a1808080808080ff, 0x843004214005024108600141127e0042f0201f820e220405e402406052038000418000a08002840040c),
  (0x62991a1b868a8c95301a0a1808080808080ff, 0x6e0824060520380000a10020c0005040040c),
  (0x62991a1b868b0c93301a0a1808080808080ff, 0xa088050241c8400e4100720424060520380000a10020c00081800282),
  (0x62991a1b868c8c8d301a0a1808080808080ff, 0x210c0108500842800a088050241b8204dc08531011c2810e128070b0006e4024060520380000a1000a08010600040c),
  (0x62991a2b864a8c95301a0a1808080808080ff, 0x282201409072100390401c81000418000a08002840040c),
  (0x62991a2b864b0c93301a0a1808080808080ff, 0x1b82000418000a08002840040c),
  (0x62991a2b868a8c93301a0a1808080808080ff, 0x108600842800a048210c0028220bc0807e0838880817900000a10010300106000282),
  (0x62991a2b868c8c8b301a0a1808080808080ff, 0x210c0108500140904214005045000c40080b200263d0813e8281f4a00d31010405104048870a04384a01c2c0017900000a1000a08010600040c),
  (0x62992633464a8c95301a0a1808080808080ff, 0x28822814c280ca110104581024c1114800a13400c18007801cc401c0544e02810115003828008150401a183110108580202a28106040c0cc18880842c010151408302060660144004aa27018010068001e024234072450380a8d22084e102002550184286014420026002550808a80641200e0a1805108009810305000f0040c0c1cc409c2200111614083018448a208a0530a2701401942260c44000f00088b010858103034803220060c012a840454281061001301c8480708300e0a00205408126088a4005098222c0c0288088a403218000780c320884052032091805101085800a13061120308c0206069006404452022244c028808885400e100078019502840520e4a8096606a041861c0430c82100130100688006251045029850194220208b020498222900142680183000f0039880380a89c0502022a0070500102a08034306220210b0040545020c08181983110108580202a28106040c0cc0288009544e0300200d0003c0484680e48a070151a44109c204004aa030850c02884004c0812204090810858404540610a0070500102a080340204998051144114088a402541832a040411680183000f0039880206060202a4e0302701410038408891081818007801114800a13011162101480c824601440040a8308901842801c14300a200205410858088b0300a20222900c860001e030c822101480c82460144042160200d1000c40c2240610a007050c028808034042160222901110a801c2000f0032a05000c41c950004aa030850c02885020c51045029850194220208b020498222900142680183000f0039880380a89c0502022a0070500102a08034306220210b0040545020c08181983110108580202a28106040c0cc0288009544e030040910204846194010a24200708003c00ca81044580222141006880062081211211c0c32200643010888819088c028801c1428106002054080644004c0812220018811148040320401a0270c01116006430000f00190a0c3208001e0011160190482060a0842c2810600284c111480888540031040908800984004c08122002054908d0088910321408512042222201481008498702100384001e0065408190a011160088850401a200188204844847030e041864400c8600140910084805045bc400d22024e101186404c3a0000418000a08002840040c),
  (0x62992633464b0c93301a0a1808080808080ff, 0x10160200d080098081d402e480007802060a001e002451002854044545020c300068080b0800981c0544e0280110a8422221c054691042101c009144801a205218000780044540c21408182980414800989c9402810618003480098001e0022150200d0044540442a0818288640cc430262085000f0017209a44048e4604e03001220c0382401c0a0401a2700c0091605020c061120052c0800980208d02441a101481486001c12000f00080b010068008134003100204c100688006200e050425501f500d220810aa00854402060a6014401046b691013c8409e6006110500285408854048a2400d10290c0080640803425230039880c4112411540e02a040c15380c09c05002441980510422a0215400585202d281000c41c054611140088a82060a902220245101220c42a800081340031030890184280081302215084444380a80c21402215012288091062115010aa020018810068d2208300a2140830100688006240031008a2cc41128e4604e030348821380a080062024418070480b9209ca80252281c080c1150a0208d00a541044550930400a150245101220d093801c05461114348821380a00a43000e0900702842a8021510073100088a82060a9c06002215180511000c4109540e02a030850010260803402215007029a44106014401016000780428900c23028106140128029602144820026008234091068407000e0900204c100689c060691012101c12044404883108a808550003814048a2300a2200688a04184004c400310200d0080649ca8005218000780148508006202441812244100680442a4003100204c148502144810888880520402120202c0401a100130103a80803402215012244038146014410a240844448009820148100848804241485005c90000f0040c14003c0048a20050a8088a8a04186000d01016100130380a89c05010888880424088540a4280e02a188225a441084070400d1000780044540c21430082900130038142154010a882798001f8200fc804e4c0272c01392805020c0818288454042a8001c0a30006900130003c00a428011150290a02060a60105000f0012288402125020c30006900130003c020109022150200d1a44048e4604e03001220c822a8d2202020190200d0c028821448108a8085500044540c23008182a70181093028499031044988604088540a428300828007802060a001e00104682d280e32020222a30006900130380a80442a052143c8025e4402f21014e0302101c0091060222a06118040c15380c084981424c8188224c43020442a024580290a0c020a001e0024511211c1a44040803400e090290c0402120081308122040908948a07020310aa00398801150a0208d00c058052a08222a10305424c1180034380a8c222869104270140088540a414011150028544222200813691010088a8a0414404540520a0110a9392804115408182980414808a8d22022088aa12608380a8c2228691042701400885410305300828290500445400a150521808454042a800180b02019140830422a02154000c05980034080640a4284e5402701800914404883004098100c808064081d4252281c080c1150a0208d00a541044540142a048a2424e007015184450d22084e0280110a81486001c122522208640c030162154010a8803988004454103054e03001220c1485060144000f0080425093029c0302022a3488082060a0222a100740122c014860048910e02a348820184280442a00e05017240003c0d22020245100078004454404540520a085440088541c0544e0283488202060a9c06002441a1260538060200e802458040c14003c0048830e02a348820044540c21402215101151a44040a43000c058100c80102621903084aa070150184280081302019348808044544a4440520a0110a8822a82115010aa000602da441021448300a2020254808a80a414022150803a009122001e069101101150148280442a0244188640cc0288214481088880204c4029020109052141001313d40110244400310290900102608034010162001882048408034400310162280b91060105065408088a8840d0404541007424088809160001e0024510290500381480062052122111a0c020a048910848a840c15a4410d2202022151011501482880062052122111a0c020a0ca114003100204c1012a4045410074029050148480442a0244880078004454420682022a0803a009160001e0024510290501484801c0a0848a870151380a0d220808182a701800910621903300a200204c20488102424f50050013014850214481088880504440290014096f100270809a440800418000a08002840040c),
  (0x6299263386498c95301a0a1808080808080ff, 0x12440400418000a08002840040c),
  (0x6299263386898c93301a0a1808080808080ff, 0x124404000a10020c0005040040c),
  (0x62992a1b464b0c95301a0a1808080808080ff, 0x15c8403140a05e0402229060016901a0080818100c8080640202c200260801280411a088a418005a40680040580803408081832a11400547014420e8800e224171400222a08182980828c04900c21402215002550148500208d0444a240289000c408034080818100c9080e00081505c420222142b107ae42052230103510178400bc04522111c051120144101034003102909017820e204805e081081a017102a0068044488290a0028220140905e402406052038000141000508010600040c),
  (0x62992a1b86898c95301a0a1808080808080ff, 0x6e0824060520380004180010300028400282)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20310000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x62992a2b464a8c95301a0a1808080808080ff, 0x500ac084889211900102a215127110204244483a206020c3012208114944050a2042510052101c080098015500401a0020541b824a640228e800190481085800a13061090308c0c04180803451014288029080a40e42410aa1299008408a40641207e401465014408448464020192001880405404032000f0022290184480c2140842a0200d0040540842c04c44830890184280202a0401a100130908c8088a4044428100c804054100e442029388820003c070340061090272400e94010303611060007802060650c4428ca014642010858014a8102292880a144084a200a420380100c810858a202800a54288029080a4204524003100078010858a202800a54288029080a420452400310100c8003c0484640818184039020606001e0420292880a0488e0a64205101109c40c10858014a81022928810944014840700201908444c4c8c00c212073100100c804054100e442029388820003c0703400610902724184448074a008181b08830003c01030328622146500a32100842c00a5408114944050a200a420380100c810858a202800a54288029080a4204524003100078010858a202800a54288029080a420452400310100c8003c048464081818308481cc404e46010889b081918444808885020190007801c84804032000f0022290408a4a204200a540403900c84410303611060210b002950001e00818188114944084a200a510142101c008064100e408181800781080a4a200a010150100c804054001e00421604039020606001e0102290190881f900100e408181800781080a4a200a010150210b04c8c00c212073100100c804054001e007212308831440500c212510052101494408480062000f0040c0d844480842c03a5008544808064001e0044522101c0201c80202a000f0210149c4410100e408181800780408a4064220421602722013920c222403a5004039020606001e01022901908808064001e024232039880184240842c00a540007802060620452510052101c008064211134603230819184448264604202920099020684204525100528810808064001e00421602221408064001e004452046424408a4014a80807201908820606c220c042160052a0003c0103031022928802944050840700201904039020606001e04202928802804054040320101500078010858100e408181800780408a40642207e400308481cc4004032010150007801c848c220c5101403084944014840524003100078020606c22240421601d28042a248407051005040390003c02045204442819088a1888100e4081818080a8003c084052610163088904c8c004032000f0022290a38100155008072040c0c003c08405251014030848488e09028553210388881440c0088a451011308830003c01030328622107440a3280519080111603084810858014a8102292880a144084a200a42038022290080642111310889b0819184448088a404442832a11c4408db080c202928810944014015500807202224404054001e0280560222900c86051908032180088b0029502045230106030848a02900842c51014288029080a40e42428ca0288108111480888500aa8200188800984847028c88022214111480643002019042444111285988420026000781000c40202a020190c640cb39000fc8004e480222900e9400c22408181800780212220202a0401a002054808a8a20480842a030850a02904004c53220388901440840708301116210149440840c22430106030849000c42010b280a40210b0108582010b42038288029080a48405251021100131948480e424020193088a0a328051908401320088b1080a4a204206112180830184248006210085940520108580643028c88022214111486020c30124030848212a0001e00818194052010858a2042061120801288009884070032180100c82122201c14672102990094c8408018306112040c0c003c010911010150200d00102a4045451024042150184285014820026299101c4480a204203841a1014944084801c2400311211901110aca42404e421470100381821113072120210b0111488405251021200708908c8088856521203909011148040320818180284cc04182010b510050080a818424001e0081818398801390851c0400e0608444c10858088a40321814644083a200ca8271104140520a322041d1030106180920184240842c5102102221411148801c2061120801288009884070032180100c80812601c14672102990094c840801832ccc020068803828064220040a900131000c404032000f001d221440840708a03205100131080e0841b030122180830408a4a2042044428055404009480183532011074400c8140e42428c06147020003c0519080104581024c038180640a42038100130003c051908400c18222c011148fa200a0026080128003c05190801045a0060c0301a088b0044429211c0a32208407008488a880280806408034032180190a0184480c21400e0a0080a8108580c2240610a007050040544004c0321401c22404116a204206409947020003c051908032052101c14401401c0c032180100c810858088a408488900130100680803404448862604908c81014408082a006881110a6020c061110070500c8444004c400310080a808064001e00808280822c40216a200a510210070300c8504004c400e103220d4c804a642028c882101c100306088b0044428100c82020a080340c4c09211c00c8600140900a08b88808a320200141000508010600040c),
  (0x62992a2b464b0c93301a0a1808080808080ff, 0x202c4003108012802a902004a200260308c0148601034230122180908c0418008130401a0080b1000c401550061180290c0206840155030121180830010262004a0401a0080b1000c44004c0101600078043a2021d0810e8408042c02aa021d081008580554002a904004c10ea014550041a8421d02400d1200188003c00a4247d10042909020288101050404a81224403814015500521204039010068001e0400d1180910003c00a42400aa408640c488d0048837d1005405208009810144100250801282020a00813052140050440281200141000508010600040c),
  (0x62992a2b86498c95301a0a1808080808080ff, 0x42180210a0028120843000a08b88808a320200141000508010600040c),
  (0x62992a2b86898c93301a0a1808080808080ff, 0x42180210a0108500141100a04a5aa01c440400141000508010600040c),
  (0x62992a33262b0c95301a0a1808080808080ff, 0x1e4400014110204881f0400f10207c80381201c0810e040400141000508010600040c),
  (0x62992a33462a8c95301a0a1808080808080ff, 0x6e08032280191200c881381201c0810e040400141000508010600040c),
  (0x62992a33462b0c93301a0a1808080808080ff, 0x7910003d0401e1400f480381201c0810e040400141000508010600040c),
  (0x62992a33464a4c95301a0a1808080808080ff, 0x4004c6011610644415848040320040aa8820c8021a0c22438180a800a9443040842c01a14270181380a007083510c1106444014260ac240040aa70140108580c2240818180d0a1380c007083400c1a00709000c41030540031040c0d804589c2044e030270140832220ac240421601024c06850a218220c8880284c108580c2240818180d0a1200c89c0500384182b09100306801c20201902f01003828f01c0510e0200709000c44004c000f004244c0e0160442a4e028270841c04500c22408181bc0180873022111310a8912e601e03800b884102290222902060a8006208181b008b1384089c0604e02810644408126034285220904244d443800740a4e028270841203880c23000aa8040c0d384400c2245220924071108324089d0061120308c0206069c0300254181024d00306420e4510e001d028391a001a0b05c42081148111482045204452200708908c820452400e124019020606902244e01810642483a100bc0800c0688042c11160034280201900078100384001e010025200708003c02004a0421602b090178082045240031100130111280081520026200188908d00bc0801a140082a0041124fc00a0c889c1140158484010d0201900205418448703012423228820d40054a21820421600d0a1380c09c05003841a88608014260ac240040aa70140108580c2240818180d0a1380c007083400c1a00709000c48006220c889c11408021ac022c5104180284d40054103054003104244c391a09c2044e030270140158480842c0204980d0a14430400a13042160308902060603428480322701400e1060ac24400c1a00708080640bc0400e0a3c07014438010913038058110a9380a09c2107011403089020606f006021cc088444c42a244b980780e002e210408a4088a440031106444e08a04010d6011628870144302901c400509a800a82060a8006208489a00188832227045020086b008b14410600a1350015040c15000c410913510e002b090111480bc0800c06872341384089c0604e02801024c06850a441208489a887000e8149c0504e108240710184600155008181a7088018448a4412480e2210648113a00c22406118040c0d3806004a8302049a0060c841c8a21c003a05072340034160b88410229022290408a4088a4400e1121190408a4801c248032040c0d204489c03020c84907420178100180d100858222c006850040320444a1c0820003c0020893802402f0400102a4004c400311211a01781003428018489c012002822020a800a04a70808171020bc80381201c0810e040400418000a08002840040c),
  (0x62992a33464c4c8d301a0a1808080808080ff, 0xac2405e1002f081400544045401a18200188100680bc0405e1002f0100806440454022152800a8184284004c4c02a14281461406a002a2002600282d000c40a0a4004068200d0080640601305c5002e210014160c214200260110a940054409054811101804c08064001e0400310282900c1060ac242022a028291400d02010b2048490013001416060830610a000781384409c06018501830890184284004c004068210b003818008ac03009a801a0408a406013100251001300101a0a0a40561220018817140a002a0610a00282c8120a801a203051000781204440080d18501a0018810068d8a04fc5006701401085801c0c2048601804c0101a80062200260801286140670901500342701813d401daa0087b081074213842070048381041428148120a4004c400311211a0171107004801844a0070818448001e02423201d049080a4060830561202b090808a80a0a43810400c22440094008ac400310c280ce14020308910025102430422a4a446007150218608808a880183400e101d049080a4060830561202b090808a80a0a43810400c22440094008ac4003102e210003c0800620505201804d0030679900c30c0ba1881f840030a0305c42000781000c40a0a403009a0060cf320186181743103f0800a140a709010561202f011003060bc040221508042ce009000a0b01844a800a8038188018320482a0068817108800620505212e600158482010b400c1a00708408a40a0a43810400c225000c42004a185019c2804158480a0a44003100282ce041003089122340210b0038188018305052200708408a480062200260801286140670a0105c442801a0e00900080d4e02801804cb28a10a0a401844a00188400940bc085003410115040094030890561220060c0e8244090503009818288813504b4500715010742081218861a04e1081c2420003c00155005e022800a8808a801c0c05c42100131400549c0501850181804c1710801550204828007800c14480062061121e6802171100308907b082801a1384207004830f0410013015848404540505202e221400d0409050610a100130014164846403a09107411380c0409050304182b090808a80c21405c442801a08120a060831002500c224141482004a24232030850011588006200aa8187821384207020820e84218680003c09c22005c50008244041600bc102850290241480098800622423402f040171107004800a08808244028129c202384a01c2c00171020bc80381201c0810e040400418000a08002840040c),
  (0x62992a3386298c95301a0a1808080808080ff, 0x1a820001410020c0002840040c),
  (0x62992a3386494c95301a0a1808080808080ff, 0x108600842800a088210a0028120b881381201c0810e040400141000508010600040c),
  (0x62992a338688cc95301a0a1808080808080ff, 0x37040e0480702043810120860504340000a1000a08010600040c),
  (0x62992a3386894c93301a0a1808080808080ff, 0x108600842804214005044028120842800a088100d01086001409004098082900410a0f0a0381201c0810e0404000a1000a08010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24930000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x62992a4b868c8a87301a0a1808080808080ff, 0x26032145030a2a02b01c03058114051020a22001e02622223a2821cc200209306a4203103154024aa410401321809108009886260100250300b01482460242400312189800f1020621240031289049448145140c082888300b0800985014418081800780408a48006226032029048071065140c400c1940510600160c40c550092a90408009805094280a20c002c408a40a4124003120060ca02883000b10229029049000c48018318e04a00188408a40a4124003100e20d000c420452052092001880710631d0110ba820018954820aa40828a060300b0a02883000b08074081148148240388328aa0187c0020a22001e0309a80280a818828001e008288900130a02883000b40031018848140540a40a20026140510600164004c074541405106001660b0205015029028a02883000b200260142501482406222050150290288009850144200260c002ca02883000b305810280a81481450144180059001300a1280a41203111130190c04840e610200262a90200a128aa41006a4203984010912e1b00f0130218981603020788138480a00990c04880101503d1001e840e16000842803118040424408a4050a405209180909000c480062042140080c8041262045205209180909000c4020930285201425160302708094013200405420aa01051104214000780c04888626006a4801e240e14100509126032145030a2a02b01c0280a2041444003c04c444474504398401a9080c40c550092a9041004c8602444313020844d040a460242400311301901cc2010511000f0035210a28885140c400c1940510600160c40c550092a9041603020788138404a00990c048805085031090280a820a22001e04003102904818828aa4084108981884900306501440310920060c180580a41230121140510602068006218005b809810c4c0b018103c409c2405004c8602440080a81e8800f420500ac38504004d49042260e610028e82c070020a22001e006a4214503007106501441800581e8080f4400fc1038404b80980408a4602424003114504554050b016000a0680078020a225000d3840493019018818aa0125520820099144814001e00424481425020a220c41441089881148c04840181340031289028003c0084890284a041444188288211310229180908148140181305015289028003c0084890284a041444188288211303d01081148c04840a41200c09818889542064c064550818300b1073028018318081940510980c83a40970130014291603027090140132004054c048886260028488210a00c460101093012401e811000c400a050050181ea00e1280001410005080081800830),
  (0x62a32a33458a8c95301a0a1808080808080ff, 0x16c40000418000a08002840040c),
  (0x62a32a33464b0c8d301a0a1808080808080ff, 0x206064150808182a708801cc403020a081819054202060a00a0b1810500684c051480442a0610a03ea00003c09022220884840c14604140c21402215200688003c0040320401a00a290100680442a0610a00253061206103055902418440d400d080183010160200d008064001e010a851266040101a4011102049802530051180080d0610a03ca80178200b8a00221520068801416028a4061122408912044441109081828c0828014169022420884840c146041401a1305e0800a290088540c2140101600282c60414a00680145203085004058a002a4e108040c15640c06141230a0512e60042a140fa80000f0100444148600b884014428110a80510a0288c2062a310249400543094400d098308501e5400bc1005e10106415881444b98007d40200688003c040111400d1000780148600a414200a80100c8148480442a1810500a230080640202c00406985029b0288dc14059022240615380c09c204401c2a0060d1c8c004093004068080b01006804032000f002e2100510a30905500152708402060a9c0600204983085100344001e002019029090802224145005e0400a290100680442a0610a00253042a140b884052182408880302a414500201920068814848719014e1080c240c20606b20485003420060c0405808034020190290c0003c04998105c408290a0802220141100a0484091061406103054e03008042c1012a0409320a2810452082a8001a1305e0803085004058001e020088802034040580803410025040c0c82a10103051810500684c17820414500404a800780100680202c1002510044401416b224005e0402e210051480288505212040c0c82a10103051810500684c17820414500404a80a2140302a028a405214029090003c00803408122080128040584011100a08805025000c4be200591012708081790000418000a08002840040c),
  (0x62a32a3385898c95301a0a1808080808080ff, 0x12440400418000a08002840040c),
  (0x62a32a3386898c8d301a0a1808080808080ff, 0x12440400418000a08002840040c),
  (0x62a33233258a8c95301a0a1808080808080ff, 0x16c40000418000a08002840040c),
  (0x62a33233458a8c93301a0a1808080808080ff, 0x16c40000418000a08002840040c),
  (0x62a33233464a8c8d301a0a1808080808080ff, 0x1085800a0b1810620060c0101a2004c061122408902060601a13104d4081150184489022408181830850038180fa80620c1183110011580222c0421600282c6041801c0c0040688013018428103035903001c20c408a88018308122040908828a02004c620a1310681883020842c00e0603085138440103031d7004ef00275501aaa80b4cc0019048d390010242020498801302048880062042160070300405406428400d1040911000c4080340401a000780d780108034061120308500c850001e00401a0080a8412180080d0401a200188204842847030e080190c0828a040150200889870200101a0803440031040908508e061c1003218105140822124015000a048050457c400b22024e101186404c3a0000418000a08002840040c),
  (0x62a33233464b0c8b301a0a1808080808080ff, 0x29500809502049800780100680442a0610a0290a0822900080b10026100444828a0415400812202c290169408006210026040911000c40a42800e05080130088540809502049a00688184280403220a2810452082a8030a054e03002905008854058830404a8022a81846030b02302a210640c408a80a43000e0510514008064001e005214080130802220080b08122200188148480442a0404a81024d003440c21402019105140822904154018502a70180148280442a02c41820254011540c23018581181510832062045405218007028828a004032000f0080130204888006240031040c0c2060a30b0820a280202540b1142045420a280a911014828800620521202c2900b850414500404a80702814848001e00401a0110a81012a05c880610a040c0c003c01030518584081150148280a42400e05105140038141030520a280100c810068001e00154180aa0c408a880183052180070282060a41450020190200d0003c00e62000e05040c14828a0040320401a0007800550602a831022a20060c1486001c0a081829051400806408034000f00398801012a040930045520068803026001e002019081150148280a42400e0500552082a10040320401a000780828a04114820aa00100c810068001e002c418022a882a10801a2000f00100c8408a801c0a20a280290501484808095020190200d0003c041450208a41055000806408034000f001620c0b1225c2114e108040c148b30284468495018c2520038141030520a280100c810068001e00154180aa0c408a880183052180070282060a41450020190200d0003c00e62000e05040c14828a0040320401a0007800550602a831022a20060c1486001c0a081829051400806408034000f003988003026001e002019081150148280a42400e0500552082a100c23005218007028828a0040320401a0007800806408034000f000aa0c03026001e00201908115003814414500520a0290901012a5c2114e108040c148b30284468495018c25200b8509ea00d91010100c810068001e00404a905140822904154000e050a91101012a05c880610a040910204840202c0521410044402822014095f1002c88113840400418000a08002840040c),
  (0x62a3323385498c95301a0a1808080808080ff, 0x124404004180010300028400282),
  (0x62a3323385898c93301a0a1808080808080ff, 0x124404004180010300028400282),
  (0x62a3323386498c8d301a0a1808080808080ff, 0x124404004180010300028400282),
  (0x62a3323386898c8b301a0a1808080808080ff, 0x12440400418000a08002840040c),
  (0x62a3325325898c95301a0a1808080808080ff, 0x2d8800028224011130e08186404c3a0000141000508010600040c),
  (0x62a3325345498c95301a0a1808080808080ff, 0x2d8800028224011130e08186404c3a0000141000508010600040c),
  (0x62a3325345898c93301a0a1808080808080ff, 0x2d8800028224011128e08146404a3a0000141000508010600040c),
  (0x62a33253864b0a87301a0a1808080808080ff, 0x4b50165a80b2d40596a02cb50165a80b2d40596a02842180210a0168129e802ef400500444802a004032020190210c0040581010b042180210a01690240111200a80100c808064084300101604042c108600842805a40a7a2028022240150020190100c8108600202c080858210c0108500b4816f040500444802a004032020190210c0040581010b042180210a016902c41c0042180210a0168129c06020882a00991881c001a140620900405440098040320421810044480222840705d20412c6057c400b2b005910411660461680001e0591010c0910c28121c450420381014248220a0101502c41816a0803424b22084e204081150148280a40c181220886900154801c0b0822901620d88302010151848480684964410204544e2040280d0604880b08c5f100038890161120b4884e2080804348220a04093420380212241481801a1400d09002d113882041a5002049a10148208a401a1400d0904a624169100e22407118080434109120a40c2820590441525302b2b00594c000a22db83003024405852288891644409c41020d282101c0148184114400d0a006848016880288b591102c8809004c83024418121271040834a084070052061045104009801a1400d09271040834a084070052061045104009801a1400d090c0920034282004c014458c24253882041a501008681024d080e001a140144582d2201c460c41a004244829030400985040b058521045100b5049c41042038029030400980423400d0a0801300a5249c40802049a70120021680a03400552006850400980288b30884920625388109c048420381014240202a2010d2088281620c0b50401a12158922cac000cc249c41042038029030400980423401445b1020c8228805883184848c0920034282004c6204181024c0202a280740585210451016910084894e220029030084680a03400d0a2101c0084680a03400d0a080130169109c4400424480823414818411050080a880130084688407002c41816a08034242b1245958001984861212c408302049804054500e80b0a4208a202d22061212084894e2200290300846801a14591040280d1080e0302481f204002d1164440b2202401320c0910200940c412000f02c8809004c830244181210c0829644401010b0501a0c0910034283024806209004054400981004a2008890054010860b29084e2040280d01881404234200a802d0440cc240e21402d122c8809388209c4080520a28a4a188340411442820984042c18824001e020088aca42188302001e008085900540148289c408062050108d183302b22205940480405416822066120710a016891644049c4104e20402905145250c41a0208a214104d6444030909080858310480202a08428000f0100444108601004a18122006851644101004a401320080b1000c4b22404003100281401406001410005080081800830),
  (0x62a33253868a8a87301a0a1808080808080ff, 0x822c6161000b44421380350455c4400202a080858100d16444061501202848007804009892022401320801312401430244184a4202d80148242c064100260290298934080264181220411484009800aa4042448c24240b4480208b400c18300b0148149200a00d09041149004c808489208a20c0910400984110500d0a00822c1805880264052052480286048810452042448c0920a08260d411000f000822d004c80a40a49005041148612180181338c8080822c188180a40a49005041149004c830244028520212240a16080183042448c091100384050a420c8184042c80a12001e0400e102124480a12400f0000f0014290030263090c185820c0830a082630248080250804354444841105100260804348220a0d4110201a2b8881644408006257110200188040540208b401320300b0148149200a181220080a8208a40848918124040128109120849108229002a9003026050a420882a0018840098104520055200604c0a14880062082292001880411608489490050080a840098c1981401320c09100202aae22006a08ac888010850001e0042181b50412404430244400310804348220a04034000f0185404da82008430200a810044564480800620050280280d64404001410005080081800830),
  (0x62a33253868b0987301a0a1808080808080ff, 0x92222591100c0920400981010b5b5007ca4028220692222080858068500281620454208818108c92005430248072020100d0400988427000809ac8808604880403428a0190142582340001e008085ac8880028162010d00d090080b0080680101307012200189656004015059120200990604880e024005018028158b300c1181072100390401c810001410005080081800830)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26310000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x62a33253868c8687301a0a1808080808080ff, 0x802221010b00806a0099100306405090620a029049003442114800806880131348109a4104013220060c1a148615080620a029049000c40100d100262690213482080264400c1834290c2a10062120620a0290480c4448006208c81b1a601843400a02a40031029028188289a40818ca0200990140540a40a0620a269021004c81004a10886018891604c030248108848c642010850001e0200888188c063408800620050280280c63600001410005080081800830),
  (0x62a52a2b458a8c95301a0a1808080808080ff, 0x10034480062000f004041418848615020c462022290201c8001e0400c1b890081b1080888530209200688003c00c424080a21811081b8200402c080a20020540805810144044428626041b8200d88104448981120188500141100a04a988081b90000141000508010600040c),
  (0x62a52a2b85898c95301a0a1808080808080ff, 0x84300421400504410850014097b1006988081b90000141000508010600040c),
  (0x62a52a33458a4c95301a0a1808080808080ff, 0x1f10000418000a08002840040c),
  (0x62a52a3385894c95301a0a1808080808080ff, 0x1f10000141000508010600040c),
  (0x62a52a4b45898c95301a0a1808080808080ff, 0x40498001e0020163000c811160ca220651080188300811a1010938880af50033b801a6204410c2a800a8188500402c000f00809300c4180408d0445802225160302ca220650303001c0e2202101090040a977002155080d88438a01181108c08240888538880840424802260c428600192988100811a0620c0444a2c060504606ca060055422800a81885008885000f020060d800647110108084802054bb8016111238881080930045060620c000f0102c141540aa6060500151c440418850c0032531021c5008c0824a002a06214008a0cc08a080183400d11810494c408ca20405502b28181800644011308888822214111220c4280888884052020212008150acc0837080404980620c205828507102830aa606020089a800a82222271101080848310a180064a6204410c2a800a818850001e0101260188300811a08894580c0b28181800647110108084802054bb8010aa8406c50036210e28046041204442837011000c40222206212037040e2810088850201600255001426022835311029818160380714023020910044c1b8200d881500341c4404111222004a062141811202222201411080a40050254c404ca20206e401c4500e2a0000418000a08002840040c),
  (0x62a52a4b868b0a87301a0a1808080808080ff, 0x1d08048026400501981108c08240e024400d118102860016400523022431098160302222647400903504416812802640701200280c0281a70540000f00404250034460450180818007808320ac42605111101d0146101ac802a20d880c002c08464a220c600191c6405444c005085028488050340a10a05091080a40404241c80880062005028080b08320a801a230228000780e0a02b0181740050c002d40054c425000a068108c8804a8c426003a02839011000c441b1010126106940034243080d580c0ba00280e80a3000b500150050341c80880264621283001c1004c86040a18005981048034240e024000f00080b008464400520201a1001480140a00a03080849c1501d00140b40908288a00688c08a06040a2002918112008068001e0400d1014250015446041210025181140003c070501580c08c002d4445041b04740050100d0040580403420c88b10980202120403408084835045004c80e024005018040541e1400f480072100390401c810001410005080081800830),
  (0x62a5321b458a8c95301a0a1808080808080ff, 0x1c68084830ac80640445224068184844a424453102036210588880628308081900149484888026438d01040c14e380424185640322988094c4080d884044520310912034010103400313ad002e3280c246006c409c64055c840ae60006e081c64044322221c505b0442482a12431050b0128508a988201b8202406806c40a081a0111220c42800a08805024d7801ee20006e402406052038000141000508010600040c),
  (0x62a5321b464b0c8d301a0a1808080808080ff, 0xa4240401a00a214400980288905c408a9180148482090505c40881150051500a41462011240288148480288511034082414400980141100a04b502084128810103200290200d0440d02a46008182945108171080c22462021088190051480288510482829090440d00288500c0a80a29014848c406028009b100484120a080340101600504402812901a008081a0018857810cc20205e4024060520380000a1000a08010600040c),
  (0x62a5321b85898c95301a0a1808080808080ff, 0x42180210a00282208430042140050244009810103200290210c00281200815795004370405b810a620406e4024060520380001410020c0002840040c),
  (0x62a5321b86898c8d301a0a1808080808080ff, 0x8430042140050441085001409771000370405b810c620206e402406052038000141000508010600040c),
  (0x62a5322b258a8c95301a0a1808080808080ff, 0x12050ac81030045a100950808948018365201298090480c810854100260c605043a103014800aa408744063a000a40a05211040414808940a40a0221a01882848350a6202530120c704063220318500045a0052a0041162406805214018828088680154800e0a101128602900402c04542942815000c4101051022a0290c1900a0c803000a048811502122210950180a40290c014850c8030020160080a80c414c8050010150110d0038280402c010150050440281215981120320405100102ac801218c880425400886820454180a40290c014850c805000a048811502122210950180a4320140088680a430052140050240102a1598101045a0060c0116850a03202251428154c40431c1018c880c61400886824068180a40290c014850c805000a04802054480c801c1428501a40a1448350341a0531010110d001168015481022a0052c0808940b0832850a0c60506382031910052180290a1900a001409285088901a060290f0940f8c8048742004116801830045a14280c8089450a05531010c6140088680154818c0a0c70406322024068180a40290c014850c805000a048020542020a10144530123200c0080580202a640092980a14c410001e05310401882814860c803010e84208128808943014800aa402902808868008b4200290188294c0500a430640181001480c4140a430640180290a01481430148084888811514c0500a4124102500284c800a4001e0084888c052014850c80120221a0070500102a0402c0acc09001480805821d08180a40055200c4188204a20225029028088680620a530140022d014860c0070200290020541150a24064400c1a988200c4140a430640181001480c4140a430640180290a01481430148084888811514c0500a4124102500284c800a4001e0084888c052014850c80120221a00705008058159811203220060c2028810105652100020542020a0402c00a08805025900c0c802228580a988806320200141000508010600040c),
  (0x62a5322b458a8c93301a0a1808080808080ff, 0x80a9000c42004c200290100b0040540081306214200689000c4080340401a00078083a2041d02400d1200188003c00c4244003110240c188481014408082be28021006810105020160080a8040541010500409be2802188500141100a04be8803dc400001410005080081800830),
  (0x62a5322b464a8c8d301a0a1808080808080ff, 0x4054001e01423208115043a10309081423200203404054001e014232087420612102004c35e004020344009821d0818e80019048508c84005262021002034400984005202049a40e80206060e6206320131040d984400222c0421600703018448c6440104d401024c408a80208b6203020060c0101a4005262021002034800a42004c042160070301842821d08000f0046444184480c214184840c2031f44010642862009080130201c8001e0400c1b19080232220643003214019029880c04011300e0600203440098400527d10071004861018080344003120018804054001e00401a100148508e00643000a04805045dc400cc202184a00c241061202001410005080081800830),
  (0x62a5322b464b0c8b301a0a1808080808080ff, 0x8013002a900a428180a4080130010163b2049d82202c29016940800621002600552014850301481002600202c764093b04420ea0103508e3a0041d02400d1200188003c00a424785807c6403e5401f8a00852120405102020a801a2180a4080131000c4001e00404a81024c003c0401132022531004988084400520401a2001880381401548400d1200188003c00a424400d1029050003c00a42400aa400702802a900a4240401a310088832060094a180a40080b1f4401f8a00810160405102020a0a42800a0880502598404004180010300028400282),
  (0x62a5322b85498c95301a0a1808080808080ff, 0x8430042140210c00281201411000f0142c05dc040ee2005310129888063202000a10010300106000282),
  (0x62a5322b85898c93301a0a1808080808080ff, 0x108600842800a088210a002812f6200f950074a8094c40800418000a080081800142),
  (0x62a5322b86498c8d301a0a1808080808080ff, 0xc6202184a00c241061202004180010300050400142),
  (0x62a5322b86898c8b301a0a1808080808080ff, 0xf2a00fb4007b88018c40400141000508010600040c),
  (0x62a53233258a4c95301a0a1808080808080ff, 0xd820203e0401e2040f900001410020c00081800142),
  (0x62a53233262b0c8d301a0a1808080808080ff, 0xd820203e0401e2040f900004180010300050400142),
  (0x62a53233454a4c95301a0a1808080808080ff, 0x7e100360809b0480b420205e0802e20417900004180005080081800282),
  (0x62a53233458a4c93301a0a1808080808080ff, 0x100680422a204890342504021ac2d023c8224984242060679140a0e2800078002aa0409500184880204c10068001e000aa4040c0ce2288c2c227c50043425040098f90408684a0108a84021a3020c00aa800602c2060a40950000f008013008058c042a6c0281401500612202c2a604510028540c5060309148141907140071062004c0454a00e20c0142a01c0a108aa107440812a026109100260c0830400980422a08182800781d08a0b42020684a0200d003824e84606c03003c2040c10a50a037c2200409101006801c1200e05018291000c42004c081222001880805808095018488082a00411202c2a130848986040116401550204a8102448a042401c12004098342500c10a2c4440784094280d484500422a08182b60180a00a8d8050016150984244c302008b25211403c20402aa00180b204a8102448a04240081302115040c15b00c0d80502802a2d08201a1280f084181060007800411208a94108aa00285405854c08a220e881025404c21210305604d00a11c168090b42086003814015180854d80600784094280df0880204545a1010055202060a80183016151071400301608a946003814280d28054b400a5a0242d0820e08902610928109005520042d0b42084814190714007106008b208182a0060c2060a001e001615022a50812242618120e280055200382410305000f0240a0ce089050212021152d0809808542c444602150811510730250a036c0303001c0a00a80f081004098342501e108020a8100263e2802204888006206212200188812068006200409ad0900480d0409110784080c24402822020a800a04bf08005e810d82025a10203c2801e900000a10020c00081800282),
  (0x62a53233462a8c8d301a0a1808080808080ff, 0x7d1002c8809b0404d824006e080362041b900002060005080106000282),
  (0x62a53233462b0c8b301a0a1808080808080ff, 0x2004c20c88b60181b00a09028300aa8140848a0428801a2000f0240888e3022ba4400401a0130a8038142a444185808c281461406b204807a080881a01e1020c01505214080130081220141100405840910148480202c00e05200189f4400d82025910203c2801e900000a10020c0005040040c),
  (0x62a5323385298c95301a0a1808080808080ff, 0x1a81000418000a08002840040c),
  (0x62a5323385494c95301a0a1808080808080ff, 0x42180210a0108500141100a04ad080817102000a10010300106000282),
  (0x62a532338588cc95301a0a1808080808080ff, 0x42180210a0108500141100a048210c0028120081536e004370405b810b420406e4020860504340000a10020c00081800282),
  (0x62a5323385894c93301a0a1808080808080ff, 0x42180210a0028220842800a04ad08101e140002060020c00028400282),
  (0x62a5323386298c8d301a0a1808080808080ff, 0x1a82000141000508010600040c),
  (0x62a5323386494c8d301a0a1808080808080ff, 0x35080817102002060020c00028400282),
  (0x62a532338688cc8d301a0a1808080808080ff, 0x42180210a0028220842800a048370405b810d420206e402086050434000141000508010600040c),
  (0x62a5323386894c8b301a0a1808080808080ff, 0x8430042140050441085001409595803508081e14000141000508010600040c),
  (0x62a5324b45898c93301a0a1808080808080ff, 0x320940804a80620c53014002854480c80602a0510a00204d6c012a60281a0c0b000c8812240c4300050a9009500c0540a2142012a0288514c4103418160019102448010260c430530140180a80c4180aa05686110200d0422a8ca06028e041025402289051c02180a20200d0602882004c20029000780080580803400409a00189940c051c0802046807029003440a214204a80c051040098800620401a3280c0100680620c062180007801885051c026003801882818860080340050a807028812a0301441002600204c808940c42808a24040520202120408d0114280078001164341812048900204c1886021154162220c00354c050402540510a3209400c0540c4282012a0288514c410a6028030150310a0602880620c3ca20547020030164095008084947020804a81144828e010b11114c410a602803015102540a3804c0070204a8007048038145190208a24298820188600a2147c0a04c0510a3804c0070031050310c00142a01c0a28c81102540602881144800409840520202120c428100263aa803940c08006206212147040a3204c00701022a0288500c0540c414204a80c0510400988006206212147008a3204c0070031050310c01006800a15204a80c0510400984044a4003100204ca38100c42808a24044444202900141100a04bb880194404ca22053102146404a3a00001410020c00081800142)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26385000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x62a5324b864b0a87301a0a1808080808080ff, 0x62009310608084680848901046900950140680a40c0620500685188024c405062018004055004c8801a2400d1029031880440202c400c18100c9004c8c4012008aa2ca220826a0a222818a808c5500003c0f1900b8ca0085450440c82045418a80860740016880222a0201910640c161480b484401320280d198050001e002c41b3012198014cc408620110100c80846840254008aa006850015480a414042488403a188024040321022a041540a0816a222262011106c08804a800b4400d0a2888a0440c831501000f0106445880a00181300d0a24a02d253022206438c8090640d880c0058831522201689062a028c06801115002a8861016220640520a3311000846830a48005a21064443032208491071123101800812680183005a20068501c4500e22405a08829050140682206418a80841444003c031501184058c2920440c80222a005a210644420a2240113620110100c818824c4012008aa2009900202af1900980a2080131004c800aa41022a0212240202a80264082888811501091201015400c180455188084c4060620283101080202a2004c0211a2ca221e320105a82101250811504009801154180a220060d004c8084890080a8068500202a80183008aa310109880c0c40504804581689100306084890080a8108d0602882004c401320042d1988040c40a06209310048800a4c41820211a100950109120a0340520603102803428c4012620283100c00202a8018362009100148022a8b288878c805c6500051164044a02c4182d015988100a034062050108d0804a80115400d0a310049880a0c40300080aa4022c602882004c4013202c290003c05040b10a8a28889198810cc02820d8200078083604a222805a42101128800a4058836620420099001688cc04866014106c10003c041b02071140e9024610162206862d010c202c643028026411032100950003c08018362009100148051160b0a462021100148022a8c4042200290c0510140680c40a0211a0068500216892889494c0aca820003c0a222828205906c11650123080b110323c6402a081641914401320c05100202a0202c40031310049883040423404244808234804a80a0340520603102803428c4012620283100c00202a80264400c1a00689004c80a40c062093100480806401154594441c6500832220e222058580c282802168084910080a8108d1980144c4501022a04154100344840700201914102d880c00588302d4110644430322084910711200604c61016042340085a3101800812622064400c18280d018824c40120080a8100c8022a880264180a2080131004c800aa41022a0212240202a80264082888811501091201015400c180455188084c4060620283101080202a2004c0211a2ca2200b5042024a1022a080130022a830144400c1a00990109120101500d0a004055003060115462021310181880a09008b02d1220060c10912010150211a0c051040098802640085a1ed003988040c40a06209310048800a4c41820211a100950109120a0340520603102803428c4012620283100c00202a8018362009100148022a8b288838ca000a22c808940588305a02b31020140680c40a0211a100950022a801a14620093101418806001015480458c0510400988026405852200189e320108430000f00210a07681001015100262001880202a0202c1da040405201085010109400310028140140600418000a080081800142),
  (0x62a5324b868a8a87301a0a1808080808080ff, 0x1cd401e6a00f350079a802202900202a4003120060c1882880264082888210a0080680101500d0a0352400b508001e07d4006001880140a00a037b4007b9001dc40000418000a080081800142),
  (0x62a5324b868b0987301a0a1808080808080ff, 0x100d0800a4a226010125038091000c4c4260082a800502c034242004c2012a0c051082206c42600720220018820aa00e40400a05806848602884111210026100148080684115020888a001880140a00a0362d01316c018b30001013200290100d00405880062621300080b00140600a05640342166058b404c5b0062cc01044442029010109072100390401c810004180010300028400282),
  (0x62a5324b868c8687301a0a1808080808080ff, 0xe4a40808068100d00412606aa0082888188c010860001e0042143929020201a040340104981aa800c46008430000f00210a0636000180b1603232904194810802640620a0b01901a9100d0a400e0981aa804360801a0a2012a3290200412680264000f010044c188280a40a610090280a88122ac62040340a886c10232060141500d05018850140540c414031120210a08122ac62040340a886c10232060141500d05018850140540c414042140100d0622082004c631200b01501c45008489068520c46800382606aa018d011009500201a9008b6520400824d8c48001a0a200292809a0a082621b04000f010044c18828c2012610090100d0580a80e228042448342906234001c134804581aa8004126c624018d0110095003414400525013414104d9481021b04000f010044c18828c2012188820100d062018040340520930804820a223100c200290801300201a040340421800078010850c204240132018891000c4c62204003100281401406c6202188a00c442062202000a1000a08010600040c),
  (0x62a532534588cc95301a0a1808080808080ff, 0x10418c083008058008151622210044d80064219111623000554003416b42080554200284c60414b424002c448100b0113880c428090c48c091060418088947c2200310900102a2847010e880c0c159042400954480e42d002968090b4208382220c091120054c8054288818162241b140c00320040a8200d0100680c4287c220022250400980889428209080130a08140c42404442836211043800208328221037041680900dc1012034036205200d050448044488310a0028220140906e402086050434000141000508010600040c),
  (0x62a5325345894c93301a0a1808080808080ff, 0x2d0821813042010d181062400a9800e080183050580200d10034440903108aa2508881e0280081308c848ac511813200f09048015102444010260402c05058018034003c0060895a10103c2040454402283181222d082168014c08a2604c8102445813040081306a48018034003c0c08a20551802a8880142a706402012a008a88010260600d0401a0c091168410c0070062180182a05e088b4060130863022881e0181190910086b001c08122208034004098180341416049c90a4e4840aa440142a0228338320100951200540a091181220c08288122200813050580180345a980294d05a030098431811440f00c08c84880435800e04091100409818034141600c428020163026081a920001e006a442400a9800e00a01508085a0060c1416008034400d110240c422a8b420228c8090240d800e09002a050580200d0010260f0140401a0182a0e22880d48810026080130a08140f48028e20147008a0884020852012a0c09116841026144050580280544c2180d488604c1080434400989002a6003804042d00306801a2204818845501e90051c4028e01141028408a8b42022012a0c091168410c0982100868282c00c01a9002a6003804042d003060c430400d110240c422a8b4202078408182a1800e01010b400c190240c4222a2c460162282d0820003c002283181052d09000c01a2f044011511024440c01a0a0b0480150c091168410b400a604c83026081a920001e006a442400a9800e00a01508085a0060c14160801a220481884551684040f014030540310a0400980f48028e20147008a08140c4140550a02a8c0e0c80001e008c84900950141600600d48015141028604889008b0545102855168090c08a241182800781047020aa3008c8482a8501e90070444181222400a81416006089282050310a040098b420214238098415684100f08128e2014700900306c007028c808310c0010268006201042831090a38200aa110621800078015502b4240050488182a1813022406807840947041200d05190120488941120188500141100a0483c280a3a0000418000a080081800142),
  (0x62a5325384c94c95301a0a1808080808080ff, 0x210c0108500842800a088050240c106020a4021120188140c502fc0407e1002d08081710200141000508010600040c),
  (0x62a53253862b0a87301a0a1808080808080ff, 0x3e09021e102b22404003100281401406f2a0087a0803c2801e90000418000508005040040c),
  (0x62a53253868a4a87301a0a1808080808080ff, 0x7c120080131d8480010150201a200188800a41004a10026029024604880c40c28228141028800a42004c0201a005034148120843004214000780a08a05041218122100148003c04005210026014250604900842801054008225e8480c42600784083d041000c400a050050183c2801e90000418000a080081800142),
  (0x62a53253868c4687301a0a1808080808080ff, 0x3e0900804a8c007048015031050141508006200806804034080680a4117a5004082c0108600f41018d022001880140a00a030785003d2006360000418000508005040040c),
  (0x62a5466345898c8b301a0a1808080808080ff, 0x10014808058001e00401a200188c3804311056c23001a8140d502ca06010a28080541e1881f1c00fc600484520010161004c10088885140c38043110578e007e30032d4021c4600e22201a8140d50206a03650302001881884861c10004550052c01012ac003206218028850428a001c0a0e22201a8140d5021406803501b2818020098800620e22201a8140d5021406803501b281801882880062062123011a00805861c1030c840310a0028222011100a04b7880194404ca2204b102186404c3a0000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x62a54663858a8a87301a0a1808080808080ff, 0x249318a088080a862212ca41030d01186500c3208084910080a90095194810010b406a420711201a12806aa04a12201aa08034281004c0802600822c021688026400d0a0300d0015481004c0802600822d2c41031109031140844140c4440622401045be0502041160c03410882804054804a8962084013203105083608010b401045a00990180680620a03114004054034280202a0311204013004116f8140810150300d0628120d0850822a0352100d106ca40865014258821800e0010b401045a0099018068211052012a006850628220202a031120401300d54000b44650300401301481461904005a2100950422882110530c811868080216801a140601a002a90200980402c01045986410422882110530c810042d0180681004c010458188a0080580a40a30c820845104220a619020085a0300d0148141004c0201600822cbc8104025400d090844150030621054600380c5045e5005962404b1012009900c448801a2020163ca00a041160d0a430521031051004c800b440080a840131040944005230909258900c3404c007041034100950800a40101501045831051004c81004c0e8c200822c1a14860a420620a2009900168801a140080a840131040944005200d090042d00d1500208b0620a20099001688010152012a040131940c028189035500100b061816fa00881045834290c14840c41440132002d100202a1004c41025100148c24240208b068521829081882880264005a20068500202a1004c41025100148034243d18018884be9003f50010a412794807ca00a14824f2900b0c822009904220a9624030d013001c0804a82110520029004054041168026400d0a0300d0200980d0a44b1040c4424148140622818a048342141a908ca408650140042d0015480208b4b1200404340202a40254200290068512c4100c03465018029049e5201f2802a0d821864104220a0101520029200990800a4402542002900685018818d260220d82034290080580a40a3da006189800202a400524013210095003428400520080a8404341cc10ca0600e882906c101a1480402c05205100950034280a40a200290040542021a0e60865030035204a0c88d260220d820506140202a4005240132252604804a84005200d0a3280c0148249690120d82186411004c8211054b12000822c180680a40a08086804054804a801a1460038200990422884005206858040130080580208b188848398201a90251e0420d821864101a1480402c0520500822c180680a40a08086804054804a801a144b1043001c0422884005206858200991940c079c008355025890004116010b40601a0290282021a4025400d0a3001c1004c821144200290c5045e50050d0b03ca085ed002804a84005200d0a3280c01482496901068581418488360861904401320844146a3024005220029074510f320141b04068520100b0148147b400c3130004054800a48026479401506c10c3208802641088280822c180680a40a08086804054804a801a144b104258901800e080264108a21001481a16096240010458042d0180680a40a0808690095003428c007040132084510800a4314113ac807ca00a1a16079410bda00500950800a401a14650180290492d2020d0b028309106c10c32088026410882bca00a1a16079410bda007ca00a1a1605061220d82186411004c8211053ac805c6602e2824f8140e50301e6403004c80d0a402016029028200980208b650303e24032c4103110940132034290148140622830d01186500c320800b442012a0845104220a6190230d010042d0034280c03400552040130080580208b30c820845104220a619020085a0300d0200980208b031140100b01481461904108a2084414c3204010b40601a029028200980402c01045979020804a801a1210882a0060c420a8c007018a08bca00b2c48080264300a12588080c44880062700b000078062a0231411700b00188a0003c008428042183c6402628120d0850822a0352100d106ca408650140042d1004c80c03403112002a904220a4025400d0a040130200980208b65030040130148148018318a04834214208a80d484652043280a0c3404010b40055200822d2c4801010d10882900950034280c0344013220060c1806840052020160290292c4040622440031286605c02c0001e018a80a58821800e020150042180804452c4400208b0601a02902801688801830085a0068502009820111010458310301482480183108a210014820098201112012a2588214330231409700b000078062a02084306b500779001bc010de20050cc0a589012d01241a4410088900950034289620802016258881004c80622400501802814c3202002060020c00028400282),
  (0x62a54663864b0687301a0a1808080808080ff, 0x40130401e020509400c1a00708200980100d010160210c0003c01110c18a8202d21023608cc00a662043300a022288a418172040900950015480e228071120280d016812030a4010160803c040a1208430000f0180508800a4e4082000f0081425c8140e4081005a210095003414c40226203033102022288a418166208031028169080e608071120280d016812084304911400ea10061481004c4013200c215000c4801830802600c21598820c401249114044520108500308949130200688003c011105090340088a803414c40220802620018862a0264091405c10108d1004c860103060150280d008064801a26201104640d00306111050903400e20c208a80b4880185400c215044d0802640111500e20c62a083150805a44200991003060222a0185400c214240d031501000f0040928c02840c40a0501a20060d880844005201c41a089a1004c8104540822a040928c02840c40a0501a200709880844005201c418c541062a101206818a80a0060c003c00b48808c81a0099020494111050903400c2142049460142062050280d100306c40422002900e20d044d0802640822a0411502049460142062050280d100384c40422002900e20c62a0831508090340c540500306001e005a4400c2a0061488006220029200188034140b488018540c54042220a120680184280505404058111480421404442462a0800aa40111500602d0030604032400310803c040a12001e005a42046c1198014104546620439000c222880423440132100950061480308518a82002a90044540180b400c18100c9000c4200f0102848007801690811b046600504115198810e4003088a20444300846880264018521009500201ae40816c130290605b04a09e2200711802d0240611292260088848805401086020111400310028140140600418000508005040040c),
  (0x62a54663868a8687301a0a1808080808080ff, 0x35a803e9401fc800fb400779001bc40000418000508005040040c),
  (0x62a54663868b0587301a0a1808080808080ff, 0xf1900872100390401c81000418000508005040040c),
  (0x62a9321b458a8c93301a0a1808080808080ff, 0x800a801c12308a23b08102020608034068069b10204021a4807000e09181140188600402c0401a00204cda2081398130882bb08114c404901a008081a00189da801ae4205730000204c100680402c08081880131000c40402c080818080a9da80101548573001c6404a142250b0153014298821040d0604480621400504402812ee2003620224060520380001410020c00081800142),
  (0x62a9321b85498c95301a0a1808080808080ff, 0x42180210a0028120843000a08bca802d3820a620230e802406052038000141000508010600040c),
  (0x62a9321b85898c93301a0a1808080808080ff, 0x108600842800a088210a002812f6200f950074a809dc4006c408531022406052038000141000508010600040c),
  (0x62a9322b85498c93301a0a1808080808080ff, 0x108600842800a088210a002812f2a00d3101037200e228000141000508010600040c),
  (0x62a9323385298c93301a0a1808080808080ff, 0x1a81000418000a08002840040c),
  (0x62a932338548cc95301a0a1808080808080ff, 0x210c01085061d00078502086050434000141000508010600040c),
  (0x62a9323385494c93301a0a1808080808080ff, 0x8430042140050441085001409695802d08081b90000141000508010600040c),
  (0x62a932338588cc93301a0a1808080808080ff, 0x210c0108500141104214005025684086c40805c40a086050434000141000508010600040c),
  (0x62a9324b864a8a87301a0a1808080808080ff, 0x1080e08026400d0920060cc081808489302221044141c8042004c0201910015082222c426002c41816a0801406058852088a080131884c04025200d0924802d242068018342038016214884e03090338a009c5040804a40423438a02005034c081805885221381009488222831409180829811408220a0140d20129200991080e005885221381009484009840054208888390080140680062388a0181031000c42004c10026004055884c0800620050280280d000c40e40238a041c4500c089041111080a4040424003c071500072100390401c810004180010300028400282),
  (0x62a9324b864b0987301a0a1808080808080ff, 0x2002a20099060288801834203801420c0a1240a40c0620900684840098001e0010160100c8800a801013404c29a9101004c8050b0082a80c0034c08a001a12000f00080b0140683a409428c0b108c0028160d41106a409a8090d48080d4036711001420d884c08006259444306c81444904135020d882646053a102a2260352200c82240a1600d409428c0b108c0e0a806045006a408350459c440c4260000f00210c010850010130201910015040098800622008a8080b08322208428080a40404258b404800620050280280cd4810000a1000a08010600040c),
  (0x62a9324b868a8987301a0a1808080808080ff, 0x800a8058830211900822c0281680264000f00300b0188186c04430222000780040540a40a184058068486001a2004c2002a00404c08068058830c0b800822d004c80c02c05205181110228a40848907304104d40804a401152052090300b0028166c408360120c202c826a00140b052050045480b10a4025210026202614826a00140b052050045480b10a4407020129200991084e0001e016032019848c088808489071182482288320a0222c209a80605c018058704093828080822d004c82004c201291b0090610160140b0520500078022a0601a12180068100d00202680062382049101900cc240b0b00c0b8104d40028168026405209041540c08880848907118248228610160208b00d090c003402026400540201a080130e08120208b40132080130804a46040c360120c202c0281601a121800682902802026040344003100078010860084280201a0080a804054010130421404052020212800620050280280cd8820000a1000a08010600040c),
  (0x62a9324b868c8587301a0a1808080808080ff, 0x400984011500d0504440c60288400541002600402c148240c02c08881a809a002016c6202031122001880d1600203200d05392c03e92010b0b0362042446800c460001e0042180210a1404d01014804214040425e3201c62204003100281401406b19803620824460463202004180005080081800282),
  (0x62a9325384c8cc95301a0a1808080808080ff, 0x108600842830e8020860504340000a10020c0005040040c),
  (0x62a9325384c94c93301a0a1808080808080ff, 0x108600842800a088210a002812de800fe4007f080168404000a1000a08010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21705000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x62a93253862a8a87301a0a1808080808080ff, 0x3e0900822a04114400a06981030c08889a410401322680c1340240288d30a809c09400a10a9200a10026100150188220a40a208a8248028040542004c0080a9a0191004c800aa459110185440822220c411042140210c0003c02004c010458c0911f048041150020b81045100281a6040c30222269041004c80a41218122080130800a840054014469001500a10a0c4117c120002a901882208428042183e0900d00586040c201291a00b0121580c550048469146050170400aa4383201045408222804170005a10c24246101a9a40851112041148c08a06044802842981030804a42004c7c120021225f04800e403062088210a004116b22204003125a80ba9481d4b00fa5005c09400281a0208b10086904414003c01010b05205248028c081810452062088210a1804e041a50185a00068480511aa222459110100949000c4302447c1200210c0108500c411381282009906048805085228d00804342021641105000f01045400281a0208b05205248028200946040c0822903104410850c027000d0900a23544448b222020129014215000c42004c00d0a3e0900181120222c30206000780208a4411502088880604c1882208428005520c08300202a451a006208880434604181045230228000780202164025220882806850822a09200a04856002a90e0c809a408062a80486248a3024507008229181140c08181010b228d0100948034280222c30206000780208a44115020888802a900202a1010b20129104414822a09200a00a06981030003c01045200d0a0c08315c141baa0084846be09001c8061010b228d0100948148149200a00d0a002a90108600842800d090088b0c0818001e0082291045408222201813062088210a0015483020c0080a914680188222010d18106041148c08a0001e0080859009488220a01a14208a82480281215800aa43832026902018aa012189228c09141c0208a4604503020604042c8a3404025200d0a0088b0c0818001e0082291045408222200aa40080a84042c804a441105208a82480280281a6040c000f0041148034283020c570506ea8021211a090ac005521c19013481012189228c0880434202163020c082291811400281a45070228d0100948034280641308085914680804a49200a00d0a002a90108600842800d09029048044586040c000f0041148822a04111100c09802a90604180c4110080a914680188222010d18106041148c08a0001e0080859009488220a01a14208a82480281215800aa43832026902018aa012189228c09141c0208a4604503020604042c8a3404025200d0a0088b0c0818001e0082291045408222200aa40080a84042c804a441105208a82480280281a6040c000f0041148034283020c570506ea8021211a01a127c12003900c044586040c000f0041148822a04111100c09802a90604180c4110080a914680188222010d18106041148c08a0001e0080859009488220a01a14208a82480281215800aa43832026902018aa012189228c09141c0208a4604503020604042c8a3404025200d0a0088b0c0818001e0082291045408222200aa40080a84042c804a441105208a82480280281a6040c000f0041148034283020c570506ea8021211a090ac005521c19013481012189228c0880434202163020c082291811400281a45070228d0100948034280641300d09029049f048008489062500c2d000511a05085340161c1901348109a40208229181140c081840252011160210a004116a222459110200189f0480b22086e12044042c01548090ac04846a69021308249a41058130114605004c80140d400e1000780208a440252400311069406168001a12208a80105c082288f824084846904540822880140d30206000780c08889a41059110200990148240a03201446be0902109127025006208a001880c8269a0123020618111134820b2208401320088b1b84810c411042140210c1e92010140d010458804348220a001e008085829029240146040c0822903104410850c027020d28100948034241010b228d000822c804a40a40a490050068480154808430011160c2d000511aa22245911020018860488f8240042180210a018822f0b00f8520616605004c83024402842900151f04810c08918124080434604181045230228002d08c08906040c08085a105488a0e0451a000d0a0068480511a4518120129014214d005800aa438320269021348040222c08229181140c0890050853020610094804116a2224591102001882021600aa40485602423534810984124d2082c09808a3028026400a06a00708003c01045220129200188834a030b4000d09104540082e0411447c120424234822a04114400a06981030003c0604444d2082c8881004c80a4120501900a2344021a1010b208829045400281a801c205205248028200946040c000f0041148804a480062100263d2402e04a0c0270228380068480511aa222459110100949000c43024402842900151f0481084897c12043022410860040b002048bca80364480800620050280280d6440400418000a08002840040c),
  (0x62a93253862b0987301a0a1808080808080ff, 0x795007ca803f2201fa100b8d803ea003e5401f2a00fc8807e8402e3600f2a00f95007e8081f2201f2a00c013201420c208a430244302220068484009800a052002a3ca802d4880f2a00d91010028141811210452028419009482021601a1218121030224200948006200502a0099145508b220435202274601e54018026402841841148604886044400d090801300140a40054795005a91000140a0c089401320c09100a10601a1206044880130800a800a03082291a9011e5401b22024e8c03ca802e3a0071540428d03e8402e36000c0a87d4004210c0081600409102048981141e5401f2a00fc8807e8402e3600fa800f95007ca803f2201fa100b8d803ea00210860040b002048810244c08a0f2a00f95007e4403f420171b00795007ca803f2201fa100b8d80031281f5001f2a00f950074e803a72013094800d090c09210a2a06045006208831205b2281d9900e8d80756403f4040f1900e9d0040502c208a40508320129006848c08a01004a40031181110148180c41106240802815004c80508308229181140c088800a050620883120440098400546c8a05a8091f4040f1900ecc8074e803f4201db100e2c882c8810c08a00c4110624080280c61212b222078c80766403a74016045006208831205000c41004a0050290015003424b22080080980280c612129915034038346503f4040f1900ecc8074e803f4201c59107d0806744400140a00a030050280280ce0c8030948020b8045541a740101013005018886240140a00a03042449c0940c08a00c41106240a001882009400a052002a006849644109d1805958000281401406b2240042180210a1e5401f2a00e2c88214449f4201fa800f95004028140140601a124e8c01c6c01000c400a050080980502c208a405083201290c0908c08a01004a400311811101890200a057950074e803e5401d7800d910200281401406c0270591040312044009800a052002a00281401406a222400a058411480a1064025218121040129000c480264062409001500140600a0538d80181141004c80508310026041148c08a00c48100502b008d144448b2208591021a90100140a00a0300d092001880140a01013042180210a164404f2a00e9d007ca803e5401d3a00e9c805c7401e5401d3a008822901420c804a41010b00d09181140015480c41106240840129000c400a05795006009900a1061045230228002a90188220c481400310028140140600a0500501802a90034241045202841900948202166045000d09002a901890201013080252001880140a2004c59102029030800a871d00042180210a1e5401d3a00f950074e803e540171b00400310028140202671d007950074e803e5401d3a00f95007ea002e3600800620050280404ce3a0008430042142c88090a3406a41006248031221e5401f2a00fc8807e8402e3600fa800f95007ca803f2201fa100b8d803ca803e540171b00060543ea00210860040b002048bca803e5401f9100fd0805c6c01f500100a05005018310441085004091020583ca803a7401b2208591013ca803a7401f2a00e9d007ca803af00171d007950074e803e5401d3a00f950075e002e3a000c0a87950074e803e5401d3a00f950075e002e3a0008430042143ca803a7401f2a00e2c883e8403f5001f2a00b8e801c6c01e5401f2a00b8d803ea002c08a0f2a00e9d007ca8038b220fa100b8d800302a010860040b002048bca803a7401b22087950074e803e5401f2a00e9d0074e402e3a00f2a00e9d007ca803a7401f2a00fd4005c6c01000c400a05008099c740018150f2a00e9d007ca803a7401f2a00fd4005c6c01000c400a05008099c740010860084287950074e803e5401c5910428893e8403f5001f2a00b8e801c6c01e5401f2a00b8d803ea002c08a0f2a00e9d004082340281660444052062009904021a3024406044880130800a800a03400312c8880612126c5101848534640be3201d5900ecc807164410a224fa100b8d800302a010860040b002048ac8808d4820f2a00f95007e4403f420171b007d4007ca803e5401f9100fd0805c6c01f50010843002058010245e5401f2a00fc8807e8402e3600fa800f95007ca803f2201fa100b8d803ea00210860040b002048ac8809e5401f2a00e9d0074e403e5401d3a00f9500716441f4201fa800f95005c7400e3600f2a00f95005c6c01f500160450042180102c008122f2a00e9d007ca803e5401d3a00e9c805c7401e5401d3a00f950074e803e5401d7800b8e800210c010850f2a00e9d007ca8038b220851127d0807ea003e540171d0038d803ca803e540171b007d40058114010860040b002048ac8808d4820f2a00f95007e4403f420171b007d4007ca803e5401d3a00e9c807ca803a7401f2a00f950074e803a720171d007950074e803e5401d3a00f950075e002e3a0008430042142c8808d4820f2a00f95007e4403f420171b007d4007ca803a7401f2a00f950074e803a7201f2a00f950074e803a7201b220238e801a9040189400c49006244000781f4800fa20062cc01a90210a30200418000a080081800142),
  (0x62a93253864a4a87301a0a1808080808080ff, 0x3e0900108600842805204a5a80ba9405c4250785206ca421e160105a907c1200210c0108500a409000f00c0920604900842801054008225e5201f4a00c00310028140140600418000a080081800142),
  (0x62a93253864c4687301a0a1808080808080ff, 0x1a85082a226151030a84261121388100c41230a822183806340480264052088210a0080641010b03009800780800a82004c0080688013020094c6a107c120028225604c02114818c84084424632102110918d040c0921e1481f4a0088025100150800a80100d785207d28020416008430010488c6811000c400a0500501bc64026360000418000508005040040c),
  (0x62a93253868a4987301a0a1808080808080ff, 0x7c1200210c0108500a40902d4134680b65210d1b00ead007c6802d8810c5a8002d483e09001086008428052048007806049030248042140082a004112800620050280280cd882000418000a080081800142),
  (0x62a93253868c4587301a0a1808080808080ff, 0x801300201680062042182c09802229031908088848c64202221231a08181243c2903e9401800620050280280d63404b19801002600402c800a88006258130310941884604005400501802814141120a4814c0382866056330031a0218c808082c0108600209178c805b104063600004180005080081800282),
  (0x62b11a1b85898c95301a0a1808080808080ff, 0x511012406052038000418000a08002840040c),
  (0x62b11a2b85498c95301a0a1808080808080ff, 0x14440400418000a08002840040c),
  (0x62b11a2b85898c93301a0a1808080808080ff, 0x14440400418000a08002840040c),
  (0x62b12633864b0a87301a0a1808080808080ff, 0x4091020484102420050280280cd6810000a10020c0005040040c),
  (0x62b12633868a8a87301a0a1808080808080ff, 0x20488102420812100281401406000a10020c0005040040c),
  (0x62b12633868b0987301a0a1808080808080ff, 0x2048810242081210028140140695a02072100390401c810000a10020c0005040040c),
  (0x62b12633868c8687301a0a1808080808080ff, 0xa0500501a5888063202000a10020c0005040040c),
  (0x62b12a1b868b0a87301a0a1808080808080ff, 0x404502022403d2001c8400e410072042406052038000141000508010600040c),
  (0x62b12a2b864b0a87301a0a1808080808080ff, 0x4045020224031048148186c410595021b90200405840509000f001f205f4081fe000f40241b1020900e00202c000f001620d980606c40810085981028220a801a14062093b0041080e008430202282009900202a10a4408481840510808a08026405206031049004c810a44084818405100202acc030760101b1040d88106040a042180108d0900e06040a00d0a0210c0808a0802640852204240c2028801015372040080b1000c4802640852204240c2028800a0300502bb100121302001410005080081800830),
  (0x62b12a2b868a8a87301a0a1808080808080ff, 0xd4810001410005080081800830),
  (0x62b12a2b868b0987301a0a1808080808080ff, 0x201a0080b0044542010b0201a288888c08144045002119200990201c848070202848068481c0480202c0201a0007800b106842702022800404c2148810903080a20100d1d00600140b4013208042c214884807000d09181028212060202c080828100d0808a00101307012200189004c80e0240852204240c2028800a0300502a56a012b30090981072100390401c81000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26625000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x62b12a2b868c8687301a0a1808080808080ff, 0x1a9021003440622220288818850140540c4140852220018810850001e0031122801a0108504044800806a0018821206ea020752002426042020a00a0518d020c640463600001410005080081800830),
  (0x62b12a33862b0a87301a0a1808080808080ff, 0x20488102420812100281401406b220207a0803c2801e900004180010300050400142),
  (0x62b12a33868a4a87301a0a1808080808080ff, 0x10244081210028142048400a0307a0803c2801e900002060020c00050400142),
  (0x62b12a33868c4687301a0a1808080808080ff, 0x1011402048810242005028028140140610244740283a01206320840511240340282a014822404480812200280c0201a04034000f00c6c0010860020b007a0803c2801e900004180010300050400142),
  (0x62b12a4b86898a87301a0a1808080808080ff, 0xf408004180010300050400142),
  (0x62b1321b864b0a87301a0a1808080808080ff, 0x3520424060520380001410005080081800830),
  (0x62b1321b868a8a87301a0a1808080808080ff, 0xa160050a4480510080a8580c80c424650303281400281a0208b30206021224148144045010026080130041160e230240380212241a92040450042180040552014480264401320424152150410103282098210a01091240450485c0002a90044580140d05205080434c081801a12028520210c01092208489085211011404009804034485c0002a90044580140d05205080434c08180508500d09014290214842004c042448100d0808a00843006a08a009902120aae220770102889812034010103400312ca809004c81010300501802815dc8006c410362042406052038000418000a080081800142),
  (0x62b1321b868b0987301a0a1808080808080ff, 0x1b90001c8400e4100720424060520380000a10020c0005040040c),
  (0x62b1321b868c8687301a0a1808080808080ff, 0x615080311210142442290901a020288839840900d008428031182b0a83584c0ae220501341201a01a9020842804244ac6600da9000d484485410398400d026010ac03448b2812101348820521012518103080a2201a0c108860210a00201a0c414650213281800c448901600852120018810850062240310a0290481481421144042180210a1000c40a40a0310a242a08422880548558cc01b520014824901a0085210210a008068800624003101a20d21504211440204ab29021004c8480680520501889010850084280201a084510188282004c4003104050820206ac26057110021245584c08626036030021224808a04044818d022001882028400a05005019b1040d88103190118d8024060520380000a10020c0005040040c),
  (0x62b1322b864a8a87301a0a1808080808080ff, 0x202acc0500711213d006d6809a222408481a001882020a0202a000f00404140846801a14401320c0520003c0405090852204240c2028801015100262001881c8046b408b7a00501141444c08006208082802814014067110167010339000e228090981072100390401c810001410005080081800830),
  (0x62b1322b864b0987301a0a1808080808080ff, 0x1a902121302001410005080081800830),
  (0x62b1322b868a8987301a0a1808080808080ff, 0x400d1042910808a02004c400310007810038440509000f00162140b4480115200a05829028c081880062100262109c003424404504003100404c08068084300201a0210c10038440509000f0016214022a46040c100262109c1444c02090b00a058068481481404034202280210c0020260202a6e82063e203dc0806c04400a05829028214880403404218328141206c0909a04013200822c109126040c000f0101424900e010a44008a900502c034240a40a180848100d0108600101340031101140602908006208481a009902148810903080a2040415004c810a44084818405100140600a0577800656a012b300ee400362081b102121302002060005080106000282),
  (0x62b1322b868c8587301a0a1808080808080ff, 0x400984044865204242680041260409500a09a009900c424801a20424880078080a22480680201a0310501481401a0a180a408013010850404480080584291040098001e0202242189081615008489360300102540d1246c02418d04101444188280403400a098188481482408428501340210a0808900100b4003120068880a22480680310a021244148240a40a00d05031050602902004c04214101120020160622208522200188003c0062244003104240d004c8062240852204240c202881010518d022001882020a00a0500501ac6600d88206c408484c08c640463600000a10020c0005040040c),
  (0x62b13233862a8a87301a0a1808080808080ff, 0x4091020484102420050280280d64404000a10020c00081800282),
  (0x62b13233862b0987301a0a1808080808080ff, 0x204881024200502a1460564408000a10020c00081800282),
  (0x62b13233864a4a87301a0a1808080808080ff, 0x4091020484102420050280280cd6810000a10020c00081800282),
  (0x62b13233868a4987301a0a1808080808080ff, 0x20488102420812100281401406ef000cad011b1040d8810004180010300050400142),
  (0x62b13233868c4587301a0a1808080808080ff, 0x409102048400a050812100280c63408b1a02362081b102063600000a10020c0005040040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)


private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
  rcases hp with hp | h7
  swap; exact ok7 p h7
  rcases hp with hp | h6
  swap; exact ok6 p h6
  rcases hp with hp | h5
  swap; exact ok5 p h5
  rcases hp with hp | h4
  swap; exact ok4 p h4
  rcases hp with hp | h3
  swap; exact ok3 p h3
  rcases hp with hp | h2
  swap; exact ok2 p h2
  rcases hp with hp | h1
  swap; exact ok1 p h1
  exact ok0 p hp

set_option maxRecDepth 65536 in
private def certTree : SetTree := buildTreeAux 20 allReps

set_option maxRecDepth 65536 in
private theorem certTree_all : certTree.All Impossible :=
  buildTreeAux_all 20 allReps allReps_impossible

private def checkTuple (pA pD pY pZ : List Nat) : Bool :=
  certTree.mem (canonPack (pA ++ pD ++ pY ++ pZ)).2

private def isIsoEdgeMask (m : Nat) : Bool := (m &&& 6 == 6) || (m &&& 24 == 24)

private def checkYStep (kZ : Nat) (pA pD : List Nat) (r0 r1 r2 r3 r4 : Nat) (pY : List Nat) : Bool :=
  let y0 := countBit pY 0
  let y1 := countBit pY 1
  let y2 := countBit pY 2
  let y3 := countBit pY 3
  let y4 := countBit pY 4
  if !(y0 ≤ r0 && y1 ≤ r1 && y2 ≤ r2 && y3 ≤ r3 && y4 ≤ r4) then true
  else
    (genSubsets poolZ kZ (r0 - y0) (r1 - y1) (r2 - y2) (r3 - y3) (r4 - y4)).all fun pZ =>
      checkTuple pA pD pY pZ

private def checkK (kA : Nat) : Bool :=
  let kD := kA + 1
  let kY := 4 - kA
  let kZ := 4 - kA
  (chooseList poolA kA).all fun pA =>
    if !(!(pA.elem 97)) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !((decide (pD.countP isIsoEdgeMask = 1) && decide (countBit pD 0 = 2))) then true
        else
        let a0 := countBit pA 0 + countBit pD 0
        let a1 := countBit pA 1 + countBit pD 1
        let a2 := countBit pA 2 + countBit pD 2
        let a3 := countBit pA 3 + countBit pD 3
        let a4 := countBit pA 4 + countBit pD 4
        if !(a0 ≤ 3 && a1 ≤ 4 && a2 ≤ 4 && a3 ≤ 4 && a4 ≤ 4) then true
        else
          let r0 := 3 - a0
          let r1 := 4 - a1
          let r2 := 4 - a2
          let r3 := 4 - a3
          let r4 := 4 - a4
          (chooseList poolY kY).all fun pY => checkYStep kZ pA pD r0 r1 r2 r3 r4 pY

private def checkKMod (kA n rem : Nat) : Bool :=
  let kD := kA + 1
  let kY := 4 - kA
  let kZ := 4 - kA
  (chooseList poolA kA).all fun pA =>
    if !(!(pA.elem 97)) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !((decide (pD.countP isIsoEdgeMask = 1) && decide (countBit pD 0 = 2))) then true
        else
        let a0 := countBit pA 0 + countBit pD 0
        let a1 := countBit pA 1 + countBit pD 1
        let a2 := countBit pA 2 + countBit pD 2
        let a3 := countBit pA 3 + countBit pD 3
        let a4 := countBit pA 4 + countBit pD 4
        if !(a0 ≤ 3 && a1 ≤ 4 && a2 ≤ 4 && a3 ≤ 4 && a4 ≤ 4) then true
        else
          let r0 := 3 - a0
          let r1 := 4 - a1
          let r2 := 4 - a2
          let r3 := 4 - a3
          let r4 := 4 - a4
          (chooseList poolY kY).zipIdx.all fun x =>
            if x.2 % n == rem then checkYStep kZ pA pD r0 r1 r2 r3 r4 x.1 else true

private theorem all_of_mod {α : Type} (l : List α) (f : α → Bool) (n : Nat) (hn : 0 < n)
    (h : ∀ r < n, (l.zipIdx.all fun x => if x.2 % n == r then f x.1 else true) = true) :
    l.all f = true := by
  rw [List.all_eq_true]
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hmem : (l[i], i) ∈ l.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩
  have h1 := List.all_eq_true.mp (h (i % n) (Nat.mod_lt i hn)) (l[i], i) hmem
  simpa using h1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_0 : checkKMod 1 12 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_1 : checkKMod 1 12 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_2 : checkKMod 1 12 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_3 : checkKMod 1 12 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_4 : checkKMod 1 12 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_5 : checkKMod 1 12 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_6 : checkKMod 1 12 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_7 : checkKMod 1 12 7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_8 : checkKMod 1 12 8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_9 : checkKMod 1 12 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_10 : checkKMod 1 12 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_11 : checkKMod 1 12 11 = true := by decide +kernel

private theorem checkK_1 : checkK 1 = true := by
  unfold checkK
  dsimp only
  rw [List.all_eq_true]
  intro pA hpA
  split_ifs with hfA
  · rfl
  · rw [List.all_eq_true]
    intro pD hpD
    split_ifs with hfD hle
    · rfl
    · rfl
    · refine all_of_mod _ _ 12 (by omega) fun r hr => ?_
      have hk : checkKMod 1 12 r = true := by
        interval_cases r
        · exact checkK_1_0
        · exact checkK_1_1
        · exact checkK_1_2
        · exact checkK_1_3
        · exact checkK_1_4
        · exact checkK_1_5
        · exact checkK_1_6
        · exact checkK_1_7
        · exact checkK_1_8
        · exact checkK_1_9
        · exact checkK_1_10
        · exact checkK_1_11
      unfold checkKMod at hk
      dsimp only at hk
      have h1 := List.all_eq_true.mp hk pA hpA
      simp only [hfA] at h1
      have h2 := List.all_eq_true.mp h1 pD hpD
      simp only [hfD, hle] at h2
      exact h2

set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97)) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA + 1) (hfD : ((decide (pD.countP isIsoEdgeMask = 1) && decide (countBit pD 0 = 2))) = true)
    (hY : pY.Sublist poolY) (hlY : pY.length = 4 - kA)
    (hZ : pZ.Sublist poolZ) (hlZ : pZ.length = 4 - kA)
    (hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 3)
    (hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 4)
    (hd2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = 4)
    (hd3 : countBit pA 3 + countBit pD 3 + countBit pY 3 + countBit pZ 3 = 4)
    (hd4 : countBit pA 4 + countBit pD 4 + countBit pY 4 + countBit pZ 4 = 4) :
    Impossible (canonPack (pA ++ pD ++ pY ++ pZ)).2 := by
  unfold checkK at hok
  dsimp only at hok
  have h1 := List.all_eq_true.mp hok pA (mem_chooseList hA hlA)
  simp only [hfA, Bool.not_true, Bool.false_eq_true, ite_false] at h1
  have h2 := List.all_eq_true.mp h1 pD (mem_chooseList hD hlD)
  simp only [hfD, Bool.not_true, Bool.false_eq_true, ite_false] at h2
  have hle1 : (countBit pA 0 + countBit pD 0 ≤ 3 &&
               countBit pA 1 + countBit pD 1 ≤ 4 &&
               countBit pA 2 + countBit pD 2 ≤ 4 &&
               countBit pA 3 + countBit pD 3 ≤ 4 &&
               countBit pA 4 + countBit pD 4 ≤ 4) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle1, Bool.not_true, Bool.false_eq_true, ite_false] at h2
  have h3 := List.all_eq_true.mp h2 pY (mem_chooseList hY hlY)
  unfold checkYStep at h3
  dsimp only at h3
  have hle2 : (countBit pY 0 ≤ 3 - (countBit pA 0 + countBit pD 0) &&
               countBit pY 1 ≤ 4 - (countBit pA 1 + countBit pD 1) &&
               countBit pY 2 ≤ 4 - (countBit pA 2 + countBit pD 2) &&
               countBit pY 3 ≤ 4 - (countBit pA 3 + countBit pD 3) &&
               countBit pY 4 ≤ 4 - (countBit pA 4 + countBit pD 4)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle2, Bool.not_true, Bool.false_eq_true, ite_false] at h3
  have hz_mem : pZ ∈ genSubsets poolZ (4 - kA)
      (3 - (countBit pA 0 + countBit pD 0) - countBit pY 0)
      (4 - (countBit pA 1 + countBit pD 1) - countBit pY 1)
      (4 - (countBit pA 2 + countBit pD 2) - countBit pY 2)
      (4 - (countBit pA 3 + countBit pD 3) - countBit pY 3)
      (4 - (countBit pA 4 + countBit pD 4) - countBit pY 4) :=
    mem_genSubsets hZ hlZ (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 := List.all_eq_true.mp h3 pZ hz_mem
  unfold checkTuple at h4
  exact SetTree.mem_all certTree_all h4

private lemma base12_in_target (k : Nat) (hk : k < 16) (T : Finset (Finset (Fin 7))) :
    ∀ m ∈ base12, ofMask m ∈
      (insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 5}, {0, 6}, {1, 2}, {3, 4}} ∪ T)).image (fun r => r.map (symPerm k).toEmbedding) := by
  have hp_mem : ∀ x ∈ pMasks, ofMask x ∈ ({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))) := by decide +kernel
  have hp_inv : ∀ j : Fin 16, ∀ x ∈ pMasks,
      permMaskFast (symInvFun j.val) x ∈ pMasks ∧
      permMaskFast (symFun j.val) (permMaskFast (symInvFun j.val) x) = x := by decide +kernel
  have hsing : ∀ x ∈ ([1, 2, 4, 8, 16, 32, 64] : List Nat), ∃ a : Fin 7, ofMask x = {a} := by decide +kernel
  have huniv : ofMask 127 = (univ : Finset (Fin 7)) := by decide +kernel
  intro m hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_cons.mp h1 with rfl | h1'
    · refine mem_image.mpr ⟨univ, mem_insert_self _ _, ?_⟩
      ext x; simp [huniv]
    · obtain ⟨a, ha⟩ := hsing m h1'
      refine mem_image.mpr ⟨{(symPerm k).symm a}, ?_, ?_⟩
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(symPerm k).symm a, mem_univ _, rfl⟩)))
      · rw [ha]; simp
  · have hpi := hp_inv ⟨k, hk⟩ m h2
    refine mem_image.mpr ⟨ofMask (permMaskFast (symInvFun k) m), ?_, ?_⟩
    · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (hp_mem _ hpi.1)))
    · rw [← ofMask_permMask, ← permMaskFast_eq k hk, hpi.2]

private lemma base12_card_ne_three : ∀ m ∈ base12, (ofMask m).card ≠ 3 := by decide +kernel
private lemma base12_nodup : base12.Nodup := by decide +kernel
private lemma base12_lt : ∀ m ∈ base12, m < 128 := by decide +kernel
private lemma pools_card_three : ∀ m ∈ poolA ++ poolD ++ poolY ++ poolZ, (ofMask m).card = 3 ∧ m < 128 := by decide +kernel
private lemma pools_nodup : (poolA ++ poolD ++ poolY ++ poolZ).Nodup := by decide +kernel

private theorem solve_case
    {A D Y Z : Finset (Finset (Fin 7))}
    (hA : A ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7)))
    (hD : D ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3)
    (hY : Y ⊆ (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 5 p)
    (hZ : Z ⊆ (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 6 p)
    (hAD : D.card = A.card + 1)
    (hYcard : Y.card = 4 - A.card)
    (hZcard : Z.card = 4 - A.card)
    (hTcard : (A ∪ D ∪ Y ∪ Z).card = 9)
    (hdeg : ∀ a : Fin 7, (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => a ∈ p)).card +
      ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card = 5)
    (hsubP : ∀ t ∈ A ∪ D ∪ Y ∪ Z, (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)
    (hex : ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 5}, {0, 6}, {1, 2}, {3, 4}} ∪ (A ∪ D ∪ Y ∪ Z)), ∃ i, L i = r))
    (hkA : checkK A.card = true)
    (hfilt : (!((filterPool poolA A).elem 97)) = true)
    (hfiltD : ((decide ((filterPool poolD D).countP isIsoEdgeMask = 1) && decide (countBit (filterPool poolD D) 0 = 2))) = true) : False := by
  have hA_pool : A ⊆ (poolA.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7))) = (poolA.map ofMask).toFinset := by decide +kernel
    rwa [← hEq]
  have hY_pool : Y ⊆ (poolY.map ofMask).toFinset := by
    have hEq : ((({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 5 p) = (poolY.map ofMask).toFinset := by decide +kernel
    rwa [← hEq]
  have hZ_pool : Z ⊆ (poolZ.map ofMask).toFinset := by
    have hEq : ((({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 2).image fun p => insert 6 p) = (poolZ.map ofMask).toFinset := by decide +kernel
    rwa [← hEq]
  have hD_pool : D ⊆ (poolD.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3).filter
        (fun t => (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) =
        (poolD.map ofMask).toFinset := by decide +kernel
    rw [← hEq]
    intro t ht
    refine mem_filter.mpr ⟨hD ht, hsubP t ?_⟩
    simp [ht]
  let pA := filterPool poolA A
  let pD := filterPool poolD D
  let pY := filterPool poolY Y
  let pZ := filterPool poolZ Z
  have hndA : poolA.Nodup := by decide +kernel
  have hndD : poolD.Nodup := by decide +kernel
  have hndY : poolY.Nodup := by decide +kernel
  have hndZ : poolZ.Nodup := by decide +kernel
  have hltA : ∀ m ∈ poolA, m < 128 := by decide +kernel
  have hltD : ∀ m ∈ poolD, m < 128 := by decide +kernel
  have hltY : ∀ m ∈ poolY, m < 128 := by decide +kernel
  have hltZ : ∀ m ∈ poolZ, m < 128 := by decide +kernel
  have hlA : pA.length = A.card := filterPool_length hndA hltA hA_pool
  have hlD : pD.length = D.card := filterPool_length hndD hltD hD_pool
  have hlY : pY.length = Y.card := filterPool_length hndY hltY hY_pool
  have hlZ : pZ.length = Z.card := filterPool_length hndZ hltZ hZ_pool
  have hdisj_AD : Disjoint A D := Finset.disjoint_left.mpr fun t htA htD => by
    have h5A : ∀ s ∈ (poolA.map ofMask).toFinset, (5 : Fin 7) ∈ s := by decide +kernel
    have h5D : ∀ s ∈ (poolD.map ofMask).toFinset, (5 : Fin 7) ∉ s := by decide +kernel
    exact h5D t (hD_pool htD) (h5A t (hA_pool htA))
  have hdisj_AY : Disjoint A Y := Finset.disjoint_left.mpr fun t htA htY => by
    have h6A : ∀ s ∈ (poolA.map ofMask).toFinset, (6 : Fin 7) ∈ s := by decide +kernel
    have h6Y : ∀ s ∈ (poolY.map ofMask).toFinset, (6 : Fin 7) ∉ s := by decide +kernel
    exact h6Y t (hY_pool htY) (h6A t (hA_pool htA))
  have hdisj_AZ : Disjoint A Z := Finset.disjoint_left.mpr fun t htA htZ => by
    have h5A : ∀ s ∈ (poolA.map ofMask).toFinset, (5 : Fin 7) ∈ s := by decide +kernel
    have h5Z : ∀ s ∈ (poolZ.map ofMask).toFinset, (5 : Fin 7) ∉ s := by decide +kernel
    exact h5Z t (hZ_pool htZ) (h5A t (hA_pool htA))
  have hdisj_DY : Disjoint D Y := Finset.disjoint_left.mpr fun t htD htY => by
    have h5D : ∀ s ∈ (poolD.map ofMask).toFinset, (5 : Fin 7) ∉ s := by decide +kernel
    have h5Y : ∀ s ∈ (poolY.map ofMask).toFinset, (5 : Fin 7) ∈ s := by decide +kernel
    exact h5D t (hD_pool htD) (h5Y t (hY_pool htY))
  have hdisj_DZ : Disjoint D Z := Finset.disjoint_left.mpr fun t htD htZ => by
    have h6D : ∀ s ∈ (poolD.map ofMask).toFinset, (6 : Fin 7) ∉ s := by decide +kernel
    have h6Z : ∀ s ∈ (poolZ.map ofMask).toFinset, (6 : Fin 7) ∈ s := by decide +kernel
    exact h6D t (hD_pool htD) (h6Z t (hZ_pool htZ))
  have hdisj_YZ : Disjoint Y Z := Finset.disjoint_left.mpr fun t htY htZ => by
    have h5Y : ∀ s ∈ (poolY.map ofMask).toFinset, (5 : Fin 7) ∈ s := by decide +kernel
    have h5Z : ∀ s ∈ (poolZ.map ofMask).toFinset, (5 : Fin 7) ∉ s := by decide +kernel
    exact h5Z t (hZ_pool htZ) (h5Y t (hY_pool htY))
  have hdeg_split (a : Fin 7) :
      countBit pA a.val + countBit pD a.val + countBit pY a.val + countBit pZ a.val =
        ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card := by
    rw [filterPool_countBit hndA hltA hA_pool a, filterPool_countBit hndD hltD hD_pool a,
        filterPool_countBit hndY hltY hY_pool a, filterPool_countBit hndZ hltZ hZ_pool a]
    have h1 : Disjoint (A ∪ D) Y := Finset.disjoint_union_left.mpr ⟨hdisj_AY, hdisj_DY⟩
    have h2 : Disjoint (A ∪ D ∪ Y) Z := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_AZ, hdisj_DZ⟩, hdisj_YZ⟩
    rw [filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) h2),
        filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) h1),
        filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj_AD)]
  have hPdeg0 : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => (0 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg1 : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => (1 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg2 : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => (2 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg3 : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => (3 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg4 : (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => (4 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 3 := by
    have h1 := hdeg 0; rw [hPdeg0] at h1
    have h2 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (0 : Fin 7) ∈ t)).card := hdeg_split 0
    omega
  have hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 4 := by
    have h1 := hdeg 1; rw [hPdeg1] at h1
    have h2 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (1 : Fin 7) ∈ t)).card := hdeg_split 1
    omega
  have hd2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = 4 := by
    have h1 := hdeg 2; rw [hPdeg2] at h1
    have h2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (2 : Fin 7) ∈ t)).card := hdeg_split 2
    omega
  have hd3 : countBit pA 3 + countBit pD 3 + countBit pY 3 + countBit pZ 3 = 4 := by
    have h1 := hdeg 3; rw [hPdeg3] at h1
    have h2 : countBit pA 3 + countBit pD 3 + countBit pY 3 + countBit pZ 3 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (3 : Fin 7) ∈ t)).card := hdeg_split 3
    omega
  have hd4 : countBit pA 4 + countBit pD 4 + countBit pY 4 + countBit pZ 4 = 4 := by
    have h1 := hdeg 4; rw [hPdeg4] at h1
    have h2 : countBit pA 4 + countBit pD 4 + countBit pY 4 + countBit pZ 4 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (4 : Fin 7) ∈ t)).card := hdeg_split 4
    omega
  have hlD' : pD.length = A.card + 1 := by omega
  have hlY' : pY.length = 4 - A.card := by omega
  have hlZ' : pZ.length = 4 - A.card := by omega
  have himp := checkK_sound hkA (filterPool_sublist poolA A) hlA hfilt
    (filterPool_sublist poolD D) hlD' hfiltD (filterPool_sublist poolY Y) hlY'
    (filterPool_sublist poolZ Z) hlZ' hd0 hd1 hd2 hd3 hd4
  obtain ⟨k, hk, _, hpack⟩ := canonPack_spec (pA ++ pD ++ pY ++ pZ)
  rw [hpack] at himp
  let ts := pA ++ pD ++ pY ++ pZ
  have hts_sub : ts.Sublist (poolA ++ poolD ++ poolY ++ poolZ) :=
    ((filterPool_sublist poolA A).append (filterPool_sublist poolD D)).append
      (filterPool_sublist poolY Y) |>.append (filterPool_sublist poolZ Z)
  have hts_nd : ts.Nodup := pools_nodup.sublist hts_sub
  have hts_len : ts.length = 9 := by
    have hTsum : (A ∪ D ∪ Y ∪ Z).card = A.card + D.card + Y.card + Z.card := by
      have h1 : Disjoint (A ∪ D) Y := Finset.disjoint_union_left.mpr ⟨hdisj_AY, hdisj_DY⟩
      have h2 : Disjoint (A ∪ D ∪ Y) Z := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_AZ, hdisj_DZ⟩, hdisj_YZ⟩
      rw [card_union_of_disjoint h2, card_union_of_disjoint h1, card_union_of_disjoint hdisj_AD]
    simp only [ts, List.length_append]
    omega
  let ms := base12 ++ permMasks k ts
  have hms_len : ms.length = 21 := by
    simp only [ms, List.length_append, permMasks, length_sortNat, List.length_map, hts_len]
    have hb12 : base12.length = 12 := by decide
    omega
  have hms_lt : ∀ m ∈ ms, m < 128 := by
    intro m hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact base12_lt m h1
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp (mem_sortNat.mp h2)
      rw [permMaskFast_eq k hk x]
      exact permMask_lt (symPerm k) x
  have hts_mem_T : ∀ x ∈ ts, ofMask x ∈ A ∪ D ∪ Y ∪ Z := by
    intro x hx
    simp only [ts, List.mem_append] at hx
    rcases hx with ((h1 | h2) | h3) | h4
    · have : ofMask x ∈ A := by rw [← filterPool_toFinset A hA_pool]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, h1, rfl⟩)
      simp [this]
    · have : ofMask x ∈ D := by rw [← filterPool_toFinset D hD_pool]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, h2, rfl⟩)
      simp [this]
    · have : ofMask x ∈ Y := by rw [← filterPool_toFinset Y hY_pool]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, h3, rfl⟩)
      simp [this]
    · have : ofMask x ∈ Z := by rw [← filterPool_toFinset Z hZ_pool]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, h4, rfl⟩)
      simp [this]
  have hms_nd : ms.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨base12_nodup, nodup_sortNat ?_, ?_⟩
    · apply List.Nodup.map_on _ hts_nd
      intro x hx y hy heq
      rw [permMaskFast_eq k hk x, permMaskFast_eq k hk y] at heq
      have h1 := ofMask_permMask (symPerm k) x
      have h2 := ofMask_permMask (symPerm k) y
      rw [heq] at h1
      have h3 : ofMask x = ofMask y := Finset.map_injective (symPerm k).toEmbedding (h1.symm.trans h2)
      exact ofMask_lt_inj (pools_card_three x (hts_sub.subset hx)).2 (pools_card_three y (hts_sub.subset hy)).2 h3
    · intro a ha b hb heq
      subst heq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_sortNat.mp hb)
      rw [permMaskFast_eq k hk x] at ha
      have hc : (ofMask (permMask (symPerm k) x)).card = 3 := by
        rw [ofMask_permMask, card_map]
        exact (pools_card_three x (hts_sub.subset hx)).1
      exact base12_card_ne_three _ ha hc
  obtain ⟨G, L, tri, apart, hall, hcov⟩ := hex
  apply transport_impossible tri apart hall hcov (symPerm k) (p := pack21 ms)
  · intro i
    rw [rows_pack21 hms_len hms_lt i]
    have hmem_ms := List.getElem_mem (l := ms) (n := i.val) (by omega)
    rcases List.mem_append.mp hmem_ms with h1 | h2
    · exact base12_in_target k hk (A ∪ D ∪ Y ∪ Z) _ h1
    · obtain ⟨x, hx, heq⟩ := List.mem_map.mp (mem_sortNat.mp h2)
      rw [← heq, permMaskFast_eq k hk x, ofMask_permMask]
      refine mem_image.mpr ⟨ofMask x, ?_, rfl⟩
      exact mem_insert_of_mem (mem_union_right _ (hts_mem_T x hx))
  · intro i j hij
    rw [rows_pack21 hms_len hms_lt i, rows_pack21 hms_len hms_lt j] at hij
    have heq := ofMask_lt_inj (hms_lt _ (List.getElem_mem _)) (hms_lt _ (List.getElem_mem _)) hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hms_nd).mp heq)
  · exact himp


private lemma elem_filterPool_A {A : Finset (Finset (Fin 7))} (m : Nat) (hm : m ∈ poolA) :
    (filterPool poolA A).elem m = true ↔ ofMask m ∈ A := by
  constructor
  · intro h
    have hmem := List.mem_of_elem_eq_true h
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  · intro h
    exact List.elem_eq_true_of_mem (List.mem_filter.mpr ⟨hm, decide_eq_true h⟩)


private lemma countP_isoEdge (D : Finset (Finset (Fin 7))) (hsub : D ⊆ (poolD.map ofMask).toFinset) :
    (filterPool poolD D).countP isIsoEdgeMask =
      (D.filter (fun t => ({1,2} : Finset (Fin 7)) ⊆ t ∨ ({3,4} : Finset (Fin 7)) ⊆ t)).card := by
  have hnd : poolD.Nodup := by decide +kernel
  have hlt : ∀ m ∈ poolD, m < 128 := by decide +kernel
  have heq_pred : ∀ m ∈ poolD, isIsoEdgeMask m = decide (({1,2} : Finset (Fin 7)) ⊆ ofMask m ∨ ({3,4} : Finset (Fin 7)) ⊆ ofMask m) := by decide +kernel
  have hmap_nd : ((filterPool poolD D).map ofMask).Nodup := by
    apply List.Nodup.map_on _ (filterPool_nodup hnd D)
    intro x hx y hy heq
    exact ofMask_lt_inj (hlt x (List.mem_of_mem_filter hx)) (hlt y (List.mem_of_mem_filter hy)) heq
  have hfilt_nd : (((filterPool poolD D).filter isIsoEdgeMask).map ofMask).Nodup :=
    hmap_nd.sublist (List.Sublist.map _ List.filter_sublist)
  have hset : (((filterPool poolD D).filter isIsoEdgeMask).map ofMask).toFinset =
      D.filter (fun t => ({1,2} : Finset (Fin 7)) ⊆ t ∨ ({3,4} : Finset (Fin 7)) ⊆ t) := by
    ext t
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, filterPool, decide_eq_true_eq, mem_filter]
    constructor
    · rintro ⟨m, ⟨⟨hmP, hmD⟩, hiso⟩, rfl⟩
      rw [heq_pred m hmP, decide_eq_true_eq] at hiso
      exact ⟨hmD, hiso⟩
    · rintro ⟨htD, hiso⟩
      obtain ⟨m, hmP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hsub htD))
      refine ⟨m, ⟨⟨hmP, htD⟩, ?_⟩, rfl⟩
      rw [heq_pred m hmP, decide_eq_true_eq]; exact hiso
  rw [← hset, List.toFinset_card_of_nodup hfilt_nd, List.length_map, List.countP_eq_length_filter]

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex hA1 hD1 hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => hbr.1 (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hfilt : (!((filterPool poolA A).elem 97)) = true := by rw [hf0]; rfl
  have hD_pool : D ⊆ (poolD.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3).filter (fun t => (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) = (poolD.map ofMask).toFinset := by decide +kernel
    rw [← hEq]; intro t ht; exact mem_filter.mpr ⟨hD ht, hsubP t (by simp [ht])⟩
  have hc0 := filterPool_countBit (by decide +kernel) (by decide +kernel) hD_pool 0
  have hfiltD : (decide ((filterPool poolD D).countP isIsoEdgeMask = 1) && decide (countBit (filterPool poolD D) 0 = 2)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by rw [countP_isoEdge D hD_pool]; exact hD1, ?_⟩
    change countBit (filterPool poolD D) (0 : Fin 7).val = 2; rw [hc0]; exact hbr.2
  exact solve_case hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex (by rw [hA1]; exact checkK_1) hfilt hfiltD

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 :=
  R38Unit21Proof.solve_all
