import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
  (0x62c3161b85870d16301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c31a1b45870d19301a0a1808080808080ff, 0x80302004180010300050400142),
  (0x62c31a1b85870c96301a0a1808080808080ff, 0x80302002060020c00050400142),
  (0x62c31a1b85870d15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c31a2b25870d19301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c31a2b84c70d19301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c31a2b85270d16301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c31a2b85470c96301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c31a2b85470d15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c31a2b85868c96301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c31a2b85870d13301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3261b45870d16301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c3261b86870b0e301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c3262b25870d16301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3262b45470d16301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3262b46470d0e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3262b84c70d16301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3262b86470b0e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3262b86868b0e301a0a1808080808080ff, 0x8030200418000a080081800142),
  (0x62c3263315870d16301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3263325870c96301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3263325870d15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3263344c70d19301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3263345270d16301a0a1808080808080ff, 0x8030200418000a080081800142),
  (0x62c3263345470c96301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3263345470d15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3263345868c96301a0a1808080808080ff, 0x8030200418000a080081800142),
  (0x62c3263345870d13301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3263346270d0e301a0a1808080808080ff, 0x80302002060020c00050400142),
  (0x62c3263346470c8e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3263346470d0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3263384a70d16301a0a1808080808080ff, 0x8030200206000a080106000142),
  (0x62c3263384c70c96301a0a1808080808080ff, 0x80302001410010300106000142),
  (0x62c3263384c70d15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3263385470b15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3263385868b15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3263385870b13301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3263386270b0e301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3263386470a8e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3263386470b0d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3263386864b0e301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3263386868a8e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3263386868b0d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c326338687098e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3263386870b0b301a0a1808080808080ff, 0x8030200418000a08002840040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x62c3263386870d07301a0a1808080808080ff, 0x80302000a10020c00081800282),
  (0x62c32a1b45870c96301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a1b45870d15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a1b85870b15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a1b86870a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a1b86870b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b15870d16301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a2b25870c96301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a2b25870d15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b44c70d19301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a2b45270d16301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a2b45470c96301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a2b45470d15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b45868c96301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c32a2b45870d13301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b46270d0e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a2b46470c8e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a2b46470d0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b84a70d16301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c32a2b84c70c96301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c32a2b84c70d15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b85470b15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b85868b15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b85870b13301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b86270b0e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a2b86470a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b86470b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b86864b0e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c32a2b86868a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b86868b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b8687098e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b86870b0b301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a2b86870d07301a0a1808080808080ff, 0x80302000a1000a080081800830),
  (0x62c32a3315870c96301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a3315870d15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3325870c95301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3344a70d19301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a3345270c96301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a3345270d15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3345470c95301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3345868c95301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a3345870c93301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3346270c8e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a3346270d0d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3346470c8d301a0a1808080808080ff, 0x8030200418000a08002840040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x62c32a3384a70c96301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c32a3384a70d15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3384c70c95301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3385270b15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3385864b15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a3385870a93301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3386270a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a3386270b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a3386470a8d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3386864a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a3386864b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a3386868a8d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a338687098d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3386870a8b301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a3386870c87301a0a1808080808080ff, 0x80302000a1000a080081800830),
  (0x62c32a4b25870b15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a4b44a70d16301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a4b44c70c96301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a4b44c70d15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a4b45470b15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a4b45868b15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a4b45870b13301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a4b46270b0e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c32a4b46470a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a4b46470b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a4b84c70b15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c32a4b86858a8e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c32a4b86870b07301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3321b15870d16301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3321b25870c96301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3321b25870d15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3321b44c70d19301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3321b45270d16301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3321b45470c96301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3321b45470d15301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3321b45868c96301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3321b45870d13301a0a1808080808080ff, 0x80302000a10020c00081800282),
  (0x62c3321b46270d0e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3321b46470c8e301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3321b46470d0d301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3321b84a70d16301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3321b84c70c96301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3321b84c70d15301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3321b85470b15301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c3321b85868b15301a0a1808080808080ff, 0x80302000a1000a08010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x62c3321b85870b13301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3321b86270b0e301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3321b86470a8e301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3321b86470b0d301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3321b86864b0e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3321b86868a8e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3321b86868b0d301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3321b8687098e301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3321b86870b0b301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c3321b86870d07301a0a1808080808080ff, 0x80302000a1000a080081800830),
  (0x62c3322b15470d16301a0a1808080808080ff, 0x80302004180010300050400142),
  (0x62c3322b25270d16301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3322b25470c96301a0a1808080808080ff, 0x80302000a10020c00081800282),
  (0x62c3322b25470d15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3322b25868c96301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3322b25870d13301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3322b45468c96301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3322b45470d13301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3322b46468c8e301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3322b46470d0b301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3322b84670d16301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3322b84c68c96301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3322b84c70d13301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3322b85468b15301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3322b85470b13301a0a1808080808080ff, 0x80302002060005080106000282),
  (0x62c3322b85868b13301a0a1808080808080ff, 0x8030200418000a080081800142),
  (0x62c3322b86268b0e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3322b86464b0e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3322b86468a8e301a0a1808080808080ff, 0x80302002060005080106000282),
  (0x62c3322b86468b0d301a0a1808080808080ff, 0x80302004180010300050400142),
  (0x62c3322b8647098e301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3322b86470b0b301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3322b86470d07301a0a1808080808080ff, 0x8030200418000a080081800142),
  (0x62c3322b8686898e301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c3322b86868b0b301a0a1808080808080ff, 0x80302004180010300050400142),
  (0x62c3323315270d16301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3323315470c96301a0a1808080808080ff, 0x80302002060005080106000282),
  (0x62c3323315470d15301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3323315868c96301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c3323315870d13301a0a1808080808080ff, 0x80302002060020c00050400142),
  (0x62c3323325270c96301a0a1808080808080ff, 0x80302000a1000a080081800830),
  (0x62c3323325270d15301a0a1808080808080ff, 0x80302004180010300050400142),
  (0x62c3323325470c95301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3323325868c95301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3323325870c93301a0a1808080808080ff, 0x8030200418000a08002840040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x62c3323345268c96301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3323345270d13301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3323345468c95301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c3323345470c93301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3323345868c93301a0a1808080808080ff, 0x80302000a10020c00081800282),
  (0x62c3323346268c8e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3323346270d0b301a0a1808080808080ff, 0x80302004180010300050400142),
  (0x62c3323346468c8d301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c3323346470c8b301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3323384670c96301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3323384670d15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3323384a68c96301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3323384a70d13301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3323384c68c95301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3323384c70c93301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3323385268b15301a0a1808080808080ff, 0x80302004180010300050400142),
  (0x62c3323385270b13301a0a1808080808080ff, 0x80302004180005080081800282),
  (0x62c3323385464b15301a0a1808080808080ff, 0x80302004180005080081800282),
  (0x62c3323385470a93301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3323385864b13301a0a1808080808080ff, 0x80302004180005080081800282),
  (0x62c3323385868a93301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3323386264b0e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3323386268a8e301a0a1808080808080ff, 0x8030200418000a080081800142),
  (0x62c3323386268b0d301a0a1808080808080ff, 0x80302002060005080106000282),
  (0x62c332338627098e301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3323386270b0b301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3323386270d07301a0a1808080808080ff, 0x80302000a1000a080081800830),
  (0x62c3323386464a8e301a0a1808080808080ff, 0x8030200418000a080081800142),
  (0x62c3323386464b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3323386468a8d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c332338647098d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3323386470a8b301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3323386470c87301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c332338686498e301a0a1808080808080ff, 0x8030200418000a080081800142),
  (0x62c3323386864b0b301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c332338686898d301a0a1808080808080ff, 0x80302004180010300050400142),
  (0x62c3323386868a8b301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3323386868c87301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c332338687098b301a0a1808080808080ff, 0x80302004180010300050400142),
  (0x62c3324b25470b15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3324b25868b15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3324b25870b13301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3324b45468b15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3324b45470b13301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3324b45868b13301a0a1808080808080ff, 0x8030200418000a08002840040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x62c3324b46268b0e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3324b46464b0e301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3324b46468a8e301a0a1808080808080ff, 0x80302004180005080081800282),
  (0x62c3324b46468b0d301a0a1808080808080ff, 0x80302000a10020c00081800282),
  (0x62c3324b4647098e301a0a1808080808080ff, 0x80302000a10020c00081800282),
  (0x62c3324b46470b0b301a0a1808080808080ff, 0x80302004180005080081800282),
  (0x62c3324b46470d07301a0a1808080808080ff, 0x80302004180005080081800282),
  (0x62c3324b84c68b15301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3324b84c70b13301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3324b86458a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3324b86470b07301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3324b8685898e301a0a1808080808080ff, 0x8030200418000a080081800142),
  (0x62c3324b86868b07301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3325315470b15301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3325315868b15301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3325315870b13301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3325325270b15301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3325325864b15301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3325325870a93301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3325345268b15301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3325345270b13301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3325345464b15301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3325345470a93301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3325345864b13301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3325345868a93301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3325346464a8e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3325346468a8d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c332534647098d301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3325346470c87301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3325384670b15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3325384a68b15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3325384a70b13301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3325384c64b15301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3325384c70a93301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3325385858a93301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3325386258a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3325386270b07301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3325386458a8d301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3325386470a87301a0a1808080808080ff, 0x80302001410005080081800830),
  (0x62c332538685498e301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c332538685898d301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3325386858a8b301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3325386864b07301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3325386868a87301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3325386870987301a0a1808080808080ff, 0x8030200141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x62c3464b25870b0e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3464b45868b0e301a0a1808080808080ff, 0x80302000a10010300050400830),
  (0x62c3464b84c70b0e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3465315870b0e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3465325870a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3465325870b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3465345270b0e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3465345470a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3465345470b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3465345864b0e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3465345868a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3465345868b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c346534587098e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3465345870b0b301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3465345870d07301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3465384a70b0e301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3465384c70a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3465384c70b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3465385858a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3465385870b07301a0a1808080808080ff, 0x80302000a1000a080081800830),
  (0x62c346538685870d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3465386870707301a0a1808080808080ff, 0x80302000a1000a080081800830),
  (0x62c3466315868b0e301a0a1808080808080ff, 0x80302000a10010300050400830),
  (0x62c3466325470a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3466325470b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3466325864b0e301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3466325868a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3466325868b0d301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c346632587098e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3466325870b0b301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3466325870d07301a0a1808080808080ff, 0x80302002060020c00050400142),
  (0x62c3466345268b0e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3466345464b0e301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3466345468a8e301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3466345468b0d301a0a1808080808080ff, 0x80302001410005080081800830),
  (0x62c346634547098e301a0a1808080808080ff, 0x80302002060005080106000282),
  (0x62c3466345470b0b301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3466345470d07301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c346634586898e301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3466345868b0b301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3466384670b0e301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3466384a68b0e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3466384c64b0e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3466384c68a8e301a0a1808080808080ff, 0x8030200418000a080081800142),
  (0x62c3466384c68b0d301a0a1808080808080ff, 0x80302004180010300050400142)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x62c3466384c7098e301a0a1808080808080ff, 0x80302002060005080106000282),
  (0x62c3466384c70b0b301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3466384c70d07301a0a1808080808080ff, 0x80302000a1000a080081800830),
  (0x62c3466385458a8e301a0a1808080808080ff, 0x80302002060005080106000282),
  (0x62c3466385470b07301a0a1808080808080ff, 0x80302002060005080050400830),
  (0x62c346638585898e301a0a1808080808080ff, 0x80302002060005080106000282),
  (0x62c3466385868b07301a0a1808080808080ff, 0x8030200418000a080081800142),
  (0x62c346638645870d301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c3466386470707301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c346638685870b301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3466386868707301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c34a5325870a8d301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c34a5345864a8e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c34a5345868a8d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c34a534587098d301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c34a5345870c87301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c34a5384a70a8e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c34a5384c70a8d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c34a5385858a8d301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c34a5385870a87301a0a1808080808080ff, 0x80302001410005080081800830),
  (0x62c34a6325864a8e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c34a6325864b0d301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c34a6325868a8d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c34a632587098d301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c34a6325870a8b301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c34a6325870c87301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c34a6345464a8e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c34a6345468a8d301a0a1808080808080ff, 0x80302002060020c00050400142),
  (0x62c34a634547098d301a0a1808080808080ff, 0x80302001410020c00081800142),
  (0x62c34a6345470c87301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c34a634586498e301a0a1808080808080ff, 0x80302000a10010300106000282),
  (0x62c34a6345864b0b301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c34a634586898d301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c34a6345868a8b301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c34a6345868c87301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c34a634587098b301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c34a6384670a8e301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c34a6384670b0d301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c34a6384a64b0e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c34a6384a68a8e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c34a6384a68b0d301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c34a6384a7098e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c34a6384a70b0b301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c34a6384a70d07301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c34a6384c64a8e301a0a1808080808080ff, 0x80302000a1000a08010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x62c34a6384c64b0d301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c34a6384c68a8d301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c34a6384c7098d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c34a6384c70a8b301a0a1808080808080ff, 0x8030200206000a080028400830),
  (0x62c34a6384c70c87301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c34a6385258a8e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c34a6385270b07301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c34a6385458a8d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c34a6385470a87301a0a1808080808080ff, 0x80302002060005080106000282),
  (0x62c34a638585498e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c34a638585898d301a0a1808080808080ff, 0x80302004180010300050400142),
  (0x62c34a6385858a8b301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c34a6385864b07301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c34a6385868a87301a0a1808080808080ff, 0x8030200418000a080081800142),
  (0x62c34a6385870987301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c34a638625870d301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c34a6386270707301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c34a638645470d301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c34a6386470687301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c34a638684c70d301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c34a638685470b301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c34a638685868b301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c34a6386864707301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c34a6386868687301a0a1808080808080ff, 0x80302001410005080081800830),
  (0x62c34a6386870587301a0a1808080808080ff, 0x80302001410005080081800830),
  (0x62c352634586898b301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3526384664b0e301a0a1808080808080ff, 0x80302000a10010300050400830),
  (0x62c3526384668a8e301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c352638467098e301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3526384670d07301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3526384a6898e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3526384c6498e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3526384c6898d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3526384c68c87301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3526384c7098b301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c352638525898e301a0a1808080808080ff, 0x8030200418000508005040040c),
  (0x62c3526385268b07301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c352638545498e301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c352638545898d301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3526385458a8b301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3526385464b07301a0a1808080808080ff, 0x80302004180010300028400282),
  (0x62c3526385468a87301a0a1808080808080ff, 0x80302001410005080081800830),
  (0x62c3526385470987301a0a1808080808080ff, 0x80302001410005080081800830),
  (0x62c352638585898b301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c3526385868987301a0a1808080808080ff, 0x80302001410005080081800830)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x62c3621b84a70b0e301a0a1808080808080ff, 0x80302000a10010300050400830),
  (0x62c3621b84c70a8e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3621b85858a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3621b85870b07301a0a1808080808080ff, 0x8030200206000a080106000142),
  (0x62c3622b84a68b0e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3622b84c64b0e301a0a1808080808080ff, 0x80302000a1000a08010600040c),
  (0x62c3622b84c68a8e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3622b84c7098e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3622b84c70d07301a0a1808080808080ff, 0x80302000a10010300050400830),
  (0x62c3622b85458a8e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3622b85470b07301a0a1808080808080ff, 0x80302000a1000a080081800830),
  (0x62c3622b8585898e301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3622b85868b07301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3623384c64a8e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3623384c68a8d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3623384c7098d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3623384c70c87301a0a1808080808080ff, 0x80302001410020c00081800142),
  (0x62c3623385258a8e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3623385270b07301a0a1808080808080ff, 0x80302002060020c00028400282),
  (0x62c3623385458a8d301a0a1808080808080ff, 0x80302000a10020c00081800282),
  (0x62c3623385470a87301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c362338585498e301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c362338585898d301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3623385858a8b301a0a1808080808080ff, 0x8030200418000a08002840040c),
  (0x62c3623385864b07301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3623385868a87301a0a1808080808080ff, 0x80302004180010300050400142),
  (0x62c3623385870987301a0a1808080808080ff, 0x8030200141000508010600040c),
  (0x62c3624b86858707301a0a1808080808080ff, 0x80302000a10020c0005040040c),
  (0x62c3625385858a87301a0a1808080808080ff, 0x80302001410005080081800830),
  (0x62c3625386854707301a0a1808080808080ff, 0x80302001410005080081800830),
  (0x62c3625386858687301a0a1808080808080ff, 0x80302001410005080081800830),
  (0x62c3626385858987301a0a1808080808080ff, 0x80302001410020c0002840040c),
  (0x62c362638684c707301a0a1808080808080ff, 0x80302002060005080106000282)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)


private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst ++ b8.map Prod.fst ++ b9.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
  rcases hp with hp | h9
  swap; exact ok9 p h9
  rcases hp with hp | h8
  swap; exact ok8 p h8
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
    if !((pA.elem 97 && !((pA.elem 98 && pA.elem 100) || (pA.elem 104 && pA.elem 112)))) then true
    else
      (chooseList poolD kD).all fun pD =>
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
    if !((pA.elem 97 && !((pA.elem 98 && pA.elem 100) || (pA.elem 104 && pA.elem 112)))) then true
    else
      (chooseList poolD kD).all fun pD =>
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
private theorem checkK_2_0 : checkKMod 2 16 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_1 : checkKMod 2 16 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_2 : checkKMod 2 16 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_3 : checkKMod 2 16 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_4 : checkKMod 2 16 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_5 : checkKMod 2 16 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_6 : checkKMod 2 16 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_7 : checkKMod 2 16 7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_8 : checkKMod 2 16 8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_9 : checkKMod 2 16 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_10 : checkKMod 2 16 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_11 : checkKMod 2 16 11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_12 : checkKMod 2 16 12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_13 : checkKMod 2 16 13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_14 : checkKMod 2 16 14 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_15 : checkKMod 2 16 15 = true := by decide +kernel

private theorem checkK_2 : checkK 2 = true := by
  unfold checkK
  dsimp only
  rw [List.all_eq_true]
  intro pA hpA
  split_ifs with hfA
  · rfl
  · rw [List.all_eq_true]
    intro pD hpD
    split_ifs with hle
    · rfl
    · refine all_of_mod _ _ 16 (by omega) fun r hr => ?_
      have hk : checkKMod 2 16 r = true := by
        interval_cases r
        · exact checkK_2_0
        · exact checkK_2_1
        · exact checkK_2_2
        · exact checkK_2_3
        · exact checkK_2_4
        · exact checkK_2_5
        · exact checkK_2_6
        · exact checkK_2_7
        · exact checkK_2_8
        · exact checkK_2_9
        · exact checkK_2_10
        · exact checkK_2_11
        · exact checkK_2_12
        · exact checkK_2_13
        · exact checkK_2_14
        · exact checkK_2_15
      unfold checkKMod at hk
      dsimp only at hk
      have h1 := List.all_eq_true.mp hk pA hpA
      simp only [hfA] at h1
      have h2 := List.all_eq_true.mp h1 pD hpD
      simp only [hle] at h2
      exact h2

set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : ((pA.elem 97 && !((pA.elem 98 && pA.elem 100) || (pA.elem 104 && pA.elem 112)))) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA + 1) (_hfD : (true) = true)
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
    (hfilt : (((filterPool poolA A).elem 97 && !(((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112)))) = true)
    (hfiltD : (true) = true) : False := by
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex hA2 hnp h0in
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h100 : ofMask 100 = ({2,5,6} : Finset (Fin 7)) := by decide +kernel
  have h104 : ofMask 104 = ({3,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = true := (elem_filterPool_A 97 (by decide)).mpr (h97.symm ▸ h0in)
  have hfp : (((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hnp (Or.inl ⟨h98 ▸ (elem_filterPool_A 98 (by decide)).mp ha, h100 ▸ (elem_filterPool_A 100 (by decide)).mp hb⟩)
      · exact hnp (Or.inr ⟨h104 ▸ (elem_filterPool_A 104 (by decide)).mp ha, h112 ▸ (elem_filterPool_A 112 (by decide)).mp hb⟩)
  have hfilt : ((filterPool poolA A).elem 97 && !(((filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) || ((filterPool poolA A).elem 104 && (filterPool poolA A).elem 112))) = true := by rw [hf0, hfp]; rfl
  exact solve_case hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex (by rw [hA2]; exact checkK_2) hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 :=
  R38Unit21Proof.solve_all
