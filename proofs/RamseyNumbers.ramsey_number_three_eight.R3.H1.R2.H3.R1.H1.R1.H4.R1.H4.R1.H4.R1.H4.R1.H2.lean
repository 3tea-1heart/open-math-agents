import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
  (0x498d161b868c951c301a0a1808080808080ff, 0xe0280002060005080106000282),
  (0x4a8d161b864c561c301a0a1808080808080ff, 0xe028000418000a08002840040c),
  (0x4a8d161b868c551c301a0a1808080808080ff, 0xe028000418000a08002840040c),
  (0x4a8d161b868c561a301a0a1808080808080ff, 0xe028000418000a08002840040c),
  (0x4a8d161b868c949c301a0a1808080808080ff, 0xe028000418000a08002840040c),
  (0x4a93161b868c931c301a0a1808080808080ff, 0x1a028000418000a08002840040c),
  (0x4a93161b868c9616301a0a1808080808080ff, 0x1a0280000a1000a08010600040c),
  (0x4a931a1b464c561c301a0a1808080808080ff, 0xd014004e0802702013808000a1000a08010600040c),
  (0x4a931a1b868c531c301a0a1808080808080ff, 0x19820000a1000a08010600040c),
  (0x4a931a1b868c5616301a0a1808080808080ff, 0x1a028000418000a08002840040c),
  (0x4a931a1b868c929c301a0a1808080808080ff, 0x1a0280000a1000a08010600040c),
  (0x4a931a2b464c551c301a0a1808080808080ff, 0x3c05001bc0000418000a08002840040c),
  (0x4a931a2b464c561a301a0a1808080808080ff, 0x3c05001bc0000418000a08002840040c),
  (0x4a931a2b864c531c301a0a1808080808080ff, 0x1e0280001410020c0002840040c),
  (0x4a931a2b864c5616301a0a1808080808080ff, 0x1e028000418000a08002840040c),
  (0x4a931a2b868c531a301a0a1808080808080ff, 0x1e0280001410020c0002840040c),
  (0x4a931a2b868c5516301a0a1808080808080ff, 0x3c05001b82000418000a08002840040c),
  (0x4a931a2b868c919c301a0a1808080808080ff, 0x1982000418000a08002840040c),
  (0x4a931a2b868c929a301a0a1808080808080ff, 0x2230200418000a08002840040c),
  (0x4a931a2b868c9496301a0a1808080808080ff, 0x411810350801a8100d40400418000a08002840040c),
  (0x4a931a2b868c988e301a0a1808080808080ff, 0x14140400418000a08002840040c),
  (0x4c95161b464c551c301a0a1808080808080ff, 0x3c05001bc0000418000a08002840040c),
  (0x4c95161b864c531c301a0a1808080808080ff, 0x1e028000418000a08002840040c),
  (0x4c95161b864c5616301a0a1808080808080ff, 0x1e028000141000508010600040c),
  (0x4c95161b868c919c301a0a1808080808080ff, 0x1982000418000a08002840040c),
  (0x4c95161b868c9496301a0a1808080808080ff, 0xf01400350801a8100d40400418000a08002840040c),
  (0x4c95161b868c988e301a0a1808080808080ff, 0xf0a00605043028118140400418000a08002840040c),
  (0x4c951a1b464c549c301a0a1808080808080ff, 0xf014070120380811c040400418000a08002840040c),
  (0x4c951a1b864c529c301a0a1808080808080ff, 0xf014070120380811c040400418000a08002840040c),
  (0x4c951a1b868c519c301a0a1808080808080ff, 0xcc1070120380811c040400418000a08002840040c),
  (0x4c95261b464c531c301a0a1808080808080ff, 0xe028000418000a08002840040c),
  (0x4c95261b464c5616301a0a1808080808080ff, 0x70140065080328101940400141000508010600040c),
  (0x4c95261b868c5316301a0a1808080808080ff, 0xe028000418000a08002840040c),
  (0x4c95261b868c9296301a0a1808080808080ff, 0x701400350801a8100d40400141000508010600040c),
  (0x4c952633464c5496301a0a1808080808080ff, 0x4230200418000a08002840040c),
  (0x4c952633864c5296301a0a1808080808080ff, 0xf014068120340811a040400418000a08002840040c),
  (0x51931a1b464b151c301a0a1808080808080ff, 0xfc000560802b02015808002060005080050400830),
  (0x51931a1b864b131c301a0a1808080808080ff, 0x15810002060020c00028400282),
  (0x51931a1b868b131a301a0a1808080808080ff, 0x80a1080908202068015040088900424404841010300609003029a1202d0c01070120048900f4080f82007e0003e800003c0c0501072100390401c810004180010300050400142),
  (0x51931a1b868b1516301a0a1808080808080ff, 0x3f000003c0c0501072100390401c81000418000a080081800142),
  (0x5195161b464b151c301a0a1808080808080ff, 0xfc000560802b0201580800418000a08002840040c),
  (0x5195161b864b131c301a0a1808080808080ff, 0x1581000418000a08002840040c),
  (0x5195161b868a931c301a0a1808080808080ff, 0x1982000418000a08002840040c),
  (0x5195161b868b131a301a0a1808080808080ff, 0x10142080818405084020a2014407012000780606020122403d0203e0801f8000fa00072100390401c810000a1000a08010600040c),
  (0x5195161b868b1516301a0a1808080808080ff, 0xfc00072100390401c810000a1000a08010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x5195161b868c960e301a0a1808080808080ff, 0xfc0006a100350401a810000a1000a08010600040c),
  (0x51951a1b462b151c301a0a1808080808080ff, 0x108302000a1000a08010600040c),
  (0x51951a1b464b149c301a0a1808080808080ff, 0x55422704a23c2500c4054d04111762000ca88065068090d288c08110a81c8440809505a500045a004058040323350134150128124301441810184040c184440202c020190330486060830302181808308488009455422704a23c2500c4054d0411176201446041012a054920195100ca0d0121a0442a008b40080b0003c004032335013415001842490013180a20c080c202060c2122002525034128124805484a0580330486028830203200250080b010068001e00808184040c0806447c088184283d28007812940910611103084900a9090013300260c080c0885408095020190080b0602880b80505e0091b1201f50004032008b41001282028410103080818405082020604032000f02502440215001089061180100c860604800f0000f0004224a029094092402a42502c01982450148180a20c080c800940202c0401a00078020206101030201911f0220610a0f4a001e04a00540021128011163e00755081e12804030d4048699a808c4054d04111762000ca0da0a80941a00221503084920026301441810184040c184244004a4e14803ca801f500511814a048820254022d050148000f0200444021508015000844a00445002a010103080a119a8081c8440403263e0042d280158400a82402019000781002a0010890611102b08008064030a4280a400c2300610a04032000f0355101a0884d0540202290c0c106060280150061091001284048410142101221ba8001d4080ee000560802b0201580800418000a08002840040c),
  (0x51951a1b862b131c301a0a1808080808080ff, 0x15810000a1000a08010600040c),
  (0x51951a1b864b129c301a0a1808080808080ff, 0x15810000a1000a08010600040c),
  (0x51951a1b868a531c301a0a1808080808080ff, 0x1982000418000a08002840040c),
  (0x51951a1b868a929c301a0a1808080808080ff, 0x19820000a1000a08010600040c),
  (0x51951a1b868b119c301a0a1808080808080ff, 0x1d800000a1000a08010600040c),
  (0x51951a2b262b151c301a0a1808080808080ff, 0x10830200418000a08002840040c),
  (0x51951a2b462b151a301a0a1808080808080ff, 0x10830200418000a08002840040c),
  (0x51951a2b464a949c301a0a1808080808080ff, 0x2370424048820242008b40080a9002220c230000f03174038f8010f2a040ac090c4a01d810040930404a90114804458030a2402a40045a080094001e00401a2005408c88481581181028c05084048410105080a20308881d4400c224075100308901d840064223350103b040100680c22401805a4015100a9001168181810c0c0440488101442002500078100222080340101519a8081d8200ea04301050308500c81400c140060601024c840d00c21401841a015204048810144200250308480c85006412008b40007801186008c280461203a880cd4040ea0200a48820254044580c222301062015206060230340181810308481d8100ea20008b40007801006810105061120190a00812606412006060080a900222010a8008449ba8001dc0000418000a08002840040c),
  (0x51951a2b464b149a301a0a1808080808080ff, 0x1f500c081320624030888606040c212052060080b08021662068208c18c08141d808c090360409a401500b12404093206240809102028820242098c0a602442634001168000f0200444148480403263e0059a8081d8200c222181808c0d00606041010501016000781002220202c0201923f0021d8200ea02061090290300182400c0a0760803b0200812640c48024150308501842430302402a40290a0c0414302051012210012814818980914800a84c6800806400c12076080045a0003c0101050760401024c022d00482a000f00100c8148500809520624030850184240a414301050c0814404884004a0060504041404058c7c00b350104c60500222010a8008449ba8001dc0000418000a08002840040c),
  (0x51951a2b862a931c301a0a1808080808080ff, 0x108302001410020c0002840040c),
  (0x51951a2b862b131a301a0a1808080808080ff, 0x108302001410020c0002840040c),
  (0x51951a2b862b1516301a0a1808080808080ff, 0x10830200418000a08002840040c),
  (0x51951a2b864a531c301a0a1808080808080ff, 0x6760073b0039d801cec00e760073b0039d801cec00e760050012900222801506b600739200420c801283180818007806060490054400a8080910202882024267600739008cb4080f8a0676004370419d8010c40a06209029204149400a49032d010210c0108500122200912200540024480843040088a004444048810144009120404141882400c0c0060a33b00304b02cec00c12c08809102028810105009120841900250a6020a181028809108009410105009120030500181880111042140082a00411200418000a08002840040c),
  (0x51951a2b864a929c301a0a1808080808080ff, 0x2230200418000a08002840040c),
  (0x51951a2b864b119c301a0a1808080808080ff, 0x1581000418000a08002840040c),
  (0x51951a2b864b129a301a0a1808080808080ff, 0x2230200418000a08002840040c),
  (0x51951a2b864b1496301a0a1808080808080ff, 0x80e881a1440409320085882151200a80940930105100128a6610733000795004c60409444131a0008b40c0c04606803030218182000781002220842837410188190c1c040ee00007050c0a90061480a40c1203a131120988a004093098c0a0560500a12131a0200858821506060430301400a8080910202884004a37410188190c1c040ee00007050c0a9014818240742622413114008126131811042a100129001e030304181810c0c05002a0800f0052060c0c08606024004a400a80809082020a202440520600c2919a1408158120085a01424003c00c412301050250241216008430080722003c0800940540b020499b8180dd8006ea00584a01ba08026302b08145850220560500a12090b0098d010042c6060430301400a8100129002a02024210122100129002a020242080828405106060220244200252004442020a0940906209131120c1c040ee000241a00382860548131480204984c60561408815811042a24015080094800f04028484c6806060430301400a8100129002a0202421012210042c800948015010121040414202880c41204a048242c010860084280185218082804058040323350104c4a01a1440ec0848502a40055123408918102049812888188240a40c008b418083008064001e0010161808286060230340181810c0c11002220842800854004224cd4046020a0050a0028481d82000418000a08002840040c),
  (0x51951a2b864c560e301a0a1808080808080ff, 0xc140400418000a08002840040c),
  (0x51951a2b868a531a301a0a1808080808080ff, 0x6040a3128406e080140c80812a4010b4802a18082801c180a0b0181810038501514402168450d0084190818900128318102880910e02908a1a0300260846882270201285009418841886040a30142101210085a195a00ca9020290a003850110640a0b00201a014850423447014800942804a0c420c430205180a1080908042d08a1a06568032a40801c184004a0201a000780625080dc10200859031200a0646020a007060220c8606040521400941a401504048800e0c181a00c0c0801c2808832200253e05036a408b0205010b422868014160001e00201a2005410022269a02450c0a00541002220c414450c08c040c606022106420624014850025060a409050488292041882800e14010b400078100222801110201a0809102028810105676004360c00a428211a218942240150625044010b20624004a0cc04143020510122100128110640c414400d8000781002a0801110201a2004440806820244080a20404140806800e0c676004290241416002089010540048881b06005214108d10c4a11200a83128220085903120025066020a1810288091080094088320620a2006c0003c080150400888100d10022204034101220405102020acec008201a003830148120a0b0009110210c00411208428007060220c814160303400201a01485008068211a2380a40100d0003c0f8140b4d0103105001c18303400070a0220c8188280a0b0000f00100d1002a080111007060c0c0801c280a8a24802a02a248042d08a1a010832004a0c08068001e034d0103105001c18303020070a0220c8188280a0b0000f00100d1002a0801112062408091060284801110620a031030404881014408082a00444188280c40c101220405106040a0d82806c110220c8420c840c480290a004a0d2002a00e14010b41801304048830142000f00c0c08e029030205450c0831051143023010318180884190818900521400941828244149020c4140070a0085a0003c004034101220405102020a8011105204b3b002024440c414400d80220c9002a0801110201a2005410022204034000f0200444080682024418102a00541002220403407c50004a0d002a0801110201a00078128302c09032062408091060284801110201a080910202881010567600403830148120a0b004218004888108500d82806c110220c8420c840c480290a004a0d2002a00e14010b41801304048830142000f00c0c08e029030205450c0831051143023010318180884190818900521400941828244149020c4140070a0085a0003c004034101220405102020a80111009110210a00415002089006090030299581000418000a08002840040c),
  (0x51951a2b868a919c301a0a1808080808080ff, 0x1982000418000a08002840040c),
  (0x51951a2b868a929a301a0a1808080808080ff, 0x2230200418000a08002840040c),
  (0x51951a2b868a9496301a0a1808080808080ff, 0x1c0c20044586020c301050c0e8009448203a24a048ac2050410a4030a2181d0025024e06100202a68980c3ca808625001168000f00210a002150703082103118083040744b0a042002522452100a12891a00620a02502412160084305850201b8101dc00891a00620a00383012812090b004218080e88e06100202a2002500c288e0610203a25850224005512340891812103100c2881882801168301060080a810850010a8008448007800806830302181820c0c05002a07030801116180830c0414303a02103401289006106030a2008b400078010850010a800844a24581122900c4141042a0250241216008430008448045a1e2281030a2000f00100d06060430301400a80809102028820242400a80210c00211280111400888809102028810105005090028501d82000418000a08002840040c),
  (0x51951a2b868b119a301a0a1808080808080ff, 0x1280e0531884a9409cc600c4444941814a042904624c14244010b0204a980828c44444118960608b03404a041a940b0200858102552002a6020a0211918888882312c0c11606809408352816006a22200858102552002a6020a0441903ca81e0a80040340195420142482254c0d0130509250190623400222a010160100d01d0444010b4a04282a8292002a6020a64c8132642001c286f800d7c0040ca240250a3020504244980830c009860a12648913c15012002a121a8442c40080b0084649040d077002014252810a9001564c81003850e029006485440d42506052810a04095300260080b00411a01285181029c05200c90a881a84a0c0a502140812a6004c009428c08140405808489200250100d0022c4301420201a000780e66004004a3050910214880216042320111524015100a12084890070a0220a8c04144004a010468192142270201285008b10c081460284001e00201a20054100222885810751003b80110b80100e4000f0080910404844004a010160100d0800948011104244ba64032c908940a4784a022660493244c9902399023264040dc080ee00089c080458860284001e0442c0840510404881010507202004288c04186004c30509324489e0a8090015090d422162004058042324820683b80100a12940854800ab2640801c2801285181028c05084048404034000f01cc500e660080111380a401921510350941814a042844e040812a6004c00942804588602843020510121000780040588011101046840414e029006485440d42506052810a113810204a9801300250a01162180a10c081440484001e0080828080b10022208489072020042880182400c0a072100390401c81000418000a08002840040c),
  (0x51951a2b868c550e301a0a1808080808080ff, 0xc140400418000a08002840040c),
  (0x51951a2b868c948e301a0a1808080808080ff, 0xc140400418000a08002840040c),
  (0x51952633262b131c301a0a1808080808080ff, 0x108302000a1000a08010600040c),
  (0x51952633462a931c301a0a1808080808080ff, 0x108302000a1000a08010600040c),
  (0x51952633462b131a301a0a1808080808080ff, 0x10830200418000a08002840040c),
  (0x51952633462b1516301a0a1808080808080ff, 0x10830200418000a08002840040c),
  (0x51952633464a531c301a0a1808080808080ff, 0x4430200418000a08002840040c),
  (0x51952633464a929c301a0a1808080808080ff, 0x1002a08011140088880520402122014800606080425002222014810084a004440181808034502a004091002148010854fc0057a8001dc0000418000a08002840040c),
  (0x51952633464b119c301a0a1808080808080ff, 0x1002a08011140088880520402128015040088a004444029020109428c082a0900210610305502a0200540402122014800841880425002a00c21220025040c1540a80102420812217a8001d4080ee000560802b0201580800418000a08002840040c),
  (0x51952633464b129a301a0a1808080808080ff, 0x4029020109400888100c8003c02014810084800781002220403200842829091c1880a0540100a40804250022204032000f008052040212001e0400888100c80210a0a42470620040c0d40a80102440812115a8081d8202014810084a00541002a080111100a40409081d8200ea02061090290300182400c0a2f5003830201dc00000a1000a08010600040c),
  (0x51952633464b1496301a0a1808080808080ff, 0x4230200418000a08002840040c),
  (0x51952633464c560e301a0a1808080808080ff, 0xa140400418000a08002840040c),
  (0x51952633862b1316301a0a1808080808080ff, 0x108302001410020c0002840040c),
  (0x519526338649929c301a0a1808080808080ff, 0x1002a080111100a420044440212000a1000a08010600040c),
  (0x51952633864b1296301a0a1808080808080ff, 0x4029020109400888210a1002a080111100848210c1002a00843040088a0044440290084281008494082804058010a40201915a808ad4045020a0050a0028481d82000418000a08002840040c),
  (0x519526338689919c301a0a1808080808080ff, 0x19820000a1000a08010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26055000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x519526338689929a301a0a1808080808080ff, 0x400a8200445002a020109100a4200541002222014828704200541002228015010084880521c1802e0c400903100ca040650410244100a4080425002220c414540c0a0054019c20103030903200ca0406504010a408122004214044448015040088a004444029020109400a820044440290120620194100ca1006502801504008888052020488102420111100304801814001e050280a005410022220109042180210a1c1810001410020c0002840040c),
  (0x51952633868a5316301a0a1808080808080ff, 0x4430200418000a08002840040c),
  (0x51952633868a9296301a0a1808080808080ff, 0x2014804214080425002a020109042182004441d82000418000a08002840040c),
  (0x51952633868b1196301a0a1808080808080ff, 0x2005410022280111100a4080424003c0a0501072100390401c81000418000a08002840040c),
  (0x51952633868c530e301a0a1808080808080ff, 0x104302001410020c0002840040c),
  (0x51952633868c928e301a0a1808080808080ff, 0xa140400418000a08002840040c),
  (0x51992a1b262b131c301a0a1808080808080ff, 0x10830200418000a08002840040c),
  (0x51992a1b462a931c301a0a1808080808080ff, 0x10830200418000a08002840040c),
  (0x51992a1b462b131a301a0a1808080808080ff, 0x10830200141000508010600040c),
  (0x51992a1b462b1516301a0a1808080808080ff, 0x10830200141000508010600040c),
  (0x51992a1b464a531c301a0a1808080808080ff, 0x2408540b81405a0a2423418302960a8040c48402a4209680e0288111a4088c282025408854900130818280305080098c0c11381808370208021a48468604861c0d001510a10305402a42502480250a09a0c206240230a08009800c0c1002525024419c2002168069080082a110348c090c05442a015212812440c48044160085a0018182004a440d2240854e0288111a4088c28202542060a04093480098085a01a420080341002500305080098080340060a1001304009402089010540100c8041123014802019000780c049001285402a4240148818900882c010b40c05201a0602004a2002600303010068001e002019200540041128011105406a502442060a0ce103010608114900a9090052044160202540250a6024220086903120042d03014806908100130018182004a000f020044404150801110060a0100c82028410103069100348101a40400418000a08002840040c),
  (0x51992a1b464a929c301a0a1808080808080ff, 0x40088a005410022200c14020190080a92002689181448d003084900a1210344582088c8604443503218830122034a801d4400c224448920c8604443500222c20086a4004c643100409330122040d101a5400ea0207510030890243503010948009a246801842406422032110080a8022c80641202049900434822580ea04008b20190480181800c14061121808281842806412032050080a8018284004c000f0200444184286020a032050200d0018286020c190c40c0425200a4891a007610034a801d4200c212089c0804a0c408a40128306112040c14206880c212448920c8604443509001310229004a0c2060a1034406109224681281240ea040401a0d920864310064120461803a8801d4040c212448d0250248643100ea04032090030300182860244400a8030890c04140c2140320901902900222080340060a100130022c8001e0400a82004440182804032032110080a80182800c0c008428046910022200c14020190886a01d4100222c11031024054408a4012a2301061809088021a01164061120220b0184440641203211100130003c0801110201900303004054101420084284040c1dc0000418000a08002840040c),
  (0x51992a1b464b119c301a0a1808080808080ff, 0x2230200418000a08002840040c),
  (0x51992a1b464b129a301a0a1808080808080ff, 0x3088818424891604482a2c2028081264045408182a014246001690013448a203a8201d4080ea20100250088a8184446020a602a21880a8e0288040932022a08312100a9090013180a408012912288891a00610910c6808620a8905440284980910c04842004a252221001301202a4004c018541291108620a90c110760401024c808a820c48402a41809212002630148100251291108620a90c11020499011504189060248480098c052040094891444028483b020022c84b5044812a10c41408126421a82022a1291112182220c483012424004c602902004a448a22014241d810431240610a1c0d00c04880d2a0448d02246041d4400c2225840501024c808a810305402848c002d20026891440750403a8101d4402004a01115030888c0414c0544310151c0510081264045410624201521200263014810025224511123400c212218d010c415120a88050930122180908400944a4440480a829090061500202c052120045900806404032000f00045900601a4004c010160200d0003c004032400a82004441d8200c22204848980908206884004c0101600078100222090b00694110c4301d8200ea02301060308481481800c1200605224604c04142004a061090290a0148480d2a0582a01809088620a001e0400888100c81d4040ec10400888030482028410103052120242c00611201164200260007800806400c12400888200d0843509418102909a24605122480ec0850680a8304561802420642022a01024c090546024430124040d10025440c224061110290501484820c48402a424004c602902004a008b200c2a0003c0801110401a0030280405810103008520042141dc00000a1000a08010600040c),
  (0x51992a1b464b1496301a0a1808080808080ff, 0x22d00ca2000854004224800982004a0401a004224022d004032020191001304009408034020190045a0022d00803408182880128c0418011680401a040c14400944310c200260801281006804032008448042a002112011680401a0042242060a4004c64aa02401480806408034020190045a01006804032008448042a0021124004c0818281024d928a0c95404a049240148080644004c100250200d00806401168200260801281006804032008448042a16a024040320401a0100c80211243128008b408012804058010a80401a040c15608a001089008b40801281006801089200262d400d28302030a4018429aa810080644004c100250200d00806401168008b4005244100681030510025180830022d0014910401a040c14400944310c200260801281006804032008448042a0080644004c100250200d00806401089218940100c8800982004a0401a0100c8021120202c081d20100c8622c0b50035aa00a506042060a04032200260801281006804032008448080b02074804032188b02d400d6a802941810185200c214d54080b4a0008b4032880021500c830020190200d00806401168008b40200d02060a4004c102290801292812404032200260801281006804032008b4201520080644004c100250200d0080640116805a500045a0194400c830008b4032880100681030510025180830022d00ca200401a040c14400944310c0201910c68086310431810084490c520080644004c100250200d00806401168008b40200d02060a2004a218861001304009408034020190042240215004032200260801281006804032008b40045a0029220803408182880128862184004c100250200d008064010890085402d280022d00ca20008540320c0080644004c100250200d00806401168008b40200d02060a2004a218861001304009408034020190042240215001168065100042a01906004032200260801281006804032008b40045a0194400c830008b403288010068103051002510c43008064431a0218c410c6040211243148188c08100c8003c063308381a01c0c20800982004a010160200d0003c00403200844a00541002220a428052060045a0602900ca20200260080b040094010a8000f02004450022204032080a104040c1d8200ee000650803281019404000a1000a08010600040c),
  (0x51992a1b464c560e301a0a1808080808080ff, 0x10430200141000508010600040c),
  (0x51992a1b862b1316301a0a1808080808080ff, 0x10830200141000508010600040c),
  (0x51992a1b8649929c301a0a1808080808080ff, 0x4c680081264010d031090212240640a3010948029180908061440403204416180911002a04004c74604404591d1a01e9900e4c822005410022200e12400a820044510b10941c04a041b24511923802004a20026221700e068088581089c080c288003c08015040088831048800982004a301213264050022200e12008b200078110b02801110620900c2880640a1014208081833840c1c1060e08042180210a0108600842801111008891d9801881a84a0c081024d81212f0e00582a008114813910c09444800998090806144040320741203c2a02634001164000f01c0d000c4240c41200709180911002a0e8c08f84a025020d8128880150007090801281882400e123012218090806144001e00201920054040094101420808183a0a01d048088343012200c2880650401164031090310492002640c48007090007802060a301480808188012900222084894812a02722160a0230413604a204c604262480c41248009980908061440403200709040d106021260244400a800384820688301093012200c289002220308301941080128c04883000b081a2044e040614401164400a82004442660830148100251c0d01283029408360680844e0406144001e03560403a0900c42880150400888c0520e02882004a301223838041d0480621402245ba3022109121010301902833840c1c1060e0804244803828c041408430042140210a004444022247660040305001818881a84812a1044b128302040933870088c6a0e06800ce10018510262a013910b0501582088c0424c0488602423070430251120026131a0098c08045900c4240848900709000780108500e8280204983a09011068103440441624004c01c2430109301221838201106800e0a3010500ca08c04886020c180848210c0108506ac08098d004c604c1c10941812042a01024d81812c090c4028498090801c140882c4a0582502486021260244081a2044e041086006212008b2021224003c00403206209200541002a080111440d425060408126c09094812a02722160a02c0944098c084c49018824900133012100c2880806400e12400a800384806144801110184180ca084009401164000f004cc10e0288011640620924004c8189003281019410007800806400e12180a4080128c04888011118005983821103509418102049b02425204a809c8858280840d1060016602443012118382181288131814800984c68040094011640620900c28801c24001e0400888210a010860acc10b560403a0901d4080e814400a8200444602907014410025180911c1c0260e08400a82004440806400e0a301050210c0108506ac086060483a0901d4080e8140224582122480098ecc00c00a8200445103509418102049b02425204a809c8858280b0251026302131240620924004cc0484030a202019003849002a000e1201851200444061060328210025004590003c013304380a200459018824900132062400ca0406504001e002019003848602902004a301222004446001660e08440d425060408126c09094812a02722160a021034418005980910c048460e08604a204c60520026131a01002500459018824030a2007090007810022208428042182b3042d58100e8240750203a051002a080111180a41c0510400946024470700983821002a08011102019003828c041408430042141ab021818120e8240750203a05008916ecc00842448030500181810103008520088900210a001410020c0002840040c),
  (0x51992a1b864b1296301a0a1808080808080ff, 0x10103080818100c95d8019418140284a50245281a0800f0000f0044e04e0680703080808184040c08064aec00ca0c0a50341001e080509000f01c0d00e061011381400a8200444227027034004214000781002220843021892031049002a042064008b2000781002a080111020190100c8c041408430020190007802270203089081a22005400254404a221002500c2a02068890013008b20007810022280150400888100c8840c870144020190007802270280150301220c002c0250690013180a418092040094030a8008b20210a0003c0801110421818082804058101030085200421420284010850808184040c1086080150400889ab020c041400a14005091bb0001d82000141000508010600040c),
  (0x51992a1b8689919c301a0a1808080808080ff, 0x22302001410020c0002840040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23910000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x51992a1b8689929a301a0a1808080808080ff, 0x3c38001091260242582a000c81560a02b0d00098d001884900a1260244400a8243045200a4131a00740508214900a126024430121080128022c806212400888100d0110540c4140070a1001319aa00001e0008b201885100a9090013180a400ca04003c0801110201a0220a81882820c480070a100131103900d405428c084c7002670090c11074122003c00a12206032060160220c900a12900520201a20044561820b0501582a02c3400201c410305180a400c814003c04004c100251c0d019b8010ce103070400c288c1c10030a2042180210a0108600842801112000780044440e82807411018850110640c4140070a04c9108021a0116401902980910003c070340584210c0425200a48050930121200541103900d405428c084c7012182220852074122003c00a12208832180a4201425200a404034400888188481a1501138158280ac150161a00100e20818280c814003c04004c66e00433840c1c1060e0840284803830c041808430042140210a004448001e0011110210a004448001e001851003048018146020a30121301414188280843004214183821610843010948029180830c04146024220086a01425002a0088320620a08312001c2810305301060100d010860001e020026200445200a430109310311809088021a805091002520044401824032050185104050804444101035840881b840410a4062140310904c68160a0280509480098c0424c0488602420989228340541822b0c012022a018850109120882a0620a20142401c2890013081a20c002cc04886024210025100130c1c100ce10008b200c2881085000c12000f0200444418a02085258408ac104419c209001318084980910c1c1080509018512c2044410a49001318084980908c048860e080670800459100a12030a204214000780108604004c006092004440806810103008520088900210a00141000508010600040c),
  (0x51992a1b868a5316301a0a1808080808080ff, 0xb40800418000a08002840040c),
  (0x51992a1b868a9296301a0a1808080808080ff, 0x201424040544004c080818403882060a9005240284900131109a00c02c0370101b8101dc000222c010150c82886430410305190c08c8700c041804034356041ccc000a160800f0000f0044e04e068070308080819001302020690052010151ab020a66027330040078201424003c070340381840142c0227028015040088844e04e068008428000f02004441086011381009419c0d000944801164042140007810022211381009419c0d006438032181480098c0424c04184004c400888100d020206010a400842a40148201c40202a4007820142410860001e0089c09c0d00e061032182400a8242414643100ec02009510212441d4040ec0403702100434044586024248029201424c049005a05010150120c90a30232181190e00142c1001e0100e2080a10210c1002a0001e020026044e040250670340190e00c860520026301092002604040c0214880111008429ab020c041800a120050a1bb0001d82000141000508010600040c),
  (0x51992a1b868b1196301a0a1808080808080ff, 0x2230200141000508010600040c),
  (0x51992a1b868c530e301a0a1808080808080ff, 0x10430200418000a08002840040c),
  (0x51992a1b868c928e301a0a1808080808080ff, 0x124124b0412042449819408021a0c02c052090142c002506900524800980459080098040340101903e2810a34030a03384841c2500003c070b00490492c10480250690052428d0021224c0ca030a03384841c2c008021a0c02c052090142c0022c860a40200260100d0003c002032400a82004441dc000842807c502146810a28890013384841c2500e160008428000f02004440c46085181400a82004440c4240ec10428c0a004440c4240ec10080a104040c1f14070908384a01c2c001d820062140620a0210a0003c080111080a104040d002a08015040088840508003c04004c031180280a818828062300620a0210c0108500ec100310a0080c80210a010a430504182810c140400141000508010600040c),
  (0x51992a33262b119c301a0a1808080808080ff, 0x10830200418000a08002840040c),
  (0x51992a33262b129a301a0a1808080808080ff, 0x10830200418000a08002840040c),
  (0x51992a33262b1496301a0a1808080808080ff, 0x84181381201c0810e040400418000a08002840040c),
  (0x51992a33464c548e301a0a1808080808080ff, 0xe140000418000a08002840040c),
  (0x51992a338629919c301a0a1808080808080ff, 0x108302001410020c0002840040c),
  (0x51992a33862a5316301a0a1808080808080ff, 0x1c140001410020c0002840040c),
  (0x51992a4b262b1316301a0a1808080808080ff, 0x10830200141000508010600040c),
  (0x51992a4b464a9296301a0a1808080808080ff, 0x80a4040425002a0001e008084a00540c0490101480808480078100222090b0400a8200444003c010109010150100c82021280150200260007806020610148400889400342021280150200260007806020610148400889400341b5001014808084a00444202908011101906836a001e94010109400a801024c2021280150200262005410022250105566084c040c003c010109400a8100131002a08011128082ab304260206001e006d4003d2802021280150020499ae8022021280150200260007806020610148400889400342021280150200260007806020610148400889400341b5001014808084a00444202908011101906836a001e94010109400a801024c2021280150200262005410022250105566084c040c003c010109400a8100131002a08011128082ab304260206001e006d4003d2802021280150020499ae802202901010940088840521002220320d400a8200444003c010109288162c1049209600da80080a404042500222101484008880c8341b5000f4a008084a0054080098001e01808194c830202128015002049840425002a04004c400a8200444a020aacc10980818007802021280150200262005410022250105566084c040c003c00da8007a50040425002a0040933750019e802cd4041014808084a00444202908011101906ad1241209601014808084a00444202908011101906a0054100222101090321418082948924b041248258036a00025061014808084a00444202908011101906a0054100222101090321418082948924b041248258036a004f40510109400a810013101606904b0400a8200444a020aacc1098081804a0c003c08015040088800780202125102c5a2482412c0202901010940088840521002220320d400a8200444003c010109288162c1049209600da8000941840425002a04004c40581a412c1002a080111080848404240c85001283000f01ba800cd4042fa0088084a00540800988015040088840424202120842c000f0040425002a04004c400a8200444202121010904216000780cd4040da800094183d280202901010940088840521002220320d5a049036a0002506b44902990601680c2029010109400888268142029010109400a80404242021280150200260c0508602065102c288b0040425002a04004c400a82004442021210109042160007801b5000f4a008084840425002a04004c180a10c040ca20588015040088840424202120842c06d4003d280a23408015040088840424158180842c19045325091681240da805a24814c8302021280150200261440b02021280150020499b908060206001e0400a8200444202120842c07a5018e823002a080111000f00404240c8504fa00b3d0059a808dd40005a03080a40404250022209a05288c08242c0080640803406418034a802029010109000f0200444040540803413505019028c04146020c080a4040424003c080111080a40404250022208034008520042141d8200ee00065080328101940400141000508010600040c),
  (0x51992a4b86499296301a0a1808080808080ff, 0xd40400141000508010600040c),
  (0x52951a2b262b149c301a0a1808080808080ff, 0x816004091020488042a002112040b0008448102c008122010890101600c2900a90220244080a20404140816004091020488042a002112040b0020488042242020af8a00f05023010280182800c0c755003828080f81000418000a08002840040c),
  (0x52951a2b862a531c301a0a1808080808080ff, 0x1c140001410020c0002840040c),
  (0x52952633262b129c301a0a1808080808080ff, 0x2244b01109000a40417002244b01108082e00842a440380200c80a02a0202c03c0a240150a04140202c020b8014055808a020550122c081e0500a2a84004a6020501122580814c04424802a1408288009480052020b800c2a0082e0030a801844804a880a02a0448960205301109200a85020a20025200148025060781403c028210a805850044a8602050200c80a068900542810520014880094f09400421500b0a048b026000b685020140d008912c040a0101601405406150001e001016014054061502014810084a201c005068c040a020b808042448b0270302684222201c005068601034008980c2a0089122051102254004590206064004a100a4140829200a8c040a010163c250002506245811008480b0a0003c00c08303c1201e28018144c0442000f004090820488c040a020b8040910003c00448902254301028040582318103c502201c018106050340184480a0d008912044a8010162201c0050680c08306051011225808849005428105100128082e0001e00161401e0140f028074a0060510140d1808845020a01016100128003c01024208122011225808849005428105100128082e010244000f000c2a00f0280448960221240150a04144004a020b8040910003c0030a803c0a00b0c005068028340605100c2258081408032100848102c0081220781403c028210a805850044a8040190140d008160900542810500b0a0022c80128308181940829200a802c28000f03c25008009424581020488140d0089126000b0280a804a0c022c8c045008182940829200a804170000f00102c008950c044202244831228181060782403c5003028880094001e008121040910025060c08306051004590800945020a4802a0105c020488001e00205800c2a0025060116408182940829200a8001e0122c081e280181440c083022540140540615010244200250805200812220109685023010280182800c0c400291001280250604489008b20105c0003c02010902058240150a041402c28008b2004a0c206065020a4802a00b0a0003c0f0940200250102440a0684004a020b800078008160030a803c12030288c0016d0a0402244b01028402120202c122c0a40150a041402c28008b2004a0c206065020a4802a00b0a0003c0f0940200250102440a0684004a020b800078008160030a803c1203028848b026000b6850201122580814201090060a00303020488010a400842b6a801a140400418000a08002840040c),
  (0x52952633462a929c301a0a1808080808080ff, 0x1a14000418000a08002840040c),
  (0x529526338629929c301a0a1808080808080ff, 0x37040082e0120644802a14082980814c044210084900129000a4011640194100ca0420488001e0122c0831204044480c4a006244031240022c84004a100a4140829200a80328201940840910003c02458160205031204044480c4a0062480312200182800c0c06e080105c011058120644802a14082980814c044210084900129000a4011640194100ca04003c02458106250031220189200c4810204880305020488010a401112004215a1404001410020c0002840040c),
  (0x5299161b262b151c301a0a1808080808080ff, 0x2028410103100a204040c4020a0bc08010160805104020a101030401902f020174080320c04a0900303001828201440060a08041420206201441008284040c01828080320205801024417c0000418000a08002840040c),
  (0x5299161b462b151a301a0a1808080808080ff, 0x4028820105080a1080414202068dc10cad0174680bb3401cdc00a5e0432e80017c0000141000508010600040c),
  (0x5299161b862a931c301a0a1808080808080ff, 0x2028401222080818805102020601224100828405080244410103100a204040c024482010565c020290280182800c0c6560432f00197400001410020c00081800142),
  (0x5299161b862b131a301a0a1808080808080ff, 0x201440091208041420284201050091104040c4028801224100828405084020a012220808180302801824201441008284040c4028810142000f00c0c040244420144009120804142020600c12020580210c008122000a1000a08010600040c),
  (0x5299161b864b119c301a0a1808080808080ff, 0x1581000418000a08002840040c),
  (0x5299161b864b1496301a0a1808080808080ff, 0x20144100828804142028410103080a104040c4020a1014208081880414040580842800854004224402882010510082840508202060222a025110210a00215008430100a20804144028810103080a10088a80944408428008540210c01d80400a14005092c28081d82000418000a08002840040c),
  (0x5299161b868a919c301a0a1808080808080ff, 0x22302001410020c00081800142),
  (0x5299161b868a9496301a0a1808080808080ff, 0x6760003b04161404001410020c00081800142),
  (0x52991a1b862a531c301a0a1808080808080ff, 0x1c140001410020c0002840040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24345000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x5299261b262b131c301a0a1808080808080ff, 0xc01281814480052080a10c002c024484004c1e044980510383023000b300a203020c1814410103080a104040c0d11840c50310460082350089410305102a81804142028460144022448c0128c028860d012103201b0242234801285122d002d088174202453008182ac1028e041460144122d0004a14168440ba10102a8040c156088460c092048a9c0824c020a430622192101a0358141466c0840225030288202843000b40029183404840c806c0900942891680168440ba0205d081c0828818a00fa80102a8224909780121116408182ac1028600940c0a240029040508600168044a20624040c1440aa06010518025200148202846014405d0400c83181c10c0a0c019060405081814408032009110048912830288070020b8240540003c020109480a80c002c402120842a2002618051018144101033105402d088174200ba02018150c002cc411840c5003446008235100c4044a8080a127050038302103050e0d0270601202a0201093105402d088174200ba0208182870681382029c18002254270500060540208d18005880424600946208c6050a220189202a010142200260210a818144800523105430285128302901115e210082454e068060105310543028512022288062080a11805102060a001e0016143039000a42a0ae104012a004a14c181270301310541031400d118044a80818280c0a838340100e25e48070e810cd8100b42205d0101a035382029c1804e0a0220188600169015010084b02830c415040c5003446044614e0414621602810682e808383409c1014e0c02705000411a0320c180058804246009490150000f0040c15608848806220026044e040a42a9418144031034a0448b400128530604902454168440ae080e0d0140834860c4432423810519b020174040680d020b80c0128600169015001906000780402120842a582211830248122a1c1a02810690c188864840ba0205c1100b0c001c140680d3810519b020082e03004a18005a4054006418001e01008480b0a00d11840c5031046004a0c174200bc10022541081a040aa06010518005a36442174040688c206281882300895042068102a8180414600160302a01046a70405382809c1012103410312040aa06010518025080520402129015003446103140c4118044a821034008235382029c1403008618041560884b0540480a80403882060a001e00421500b0a0a041a620a805d010c002cc41181c1a000942903140003c09d300034462704040411a044a84e0a00210a805850c0a0c449211830240250ac0e403105402d088174200ba02018150c002cc411840c50034461c0d00383409c101022542705000411a0842a016140403882060a0320c480a808042500894c3a045a0c0a20188c02880842a1007400b0a0800982014818005a40540c028810103080a103028810064012220401900078002506101031802502b82001c147020a210321c082440aa089242088b2040c1560814c0e08440310f0224082e0001e004215264a08600940c0a204019040508600167034010074000781202a07208a20624102150174040ba100094184040c6009460c0960321188224c4150c0e10381a002e8081742080254081a202b82017c0060d012103201b0240250a245a005a1102e808174207020a2062803ea0040aa089242088b2040c1560814c0e084a0c0a201887811204170000f00210a8600940c0a2080a10c002ce0602620c8122c082b82017c000ba022103202e840383022051104215220188401d0100e248088840d102060a3004a0605100078020284901500490902f008383409416000941a00950840c809212007090105c0003c00842a0161410312160806941814808884040c6009480254480a8200148600941014218005b0e81178804c0a14582051c0c04c41902458105d01108190060540ae1005f00070605100c4100e2060418200c840a220842a10074240444003c090150081a20c002c202061030505d040210a80585001222009122201c0082e0012242103401a214443480ba02210342201c0082e001224060512b30421f14020550300828c0129202a080052102a8240540060540c0a24002902b84015c100be00042151081a1100c46010518025040c1402444001e061d022011288189010142300a22c10296080640c482042a02e8081742001283480a8024848202063004a0818282b82017c00b0403310541c0d0048b02103050570402f8000585040c482042a02e80817420941814012a2201c0181060417004909004a0c6009490150000f004040c108540842a4012a024848025060c0a2080818c0129202a0200e801614004888024482091505d01081541000a49c0420340ab0e8116830242068300828c0129202228044a20624040508c0288052154a0c0a50580382c08025404909004a0c0605442064020b80c0128c028840c48480a80007800a42a941814a0b0070581004a8092120094180c0a8840c804170180251805108189090150000f007c28338c211c0e0440381031200605460144180250200c8c415090150210341834043834040c48480a8180511000a4200e80401900c0a80250a2458110288a701816080640c48300a204040c20284041702062400c0a86009460105040191882a0e06801c1a0480a8000780082e040c48018150c0128c020a08032310541c0d003834090150000f007c28338c211c0e0440381031200605460144180250200c8c41509015021034183404383401c0e044038240540060540803210074000780818903004a124c289160440a22052150490900c0a8840c804170122c0a50605004a81c0e048088a701813828040c48300a204040c202840fa8040029040508840d00302a049090200c818144052150181503028815c0400e1206708b0384015c200be0000912302848e06020bc084a0c0a50580810a84206404909003848082e060144110d202b840178100ba104a0c09081a1100e08044a20624081540c020a60144180250105c1000a49d20205d01070681202a0001e00808180489010854041700181504040c6009460105310541c0d003e5019f200ce98000078040a22730884e9012405400605408032020b803020d100e0b0403480a80803a0e06020b828080818c0128c020a420680290a814854025060b828020b8240540003c0101030181502b80812424c0e100570802f8000244802c284ed005c0d00c430888062060511806901a4229c0814e0809081a10089440c48480a800078040a2260105080a118051160814b040320624240540c0288101031802536480b81c200be00009122c100c48b02941814012a2201c0818900c08318025180414c4150c0e10381a002f8000585004170480a8000780202060122404215044e04174040ba100490903c2a02060a0ba08100a4080424040589015018005980510202068005210084a00148202844004c006060030500d10a103050570402f8001705042068016142011280411a0283405d01088690c034888070020b810314040aa0601050060a200148c02883000b000f004040c02448420684022500a0d0082e010305010160038280244842470110c2988610058601030506051004888003c00ba023048a2201c0818a0205503008298051060016101030060a0200c9202a020109020580102441740800418000a08002840040c),
  (0x5299261b462a931c301a0a1808080808080ff, 0x32e80017408000a10010300106000282),
  (0x5299261b462b1516301a0a1808080808080ff, 0x8052062114b0540480a8081540082e010305188510c420d21406601440808180c829202a004170100848040a9000a4cdc00808150040a8402902010948581242c042060a001e0480a808154060016201092002604040d000a480052200260805200411a90b0105206040c14148480143248581000780c65106208c64e080200d01c9400bc20052180290c040aa00a41440029180510c020a800521884500c828c02883000b2002604040c20284601441800590013020206800520401a0c4225202a004170000f0080424064506208938104b270401782031089480a80102c04021204091480a80105c0600164004c08081a00148003c02010948088881444082e03000b2002604040d000a4001e01008480c8a040aa00417018005900131000a4001e000815200148800982014810084900130003c0201484002904050820206014324a0c0a00148202844004c100a4008234028640a40c0101618ca20c4118c9c10480a80c002cc02884004c08081a0014808160201090204883f0400142400a1465d0002e81017c00004180010300028400282),
  (0x5299261b464b119c301a0a1808080808080ff, 0x2230200418000a08002840040c),
  (0x5299261b464b129a301a0a1808080808080ff, 0x8071180415000a4001e0300a20c02a86001660144010160042900210a0202c00852030850061503004a4002900421460016b0901118d02c2028c620863180011151cb02240a22010a4008428c02a8061500c214102888308c161012840620350503a81006112090910611802903040a223000b300a21001300210a08034000f00088a8080640d2a00751003088880098300aa5840518051006150200e80480a9001306001660144080711cb0221d8400c2140521410013060154601440760403a8101d4400a4280480a80c2a0401d04004c18005980510201c40c22208071000780c0288601051800582405480098100e240029180510c020ab080a4a05128344161280b090158680000780061500ec04076100290a040a220ec08210340308c02060a0222a2022a0290a01202a030a81007420314040aa04004c180250308c006150100e2081a201a8281d8104045442031303050c6012611813980502405440a223004a18005ac2405080c4100e2000f01805101d8080ec0821034200950808a8200e840628040c14c02884004c180250c002c1202a030a8102888308c161012840620350500c224121220c23005206081444600166014420026000780044540d2a00750203a8801d8400ea0202019004214148480202c008520088a8804948406202049824244061501034410074030891202223000b300a20080b00214840515666081c4604840d0200e8080710042902060a001e0081a2180510800980c214061181001300210a08034000f00088a96108484062480888c0128080640d2a00751003088840a22103050201903a880090548084a075021009281842884062052060803a1202223004a300829081a0201c4001e02028aac2108804948406210288a40444206883004a252220242c0401d06010521034024054061504004c00842829091202a00ec100060503b021004a8200e80610a0308c02060a0222a2022a0240540615080c50102a8004214800983000b480a81291101a5400ea200611103b020090540c21406118040c1404454404540521402405406150200e840628081540800983000b480a8129110948880d0a2118c088c680c6300631400201903a8080210a0a424582a003b040c028800c0a080818405082060a4206801854004a0c1202a0c230052140815402060a20511300828c012808064901114203103b0102060a0ea200611103b040201c400c0a080a10007801d8100ea0407510081444202060c22205214024054061500a414006051001300210a420682022a004a89018a0901504002901024cc0288200e8020190088a8184280c2240760403a88040a2210103061110290a01202a030a80520a004214018140202c100a40804241dc00000a1000a08010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23370000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x5299261b862b1316301a0a1808080808080ff, 0x256809930a00be00088d2019215970806a4883818083829060154808540254190c92128340b040a607010916049489090a032103400c828025060c0a8062089001306001660144110c282e810174040be00160981c0921214064024a02d42008234840d060105300a23038080411a4206820125180510c020a205111802503104460016959800605403e281a3281d1b00eac806568088c22a6a150210c282f04017c00111a403242b2e100e0602300aa4042a012a0c86490941a05820530380848b024a448485019081a0800983004a060541c08280c82ab054001f0208144581884c0c504042a00c8301706080a4206054031220600943000b180058310444430a0208d21034180414600940c0a805c1802f040940e0111a448501ac10252830281862110d230381007c080c488606282029080b148c0e02102888310440306842068110c2988610c020a3004a019061805106015404a832192425068160814c0e02160d00916049489090a030320a9081a0800983004a0605402e0c058340404540104680c831014840c0a8062440c0128600163000b06208a0112840aa006485010469081a0c020a3004a0605402e0c10089420550032429081a0c020a3004a0605400c830c0288c0e0401f02029050140680320a05c180b0680808a8601444042a008234170440a40c00c1a202908181500c48860701004a14c028860105102888c0128e0414b054001f0208144581884c0c500501a00c8301706080854405210302a0189103004a300a2303141010a80320c00c1a004a15014840c0a8062440c0128c020ac0e020501a019054064140c41100941a00148c028880052180059081a00c82a0320c05c1802e088148287228807c501882a0188227020a48580a50189818a0c0e0205c1102e80858a800208d019060290300250a0c411180058080b060094800522022a30381007c0860144400290c002c0405810305707801c0d00e0602b0540102a8091604181500417000941900130600940c0a806208b0314058a8010305020b80302a0040580b82205d010082350148400e0c05206004a14808a83004a06208a00148600167020a38105242c05280c4c0c50162a0040c14082e00c0a80101602e088174040208d405210038301481801285062088c002c6009480052300a21c08282270290b014a03102e088174042c5402103200c8290148480052180059805102060a041702522401905528302941a02103220290860094800521800598051084348621a0019050060d0082e00c0a80520a1c8a20188223004a400291011500641401283300a22201a8e060290b01162a0040c14082e006e050320a92912180c900c0a8062089c082581c100320c582a030381007c0820550122c0803829202a09d802ecc01766403a1e00959104ad8036600b81c049d802c8580a760833b201d0f004ac88256c0181c1000e0c6cd00776003a3601d0f004ac88256c0181c100a40c089c08c002d000a420511381809882a181c040128518055346c032b22095b00089c080c8284ca0a42068300828c0128c0288d0f006070400c83181c0803e04081829c082901484c0e0860702303808e06029015010288831045000a43000b009428803a0025060320a210341c0c0440a220c411180058c0129a3601d0f00607042164512b22095b0048580808a2c22584b040960704303810174042c51000c1a240540401d0100e2102a80814440306411381019052c150181c048044a00705004a144ca0a42068300828c0128c02888085408071031045000a43004a18005ac1028c0288b054058280b0380801c1403e04480a8040d106001660144081828080b048b020c0a8000f02405406009460144020b820014880098001e0089c0b03821283020128300942ac102815c08103054a0d03038085834004170122c0929120840d03004a480a81805106009480052080711081a0e0602940a2122c08814442060a001e0019052201a8025069418103242a01128840d00a41430082a00148c0288300aa0254190c9200c90a0e4842522424280d28340b040a160d01081a0c02883004a6ac80703809202a004170000f00c02a80c90a941a0582050916049489004a833810182e810583400417038180a4280c6009460105648341c0921202a006415402251009281482860144405210803a0201c480052180251081a0e060290b01122c0840c14003c02051101905004a1581c100320c6070200f8100950670248160d002f800222c8103056070220215128340b040a607010105c048b024a448485019081a00641401283180251805110122a94181606282011281406806415607011081a0c020a0417010288a00148c028895a0264c2802f800223480648565c201a9220e06020e0a41805520215009506432484a0d02c102981c0404170122c09291212140642068300a20c01280641401285480a80c0128201c48005200941804a1406414323813914401b8140c82ac0e0401f02343c01202a070340210341c0c05216022458110288840c14003c03004a4002912912160a80c0648480a801905580c904024a0501a18051101484200e808071200148600944206838180a42c042060a001e001905100928c020a6014440521040c14401d0100e2000f0200148600949011144035004a0d81c10c0e0401f0209160440a2200e0a010160302a01882220148100849c0828227029406248580ac150181c08c0e02606280b150048b022051140521040c14082e0c0e02010469081a0804940128530082980510082e020511180250302a0e041470209582a030381048b023004a10288803829280c460144010468080b00c82ab054060702303809818a02458110288a029082060a04170607011081a0804940208d00942980414c028804170102888c01281f2210c0a8381051c08240c82ab05406070209160460094205110070523e042170600b81405e0802e089818a080a4206054031220600946010560701003828082e07020a0320aac150181c08245810520a303808e04123004a1028880c829202a080052381050c0129202a080052381a030381181c04703014002908144448b021030506054000781000a40c411480a80c0128c02880417040029100130003c01138100942a405406009460144020b820014880098001e0089c0804a1581c044206820125004a14c020a60144020b8081444600949015040029100928c020a60144405210803a1000a42051118025040c14003c04024a30082980511014843004a081828803a0201c4001e04002901905581c10c0e04122c088144401c140320c018150302a0188222014810084840508202060843040029008a2d216020bc020818282e808840d00c0a8010160060d006414221a4300d20382905826060105400291805110122a94181606282011280c82a2c1300501a180414c02882051118025200148840d00320a06054031044040583000b00705240540082e0809154a0c0b031410089406415160980280d0c020a60144102888c0129000a44206801905003829202a00417006054031044040582014810084804a0d81c0408430009120007802020601222480a8081540600166014406044831220082e04004c08081a00148003c008430081828105c06001610103400291081a0a041a95910607020082341815001832007060290300250a01222042180080b1000a41014220026080520108502010901906002848014280228b01905088615214060208d210340302a00c90a0c48140225008234840d00c0a864c18303808c0a28c0e0401f020060d048b020c4880624088154001c14ec410922c083120440aa010305060540105c0c0a28941c0110c282f040140680228b089612c102581c10c0e04210340060d0401d00202c0807109160458a2020550081828302a0003c00128330082a00148c02888005218005808a2cc03480bc020818282e80806414221a44850183829181c042c130210340302a0040580183400705004a14c020a80052300a20105c06001601224000f0004889000a401222080a104040cc02881030518005900130202068005200509002851202a0040b0100848210c008122004180010300028400282),
  (0x5299261b8689919c301a0a1808080808080ff, 0x19820002060020c00028400282),
  (0x5299261b8689929a301a0a1808080808080ff, 0x21819180c8813124582a0035240c2340c0e0858421014245202223004a20026200148022c8001e03085402224c1a9020d411430322c200c2060af2802f95007ea0020c4280882a0070a30382181c0800e0c0070a03a0880a16005015007062001486001690150200260007801105404034766006c3400110541030508071000780c028880052000f0180510188283000b406280100d0c028820550400290142c0c23020e830480a80814446001690150100740403882270213304584a02c340020688611a004449baa00bdd0013888358401818850110540c4140070a0100d00806820511300a200c815000a40c414044152c34002060a100e2000f02c200c6009460144000f02c240520222c0e080201a3038200d4140501540425240445202a03004a008b2040c15f5001ee8008310a180510401d0040340070a0220a8188284004c2002600c81440a22201481008480c28981c101312408182a181910c0c4b054006a48014245202223004a100741001304029080052089c0814244109123000b080711001304029080052098322c340141a021034408182804591e5081f2802f95007ea003dd00120148100848220a961a000882a10074040c150109490111100a4240540201c4001e0300a2200148003c0601443008603105040290201091028898051040a229015040029080425000a4001e02002601885040290201092002608052011116611810310a218190c234001164089c080ca0580c8805091042448803a080098901501800588042561006062140441508144411126e8c089c441881445202a0800521008490013018828ecc00b00a200c814c028820511480a82001484021280052000f010013001c28030a2042140210c010860084280111101885060016001e008182980415202a004034100848210c040a220621404415003850c028820511042140100d00640a20511180058007802060a60105102a824054040212205110201a0210c00c428131810310a0c002c003c01030530082a40540080680843010288818850080680882a0070a08144440290084281008480ca0410860030a204218008889e5005f8802f85013b30039d0040c4140060500304999820860646032204c49160a800d490308d001a8280a02a06214008b20100d181c08c0e0858421040c15202223004a300a210013060094601442002604038961a0010305000f00100d080098001e0044150100d080098001e0042180210a0800980c41418055035240c234006214008b20100d001c287020a07405044e0426340b0842042142c20256180260144000f02c24046009490111430312189081d044050150620a200149000a40843010288803850401d004034080710007808009810305607040220a8188288084a48088a40540600944206a3008288144440290084281008488042401814ccc100190280c288044441014208081880520402124004c100a402222cc23020621443032184680022c81138101940b019100a1220848910074100131202a03000b10084ac200c0c4280882a1028882224dd18113888310288a40541000a42010920026031051d980120511480a8200148402124004c0070a100130402903000b40628240540065028606406a08ac200c0c4280882a0620a00385040a2200c0a0060900304806144c0e1004214081541202a080052100849001300182404034300a2004290044481010300842b3b0019d400000a10010300106000282),
  (0x5299262b262b131a301a0a1808080808080ff, 0xe028000141000508010600040c),
  (0x5299262b262b1516301a0a1808080808080ff, 0xe028000141000508010600040c),
  (0x5299262b462a931a301a0a1808080808080ff, 0xe0280004180010300028400282),
  (0x5299262b464a919c301a0a1808080808080ff, 0xe0280004180010300028400282),
  (0x5299262b464a929a301a0a1808080808080ff, 0x701400360801b0200d804000a1000a08010600040c),
  (0x5299262b862a9316301a0a1808080808080ff, 0xe0280000a1000a08010600040c),
  (0x5299262b8649919c301a0a1808080808080ff, 0xe028000141000508010600040c),
  (0x5299262b8649929a301a0a1808080808080ff, 0x19820004180010300050400142),
  (0x529926338629919c301a0a1808080808080ff, 0x1401280a064711c03446404cc09c1e00a550156a8009160581c202051148109003848401d00c41106054080521000a4001e00812100c80c065025004a028191c470048b02c0e100190180ca04261c040c4810288a4084801c24200e8062088302a040290001e040029040908240c8120640605400c80c20488001e0400290102c0402120409156e0040c290a009405032388e01a232026604e0f00607080814452042400e12100740310441815004091100a4010245000a4adc00d2a80ab540048b02001e00194084818806148010a20812100420da1c00800520194100ca0402144010834002904090820488030a4428d02144c0a0418c0e08687000105c010860040b0000f008042410850ecc00842180102c020484001e0100848210a00214402222011123a3023d1811001e00060a003031a1408000a1000a08010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26610000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x529926338629929a301a0a1808080808080ff, 0x611c009982203140c02885020c4810920014981c2000e14060540b03802660880c50300a2140831204248005260708003850181500c411020488102c04021280052308e030384120428040b0308e0101151018a090214020e8200148401d02c0e04062820014981c20902141007403104408122050346070204cc10c02880c0a81008490013048b02001e00812200c81406502951504901920044d200a80882a007061408300a02a610a8122c08b15002660860144081828105c009116610a8044153038100a02a90054300a20302a08009861068099c0040c14583402c580162a00220a981c08801130280aa40150c02880c0a820026080520402120c411308c0984700808a880c500903200ca052a2a092032400898b1501200a890212281061001300a02a610a8122c084cc102060a0c0a8308d01a51101f1400c8a206208984604808a880c500903200ca04c0288103050903200ca04c2380610a8162a0031044c2112404544062818470181c20902140190280ca04240c8610a8308c084819006502611c02022a20044d018a00c4114802a1a5120206066954006a0a0220a82660860144200261a7023c2a812458106054000780c230261068099c0040c14583402c580162a01011510022680c500280aa4015011054200e809032180510188220c0a80190290013040290201090070a140830402124004c0280a8220a8c215061181122c084ce00c028810305308d0203140240c8032813087024084981c2000e14062088302a008122040b00812204818806144611c009982203140c02885020c4810920014981c2000e14060540b03802660880c50300a2140831204248005260708003850181500c411020488102c04021280052308e030384120428040b0308e0101151018a090214020e8200148401d02c0e04062820014981c20902141007403104408122050346070204cc10c02880c0a81008490013048b02001e001940848190061441024400852004215a1c000488b40089980510c234061181098d024084811064404544062824015001c185020c0604483122080098120640903100ca08065080328100842840911a1c0004170000f008042410860040b0042143a3023d980108430020580210a0021480222401111101151018a012064081220481880650803281019410102c181c20d0e0060708003850188220c0a8018510210a00812208430746047b300210860040b0008520088900444400c0a006092b3041a1404001410020c0002840040c),
  (0x52992633862a5316301a0a1808080808080ff, 0x1c140001410020c0002840040c),
  (0x52992a1b8629929c301a0a1808080808080ff, 0x2224011110088900444408430020580210a1e5401e8c08756003aa801c1c00002060020c00028400282),
  (0x52992a2b8629919c301a0a1808080808080ff, 0x1e5401e8c08756003aa801c1c00001410020c00081800142),
  (0x52992a2b8629929a301a0a1808080808080ff, 0x111815060828302141804000a1000a08010600040c),
  (0x52992a2b862a5316301a0a1808080808080ff, 0x1c140001410020c0002840040c),
  (0x588d161b862a931c301a0a1808080808080ff, 0xe0280002060005080106000282),
  (0x58931a1b862b1316301a0a1808080808080ff, 0x311600190600c8280250600e0a180a20c080c40488101031083128381007c083116001f0200c828420c42106402d409c08284122a20854189410c051040488211a401f02130680420c83020310831283808a009431284189410c468007c08210641042a0c05106040620852188b000f810420c4210641048a8821506250430144025428c458007c0821064180a20c080c404882024201905004a14622c003e04019050841900250630144181018809102020610142080a100382804058cc480020b810052180812c050144038201141100e030340181820c0c0860602c054060284301404003c0cc41000942804a0c03064400e8184a8148e0415c0800e0a1083208418817c000ba02662800c0d00606083030218180800780189028807060204b00541008a04010906208a3b0439d801ce408042180c458007c080320a10832004a14404843116001f0200c828404842106400941a4380d41c04cc480020b800382860406c01110101610052180812c0501440380312201890280450000f00210c0024481010300911080909100e00c41160204a201c0a00940417018082800780606022106206208b00541808128045010121008a2c674054010905c1113068015c04303011083102f009989000417005206082150040583014400942803828a0094401486020480078180a028807006208b00541008a020242009418210c1100d00417018101880908602883030428005b01024802120128301016003828030680c481600a8201140003c00122404218004888064148ec10e760073902007c080a40c0190608215004058301440094288418861222cc480020b8003828a00940c488200a4301024003c0c050144038031045802a080450042180048884048410142080818c4a080142800a1230782016a0941c040320c28005a8304988380a0c1400941908710801d0420cc200740c254141c08a0c120104680c8300250a2085400705108330801d030950507022830480411a0320c009428038280142400a141887002b810420c82106205f0002e8086068030304181810c0c04202060122230782016a0941c040b8300190614002d41824c41c05060a004a0c84388400e8210661003a0612a0a0e045060900823406418018320094288215001c14420cc200740c254141c08a0c120104680c83003064012850070500284801428310e005702084190420c40be0005d010c0d0060608303021818084040c03444cc50006044800780189028807060204b00541008a040109020580210c008122002060005080106000282),
  (0x58931a1b8689919c301a0a1808080808080ff, 0x22302000a10020c00081800282),
  (0x58931a1b8689929a301a0a1808080808080ff, 0xe0c008b22201a1100e0c8160242c0b21600c041aa0a0a242c0b43401a1810131a0042488045900806800e0c0424482a8281dc000ea0244038033841100e00403444034037a01414140116400706035221902c00848944034037a0001c2801164505090220a81106408832007062201a0109228084a008b2202149902c0084894403402a8281a91080852640b001a82810912880680750101405541c2006214008b20220a81091205015044192201c011054040345060a3212201a92080852074180310300c06408489404292201c01092208832008b22021484628808832008b22201a1100e0c8160642c02201c019c20c8160440342201c0022c80e8220740903a8088aa0a08832008b22201c1100d00d48804419202128022c8880684042918083541414d0d006860404c6801541448581008b203a0c019c100ea1003019021225010a4880700424881fa001a92000e0c0620a0c080c606022206206a500cca000654003282019408c0511180c8c81c0286048310501105450d010370801b811100e0880680770003b02066600100e20190280ca04440c4030a2181820c0c041085002222000f030140440484c05406028830142080290401090060900302801c1801164440342201c1902c048581642c01808354141448581686803430202634008491008b20100d001c18084890550503b8001d40488070067082201c0080688806806f40282828022c800e0c06a44320580109128806806f40003850022c8a0a12044150220c81106400e0c44034021245010940116440429320580109128806805505035221010a4c816003505021225100d00ea020280aa838400c42801164044150212240a02a08832440380220a808068a0c1464244035241010a40e830062060180c810912808524403802124411064011644042908c5101106401164440342201c1902c0c858044038033841902c088068440380045901d0440e812075011154141106401164440382201a01a9100883240425004591100d08085230106a82829a1a00d0c08098d002a82890b0201164074180338201d4200603204244a02149100e00849103f4003524001c180c41406a5030150180a20c0508602809004240182400c0a199400c0414003c0303011103100c814061441014210121008888202068c064640e0143024188280882a2868081b8400dc08880704403403b8001d810100e2602a030144001814c0508602809004241085033300018418007800650222064181018c05102020620244011120042900210a004180010300050400142)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)


private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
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
    if !(true) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !(decide (countBit pD 0 ≠ 1)) then true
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
    if !(true) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !(decide (countBit pD 0 ≠ 1)) then true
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
private theorem checkK_0_0 : checkKMod 0 12 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_1 : checkKMod 0 12 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_2 : checkKMod 0 12 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_3 : checkKMod 0 12 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_4 : checkKMod 0 12 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_5 : checkKMod 0 12 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_6 : checkKMod 0 12 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_7 : checkKMod 0 12 7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_8 : checkKMod 0 12 8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_9 : checkKMod 0 12 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_10 : checkKMod 0 12 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_11 : checkKMod 0 12 11 = true := by decide +kernel

private theorem checkK_0 : checkK 0 = true := by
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
      have hk : checkKMod 0 12 r = true := by
        interval_cases r
        · exact checkK_0_0
        · exact checkK_0_1
        · exact checkK_0_2
        · exact checkK_0_3
        · exact checkK_0_4
        · exact checkK_0_5
        · exact checkK_0_6
        · exact checkK_0_7
        · exact checkK_0_8
        · exact checkK_0_9
        · exact checkK_0_10
        · exact checkK_0_11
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
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (true) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA + 1) (hfD : (decide (countBit pD 0 ≠ 1)) = true)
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
    (hfilt : (true) = true)
    (hfiltD : (decide (countBit (filterPool poolD D) 0 ≠ 1)) = true) : False := by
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex _ hbr
  have hD_pool : D ⊆ (poolD.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3).filter (fun t => (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) = (poolD.map ofMask).toFinset := by decide +kernel
    rw [← hEq]; intro t ht; exact mem_filter.mpr ⟨hD ht, hsubP t (by simp [ht])⟩
  have hc0 := filterPool_countBit (by decide +kernel) (by decide +kernel) hD_pool 0
  have hfiltD : decide (countBit (filterPool poolD D) 0 ≠ 1) = true := by
    simp only [decide_eq_true_eq]; change countBit (filterPool poolD D) (0 : Fin 7).val ≠ 1; rw [hc0]; exact hbr.2
  exact solve_case hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex (by rw [hbr.1]; exact checkK_0) rfl hfiltD

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 :=
  R38Unit21Proof.solve_all
