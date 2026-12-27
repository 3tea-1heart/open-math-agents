import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
  (0x628d161b862b0e1a301a0a1808080808080ff, 0xe0280000a10020c0005040040c),
  (0x6293161b464b0e1a301a0a1808080808080ff, 0x182400c0a05a022406052038000418000a08002840040c),
  (0x6293161b864b0e16301a0a1808080808080ff, 0x5a0424060520380000a1000a08010600040c),
  (0x6293161b86898e1a301a0a1808080808080ff, 0x6a0824060520380004180010300028400282),
  (0x6293161b868a8e16301a0a1808080808080ff, 0x6a0824060520380000a1000a08010600040c),
  (0x6293161b868b0d16301a0a1808080808080ff, 0x3f0001c8400e4100720424060520380000a10010300106000282),
  (0x6293161b868c8e0e301a0a1808080808080ff, 0x6a0824060520380000a1000a08010600040c),
  (0x62931a1b462b0e1a301a0a1808080808080ff, 0x182400c0a05a0224060520380004180010300028400282),
  (0x62931a1b862b0e16301a0a1808080808080ff, 0x16810000a10010300106000282),
  (0x62931a1b86894e1a301a0a1808080808080ff, 0x6a0824060520380004180010300028400282),
  (0x62931a1b868a4e16301a0a1808080808080ff, 0x210c0a4060520380004180010300028400282),
  (0x62931a1b868c4e0e301a0a1808080808080ff, 0x1a820000a10010300106000282),
  (0x62931a2b262b0e1a301a0a1808080808080ff, 0x141400a0600304955404aba0005e0403f04017c0000418000a08002840040c),
  (0x62931a2b462a8e1a301a0a1808080808080ff, 0x141400a0600302955404aba0005e0403f04017c0000418000a08002840040c),
  (0x62931a2b464a4e1a301a0a1808080808080ff, 0x8430200418000a08002840040c),
  (0x62931a2b86298e1a301a0a1808080808080ff, 0x144404000a10020c0005040040c),
  (0x62931a2b862a8e16301a0a1808080808080ff, 0x5150105f00240e04410a85004c18181280888040540902c556012af00160380100e40605400078145c040be0050111200688003c00202a18489280888170480ba04280260240d141064a022205c1202e810410a8eac00f72006ab009578005004c060540080a900344e2282791402c060960700801a20101502e090174080a40a381062c060960700a08701042a0088b012058a0222580d0145025843045000d580c12c0e00438a0b018218181140034410a8801a2060542aa1800411604a836760073d002095065144805f00082151607005004c181810088b1843044c540052050240b140444303022802630860945c04d22880745200ea15410640e0a2048161315000950651448610c102f800410a8b0380280260c0c09444500228d02541882151607005000d181810088b1843040e0a2262a00240b1605400222c048162808896070004a831042a2c0e00a001a303020111630860898a800902c50419154605843040ba20262a0082151605400222c0481628088816c103091205d10131500410a8b0282011160240b1404443030228a04a081a19d801cf400810150302a0082e0b01c0400c1a80191400c880183280261400346028430302580b00105c0120680a40a000f0183c080451aa0834510161c08316960004a85262a0240e05602c020852581420c0509400c8cc50205f000088b09ca04cc18206054029028120588006202541812a14082e0a022400f012006880950604a85020b80088b14044801e02010150088b1404480c0a800f010080a8003c0b0160020b80088b140448801c200f010c0509000c4208547114100822d841140ba04610c120060c120680a40a00e09200688003c0c21823810488244d2054820854581420088b0a00983010318180a80191003060c0a8400d1240a90044585004c180818c0c05400c8801830807214540418150001e00101520018804116309111042a2c0a1060206303015003220060c1481401c125011220060c6020630302280260302a004054801a2501110c040c606045004c060540080a8003c08006205c121c68101740801c120481a0c0815602c004170280068240d014814001e030781008a3541068a202c381062d2c010038404a85481c0ac0580410a4b02846628102f800044584e502262a00302a0148140902c610c100822d0409430950011160302a1602c0b02a05011220060d0038401e020481a029028038243014218102a00188404842024428a80b08700410a8b01c0080720302a004054001e05011108215060206303022802630860818150801a250111082150602063030228026308608201c851501060540007800411620244400310240d19c300c218128a8088215160380100e4060540080a8003c0c218238104a40a90410a8b02840111614013060206303015003220060c18150801a2481520088b0a00983010318180a8019100306100e428a808302a0003c00208b40031130604148140c0890481a0809100451a0208b400c18240d01481401c12062089454058438020854580e0040390181500202a000f0280888410a83010318181140131843040c0a8400d11015414044420854180818c0c08a0098465030605400078004116202444003100822c1481401c120481a33860184302c218238104a40a91605080222c280260c040c60602a0064400c18302a004054801a24003100822c60206303015003220060c1481401c1267440501541205480222c280260c040c60602a0064400c18080a9000c40208b180818c0c054044880183052050078080405401c122a8c0901540201c851501060540007801f8024c18100e09029028181120903458142280191603023010318180882150404880228d202889116040950620854711413082280382401e0205c1202e811843040c41101045a0060c14814801a21012218082c6040a30301584b02526800950620854711413082280382401e0205c1202e811843040c41101045a0060c6028404a831042a388a098411401c1200f0102e09017408c21820620880822d003062024410121029029000c440550222c08105c0003c00843004214200688003c0c21823810488244d2054820854581420088b0a00983010318180a80191003060c0a8400d1240a90044585004c180818c0c05400c8801830807214540418150001e00101520018804116309111042a2c0a1060206303015003220060c1481401c125011220060c6020630302280260302a004054801a2501110c040c606045004c060540080a8003c08006205c121c68101740801c120481a0210c18430470209481522c0a10044585004c180818c0c05400c880183060540080a90034480062010458c040c60602a0064400c182902803824ce880a02a8240a90044585004c180818c0c05400c88018301015200188041163010318180a80891003060a40a00f010080a80382455181202a8040390a2a020c0a8000f02c0a11400c8b0181180818c0c04410a809034042181014458430470209481522c0a10044585004c180818c0c05400c880183060540080a90034480062010458c040c60602a0064400c182902803824ce880a02a8240a90044585004c180818c0c05400c88018301015200188041163010318180a80891003060a40a00f010080a80382455181202a8040390a2a020c0a8000f003f0049830201c120520503022412068b0284500322c060460206303011042a0210c01882244581080a20809102020a04a83581420c0815603400c411010458240b014814b0182400d12c0e00612a05004c052050240b0040545004c10e282c0e01400c830302181808105c09e81171a04400c190154145c0490381581c0280190181503030218180800780170480417005205101540003c07020c260e02081a120702001e0104292c0a10a001a30142500323314089ca040f8a0660c11c681098a2030205260c08302a0148140902c400311c083098a800c411280068302a0148140b82438d0210154060284302054003108090840488445813810613160098a800c411280068302a0148140b82438d02101540602843020540031040414404841014405f002c0680041165000d062088c0815003060a40a400d1101540202880b824052052001899d801ce480581422c0e00170484458120288831044041168018305205200688202882085205c1211160480a220c41101045a0060c14814801a2080a2080910404848e8a0820b800078004458101441012204041480a220c411060540210a01086001c1200a0600505009506b028418102ac0680188220208b0481602902960304801a2581c00c2540a00980a40a048160080a8a009821c50581c02801906060430301020b813d022e340880183202a828b80920702b0380500320302a06060430301000f002e090082e00a40a202a8000780e04184c1c041034240e04003c0208525814214003460284a0064662811394081f140cc18238d021314406040a4c18106054029028120588006238106131500188225000d060540290281704871a04202a80c05086040a800621012108091088b027020c262c0131500188225000d060540290281704871a04202a80c05086040a8006208082880908202880be00580d000822ca001a0c41118102a0060c14814801a2202a8040510170480a40a4003133b0039c900b0284581c002e09088b02405110620880822d003060a40a400d1040510410a40b824222c0901444188220208b400c18290290034410144101220809091d14104170000f00088b0202882024408082901444188220c0a8042140210c00382400a1200a06002850a2a02c21c01042a2c0700201c80c0a8010150007814044420854180818c0c08a0098c21820605420068880aa0a02221042a0c040c606045004c232818302a0003c00208b10122200188041160a40a00e090240d19c300c2181610c11c082520548b02840111614013060206303015003220060c181500202a400d1200188041163010318180a80191003060a40a00e0933a20280aa0902a40111614013060206303015003220060c0405480062010458c040c60602a0224400c182902803c040202a00e0915460480aa0100e428a808302a0003c00fc01260c0807048148140c0890481a2c0a11400c8b0181180818c0c04410a820244011469116058430470209481522c0a10044585004c180818c0c05400c880183060540080a90034480062010458c040c60602a0064400c182902803824ce880a02a8240a90044585004c180818c0c05400c88018301015200188041163010318180a80891003060a40a00f010080a80382455181202a8040390a2a020c0a8000f003f0049830201c120520503022412068b0284500322c060460206303011042a111604202882024408082808a3488b0201c1200a06040414028280228d222c0807048014240140c0808280285010860040b002048b08228404880222c4103420060c1481401c1200f012880b0e04184c54041034240e05602c020852581420c050840484a00646628102f8006040a0222c27281330608038240a40a0481611160480a2244581481520088b1040d03010318180a80891003060a40a00e090078081205840511080a20809102020a101441012204041500306c208a00f010240d01481400a1400509200689000c40902c280260809106040ab01600a688ec06806040a0902c4003120060d040d006e03381242c0a110034420244400312c0580412265228c400d1140130404888006228a241401306122421c50580c12081a1400c880183048162006884048830142574106c0580602064fc00a62c0101445602c00902c202a80c05086040a800620808288090820288ce180020b800078145c04d2288074522820c8c3e0003a85262a0012a0ca2a800e0a2610c10821516070082068400c194013060604801a251701348a201d148a083230f8000ea1498a8004a8307051308608201c85150141034240e04410a8b0380280260c0c08003c044581500321014442028820244400311315012070204170104290c0509000c420242500322ab00898a8090381104292c0e00082e03014240031080909400c8cc502660c1188a300dc06902854522120060d040d006e03025429c083098a803014240031080908440d8ce180262c01014442020a0902c1818082f800a2a020be0041034240e05400c8a02221048988215160380100e4000f0308608a009851501610c12081a120702100e4000f0082151607005004c1818102f801400c8a022218081a3a08b1d1414fc009012220018812058ce180222c0901445842847020c262c0131501003068206804816101540602843020540031040414404841014401116007048014240202a08082805030188220c0a8200a40210a008122401096705002f0401781000418000a08002840040c),
  (0x62931a2b862b0d16301a0a1808080808080ff, 0x1003440417050032000780040580903200f022808886040a4c181052060290301206401e04501110310441815030205000f00080b08029040109080a2080911000c4801a2020b80240c8148181014410122200188003c040109042180210a002824a3a0251d01007050014280140a00509200688082e0a0064000f00080b003c08a022218102930604120640a40c080a2080911000c40141251d010080b1003440a40c00e0a04051040488800620050a0050280142452089290c090042410860040b00204882f04017810002060020c00050400142),
  (0x62931a2b86494e1a301a0a1808080808080ff, 0x2430200418000a08002840040c),
  (0x62931a2b864a4e16301a0a1808080808080ff, 0x8430200418000a08002840040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25470000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x62931a2b864c4e0e301a0a1808080808080ff, 0x600552820a948424040320d82a03780094a80060a228026280191404448006210a2928089003c0480062430c10070292c70090381581c010154188a840aaa430e811003a0428a47084853181258e000c548861422800681804c80a2286112430c1240e0560700a022400e05007809000c4100e4298c0945404120580761103142a185414105412074581c0129500201c851501288a8037801404444a540202a8128700120582084c790a06801905a8a007a84780341c2500a1602908ac03142a900d00c50aa403438406082128a001a2d45003d423c01a0e128050b0148456018a1548068062855201a1c2030410945000d03d423c01a0e128050b01484561450240c50aa40342984294512062e20a0224500323215092c700b0380252a0129500201c8a0064400e136860359404ce180252880240b1000c480062400c1a18608038140c41243089024234428a451409080720108d00c1068407028006a40e0560700405505011200702803c040902c080722007080c50aa4034670c01c2121646205000d4b188037801484604a510250c081820d080e00902c400c18070281882412074581c012950080aa0100e428a04a80191000c44a1c02007404039100384062855201a33860094a204a181048161c2120e1018a63104b18803780148460060834203820060c0381404032052088282a10c34030301181a00c0c080c026a022400e052808880ec22515010481612950012058100e45011101d845538102084c50032058c44e101870a04670c00240b1000c4a00640310ab822290c30401c0a062092186810c30240511052088282a060680303021818090052080212425815819010154084b0202170501120070294044430301181a00c0c08003c040109042180210a0801d040511501110290440806480062080720282a003c0408428000f0240e0484b020c412400c1a801906060430301200a40405104048810105200a40210a08021240109080a20809102020a01c0a00a0a0050308029008428200849004242028820244080828070280141401414005062184481211a2145228a0484039008468060834203814003520702b0380202a82808900381401e020481604039100384062855201a338600e1090b231028006a58c401bc00a4230252881286040c106840700481620060c038140c4120903a2c0e0094a804055008072145025400c880062250e01003a0201c8801c203142a900d19c3004a510250c08240b0e10907080c53188258c401bc00a423003041a101c10030601c0a020190c0c04606803030200a060c0c1020288202440808280283084b020a0a8430d010042410860020b0010488370401b81000418000a08002840040c),
  (0x62931a2b8688ce1a301a0a1808080808080ff, 0x6a0820860504340000a10020c0005040040c),
  (0x62931a2b868a4d16301a0a1808080808080ff, 0x84302001410020c00081800142),
  (0x62931a2b868c4d0e301a0a1808080808080ff, 0x3850220060c90990b01c0080721401300c14804034202a81003a1400c8001e04b1c00821316c6001618106f000282a14044401c0c181810c0c048029020244080a22001894044401c0c181810c0c044048810144400310210c0003c040109042140050294b404a5a0200e060028300282400a0a400d100780814150a022200e060c0c08606022024440031002830003c010105400d1000781400c8a407006f000282a14044401c0c181810c0c0440488800620050604041402824040340b0c08210c00416040109010488370401b810001410020c00081800142),
  (0x6295161b462b0e1a301a0a1808080808080ff, 0x182400c0a05a022406052038000418000508005040040c),
  (0x6295161b862b0e16301a0a1808080808080ff, 0x16810000a1000a08010600040c),
  (0x6295161b86894e1a301a0a1808080808080ff, 0x1a82000418000508005040040c),
  (0x6295161b868a4e16301a0a1808080808080ff, 0x6a082406052038000418000508005040040c),
  (0x6295161b868c4e0e301a0a1808080808080ff, 0x6a082406052038000418000508005040040c),
  (0x62951a2b462a4e1a301a0a1808080808080ff, 0x28280140c00605005050018249e0a0cf0c043d040c340400418000508005040040c),
  (0x62951a2b86294e1a301a0a1808080808080ff, 0x2430200418000508005040040c),
  (0x62951a2b862a4e16301a0a1808080808080ff, 0x1c14000418000508005040040c),
  (0x6295261b462b0e16301a0a1808080808080ff, 0xe028000418000508005040040c),
  (0x6295261b86894e16301a0a1808080808080ff, 0x1a82000418000508005040040c),
  (0x6295262b262b0e16301a0a1808080808080ff, 0x2010902058080520081222010900a0a0080b1b540100a1265501230680402122010900a0a0080b00405808032100848102c002828040916d500402849954048c1a0460c08405102020acba0007e0802e81017c0000418000508005040040c),
  (0x6295262b46298e1a301a0a1808080808080ff, 0xc1200605080520081222010900a0a0050300182400c0a10084805050028180ba1000f08010244018240140c020488200d0202880222408082a782801740800418000508005040040c),
  (0x6295262b462a8e16301a0a1808080808080ff, 0x40390181480208b2022920099040a223004c18006a724403830201a0c10084a882a1443400b2280451200704821226903825105402289144340200e81882a0c0130402908026420229081444600983000d4e48807060440212a20a8510d0022890120588006200e0900683004054801a24003100078010068801a204a180c00340341880062000f00200d040212040b002048a88605c4204e2140710c00803a06009841c5051054388500808a401c127108128868040a22a20a820229040c0d84014c204818026007048c0206c20281007408154040290201094c54208042403418902a406052091605004c8a2181710c00228900812208034080a2040414014280141407e0802e81017c0000418000508005040040c),
  (0x6295262b462b0d16301a0a1808080808080ff, 0x40586150830a809855001144880183102a820068804058615080451200078100344001e005212008234608a880183481e000682820606205507912027a8033f001be0808e0a80c8224c02061c181052060102c04021204091790a004051014848800620050900504987404cba0007e0802e81017c0000418000508005040040c),
  (0x6295262b46494e1a301a0a1808080808080ff, 0x2430200418000508005040040c),
  (0x6295262b464a4e16301a0a1808080808080ff, 0x4430200418000508005040040c),
  (0x6295262b464c4e0e301a0a1808080808080ff, 0xc00682042608154040a22200e808072040c0cc020660142180068804241b81000a0c00e050cc605207020dc2006109232a831d1418006203009a72a030c22486182050520897010c3801a1c0384241c2500401d04084c0d02a068190088540a015012540282900c14480183400310282900495086112400c18803a040aa0708486003418040c6009806013050520803a0600983000d050520092a10c2248018310074081540e1090c0068300818c0130c0284c5a024f0502001881b81001c0a0d02a03308808854c002a30081881540049500a0a40500a8182890030601c0a40031030849000c4103030d0323000a8c02063000d0d02a0110a81402a024a8050520182890030601c0a1800698050803814800620d02a03308808854c002a012540282901402a060a2400c198040c0381480062061091c0d01000c410303102a8080424402902014810084802830663020dc20112c08082453150998a84cc5425c25013150998a84b84a006860408064b8884dd440640b101b8400442a401320092a040212200e800e050100c8a140670a01384809c2014c0206c4460430e001804d6110ab08c4700e0040390c0284b088c18888907121c03800da20401320308c0e060270848384a03001a0401d04084c0807208052040aa022581430892186081414884070600340092a040aa0060830505220060c201c860142300818c00340381409430081818308c00806420109010580082441842400a0c0401a03704040290020911008480505002818861a00401a01804c1842408034010580082440c0260c212081818805200412220109100848028300c1060a0a4112c0837040402120141400a062186810c30210144080828368101bc0000418000508005040040c),
  (0x6295262b86298e16301a0a1808080808080ff, 0xc00680605420068812068c845020e283c0e00e068070301491c002e811d0a800ba04048160b1405908a0c0068381808302a0082e096a804b4c010592058340921a0400d11c0c0458a802c50105c0a0302a005068702051800698040c838a00bc1006208a48a0840aa002285400c1bc0e0062a0270340059060240b058a80e01c010288b201c1844143000d162a00240b0201c8c002a18006b001a1900e0f0380640380c003440a22c8070600150c0130838a0f038018aa00240b058a8070340102a8048b1058a802c1c0381a00b1440164184206c791400c5404174080902c162a0380701908247030110288a0a1c1a5481da840e11050c003481e06f038018a8082c830120582c540700e0081445900e0c220a18006bc0e01c038020511640380c003460098c220a162a0040391800543000d600343201c1e07002c510059061081b1e4500e01c0640381c0c0440a2282870611050c003481e06f038020e281c0d00e06022055009162252e0058a80100e4600150c0035800d0c8070781c00b1440120582c54004816040391800543000d600343201c1e0700c807018006881445e0700e01c010288b201c06001a3004c6110501aa086a3022c540080723000a86001ac0068640383c0e0058a200b20c79140380701900e07030110288a0a1c1844143000d20781b201c062a80068a2059060240b058a8006a82600340c0130838a0f0380381a01c0c0440aa0122c41a842bc0e0062a027034018006b80608164180902c162a038070040a22c8070611053c8a00280e8e018205c0a3201c0120582c540381a0081540201c8d0f00b81a00b150040aa00902c0807232a08862a02e01c0048160b070124580200e808072303c0a58a802c1c0381a00b144012058315016d03072a18062a02e01c0048160b070124580200e8080720b1500583800902c18a808501d0e0680c807010288b2a1806a10a1407418a8082e050120582c540700e0380609900e0703406403808144458a802c1c0048160c5404280e870340640380814446a10a068a46f4004b150058380703401628802c831c03800b814160700240b058380100e4700c13201c0e0680c8070102888b150058380703401628802c8306001af22800a03a0c5404e06803000d700c102e050164180902c162a038070040a22c8070611053001a0840d8f038018a809c0d006001ae0182059060240b058a80e01c010288b201c184414c8070162880b07001205831501700e0248b00401d0100e4607817c0e0058a80e01c0700c13201c0e06802c510048160c5405b40c1f0380162a0380701c0304c8070381a00b144016418e01c008072380609900e07034064038081445c0380200e8160e0040391c0304c8070381a00b1440164183508560781703c0a58a802c1c0381a00b144012058315016d0304b1500583800902c18a808501d0e0680c8070102888d4215bd0012c540160e01c0d0058a200b20c6b50072a181900e02c510160e00240b062a0231409700e0248b00401d0100e4700e0040391c0304c8070381a03201c040a22e01c005c0a0b0380120582c1c008072380609900e07034064038081445ad401e01c0100740b0700201c8e0182640381c0d0058a200b20c654300c0035e45001407418a809c0d006001ae018205c0a02c830120582c540700e0081445900e0c220a600341081b12970060103640381c0d00e06022c510160c0b201c0170602c540162808c003440aa00902c0807200a0c881e06c845060034107140e06807030118006881540245880b814640381c0d00e06022c510160c082c83018822d3a00962a00240b0201c8c002a600343201c1e45007034038180881444188220bc1001142a40e0524700103030605400078082c90703403812401a2908049804a8320e2838060817060921a04914120060cc028460103160d0008a1458a020b824102a80105c0003c0f0380210361071400d50470340200250c0035800d070301162a02483812070292380081818302a058340e8502762800b14400450a2c18104816200188e0602923801802618040d800d08018308181a00688e06023004c30081b001a1207029238008181800780e0602e00c8160e00c0130c0206c0068481c0a48e0124580200e808072040c0c003c0e8540762800240b1800d080183300818c013020606801a2481c08803a0201c8801836003418040c6009810303000f0200189003443004c400310b0680082e0001e038180b001a118a24ec500562810240b080094903811007404039020606001e0400310240b10030602285102888302a0188222014810084a48a1048b0201e080205800784003c040ba0405d023a150058302c0f02c914208154048b020417000f0800780803c10001e0100848210c00816008428042180102c0108500222201112080520044480842802048880424028280140c160d0240e04808a420511020b80240d0800940902c300a1208909000c49038108072200188120581030306054000780583020b8140605400a0d01882290381102888803a0201c810303000f0200188120580c0a80620888052040212c2e0249140a0060d2450801e0800f010210c0081609038108072040c0c003c080062068520342310822692281400c1a48a1040a220c41100f040078081086000a120204880285048b022010900a0a005030583020ba04080a20088902020a00418000508005040040c),
  (0x6295262b86494e16301a0a1808080808080ff, 0x2430200418000508005040040c),
  (0x6295262b8688ce16301a0a1808080808080ff, 0x6a082086050434000418000508005040040c),
  (0x6295262b86894d16301a0a1808080808080ff, 0x2430200418000508005040040c),
  (0x6295262b868c4b0e301a0a1808080808080ff, 0x5060028280141401214009090028300141400a0a0090a0048484021208430010580082441b82000418000508005040040c),
  (0x6295263346294e1a301a0a1808080808080ff, 0x1c14000418000508005040040c),
  (0x62952633462a4e16301a0a1808080808080ff, 0x4430200418000508005040040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26985000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x6295263386294e16301a0a1808080808080ff, 0x7424421a680422a8a22a808489b20149c034092320160d0018054082e080183300a11001284029001e086422103c091d890006a810842a248681200c8823a028f0003c281000c402164122c0831204189400c488062480102c0081220141402058010244014288006201141840911c038092304162280b0680808a4103033000594082803c104004a100848240b0210a4090344003100859048b020c4a006244002850189200c4810204880505004506e01c04803238060420488020a401042946810a340400418000508005040040c),
  (0x6299161b262b0e1a301a0a1808080808080ff, 0x101420808184040c402882010505e0403f04017c009c0a04e0c024060520380004180010300050400142),
  (0x6299161b462a8e1a301a0a1808080808080ff, 0xc12006050050300182401414080a104040c4020a101420808188041410068040b002048b2e800178100fc1005f0024060520380000a1000a08010600040c),
  (0x6299161b464a4e1a301a0a1808080808080ff, 0x6e082406052038000418000a08002840040c),
  (0x6299161b86298e1a301a0a1808080808080ff, 0x8890044440c4a006244007840044480222200f080210c00816004091591012c890060680b2280590c02406052038000418000508005040040c),
  (0x6299161b862a8e16301a0a1808080808080ff, 0x405082020610103100a20804142028410103080818805104020a01c1200a0600505160700101420808184040c4028820105581c00070480281800a120050a0405082020610103100a20804142028410103100828050506060210142080818804140142400a14020580210c0081220bc1005e0424060520380000a1000a08010600040c),
  (0x6299161b862b0d16301a0a1808080808080ff, 0x402882010508081880510202842014410082a406080281401412581c00805104020a9018200a050028500142410103100a22001884028820105080818050280282430301100a2080414202060140a0050a00284810860040b002048b2f001974000bc1005e0424060520380000a1000a08010600040c),
  (0x6299161b86494e1a301a0a1808080808080ff, 0x110c0a4060520380000a1000a08010600040c),
  (0x6299161b864a4e16301a0a1808080808080ff, 0x6e0824060520380001410020c00081800142),
  (0x6299161b864c4e0e301a0a1808080808080ff, 0x101420808184040c4028820105385020405082020610103100a20804144028820105080a10804142020601c0a00a0a0050304028820105080a10804142020601c0a00a0a0028280141870a04052088282a01085008430100a208041420206201441008284040c0141404032300a42101c010860020b001048a582812c3000dc1006e0424060520380000a1000a08010600040c),
  (0x6299161b8688ce1a301a0a1808080808080ff, 0x12430000418000508005040040c),
  (0x6299161b868a4d16301a0a1808080808080ff, 0x6e082406052038000418000508005040040c),
  (0x6299161b868c4d0e301a0a1808080808080ff, 0x10142080818805102020620105080a104040c4020a1014208081880414080680843001058008245e3401f4a00e6e003368001b8200dc08385022406052038000418000508005040040c),
  (0x62991a1b462a4e1a301a0a1808080808080ff, 0x102c0081220409101054008225d34000f41030d022406052038000418000508005040040c),
  (0x62991a1b86294e1a301a0a1808080808080ff, 0x42180102c01085000c0a00a0a0210c00816000c127850158682003c1000c0a00a0a100131e1281f2a00b0d02280191203403014418101808291000c420242080a12c880964280b2300590c02406052038000418000508005040040c),
  (0x62991a1b862a4e16301a0a1808080808080ff, 0x1c14000418000508005040040c),
  (0x62991a2b262a4e1a301a0a1808080808080ff, 0xa0a00503001814014140060903b040c3408002060020c00028400282),
  (0x62991a2b8628ce1a301a0a1808080808080ff, 0x141400a060030480281800c0a410c10030480181400c0a00a0a00503164408a022410122040510041061010530d022c880964280b2300590c02086050434000418000508005040040c),
  (0x62991a2b862a4d16301a0a1808080808080ff, 0x1c14000418000508005040040c),
  (0x6299261b262b0e16301a0a1808080808080ff, 0x210a80685010954010162505402122a94150580451001306001698a824e04104040c600160b22801a14007049315049ca804e021220148180260448901a14007048082e007085381019081a040aa010305445212201c040aa010305020b804245482890109545f04044245416450941502103220099006850414482082a007048082e09c082180250c002c0405810103400310c002c2020608032040190080b0038240140c00a0a308828c2a803000b20a24106911282a041054059140080b0174403000b01a140105c1000c4be08097e00662a08174049c082480c10050500142800a1205914270048840c8802642012500d0a00382408a83081a2032a04212a80417000a0a0080b060016101030591400d0a0174040202c40031250540181063000b00a0a04040c100640b22801a1402e80804058800624a0a803020c600160141408081802850014248807002058010244178404145001a1202e88017404221a4300d22201c0c020a04170180058102c13808470203102a8040c14804943004a3008282e809381042055000e0901c291100e060105020b80c002c840d004091038429051200282800a1401016200188202846014405e0402c8a0068500b22801a1402e8093810488070020b8007049874080dc11442251051200282800a140101620018820284b008a4e028270208202063004a0848aaf82021b82271c0130082b088a0174049c082020b8007048202060842a580452701413810410103180250424557c1010dc1138e00980415844500b22801a14005050014284004c05e04010244402902010907e0802e81017c009c0a04e0c024060520380004180010300028400282),
  (0x6299261b46298e1a301a0a1808080808080ff, 0xa0a005030018140141400a06003028202840222208081805050028181010300605080520402120141400a060030282020680062011110030480281808034100848102c008122cba0005d022406052038000418000508005040040c),
  (0x6299261b462a8e16301a0a1808080808080ff, 0x2c8208820a86014408081b6a803282a02111551054030290c020a6014418005880425e44040ca812088a903149e45008026400d0604245564084b20821800598051048ac00d4a030aa02882a040aa0103054b6016c82080895060144060522882a00895020550081828c0128c02884004c410250300548289020148100848350449f8010b2280451224068020206800620101500704964104601444805104040d000c408034300a2040c14082e03000b480d0006830800980202a08081a0018810068040b01008481024597400014140050a03f040174080be00590c024060520380004180010300028400282),
  (0x6299261b462b0d16301a0a1808080808080ff, 0x32e800178200ba0405f0024060520380004180010300028400282),
  (0x6299261b46494e1a301a0a1808080808080ff, 0x6e0824060520380004180010300028400282),
  (0x6299261b464a4e16301a0a1808080808080ff, 0x8860520302901c00650803281019404004180010300028400282),
  (0x6299261b464c4e0e301a0a1808080808080ff, 0x7029000c4101424b04102829134680024a84c1a81c0d000381480062080a1100130e3810060a205052102910600164004c08081a00188038140c21200a060050501b8400dc20185018815400495040a44180059001312c084960824b00901804c128601010302215028290038140c21200a060200d008854024a82082a0282900c1068006200e0501820c141480c21210288902910206883000b40031007028800980140c00a0a0370800c0260a0a406109081444814881034418005807028800980140c0401a32681020206103051820981122d81444703404013210291080098103440715018502440a22a00aa490a8009224820a80a0a4061110110a80c1443000b00e0504040c038141010340031007029000c4101424b0410282916c9001030505a08807029000c4101424b0410282916c900cca2060512185024168220da2006e100370806140620550012542009908148810344180059001312c08406013400310405092c1049601205052007028184240140c00a0a0308c0202841010300505258109080a406013061090085c0141488006200505040508c02880dc1006e04258109080a406013061090085c01410a10305400310405092c084708484202901804c1842441448300829805106009480062080a12582081402a0803408182807028028284004c080818028281b8200dc08100a4080424206881030518005807028034288006200a0a0028282020604032061180815400491209430048161029102068802170180058070282020604032200260050300141808034300a22101c00416020109010488368101bc00960a04b0c024060520380004180010300028400282),
  (0x6299261b86298e16301a0a1808080808080ff, 0x8a34896a026543032a1080d50882242011429051208a348ca8424142902f040050680c4114b50101aa110448492284160c0905121040c83000b300a20310441890202285200261001301a14840c5220a281806900d5080b8240620882e0c0583408224201142980414c02883000b060540105c1840d049068610252089088009802285020b80302a018822201481008480782003c0801e02480b00210c00444880062080a1248a0924504901820050a005050014244004c0354220a148181500b83005e08208909245082c18120a240312041206882064200260302a06001660144011428105c003c0801e0800f012405800444880062080a1248a09245040c0a80141a008a0c03c1001e020050a00889002828101030050908042410860040b002048a406052038000418000508005040040c),
  (0x6299261b86494e16301a0a1808080808080ff, 0x6e0824060520380004180010300028400282),
  (0x6299261b8688ce16301a0a1808080808080ff, 0x12430000418000508005040040c),
  (0x6299261b86894d16301a0a1808080808080ff, 0x6e082406052038000418000508005040040c),
  (0x6299261b868c4b0e301a0a1808080808080ff, 0xa0c005050028300242401214080a104040c0141400a0a0090a04040c0242420109042180082c0041220dc0400f023168119b800cda0006e082406052038000418000508005040040c),
  (0x6299262b262a8e16301a0a1808080808080ff, 0xe0280000a1000a08010600040c),
  (0x6299262b262b0d16301a0a1808080808080ff, 0xe0280004180010300028400282),
  (0x6299262b462a8d16301a0a1808080808080ff, 0xe0280000a1000a08010600040c),
  (0x6299262b4648ce1a301a0a1808080808080ff, 0x380a020860504340000a1000a08010600040c),
  (0x6299262b464a4d16301a0a1808080808080ff, 0x4430200418000a08002840040c),
  (0x6299262b464c4d0e301a0a1808080808080ff, 0xe0280000a1000a08010600040c),
  (0x6299262b86298d16301a0a1808080808080ff, 0xe028000418000508005040040c),
  (0x6299262b8648ce16301a0a1808080808080ff, 0xe0280000a1000a08010600040c),
  (0x6299262b86494d16301a0a1808080808080ff, 0xe0280000a1000a08010600040c),
  (0x6299262b864c4b0e301a0a1808080808080ff, 0xe0280000a1000a08010600040c),
  (0x6299262b8688cd16301a0a1808080808080ff, 0xe028000418000508005040040c),
  (0x62992633262a4e16301a0a1808080808080ff, 0x44302002060020c00050400142),
  (0x62992633462a4d16301a0a1808080808080ff, 0x4430200418000508005040040c),
  (0x629926338628ce16301a0a1808080808080ff, 0x28d022086050434000418000508005040040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x6299263386294d16301a0a1808080808080ff, 0x210c0108500141204214005029000c48006201141a00709000c4001e008121040910014280141200a05200188204848006200a090409080450600a14100848210c00816004091042180210a0028240842800a05200188045060141200a052001880450620109042180102c008122040910050a0409100414802085790a0146810a340400418000508005040040c),
  (0x62992a1b462a4e16301a0a1808080808080ff, 0x816004091020488082a0041120f41030e04186810c3c00b2140590c024060520380004180010300028400282),
  (0x62992a1b86294e16301a0a1808080808080ff, 0xc388061a402082a00704980458480744a0a80c0425d1440e9a0020a848315401e1400f48030e08007048c388092144401322d16000c2a8f21404b4a0008590c38802045230d201041501e14001c12020b8008591000c461c4010229186900820a80b0a8200868240b0082e00216400e09200188c041461c4020a24187100c34806024879140008590820a861c4010229186900820a80f0a0020b8080128042c88006200e09187101242880216420a24081149004c8e022818288987041e54011658180e0903c280c38802045200e092001884009492144401320c002c0c02a0603430105100130c34109228249150248e00189020c4a006244005050014286024820a24080128800989415038104aa01c0c3820f2a0080e09187100c3480a002a20086807048c38203000b4a0a8180829000c404170200260180d0c34109228249150248e00189100c48100a0a002850081600843002048a40608c388092144010b2180828600164144820a282001881e04801c120780a0d1604c3810922a0491c0008a0d004c80c4a006244002850189200c4810204880503001424014140105204040c0410a61a0430f0024060520380000a10010300106000282),
  (0x62992a2b262a4e16301a0a1808080808080ff, 0x816004091020488082a004112f214030e04186810c3c00000a1000a08010600040c),
  (0x62992a2b462a4d16301a0a1808080808080ff, 0x102c008122020a802048808225d3400f214030e04186808c3c0000418000a08002840040c),
  (0x62992a2b8628ce16301a0a1808080808080ff, 0x187100828a04144430d200050500281801c1230105187100402164144820a28200991442146020a00e09005050800989238030d04008a900142461c4030d20007048a280aa210a10085a5a440181505140928a80a18448c3820f01c030105187100828908026451085218448402160c0a828084904150c041401c1200a0a100131e3401f2a00c91c01868200454800a1202058010244201c8821c00104184051165405922a0491c0008a9001424b2a02c9150248e000454800a1202058010245e3401040b00050a007048c38100208340031200189010e8a8442028468390280d5400c488062a8288428120680c41110229208509000c461c4070130040414402168006230105007049010e8a84420720501aa80189100c55006208881149042848006230e20200991442142010b0481a1808280382401414080a20050302020a022a428a84140520a0212922a0491c01868200142480874542210142341c81406aa006244031541442140903406208805050408a48214230e20380980a2a105014828084a48a812470061a080808288042c045486020a00e0900284804106020a2042180102c01085061a0430f0020860504340000a1000a08010600040c),
  (0x62992a2b86294d16301a0a1808080808080ff, 0x24302000a1000a08010600040c),
  (0x62a3261b45898e1a301a0a1808080808080ff, 0x6090030281a808004180010300028400282),
  (0x62a3261b458a8e16301a0a1808080808080ff, 0x3f0001a8200d40806a022406052038000418000a08002840040c),
  (0x62a3261b85898e16301a0a1808080808080ff, 0x6a0424060520380004180010300028400282),
  (0x62a3261b868b0b0e301a0a1808080808080ff, 0xfc00480d01814041c8400e4100720424060520380000a10010300106000282),
  (0x62a3262b25898e1a301a0a1808080808080ff, 0x1f40000418000a08002840040c),
  (0x62a3262b258a8e16301a0a1808080808080ff, 0x1f40000418000a08002840040c),
  (0x62a3262b458a8d16301a0a1808080808080ff, 0x1f400000a1000a08010600040c),
  (0x62a3262b85498e16301a0a1808080808080ff, 0x10054080222201480050a10044440212201090050a005030c0a8082064080a20088902020af0181f80e043f0001f400000a1000a08010600040c),
  (0x62a3262b85898d16301a0a1808080808080ff, 0x1005408022220148200888804250f404801a2000f018140403c1001e044003100780810860401110050a21e80820288022240808283f0001f400004180005080081800282),
  (0x62a3262b864b0b0e301a0a1808080808080ff, 0x1f80000418000a08002840040c),
  (0x62a3263315898e1a301a0a1808080808080ff, 0x90302000a10020c0005040040c),
  (0x62a32633158a8e16301a0a1808080808080ff, 0x9030200418000a08002840040c),
  (0x62a3263325894e1a301a0a1808080808080ff, 0x141400a060030481b8200dc084e5012768001bc0000418000a08002840040c),
  (0x62a32633258a4e16301a0a1808080808080ff, 0x4430200418000a08002840040c),
  (0x62a32633262b0e0e301a0a1808080808080ff, 0x8830200418000a08002840040c),
  (0x62a326334588ce1a301a0a1808080808080ff, 0x182400c0a06a0220860504340002060020c00050400142),
  (0x62a32633458a4d16301a0a1808080808080ff, 0x44302001410020c00081800142),
  (0x62a3263384c94e1a301a0a1808080808080ff, 0x128404000a10020c0005040040c),
  (0x62a3263385298e16301a0a1808080808080ff, 0x124404000a10020c0005040040c),
  (0x62a3263385494e16301a0a1808080808080ff, 0x802a008430200889004444029008428100848370401b81000418000a08002840040c),
  (0x62a326338588ce16301a0a1808080808080ff, 0x6a042086050434000206000a080106000142),
  (0x62a3263385894d16301a0a1808080808080ff, 0x805204021240150100849004440282400a124ad010370401b81000418000a08002840040c),
  (0x62a32633862b0b0e301a0a1808080808080ff, 0x8830200206000a080106000142),
  (0x62a32a1b45894e1a301a0a1808080808080ff, 0x182400c0a06a022406052038000418000508005040040c),
  (0x62a32a1b458a4e16301a0a1808080808080ff, 0x368101a8200d40806a022406052038000418000508005040040c),
  (0x62a32a1b462b0e0e301a0a1808080808080ff, 0x220c0a406052038000418000508005040040c),
  (0x62a32a1b85894e16301a0a1808080808080ff, 0x6a042406052038000418000508005040040c),
  (0x62a32a1b86894e0e301a0a1808080808080ff, 0x6a082406052038000418000508005040040c),
  (0x62a32a2b15898e1a301a0a1808080808080ff, 0x9030200418000508005040040c),
  (0x62a32a2b158a8e16301a0a1808080808080ff, 0x9030200418000508005040040c),
  (0x62a32a2b25894e1a301a0a1808080808080ff, 0x2430200418000508005040040c),
  (0x62a32a2b258a4e16301a0a1808080808080ff, 0x2d0d016c280b63000b0c08586042060608032200a800822480222fa10080e0900284959404ea50006e082009900a8505005420284840d0820606100e42007801829010064001e0200a82d0d0148488a210a5b0a02d8c002c3020740910085a201c0a00a840509400c184039020606060a404019100540802222004a40132040c0c201c805428030520200c8003c080183510852d85002c3022004a200888082a004112fa10080e092b2809d4a000dc1006d04002850028280140c750c00100b0041500740908181802850802a0a4064521121a9405d4a00060a4212c0837041480c8a210a212c09004440e8120dc1006d0408042c80a12060a40050a008224028280140c750c0320604202881010556d000368101bc0000418000508005040040c),
  (0x62a32a2b262b0e0e301a0a1808080808080ff, 0x8830200418000508005040040c),
  (0x62a32a2b45298e1a301a0a1808080808080ff, 0xc1200605003028028280140c00609003028018140408900a0a005031e920110144011120404141740800418000508005040040c),
  (0x62a32a2b45494e1a301a0a1808080808080ff, 0x2430200418000508005040040c),
  (0x62a32a2b454a4e16301a0a1808080808080ff, 0x40111010540200d10c340a6102530c0218680042d008a24000f01004440415008034080a2040414014280141406e080368101bc0000418000508005040040c),
  (0x62a32a2b4588ce1a301a0a1808080808080ff, 0x182400c0a06a022086050434000418000508005040040c),
  (0x62a32a2b458a4d16301a0a1808080808080ff, 0x2d0d00bc300e31025b0a02d8c002c302801a2000f00200d0802a00208920088840510188488006200a090028494b404ada0006e080368101bc00000a1000a08010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x62a32a2b462a8e0e301a0a1808080808080ff, 0x8830200418000508005040040c),
  (0x62a32a2b462b0d0e301a0a1808080808080ff, 0x88302000a1000a08010600040c),
  (0x62a32a2b464a4e0e301a0a1808080808080ff, 0x3106081012a04093400c1a00689883040dc080404a81024d003060902c400d1030848014182004a202a4080129883040dc080050614005461290b2901620c083708080a904258153490710680042d0020a8400d12001881006808034000f039a403003440943006118007028014140403240031000780100684015001044900445cca000dc100401a000780802a00dc2006d102801a04021650015202848202540812602168400c183084900344001e020088a00688003c00803410025020254400944011101054008225cca000dc0800e05006850014140141400a063d8403cc3002004a620c1145044014185005459490220950185220dc205051228219188340a0068010b4101520003c040111010541004441006866501732801096041b820040935003408042c042d00c212400d11014240381401a1410025000780802220803400505008224028280140c7b0807986018830210144080828368101bc0000418000508005040040c),
  (0x62a32a2b84c94e1a301a0a1808080808080ff, 0x24302000a10020c0005040040c),
  (0x62a32a2b85298e16301a0a1808080808080ff, 0x85921400d0400f028580a90488606120289528a281455012410a8206408181840c0d000c4fc100d55013b0501d8300920a4491423b140098a104c18105c0a02f04005068b63005a1a00c0d214829040111200a81116041816001e0800f080078096c600923800141a101425246800ba04400d10240d098a80801832607020891020606822420141a1014248022240150222c08310241816001e1000f040078081086008428042180210a004444022245b180248e0020606921c026070130700201c8001e0400c1a081902060640111200a81004441702880062200888240d0174084c18105c0a00a0d16c60010303200888310241816001e0800f010210c08022200a14222c0840510044481010528580a021d12450882064500152001886061430309285221003c0201c85005420284831024003c04015010b2429060924148a0068400c19003c0a00a84c54001142a08191d8a004c1a028502931420170280bc100141a2d8c00206060b8140481a13150080a900bc10020b400a0d104488a414808181900444802a0a410a262a02801a1040c802285400c19003c0606904c1a02850294005498a100b81405e0800a0d16c600103032008888042d482144c540500342081900450a80183200780c0d209834050a052800a931420983020b81405e0800a0d16c600103032008883102440094445810605800782003c04084300421400888804448801a2000f01454052414892181491c0040c0ca00a84015041032288828170280ba04222c088042c80a12800620481a0310241816001e0800f01040510108600222408082802850028280140c762802081900512a4c508260c082e0500506810303080a218140c60690a41482628413060417028a00680141a20060c20606a844241429248a1098a024c540500340811490448402834400c1a0070880a9010303048162001882020a101445b50040a24c400944458105e082d8c001816001e0800f0800780804448a410a262a02801a1040c802285400c19003c0606904c1a02850294005498a104c18105c0a02f04005068b6300222c0840c0c1816001e0800f01080128014280222400a0a0404140281840111042140102a00811200418000508005040040c),
  (0x62a32a2b85494e16301a0a1808080808080ff, 0x2430200418000508005040040c),
  (0x62a32a2b8588ce16301a0a1808080808080ff, 0x6a042086050434000418000508005040040c),
  (0x62a32a2b85894d16301a0a1808080808080ff, 0x24302000a1000a08010600040c),
  (0x62a32a2b86298e0e301a0a1808080808080ff, 0x8830200418000508005040040c),
  (0x62a32a2b862b0b0e301a0a1808080808080ff, 0x88302000a1000a08010600040c),
  (0x62a32a2b86494e0e301a0a1808080808080ff, 0x2430200418000508005040040c),
  (0x62a32a2b8688ce0e301a0a1808080808080ff, 0x1a82000418000508005040040c),
  (0x62a32a2b86894d0e301a0a1808080808080ff, 0x24302000a1000a08010600040c),
  (0x62a32a2b868a4b0e301a0a1808080808080ff, 0x90a0048480141801212005050048500242400a0c009090028288022208428010540082241b82000418000508005040040c),
  (0x62a32a3315894e1a301a0a1808080808080ff, 0x9030200418000508005040040c),
  (0x62a32a33158a4e16301a0a1808080808080ff, 0x9030200418000508005040040c),
  (0x62a32a3345294e1a301a0a1808080808080ff, 0x609003028081500408900a0a0050300182400c0a020448050500281810244010520082146340400418000508005040040c),
  (0x62a32a33462a4e0e301a0a1808080808080ff, 0x8830200418000508005040040c),
  (0x62a32a3385294e16301a0a1808080808080ff, 0x240b00341880062200a8002848400940228308181840c1463c00900647624029060548340021640812200078088b020c4810625003124018910800620114183d0201e900a8450520d0040c15047029006418f00208e806041492380010b210054020488001e0222c0831204189400c49006244006830014240140c00a0a3b8203d83000902c00d06200188802a000a1210025008a0c042c8001e0222c0831280189200c4880624081022402818ec1804803229060420488020a4010428c68106340400418000508005040040c),
  (0x62a32a3386294e0e301a0a1808080808080ff, 0x6140400418000508005040040c),
  (0x62a32a4b15898e16301a0a1808080808080ff, 0x9030200418000508005040040c),
  (0x62a32a4b25894e16301a0a1808080808080ff, 0x4052020212401500808490044401424aca0206e081005408022210109200a8100444202120402c282808070480282840150080848050501012600a1256501037040041480208556d000368101bc0000418000508005040040c),
  (0x62a32a4b45298e16301a0a1808080808080ff, 0x2830200418000508005040040c),
  (0x62a32a4b45494e16301a0a1808080808080ff, 0x40520202124015008084900444014280141406e080368101bc0000418000508005040040c),
  (0x62a32a4b4588ce16301a0a1808080808080ff, 0x3681104302821a006a080350201a80800418000508005040040c),
  (0x62a32a4b45894d16301a0a1808080808080ff, 0x2029010109200a80404248022200a1200a092968095b4007140806e080368101bc0000418000508005040040c),
  (0x62a32a4b462b0b0e301a0a1808080808080ff, 0x8830200418000508005040040c),
  (0x62a32a4b84c94e16301a0a1808080808080ff, 0x40150080849004441b8200de00430d0161204042c8001e02828080782003c0408430042180210a00844840150080849004441b8200de00430d0161204042c8001e0282808210c010860042242c2480070480341800a120050a100540202124011106e080378010c34058481010b2000780a0a0201e0800f010210c010850042242c244002850028280140c200a8040424802220dc10430d000859003c1001e02000f00210c0202900842808084900444014280da042c240941404802a00843020088840424028280140c010520108900410a000a10020c0005040040c),
  (0x62a32a4b86894b0e301a0a1808080808080ff, 0x1214009090028280242800a0c080a40404248022208428080a40404248022204034010520082141b82000418000508005040040c),
  (0x62a3321b15898e1a301a0a1808080808080ff, 0x90302000a1000a08010600040c),
  (0x62a3321b158a8e16301a0a1808080808080ff, 0x90302000a1000a08010600040c),
  (0x62a3321b25894e1a301a0a1808080808080ff, 0x141400a060050300182400c0a6c0412406080182400c0a00a0a00302802818d80820105204040c0410a0de006c0c024060520380000a1000a08010600040c),
  (0x62a3321b258a4e16301a0a1808080808080ff, 0x6d043202c0428900141400d060085a1100a42144800a0a006830042d010305200a81004441b410c80b0200d80851200282801a0c02a14036821901602144800a0a006830042d08805210a24005050034180216808182900540802220da2006e101005408022201414005090368099c141fa04086e083601080c14890160400310405081a4500216806d10037081901600da2002a14018291202c001c124003104050931504d8a80030520085a0a002605428480b0007049000c410142081a2040c14b0122d8090181a40c0d2084b021034410a240200c820206800624043a2485204c290024b0079408370801b5023034803042840c140e8122105413084b202c1b012088070200a81004441b8200da080050a00505040098060a4010b40150a0428909016000e090050500805880062005090405081a4508026412032080928206880216802a142405800382480062080a1262a09b150001c12080818210a80a850103050124880c25404922214486d440698c201b8200da080050a0050504009840111010540082241b4080de006c0c024060520380001410020c0002840040c),
  (0x62a3321b262b0e0e301a0a1808080808080ff, 0x88302000a1000a08010600040c),
  (0x62a3321b45298e1a301a0a1808080808080ff, 0x36e005b70021740490160011122001882028400c0a00a0a080130028280140c006090405080181401414100261004440815004089766007ba003f9001aba0005d022406052038000418000508005040040c),
  (0x62a3321b45494e1a301a0a1808080808080ff, 0xa0a005030018240141400a06003048802a04011106e080b7021203040141400a06003048018244015000a0a1004441b8202dc08080818082900410aada0006f0024060520380001410020c0002840040c),
  (0x62a3321b454a4e16301a0a1808080808080ff, 0x200a8008224802220141406e080368101bc00960a04b0c024060520380001410020c0002840040c),
  (0x62a3321b4588ce1a301a0a1808080808080ff, 0x124300000a10010300106000282),
  (0x62a3321b458a4d16301a0a1808080808080ff, 0x2b68001b8200da0406f002406052038000418000a08002840040c),
  (0x62a3321b462a8e0e301a0a1808080808080ff, 0x220c0a4060520380001410020c0002840040c),
  (0x62a3321b462b0d0e301a0a1808080808080ff, 0x88302000a1000a08010600040c),
  (0x62a3321b464a4e0e301a0a1808080808080ff, 0x50500281821448010b41004441846009430010b4002830802a00140c0401a02c2901b404481a406e08350109202c080062080a110152080a12dc280185822ca4201012a540916a0480085a12034040111022150841501842450013010b4009244080644015010522040d1042890900a208081a00188100680dc0800e050068500141401414100260028300281800a0a061091206901b820d4042010b4240581000c41014206e040202540381401a14005050050504009840111010540082241b4080de006a0c024060520380001410020c00081800142),
  (0x62a3321b84c94e1a301a0a1808080808080ff, 0x28280140c00609005030018149018200609003028018140141400a061005401b820962044212204040c041480422401042a588092c140962804b0c024060520380000a10020c0005040040c),
  (0x62a3321b85298e16301a0a1808080808080ff, 0x16861070d4008b84b4a109855088844a06204a88129050a420c5249141008a1460690241a412096185404082d00b830222c082f0416c600dc180081828105a00450a0283441121040c14802224015036e004c0d2048348821a410125208909247000b830062048904b0c220a0d0a4260d01401482060a401500481a0851201816001e0800f0800781003c043034805c122086904049482242491c002e0c09834010305200d8085120188120c0b000f0800781003c1001e02042180210a1202c00222440031040508c228821a44480d0111605245042144803d4230a251108a482852410322d0c21687006150110a241116041782092282020b400a0d12470002285181a4040c140f508a204a6144a090691040c888452414291116041782092282491c00105a00506802285181a40a41c06061210305200a810044412068901a040031200188202841010351034248a09044840289530a808105a01206810305480b02001882028421448222c082f04005068b6300200888310241816001e0800f010210c0108500222201112002850028282004c51025248a090448402895120d20904b0c2a020b830222c082f0416c600dc180068520105a02060a214480605824058003c1001e0400f01008891000c400a12080a12881a124504822420144a985404082d00903408182a40581000c41014210a2411160417820028345b1800302c003c1001e020050a008890028282004c200888210a0081500408936a042406052038000418000508005040040c),
  (0x62a3321b85494e16301a0a1808080808080ff, 0x16d401b6a00db5006da8036d40108430042142da8036d401ea880db1012d8a01d7001b6a00c80b003780003c20f2900f95007ea003ed0010dc1006e0424060520380000a1000a08010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22350000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x62a3321b8588ce16301a0a1808080808080ff, 0x124300000a1000a08010600040c),
  (0x62a3321b85894d16301a0a1808080808080ff, 0x1042840d11203040208559502407050028142004c181a43c6103e4301b6300491a0248e00202840208508081802849dd001261051022a018224038280c40c08182901425201448006200a092406080410aa6a04c91a0248e002020600a125b5007ba002108604015020088bca403e5401f3800fd4006b70015b4000dc1006e0424060520380001410020c0002840040c),
  (0x62a3321b86298e0e301a0a1808080808080ff, 0x220c0a406052038000418000508005040040c),
  (0x62a3321b862b0b0e301a0a1808080808080ff, 0x220c0a4060520380000a1000a08010600040c),
  (0x62a3321b86494e0e301a0a1808080808080ff, 0x188240902c10522002830028182105404244885140c2822a292859484005050042c8d4050480d00210a01b04880264042448240d0028280902c00e0500282880a120c4120421404a625653000d824048160240d002828802640424483104803814485a06b1402101480511620a440050532868290312ea120910c48c251080a120848904816082910014180842800e05007808d62080c41200f02036091004c8084890481a0050501205801c0a005051014241882408428094c4aca60080a1208489048160310484148800a0c00a0600702880a1208489048160310484148800a0c00a060070281085008430042180210a0188246a124110c4901424109120902c10522007028014180140c042142ca421080a4b2a02110c49a84901a4240d824048160240d1080a4611444013202122490b4020a4400e0500282890b100c41230a820c25101ac2002164480d00100c96560040150200a8100444188244b1a0010b2240681000c46114400e05002828028282004c6a04124060880a120902c105220085912034008428400310028300381401e0235882021224188240d824420290240d1000c46114406f000085912034008428401320212241882420a4400e05002828028280140c595802ca410802a00d824062090210a08022209034010b2240681000c46114406d020212240381400a0a00a0a080131a81041010301052008215a83000dc1006e0424060520380001410020c0002840040c),
  (0x62a3321b8688ce0e301a0a1808080808080ff, 0x12430000418000508005040040c),
  (0x62a3321b86894d0e301a0a1808080808080ff, 0xb6a009022a00703003c08090320620a0100d00c160900a20050520018810860ae82098484ada8022531200a0c0050508291080a12042320305808115003c080902a480512001880806808430574104c241565208ba900fd0804c25101882800a0a100263b8203de001ee800d2d013b8403656000141208486808a0c042c8c00b2680490182c0408a831e0128a809c5900e3c00b2b00594c02109c04148801c0c10026002830c0a8840509480512001881086001412200a8100445203045141110b28008a0d004c820a44280098085912034000a0a400310210a0a282221650011418085912034080062042142009904148850013005060100d1da101ed800d9580101424028244015028a08a00990408a820a444914110142412054084890620a14004c042c8901a0400310210a0802220403400a0500282840098ef000d2d022ca81020206020a401042ab70015b4000dc1006e0424060520380000a1000a08010600040c),
  (0x62a3321b868a4b0e301a0a1808080808080ff, 0x90a0048480141401214005063b8203dd001ef00086e020078114b40810142080818048480141801212080818028281b80801e0452d022ca4208022208428010540082255b800ada0006e082406052038000418000508005040040c),
  (0x62a3322b158a8d16301a0a1808080808080ff, 0x90302000a10010300106000282),
  (0x62a3322b25494e1a301a0a1808080808080ff, 0x24302002060020c00028400282),
  (0x62a3322b254a4e16301a0a1808080808080ff, 0x430c101802c84b80024b0212c0942c04e288021a4404049a0060c03418100e404019290828a12060da040441a3207001b8208807020078031028420a800a1400a0a100540003c002089062110c0424080540803208072085140206064015001044885121080d0060831082a02024c04922801830807214240c434880883410a240c05200805440111010541014259c300861a006e080368101881400a1400a0a080130e208871140080a2037041e4281f2140f90a06007091e141f2140c00e123c2821b408f214086d02031028028280140c33a047c8503e4281801c2478507c8502de8016740897a04600708a630271140784a07c2c03e520108a854402908092990124030b4481522187000c29450903640582101a01b4084054810a24040414a12067050128a089c4500801e021054081a1040c0c201c840509202a4140151080d0101054c54203681040098f0940f948074260531700a420a1062900c2d01150a902a4481c0a40f010c3808610a382a00108b100384101050807214240d90380880702007810142460290d0b80069142101a020606100e410a24080929003068026403005840510a002a902a4430c0942c0590160880704202501802c42890103032800a840414a00a85090310d221c1404a28227114020078084151080d080264081a1040c0c201c8405482800a84041480a127104444038200990801e021054081a1040c0c201c8301092802a101424202883014806d02031028034181014408082805030028284258106d100370801b820861a020284901520a00a88404a400e11c414190124a420a08082a602d0a16020da040441a006831b112030148400e10c0520602183010900d060310290038430148180860c0424034180600b080828050300282810303430d03202c1100e08618106e0810054080222f2180f90a07c2503e1601f2900f90a07c2503e1601f2900f8680640a9084b020da2004e1800c255100e008895481523202c1080940422c00d061015202020a32064430c1320608e20287101138a0820060c404941034210a240c05212078002491591a03c2503e1601f290086d10040c0d0c34050b013880883708042890024b0521302186810c304c80b0640c11c4050e28208404a400c1a007084049410342180a4100444802a0f218086e08031028014280141400509162245317004258106914036880b11220c428430d0037040a120621a44388a01003c0420a8840684013202289020684103030807200078084b020dc1006d0203102880a9050015080828050500341858891212c0809244201c85090306d020220d080a9050015080828068310c3400dc10062050028500282800a12180a41004440415002089400310368081bc0000418000508005040040c),
  (0x62a3322b2588ce1a301a0a1808080808080ff, 0x30480181401414006090030280282840150200888370401b8100da04410c1003048018140141400609003028028284011106e080370201b40802083080a20404141bc00ca0a0650c020860504340000a10020c00081800282),
  (0x62a3322b258a4d16301a0a1808080808080ff, 0x2d0d016c600361400b0c08d84206c3001618104a180200c8802a00208920088ab68000282400a1206e080368081bc00000a10010300106000282),
  (0x62a3322b262a8e0e301a0a1808080808080ff, 0x88302000a10010300106000282),
  (0x62a3322b262b0d0e301a0a1808080808080ff, 0x88302000a10010300050400830),
  (0x62a3322b4548ce1a301a0a1808080808080ff, 0x10105080a20404141006810105080828200d0802a04011106e080b70215b400da18006f0020860504340000a10010300106000282),
  (0x62a3322b454a4d16301a0a1808080808080ff, 0xada0006e080368081bc00004180005080081800282),
  (0x62a3322b462a8d0e301a0a1808080808080ff, 0x88302000a10010300106000282),
  (0x62a3322b464a4d0e301a0a1808080808080ff, 0x20498092450034420a440401a140054a00a8c418206e040150a10030630148100260200d0003c0cf080ef0407e8103d68010c214080a2310509080a420a422800a840414e082202491081a1101424408a850054620a108290988304c41a006e0404069040098baa00d9490160244198480dc20010b40c0520003c010144080828200d1000c480062100260100c8003c01010504216007030028240140a400d1040c0c80a9050054180a4030850400988006200a050100c8003c0101050808280504810068abc00dd5004150c0802a040111620a1037080a002a0c21400a092001882020a07409620d03105080492205428081a12001898830430b0420284a4a60553480cf080ef0405602501b8100c21400a0508013157801baa00ac0488085a060290001e0200888308c1bc101a9c084e148370a001b81058091180a40082a0802220208906d081005408022210144080828200d008064001e0200a80210b100306801c2400310404144009804093010b420060ca002a10303180a4030850003c0080344003104041440098020a8200888086241b81001c0c00d090028300282400a0a7d0807e8203f5001fb000d6d000368081bc00004180010300028400282),
  (0x62a3322b84c8ce1a301a0a1808080808080ff, 0x28280140c00609005030018144011106e082101900c14806203410e0040511000c4020a2021112588092c140962804b0c020860504340000a10020c0005040040c),
  (0x62a3322b85298d16301a0a1808080808080ff, 0x801a210026000780e0a8010303768807bc003ea201ed400f6c004302c003c1001e1000f02040511000c4801a210026000780e0a8010303768807bc003da801ed800862048302c003c2001e0800f02040511000c408430042140210c010850022240111128e8084009810144400310210c010850022240111128e808014240141200a05200688003c040548081819400541816001e0800f02080130014281014440031008889000c41010510026002848044440141200a050c05208022208428020540102255740000418000508005040040c),
  (0x62a3322b8548ce16301a0a1808080808080ff, 0x200188201c8084910305401802c08054400f0100261401510438001e02030449e42400f40ad2a200145a3082c1244480da04180a401802c08458280743880a080929484c0821422426829098008458c20b0521051e6042484d02024a2426821012808458c20b03880a0c05200c016500153dc006b70012414882142080720909a040494484d0491120c0521042842807404244b4a241484500422c610581c40500c0160849100f01200188038247114030a84185404e2a0009034030540240b080a1230109410a12001886029001c1206205248c0924700014140050a0210c0484d09222402116080130e20282024a0424880704803c040402a61058290920c2a1071140388809c5400120680c40a49181248d01247003014800a0a0028501086040111200a8208609004c88214200e09007809000c4100e438a800240d00c1500902c18084a08508038248006210026031028400984050949181248e000282800a14042180182244009850054410a100704803c0480062080721c5400120680608904816084150602128214200e09200188400980c40a491c01014242060601414200a80028501086040111010418405102020a0dc1006e0420860504340000a10010300106000282),
  (0x62a3322b85494d16301a0a1808080808080ff, 0x24302000a10010300106000282),
  (0x62a3322b8588cd16301a0a1808080808080ff, 0x382a004039003828821c040031080131000c40402c00a090050296c60092302491c0208608014287054008072208701000c480062100260100b0028240140a020161014254b408b630049181248e000410600a14080a2040414a00a8400f00201604039003828821c04003100502924604821822802a1003c008058100e400e0a208701000c40140a0818180820c202881010500a09005029000c4101050818180705104380101444003100502808058400f040031008288028241010501041a00189000c40140a00a0920018804144014120808280820ce0a80301095b180248e002020a00a14202849005408022240111042182b70015b4000dc1006e0420860504340000a10010300106000282),
  (0x62a3322b86298d0e301a0a1808080808080ff, 0x8830200418000508005040040c),
  (0x62a3322b862a8b0e301a0a1808080808080ff, 0x88302000a10010300106000282),
  (0x62a3322b8648ce0e301a0a1808080808080ff, 0xc1224050910a24084150a00a82004c400310100c990a84614111042501e814051588844a46221121701241487101438a080182c01882409034202a4085121000c4100e4180a4208701e0681f0b00d9580248c09247000de0000f040078080141800a0a0211a0050500f40ab2b0001446a21129241482004c3880a0182c01882409034410a1200188e20a07141018580a48c09247000de0000f010108d0084680848901152007808120580c41210a24208508400980403200506002828602908407020284805050802a040111410c102902d24148714101082a0182c0a00a80c4120481a04039014816920a438a080240b0201c8800621082a0182c0a00a80403203058040390420a850054400310100c81206808489595800c2c05246809238006f00040c0c03c04802641052220099003c040902c06209082911042840403200506002829080e04050900a0a100540e2a00100e4410e0200188201c83014810522082129042848006220088940150188240848906c12248e001bc0010303200888108d0e34084050900e05005050014142004c010418405102020a40111042183182818c3000dc1006e0420860504340000a1000a08010600040c),
  (0x62a3322b86494d0e301a0a1808080808080ff, 0x1a820000a10020c00081800282),
  (0x62a3322b864a4b0e301a0a1808080808080ff, 0x48500242400a0c0090900282802428012120050600484801414f2900980a40210a0041504011101044b382801b82000418000a08002840040c),
  (0x62a3322b8688cd0e301a0a1808080808080ff, 0x100d00806810144010418404140806804034080a200820c2020a40509200a8100444802220843056e002b6801ac3000dc1006e0420860504340000a1000a08010600040c),
  (0x62a33233158a4d16301a0a1808080808080ff, 0x90302002060020c00050400142),
  (0x62a33233462a4d0e301a0a1808080808080ff, 0x6140800418000508005040040c),
  (0x62a3323384a8ce1a301a0a1808080808080ff, 0x414402083010418102900810a31a044b1012588800c540963004b0c020860504340000a10020c0005040040c),
  (0x62a332338528ce16301a0a1808080808080ff, 0x18d022086050434000418000508005040040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26565000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x62a3323385294d16301a0a1808080808080ff, 0x1243800902a03016040c0c2060a00a120842a0c0830034140140a08122005048204840140a40031111604801e040509062048302c010860001e0200a8200709000c4001e008121080131f50010141200a05200188003c0102421002610044410850040a802044a001880282401a0a00f04042150014280602c490e0111604801e040509181060310241816008430000f01005400811204089100263b500220488020a401042bb8203dc201ee800f78004c68106340400418000508005040040c),
  (0x62a332338628ce0e301a0a1808080808080ff, 0x6140800418000508005040040c),
  (0x62a3323386294d0e301a0a1808080808080ff, 0x6140800418000508005040040c),
  (0x62a33233862a4b0e301a0a1808080808080ff, 0x1c14000418000508005040040c),
  (0x62a3324b25494e16301a0a1808080808080ff, 0x202901010908084900540802220dc1006d01037800e2810001410020c0002840040c),
  (0x62a3324b2588ce16301a0a1808080808080ff, 0x4011100a0a0200c8014240da02180a2208381000c4020a206e011c44101416001c1200d0500820c10854014140050a0100b01b82071140388809c5400a0a020542806d0203780194140ca18038a0420860504340000a1000a08010600040c),
  (0x62a3324b25894d16301a0a1808080808080ff, 0x80a4040424802a01010920088ab68000282400a1206e080368081bc00000a1000a08010600040c),
  (0x62a3324b262b0b0e301a0a1808080808080ff, 0x88302000a1000a08010600040c),
  (0x62a3324b4548ce16301a0a1808080808080ff, 0x200a8100444028280dc1006d020378012c1409618038a0420860504340001410020c0002840040c),
  (0x62a3324b45494d16301a0a1808080808080ff, 0xada0006e080368081bc0000418000a08002840040c),
  (0x62a3324b4588cd16301a0a1808080808080ff, 0x2b68001b8200da0406f0020860504340000a10020c0005040040c),
  (0x62a3324b462a8b0e301a0a1808080808080ff, 0x8830200418000a08002840040c),
  (0x62a3324b464a4b0e301a0a1808080808080ff, 0x141800a0a069080348101a404001410020c00081800142),
  (0x62a3324b84c8ce16301a0a1808080808080ff, 0x50501080848210c010850da18038a0420860504340000a10020c0005040040c),
  (0x62a3324b84c94d16301a0a1808080808080ff, 0x801a203051000780a0a0201e0800f0220018803c040843000a090050281086004224021110405202021240150042182001880382801a0a0050a00502801424f9400f740069680900344060a2000f014140403c1001e04400310078081086010148080849004440282400a147ca007ba0034b404020a402112008215f4201fa080fd4007ec0035b400000a10020c0005040040c),
  (0x62a3324b86298b0e301a0a1808080808080ff, 0x8830200418000508005040040c),
  (0x62a3324b86494b0e301a0a1808080808080ff, 0x90a0048480141401214005061005402021200a0a0808480485040098020a401042bbc003f4201fa080fd4007ec0021b82000418000a08002840040c),
  (0x62a3324b8688cb0e301a0a1808080808080ff, 0x10109042141414055b800ada0006e082086050434000418000508005040040c),
  (0x62a3325384a8ce16301a0a1808080808080ff, 0x79c008105100820c081482144407d1031a60010912484d020078208700041440208302052008288041060408500a060050500414402083020520050500d1600d409634c01003c104380084897c4204c09200414402083020428c0c258416031c100685801029002828040850104188542480a12401500424880828804106040a410a2203e8818d3004858104244821244909a0400f0410e000828804106040a40105100820c0810a0140c00a0a0102900282804085410c10070481a160020a20104181029004144020830204280503002828020a20104181029002828068b006a048352058d300485812007820870010912084917c4204c092004144020830204280505040098821c0181241014240414402083020520851101f440c6980242c082122410922484d020078208700041440208302052008288041060408500a06005050081480141402042a08608038240d0b00105100820c08148020a20104181021402818014140105100820c0814801414034580350241a902c6980242c09003c1043800848904248be21026049079c00fc4206e290063480084891812400828804106040a40105100820c0810a0140c00a0a0c0921041c0020a2010418050300810a3030918e080342c0041440208302052008288041060408500a0600505060490820e0010510050300810a020837644043e8801f140040a400a0a01021404106215090105100820c08148014141002620870060490f8840842449003c01092279c00a42c09c7400c2a104859000a0a0050300c4480208302052018888604904011120078208701f1081c6a2004244b1a28080a1208430042140210c00c540020a2010418102901086040111764085b50406382000a1400a0a0028499d101f8a00e34c01216041091208491242681003c104380040a400a0a010214041060140c020520082880414402083020520050500d1600d409634c0121604801e0821c004244821245f1081302480105100820c081480140c18105008288041060408500a0a08013104380302482028480820c081488006218d2002122460490ce880fc50071a60010912484d0410e001029002828040850104180503008148020a20105100820c0814801414034580350258d300821c004244be210260490020a201041810290028282004c410e00c0921f1081485812007800828804106040a400a060c082880a1240150200888050500281806224010418102900c44430248200889003c104380f8840e35100212258d14040509042180210a010860062a00105100820c08148084300105100820c0810a401110105100820c0814808430200a80c0921041c0020a20104181029010860020a20104181021480222020a2010418102901086040150181242083806041408430031500c7040014240140c0050a0c6809f180139c087cc007ea003f900131a0418f0020860504340001410020c0002840040c),
  (0x62a3325386294b0e301a0a1808080808080ff, 0x242801212185040c28106140400141000508010600040c),
  (0x62a52a2b85294e16301a0a1808080808080ff, 0x24302000a1000a08010600040c),
  (0x62a5321b85294e16301a0a1808080808080ff, 0x408902054010224028282004c480c101022408112014141002604040c0414802085795006d8600c382061a0430f0024060520380000a10020c0005040040c),
  (0x62a5321b86294e0e301a0a1808080808080ff, 0x82900410ad418000506005030c381061a0430f0024060520380000a10020c0005040040c),
  (0x62a5322b84a8ce1a301a0a1808080808080ff, 0xa0c0a0860504340000a10020c0005040040c),
  (0x62a5322b8528ce16301a0a1808080808080ff, 0x30e04006830c388080264746013a2808681880600b06204810224c3880c007003005885121004c80c40964015302888c24908026410a240c052080a16612484013208512060290040a8020449868204009879c00f8d00440391043800e40a30924186821004c84044a030058c052040098028951a0c08d0290800a42024a2052120850990884920a4410a1040390c341001a0c094c8ad08a184224b62206958034a88080226ce1020481a034290189200c48806240a48a81000c461c0800d06187100045480c0b00624801802c188120408910a24200991d1804e8a023ce007c6802201c8821c0410e0208508400980bc901a042ad0890034180e40a490523a3009d1404ce10206244031205245400903406058200188c340401c1230e20186900c3410c01d050115186808681880600b06204984921004c82144830d010d031060290509500301504a645a5300c0a2230e0100704842890a0268180a410142cc34102004c08072208700c341001a0c094c8ad08a184224b62206958034a880189200c4814915010044c0382480062042140102a01086061c0800d06187100045480c0b00624801802c188120408910a24200991d1804e8a023ce00587100c3480022a40624801802c520d02906430d0430074018812a022a08a888210a0081500843078d0044039104380821c0410a108013017920340855a1120068301c814920a4746013a28099c2040c48806240a48a80120680c0b004218200188c340400a140050934a808c382061c02011428180a80382421448284a8200991e1a0171d006958034a601814446124840132085120a3822c80682028584039104380100e400e091001480c016821c06403434a441e5201d2b00694c034a88080226100e410a242087019009409034642052482910c2140903430d01007049900d04050b49150200188c24908026410a2418680868188509500301504a645a5300c0a22309242009904289061a0220089b201a080a16100e4410e02d888025322d2b00694c034a88018920922a020089807049000c40c0b030e20186900c3404341c003005a00188201c8821c0180a418680818902022a40301504039003824821c0101250d0604120680c0b050134321028c249080264309242009904289061a021a0620180a8c24908026410a24186808681880602a0144a840391043804044a180a4031024c24908026410a2418680868188509500301504a645a5300c0a2230e0100704842890a02682028584039104380b6220094c8b4ac01a5300d2a2006248031205245404011300e09200188c388061a4030d010d0700a12a00600b4003104039018812821c0180a40210a01086061a0206240808a900c054100e400e0920870040494341810481a0302c1404d0c840a30924200990c24908026410a24186808681880602a309242009904289061a021a0620180a80512a100e4410e0101128602900842802054010225a540461c1030d04002850028280140c410c1187101004c801a0c042141870200341861c40401320302c01086061c0800d06187101004c8022a4042140302c0189204011310a8490044c0341800a120050a3a2809d18041d0c406852035025e3401f2a00fa0a058700868188800620807201802d043804050b30d04002850400982004c042140102a008112d2a0230e0810142cc382061a080050a010224028280140c080a200820c2020a61a0430f0020860504340000a10020c0005040040c),
  (0x62a5322b85294d16301a0a1808080808080ff, 0x24302000a1000a08010600040c),
  (0x62a5322b8628ce0e301a0a1808080808080ff, 0x62a800d0a4062e003124018902022a46b2807a7000c24a0802640807208291008160040912002935a8038c2800903404816021720428903014810425006850800a40c49006240808a91042848006210026358c0003814085c849052085120602902084a0481a031220045480c41100d0a00702904380800621002633940018aa040113494c42ca2200511a0903418a840841501882201a146003820099060212100e410522007029043802004c200290102c018150085c849052085120602902084a0481a031220045480c41100d0a00702904380800621002633940018aa040113494c42ca2200511a0903418a840841501882201a146003820099060212100e410522007029043802004c200290210c0081600842800506187020c381001c0a00d0a002828028280140c630812086081085080264105220801300141861c0830e040070280342800a0a00a0a0050318c2041014401041840414c340861e00630c02086050434000418000508005040040c),
  (0x62a5322b86294d0e301a0a1808080808080ff, 0x2430200418000508005040040c),
  (0x62a5322b862a4b0e301a0a1808080808080ff, 0x1c14000418000508005040040c),
  (0x62a5324b84a8ce16301a0a1808080808080ff, 0x8288041060208302052010214c382061a0430f0020860504340000a10020c0005040040c),
  (0x62a5324b86294b0e301a0a1808080808080ff, 0x2428012120050500485001418dc1800090a00484801414c41827e020471141b9101f884080506002828024280843002058031044024280843002058031044045060409102048881151f110100a0c005050102440242801214009090028306028820a440090a0210c0081600c411011418c86040141801214080a40210a00812210109005050048502021201c0c020488070515700901214062480312200141800a0a0204880485004506012140090900283060288f8880805060048480141420a4400506004848014148026414232008a0c28b0200a0a0090a0801306430200a0c0090a040520108500409108084831205f300100a0c0421404052001414040910090a0028280242840052005060028280242810109042180102c01882200a0a005050048504009800a0a0090a1001480141801214080a40102442021210148080848102c020aa000a0c0050500485020212040b00620884042410860040b0042143e21024148801214080848210c0081600c411011418028301085010148005050102440242800a0c080a400282802428040b050512200990508c8321c000505004850800a400a0c005050048502021208430020580310440141800a0a020488048504148801214080848210c0081600c411011418c8604014140121404214040424038180409100e0a00283001414040910090a00283001414040910090a08291018902f9800800f037060188302020a401042bea003d3800e9a0030d02186808c3c0000418000508005040040c),
  (0x62a5466384a8ce0e301a0a1808080808080ff, 0x102900810ae218000506005030a381051a0428f0020860504340000a10020c0005040040c),
  (0x62a5466385294b0e301a0a1808080808080ff, 0x81120121400505040131c0380040890090a00282820098040890090a002828200980121400505007030238889b80486240b80701c0302020a401042af82037c201be800df8007ec003b3800d9a0028d02146808a3c00000a1000a08010600040c),
  (0x62a9321b84a8ce1a301a0a1808080808080ff, 0x124300001410020c0002840040c),
  (0x62a9321b8528ce16301a0a1808080808080ff, 0x124300001410020c0002840040c),
  (0x62a9321b85294d16301a0a1808080808080ff, 0x795007d8403f5001e9c0074d002d8600c382061a0430f0024060520380000a10020c0005040040c),
  (0x62a9321b862a4b0e301a0a1808080808080ff, 0x1c140001410020c00081800142),
  (0x62a9322b8528cd16301a0a1808080808080ff, 0x30222208701000c40c4a006248031220189024005440031031280189200c48806240806828014280140a00a093c6802c38208218278502587040202880208308082ba7001d340061a0430f0020860504340004180010300028400282),
  (0x62a9324b84a8cd16301a0a1808080808080ff, 0x105100820c04106040a4020429c15002021208428431c03f0403f9001fd000f4e003a6800c382061a0430f0020860504340000a10010300106000282),
  (0x62a9324b8628cb0e301a0a1808080808080ff, 0x30d0220860504340002060020c00028400282),
  (0x62b1161b84c94e1a301a0a1808080808080ff, 0x110c0a4060520380000a10010300106000282)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26850000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x62b1161b85298e16301a0a1808080808080ff, 0xbc10080a104040c4028801e04100a208041420206022225b44042f040178100c4a006248031204808900bc10100a200781080a220bc1005e041201a0189200c481020541011201085004089591012c890060680b2280590c024060520380000a10020c0005040040c),
  (0x62b1161b85494e16301a0a1808080808080ff, 0x44302000a1000a08010600040c),
  (0x62b1161b8588ce16301a0a1808080808080ff, 0x124300000a10010300050400830),
  (0x62b1161b85894d16301a0a1808080808080ff, 0x110c0a406052038000418000a08002840040c),
  (0x62b1161b862b0b0e301a0a1808080808080ff, 0x4040c40288201441008284040d000c40c4a006244031204808a000a0c005050805104020a10103009091201c0189100c4810205810114010860040917780079e003ee001cbc0005e0424060520380000a10020c0005040040c),
  (0x62b11a1b85294e16301a0a1808080808080ff, 0x1e04809034240380240b1b8900d458007a041041301e9000c4a0062480312201890201e0800f0800780803c0804089202242801906028830203480d0008291000c410142101212c880964280b2300590c024060520380000a10010300050400830),
  (0x62b11a2b8528ce16301a0a1808080808080ff, 0x248a80045480c4a006248031205000c4366019af006d98021816061c1030f001201c080a120c409060580210c010850b220418102a80889000c4100e400f0400784003c042024449150008a90189400c49006240a00188c3820b2204048160210a0900e00600b0620490413080a223020550111200188201c801e0800f01002848404880140c00a0a145404c3c000902c24038101424410a80c0b004218101444c3088b220418102a808880c01601e1000f0200782003c042024440031005030201c80e40920228101120820983020550111200188201c80c091062409201a080a2201e0800f0800780803c084104c18102a80888201c80c091062409201a080a2201e0800f0800781003c0420244101210210a0081504044802044a08608900e00c0b0042181201a0201c80902c40031104130181220c481240340210a01a812f0844f8c02586810a2a0261c1030f00040390820a88006204816101424900e00c409060580210c080a22100e404816200188820980c091062409201a080a22084280205401022403c1001e02202281201c0900d00c4a006248031204201c88006230e080403901205820852042141201c00c0160c409208261201c0181600c409042180102240815061a042028880782003c044045000509002850900e0480680625003124018902100e44003110415080a120600b00f04007808808a000a1400a0a01022402818b220450112080910202880208308082ac880964280b2300590c020860504340001410020c0002840040c),
  (0x62b11a2b85294d16301a0a1808080808080ff, 0x24302001410020c0002840040c),
  (0x62b11a2b862a4b0e301a0a1808080808080ff, 0x1c140001410020c0002840040c),
  (0x62b1261b86894b0e301a0a1808080808080ff, 0x242801212005050048500242400a0a042140805208089020109480c10805208089020109005050028280242801212042140028300242404034080818082900410acdc0006e0824060520380004180010300028400282),
  (0x62b1262b86298b0e301a0a1808080808080ff, 0x90a0048480141801212005051b1040d881000418000a08002840040c),
  (0x62b1262b86494b0e301a0a1808080808080ff, 0x2430200418000a08002840040c),
  (0x62b1262b8688cb0e301a0a1808080808080ff, 0x12f401cdc0006e0820860504340000a10020c0005040040c)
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
        if !((decide (pD.countP isIsoEdgeMask ≠ 1) && decide (countBit pD 0 = 0))) then true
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
        if !((decide (pD.countP isIsoEdgeMask ≠ 1) && decide (countBit pD 0 = 0))) then true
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
    (hD : pD.Sublist poolD) (hlD : pD.length = kA + 1) (hfD : ((decide (pD.countP isIsoEdgeMask ≠ 1) && decide (countBit pD 0 = 0))) = true)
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
    (hfiltD : ((decide ((filterPool poolD D).countP isIsoEdgeMask ≠ 1) && decide (countBit (filterPool poolD D) 0 = 0))) = true) : False := by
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex hA1 hDne hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => hbr.1 (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hfilt : (!((filterPool poolA A).elem 97)) = true := by rw [hf0]; rfl
  have hD_pool : D ⊆ (poolD.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3).filter (fun t => (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) = (poolD.map ofMask).toFinset := by decide +kernel
    rw [← hEq]; intro t ht; exact mem_filter.mpr ⟨hD ht, hsubP t (by simp [ht])⟩
  have hc0 := filterPool_countBit (by decide +kernel) (by decide +kernel) hD_pool 0
  have hfiltD : (decide ((filterPool poolD D).countP isIsoEdgeMask ≠ 1) && decide (countBit (filterPool poolD D) 0 = 0)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by rw [countP_isoEdge D hD_pool]; exact hDne, ?_⟩
    change countBit (filterPool poolD D) (0 : Fin 7).val = 0; rw [hc0]; exact hbr.2
  exact solve_case hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex (by rw [hA1]; exact checkK_1) hfilt hfiltD

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 :=
  R38Unit21Proof.solve_all
