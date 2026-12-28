import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def pMasks : List Nat := [3, 5, 10, 20]
private def base12 : List Nat := [127, 1, 2, 4, 8, 16, 32, 64] ++ pMasks
private def poolA : List Nat := [97, 98, 100, 104, 112]
private def poolD : List Nat := [19, 13, 25, 14, 22, 26, 28]
private def poolY : List Nat := [35, 37, 41, 49, 38, 42, 50, 44, 52, 56]
private def poolZ : List Nat := [67, 69, 73, 81, 70, 74, 82, 76, 84, 88]

private def symFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 2, 1, 4, 3, 5, 6]
  | 2 => ![0, 1, 2, 3, 4, 6, 5]
  | 3 => ![0, 2, 1, 4, 3, 6, 5]
  | _ => id

private def symInvFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 2, 1, 4, 3, 5, 6]
  | 2 => ![0, 1, 2, 3, 4, 6, 5]
  | 3 => ![0, 2, 1, 4, 3, 6, 5]
  | _ => id

private def symPerm (k : Nat) : Equiv.Perm (Fin 7) :=
  match k with
  | 0 => ⟨symFun 0, symInvFun 0, by decide, by decide⟩
  | 1 => ⟨symFun 1, symInvFun 1, by decide, by decide⟩
  | 2 => ⟨symFun 2, symInvFun 2, by decide, by decide⟩
  | 3 => ⟨symFun 3, symInvFun 3, by decide, by decide⟩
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

private lemma permMaskFast_eq (k : Nat) (hk : k < 4) (m : Nat) :
    permMaskFast (symFun k) m = permMask (symPerm k) m := by
  have hfn : ∀ a : Fin 7, symFun k a = symPerm k a := by
    have h : ∀ j : Fin 4, ∀ a : Fin 7, symFun j.val a = symPerm j.val a := by decide +kernel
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
  let cands := (List.range 4).map fun k => (k, pack21 (base12 ++ permMasks k ts))
  cands.foldl (fun best cur => if cur.2 < best.2 then cur else best) (0, pack21 (base12 ++ permMasks 0 ts))

private lemma canonPack_spec (ts : List Nat) :
    ∃ k < 4, (canonPack ts).1 = k ∧ (canonPack ts).2 = pack21 (base12 ++ permMasks k ts) := by
  have hfold : ∀ (l : List (Nat × Nat)) (acc : Nat × Nat),
      (∀ x ∈ l, ∃ k < 4, x.1 = k ∧ x.2 = pack21 (base12 ++ permMasks k ts)) →
      (∃ k < 4, acc.1 = k ∧ acc.2 = pack21 (base12 ++ permMasks k ts)) →
      ∃ k < 4, (l.foldl (fun best cur => if cur.2 < best.2 then cur else best) acc).1 = k ∧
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
  (0x64c52a4c370d189c2828283808080808080ff, 0x70500004140010500020c0020a),
  (0x64c52a4c570c989c2828283808080808080ff, 0x1f010818d04640c23203059018489450042288e0a1070308150513310401a83060182080c60310c00c2480ba20035822186106042512a802024248094a251403021203582000c322544112a02824460121300c248061220622821223140a8512a02c00462102906042406142080c6000c300c2480c450030a24ce801988811024880064200310040c430702302811012102051020092020322003104012440490081447c06019882184824c818248c942674000f9200018602c940120b00b822c002644a808604251024800511012130080c80a05203092018488140640a03218109000c3003060018186620244a820c0a086051000414000418008280020a),
  (0x64c52a4c570d189a2828283808080808080ff, 0x116a000350401a880c0a0860510004140010500020c0020a),
  (0x64c52a4c570d19192828283808080808080ff, 0x8a504181410c0a200103200414000418008280020a),
  (0x64c52a4c670d18992828283808080808080ff, 0x3e0801604406a0803510181410c0a200103200414000418008280020a),
  (0x64c5324c370c989c2828283808080808080ff, 0x80c86028200186002888c042540058c00262102912028830112400620406110018840098080c2080248188a00c44402032028148030300a032a4c0425841060a083050200414000418008280020a),
  (0x64c5324c370d189a2828283808080808080ff, 0x2805481624990284480a1600232055040634403582101230038180c830301414122200c4840113208146180a20006184188c901297010601624990248814511418308091860212815410070328903140058c00462ac48054144706085d88003e4800c4840b12282444001c61402a590284480a16002320550406b04202460320c0c05050488800e060044c8205186028880064000c32404a5028a23010c18084a055044048ca002c6002301906092124502a82c1500038180b12203492412222001900071806c1201890900188800c404a280c144020308007183010c18084860224200920018604060880131c0418a64100281480c484c0458c8124001c61662405060c7ca009c1840128a060218301090280c966a007070049091440933000994c82030109141830e0c10bb10055a8002c488e0e000a032001860050c002848048483830400509062145400582024641222000e306021830109005090100e0f9401f8840acd40300098b3102480a202514060224800c4080c2200310203082009203501012120040c54c8080350401a88060a083050200414000418008280020a),
  (0x64c5324c370d19192828283808080808080ff, 0xc05101028c00186180860421440a4501085118086000e300030c20246180a20205186021810851101230148a0015248244440032140aa0820a4052280290901a42400718188911808600061893504400621b4048120a40484830144040a30c0430311222024600549140aa0820a405228012120084c40a42406909001c606224460218001861b404926a0809052010320c14402030831122309111c0c08e0d0000b2430144040a3000618602122024641222060a2040098080c20802481b04401a123010c1808480144406824a64040c141060a040103200414000418008280020a),
  (0x64c5324c570c989a2828283808080808080ff, 0x6144008990184900c24400718002892186100ea09901844685001d4101e241400580089901851014064840a46022603c088140a485484381082186101e24007504030a2018490140a406122080c61c08401406406142080c61c08400061840098183810014488091820092881242186100ea08840a4030a1018510140640071800186001c600061800512430c201d4132030807504078900044c80c2880a03242052600132800b00a05203091215212204908548400e0600288800e3000512430c201d411081480614288124000c300c2480a052400620a8288e04202009280064035103203088d0a003a8203c482800b001132030a20280c8100e0840a4602262152101e04404064040380014480a889102483810820031100188200920103144a8201a8400d41006a021c0a00e04107020200414000418008280020a),
  (0x64c5324c670c98992828283808080808080ff, 0xcc0c00289522060174411480c078900184900c24400b2400186002888c042450418282060310901604401032004140010500020c0020a),
  (0x64c53254370d18992828283808080808080ff, 0x60a0801032004140010500020c0020a),
  (0x64c53254570c98992828283808080808080ff, 0x2b10122541051a083020c03109016044010320020a000418010500020a),
  (0x64c53254968c98992828283808080808080ff, 0xa242055010320300343093122c6024022120180980aa0202032022120040c40612403091140860a04240aa08055100c141060a200103200414000418008280020a),
  (0x64c53254970d18932828283808080808080ff, 0x6e08c2012420490400622e54000f048073400398101ec000f0480314203121006c08032180c8300242428111060304080704006208121100188400981024204024972a0007824018a20320c00360406a0202424008188a04300a032a64041408480d41006a20182820c14400061801122004140010500020c0020a),
  (0x64c5464c370c961c2828283808080808080ff, 0x155881aec00c0e22320511903086a08115018b00118840a40112903118000e300030c28091100288100e00205803a0603d0112028903888c814440238320610d41022a031600231081480225206230001c600061850122200510201c0040b00740c07a022003129f002800c405828752200a160430510080c23505001b0481028c001860089480e8198008c480a102c140040b090144480a202e100080c8080703001948884b00118d41020038c01d0301e8094f80181c44184848006185012228581008948100e0022520102c0101900061850122020320201c0048980225200186140488100e00205804038008948040b00406400186140488d00a4a055028091008160100e00030c3090903d010044a40c4600038c000c30a0244080700102c01d0301e8089014401129186a00815114f801ea44040e220a16040b050182880c1240d00a40b0504006204061040124d410407a080028881f8000b82005c0802e02060a083050200414000418008280020a),
  (0x64c5464c370d151c2828283808080808080ff, 0xd82000414000418008280020a),
  (0x64c5464c370d161a2828283808080808080ff, 0x7a008fd2102f908044a482252130011902098300190c124040124600320038c4c9a0000618e91205934014048860b005012208146000c30028601018400a12488a206092030490070284c98231690089484071210091324449030688748902e5401802c45012218248001c60a024408070012260c12401d0200780c011296c520460d10501220038c0201c004898304900740801e0301d404894845ca80000c30609200807028091000c3002860014246a1817340879e003cd801f6800e2d1031e80050b02480a160023289405d5005ea08273c0075e002d4302c7c0063d0001d40401424c1222142c0b0011944a0204a2802f041202883049007408007032091103049018288008160100e1000c8582a02e5400a02440225200186036090028480780c04a280070301c0a0800c4080c21002880381800a22a25041c5400e22040e8400741003a02060a083050200414000418008280020a),
  (0x64c5464c670c551c2828283808080808080ff, 0x400a2100491002882011975201a6c105b6002da400a250400414000418008280020a),
  (0x64c5464c670c561a2828283808080808080ff, 0x400a21004908024820118ed100000830020a0008280020a),
  (0x64c5464c670c96192828283808080808080ff, 0x80c8400a21004910028820118040640102c184088c202401032004140010500020c0020a),
  (0x64c5464c670d15192828283808080808080ff, 0x400a2100491002882011944a0851282184088c20240103200414000418008280020a),
  (0x64c54654370c561c2828283808080808080ff, 0x30504004140010500020c0020a),
  (0x64c54654370d149c2828283808080808080ff, 0xd82000414000418008280020a),
  (0x64c54654370d16192828283808080808080ff, 0x305040742003a0801d01001032004140010500020c0020a),
  (0x64c54654570c551c2828283808080808080ff, 0x289010a141050a02004140010500020c0020a),
  (0x64c54654570c561a2828283808080808080ff, 0x552800a141050a02004140010500020c0020a),
  (0x64c54654570c949c2828283808080808080ff, 0xb7800d4e801dc800ee10056202289410a141050a02004140010500020c0020a),
  (0x64c54654570c96192828283808080808080ff, 0x2032289061882c00416200a92040632201842019200289005490188c050a200814440826020319102429104601058908148a208c28450005488205100051220051040a08409080b218011290068600061809052020320081635c081ae40056202142820a1404010320020a0020a00020c0020a),
  (0x64c54654570d149a2828283808080808080ff, 0x552800a141050a020020a0020a00020c0020a),
  (0x64c54654570d15192828283808080808080ff, 0x51202142820a140401032004140010500020c0020a),
  (0x64c54654670c549c2828283808080808080ff, 0x80144103880018631048b20110400a210248040232de003eb001a6c1053e0029e400a2504004140010500020c0020a),
  (0x64c54654670c56192828283808080808080ff, 0x4023000a2420484200516c8203648000f82007d0002a0601a044010320020a0020a00020c0020a),
  (0x64c54654670d14992828283808080808080ff, 0x10028802a4430098002890c103150849900882005108124020119ee001512825128201602401032004140010500020c0020a),
  (0x64c54654964c561c2828283808080808080ff, 0x281110070903018200511000c30040b00806402031400320080c4800c406091030508110980244c01129012908815105003201c24241149408a18008c8b908000c30040b0040620203140032060a04400a210242022130182880c1425022200e120170180244c01129022130a00640123250222102a8001444880a4660116002322e4200030c0102c010188080c5000c8182810812102012512288a25102a10920711001c24289093106099820830388d104202d0c0a006440a88205410c0608801450888c6609033040b0011820484640c2688210178100bc2000e12220290014450888c6609033040b00118305021024204024ba8603f4101ee080d32c039920117210001860060c00303117a00ab90001e82060a083051000414000418008280020a),
  (0x64c54654968c551c2828283808080808080ff, 0x28901060a0830510004140010500020c0020a),
  (0x64c54654968c561a2828283808080808080ff, 0x299400715000650403288060a0830510004140010500020c0020a),
  (0x64c54654968c949c2828283808080808080ff, 0x2c940060a0830510004140010500020c0020a),
  (0x64c54654968c96192828283808080808080ff, 0x289061882480ba08a45041c5400e220451022288090c141060a200103200414000418008280020a),
  (0x64c54654970c531c2828283808080808080ff, 0x10188046900030c00c1831048b0409004062010265f4007ba0034d820aec0057480060a0830510004140010500020c0020a),
  (0x64c54654970c56162828283808080808080ff, 0x20124400a210248600231b8204f85008914417008815031cd005035096ac010a14240030cfc040ff0007f200230502d5a0047a802bd00144a02182820c1440014440180c004140010500020c0020a),
  (0x64c54654970c929c2828283808080808080ff, 0x53e007b60035f001adc00006060006195b200a15042b101060a0830510004140010500020c0020a),
  (0x64c54654970d119c2828283808080808080ff, 0xd82000414000418008280020a),
  (0x64c54654970d129a2828283808080808080ff, 0x6a0800414000418008280020a),
  (0x64c54654970d13192828283808080808080ff, 0x200d2005488801442048400f81040a6003425820c08207000288a09110800c4200d20054884090810092fe00080684b040880c8180051101a0300d6100030c600b101218080348015222005108121120a85a2440c1060040a60016480030ca212151280a44819860600720c41222015818048600602c03206003e10102980213100686000618c0162308920241481d811820c080064012180aa6060e4508244403608880348015221024204024bf8002048600242401a03004098a240ca25041c5400e220451022288090c141060a2001032004140010500020c0020a),
  (0x64c54654970d14962828283808080808080ff, 0xb2500182820c1440014440180c004140010500020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21525000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x64c54654970d16132828283808080808080ff, 0x102a800144405342388c041222040908400a2800647e0207f4002c1144280190c0e200a684a04448244404024820124800c4388c00c1603f0103fa0010403844814802865a2408c00263e4040e36003070801226281110b00a544a20891241400c81c0a001b0800d81008160100e00c830fc800be440289410715003888103a1001d0100e820182820c14400061801122004140010500020c0020a),
  (0x64c54654970d188e2828283808080808080ff, 0x51a8000d41006a20182820c140800a240140c004140010500020c0020a),
  (0x64c54654970d190d2828283808080808080ff, 0x4003210018804848400620201c29f0034d820089441400c9843080a4300682903b0828848544a02c30240c506300118820a403412044a20a00640c8300602c412220815400484820550002c900144408070fd000b08611548800a45020550002c90014440807002430400320148a058052610c220031002e0430502200510812108154000a22031a21c068062830705202801901a0901a0640ec20a212151280b0c0918008c552104122201486040aa002424029181548800a46050228102a801903000b24010320201c2884840680ca250161a0230c1118008c610b0008588090c1000c800b810c14084090810092fc800d368015480944a08182820c14400061801212004140010500020c0020a),
  (0x64c54664370c551c2828283808080808080ff, 0x249411a820529808004140010500020c0020a),
  (0x64c54664370c561a2828283808080808080ff, 0x1220180028951280b5700095504ea50003449144818d41040601900703015060ab410a7410750c0255040b2608a2510689021448312201800a120050c19a240dd1000689114048a001900225202524025140040b0901449104440032020308400a24aa82350410040b00c032c8124009d20a02452a820910240c1848038180906428a09289030082c8901440028900913244424d4104a2504512180150c0080700252451280a550200c0329100c600132440900406255a085128834481144a20d12040300c80286000a2200a12000c31a82052a80800414000418008280020a),
  (0x64c54664370c949c2828283808080808080ff, 0x31110188480030c28091240510431102009800c1800814a00190400a2080c27c8205aca0002052020323504081c2440484c00e06002c90014451024c4922803114120288501220018603111124a058004c01029008148080c92982000c0c0280cbe4403fa001f7000dac042d70016b20030d044a6021a82089250400414000418008280020a),
  (0x64c54664370c96192828283808080808080ff, 0x20585120c034491882c0d4140020b1005490a02452680c359085a68035c00984824d120235040b440186121201129006860006189550430d04024148040b00406495404350412440300103200414000418008280020a),
  (0x64c54664370d149a2828283808080808080ff, 0x1de0036e800b71004b20228941092504004140010500020c0020a),
  (0x64c54664370d15192828283808080808080ff, 0x124a0801032004140010500020c0020a),
  (0x64c54664570c551a2828283808080808080ff, 0x2d040a141050a020020a0020a00020c0020a),
  (0x64c54664570c949a2828283808080808080ff, 0x80c80f02202426480163000980d4400203200814ae5401fa001f5800fb80059e040cf400050194c88201ea000d42006a08035010a141050a020020a0020a00020c0020a),
  (0x64c54664570c95192828283808080808080ff, 0x71a0003a8203d4001c8800e41007202142820a14040103200414000418008280020a),
  (0x64c54664670c549a2828283808080808080ff, 0x8014430488c804408026002848400a2080463bc007d6002cf100000830020a0008280020a),
  (0x64c54664670c55192828283808080808080ff, 0x401301008c1004c100288c3404b2404d90406c90001a0440103200414000418008280020a),
  (0x64c54664670c94992828283808080808080ff, 0x1004c04023040130400a230d0103d0401ea0030418182060310901602401032004140010500020c0020a),
  (0x64c54664964c551c2828283808080808080ff, 0x1000c8aa90151280b001189250230d0400144840918712020252100288843110824848006410028820b04218884124202019003060400a240062200310201240051202031400321903080b05849281688062400b00123210c440c08604013061a083890808123300118880a4060a10060c0042a430212001861c4840a006430290001860060c040130c818466082510908e240461a0830d10086222894049250200289081233440918008c4405203048904909000c820051029090080c402450012225d480124a0871a0000414000418008280020a),
  (0x64c54664964c561a2828283808080808080ff, 0x800644c880b448100244c04a2208123002264005129100c600231982405003206091000c3020b200c12200289330501980880244c2801902511040130022520442600913009490208b0205441400c8128882009800899041640038180c12200289000c30110980244c10458025110044a544a0866082102a20a0064020583845000288a44111000c82005148812002264094440028948806300098cc12006091000c30604252204802031008160100c802058020310c084a894412201800a120050c1ba20132208000830020a0008280020a),
  (0x64c54664968c551a2828283808080808080ff, 0x532800194100ca20004140010500020c0020a),
  (0x64c54664968c949a2828283808080808080ff, 0x814b190818008c492811446129140401c0c03a090360c0a006430212002891002880286030218001860095080a8883021220051000c3002860200984006200814b190818008c4928100144a9140401c0c0389133c405de002cf101082c242222060511f2081f91008c0860401300030ca451060023124a0548a0200e0601d40800a24400a2a45011c2808a0064208b000511007030022641059008049001448401300030c18109081231de00308888181447c8207e440201430064124c8821001880254202a220c0848605200030c00289041612111100143004424080261001881009267880fa8805a620405444492816001329140400a2204424008149de0020c80c79880fcc006d54017a20063a8035c4000ea0948a0800414000418008280020a),
  (0x64c54664968c95192828283808080808080ff, 0x2400b006424020b101b0300ea20021520122863210124a20005129440c01d410c344148a08a4510249410e34007120206412002c900061800a221810c144088a20240103200414000418008280020a),
  (0x64c54664970c531a2828283808080808080ff, 0x80c40234818109000c31882458204804a28005090080c40204c7ca00fe4005fa002dd10000414000418008280020a),
  (0x64c54664970c55162828283808080808080ff, 0xc412249281688033f4003f8801fc8008300c8604300030cae5005f2000e14105c022d580200144b4480870a02a2501249410014440180c0020a0020a00020c0020a),
  (0x64c54664970c919c2828283808080808080ff, 0xc00460c0a23f0103fa001d02061c480bf2002da10267280378402f202179200072824a6020c34100030c3890831841124a0871a00004140010500020c0020a),
  (0x64c54664970c929a2828283808080808080ff, 0x3f40037a80028891000c32f440142a08991040350801a8200d4040020a0020a00020c0020a),
  (0x64c54664970c93192828283808080808080ff, 0x41620203260812304018c412430d101c6800e24040682403406002c900061800a221810c144088a202401032004140010500020c0020a),
  (0x64c54664970c94962828283808080808080ff, 0x7e8004014440180c004140010500020c0020a),
  (0x64c54664970c96132828283808080808080ff, 0x1b2045c5820d120231408b44019fa001fc80094444800e3000512280194c8822644212a808628820c08480061801122000830020a0008280020a),
  (0x64c54664970c988e2828283808080808080ff, 0x34203031412c00462102908034801702108460184900c2440c42420051310610a0064105840622210028900188800c40403803109014065de001630c0684060628258008c4205210069002e042108c0309201848818848400a20621831841300118840a4030a20280c95a809ad040d6c006b50018c2800614200b81084230604240c430001860c0848421180c44400511005c1002e0410584030a20280c818860840a4c004656880af14005a042fc040cc092060510c4184280190070c0054841058400b820802600061800a2206c060310c0188880c4242d01173a007bc0020612280064200310040c410092fd000fe400400a240140c000830020a0008280020a),
  (0x64c54664970d119a2828283808080808080ff, 0x1f808105a094b2042894058008c49281007060014440051220051005090a006504888410c20c0a23d8102ed80176802900288409183029056a023f4007f2002fb0016da000c084800618db100b65004b202289410925040020a000418010500020a),
  (0x64c54664970d15132828283808080808080ff, 0x7e0207f0103f8081fc0409400c8036040c8301810c1042904013001432102460085481484904888412424003200909004860012280091102012401b08280190c0860823080143205218006c20036040c83082444100288100e00051202424100288090902048c41242009142204a5ae004066127f0007f40032c82005212012120409180a42402131412220036040190c0243000854800e30824841810c10028800a24080700122820031060521ae04005a825b28025901144a08492820c0848006180112200414000418008280020a),
  (0x64c54664a64c56192828283808080808080ff, 0x806402031020190040b144a20d90406c9002440300103200083001050010500020a),
  (0x64c54664a68c55192828283808080808080ff, 0x12480801032004140010500020c0020a),
  (0x64c54664a68c94992828283808080808080ff, 0x1642461a200641200288928848511124928801d44000e300030c0028914448860830575006b88052282124a0801032004140010500020c0020a),
  (0x64c54664a70c519c2828283808080808080ff, 0x9250400414000418008280020a),
  (0x64c54664a70c529a2828283808080808080ff, 0x51a8000d41006a020020a000418010500020a),
  (0x64c54664a70c53192828283808080808080ff, 0x8026020920400a2fc040fe8004c3404b2404d90406c90001a04401032004140010500020c0020a),
  (0x64c54664a70c54962828283808080808080ff, 0x3f4003eb001002896e50029d4016e800a2501249410014440180c0020a0020a00020c0020a),
  (0x64c54664a70c56132828283808080808080ff, 0x80064102a08823052204800d81002888150c1000c8020311440c860c240d502a24505128800286401b089540851282289404b2404628826c80401806522018c004600144820908400a2fd000caa02364010c5102d90406c90000061801122004140010500020c0020a),
  (0x64c54664a70c92992828283808080808080ff, 0x14448802a44005121820c1be004006186ba00b5c0050a8213880801032004140010500020c0020a),
  (0x64c54664a70c988d2828283808080808080ff, 0x1f9001c00460310c080145b0480d82043184101406406124d82025e400c6282579801a5c107e4007f80020b822a5d005ae000c34109c404630900184880061801212004140010500020c0020a),
  (0x64c54664a70d11992828283808080808080ff, 0x492824b202289410010320020a0020a00020c0020a),
  (0x64c54664a70d14932828283808080808080ff, 0x3f40036e800b710036d001b620092504a25044b20200061801122004140010500020c0020a),
  (0x64c54a54570c549c2828283808080808080ff, 0x25300261820019000a220814401059080344098608812428034200190a044451049640c09d012094b04285821424900164910248012a840032040324d4904d904103c80803818a04440028944824a294058004c62092000c3020504204902005200606229410a2504070210380881c024e8404004140010500020c0020a),
  (0x64c54a54570c56192828283808080808080ff, 0x1d08080f82007d0002a0601a044010320020a0020a00020c0020a),
  (0x64c54a54570d14992828283808080808080ff, 0x4528201602401032004140010500020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20430000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x64c54a54968c56192828283808080808080ff, 0x1f4000ca08065100c141060a200103200414000418008280020a),
  (0x64c54a54970c529c2828283808080808080ff, 0x102288005921002900d608400a4060190812100d608701a0282910300c88014902288fc040de500481118305021024204024afa0035f001ee800c7e001f0a0001818001863a10101f0400fa000350401a80860a0830510004140010500020c0020a),
  (0x64c54a54970d12992828283808080808080ff, 0xd41001032004140010500020c0020a),
  (0x64c54a54970d188d2828283808080808080ff, 0x610c2081212091106043050222005c080c484305022005240032040908100927c2800121200c6880c830035200201c014064e840407d0003e0800d41006a20182820c14400061801212004140010500020c0020a),
  (0x64c54a64370c549c2828283808080808080ff, 0x94c040381401c024d410400414000418008280020a),
  (0x64c54a64370c56192828283808080808080ff, 0x4aa0201f0400fa009100c02a0601a0440103200414000418008280020a),
  (0x64c54a64370d14992828283808080808080ff, 0x96404249410160240103200414000418008280020a),
  (0x64c54a64670c54992828283808080808080ff, 0x100290a114000a222841200548860920005121820c100290401300f0400781003c0401e00401032004140010500020c0020a),
  (0x64c54a64964c56192828283808080808080ff, 0x806402031020190040b132208660823200924403001032004140010500020c0020a),
  (0x64c54a64968c55192828283808080808080ff, 0x200520402488014820098f9040ba9013e4803ea004fd0009cd044e6a03f60012ba8035c40124a083021818109032820194400103200414000418008280020a),
  (0x64c54a64970c519c2828283808080808080ff, 0x778005bc8003021818109000c31bc2009250400c0c0300c98c209298080020a0020a00020c0020a),
  (0x64c54a64970c529a2828283808080808080ff, 0x1f2803fc0016e810375001ba2005150464a024c88200d41006a020020a0020a00020c0020a),
  (0x64c54a64970c53192828283808080808080ff, 0x400a4080497e0207f4003fc001f54007a90001a04401032004140010500020c0020a),
  (0x64c54a64970c54962828283808080808080ff, 0x30282001860c0849d280810092012a8001449883080e05040062200310201240e042fc040fe8007f2003fc001f4a007a6000014440180c004140010500020c0020a),
  (0x64c54a64970c56132828283808080808080ff, 0x289061ba040dd4006e88014541244030007181810c001448180652a808628820c08480061801122000830020a0008280020a),
  (0x64c54a64970c92992828283808080808080ff, 0x40130400a4fc040fe1005f2803fa001662024c88218804801032004140010500020c0020a),
  (0x64c54a64970c988d2828283808080808080ff, 0x8026020124400a4fc040ff0007f4003ec400f6400002c90014440a032662023184118c24006122189040c48080061801212000830020a0008280020a),
  (0x64c54a64970d11992828283808080808080ff, 0x801481009220052080260f6803ec8001810c0c0848006185b5006da004b202124a080103200414000418008280020a),
  (0x64c54a64970d14932828283808080808080ff, 0x100290190609b0121814403d8401c424921820804908123124a05c4084c0046104613f0103f8401975007b0013f8003ec8004da8036d000a2a0932210964040c0848006180112200414000418008280020a),
  (0x64c54a64a70c52992828283808080808080ff, 0x3610101f0400fa000681101a8200d40401032004140010500020c0020a),
  (0x64c54a8ca68b14992828283808080808080ff, 0x4088c84444241111001882109200592005488104c406242300921804880061800a222044642222120888800c410849005488c02486012228a88300191288180621228a82141090209200444c84444241112001900306200d090188600c42460182080c9001c60006180051230092084248a2a085042410051041240801480da080640c0221801e4805150438890002c90104c406242300921804880061800a220310c00c1881b4100c81801029022180080b128a084928203e800e2a0001032004140010500020c0020a),
  (0x64c54a8ca70a529c2828283808080808080ff, 0x109491c14400246401c24080c948a80b00098005122884c02618120889022882821204124200191ae041df0008b0248a0848200a208248100290052c806702c002625140808a8400b2400289145060a08495941095c10030188050c4c006404c300300c8180646012497801302130e0a207013004c300048c80381922a02c0026180490180640183000289006061b08216b801031096b8107042892e042300920301880c42409860011210060600449001c0c4a281026180130912f00291501502133810909450291501702110130c0c0064300920201c1b08216b801040380188481806400b240338100606000a24904440112401014af3003f9001be800cbe000c02440030c9790048a82128a08d84040020a0020a00020c0020a),
  (0x64c54a8ca70b12992828283808080808080ff, 0x1084900548a04510904448006404124042124015228114424111200190200a208248100290120c4c00646c2081c4440d704207a0815c1103e0800c43007a080143103218003430090620310c0089080449007a0803d0403c04a0f41007a0803d0401e808190c007a0803d0403c04a0f41007a0803d0401e808190c00152203d0401e8201e02507a0803d0401e8200f4040c860002893e44001f0100906201121010160a2a08711203009218048800618d84049150403e800e2a0001032004140010500020c0020a),
  (0x64c54a8ca70c560d2828283808080808080ff, 0x3d046481201b04407a0807c1060013120888504300192401018988288040620102c005c0800a249240c06291005c0800a249240c0541802a063240319200c03d04002889c820807a082821264806249440601240059200288818065ec801fe000cbe001b0808e412007d001804880061801212004140010500020c0020a),
  (0x64c54a8ca70d148d2828283808080808080ff, 0x3c04a890193b0119f800eec004c02492b012a24064bc0424944000b243009200288814065fa00197c004bc80249410d8404492821804880061801212004140010500020c0020a),
  (0x64c55254370c549c2828283808080808080ff, 0x305040020a0020a00020c0020a),
  (0x64c55254370c56192828283808080808080ff, 0x60a08010320020a0020a00020c0020a),
  (0x64c55254370d14992828283808080808080ff, 0x60a08010320020a000418010500020a),
  (0x64c55254670c54992828283808080808080ff, 0x1a1228052640210014445080cf70008c1033dc0025080c1820608124040908408a020450102220014445080cf7000805488a10199008800289102220608182049008046289412894100f0400781003c0401e0040103200414000418008280020a),
  (0x64c55254968c55192828283808080808080ff, 0x291010010320020a0020a00020c0020a),
  (0x64c55254970c519c2828283808080808080ff, 0x2c940060a083051000414000418008280020a),
  (0x64c55254970c529a2828283808080808080ff, 0x146a00182820c14400d41006a0200414000418008280020a),
  (0x64c55254970c53192828283808080808080ff, 0x203101a4902214401a1800d0901ac100a0a40152400a9100916100385820c0180c1400320110b0408a01024201290802a454084818281400320014444088810242040248080c40204cf50047f0007bc00344a08068110c141060a2001032004140010500020c0020a),
  (0x64c55254970c54962828283808080808080ff, 0xb2500182820c1440014440180c004140010500020c0020a),
  (0x64c55254970c56132828283808080808080ff, 0x3bc0035e800af100512820180654a808182820c14400061801122004140010500020c0020a),
  (0x64c55254970c92992828283808080808080ff, 0xa15040c141060a200103200414000418008280020a),
  (0x64c55254970c988d2828283808080808080ff, 0x50296002310814806124024260221606030402062a7410d3a107d8101ce801a7c00ab1100188a00a0520309200818900188403a4a440c7100328454000b24201510280c90c3080b822e2404218680198301a0a218a0c044a0860304408a02044408121124a4580384a440c0394810c34142a02e204271028062700ac420e20440060c80d60806124050190310c002e0430502005111022204090810092bd800f6c007bc0035b800ad9002b10128541006122182820c14400061801212004140010500020c0020a),
  (0x64c55254970d11992828283808080808080ff, 0xa24040c141060a20010320020a0020a00020c0020a),
  (0x64c55254970d14932828283808080808080ff, 0x144808182820c1440006180112200414000418008280020a),
  (0x64c55264a70c51992828283808080808080ff, 0x2494101a0440103200414000418008280020a),
  (0x64c55264a70c54932828283808080808080ff, 0x9f002fc200510a0a8109060818a25400c106124a05b00840112c2411110018810484fc040006c210a144408a01004c600132444300f102070210380881c02568808a2504249410006180112200414000418008280020a),
  (0x64c5622c370c551c2828283808080808080ff, 0x3030200414000418008280020a),
  (0x64c5622c370c561a2828283808080808080ff, 0x3030200414000418008280020a),
  (0x64c5622c370c96192828283808080808080ff, 0x6060401032004140010500020c0020a),
  (0x64c5622c370d15192828283808080808080ff, 0x60604010320020a0020a00020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x64c56234370c549c2828283808080808080ff, 0x100188a004c40062008149281494f01010452106283401080071800289006061410c8614904a0512494401ca8149090d818002c8600381804a600051102119000e3000512020b20381808314009848480a268030340091a004402031282190c2920940a24928803950292121b03000590c007030094c000a22042320381808314009848012a8001c612824492502480a268030340091a00440102953c04003030400b0181840406092824492502d00440c0a21281440b2180253000288800e3030308020b211824803818418a030a48282191241240e5400423224940a921200e06004c2424051340181a0048d002201018803030400b08114924940a9302090144d00606801234008802052d81400406084011949808200582504888016004164504321870201b44001c0c00511185280c2920940a2492880395029212120348d818003818083140098600038c0c0c2080160400b0020b20095429e02092502a4c0824051020305a00c0d00246801101c0854f80049282526080606043030400414000418008280020a),
  (0x64c56234370c56192828283808080808080ff, 0xa8480683004060b40181a0048d0022010188080c402058f7000fa9003d50014f800a540403e0801f4000a818068110c0c0860608010320020a0020a00020c0020a),
  (0x64c56234370d14992828283808080808080ff, 0x8214430308080c1408a4b60501a008818144104248203042008c0660624940a490180c81800d0c006848090c0025501808608023000a2441092058280301600342490144080c168030340091a004400511012120040a5ee001f6400249412990414c808058090c0c08606080103200414000418008280020a),
  (0x64c5624c370c531c2828283808080808080ff, 0x203124030b041800030c8006424050a00190940a4fa040a48c1200190418a0fa04081a831402a404a48011a1008d200d418418a0480a140032003060018182829264841200584404a4a4c200091601309001c0c02521001c6120185820c00018640032120185820c00018640032120285000c84a052008d0a00190418a02829264841200584404a4a4c200091601309001c0c0252401290800e30900c2c106040032120185820c08006424050a00190940a4fa040bf02000468549840891840091601309001c0c0252401290800e30900c2c106040032120185820c08006424050a00190940a4011a17d0205f8100f4500800641062800d418a0152035060129208314090142011a1008d22001900183000c0c24030b041800030c8006424050a00190940a48006410628120185820c08006424050a00190940a4fa040bf020120185820c08006424050a00190940a4fa040bf0201e8a01000c820c5001a831402a406a0c025241062812028402348800640060c003030900c2c106040032120285000c84a0527d0205f8100900c2c106040032120285000c84a0527d0205f8100f450080064106281402a404a4820c5024050804691000c800c18006061246089230206d107d0204048b0007184806160830200190900c2c106040032120285000c84a0527d0205d88800234280064106283e81020bc0806d107d020520185820c08006424050a00190940a4800641062801b44004a48500a90129208314090142011a1008d22001900183000c0c7d020520185820c08006424050a00190940a448061608302001909014280064250291d8881000c820c507d0204178100da20fa040a4030b04181000c8480a140032128149000c820c5003688009490a0152025241062812028402348800640060c003030923020358202d12004684023480051102f020c0064418a0480a1400320030600905804c2402d032930100c05218288040610046900030c4a09124050a001901018410049608120080c40204cb6c0052608060a083050200414000418008280020a),
  (0x64c5624c370c56162828283808080808080ff, 0x2dd0014a810182820c1408014440180c00414000418008280020a),
  (0x64c5624c370c929c2828283808080808080ff, 0x4888499882092304c9180648823244058008c4a09210628060a201018480064311211889094901834029331200082c41018410049006060100e0800c4080c2240512045103049020058200310203082009266208612111988094980830019026180100e0018300203201019000618cc440a4c04012130c00658004c06222031180130c008070001860060c0080c802248011215370001b84001c0c0051152608060a083050200414000418008280020a),
  (0x64c5624c370d119c2828283808080808080ff, 0x9210400414000418008280020a),
  (0x64c5624c370d129a2828283808080808080ff, 0x6a0800414000418008280020a),
  (0x64c5624c370d13192828283808080808080ff, 0x18680889181248c10a214982088c1006240511202841028c00592184860c341002342a760060811120288800c400a920c448a09110510a410851400b080468404262c10446080312028890142c102224051042144800c428e06412220a214808464c102224051042144800c4c1022240511001885142438a1053b0000468582044480a220031002a494ec00011a1010988c2430311220038c1322801a4240030c28a1224030b04019002c220252008d0802a4804262c1060001c61001880030c20646530140120a4048608910641222020519000c800186008d0b9d00186840500a90c448b2420890142c10064b014b04180518a428e12530140120a40204c080c2103230e290104888080c208024ada0214c81006c11006848014440680ca6410532020e282071500308090c141060a040103200414000418008280020a),
  (0x64c5624c370d14962828283808080808080ff, 0xb2500182820c1408014440180c00414000418008280020a),
  (0x64c5624c370d16132828283808080808080ff, 0x14e80038a8003a1001d0400e808182820c1408006180112200414000418008280020a),
  (0x64c5624c370d188e2828283808080808080ff, 0xc140800a240140c00414000418008280020a),
  (0x64c5624c370d190d2828283808080808080ff, 0x31302182820c1408006180121200414000418008280020a),
  (0x64c5624c570c531a2828283808080808080ff, 0x10188158180113200e064528080469000512490c2648208604258208488124080248205046c04276810324280821480234800511001c600061800512490c2648208c0144302122085244090b041818208410049040a0a001900245804a286081200284804062010263b50019282114a0800414000418008280020a),
  (0x64c5624c570c55162828283808080808080ff, 0x1ee001fa80080144b9680174a00be4003b900194820a25048a504452808014440180c00414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x64c5624c570c919c2828283808080808080ff, 0x12133000980612206218008930809485182218d010406302114400a2206e100070300246400a22c91042102900c249848840622873600293080a251004c2400144b09108cc0a00509928814b2440851a0802426018488044980030c0091900703021144c44846622003114198840cc404a4c0428940b2420871820300196001302134882184202520070300246400a22c9104248431081480c450e6c0033101293080a251004c240014482134806124410c200850804288418a088124007030211447120228d10146820e34000484c01126101290188a0840a45128802618000a24109a407282018492204900484c30051008930809480c4240622821029144a2001c0c0309202618000a251230828d100c682062444404a400e0602618000e30040640018600144821348108a288124040630203180406400186024161043092025802426180288044980612404c24042289043091024802032008510042854905020c500201c1448a11230249086648120634103122228d100241600246401c0c0051164882324018840a40622800914801649100c280064000c300144510248084d204228a2049000a2206e10400320a34400123204c2400703001649100c280064000c300144520252c9006210290188a00051251228448c092421831a0818911440908a344009058009190070300144592208c9006210290188a00245220252002c9220185000c80018600288a20490109a408451440920014440dc2080064289442246059220818d040c48880246401c0c0059244030a001900030c0051148094b24018840a406228001449448a112302490866481206341031222009190070300144592208c9006210290188a00245220252526020a341068052062121c4808c0144404a4062120310c0188a0840a441061248432246100905800e0604228a20490007180018640032000a2482184800640028888314006124084d22086129b8000dc0804c30007030211440e05266012330181988400c4504205204269104308a25100028964841224605923000038c000c3000a240612420c500201c004284800c4181090201c0042880214200e06289409246059210418d101c4880c00658004c0091900893004288109a4084d25241400c24808070a6e000370800381800512010a200850904308108a2fc040824162204903070289181248430a344000b24c910400144821145100c2c9006331080016480030c0028900288804cb001c0c084514409200144401c0c0622800914880948307020028904228a20491488c000592000c3000a2400a220132c007030211451024800511007030188a00245220252526020a34106805206c120c1c0a246049210c28d10002c9324410005120845144030b24018cc42006e101468800246401c0c00289002c900061800a220132c0070300246400b2488061000c3001445202526624028914324018840a40622800914880948cc404183810014482114510248a44600370801b8400c4504205228944224605100c289106248c1063410312220091900703000a2400b240018600288804cb19220800919007030211451024266220331201448a19200c42052031140048a4404a466202146820d00a409058030920426900c2494dc00662025241401b84001c0c00289042288100e07120230051101290188480c43006228210291041849210c89184024160038180612408451440920124a4cc41006e04026180188a0c448466202524140a344031a081891103708003818108a204038001c600061800512410c2008509001883021220c50040a082051001232181090201c08016133209040381002c0624442059000289002c9004498400b018109002c9040b200224c20058024949909200e50262242524141440a43122200e06026180080c8404a40482c0c084801648a2510009194cc82401648205901804c0c0848100e00406418911036090188480807020058001448120b000b2404c245a404a920a07101238901146820124a4c849062242039412920a0a2052512880c4888a34403021200592026180120b008070020320370800381830702662203310400246430212040381002c040b20005120059200893080160092520059228944063410312220482c0048ca6641208070200580c4888100e0400b0189110c68201b0482059000289002c9004498400b018109002c9040b200224c20058024949909200e50262242524141440a431a0818911007030130c004064202520241606042400b24512880048ca6641200b24102c80c02606042408070020320c48880164820590181090201c0080c83122218d04036090124a4c849062242039412920a0a2052512880c6820624443021200592026180120b00807002032037080038183070266220331040e34011230220c5000288b2441006124c0046026180100e00c45042052248c122460400b2489106008930124a43021203581311210a30440245204c300028882134806b0262242009148130c000a22084d25a5044e20307101203581311210048a40986000511042692d28227101828d041c48080d604c448428c11009148130c000a22084d201ac09889080245204c3000288821349694113880c1c404a404a4c8490035810394090814892304891814488300449809252189111c6080e20456941100592002888604240406438c101c40486341071a00a6a0852414080160ae500072820241600d4840e052a4848036091440a43070242052248c0863410710a028c11104260130c0040640132c0c08488016000a2220c507a9005889094105802a26289142246099220428d041c60800909860032c0026018488188880c45001126002888048a409058181091062808016008070030920284c80a8980905851288448c132440871820024261800c80c2440c44401126210293001180c45018109106280100e0400b0b4a08da5807d0903ea401f6200b31103e090200a22002897350029b800cc4208812408164000a2408070005111002c00c24806122011264409200061830212080c620861004284109a4c910460023002464840a40622810129293080a25101810908164000a2406b0206e20289140188a0404a4102c8039409081489230489181448830134854105828d0414608863404302122005800288821348ae500072820261200d6040dc40512280311408094820590072812102912460912302891060269081ca094105828d041c408813090710a038c1048096060424400b0005111062800c2481018c410c244092200190109a42025201ac081b88051a0828c110c680801444109a4102c8210291448a00c45020252009148130c0ae50075280039412920a00905803581037101448a00c450202520816401ca04840a449182448c0a2441809a4207282504160a34107102204c30026120e2140718209012c002888831408218488124400320a3219226506603001ac08203180071880064024949988080e052a480c146820e2044710a038c1048986001445ccc006621028814944a049230242052648213242098008c90129000c3040b200051200592106281043091024880064000c300144430212891810c682062444404a428d1044090b001180986000e0610628001444840a403031448c2324601000c8080c60c084800e300030c00289018490100e00214240062040a2040124109a4410c21460888094809848080c6208612001901028808451440920014440dc20062120085081b840a20520482c40032100188404a406212008509448a1123020059220861144a209210cc90240c68206244451a2000e06042a800144592208c9006210290188a00051208144040a08014443021220c501c48082031830212011261012901884809252072820406306042406b0206e20146820a304431a0218109002888213480e504102c8210291448a00c450202520406300449802452a4828024162404b14909006c120c6820e2140518222084c44e8242031830212005111062810430910248010a14003202051020092010a20085080c24801c0c0845120861020505000c804c24039440188a0840a45128800144a001900051208144042690124a40dc0804c30007030211441028207029330091980c0cc42051029289409246059208406228210293240199210490129000c302051010282005110c084883140109a42025201ac081b88051a0828c110c680801444109a4102c8210291448a00c45020252009148130c0ae50075280039412920a00905803581037101448a00c450202520816401ca04840a449182448c0a2441809a4207282504160a34107102204c30026120e2140718209012c002888831408218488124400320a3219226506603001ac08203180071880064024949988080e052a480c146820e2044710a038c1048986001445ccc006621028814944a049230242052648213242098008c90129000c3040b200051200592106281043091024880064000c3001444302120814408024b2420912302c91800c084800e300030c00289018490042840406400c0c0060c293040a250400414000418008280020a),
  (0x64c5624c570c929a2828283808080808080ff, 0x11220800414000418008280020a),
  (0x64c5624c570c93192828283808080808080ff, 0x1a12034300c0848014440680c020b1005490e301120252660303310830d08110242c34023310401a8240c4502ac129468200d0180682400d0c0c084800618090520203214649060e051024828d040068618a2486151030a823301830409004162020b1006860048b001a12034120c0848e21111024800d0c0c086020510840a4308501842410814801a181810908024820505000c862892185440c2a08cc060c1024010588082c402458034120028881a24401a12181090028880d0180152430a8201058860a1831a02c10241c6020e304071a009012933018198841868408812161a011988200d412062281560940d0480680c30a8201058860a198204838c041c6080e340120252c342044090b0d0080ec1066030331081988200d412062281560940d0480680c00d090c0848006180905201026331010c20240103200414000418008280020a),
  (0x64c5624c570c94962828283808080808080ff, 0x10588140640254200186010193000998004c010297e800664410ee400c280628940800a25cd400e6c004c8808014440180c00414000418008280020a),
  (0x64c5624c570c96132828283808080808080ff, 0x2032249431988219030866210185090188c128262a541052a021988092225088121010190040b1fa00199101001c6000a24400b0c80c2640430188c001b020051101b03000e3004064040380081638c018022520542844090800a240c46000d810028880d8180225205428010190040b1102420038c001448150614a81075208d4a822911400ec100541833104018860851840038c3a5203d410352a0810049040a0820510eb401fd000d2a0219880860032e702073a0039c800ed400991040c0848006180112200414000418008280020a),
  (0x64c5624c570c988e2828283808080808080ff, 0x3e2103b1088081447c8207f4003f3001e6c00735001dc800cc420895040c4c0800a240140c00414000418008280020a),
  (0x64c5624c570d119a2828283808080808080ff, 0x229410a250400414000418008280020a),
  (0x64c5624c570d15132828283808080808080ff, 0x8a5040c0848006180112200414000418008280020a),
  (0x64c5624c670c53192828283808080808080ff, 0x4023200190200920122c008130040980406228606321092910306d020368081840481a04592080c90206480232400801032004140010500020c0020a),
  (0x64c5624c670c54962828283808080808080ff, 0x3dc002ea410772001b8040014440180c004140010500020c0020a),
  (0x64c5624c670c56132828283808080808080ff, 0xf7000fe8005e6803f6001b74003b50000061801122000830020a0008280020a),
  (0x64c5624c670c92992828283808080808080ff, 0xa181980458a440c311210120a4cc440c910404229320090840a40622814303002a4450c0c00289002888044912221205909005490120a5900c081061040e10006180224202032640210401242009208046331010c202401032004140010500020c0020a),
  (0x64c5624c670c988d2828283808080808080ff, 0x40e10425042009210049040232d70003130218b800184880061801212000830020a0008280020a),
  (0x64c5624c670d11992828283808080808080ff, 0x1407102d41129018a2450c8060200310421443061890129608908108c9122483090c252031448a021a82081c1040e1060c30210a240062005491d0b006b500010a1530140168a002142024242ad4001b04400a2228606042292990214c8808b50402c488162240b502410c24c8860c24312025264212252031448a021a82081c10c186080948210a240062005492a883116a0806c11002888a18180b412410c2185440120a54c050a6440042290a18180b41204829208610a18180051200d090a038860e10411a44a4420360880144401d0c5102928940b044849210c8918420861002a486151024070042290034300905280161640301001880486002424480948120a402142010a27e0204006199008410049080248201194c820a6404289410c20240103200414000418008280020a),
  (0x64c5624c670d14932828283808080808080ff, 0x75a00532080006180112200414000418008280020a),
  (0x64c56254370d12992828283808080808080ff, 0xd41001032004140010500020c0020a),
  (0x64c56254370d188d2828283808080808080ff, 0xc14100061801212004140010500020c0020a),
  (0x64c56254570c54962828283808080808080ff, 0x7c420400619e1084f4840081213e4103f6001eb400f5c00400a25e9400ab50057a00144a08e84108a504452808014440180c004140010500020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26670000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x64c56254570c56132828283808080808080ff, 0xea408812452a1001509001b0800d812003108016020484400621002c040908102820814402a06020318a04443021801018880160800c4102420812102050514a0200a1903a902204914a84005424006c20036040a830028a2040630c08600406220058001c6140888800c408141081213e4103f2009f9001fc801460a19f60013560852a04015031d68018a501001448080c40205808141081213e4103f2009d90817c8014c1818cd022182867d80041d4214a820a540802a063ad00314a020038c00144818065ea4008f500185411d080956a008a5043a10400061801122004140010500020c0020a),
  (0x64c56254570c92992828283808080808080ff, 0x224410010320020a0020a00020c0020a),
  (0x64c56254570c988d2828283808080808080ff, 0x762000184880061801212004140010500020c0020a),
  (0x64c56254570d11992828283808080808080ff, 0x144a0801032004140010500020c0020a),
  (0x64c56254570d14932828283808080808080ff, 0x229410e8410a64102894100061801122004140010500020c0020a),
  (0x64c56264370c54962828283808080808080ff, 0x1f1081f4840040613e4103fa001f9800fa5003d30016e800b4408249410014440180c0020a0020a00020c0020a),
  (0x64c56264370c56132828283808080808080ff, 0x5aa000006180112200414000418008280020a),
  (0x64c56264370c92992828283808080808080ff, 0x5a204003e20612120242648016300098840a406228031110120a408858208510068612028800b243040c240510205185112230444408a220019061a8010246210293000992005830450182220821440905220252408a2002a480c4240038c008532045040c4500038c408a20164240c444480a22003100061800512080c24a23000909801d0c4918164811000e3000512c9082600132400b061a203090c006860c2520480d010149200310042980b21206228031112511800484c00e86248c0b240880071800289648413000992005830d10184860034300c45000a92184a40901a02029240062008530164240c424001860406084013000a2201124144448082c5000c80814614448ad1100608a030444144448082c4480e080064040a30a22446081800289040610203042009800186008908080c80103200414000418008280020a),
  (0x64c56264370c988d2828283808080808080ff, 0xd211206606378400e2a2010aa4d020c640a090911968810662086002312c2416888010246084a2020518608a03044400144820308101821004c002c90014442048c109440310c02051800512200580310901888890144030b04003239c08220098002893312002030810182e7400d3e005aca01de001b4404331010140656b8004b082018488006180121200414000418008280020a),
  (0x64c56264370d14932828283808080808080ff, 0x5b20000061801122004140010500020c0020a),
  (0x64c56264570c55132828283808080808080ff, 0x1a2088652020300c8148602048cc00460c0848604301018c00511040a2320309688103040c1820c003610851840814104063060430801c2881212003100a2840143200d84214608205041018c1810c688123203043070894424488132281440514200a194801602031830218d102420921220490608a040062738107d50015ca004ad80040a0ad110001b0800d811820c1d68020a43030450006c080321860830f50200c0860205041018c881240145081486002450012222003100488808070e7800dd2802d1010ca40405a820300c8801606ac104a9815a2041d580051ca0881211002c0042a41018c1810908123220490608a030444040a202050410282412423212801806408858c00261820c0801616881075600147280e14108248440062182280c10612005805a88001c60042a590182c81815a2021909418004c412422003108016051c24200580c086228144800c488121040a0a00191ce041f7000f3c004e384060c2406029329010e1441688109002c450888046b0ca42088121001c60042a430218052181c7080e14403050cb44107a8102e940070a0828e12440908048a0024440122201450804888040628a50100144bd4800cf4006520845282000618011220020a0020a00020c0020a),
  (0x64c56264570c91992828283808080808080ff, 0xf44001229031090120a401a18208510c08610430810282c004600850b000992005838c106481200144592208420520c6820634107101298d0403d100048a40c4240482900850900189688801cd040c68206341031a020442c0c6820634107101298d0403d1001884809052010a1200312d110039a0818d040c6820634040885803a810c6820634107101298d0403d1001884809052010a1200312d110039a0818d040c682063404088580028920861082144102821004c03d0434083030704a4430448c0a400b19200cc90240c682000a24088580059200288b24410cc0606620203d1001e8200c42404829008508080c96880803a82018493a804a97501ea012f500956e202b7401ea012a5d407a804a975015b880ea810f54882b31035d801c5a0300909897103ea012f500953e802b35015f800c668818ea018482400511009961988819204407a200095419884092302c900601d4101e82002144010a101849000a25921049002c1c60800ea080750407811156094188a00750403a8203c088ab04a0c45000d0901d4100ea080f0222ac12831140014448750438c10440920120a402142020323310106341030218001861c68001ea000103200414000418008280020a),
  (0x64c56264570c94932828283808080808080ff, 0x19e8000f4209910403d400006180112200414000418008280020a),
  (0x64c56264670c54932828283808080808080ff, 0x11984182c11c320021148404a430450006c200360568810d82400050c860909900842005800144a4442568808b4440042290c114168810c80425a02425109168840075201c128021148404a404232012920094c1688109822402d4400e22420292028320381832018190048c802201018804aa00514407028080a480a0c802550081c1640213200899000c9110c03c4081c0440e012042322003104052404a482605103c4081c0440e0121014901419004aa00190c081c1640213200899000c9110c03c4081c0440e01204626080a482114870c08005110081486083000718002891002c3dc002eb40118206040e2320110200982005800144860818202920804633d0000061801122000830020a0008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)


private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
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

private def checkK (kA : Nat) : Bool :=
  let kD := kA - 1
  let kY := 5 - kA
  let kZ := 5 - kA
  (chooseList poolA kA).all fun pA =>
    if !(!(pA.elem 97) && pA.elem 98 && pA.elem 100) then true
    else
      (chooseList poolD kD).all fun pD =>
        let a0 := countBit pA 0 + countBit pD 0
        let a1 := countBit pA 1 + countBit pD 1
        let a2 := countBit pA 2 + countBit pD 2
        let a3 := countBit pA 3 + countBit pD 3
        let a4 := countBit pA 4 + countBit pD 4
        if !(a0 ≤ 3 && a1 ≤ 3 && a2 ≤ 3 && a3 ≤ 4 && a4 ≤ 4) then true
        else
          let r0 := 3 - a0
          let r1 := 3 - a1
          let r2 := 3 - a2
          let r3 := 4 - a3
          let r4 := 4 - a4
          (chooseList poolY kY).all fun pY =>
            let y0 := countBit pY 0
            let y1 := countBit pY 1
            let y2 := countBit pY 2
            let y3 := countBit pY 3
            let y4 := countBit pY 4
            if !(y0 ≤ r0 && y1 ≤ r1 && y2 ≤ r2 && y3 ≤ r3 && y4 ≤ r4) then true
            else
              (genSubsets poolZ kZ (r0 - y0) (r1 - y1) (r2 - y2) (r3 - y3) (r4 - y4)).all fun pZ =>
                checkTuple pA pD pY pZ

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
private theorem checkK_2 : checkK 2 = true := by decide +kernel


set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97) && pA.elem 98 && pA.elem 100) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA - 1) (hfD : (true) = true)
    (hY : pY.Sublist poolY) (hlY : pY.length = 5 - kA)
    (hZ : pZ.Sublist poolZ) (hlZ : pZ.length = 5 - kA)
    (hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 3)
    (hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 3)
    (hd2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = 3)
    (hd3 : countBit pA 3 + countBit pD 3 + countBit pY 3 + countBit pZ 3 = 4)
    (hd4 : countBit pA 4 + countBit pD 4 + countBit pY 4 + countBit pZ 4 = 4) :
    Impossible (canonPack (pA ++ pD ++ pY ++ pZ)).2 := by
  unfold checkK at hok
  dsimp only at hok
  have h1 := List.all_eq_true.mp hok pA (mem_chooseList hA hlA)
  simp only [hfA, Bool.not_true, Bool.false_eq_true, ite_false] at h1
  have h2 := List.all_eq_true.mp h1 pD (mem_chooseList hD hlD)
  have hle1 : (countBit pA 0 + countBit pD 0 ≤ 3 &&
               countBit pA 1 + countBit pD 1 ≤ 3 &&
               countBit pA 2 + countBit pD 2 ≤ 3 &&
               countBit pA 3 + countBit pD 3 ≤ 4 &&
               countBit pA 4 + countBit pD 4 ≤ 4) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle1, Bool.not_true, Bool.false_eq_true, ite_false] at h2
  have h3 := List.all_eq_true.mp h2 pY (mem_chooseList hY hlY)
  have hle2 : (countBit pY 0 ≤ 3 - (countBit pA 0 + countBit pD 0) &&
               countBit pY 1 ≤ 3 - (countBit pA 1 + countBit pD 1) &&
               countBit pY 2 ≤ 3 - (countBit pA 2 + countBit pD 2) &&
               countBit pY 3 ≤ 4 - (countBit pA 3 + countBit pD 3) &&
               countBit pY 4 ≤ 4 - (countBit pA 4 + countBit pD 4)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle2, Bool.not_true, Bool.false_eq_true, ite_false] at h3
  have hz_mem : pZ ∈ genSubsets poolZ (5 - kA)
      (3 - (countBit pA 0 + countBit pD 0) - countBit pY 0)
      (3 - (countBit pA 1 + countBit pD 1) - countBit pY 1)
      (3 - (countBit pA 2 + countBit pD 2) - countBit pY 2)
      (4 - (countBit pA 3 + countBit pD 3) - countBit pY 3)
      (4 - (countBit pA 4 + countBit pD 4) - countBit pY 4) :=
    mem_genSubsets hZ hlZ (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 := List.all_eq_true.mp h3 pZ hz_mem
  unfold checkTuple at h4
  exact SetTree.mem_all certTree_all h4

private lemma base12_in_target (k : Nat) (hk : k < 4) (T : Finset (Finset (Fin 7))) :
    ∀ m ∈ base12, ofMask m ∈
      (insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {1, 3}, {2, 4}} ∪ T)).image (fun r => r.map (symPerm k).toEmbedding) := by
  have hp_mem : ∀ x ∈ pMasks, ofMask x ∈ ({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))) := by decide +kernel
  have hp_inv : ∀ j : Fin 4, ∀ x ∈ pMasks,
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
    (hAD : A.card = D.card + 1)
    (hYcard : Y.card = 5 - A.card)
    (hZcard : Z.card = 5 - A.card)
    (hTcard : (A ∪ D ∪ Y ∪ Z).card = 9)
    (hdeg : ∀ a : Fin 7, (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => a ∈ p)).card +
      ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card = 5)
    (hsubP : ∀ t ∈ A ∪ D ∪ Y ∪ Z, (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)
    (hex : ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {1, 3}, {2, 4}} ∪ (A ∪ D ∪ Y ∪ Z)), ∃ i, L i = r))
    (hkA : checkK A.card = true)
    (hfilt : (!((filterPool poolA A).elem 97) && (filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) = true)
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
        (fun t => (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) =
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
  have hPdeg0 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (0 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg1 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (1 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg2 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (2 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg3 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (3 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg4 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (4 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 3 := by
    have h1 := hdeg 0; rw [hPdeg0] at h1
    have h2 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (0 : Fin 7) ∈ t)).card := hdeg_split 0
    omega
  have hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 3 := by
    have h1 := hdeg 1; rw [hPdeg1] at h1
    have h2 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (1 : Fin 7) ∈ t)).card := hdeg_split 1
    omega
  have hd2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = 3 := by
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
  have hlD' : pD.length = A.card - 1 := by omega
  have hlY' : pY.length = 5 - A.card := by omega
  have hlZ' : pZ.length = 5 - A.card := by omega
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA2 h0out hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h100 : ofMask 100 = ({2,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => h0out (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hf1 : (filterPool poolA A).elem 98 = true := (elem_filterPool_A 98 (by decide)).mpr (h98.symm ▸ hbr.1)
  have hf2 : (filterPool poolA A).elem 100 = true := (elem_filterPool_A 100 (by decide)).mpr (h100.symm ▸ hbr.2)
  have hfilt : (!((filterPool poolA A).elem 97) && (filterPool poolA A).elem 98 && (filterPool poolA A).elem 100) = true := by rw [hf0, hf1, hf2]; rfl
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hA2]; exact checkK_2) hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 :=
  R38Unit21Proof.solve_all
