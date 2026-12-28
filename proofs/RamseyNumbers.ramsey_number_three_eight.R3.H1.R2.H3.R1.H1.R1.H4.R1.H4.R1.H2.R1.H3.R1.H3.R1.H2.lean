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
  (0x70d11a2c370c551c2828283808080808080ff, 0x703000020a0020a00020c0020a),
  (0x70d11a2c370c561a2828283808080808080ff, 0x70300001050010500020c00828),
  (0x70d11a2c370c96192828283808080808080ff, 0xe0600010320020a0020a00020c0020a),
  (0x70d11a2c370d15192828283808080808080ff, 0xe0600010320020a000418010500020a),
  (0x70d1262c368c951c2828283808080808080ff, 0x303020020a000418010500020a),
  (0x70d1262c368c961a2828283808080808080ff, 0x30302000830020a0008280020a),
  (0x70d1262c370c931c2828283808080808080ff, 0xc0c08a0a085050200414000418008280020a),
  (0x70d1262c370c96162828283808080808080ff, 0xc0c08014440180c00414000418008280020a),
  (0x70d1262c370d131a2828283808080808080ff, 0xc0c08a0a0850502000830020a0008280020a),
  (0x70d1262c370d15162828283808080808080ff, 0x3030228282141408014440180c0020a000418010500020a),
  (0x70d1262c370d190e2828283808080808080ff, 0xc0c0800a240140c00414000418008280020a),
  (0x70d12634364c561c2828283808080808080ff, 0x1040a2180861404480303040092080c1100248203042008cf3800fac0075700147a00e39006ad0000f41070700181810c0c10a0a085050200414000418008280020a),
  (0x70d12634368c551c2828283808080808080ff, 0x82051082290120b1088a0180861002482030440092080c108023003818024509440662602288065d604002929007090606100245000c18006060048880c24204424009110080c5e3401f5800fcc007ce002d2410692801c1c00194100ca20282821414086060430304000830020a0008280020a),
  (0x70d12634368c561a2828283808080808080ff, 0x38380032820028480ca20181810c0c10a0a085050200414000418008280020a),
  (0x70d12634368c949c2828283808080808080ff, 0x30600b212064123081400342402052d6820022120040a404064d780080288b5b0012c82038380349041a4a00c2012181810c0c10a0a085050200414000418008280020a),
  (0x70d12634368c96192828283808080808080ff, 0x1800a4082620540c032090040b004064044306b81035d000a241805d044b2080e0e003030218182141410a0a040103200414000418008280020a),
  (0x70d12634370c531c2828283808080808080ff, 0x20310081339808070700181810c0c10a0a085050200414000418008280020a),
  (0x70d12634370c56162828283808080808080ff, 0x15031880c028089006c206021840092080c1100248203042008c5122401290815060a2448011293088480d424a240ce6010730083100c0a244803509009130080c5ce800e60201c1c00a0a0850502181810c0c10014440180c00414000418008280020a),
  (0x70d12634370c929c2828283808080808080ff, 0x2032002888038194ba00a590172c803188800ba080622202c848174400dc2006e20012130188a18805000c0c0048c80381800a22c4030281133964018c44005d040311100449002242f5800fcc007ce00270700181810c0c10a0a085050200414000418008280020a),
  (0x70d12634370d119c2828283808080808080ff, 0xd820181810c0c10a0a0850502000830020a0008280020a),
  (0x70d12634370d129a2828283808080808080ff, 0x1a8206060430304000830020a0008280020a),
  (0x70d12634370d13192828283808080808080ff, 0x21190014440ac0c600290320600d019ae800e4801289033100c00486051206724101800a40204ce480849a020e0e0050504282810c0c08606080103200414000418008280020a),
  (0x70d12634370d14962828283808080808080ff, 0x12a800814809091880c0c4050032062091403010c00d841002482030440092080c10802324b04125808e5020728040e0e00d241069280308048a0a0850502181810c0c10014440180c00414000418008280020a),
  (0x70d12634370d16132828283808080808080ff, 0x31c0800e8400741003a020a0a0850502181810c0c20006180112200414000418008280020a),
  (0x70d12634370d188e2828283808080808080ff, 0x50502181810c0c1000a240140c00414000418008280020a),
  (0x70d12634370d190d2828283808080808080ff, 0xc0c10006180121200414000418008280020a),
  (0x70d12634564c551c2828283808080808080ff, 0x281090c0610030304009208141100248205042008cd5a00030488606043030800414000418008280020a),
  (0x70d12634564c561a2828283808080808080ff, 0x50212180c2100248205044009208141080233e4102e3411f9800f9c007d6003ab800d5a00030488606043030800414000418008280020a),
  (0x70d12634568c551a2828283808080808080ff, 0xa18005090e0e01e3401f5800f9c006390411ca00065040328806060430308000830020a0008280020a),
  (0x70d12634568c949a2828283808080808080ff, 0xa04243018420049040a0880124102821004600288b5b0000750496410308048606043030800414000418008280020a),
  (0x70d12634568c95192828283808080808080ff, 0xd702049b0135c80118a0896404619013820440c82428d01309441800a4a24180321200548811090024502810902098880b0840582180c2400380401182008c20049140848104c440584202c10c0612001c04009208141040a20a042408262202c20c0612001c02008c10046100248401181028808141005488a042408262202c20c0612001c02008c10046100248401181028808141140848104c440584180c2400380401182008c20049080230205101028203a880014481904808860d7020009140080c807504964100c0c08606100103200414000418008280020a),
  (0x70d12634570c531a2828283808080808080ff, 0x10188a04243018420049040a09001a0102821004628903144891cc020c4028025140028480406201026730100606043030800414000418008280020a),
  (0x70d12634570c55162828283808080808080ff, 0x31a08181810c0c20014440180c00414000418008280020a),
  (0x70d12634570c919c2828283808080808080ff, 0x140848603080181820049040a088012410282100467cc004606043030800414000418008280020a),
  (0x70d12634570c929a2828283808080808080ff, 0x140848603084009208141100248205042008cc68206340831a8000d42006a08035010606043030800414000418008280020a),
  (0x70d12634570c93192828283808080808080ff, 0x1a12181821408480144526804e48080c0c0860610010320020a0020a00020c0020a),
  (0x70d12634570c94962828283808080808080ff, 0x63410c2012181810c0c20014440180c00414000418008280020a),
  (0x70d12634570c96132828283808080808080ff, 0xc0c20006180112200414000418008280020a),
  (0x70d12634570c988e2828283808080808080ff, 0xe260006122181810c0c2000a240140c00414000418008280020a),
  (0x70d12634570d119a2828283808080808080ff, 0x10046040a2080125f208171a80fac007ce003f300165a0872d0006060430308000830020a0008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x70d12634570d15132828283808080808080ff, 0xc0c20006180112200414000418008280020a),
  (0x70d12a2c364c561c2828283808080808080ff, 0x505040020a0020a00020c0020a),
  (0x70d12a2c368c551c2828283808080808080ff, 0x50504004140010500020c0020a),
  (0x70d12a2c368c561a2828283808080808080ff, 0x50504004140010500020c0020a),
  (0x70d12a2c368c949c2828283808080808080ff, 0x5050400414000418008280020a),
  (0x70d12a2c368c96192828283808080808080ff, 0xa0a0801032000830020a0008280020a),
  (0x70d12a2c370c531c2828283808080808080ff, 0x505040020a0020a00020c0020a),
  (0x70d12a2c370c56162828283808080808080ff, 0x141410014440180c0020a0020a00020c0020a),
  (0x70d12a2c370c929c2828283808080808080ff, 0x5050400414000418008280020a),
  (0x70d12a2c370d119c2828283808080808080ff, 0xd820004140010500020c0020a),
  (0x70d12a2c370d129a2828283808080808080ff, 0x30302004140010500020c0020a),
  (0x70d12a2c370d13192828283808080808080ff, 0xa0a0801032004140010500020c0020a),
  (0x70d12a2c370d14962828283808080808080ff, 0x141410014440180c00414000418008280020a),
  (0x70d12a2c370d16132828283808080808080ff, 0x141410006180112200414000418008280020a),
  (0x70d12a2c370d188e2828283808080808080ff, 0x14141000a240140c004140010500020c0020a),
  (0x70d12a2c370d190d2828283808080808080ff, 0x1414100061801212004140010500020c0020a),
  (0x70d12a34368c549c2828283808080808080ff, 0x505040020a0020a00020c0020a),
  (0x70d12a34368c56192828283808080808080ff, 0xa0a0801032004140010500020c0020a),
  (0x70d12a34370c529c2828283808080808080ff, 0x505040020a0020a00020c0020a),
  (0x70d12a34370d12992828283808080808080ff, 0xa0a0801032004140010500020c0020a),
  (0x70d12a34370d188d2828283808080808080ff, 0x141410006180121200414000418008280020a),
  (0x70d12a34564c549c2828283808080808080ff, 0x4426030510182c0800d0039090c18600c064022581045203049060308800d0f884081e80b2e0803030404032042288014440884c01029022132001c007250602280070300e424060320112c0822901824808064084510028881109802052f88408c0610803244019200c18001448030300884c8007001c941808a001c0c039090180c8044b0208a4060920201902114400a220442600814be2102301842024200606080921eb001fc80090124080908018180028918103020505040a2060920422880381804a4800c184003800e4440264c9406472030016e08c2510200c92003401289802544c302130904904124e9404f8840fcc007f2002607040728203948229045040a2c00580304932e0212880c3038200606000a246040c18182101240205042008cf4a000304886060430308001050010500020c00828),
  (0x70d12a34564c56192828283808080808080ff, 0x806402031020190040b1ea4008bd0065e001c48200c124060910c0c0860610010320020a0020a00020c0020a),
  (0x70d12a34568c549a2828283808080808080ff, 0x2482600e8a08209203a22705040e0e018007020858008961808a040192020b2181030028483020c2024808023250099040a284450040a0820511000e000a1800509012899088a080070080230205101028204a261c1c00c0819088a000a120c0c11001a04049008141101210028600142404a26422282001c02008c08144040a08128987070030206422280028483030440068101240205044048400a180050900383061c0400e0c007030028487050460228025130c08180051204a2641028a001c0102828e44018103012899040a280070040a0a391006040c04a261c1410e0e006040c84450040a0a001c03030408141400380028600142403a2201d140128987070030206422280028483030440068101240205044048404a2c41028a001c0102828e440181030028600142404a2c422282001c02008c08144040a080e8a00944c38380181032111400142418182200340809201028220242025130e0a08707003020642228020505000e05022624884b0c0c00706407128186280e0a08707000112c181032111401028280070005090028600944c383801810321114001424181822003408092010282202420050c00284801c1830e081870100383001c0c00a121c1411808a00944c30206001448796000143000a121810338e20061824e0a08309048e0e00410b00112c410289808a002544410490c0c10411486040c84450040a0a001c001424d48306ac1040e88861824e0a08309048e0e01800702085800896208144c0450012a2208248c0819088a000a120c0c12001c04049008141101210028600142400e062a4131408980264c30c18007060c3048b2608c0038008963820a004164e3808705040e0e006040c00a120c0c12500980143000a121810338e2001028208144400380128980754030c12704181848243061838380010590c08180254400e0c00509060608922120112c1860c00383061824e0a083011418482430618382821c1c00c081801424d48306ac10404c980744430c18007060c3049c14100112c30114184824705043838018103002849a9060d58208f2c006060801430020b2618049520980264c03a221860c00383061824593046001c0044b1c1050020b271c043828207070030206005090606092804ccf400025130c081800512038b001c488190440406204430678102390411ca00181810c0c20194100ca20001050010500020c00828),
  (0x70d12a34568c55192828283808080808080ff, 0x18482001032004140010500020c0020a),
  (0x70d12a34568c94992828283808080808080ff, 0x2c848c0818c045003a900089601904801a120051100814811090020520203231d0438e800c7500964100c0c086061001032004140010500020c0020a),
  (0x70d12a34570c519c2828283808080808080ff, 0x7c4207e2103f1081f8840fc4207e210371181820d20348481b4400da40a405201292003819098a0602286202831018009058820510348601c82430618104523011418018809848c4060400381001a004a4882051482130080c470700005921c1410100e000a22f9040fc8407100a1d5081fb000f38100e330189048c480c6260201b440208a48a4504102881b411098a0f9040f54207ec00395880e702003688041149148a08205103682213140f2180180c2100648803240183000289006060c0819d5081fb000f38100e330189048c480c6260201b440208a48a4504102881b411098a0f9040f54207ec00395880e702003688041149148a08205103682213140f2180302060c0610809080181820248040a0804499000e002031036883101800224c200c918103000a24800d018182101240205042008c610490091480d6086070400592520293130800d2428a52003014a0814404a48025216202801309001c0c200c908229064490c0450302060c06108090800b2400289007030120b1880c0005110c8920411486040c180c2101211001a040192302060c0611001a04049000c18001448030301028240068101240205042008cc40280101880428402144f98008184886060430308001050010500020c00828),
  (0x70d12a34570c529a2828283808080808080ff, 0x19282116a00181810c0c200d41006a02001050010500020c00828),
  (0x70d12a34570c53192828283808080808080ff, 0x406200d0900288a45048a24480122c620140c0818c045000a9201018804099fa001f52006341031a040e2404068110c0c0860610010320020a0020a00020c0020a),
  (0x70d12a34570c54962828283808080808080ff, 0x31a08181810c0c20014440180c001050010500020c00828),
  (0x70d12a34570c56132828283808080808080ff, 0xc0c200061801122001050010500020c00828),
  (0x70d12a34570c92992828283808080808080ff, 0x208149880c0302060c061080908800d00814120034020504404901004649209298049cc020c402800288a9a2400d1220442c1c68401644401a18031921c144224444920585022c4920900164800a2200a9202414a98049cc0203020644a820c0e09880501818201019249089cc020024266201400144404064011240089099a821cc040e62000c0c086061001032004140010500020c0020a),
  (0x70d12a34570c988d2828283808080808080ff, 0x12130054900a052a60126201400164800a22a601214444b100a00c44430206031091988080a03230a8201ac10090980b822030a20280c998808615040309233104398040108a2c4028200340100e006144030920280c80144402a4881051031110803242008c0884918103002e08017022024808023000a244048408144040a08040c5cc040e62001c5400e260006122181810c0c100061801212001050010500020c00828),
  (0x70d12a34570d11992828283808080808080ff, 0x1a4900343136300810d163012310120c0450200c941228310181880a006d04104688c0818c2502e4012632081408b0c045000a91033032281852480c1912449031060c31240a406d1001a49003e2001a1800d0962014310181000e08245018103060308404842024818103019030401922024840038000a240c058c7820eb8104c08180c818200c9101242001c0005120602c02c488090900b122c405004228a09141880c00602c082290211443018420242412283101800c0589241228116140899cb020208d1181031808a0005129b500eda0046d6018805000d090028880428804848010a1040a08162440c0580358262014004499048a0200c9301141001a00c44c058320068600d6080c05804829021191408b03061892412492033100a00224c82450301141001a1000e04006810468803e080051200d0900684821145048a000511002c9009090800d00242400850804289cb0203038200548800a246040c18182040a08809202008ced800f5c007e6002cb410e5a000c0c086061001032004140010500020c0020a),
  (0x70d12a34570d14932828283808080808080ff, 0xc0c20006180112200414000418008280020a),
  (0x70d12a4c368c531c2828283808080808080ff, 0x70500004140010500020c0020a),
  (0x70d12a4c368c56162828283808080808080ff, 0x1c1400014440180c00414000418008280020a),
  (0x70d12a4c368c929c2828283808080808080ff, 0x70500004140010500020c0020a),
  (0x70d12a4c370d12962828283808080808080ff, 0x1c1400014440180c004140010500020c0020a),
  (0x70d12a4c564c531c2828283808080808080ff, 0x2031008d2000618018300609102a0901501804a4200511280148080c40204c8bd00e5e0073e003b7001eb800f2d000c0a086051000414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23620000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x70d12a4c564c56162828283808080808080ff, 0x10288e40502c830064490b22408a41142031180188404845906000913104190322421810901290980189800b0591200c89200386114822e40420c1c08c0a044048408144080248170300904c060a2030580080c40205806c9003048924491c8024e4022030510203181028860062030511001a00c14206091420290203186050208144080248036100205802521006c20040b004062040327d80079600836a02081411012139080830212001864de0066d401b680030282181440014440180c00414000418008280020a),
  (0x70d12a4c568c531a2828283808080808080ff, 0x1026010188110c19e041cf400e7c006390411ca0006504032880c0a0860510004140010500020c0020a),
  (0x70d12a4c568c55162828283808080808080ff, 0x309040194100ca0230282181440014440180c004140010500020c0020a),
  (0x70d12a4c568c919c2828283808080808080ff, 0x1f2081f8840fc820460e0460502081440802480c2480c82400c0c0060c3e4103f208118d047c820411090021420051110121080921f300171208389400c0a0860510004140010500020c0020a),
  (0x70d12a4c568c929a2828283808080808080ff, 0x2a820c0a0860510004140010500020c0020a),
  (0x70d12a4c568c93192828283808080808080ff, 0xc241860228007c2003430015240492902ac20104c43021200186010589400a404064300c118140b8d009c4404080c64102931d020e5410cf400e6e007730000416200d0c00684802a44c240c00d0c18060803425000e0084d20c084984818015249082946028a31045040a41810918060820504102882024230903060e04015223028110121020510200925002900813004098040640051102a0301d0800e82007404181410c0a200103200414000418008280020a),
  (0x70d12a4c568c94962828283808080808080ff, 0xd82030282181440014440180c00414000418008280020a),
  (0x70d12a4c568c96132828283808080808080ff, 0x3881818a820383801c0c20036040c82400f184603094018401432012262c880980189c40a000f0c46282314181040c484450014510180980a81804424400382001c0088600102c309060c030410282080c6101213e4103f2081028a17c8207e410205142013a17c820611140082620640602a0600361000a220203202218004e900d82284450006c08190480c04c05418009d21644058a820602221842c023118322428c510036412081880a830820527102401a6040e448844500028880489808848800704760800286405144400680c1c082031860502081441012104012430212302821814400061801122004140010500020c0020a),
  (0x70d12a4c568c988e2828283808080808080ff, 0x5110c064120c08480c2880614200186018488190480c04c28886032090604240614400186018488180980aa02051210c4c08110905110c064120c08480c2880406400186018488180980aa020442400818a350411aa00389801c5400154100aa203028218140800a240140c00414000418008280020a),
  (0x70d12a4c570c53162828283808080808080ff, 0x4062010266b01000f41007b0030282181440014440180c00414000418008280020a),
  (0x70d12a4c570c92962828283808080808080ff, 0x2001c1000e008141040a20080c80030c59104331011644047030266208620180e0604cc410c4030031110188c030212302810201c000618040640112400890b98081cc40030282181440014440180c00414000418008280020a),
  (0x70d12a4c570d11962828283808080808080ff, 0x2a620b53105100492003402050440490f9040cca40cc0825131240403801e8200e608a0052011260141301906008070181097e8006e62038805000d81012120090c004848010a254c416e620388050024300121200428830212001867a9001c4820e250030282181440014440180c004140010500020c0020a),
  (0x70d12a4c570d13132828283808080808080ff, 0x1c513100c00606400d810028880d0180c830040380121800469001b020641801a03009090080700102645e8000f41030212302821814400061801122004140010500020c0020a),
  (0x70d12a4c664c529c2828283808080808080ff, 0xb2308642120c1c201d60001232001860060c01824499c086ce0069e0034e00401c0c302817200914e405188243818403ac00024640030c00c1803048a31019a7002ecc00146030c0a045040cf9800edc00776003d9400302821814400d41006a0200414000418008280020a),
  (0x70d12a4c668c53192828283808080808080ff, 0xd280146a021a48080ca0806510181410c0a200103200414000418008280020a),
  (0x70d12a4c668c54962828283808080808080ff, 0x71208288048194100ca0230282181440014440180c00414000418008280020a),
  (0x70d12a4c668c56132828283808080808080ff, 0xa08186018220242080248401244049008046349040c0a086051006504032880006180112200414000418008280020a),
  (0x70d12a4c668c92992828283808080808080ff, 0x5504181410c0a200103200414000418008280020a),
  (0x70d12a4c668c988d2828283808080808080ff, 0x38a80018488154100aa2030282181440006180121200414000418008280020a),
  (0x70d12a4c670c52962828283808080808080ff, 0x1a808014440180c004140010500020c0020a),
  (0x70d12a4c670d12932828283808080808080ff, 0x1a8200061801122004140010500020c0020a),
  (0x70d1322c364c551c2828283808080808080ff, 0x3030200414000418008280020a),
  (0x70d1322c364c561a2828283808080808080ff, 0x303020020a0020a00020c0020a),
  (0x70d1322c368c551a2828283808080808080ff, 0xc0c08194100ca200020a0020a00020c0020a),
  (0x70d1322c368c949a2828283808080808080ff, 0x3030200414000418008280020a),
  (0x70d1322c368c95192828283808080808080ff, 0x60604010320020a0020a00020c0020a),
  (0x70d1322c370c531a2828283808080808080ff, 0x3030200414000418008280020a),
  (0x70d1322c370c55162828283808080808080ff, 0xc0c08014440180c00414000418008280020a),
  (0x70d1322c370c919c2828283808080808080ff, 0x3030200414000418008280020a),
  (0x70d1322c370c929a2828283808080808080ff, 0x3030200414000418008280020a),
  (0x70d1322c370c93192828283808080808080ff, 0x606040103200414000418008280020a),
  (0x70d1322c370c94962828283808080808080ff, 0xc0c08014440180c0020a0020a00020c0020a),
  (0x70d1322c370c96132828283808080808080ff, 0xc0c0800618011220020a0020a00020c0020a),
  (0x70d1322c370c988e2828283808080808080ff, 0xc0c0800a240140c0020a0020a00020c0020a),
  (0x70d1322c370d119a2828283808080808080ff, 0x3030200414000418008280020a),
  (0x70d1322c370d15132828283808080808080ff, 0xc0c0800618011220020a0020a00020c0020a),
  (0x70d13234364c549c2828283808080808080ff, 0x128844a0c24470088c30180721203019030510182843030806091022132510891c02218184030488110980406204032006060030600884c009190304880306000a22060920c0c22001c0101822014918103000a24800d0080c108023018289000e000c18002888100c8800d0044260129200306007250060920201900144461c0830206001448182442008c080c2040608100c800a229442271c040c30183030800c180201901109800a220609102019208145800b08406200951041149000e040068080230805246180c181840060c0182440884c0051102019208145800b084062400381001a02008c20149186030606100183006091022130014443b501044264203100306000a228007020034080525040a2302060c0c20831106180c382821c0a40805243030800c181002604011861c0803d04100a4a08144418a06002c208248411480254400e06181030c08300c122181842003408013000a22040320060600c0640806494422506122380440e50230c060c0c20030600c12204426002888100c928844a0c244700881ca046180c181840060c0182440884c0051101e82011099040a2012a2208249800b01049230242181030805240c122181842003408013000a22040320060600c06408064005117060238e0209241203d041418480e4306180c030190c0c200306008064044260028881824408064044260028881ca0461c08302480201900144461c08302060014484011810184080c14a2112830911c02230c06022130606100183004032022130014440c12294422506122380446180c044260c0c20030600806404426002888182446049004032002888c38106040c002894a2112830911c02230c06022130606100183004032022130014440c12294422506122380446180c181840304881109807a1094422506122380446180c044260c0c200306008064044260028881824528844a0c24470088c301830308060910221300f4206049004032002888c38106040c0028901e82251089418488e011186030110983030800c18022130100c80181800c1803048a51089418488e011186030606100c1220442601e84251089418488e011186030110983030800c18022130100c80181800c1803048a51089418488e011186030606100c1220442601e840c092128844a0c244700881ca8007a40012a20c0c20182440884c00c180201900144461c08302060014480e4900806400c0c0180c84011810184080c101c9401828807212010296781006060430304001050010500020c00828),
  (0x70d13234364c56192828283808080808080ff, 0x1a12005114a20930a044e24106100c0c0c0860608010320020a0020a00020c0020a),
  (0x70d13234368c549a2828283808080808080ff, 0x804c4204587201210412406032013a42495029103001c183020c14184880524025440650100950800a25040a2080c1100a48203042008cf8840a0824804a88011324006810026040119040a2d481238130020305c80c0f4820738103d2041970206110930884940899f108106501008148110912804c3020c1418488052400512820510406088052410182100460328081109004062f8a00fe4007e6003e9800383041c1c00c08180ca0800a12032880606043030400414000418008280020a),
  (0x70d13234368c55192828283808080808080ff, 0x548820925088a04006800144a0814430308080c1005488209240051230206100a4a111403030840068100260203042008cf9040822120048a030924283091c1c00e0c106040c00a91006848194040051204424009110080c5f2401fd000fcc005c48200ca08065100c0c08606080103200414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23380000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x70d13234368c94992828283808080808080ff, 0x548800a2460418964100c0c08606080103200414000418008280020a),
  (0x70d13234370c519c2828283808080808080ff, 0x3813001a4300e510035840300c841148800d002524002888c38106041830206001c6000a25161026480c41028a93011880c0030913813001a4300e5100358145810a282440c03282051526021800b0208a4c40600129080144401c0c3020c18103000e3006122002892003400428402144e48203813001a430804c40728801ac2018064208a4400680129200144461c083020c18103000e30005128b0813240620814549808e48206203000c245000e0010a201018a9304004a4840068008d2009491000e040068008510080c5140a48b012002888c3810402923020600144a2c20949808060190060c00303030308080c1200341001a002144010a14584122c2040051230206100a48203042008ce4808726000606043030400414000418008280020a),
  (0x70d13234370c529a2828283808080808080ff, 0x10452181240c08312084c046265221201d420094440601945029004299880c040068100a4800a25f240130206100a4804298800d0002897c9004128a1880503020c181030028480143003510482130080c52084c0112400890a0814430308080c10050c0028486040c2014904060840119f3001181810c0c100d41006a0200414000418008280020a),
  (0x70d13234370c53192828283808080808080ff, 0xa91001449c48118d020068110c0c0860608010320020a0020a00020c0020a),
  (0x70d13234370c54962828283808080808080ff, 0x18e040181810c0c10014440180c001050010500020c00828),
  (0x70d13234370c56132828283808080808080ff, 0xc03210452009130805246040c002891022c00a28805142c406030824184031880a000d8404428820304800d00102c014508028640051230206100a4984120110a2080c108023295041880600038c308060c081802058002890300ca2a0492084c00511010189c48214a8088a81172810394021ca800181810c0c200061801122001050010500020c00828),
  (0x70d13234370c92992828283808080808080ff, 0xa91001448c083124824c402800288804490022420203276c007ae003f3001e5c000c0c08606080103200414000418008280020a),
  (0x70d13234370c988d2828283808080808080ff, 0xc0c100061801212001050010500020c00828),
  (0x70d13234370d11992828283808080808080ff, 0x2001c00051240068040609001a040098080c1080233100a0d130379180249410a0624604181818400144880131000e08007010026020308101823020c00548803425000e0080c140038000a24800d02004c0406084011800a22382821c1c02480c8303080602c01a4901b4040b52005a30249141248880846400a9218106002a445131228d811c1410e0e018805000d090028880428802142c40300121829b041cc040e64000c0c08606080103200414000418008280020a),
  (0x70d13234370d14932828283808080808080ff, 0x14c820012a8002888040a40807000289100a4804a880534838380620182001c004860a641041228003610110a2080c1100a482214410182100461c141398081cc800181810c0c20006180112200414000418008280020a),
  (0x70d13234564c549a2828283808080808080ff, 0x140248a042450092181820c0610a012450212180c24a0132081446041803889008148a012450212180c24a0132081446041803889020190080c5d7001e7800e3c100205045009218182040a08401186040c0609200509016a080f12007a800304886060430308001050010500020c00828),
  (0x70d13234564c55192828283808080808080ff, 0x12880cc52026140881109851a027120418103002a44080640122263c100a3410e241005a8203d4001e2400c124060910c0c08606100103200414000418008280020a),
  (0x70d13234570c519a2828283808080808080ff, 0x6030830304281091810606030850092302060c06106060850212180c20c0c10a012402142011260c0c11001a05021200e0614084860308800d00252441028a41098021440122900288b100a0301841818220034004498303040051114084804288040623020c1810300284801430081410050c0028486040c280490c0c10205042008cc7820018488606043030800414000418008280020a),
  (0x70d13234570c55132828283808080808080ff, 0xc0c20006180112200414000418008280020a),
  (0x70d13234570c91992828283808080808080ff, 0x92412146808168240c4443020c1810324904851a023020c18103002a4588050020320085131e0808f410c7a001468200ea080f500030920c0c08606100103200414000418008280020a),
  (0x70d13234570c94932828283808080808080ff, 0xc0c200061801122001050010500020c00828),
  (0x70d1324c364c531c2828283808080808080ff, 0x101880306000a2205406030490182440030c30109309031400a4040620102667c00460a083050200414000418008280020a),
  (0x70d1324c364c56162828283808080808080ff, 0x2d06210189c2810482a22c150080918e2012301443080602051806a12a1444470500182880b4188406270a04120a88b0540060a2402322382404048c21064388048c0510c2018081461c182208144602183014403049348045c28408e090012922382814b8082024630830184090602120252102d030178100d920048260304881209801c30025210305080489806a128e0a0030510036100c14400d840304900d4240bc0805a0602413018244e221030109000c30094840c1440350902d03017811c08a08e0a024151004898c20c061028308120182880c14228a86388840809186021200d84000c301b60002252840624102888091860212081460304900361001b02060a2040a300061806a1202524000c30182480c14408146000c300d42401b0202521012908120980b40c05e04030488040b030510080c2201311001a004a4200d811022c020518c20880482630812060a20c20187100902d030178100c1220018618084880918101841004902d06210189c2810482a22c150018289008c88e09010123084190e201230144308060205187060882051180860c05100c124d201170a1023824004a488e0a052e02080918c20c0610241808481781001b02048260304881828801b080609201a84900988e221061060308120c04240030c04826006c08094900c12200186030490182881028c00d81024130182440030c0350900816060a20e201284062201310036040904c06091000c30c04244048c1004938804a10188804c400d81024130182440030c3010910123020308101829341150a0c3850211c1208e082402321c40247068030144040a308013004a4861028308301840907030280464420311009886021220246040610203040205818089034c10182880683205e04006c08120980c122001860201900489804062182820c1408014440180c00414000418008280020a),
  (0x70d1324c368c55162828283808080808080ff, 0x184ca48065040c208146180a208091870302383804203201b600c00c800d81008548203087030206d80300160205186028800d81008549001a1088a0844442c9200c04244048c080c20802481784001c300018602d090120980244404424009110080c40b40c592082c9400194100ca02182820c1408014440180c00414000418008280020a),
  (0x70d1324c368c919c2828283808080808080ff, 0x6480c724040190191610220c44280148120b1088a00309200954011090a005204521008508080c806124820521062216410569a00c221200288803819a90227490845841000e30c90183010c724040038180123200511032090c04240030ca4c105260208091841888d005145841015611160243010c18084800e300030c6480c4102939202149820a4c04032092111400181800c180c144020308018300051103203392021161048b0812c9203920100030c3010910123020308200925928072600060a08305020020a0020a00020c0020a),
  (0x70d1324c368c929a2828283808080808080ff, 0xaa080020a0020a00020c0020a),
  (0x70d1324c368c93192828283808080808080ff, 0x50029010191400a40204cf4808008130080c800a220540630906060a08305020742003a0801d0100103200414000418008280020a),
  (0x70d1324c368c94962828283808080808080ff, 0xd820182820c1408014440180c00414000418008280020a),
  (0x70d1324c368c96132828283808080808080ff, 0x540c008163940214a8102024602a06060a204048c100494222804012410182080c22554100a28801b020641252a0239404008848e50080320901109180070e50040089498403001b025002901019080919a00a28445004061080919088a02004c04061040124007181828845441184030602180540c52a02394020602180503802a06000e3001b080102c728041400a5088a00540c001c60040b1ca010e4050309030048994a8208007002a06000e3002058e5008720281848180244ca5410022120110c00a8180038c00816394021c80a06120600913295040051420442401418a2a205150222024668028a2a208c20183010c4222801503000718e500803203060a201018420246422280203082009206d1052a0201904800a22711087281039500060212182820c1408006180112200414000418008280020a),
  (0x70d1324c368c988e2828283808080808080ff, 0xc140800a240140c00414000418008280020a),
  (0x70d1324c370c53162828283808080808080ff, 0x4062010266b01000f41007b00182820c1408014440180c00414000418008280020a),
  (0x70d1324c370c92962828283808080808080ff, 0x100e00c4607110828014b100a005860014310201c1c450148830e400c410310188600c46020246040a331018030510800700406108091810184100497c88040e608e221004038010190e0e0060212fd00081019000618e2208c4030301132500658c44003982388840c04305060c383081c1c03100c00c44406230180848100e00030c0203200892004485ea800182820c1408014440180c00414000418008280020a),
  (0x70d1324c370d11962828283808080808080ff, 0x2491108013001c300282610026019060305102004c0201c310180602888007010123100989880c0301444003802030810182c4030536080e060470700010a200850809091cc04000d84006c0b99000b2500182820c1408014440180c00414000418008280020a),
  (0x70d1324c370d13132828283808080808080ff, 0x50029010988c04303051004038444193980111106250029010988c04303051004038008131a4610f230076108309030e0e01880600243053208398020c240c383806201800409804860a6410006c08014440680c03d047301039900060212182820c1408006180112200414000418008280020a),
  (0x70d1324c564c531a2828283808080808080ff, 0x80c40234838108000c301824404a420051102a0300284804062010261c0a00e04107020200414000418008280020a),
  (0x70d1324c564c55162828283808080808080ff, 0x9140048898a0a084062208312131400bc20030990070c018288c00c8025240070c018288820c46002c28904800a2404a428ec101c084314141080c44106242628017840702102004c0184c8038600c1445128162908314141080c4600641c08408013000512025210802481ca400904c0521800911014848c00c8410621c084300160d02488a41145280b1408804a4800e18030510148600a424060b0300161448240904c00289009110080c4111a4084512900cb48044a40a25a50103948144824a0052c50226281401b411240328a41145090b141818a0508406204469021144a403252051039483140a18a04406d0442031348044a25026002c2d208948144b4a022106602e061400a401e12088d228904b140a18a04406d0404228a1014914822052120070c0182880904c00f0904468b140a0108a2520192902881ca400e504c502203682210189a4022512813c0301801900904c025210c1c0a001c1098a0060a202413009484205840203142628040b0924032c50280070c22904514a028406203051012098a2502c5060420311801900904c0252140038040b04a403251281081609801900e5208a5203c03000949004a4200e1803051012099000e001222009140e0421098a0102c24900cb140a001c308a41145280a101880c1440482628940b14181080c46006402413009484a2502c50603c030210188c00c802524012908038600c14404826009110048a0a2502c5060420311801900904c80070009110080c4702102004c08024800a240b40c06c9003048840b041018c0028902d03014849148c05120934092314088f00c0183814102882114420582080c60014480948401c30060a2029090048880245075208834c20401240b40c5120934092314088f00c0183814102881a61020582080c60802481a6040c14405212001448048880c142069a001290814848040620122802019229405080a400d8403dc0060e040c124080c608160800a240b40c05212690088170318843005a0662811229404a25028046430032020319148c0780600c1c0818288108a2102c10014480948401c3004826029090048880245002521026120148480406201228020191d48220da0806d8008024a29405080a4060911c08400061870280381041c0808014440180c00414000418008280020a),
  (0x70d1324c568c919a2828283808080808080ff, 0x3a821c0a00e04107020200414000418008280020a),
  (0x70d1324c568c95132828283808080808080ff, 0x1d410e050070208381081c080800618011220020a0020a00020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32760000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x70d1324c570c91962828283808080808080ff, 0x40125a80225128114183144a09880a060226631101800b1880a010049414230142658c4400729052212000a25171040621863011391081058a0100494103129b0400504c03091008932081880504cc406001848804499000e02024608024800a24080708205234092390030c00c8a441872204310061040c4c40604003808091820092002896201401ca400dc20c6210044689448a0a218228306289411910a1040c420246100260110b001b020282601848804499040a40622803111144a05880a0c4030300163100a1a8022c4050620182081480224c020326a008b910200612202826006c0b91080c044cc622003111000a2402144010a134092291061c8810c4018018490080c800512010a2620142081480030c202460310c040b207009000289100260401240030c1810904063003610800d0002891012308013020092c4060081640801302009206c1803d9001ee006071006222001448188a18c44007029039048110b00dc20062180311422e2080e0520442c03708018860a218251288040630182644048c600640141301b0618c44078060181c4018861880c00622810123040124005120621201cc082031801b084006800144880918400981004962030040b2040098100490360c01ec800f7003038803111000a240c450c6220042288809181018c2004c0221601b8418c4205002928904b10140c0058062180311422e208108a2202460221601b8418c42050029620281800b00c430510c1289440203180c13203981101231801900504c06c18631101e01806071006218620300188a04048c1004900144bf40020c424a6c10410291a049148830a440c7220402114401c180038c30032310061040a406c1834092291061c8810e400c30032310061040a40038c34092291061c8810e400c30032310061040a40038c0310c0188481018c00d840304c80e6040c4440621841029310060c00c805b240360c35c8000504c78060181c41a049148830e440872006310061040a4681245220c391021c8018c40184102901a83001c18681245220c391021c8018c40184102900a0984048cc40601012304012400512c402801849040b2000512080c610026040124800d00622802294818849040a4c40280184900428402144102c8080248188a008070002890221600c248073083838001849000e3001b080442c280149800b0058480845108161040b04080700622808024820319f8080c4050620300188a006122040380221635c081ae4000352101cc08809180d40c045290229481ca0808a5206212410293100a002142020321c08400e60870280381041c0808014440180c00414000418008280020a),
  (0x70d1324c570c93132828283808080808080ff, 0x400982024662014000e30040642004c001448100e002342800704003802031988060011a44003800d0900c424102c20422880360400a2203406031142081482009220246001c6000a2408070c4028008130e050070208381081c0808006180112200414000418008280020a),
  (0x70d1324c664c53192828283808080808080ff, 0x80c40806430109141060a081800718001860014481824401a120051102a03040124800d0080460101880409801032004140010500020c0020a),
  (0x70d1324c664c54962828283808080808080ff, 0x8160800a2451c087100c498088182880904c012a201292040b0400512081c2180848a0818f24107100c08160800a245040c3010c180848100c806032048260101882070806a1293009036822081451980806c9003048840b040051228206180860c04240030c1004908024820119a60408cc10288048014440180c004140010500020c0020a),
  (0x70d1324c664c56132828283808080808080ff, 0x15a808ed200349011c4420d241000a19001448a081860212068820344080061801122000830020a0008280020a),
  (0x70d1324c668c55132828283808080808080ff, 0x28242080248401241008c03a82289049a4820d240400a19001448a08186021206504032880006180112200414000418008280020a),
  (0x70d1324c668c91992828283808080808080ff, 0x54880c248005122820c4720800ea080103200414000418008280020a),
  (0x70d1324c668c94932828283808080808080ff, 0x1a2180c80ce40181c0c20c0431a2030eb200c76803088618442400d8100288bb9001dc40003a824720200ea051c820711080050c800a245040c30109288048006180112200414000418008280020a),
  (0x70d1324c670c51962828283808080808080ff, 0x14121000a245040c3010901290b100a00224c030910129080c24588050010a1008513580400224c04038180848a09080051204038400380044986021228206018488a09080051228206180848006180214402031080248401241008cd602001cc08014440180c00414000418008280020a),
  (0x70d1324c670c53132828283808080808080ff, 0x8d23100a00204c0102601018b58080d24040398101ec000286400512282061808480061801122004140010500020c0020a),
  (0x70d1324c670c92932828283808080808080ff, 0x81608201181008c100490310c00286400512282061808480061801122000830020a0008280020a),
  (0x70d1324c670d11932828283808080808080ff, 0x201c0090c002142e6020732000028640051228206180848006180112200414000418008280020a),
  (0x70d13254368c54962828283808080808080ff, 0xc1410014440180c004140010500020c0020a),
  (0x70d13254368c56132828283808080808080ff, 0xc14100061801122004140010500020c0020a),
  (0x70d13254368c92992828283808080808080ff, 0x60a0801032004140010500020c0020a),
  (0x70d13254368c988d2828283808080808080ff, 0xc14100061801212004140010500020c0020a),
  (0x70d13254370c52962828283808080808080ff, 0xc1410014440180c004140010500020c0020a),
  (0x70d13254370d12932828283808080808080ff, 0xc14100061801122004140010500020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x70d13254564c54962828283808080808080ff, 0xe045018606350821a80c01838234880944824221c450062181060c0118614308a4114023222918114a4002524012908038600254403509148920a0431a844051209348208e03045060c1838234882144a80a04448a46003682210149040a2072a01860c004a88614302810c1022c0a4490108a200e0c1810608013006032060a201a8481ca20111a2d4018348209a440514a40012a2030510e0305080c4281093003200c06404a48100c901290b50881a84048a411147820c3820a251000e18007060c3061a8410942124a1113508080da08840524102881ca80408b0291240180c804a880c144d405045290144a200d30402524030510c08180c12403019148921a4480d22088a5014023200c065148c002524281111a4405c08a030c181850c0c3061a8440d401814183060e09a8420690416a009229181040a206d046a0281a441006032012a2030510e03040d30484062410288094900c144060920180c8a4490c00c8d40506a0302101880e510690443488222940406032820517022218019060418d4220348208a0c18307046910128950140889148c006d04420292081440e54030c181850c0e03045224803019009510182886041851288034c1201191080c482051140860094900c144060920180c8a4490d2240302061408488116017303025211418300949004a42060a21810301824806032291243489001ca2061830380c118106350061a80a069044348822294047050438380402320a0424c00c80301945230144a2004a4802521034c1060e09008c884062410288a04306041802524012908182880c124035090095108116051e0800e1804228800a2404a482004c080648c081800512060a20304900c06452248c005834890081160108a210248081211a4411a80a0d40601489222904514a02840620180c818288502182004c001448409081028808141702280c3031a8410d40600c1c11a4404a2412110e2280310c08306008c30a1845208a01191148c08a5200129200386002544035091489200c0640c14430a9128941381031860c0072901870835014001c308a41145280940188a2412283814023221018870182380c21c0c081ca40507023020c502162183400d304025240305101824801e1230e08007060223440da0808451420292290440c12403019008960a0430d2208840520180c804a880c144380c13001630016114a40088d141028809490a045040068200340e0304c0058510c128904904125a80848a5204203101a609040a2025240305101824806032088d104468a2948061c2030a126a1013500480da08840524520880c0640c144380c1181849800b0a00c451209200341408a00225828f040070608116004a4800e0c20034350140a8430512822a109350840d2208512093488230016114a408405241028809490a0450400680070608116006a12012a20180c81828870182380c13001635014114a4006982410288094900c144060920180c8a4490108a2380c100706081160500926002c208249408a0800d0060a20304900c064d2208d405045282229405a8090691044202900c06402544060a21c0609800b1800b08a5202811400383052248030190095101828914a40c005834890081160111a2291241022c00c064108a200e0c030511001a0d2048204580180c82114401c18060a23001614482569404280494102881b410502183020c100261a4105080c48a411452900c0e20a045050222181030e030450212600642894400c06401c3000e0c34820a10189148228a520181c40a04248209200e18281141408886040c380c130032144a20060322004c0129201ca81860c06904428944210148201920112c0180c8a4490a2510380c2420290403240225803019148940c08185021269044289442101880225803019420291001a052248512880c0c48e0309080c4840520180c84032450218281096f8004c3810d2088512880180c84032408c588a52001292004a8914a40820510180c809490604182004c080649001a006a12c30281c0608e0304c0058d4050034c10c0830060322912445290009490701826002c6a0282294800d3043020c0129201828806032012a2030491408a0502183020c0070c02234451e08691046002c229480701828405241028809490604182004c080649408a0800d000e181478208116050092035096a0091a4110a04446910428944208145008c8204581c0608e0604563032b181978c04c0819080a48a52001292004a8806a1228109009930a4490502183020c0180c81ca206183000e0c0089635006050704542186a0281a4111008c8281091022c0e030470302690243488200c0640e504cb4202b940201190408b0380c11489200c0640d304d40506a1101a4104d20126910114183060e09a8420d420241028a2948004a4884062410288a042440098380c11c0c09a4480d2208502226a0282294800d304025240305100c064025442912400951350841080c482051100260a4490d22026900928860944a200d3046002c030510c0830060328a520012920c384070182502280070c0a3c10701826002c42031208144060326910434880940889a80a0d4050348220c0e2052248691042894400c064604188a520034c10094900c1442ad01940848811606040c0609204228800a24502183020c2003408013006032069826a0283e4083d604029124348900a0430604184006810026081160108a210248081210c2a44a2504e040c4306830c180604180729018708003861148c0069821c0610a0e0470302025240305101824806032691046a028180190a2412d406045208a29405080c42810c10026000a242048408144040a082e60602052010290241301b2400c1226910128904844388a00c43020c180230c28601018c2045814892201191148c008451036808036040da40840524529014482430702080c66002c201190c00c800d84140860c0118108a2291241408480949004a428a5010360880a691080a4069a0030508036100c122048260070c004a8806a1203019030510038600904c060a101290804e9006032060a2006c200386004a42013a40180c81828801b0800e18012908e03041018c100c9281111a410401c3000e0c348808c0e20a0444302061c0608038601018c00e0c452302081440e510204581489221014914a402912445208a1014914a02820517a9007f4003ee0013020614084944a2004a480252103648004a882b505035090180c8182480904c0609100144950848d220851282289048c01186040c691012890494018802544035090180c81828801b085421234882144a08a241230046181031a4404a2412500620095100d42406032060a214892229481040a241049009511408a0800d0080c6008960038601018c00e0c0070c0203180225850222280310c08306040cd4012348221a4410820928a4116a009208144d208869104181848e0304a00c4690411489235004852248c0058308940e0305040a241049281141001a01018c0112c009510e030801c300112c1002602031851e0800f09187080c2849a8404d401218184804a887018250062348209800b01018c00e0c20034022345148220112c0180c8a449114a408205120824804a88a045040068040630044b001c30080c6007060038601018c0112c2811114018860418302066a0091a4110d220841049452088203186008c0112c009511408a0d22406910434880904124a218400e18008960801301018c28f04007848c38201018c00e0c20034022345148220112c0180c9e430070182291246002c1a4411040a241049009511408a0800d0080c6008960038601018c00e0c0070c0203180225850222280310c08306040cd4012348221a44108209200e18007060044b040098080c6758200e030870182291246002c1a441082092012a2281141001a01018c0112c0070c23b0411482200f09187080c2849a8404d401218184804a887018250062348209800b01018c00e0c20034022345148220112c0180c82031801c1800e18040630044b0a044450062181060c0819a8024690443488210412401c3000e0c008960801301018ceb0401c061003c2514a4030e1018509350809a802430309009510e0304a00c4690413001602031801c1840068044688044b006032080c6007060038601018c0112c2811114018860418302066a0091a4110d2208410490070c003830022582004c040633ac10070184380c114892300160d220841049009511408a0800d0080c6008960038611d82000f09187080c2849a8404d401218184804a887018250062348209800b01018c00e0c20034022344022580301946682229404522488205120824804a88a045040068040630044b001c30080c6007060038601018c0112c2811114018860418302066a0091a4110d220841049148921041240254450228200340203180225800e18476082290441018c3004600896004a88a045069120348821a440482092510c2007848c38201018c00e0c20034022345148220112c0180c82031801c1800e18040630044b0a044450062181060c0819a802469044348821041241018c3004600896004a88a045069120348821a440482092510c2007848c38201018c00e0c2003402234402258030190406300383001c30080c600896140888a00c43020c18103350048d208869104208248a449082092012a2281141001a01018c0112c0070c23b0401018c3004600896004a88a045069120348821a440482092510c2007848c38201018c00e0c20034022344022580301946682229404f21801d282809510c081850212080c600706003860a00c4d4012289049a411114822012a2281110a44906008c28109040630044b1a802451209348222290440254450222148940c011850212080c6008960c3820a00c450222180230c0831a80248a411008960a04300603250062281110a04246008c542121478202031801c1800e18040630044b001e1230e1018509350809a802430309009510e0304a00c4690413001602031801c18088d1452088044b006032080c6007060038601018c0112c007848c384061424d42026a0090c0c2402544380c1280311a4104c0058080c60070602234402258030194528082031801c1800e18040630044b001e1230e1018509350809a802430309009510e0304a00c4690413001602031801c18088d1452088044b006032080c6007060038601018c0112c00784a2948061c2030a126a10135004860612012a21c060940188d20826002c04063003830111a20112c0180c82031801c1800e18040630044b001e1230e1018509350809a802430309009510e0304a00c4690413001602031801c18088d10089600c06519a088a5010e9415a442060418080c60089600c064502123004600896004a88c005803019040630a04246008c30e0414892229480060323020614084820318c005851209009511408a1860c0820512b904254a09860502810c0070c1a4480d2202510c2040630044b00603200e18148942294801e341080c6007060038601018c0112c34822144a080254450222300321448241018c3004600896003c256940428109007848c38201018c00e0c044688044b050218030190406300383001c30080c6008961a4110a2504012a228111180190a2412080c6180230044b001e12b4a0214084803c2461c10080c600706022344022582810c0180cbe41031d8208cd044520882031801c1800e18040630044b001e1230e0804063003830111a28a4110089600c0641018c00e0c0070c0203180225800f091870402031801c18088d10089600c06514a02080c6007060038601018c0112c007848c38201018c00e0c04468a2904402258030190406300383001c30080c600896003c2461c10080c60070602234402258030190406300383001c30080c600896003c2461c10080c6007060223440225803019466822294043a505792083c8601a4120d22086910470228081161f2081952827020c1a4404a250429124148920a042450218030190422880d4240c12406d0445280a101481730300d8102413018244c2250380c2208249001a0022580301900954020318a045008451348901a44206040c691016a10101a6100d302069a0420292081440e540012a2030510036107018260064289440038601018c00e0c080648e0304d2208080c620824b50809148222912434882144a201018c41049288610044b0c2250380c2001c6020318c00586110928860904125a84048a4110089600383060418030191c060980190a251000e180406300383020192380c134882144a201018c410496a1012101491482229124008960e0304c00c8512880070c02031801c18100c91c0609a44101018c410496a10122904452248691042894402031882092510c20089607430a2a1a403509030490094900c144080c60304900d4240254428f044528080c065800b0820516a0091508480e5108405245280a01191148c0512881022c0e03047030203019030490094900c1440609201a84804a88d22400845100896000e3001c18080c634884350809080a48a41128860904124108a2291246b80800d4240c124025240305101824806a12012a23089401b411080a48a4111c061021144d224069108301130c081850212611280368221014914822380c228114021144d224069108181031a4404a04440b981806c08120980c12200289008148409080d302069a0006c2018245080a48a5014023200949004a428a5010360880a691080a4069a0030508036100c122048260070c004a8806a120301903051229405080a4048264528080a691080a4069a00241301b04402544035090180c81828801b088a501420290036040904c0609100814800a242048408144040a08006180225803019140861a4110a251084052080648044b00603229124289440e0309080a4100c90089600c0645225030206140848a4490a2510181891c06121014806032100c9140860a0425be00130e0434822144a2006032100c902316000a240254403509618140e030452248012a21c0609800b1a80a0069820305100c0640c1248a520008960a0430400980028900993004a8850218380c1300161448240847082051008960a04304009800289023160801301d184069820305100c0640806450228140860100c801c30380c1300161448240d3048205103051018248060320112c0070c1408a0502182004c001448a3c10111a2025241c0609a4411800b08a5201c060803830604182004c080648811605009203509009512e2106522482810c0180c8e0304522488a5200095100c0640d304060926a1101a40900d304c005834880a29480a2510383042082480c06401c3050222140248c0818201920028900706018288201923020c1002600c06452248c005834890081161040a23085841028b508807070000e181022c1a40900d304c005834880a29480a2510410490180c94088850092302061810604032400512072a0281140044b0a04502810c10026000a240264c012a20180c81a6080806406d040089600c064502186904428944210148201920112c0180c8a4490a2510380c2420290403240225803019148940c081850212291242894406062470184840520180c84032450218281096f8004c3810d2088512880180c84032408c58002890095100d42586050380c114892004a88701826002c6a02801a6080c1440301903049229480022582810c10026000a240264c012a2140860e0304c0058512090211c208144022582810c10026000a2408c582004c0746101a6080c14403019020191408a050218040320070c0e0304c005851209034c12081440c144060920180c8044b001c3050228140860801300051228f0401292213140108a2f8840f02280c3031a8410d40600c1c11a4404a2412110e2280310c08306008c30a1845208a01191148c08a5200129200386002544035091489200c0640c14430a9128941381031860c0072901870835014001c308a41145280940188a2412283814023221018870182380c21c0c081ca40507023020c502162183400d304025240305101824801e1230e08007060223440da0808451420292290440c12403019008960a0430d2208840520180c804a880c144380c13001630016114a40088d141028809490a045040068200340e0304c0058510c128904904125a80848a5204203101a609040a2025240305101824806032088d104468a2948061c2030a126a1013500480da08840524520880c0640c144380c1181849800b0a00c451209200341408a00225828f040070608116004a4800e0c20034350140a8430512822a109350840d2208512093488230016114a408405241028809490a0450400680070608116006a12012a20180c81828870182380c13001635014114a4006982410288094900c144060920180c8a4490108a2380c100706081160500926002c208249408a0800d0060a20304900c064d2208d405045282229405a8090691044202900c06402544060a21c0609800b1800b08a5202811400383052248030190095101828914a40c005834890081160111a2291241022c00c064108a200e0c030511001a0d2048204580180c82114401c18060a23001614482569404280494102881b410502183020c100261a4105080c48a411452900c0e20a045050222181030e030450212600642894400c06401c3000e0c34820a10189148228a520181c40a04248209200e18281141408886040c380c130032144a20060322004c0129201ca81860c06904428944210148201920112c0180c8a4490a2510380c2420290403240225803019148940c08185021269044289442101880225803019420291001a052248512880c0c48e0309080c4840520180c84032450218281096f8004c3810d2088512880180c84032408c588a52001292004a8914a40820510180c809490604182004c080649001a006a12c30281c0608e0304c0058d4050034c10c0830060322912445290009490701826002c6a0282294800d3043020c0129201828806032012a2030491408a0502183020c0070c02234451e08691046002c229480701828405241028809490604182004c080649408a0800d000e181478208116050092035096a0091a4110a04446910428944208145008c8204581c0608e0604563032b181978c04c0819080a48a52001292004a8806a1228109009930a4490502183020c0180c81ca206183000e0c0089635006050704542186a0281a4111008c8281091022c0e030470302690243488200c0640e504cb4202b940201190408b0380c11489200c0640d304d40506a1101a4104d20126910114183060e09a8420d420241028a2948004a4884062410288a042440098380c11c0c09a4480d2208502226a0282294800d304025240305100c064025442912400951350841080c482051100260a4490d22026900928860944a200d3046002c030510c0830060328a520012920c384070182502280070c0a3c10701826002c42031208144060326910434880940889a80a0d4050348220c0e2052248691042894400c064604188a520034c10094900c1442ad01940848811606040c0609204228800a25000e00b981806c08120980c1225421234882144a08a241230046181031a4404a2412500620095100d42406032060a2006c2150848d220851282289048c01186040c691012890494018802544035090180c818288522488a520410289041240254450228200340203180225800e180406300383001c30080c600896140888a00c43020c18103350048d20886910420824a29045a802482051348221a441060612380c1280311a410452248d401214892300160c2250380c141028904124a045040068040630044b002544380c20070c0044b040098080c614782003c2461c2030a126a10135004860612012a21c060940188d20826002c04063003830800d0088d1452088044b006032291244529020814482092012a2281141001a01018c0112c0070c02031801c1800e18040630044b0a044450062181060c0819a8024690443488210412514822080c6180230044b00254450228348901a4410d22024104928861003860022582004c040630a3c1001e1230e0804063003830800d0088d1452088044b006032790c01c0608a4491800b069104410289041240254450228200340203180225800e180406300383001c30080c600896140888a00c43020c18103350048d2088691042082480386001c180112c10026020319d6080380c21c0608a4491800b06910420824804a88a045040068040630044b001c308ec1045208803c2461c2030a126a10135004860612012a21c060940188d20826002c04063003830800d0088d1452088044b006032080c6007060038601018c0112c2811114018860418302066a0091a4110d2208410490070c003830022582004c040633ac1007018400f09452900c384061424d42026a0090c0c2402544380c1280311a4104c0058080c6007061001a0111a20112c0180c82031801c1800e18040630044b0a044450062181060c0819a8024690443488210412401c3000e0c008960801301018ceb0401c0610e030452248c0058348821041240254450228200340203180225800e1847608003c2461c2030a126a10135004860612012a21c060940188d20826002c04063003830800d0088d10089600c06519a088a5011489220814482092012a2281141001a01018c0112c0070c02031801c1800e18040630044b0a044450062181060c0819a802469044348821041245224841049009511408a0800d0080c6008960038611d8208a411040630c011802258012a2281141a4480d2208691012082494430801e1230e0804063003830800d0088d1452088044b006032080c6007060038601018c0112c2811114018860418302066a0091a4110d220841049040630c011802258012a2281141a4480d2208691012082494430801e1230e0804063003830800d0088d10089600c0641018c00e0c0070c0203180225850222280310c08306040cd4012348221a4410820922912420824804a88a045040068040630044b001c308ec10040630c011802258012a2281141a4480d2208691012082494430801e1230e0804063003830800d0088d10089600c06519a088a5013c860074a0a02544302061408482031801c1800e1828031350048a24126904445208804a88a044429124180230a04241018c0112c6a009144824d20888a411009511408885225030046140848203180225830e08280311408886008c3020c6a009229044022582810c0180c940188a0444281091802315084851e08080c6007060038601018c0112c007848c384061424d42026a0090c0c2402544380c1280311a4104c0058080c600706022345148220112c0180c82031801c1800e18040630044b001e1230e1018509350809a802430309009510e0304a00c4690413001602031801c18088d10089600c06514a02080c6007060038601018c0112c007848c384061424d42026a0090c0c2402544380c1280311a4104c0058080c600706022345148220112c0180c82031801c1800e18040630044b001e128a520187080c2849a8404d401218184804a887018250062348209800b01018c00e0c044688044b006032080c6007060038601018c0112c007848c384061424d42026a0090c0c2402544380c1280311a4104c0058080c6007060223440225803019466822294043a50569108181060203180225803019140848c011802258012a23001600c0641018c28109180230c3810522488a5200180c8c081850212080c630016144824025445022861830208144ae41095282618140a043001c3069120348809443081018c0112c0180c803860522508a520078d042031801c1800e18040630044b0d20885128200951140888c00c851209040630c01180225800f095a5010a042401e1230e0804063003830111a20112c1408600c0641018c00e0c0070c020318022586904428941004a88a044460064289048203186008c0112c00784ad28085021200f091870402031801c18088d1008960a043006032f9040c760823341114822080c6007060038601018c0112c007848c38201018c00e0c04468a2904402258030190406300383001c30080c600896003c2461c10080c60070602234402258030194528082031801c1800e18040630044b001e1230e0804063003830111a28a4110089600c0641018c00e0c0070c0203180225800f091870402031801c18088d10089600c0641018c00e0c0070c0203180225800f091870402031801c18088d10089600c06519a088a5010e9415e4820f218069048348821a4411c08a0204587c820654a09c083069101289410a449052248281091408600c064108a2035090304901b41114a028405205cc0c036040904c06091308940e030882092400680089600c06402550080c628114021144d224069108181031a4405a840406984034c081a681080a48205103950004a880c14400d841c060980190a251000e180406300383020192380c13488202031882092d4202452088a4490d22085128804063104124a21840112c308940e030800718080c630016184424a2182410496a1012290440225800e0c1810600c0647018260064289440038601018c00e0c080648e0304d22085128804063104125a840484052452088a449002258380c130032144a2001c30080c600706040324701826910404063104125a84048a411148921a4410a2510080c620824944308022581d0c28a86900d4240c12402524030510203180c12403509009510a3c1114a02030196002c208145a8024542120394421014914a028046445230144a20408b0380c11c0c080c0640c124025240305101824806a12012a234890021144022580038c00706020318d2210d420242029229044a218241049042288a4491ae02003509030490094900c1440609201a84804a88c225006d04420292290447018408451348901a4420c044c30206140849844a00da0884052452088e0308a045008451348901a44206040c691012811102e60601b020482603048800a240806400186148920801300051201326009510100c80da08820510180c81a609098a06002c208249408a0800d0100c91810608013004a48060a20304900c06452248c0058348902001c0408b02810c2003408013006032069826a0280a4490d2240283066a108229480a2504512096002c208144022584104930016009490a0450012a20180c81a609098a08a46028941144825040a2025240095100c06401c18060a2030581001a040098283066a108229480a2504c0058410288044b0820926002c012921408a040098100c96002c208145008c8410493003200c06404a488007010026040324800d06022634882350140d209006982281111041240c1440301900951000a24408b00403210026000a246040c2804905cc0c036040904c06091042288409200030c1024245280a101480904c8a501014d22101480d3400482603608804a8806a1203019030510036100030c30a91289413810310c1a0c30601810601ca4061c2000e184523001a60870184283811c0c08094900c144060920180c9a4411a80a06006428904b50181148222810c1002600061914a0284062006c08120980c12280070001448409081028808141010188014440180c0020a000418010500020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 75200000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x70d13254564c56132828283808080808080ff, 0xe24100688203440800618011220020a000418010500020a),
  (0x70d13254568c55132828283808080808080ff, 0x2890400061801122004140010500020c0020a),
  (0x70d13254568c91992828283808080808080ff, 0x16480c82400186002888a0430a74100038c140860c083000512001860184936e003bb001f9800d66803b3000a7500d3a0001d410a341001032004140010500020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x70d13254568c94932828283808080808080ff, 0x4cc40c186900da089381103d840c1148408b0080c642228003c25a40245022228940b9101070602b9801830d201b4100da0200d8100950be60023050c2838456c086f60035b20193a8041029291061da040d2018030d201b410a40a4c0058690091408880cc188c411006c0991030210b2380c204063230184608a4d2012281113340851824293a80030d201b411040a4a4418768101a4421ee001d201829029300161a40245022232206391011a402450222668108186900da089381146090a4ea01040a4a4418768101a44200d822d3810289048186900da08d2050348901a4420c044c06c11006c0804a846040c2810932206391011a4024ed0010c7410e3c0071c04061a40368224e0443050cb9810dcc406e70037b0018c12149d402081494883006d042082482031915904108591022c20814948830382824760801b600408b084064100260203180da08820525220c3b4080c8818690601c0611041841018c1085901c0c8c081852242d201829029300161a402406d042082482031915904108591022c20814948830382824760801b600408b084064100260203180da08820525220c3b4080c8818690601c0611041841018c1085901c0c9a44206040c28109248909244246040c6910128111004a840a83200f095220c1a440460612380c100950a310440c34806d0403013020318108a20381947608124e80d22406910869101348048a0444ed400410292b540001b0206412009d20c186092248d0052280311041240fe0006d040406301ee00408b00661846030a3048527500820525220c12448482092500621830c0811600cc308c06146090a48849040a4a4418768100c0818522423061224892340148a00c4410491022c01986070184080c646030a3048524424061a40368220814948830ed02024884820318408b0283841c184021144922428445020830940188a442450062348900a0e1060c242810c24890904124a00c4306181022c01986070184080c646030a3048524424061a40368220814948830ed02016a84124424507083830814086124484820c25006229109140188d2240283841830901b0446040c2810946030b48808a00c441061040631a4420d2208e4050720300186900da080602603680a111400fe008205256a800036040c824d201829029300161a4024d2012141c2208149800b02045842228140888a00c40660c006c0991030210b2306121c061020319180c230452690113480499a042061a40368224e0446040cad801f6c006b60437b001ad900c9d4020814948830ed020348843480600c34806d042902910418460418080c66002c348049a40242838441029300160408b08445028111140188c88183020c722041a4481a4024d20226910120814918242e440424890b48060a40a4500626002c348048a40a4380c220830820318a00c4c00586900919103070184061a403682080131c88108c0611022c1a4481a4044d22026900920814918242e440424890a7e0031d820d220228111104185080c88c0614222801ec200c34806d044102924e06007430fb000fe80040e064d22103020614084815064408b08445010026020319f2081fd000d6a0814ea00d22406910869009348089a4404ed400410292b540001b0206412009d200286404064800700101929106118a088c061348120e0c203070838380460889a4411a40a0d20604102901b440027486440c72202348049da00218e821c7800e38080c34806d0449c08860a1973021b9880dce006f60031824293a80410292910600da08410490406322b208210b22045841029291060705048ec10036c0081161080c82004c0406301b411040a4a441876810191030d20c0380c220830820318210b203819181030a4485a4030520526002c3480480da08410490406322b208210b22045841029291060705048ec10036c0081161080c82004c0406301b411040a4a441876810191030d20c0380c220830820318210b203819348840c08185021249121248848c0818d220250222009d20144641018c844501002620a14401e1806c825220c231410507088c51069021140889a40a02810c1810600e0640a23206026036880190481018c84450281112001c040098828510078601b209488308c504141c2231441a4084d2050140860c083007032051190320301b44004064012a15220c231411180c2690241c184060e10707008c11134882348141a40c08205203688004e90d2208522181022c211140820c250062183090c08195b003bd800d6e006b640327500820525220c148848a00c469108141c20e0c205021830206140848a44900274800f180101919103060418e440424892340148a00c44104903f8001b4101018c07b801022c019861180c28c12149d4020814948830491212082494018860c24204580330c230185182429221241029291061da0403020614890924424507083830814086124484820c25006229109140188d224028384183090c081850212d2018030d201b410a40a44106118106020319800b0d2012690090a0e11040a4c00581022c211140a044450062322060c0831c88106912069009348089a44048205246090b9101092242d201829029140189800b0d2012290290e0308820c2080c628031300161a40246440c1c0610186900da082004c72204230184408b06912069011348809a40248205246090b91010922429f800c7608348808a04444106142032230185088a007b08030d201b411040a49381801d0c3ec003fa00103819348840c081850212013a4010190144641018c84450281112001c040098828510078601b209488308c504141c2231441a4084d2050140860c0830070320511903203003c600da20064120050c801445000e02004c400380203180da202810c006c200144404064044300221200a289f2081691201c0611800b05021830206300321a440482092500626900c300161a40245006223d805a4181244248c41146280b9009173081691201c0611800b0d2202d2208491090a043082092d220248c28804e9033503108590330c003c24701826906034824104124800d03020c348241041246040c40068300320a043050212080c6348900e0308c00582810c18103180190d22024104928031348061800b0d20122803111ec02c00c830206140848203180cc18066180842c81986001e1240068033060e03041018c28109300161001a0d22106910434890348809a40248c501720122e6103a440491851009d2066a06210b206618007848e0304d20c069048200340c0830c00c8690481810318019050218281092003415c82282092691201c0611800b05021830206300321a440482092500622bd0045ec02d20c09221246208a31405c8048b9840b4830248849188228c501720120c08185021269048208248c0818800d060064140860a04241018c13b8083306003c24d2208d220269009144305c8018380c11810602031850212e4024722022314111882206618348241001a050218380c2181030e0304c00c80660c181061001a001e12a44181c060b90091c88088c504040631a4420d2208d22026900923104460c30410490bd805a4480701846002c140860c0818c00c869101208249401888209240068181060c0818a00c4380c1040630a0425ce04193a8072204391040a75000fb00a8031140889a4024e40187220802031850212ed020fe80073c0820c4582045803306391011a4044d2012348208044b06041807b08450532b60077b001ad900c9d402910601018c2810934890021144718228ec101c70094ea000cc183020c20034003c2548830e4404462820c0c25a4404d201248c28804e9060c30380c1040630a0424718228ec101c700a3141060612918c169c400c18600cc18d220269009291060c8818380c1008961800b0502183020c200343b41000cc182810c18106042164c00c8611282910c348049a4030380c2008961800b06040c080c6140861001a0c2250380c230016020318d2210d220849109104125a44048c41134830004e906040c00f09720301a4104c2250502282910c348060701840112c300160c08181018c69108348901a44048209250062422280186900da088c501410290154240c04c00f0c01c0c8c0831020b28285128860a314101018c69108690282081480fe000641203608a31405a40a082052033060c083118a025205241029348061800b0d20122910901b410a40a4d22020368220814918822306181c060b488080da0882052462088e0304c005840068348301c4c21a440406d044102923104460c30380c11810301869118a025205241029348061800b0d20122910901b410a40a4d22020368220814918822306181c060b488080da0882052462088e0304c005840068348301c4c200c348380c21c060a31404a40a482052691012461440da088c50141029018691a4030c0058690090186900da085205229d400c186033701182867e800504125da080080c6308940e0308c0058080c6348843488212442441049691010186900da0882052462089a41806040c2810902a8481b0440c04cd201829029300161a402452212031160e0304408b0080c6422280c1860927406440c690093b400518a0293a80030d20c08300da08820525220c01b0440c824b9c009860c8e34045021269120042289844a1a403052218030d201b4040da0806026690280e0308c0058080c6281141001a0108a269120348840c0818d220250222009d200ea040514400d8101019001444088480102924892348809a00a4500622082488116092248d005228031104124408b00661846030a4ea0007510ed800dec006b64025aa08820525220c0a449060c305128846030a3048492248d22026802914018882092204584102929106060c245128846030a3048492248d220268029140188820922045841029291061da0403020614890b3e0031f8019f800c760800e860d2208d206069028208148d2208522181022c211140820c250062183092488480c348820525220c148848a00c469108141c20e0c20502182912401dc20c184870184080c608064a301851824249124691013401480c34806d0428031104124408b0820525220c3b40811d820d206041029081160507083830804228924485088a041061280310a0e11da040e4060183090a0430074306910469030348141040a449109141c20e0c2050218491212083094018860c2492212030d22081494883052212280311a44205070838308140860a449007708491212082494018860c24380c204063040325180c28c121491090186900da082045841029291061da0408ec10722040e03081018c100c946030b488080c34806d041022c20814918242e440428031124484d22406910834882124425a40c06006469028208148408b0283841c184124485088a041061291091244848209250062183090e03081018c100c946030a3048524424061a403682081161040a4a44187681023b0405aa102810c01d0c0154249224241049280310c1848408b00661846030a3048524424820525220c3b408092212283841c184124484820c250062141c23b40800cc30e4060183090a04300d8223020614084a30185a44045006220830820318d221069104720283901800c34806d040301301b405088a007f00410292b540001b0206412690090198305070803a18001c60421641018ced040249d0230185a440400d8128860944381c80a08445003d840a0e1007430080c601d44081160e2610d2012362820b64066040ced800d6c086f60035b201061a40368220814948830ed0206900c0186900da085205228031300161a402449121690112c90480c34806d0441029291061da040691087b8004c08185021249121281110e380973003061a40368224e0457340118286141c21910300c34806d04001c60c083040098e440446030b48809a00a4500622082488116007430ed800d6c086f60035b201820525220c19103070184061a403682000e3040098e440446030a30485a4404d005228031104124408b049121690112c90480c34806d0401c0cae60437b001820525220c3b40806040c2912129029140189800b0d2012322060e03080c34806d04001c6080131c88088c06146090b48809a00a45006220824881161040a4a44187681023b040d22108c12124890800e301018c6910869030081160c00c8d205041029348061800b0d201203682148148a00c469108140860203180c34884450040630801300da0882052001c60a0431c8810e4404280311041840c348d205028944000e31a4030d2012030d201b410a40a450062348840a04301018c844503220623018518242691206910134804870184061a4036822081481018c0038c14086391021c8808500622083084216407032302061408481b044408b0080c64222208013082092820527200c391041da0406440c030d201b410007183020c10026391021180c22045834890348049a4044d220241029230485c88084912167c0067e0031f8018ec1046030b48809a40245022220830a111400f610061a403682208149488308c06134890348809a40245022220830a111400f610061a403682208149270303020614890a37042a741003a8847608000e31088a02004c420320186901018c06d0441029291061da0406440c46030a30485a4404d2012281111041841018c03a88030d201b411040a4a4418768100421643050c6440c080648c0831c8808080c646030a30485a4404d0052030d201b410a00c4410491022c208149488308c0616002c180190a00c441049422282101901018c2004c0842c8186900da088205246090a4e8406040c2912146030b00160c00c85006220824a11141080c8080c6100260421640c34806d0441029230485274201ba80cdc40460a199f0019f800c7e0063b040074300381929029140189800b0d201229029140189800b0d2012322060e03080c34806d04001c6080131c88108c0611022c1a4481a4044d22026900920814918242e440424890a7e0031d8206910846090924484d22406910869030348141040a4491090406321019050218491212083094018964824061a441029291061a7020061a469028104184c00c806d043220623018518242d2202690090e0308a00c4410610406300ea200c34806d0441029291061da040061a469028144a21a4030d2012030d201b410a40a45006234884020319088a0d2018422282101900c34806d0469028144a201018c2d50872204391010c00c850062208308a0430210b203819181030a04240a83220458422280801301018cf9040fe8006b5040a750051288348901a4421a4024d2022691013b5001040a4ad500006c08190480274800f0c01c0c8c0831020b28285128860a314101018c69108690282081480fe000641203608a31405a40a082052033060c083118a025205241029348061800b0d20122910901b410a40a4d22020368220814918822306181c060b488080da0882052462088e0304c005840068348301c4c21a440406d044102923104460c30380c11810301869118a025205241029348061800b0d20122910901b410a40a4d22020368220814918822306181c060b488080da0882052462088e0304c005840068348301c4c200c348380c21c060a31404a40a482052691012461440da088c50141029018691a4030c0058690090186900da085205229d400c186033701182867e800504125da080080c6308940e0308c0058080c6348843488212442441049691010186900da0882052462089a41806040c2810902a8481b0440c04cd201829029300161a402452212031160e0304408b0080c6422280c1860927406440c690093b400518a0293a80030d20c08300da08820525220c01b0440c824b9c009860c8e34045021269120042288c306460c30690411c0609a41801018cd201830032020319800b0d2012291090186900da0852052348840a0430d20c006c11032091a448070184c005841029104124502182004c01c0c81b0440c8240602608064817c21c80c03020614084880131040a493811001c60a043060418038190320901b04461832061a40368220814948830ed0206900c0186900da08520526002c3480485070852212348900c0818502120550903608818098108a2012a81860c8c1860d2082380c134830020319a40306006404063300161a402452212030d201b410a40a469108140861a41800d82206412348900e0309800b082052208248a04304009803819036088190480c04c100c902f843901806040c2810910026208149270220038c140860c08300703206412036088c30640c34806d0441029291061da040d2018030d201b410a40a4c0058690090a0e10a442469120181030a04240aa1206c1103013021144d224069108181031a4404a044450228009d200360402052010290145101109002052020325220c231411180c2690241c184060e10707008c11134882348141a40c08205203688004e91180c2d220269009140888820c28445003d840186900da08820525220c230184d2240d220269009140888820c28445003d840186900da088205249c0c0c0818522428dc10a9d0400e064075108ec10036821401888209200c86040630403240f7008c0615cd004ee8037b001ed02047680042164408b0820525220c0a0e111d8200038c42228080131080c8061a40406301b411040a4a441876810191031180c28c12169101348048a0444410610406300ea200c34806d0441029291061da0401085901c0c860a180db0000c86040632101904009841049280310e3809da0408ed000842c881161040a4a44181c14123b040d2210d0052141c202031820192061a403682300161a40a060064460909244841018c6910869030180191a40a0820521022c2111400db0000c861022c208149080c8a44181c14123b0401018c2d50872204391010a044441061460909244841018c6910869030180191a40a0820520842c8a04311824249121348901a4421a40c0d2050410291244241018c8406414086124485244445022259209018691040a4a441869c08018691a40a06006446090a081480c3488c061040631a4421c8820e440430032140888820c206d043220623018518242d2202690090e0308a0444410610406300ea200c34806d0441029291061da040061a469028144a21a4030d2012030d201b410a40a45022234884020319088a0d2018422282101900c34806d0469028144a201018c2d50872204391010c00c850222208308a0430210b203819181030a042402748051190406321114040098828510078601b209488308c504141c2231441a40845022269028000e30502183020c01c0c8144640c04c06d1003209124491a4404d005228031104124408b0491246802914018882092204580330c2301852750003a8876c006f60035b2012d50441029291060522486440c030d201b410007183020c10026391011180c28c12124892348809a00a45006220824881161040a4a4418322060e03080c34806d04001c6080131c88088c06146090924491a4404d005228031104124408b0820525220c3b40806040c2912167c0067e0031f8018ec1001d0c1244848209250062183090811600cc308c06146090a48849040a4a441876810124424507083830824890904184a00c42838476810019861c80c030612140860c0818502122045804063211110400984104941029390061c8820ed020322060186900da080038c18106080131c88108c0611022c1a4481a4024d20226910120814918242e440424890b3e0033f0018fc00c7608230185a4404d201228111104185088a007b08030d201b411040a4a4418460309a4481a4404d201228111104185088a007b08030d201b411040a493818181030a44851b82153a0801d4423b0400071884450100262101900c348080c60368220814948830ed0203220623018518242d220269009140888820c2080c601d440186900da08820525220c3b4080210b2182863220604032460418e44040406323018518242d2202680290186900da085006220824881161040a4a441846030b00160c00c85006220824a11141080c8080c6100260421640c34806d0441029230485274203020614890a30185800b06006428031104125088a08406404063080130210b2061a4036822081491824293a100dd4066e2023050ccf800cfc0063f0031d82003a1801c0c948148a00c4c005869009148148a00c4c00586900919103070184061a403682000e3040098e440846030881160d2240d202269101348049040a48c121722021244853f0018ec1034884230484922426912034884348181a40a08205224884820319080c82810c24890904184a00c4b2412030d220814948830d3810030d2348140820c26006403682191031180c28c1216910134804870184500622083082031807510061a40368220814948830ed020030d2348140a2510d2018690090186900da0852052280311a44201018c844506900c211141080c8061a403682348140a2510080c616a84391021c88086006428031104184502181085901c0c8c081850212013a403209003c60051440442404063211140a0444800701002620a1440d904a4418462820a0e1118a20d204269028003c6001e180038c140860c083007032038892894400a0c40071800d84014508144640c80c051190321101b440040640442400814801444005128007010026001444040640443069028300161040a460064009508c0818502122810c0406321019001b020442401019001445088a005b090301300286405144204580050ca11140800d02004c040630a0424c00c8d2050690302081480514406026006c08080c800a22044240081480ea040051208144040a0820504204901024201d4100061801122004140010500020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 59900000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x70d13254570c51962828283808080808080ff, 0x99882ccc4167600b1f10199882ccc4167600b1f10174a084cc4166620b3b0058f880ccc4166620b331059d802c7c4063e0831304c99882ccc4167600b1f10199882ccc4166620b3b0058f880c7c10626098e9410039240300ca2b241173008b88262014226118b23026012972208144225c8808942126a1010180a5060c406f804043302234861c1030e0445208b100a0a04504006820034003e21c8820510c868029390091a8440d42084509222904401c3030206080649001a001c1840068007c4350881a84108a124452088038602019240068007060e030870184380c1300163508411424882051620140c0830800d000e18044690c08300704c40068007c4391040a2190d422068029300161c80488a124452088038606040c100c920034003830800d000f884509222904401c30100c92003400383070184380c21c0609800b1a84208a12441028b100a060418400680070c02234860418038260dc4146e603284248205101c921800b0a8430088d218429391010a2182d42084a111250849a84048205101c92040324800d0e44102886400e490800d03020c28860b91011a8410d420241028a50849040a20392430016150860111a43020c72202391041a8410d42024102880e490800d006f8018103093c12701826002c620140c0830800d087920e20140c0830800d0c40186a0091401888b609380c1300163100a0604184006801c92208145c8808e4410288610e0309c8808e44106a1012081440724800f885220c0c0818201924006800706096c120ca1240068007c4391040a2190d005272012350881a84108a124452088038606040c100c920034003831a84208a12430016208145880503020c20034003860111a440068007c4350881a84108a12445208803860201924006800706350841142486002c1c060a08145880503020c20034003860111a4380c21810600e098800d000f8872208144321a8440d00526002c390091142488a4110070c0c0818201924006800706350841142486002c41028b100a060418400680070c022348800d000f884509222904401c30100c920034003831a84208a124300160e0305040a2c4028181061001a001c30088d21c0610c08300704c1b8828dcc0493c120ca12510c168029350881a8420e40246a104208144a2182d422068029350841c8048d420801c92208144201924006828860b40149a8440d421072012350821040a23020c28860b50881a00a4d421072012350821040a2100c91810600e490800d0510c168029350881a8420e40246a104208144604182ad0498103144305a00a4d42206a108390091a8410820511810603e412701826002c41028b100a060418400681810600e098072483020c080649001a0331851b8828dcc0440324800d082051720120e0304e9408e40246a104040324c0058380c1410288c08301f2090392418106040324800d08205172202391040a2184380c2007c4350881a84108a124452088038600724830206080649001a001c18942124102880e490c005854218044690c2149c8808510c16a10425088928424d42024102880e4902019240068127824c081849e09380c1300163100a0604184006843c90791011a8410d42024102883e412c0058c40282003400e491040a2e40241c0609d2810701826002c620140c0830800d00392441028b91011c8820510c21c061391011c8820d42024102880e49001f10a441818103040324800d000e0c032848b64121f3010906614782310180a00c45022268029310141880302004c01c92003e2060710c40602003408116061c2050062722021508611424294212181c40c083070182380c2037c03100a0800d000e186203001ca20408b009066620300e0304705043838003944081160120ccc40601c0608e0604614242ad80956c04ae602575012ad809dc40791011a8410d42025120cb91011a8410d420245090abb0026040c0722218708140189c88088a1214a109291060a843030388181060e03047018406f800070c3101800944c06019680293101409264830c186a1100e0a09694202004c1c0608e0a0870700502284a1093508080c0328b882181060c0e21e9400d4208410289a049096243cb120f0222391011c88808a50418103040324c0058542181022c1408a0800d0e44042a10c22940528424303881c060980190a25103020c1810315c820120ccc406020034391010a84308a5014a1090c0e207018260064289440c08306040c5720804833310180800d04b1219c0610e0305280a494212452809800b0604182004c7220212e6020e4500722225890f2c48270184380c11022c1800b060418e44042a10c25014914a02942122811402419861c08e4410288608c0e20604183020628114150861880a0e440462030226308800d05720803d0312c48796241380c21c060881160c00583020c72202150861280a48a5014a1091408a0120cc30e0472208144304607103020c181031408a0a8430c40507220231018113184380c21c0609800b0a84309405245280a5084860418062982003415c8200c524cf0208300cb81111c8880e44040300ca50849a84205022818708144185c0888c40601c0608c2849c880894212181c41800b1a84203020c45c0322e208120cc30e0472208144184a251060064181c43101806041830206281142508480c032400686781072c483e940082051349900e0a08a843068124181031a048569820f4c00722201408a051e0874a0832206391010a84308a50141028a508486040c665087222012c48796241380c21c060881160c00583020c72202150861280a48a5014a1091408a0120cc30e0472208144304607103020c181031408a0a8430c40507220231018113184380c21c0609800b0a84309405245280a5084860418062982003415c820120cc30e0472208144184a251060064181c43101806041830206200341408a128424820510070c1a4c81c8820510c12a10c1a0490d0242380c203dc0229405040a2b4a0218103199421c888028f0432206391010a84308a12141028a508486040c6650814782003861880c004a266781041806517044e4408289410211440051200e18620301001a00f60807b80039111001a061830c40601842935088061424bd800cfc007d2801694043020614084a2e019a84108a5044102880e490ac1308ac9045c2220c1880df008a41134094144304a2112502282a10c350048c00c830852181030a04251308cc402820034003e21880c05006228111350049880a0c4018048330e030461c0807222039140e0a085071030e1045090a08145a8404d4012280313910118805040068007c4310181c8810c401872202229405a844050228281110c306070504283881850c310181c8810c401872202229405a8440502221860c0c286070182c40600391401ca2061888072286a021229405a8404d4012722020e03058805050228048330a0424610a407222048330e030461c0807222039140c3840618a02810918429229405a8404d40426a011350049c8808c4028007c4391011a8410940524a1110e0a0850710942126a101208144408b030388340921a4c80a84303020634090b91040a2510c405072202391020a25040845112782493c1249e0930e1028031391010a84308a41145090a081452842430388300323100a0800d00f92098509140189c88088a41145090a0814528424a44182a10c0e062070184380c130032040324e940824f0498708140189c88085421845208a28485040a294212181c4180191880504006807c904c2848a00c4e440445208a28485040a2942125220c15086070310380c21c0609801902019274a042102ca08144800d00906618702391040a218230388140848c0818a8430e440472204144308a25100f90492782493c1261c20500627220215086114242820514a1090c0e20c00c8c40282003403e482614245006272202228485040a2942125220c15086070310380c21c0609801902019274a04127824c3840a00c4e44042a10c228485040a294212181c4180191880504006807c904c2848a00c4e440445090a0814528424a44182a10c0e062070184380c130032040324e94086812118702391040607102810918103150861c8808e440828941144a201f2090845107cc04a3c1001c30c406002513018064005122810c0812125014850702380c2300160048a4a0450c40606202801806517104088d2620140a04304009800289040a20409081028203d8000893003611331058b8821c060a08144408b0080c628114310181880a00652814084a9109007a4006019006c20a043117300c402841831004cb0610a403d8062030080130701826002c00706021145170442810c03284a5680b69420b5a00ab84081806400718d72006a10435c00420192400681002622a1480265800e0c04228a2e08800718d42084102881ec8050218065090251306e60337101db800cfc0075c0800944c0601918106000a2420484820d2048330223481018c2810c03284b100a1880c04006800144820510204840814101c9200449804a420309101290b100a002142010a2620140a0430701826002c140860194242c1a2100c96a104000a24ae102380c13001614430407a400442c00706021144080700132c08064800a25880508b822140860194240944c9b880edc0067e003ae040510c128944391011280a494212620140100e020192942226a101018064005123020c41028a50149ae002570816bc0067e002701826002c620140c0830a04500601908064821144080706002c620141408a0d0248380c10300c8c083000512302060300c800a2450218380c1300163100a0a0450940526b80095c205af0019f8008300c840324c0058c402828114021144d0248380c10300c8c08306040c002890300c800a2450218042321c0608108c8c0058c4028140861408a04009800289025133101400f640039240089300c244701826002c2a10c25014928424c402810026000a240944c0601945c1122e48020192002890201c0128994888806019620140100e020192002891408600e49007b0003091042288036118805094052620280194a0a21820403804228a6e00b1304ca0a2614084840325a8410002894dc4076e0033f00104a260300c8c0830d024854218149922d304020192002890201c144304a2510e44044a029250849a840406019620140100e020192002891408600f600108a200d8400e92040324007180403814084b91080108a2510c16a104144a04a250403d206201800361006122820511c0609800b188050100c90201c0c08306040c940526a10122904451e08a44501c060984c918805004038620242501486041806019044693100a18809094052021190e0305c8840510c172220144a0800512c40280201c310121a8084e444001ec0018064108a201d2408064800a24080703020c18103250149a808482051040630403240051204038181060c0819280a4d404201e900108c9040a2080c6006c200c2440c0322810c4a02900c24408464c402800144812899880a007b20012920e030470182060191022c1800b0108a200d843221426e20270182204587221025014928424060194102882031801b083020c28940812898c8830510c1289408c0830a84306440c4a02900f6000c03208451006c200749117104380c1410288811601018c281097221025014807a4006019006c20a043070182e44202886094412401c183020c28904a2904407a400442c042288a043008070039240201c00c245173005022800996144a20502182004c03284b91040a2182d4210620183811100b648d42204102881ec81c88800392401ec000c244108a200d841c0609800b1040a22810c0300cb91010a21820403828860944a20a8430e44044a029018064080700132c01848944304a251003d8004228803611c8840e44102a10c391011280a406019018488100e000718100c94dc4067e003b7001d70200129200e4900612408451006c20094900944c5128801ec002114401b08e44207220800e49006122c4050620183910100c0323020c00144b91020a0444001864cc4162e20870182820511022c020318a0450c4060620280194a050212a442401e9001806401b082810c45cc03100a1060c40132c1842900f601880c02004c1c0609800b001c180845145c110a04300ca1295a02da5082d6802ae10206019001c635c801a8410d7001080649001a0400988a85200996003830108a28b822001c6350821040a207b20140860194240944c1b980cdc4076e0033f001d702002513018064604180028901c92004498061228007040038000a24800d001126018488211440030c1024808121208348120cc088d2040630a04300ca12039240089300c24588050c4060400381001a0005120814408121020504021440203101cc08014440180c004140010500020c0020a),
  (0x70d13254570c53132828283808080808080ff, 0x4062011a401450b100a004062010267a90022f400e24100398101ec000061801122004140010500020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35700000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x70d13254570c92932828283808080808080ff, 0x101925b0432d82196c10cb60865b0432d82196c10cb60865b0432d821400685220c1a4090120c2100c920034015430800d0746085220c3100a1040a407f0034812024184118a438308040633101802048410242040a0a2660512a0818286410313101802048410242040a0a08149880c010242081210205040fe0006f10410313101802048410242040a0a08149880c010242081210205040fe0006f105220c000e30408b0c40284102901ee007030228109182291a4110c00c8080c6620300409082048408141410313101802048410242040a0a08149880c010242081210205040fe0006f1056a8022660512a0882062620300409082048408141410290c081850212080c6620301001a02048410242040a0ba50100b710c402802f8401fc000de20080c6620300409082048408141410310c081850212080c6620300409082048408141410290c081850212080c6620301001a02048410242040a0ba50118805005f0803f8001bc415aa0038380301131a409070302381845220c391021880500598944cc08c08305aa080028901e8800d6100730200c864b408a2f2000a23200d84001c60c083112a08a4418348123100a1040c4c406008121020319880c02004c00144820510204840814101cc08a04300484c52a822b1011a4410ac410d60100145100429807a200398400853002864800d08206244a881a4110c00c8562101c1840090986008c28109140860203180a2322810c1810600909801b08a44183481222544112a08c40284103100f441ac020010a6400380100e0051446902430032024185000e0380c2448888e060470700a4418722043100a1040c403d10008530100e0d20486006404830a001c070184891111c0c08e0e0148830e44086201420818807a20010a6006430100e00514405119008532001c007a20820625220c081160d2048010a604830a001c0800d0080c60201c0144640214c181891c0c4180191040c406230140848203182019200d84400380100e0051440038c295410090992d022d60100288ca2544112a0838181006c2000e3060418024265220c1a4091880508206201e8835804005144010a65208cab4404a55048bc2044a82291061880308206203f8001446512a2089504006c2291060d20488206201cc0b5804070302028a200853000e306041802426048308100e0502123020600144958808e8611c406008121020318502183020c10026009099008c800d845220c1a4110d220800a196201420818807a2056202300323580400214c080c6140860c083040098024264023200361148830690443488220818807a20600646b0080042980c444800700050c8100e008070028a262030000a241028810242040a0958820040640051103118002865880602810c001448c083008070005110101900448402248d60206b10000061801122004140010500020c0020a),
  (0x70d13254570d11932828283808080808080ff, 0x807004038007c40c0e200c83004038001c60a0e102048410242040a09a46100306200289289412990418806000d84006c08090c001b02005110085100909002142e60207320000061801122004140010500020c0020a),
  (0x70d13254668c54932828283808080808080ff, 0x612103280a30098060320112c0050c820704800d0002890095100d4251d8208c026462030036040ca02010290221220a149860600112c046a0940889088a0800704740900a28806a12e402428941144a21c88088285272202144304c0058c30305220c081160507080112c046a0a11141000e08e8120145100d424a0450012a2009541448251804c8c406006c08194040884802031410288e081040292080461c1200e082070404065040328800061801122004140010500020c0020a),
  (0x70d13254670c52932828283808080808080ff, 0x39811c1200e0820704040350401a8080061801122004140010500020c0020a),
  (0x70d1464c364b131c2828283808080808080ff, 0x20588084a4a005204032000c32800c4101848046421032020308800d02858103d0400c8903051000c18010161b0a08a424830019142830a16095804206a1803d040084a406448054120c14400306004058040b101094800618a00520102663c1031f00158022ac08163d000014440fc0007a0401903060a083050200414000418008280020a),
  (0x70d1464c368a931c2828283808080808080ff, 0xc3410a0052c4c10140488a161050b020558418484800618101842844602ac20a01486121284450020988046840234442248102a21001a01018410049142c08082a40bc0800e06011140082a45090cc4c0414048bd20416902207a0803c0c2a501850a0c309090048ca9141001c0c00c1801114003031ad011f6800ebc00403060018180222202a030110c001c0c00e06022120110c0a0052022280081331e080b44105a28001903060a083050200414000418008280020a),
  (0x70d1464c368b131a2828283808080808080ff, 0x7110207c0401903060a083050200414000418008280020a),
  (0x70d1464c368b15162828283808080808080ff, 0xdb200fd0204038300215207c0403e081041898c80828d800241921019001b08844440320c2910440dc0801222024132101900c8180202c144a201b81001c3001222022120110c060a1208146140488110c008848c60606302200ce200b42407a0203f00291045090a428d8003e0800c831088a00640c144230a260860a1204430022123181818c0880338802d0901f0400fc0084450564a02b34000f404a45015642100c8300c81828846182848205185012204430022123181818c08803388144230168480f82007e00006c2211140500a4ac9405668001e8100f404a4501564210a21180c81830509000c3164900400a2080c2018d08c00645130402129210260042a40215200e0c0085480c8305934080070210260084a4202980320c008549001a001c1828846182848120c81028c8484600854819031f0480190a1630120a36018c808a4411037020048880634230019144c10084a484098010a900854803830021520320c164d02001c08409802129080a600c8300215240068007060a211860a1204832040a3212118021520640c7c12006428451b00c64045220881b8100244404430022120a02455b005f9200564412121180dc08a44110070601209801c180202c022120110c00886004424009110a211959104a80a2609091400a402152800700101601e0880634205a120c1c2040531e00a000e0c009113190818c820c6404522088a2119800b084450140290036105012228846019060a21180c81830509000c316490010184100492c904164a0051302182820c1408014440180c00414000418008280020a),
  (0x70d1464c368c960e2828283808080808080ff, 0xc140800a240140c00414000418008280020a),
  (0x70d1464c370b13162828283808080808080ff, 0xb4030500188c0064a4218521096321001f0800b424011a102119040124400a2080c1040a30046880ca1218248080248203080b424182880201c12cc10304901004904061081511e80405210c290848194240f820182880320c0a0244304901004920034060a205012400d840406108151008070a003163d000c1424a421206509000c30100e006418c403003214004099e808007a0403f000a26040640c182820c1408014440180c00414000418008280020a),
  (0x70d1464c370d130e2828283808080808080ff, 0xc140800a240140c00414000418008280020a),
  (0x70d1464c662a931c2828283808080808080ff, 0x60c00303000a2289406259013d01014802200414000418008280020a),
  (0x70d1464c662b131a2828283808080808080ff, 0x801442009200a1210028820119f5001db800ef4004c2a05178080028965d0012c809978000051144a033d01014802200414000418008280020a),
  (0x70d1464c662b15162828283808080808080ff, 0x20051080248801441008cdf000a59043d010051a0828d80520088014440180c004140010500020c0020a),
  (0x70d1464c664a929c2828283808080808080ff, 0x3e60039d4000020a0020a00020c0020a),
  (0x70d1464c664b119c2828283808080808080ff, 0x1002880303020092100490402333b0019d4000020a0020a00020c0020a),
  (0x70d1464c664b13192828283808080808080ff, 0x10028840124400a2080466781033d0019e400f0840184088c202401032004140010500020c0020a),
  (0x70d1464c664b14962828283808080808080ff, 0x10028840124400a208046466083c410051a0828d80288048014440180c004140010500020c0020a),
  (0x70d1464c668a919c2828283808080808080ff, 0x65040020a0020a00020c0020a),
  (0x70d1464c668a93192828283808080808080ff, 0x3c20051a8084b202184088c20240103200414000418008280020a),
  (0x70d1464c668a94962828283808080808080ff, 0x53208146820a3600a201203282019440014440180c00414000418008280020a),
  (0x70d1464c668b15132828283808080808080ff, 0x80249001a01008c08046100288110c002450cf020566082b34009641028981146c00006180112200414000418008280020a),
  (0x70d1464c6709919c2828283808080808080ff, 0x400a21004910028820119fa001f9800fa02000c6040630400414000418008280020a),
  (0x70d1464c670a53162828283808080808080ff, 0x3d800051a0828d80290048014440180c004140010500020c0020a),
  (0x70d1464c670a92962828283808080808080ff, 0x801442009220051040232a7401e808028d04146c00014440180c00414000418008280020a),
  (0x70d1464c670b11962828283808080808080ff, 0x801442009220051040233ec003e808028d04146c00014440180c00414000418008280020a),
  (0x70d1464c670b13132828283808080808080ff, 0x400a21004908024820119e808028981146c000061801122004140010500020c0020a),
  (0x70d14654362b131c2828283808080808080ff, 0x30504004140010500020c0020a),
  (0x70d14654364b129c2828283808080808080ff, 0x305040020a0020a00020c0020a),
  (0x70d14654368a531c2828283808080808080ff, 0x3050400414000418008280020a),
  (0x70d14654368a929c2828283808080808080ff, 0xa44100020a0020a00020c0020a),
  (0x70d14654368b119c2828283808080808080ff, 0xd80800414000418008280020a),
  (0x70d14654368b129a2828283808080808080ff, 0xaa0800414000418008280020a),
  (0x70d14654368b13192828283808080808080ff, 0x60a0801032004140010500020c0020a),
  (0x70d14654368b14962828283808080808080ff, 0xc1410014440180c004140010500020c0020a),
  (0x70d14654368c560e2828283808080808080ff, 0xc141000a240140c004140010500020c0020a),
  (0x70d14654368c960d2828283808080808080ff, 0xc141000618012120020a0020a00020c0020a),
  (0x70d146543709929c2828283808080808080ff, 0x305040020a0020a00020c0020a),
  (0x70d14654370b12962828283808080808080ff, 0xc1410014440180c004140010500020c0020a),
  (0x70d14654370d128e2828283808080808080ff, 0x1a82000a240140c00414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24680000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x70d14654370d130d2828283808080808080ff, 0xc1410006180121200414000418008280020a),
  (0x70d14654562a931c2828283808080808080ff, 0x291040a141050a0200414000418008280020a),
  (0x70d14654562b131a2828283808080808080ff, 0x409808062cf020e7a0077c0039f0010028969d0014c82158820ac500520088a141050a02004140010500020c0020a),
  (0x70d14654562b15162828283808080808080ff, 0x142808014440180c004140010500020c0020a),
  (0x70d14654564a531c2828283808080808080ff, 0x35e0036f001d5a0002a030a141050a02004140010500020c0020a),
  (0x70d14654564a929c2828283808080808080ff, 0x291040a141050a0200414000418008280020a),
  (0x70d14654564b119c2828283808080808080ff, 0x4288021420202c1a94130b040a24125b00c0d8860c0a480dc2000b911448481a848b60905b2080198480cc300a124f9040fcc0062b411ea040a5030500188152180661203381036030080b0058480202c008510042852d80410c461a94081b0180dc04fa800fe40062b4106a50475280007030024640030c3528261608144824b60181b10c1814901b84001722289090350916c120b6410033090198601424800b2400c0c0060c00cc30a2092289090048c80cc18940922d1812102601b8414a082a5011528408030300dc0800e060014495a82001818ad1012d8601281240dc20100c941622144a080123251288528409081300181806e046142400cc1801c0c002892b5043d41000a12400592000c30409202048428510040a220b11051212a50826001c1081300ab0802129420290030600245204032040630a1141000e0f9040fcc007ec003fa0018ad047a8102940c1400620018602a431001a01018c28909142280024640d80c03309000c30030600405856a0814484811098401a480464028490a1140080640091901612020318800d0001860060c0080b002144010a10014484090810288200516b5000a141050a0200414000418008280020a),
  (0x70d14654564b129a2828283808080808080ff, 0x2049000186081210028482049000a181428802051002242a4091019c092c4040a944a9420402320110989604230a82028c8a10189800b0010a60188480889809444502286a40812c090a941054a02008922001c0508a004032400381001a00030c04032008908080b0508a000a120050c2a51000051210242040a2080145ed001d4a0054a800a141050a0200414000418008280020a),
  (0x70d14654564b13192828283808080808080ff, 0xa910014480c8300a82405406142820a140401032004140010500020c0020a),
  (0x70d14654564b14962828283808080808080ff, 0x142808014440180c004140010500020c0020a),
  (0x70d14654564c560e2828283808080808080ff, 0x51a08552082a9401440222850414280800a240140c004140010500020c0020a),
  (0x70d14654568a531a2828283808080808080ff, 0xe6820c8e033ca081dd001ef000f70102800c404052044300101480409958820ac50002a030a141050a020020a000418010500020a),
  (0x70d14654568a919c2828283808080808080ff, 0x6504004140010500020c0020a),
  (0x70d14654568a929a2828283808080808080ff, 0x291040a141050a020020a0020a00020c0020a),
  (0x70d14654568a93192828283808080808080ff, 0x52208142820a1404010320020a0020a00020c0020a),
  (0x70d14654568a94962828283808080808080ff, 0x142808014440180c0020a000418010500020a),
  (0x70d14654568b119a2828283808080808080ff, 0x2049010242040a20080b00405806a28160908084a54006204131281142001c1000e040068011133b4083000e040068235140b04840425202226084291408a00c070033840101616c8201018c0018676c007bc00363104f18802b5043180a05a3028445000144840908102882005110028820504400a20814108121040921fa001ef000f6c004038180c81800289035143180a00c81806a22604193180c0582424204c010948803480826284450040631408a0800d0081440014488014420490f9040fe8007e6003f6001a0031000c30080b0b641000a120050c0028600142420051001448801440051240068035143180a004252200d2020988190600c818400680014488014401424080c6032061001a00051220051005090203180670806a28630140084a40826206418032061001a00051220051005090203192580c30a8203d843180a00143000a1210028800a256390100a18005090801455888020051035143180a00425201229084290104c5000e000289100288028481018c00a18005090801455888006a28630143190100c0704204c0109488034808262080c620034000a24400a200a1272c104203180051220051200340028600d450c60280209888014401424080c6200343960820d450c60280209888014401424080c6200340c2a20611124a109185410084a4401a404131040631001a000512200510050924b0198c06000a180050908014400512400685622014cc21a108420051040a08205100d450c6028010948421480826284450100288028481018c4006800914800a25cb04100e06035143180a004252041314222808014401424080c620034000a25cb04100e062998401a8a18c05002129009148104c5000e000a12040632111101028800289040a08801440d450c6028010948048a4210a40413140038000a24400a200a120406300286001424200515622001a8a18c050c64040301c10813004252200d202098820318800d00028910028802849cb041080c600144880144800d000a18035143180a0082622005100509020318800d0e5820835143180a0082622005100509020318800d030a88184449284246150402129100690104c41018c40068001448801440142492c06630180028600142420051001449001a15888053308100288205041028871a8028941211140400a200a12040630048a40143084450400380028481018c20051007031001a00143000a1210028800a25088880814400144820505088a020051005090203198c80800a1810028944824800d084444040a20205040143000a12100288205040051271a80168c082050420484f1820768107e4103fa001f9800fd8006800c40030c044300221201109002142ac410562800a141050a020020a0020a00020c0020a),
  (0x70d14654568b15132828283808080808080ff, 0x289040006180112200414000418008280020a),
  (0x70d14654568c550e2828283808080808080ff, 0x28904000a240140c0020a0020a00020c0020a),
  (0x70d14654568c948e2828283808080808080ff, 0x10190144640dc1006e0228031144825040c4840640842304090810288080c6010588104c5000e0020322043301b8200dc045006228904a081890888810846040a2040908400a2020320070c3e4103fa0010442402212004a8408848010297d8005cca000170400b81799002b104158a002850414280800a240140c004140010500020c0020a),
  (0x70d14654568c950d2828283808080808080ff, 0x28904000618012120020a0020a00020c0020a),
  (0x70d146545709919c2828283808080808080ff, 0x7c4207e4103fa001f9800fd80055a821ad40003181018c10a141050a020020a0020a00020c0020a),
  (0x70d146545709929a2828283808080808080ff, 0x15282152a00285041428080c6040630800414000418008280020a),
  (0x70d14654570a53162828283808080808080ff, 0x142808014440180c004140010500020c0020a),
  (0x70d14654570a92962828283808080808080ff, 0x291040014440180c0020a0020a00020c0020a),
  (0x70d14654570b11962828283808080808080ff, 0x142808014440180c004140010500020c0020a),
  (0x70d14654570b13132828283808080808080ff, 0x51302285041428080061801122004140010500020c0020a),
  (0x70d14654570c530e2828283808080808080ff, 0x8d20006194412405c0603014946820a3404c402801018804099cc040e6010552082a9401440222850414280800a240140c004140010500020c0020a),
  (0x70d14654570c928e2828283808080808080ff, 0x5b20865b041da04006e10548108144649304cd6002031091c8a080aa18c4028510512a408401c24498a40288cb5800893308302190c4c20042986c520b64109c6c0225091ac02007b1002a8c00c64406b20a94400370808014431184080c61b1c0758008ec60136b00a0034208189880c0102420288c8038600c542010a640038018a4431184a94406b001358041008c840068410313101802108c0814408121020504040640203214088bdc0023170089424620180188c050a2004038010190d8845888487620103611062e000484c0112400890b580800170400b8154a80158821ac4002850414280800a240140c004140010500020c0020a),
  (0x70d14654570c930d2828283808080808080ff, 0x5620801058b100c02049010248040a082051112a0c00b8151048b100a00204c57a00fb8005588200c460011a2620303100c00c4600342201019004098800d00761014088802c18400a21024808121020505ee001a209103b0115882000512035826b0103588000680c285041428080061801212004140010500020c0020a),
  (0x70d14654570d118e2828283808080808080ff, 0x521950849284244a2412c6024018c881b808a8430188c20842301b84002452c40600320c208190800d010242040a20c0a450488810846040a2040908400a206c06021190148c542124a1091009148084c58806082444281141001a0102881024818148a091102108c0814408121080144605221890c0201c3e4103f2101fb000fe80041b018542420423202918a842483110c18984500188048a588060502280201c0090c004848c4028012120042840170400b817a9002a904154a002850414280800a240140c00414000418008280020a),
  (0x70d14654662b119c2828283808080808080ff, 0x3e2103b5080f9040fcc007ec00200512daa000368216882148022004140010500020c0020a),
  (0x70d14654662b129a2828283808080808080ff, 0x80144014242005108124020119f5001002896d5001688214a820a5500520088154100aa02004140010500020c0020a),
  (0x70d14654662b13192828283808080808080ff, 0x2d900290044010320020a0020a00020c0020a),
  (0x70d14654662b14962828283808080808080ff, 0x20051102a088014420490080462d10439408051a0828d80520088014440180c004140010500020c0020a),
  (0x70d14654664a529c2828283808080808080ff, 0x76c006be003b9400004140010500020c0020a),
  (0x70d14654664b12992828283808080808080ff, 0x54886081861122308896f200168809c10128c412140c88a064800b24001860028880c4315a820de20001e8216882001032004140010500020c0020a),
  (0x70d14654664c560d2828283808080808080ff, 0x10028881504400a210248040233b1043dc801ed400acd4030f02182830e201860a06002e0400512dd2006ea0016480807812060920060c8014451880c03d042c90429824031504060915100880061801212004140010500020c0020a),
  (0x70d14654668a53192828283808080808080ff, 0x5920271400a3501001032004140010500020c0020a),
  (0x70d14654668a92992828283808080808080ff, 0x1488200103200414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25060000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x70d14654668b11992828283808080808080ff, 0x11882428486500188034240071800186184488c22240c81818206001448042880886000a9100144860819e3040e6820632023820c14006228584000c3004284088600202c0368216882001032004140010500020c0020a),
  (0x70d14654668b14932828283808080808080ff, 0x8014410388200510812402011959820acd002d1041688085130228d800188480061801122004140010500020c0020a),
  (0x70d14654668c548e2828283808080808080ff, 0xc501000a240140c004140010500020c0020a),
  (0x70d14654668c550d2828283808080808080ff, 0x28904000618012120020a0020a00020c0020a),
  (0x70d14654668c948d2828283808080808080ff, 0x801454822218b80002c9002e0548282d202269009060819a4404a104902e822801848209200c1900c922904443170001921002c9002e0400a22a4141690113480483040cd220250824b841808209203292798402882451c0c084064102a080306400a2206412200340110900205202032100288409201008c8e4100c54100061801212004140010500020c0020a),
  (0x70d146546709519c2828283808080808080ff, 0x630200414000418008280020a),
  (0x70d14654670992992828283808080808080ff, 0x8014528424e084172420082124015241820600548880144204900804652e08397001c90205a202018c080c61001032004140010500020c0020a),
  (0x70d14654670a52962828283808080808080ff, 0x400a220541100288409201008ca9d0062018004491cc04028d04146c00014440180c004140010500020c0020a),
  (0x70d14654670b12932828283808080808080ff, 0x10028820710400a210248040232a7400b441028981146c000061801122004140010500020c0020a),
  (0x70d14654670c528e2828283808080808080ff, 0x314040350401a80800a240140c004140010500020c0020a),
  (0x70d14654670c530d2828283808080808080ff, 0x62d012cd4000306400a228940673010398040b240418a825100880061801212004140010500020c0020a),
  (0x70d14654670c928d2828283808080808080ff, 0xc40280089206081801702ab50015ac0062a08ac410d60206b10000061801212004140010500020c0020a),
  (0x70d14654670d118d2828283808080808080ff, 0x100289508603151001126620300403243040c06418001449001a188060c4018102a081906000a22005921ccc05ae4020484840068012120042840214479840900288409201008c79a00fcc005ee002fb00159a800c5410006180121200414000418008280020a),
  (0x70d14654962b13162828283808080808080ff, 0x20188114840030c0202c02018804099d80805320802e8201760148022182820c1440014440180c004140010500020c0020a),
  (0x70d14654964b12962828283808080808080ff, 0x11246a02112c4040444c0814c420310102c5a8044d420274a203a00c1d0022a40b0291060a0a4542a80205440c14088150401c30058a202cc10a006406218011a2081210100c9a8084c0038258a00108e0a04504b0601400c92c110204844204c0121c12c0a09005204c306a02100c430084704204c24014b000e0a045004c302583002c5109628006e100070c08151050522182816001c1408a010298209c250aa002c5100b144840622581092c02496202d40425001888151030502205410370801a81850032102420201901741008162011210101600449002242040321428480061910072c2428141488108e0a04505220c50a808a006496208a00316001c350108048704b02802e821200a40816204c3001016212118a44184b0212588081a81850522209c26211801b03142a80205440070c300161a8084a003102058820531a80844b10101113020531080c4040b16a011350809d2880e80307400894883050522a1540102a2003861000e0a40b002c5100c4301029850228102a20130c1080c44b0212580492c4052d00c96c0414148ba014001b02848466a0213a004510072a15016a1011200a494218c4230018860108e0a0450a003152e020a0a44a4418fc040020588080b00b304280190201930906148160582a02911201a860306184b101011130a0a4542a80d422050a30350181a8060205440070c0036040b144059821400c80c430a00c480070010160100c802248011210089212c0a00ba084204c240148090e0081620310c018148130c00405800186008908100c80224801121020190a14240230c18281081210801454b820182820c1440014440180c004140010500020c0020a),
  (0x70d14654968a92962828283808080808080ff, 0x291040014440180c00414000418008280020a),
  (0x70d14654968b11962828283808080808080ff, 0x101600361001b0200d84000c30080b008848044302811400428402144400687d80046082410092102487c820164820b2500182820c1440014440180c00414000418008280020a),
  (0x70d14654968b13132828283808080808080ff, 0x14c0180b24248029019110084a4082621b1842d94028720850032388c01400c88151041184208c108121040920a600c48029019110084a4082621b1842d94028720850032388c01400c88151041184208c10812104092010092388c0500188821488409848029019110084a5088a080070100288815107118002129500189200a5088a080070102a200c88841184208c108121040921439042e10c50e410a00640ba200583163014017600a045000d81032060028648409848029102a2003604800d00640c0050c82012426388280190c0e20e2300a240c28019240148607107118005d80422222800c440a8800d81102a8211141000e0005110050c819030400a20804908124040908a6440a1c82520888a00640ba20531842d9403008c940062c6404240148e36018c05005d80281140036040c81800a19019c20190300425203206032060180e040a88058a20050ca001c10888806509522088174056b801208c2081211001a171821b9c00810949408a006444a083252e8029704050a1200d8100288815018088605320202c90817600a045006038006c08190300826205406022180080b00143203206010949200a40204c5320802e820e2a0071102182820c1440006180112200414000418008280020a),
  (0x70d14654970992962828283808080808080ff, 0x1e82060a083051003181018c20014440180c004140010500020c0020a),
  (0x70d14664362b131a2828283808080808080ff, 0x4031019120a02440234852028000c30080b001424040310081336e003f3001dd80094540a4f011a78000028969d0014c82148022004140010500020c0020a),
  (0x70d14664362b15162828283808080808080ff, 0xa641028981520088014440180c004140010500020c0020a),
  (0x70d14664364a531c2828283808080808080ff, 0x2a110100c801818020290101480409861a08004140010500020c0020a),
  (0x70d14664364a929c2828283808080808080ff, 0x40610203042009800c0c0014480381800a22200511848484091821888080c240038020308400a280070040610801440123200e0600288811098800d05a30404060948910101821834440038080145000e0200510048c80381800a225a3042912214019000b244224802019001444400a2080c1040610203043068804426011110088a03060cc6208684140c206400b24040326001c0c242461a0206a06631010102c540062020a901114004484022485b20400144803060a4418f9040fd8007e6003fa001080c20406084013001c0c0091900288a001c03068810c44080260203095a80460039630183b4083f0481db200a514434a821a54088e2827c800c100c8306185002c186880188480123200919020190b4604e320200e0600288860c1800512080c204060840130005120814621124000a2420098080c2200341440a43060c0222801111396083e3040ed020d20580102c54006201121008921001a01028c080c202a830b46058c05002228002c90100c800a22c0038684060102c40181800289500188088a0022420112469504020518080641085821124043111000e0080c2100288050c400a2200e0618484b4a82094510d2a04471413e400608064040320048c80381800a22719080c183190264101848d42256a10128a21a54088e282631043b40065a30204426011110088a03060cc6028684140c206408064c0038184848c34040d40c040b1500188082a4044500112100892000a240183000d0c7c8207ec003f3001fd000a51410a024408064db020e9c10586444a00c81830c007c83180a0612125002c4202904091801c0c0621214048800e3040aa000289080260030300123210c44040610801440214cc602802a433c6021c0032d084852a48015640501221004c0406104311020098080c21002880381800512009190060c0100c80806430d1000288843110844901004c40038020308400a2a1430630180c344140062002890070300246400a2200c18020190044840224801121011110044858c044f9040fd8007e6003fa0010018658e803c700061a0800414000418008280020a),
  (0x70d14664364b119c2828283808080808080ff, 0x22130142485012202c24008510080b14006252028010160042840806406a0c56800800e30a4018001860060624b01000a222d081037020c34115a004002896940434b0015a100004140010500020c0020a),
  (0x70d14664364b129a2828283808080808080ff, 0x1f1081ec8407c8207e6003fa0010020a000418010500020a),
  (0x70d14664364b13192828283808080808080ff, 0x342400a2205412299041480300103200414000418008280020a),
  (0x70d14664364b14962828283808080808080ff, 0x350934901051b008406201113000a2401b082054129006148110a4048610197080c3b40800624803128008148100c9f20815310801884881504a40901004c040a33f400250122205411404894812020098080c10406114c024924c0492a024944349011080c4d2408144c11009880444c102460241300c491000e00312129024000a24200980814614048800619a4880022260189200361008064001863684081a8182048c5206000144948120a4088031090188494812001b0804032000c3040130800d05300924930124a8092510d2404420313490205130440262018921481202009880070200340205185012200186018848088982048c00289024130040a41018420051144c08014440180c00414000418008280020a),
  (0x70d14664364c560e2828283808080808080ff, 0x28d040b82055c020ae08051008800a240140c00414000418008280020a),
  (0x70d14664368a919c2828283808080808080ff, 0x650400414000418008280020a),
  (0x70d14664368a929a2828283808080808080ff, 0xaa080020a0020a00020c0020a),
  (0x70d14664368a93192828283808080808080ff, 0x401300640c05412211210082a5088a00222840038000a2420098080c210028b6c803be001db800822182d304169a00f4c006b81014c8200103200414000418008280020a),
  (0x70d14664368a94962828283808080808080ff, 0x20098080c27c8207ec003fa001b5500146c00a024401b08f54002590412ca005130203282019440014440180c00414000418008280020a),
  (0x70d14664368b119a2828283808080808080ff, 0xa18005091001a00051200e0610028820305d3002a4510500188014443070800a120c1432a404408860b4c10fb4007e21020030ca90814b20200ce112c820a9011249110a024430708022260c1c08028480030ca9081522088a16052c808005110221200428802142fc800fcc00758081ac80000414000418008280020a),
  (0x70d14664368b15132828283808080808080ff, 0x144408006180112200414000418008280020a),
  (0x70d14664368c550e2828283808080808080ff, 0x299041440220650403288000a240140c004140010500020c0020a),
  (0x70d14664368c948e2828283808080808080ff, 0x80c2010192510600dc04d440442032284064a00c8e1018708243ac081141448206252288002e0421490108461404880144410184189440c4c2000618200980321952282351011080c8a10192803238406003348aa060032090080c800a222a0a1030133d4021c20902a0a2550500a82886a21206026159408626100030c1004c040610801440406400e18040610a828801702a45047080c0a1604202920649168224228289040c4e10116a208351010804c449260035090190480d830101492082490098840a8206491032c201b060a00c8944186a204228289040c4a44110301321019196440492a000951003860312881898414048820710040640018608026124981a0890c005845051291045a80c0280916a2081401902108c51109611112081896aa00492a0035090190480d830012a20070c002e0403348032192493001b060804c400e12005c086251040a88c0058280320a024528830d440845051004a89d6041ef000d22820aca040aa1282062420322910440c04c189840101900061820098080c21002880144402542fb000809508080c80886004424040610a828801702a45047080c0a1604202920649168224228289040c4e10116a208351010804c449260035090190480d830101492082490098840a8206491032c201b060a00c8944186a204228289040c4a44110301321019196440492a0009510038603128818984140489001a01038802032000c3040131f6001492606822430016114144a44116a0300a0245a8820500640842314442584444820625aa80124a800d424064120360c004a8801c3000b8100cd200c864924c006c18201310038480170218944102a2300160a00c8280914a20c35102114144012a2758107bc00348a082b28102a84a08189080c8a4411030133ec00231308400680101900061820098080c21002880144408848010292cd04000a240140c00414000418008280020a),
  (0x70d14664368c950d2828283808080808080ff, 0x80260104c4800d0020320221830c8803130203212002c9040919a8090064066190429144061a200051100cd081109002444010a9400380104c404064800700074c35c0814c920599012cc10b5018092142492823cc00d66404e98107d800acd020110900244440068186808626042048c200510c522104920200980203202218004889a8090500641840c8626043120ca00614203201904801832109442092400c8480406404424009111001a0400a21004c040a3062c1000512019a1022120048880215280070020988080c9000e000e986b810299240b3202598216a0301242849250479801acc809d3020fb00159a0402212004888800d030d010c4c0862910316081024620924000a24200980814604061020304b341030d04140488006180121200414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 34960000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x70d146643709919c2828283808080808080ff, 0x20308400a2080c1080261d242050b0249282002889900a542124d480414048803030080700028950018b100c006308010a1040610c3404925040038c402320a16042048c20051050b21240a4a00c8a90425481080144401c0cd48201404880c4909205206c12548212a408400a2200e066a410040918a005828091018922001c0400a2040381002884311061a10f6800ab5042a4205880c000289040611001a002142020265a60835a80061a08d48086a60000c60406304004140010500020c0020a),
  (0x70d146643709929a2828283808080808080ff, 0x7c4207e4103fa001f9800fd80055a821ad400f54001404880c604063080020a0020a00020c0020a),
  (0x70d14664370a53162828283808080808080ff, 0x4688501220018618286398021880600202901014804099f6001e6020144c08014440180c0020a0020a00020c0020a),
  (0x70d14664370a92962828283808080808080ff, 0x20308101821004c0089080888988050c40486200c04013060a122894408123108908101842005150a08be4012022488007010028860d118806001121011110100e040a8220051211212800c4022420222262014310061f200938b040310c16c81002242022226201431012188030081461828484091884484080c2040609488300c430c4060210310815040807020051081231444258c044c403001111008888022428007010028860d1188060040380111100888802242205411002890890940062060320089080888988050c40187c8024e2c100c4305b20408026081504400a21004c0406082030851304002897c82076c013f2009a15017d8007f4003f300128d801404880361094504f5400144c08014440180c0020a0020a00020c0020a),
  (0x70d14664370b11962828283808080808080ff, 0x1481105108c3041920131310180120c48007000851040918a4088080c210028b58081ac00828d800320c000a24a401828091006c2124a092c810d6400144c08014440180c0020a000418010500020a),
  (0x70d14664370b13132828283808080808080ff, 0x14440800618011220020a000418010500020a),
  (0x70d14664370c530e2828283808080808080ff, 0x101880948400a2205c0603014aa8209880500203100813398081cc02051a0851008800a240140c004140010500020c0020a),
  (0x70d14664370c928e2828283808080808080ff, 0x406102030420098280910101902030928830500646200c208188a2092062910288ca51060a00c8c40184505120818942a20062120c4c20042985012240068031091001a010182080c20121301886020098c406020034228289040c4c4018204331444240dc04189440c584062e0001c30c4060200340429202108c00b8163110081540500a4400681a884944424214901084600584b9c0836aa0005119031110042980484c0621808026020308400a2200510288cb1808942a20280910c5412510600214cc404862014310061d61016b8808288c81b8400dc0418b080c5c0002e040a2320622250a8800d21808070024260802608014410182080c20310c0080c9fa001005117d8004188c008070005110101900448402248001867aa00000a240140c0020a000418010500020a),
  (0x70d14664370c930d2828283808080808080ff, 0x11a20310c0188c00170400c19010190100e000a220340601058b100c02009808146084a20188a000a220621808026166a00b340818b04001449001a0400a20028908026020304101840442c009160188a001702062120261486241861a02034240060c8014440680c59a0801a0900d01800b24005110201c3100a00204c30d041404880061801212004140010500020c0020a),
  (0x70d14664370d118e2828283808080808080ff, 0x10a20c48600164831218189840c540862a0831700c4028008508014445012204038620180090c12c820d60206b200000a240140c0020a0020a00020c0020a),
  (0x70d14664564a531a2828283808080808080ff, 0x22a1025110150880143004032010148080a40204cd3a00edc0075e003e7001fa0400354101aa040051205e0202a030a141050a02000830020a0008280020a),
  (0x70d14664564a919c2828283808080808080ff, 0x650400414000418008280020a),
  (0x70d14664564a929a2828283808080808080ff, 0x35010a141050a0200414000418008280020a),
  (0x70d14664564a93192828283808080808080ff, 0xe34000a82405406142820a140401032000830020a0008280020a),
  (0x70d14664564a94962828283808080808080ff, 0x142808014440180c0020a0020a00020c0020a),
  (0x70d14664564b119a2828283808080808080ff, 0x2d410a141050a02000830020a0008280020a),
  (0x70d14664564b15132828283808080808080ff, 0x513022850414280800618011220020a0020a00020c0020a),
  (0x70d14664564c550e2828283808080808080ff, 0x51a08552082a9401440222850414280800a240140c000830020a0008280020a),
  (0x70d14664568a919a2828283808080808080ff, 0x19410a141050a0200414000418008280020a),
  (0x70d146645709919a2828283808080808080ff, 0xc8052a10920360914883188050285100c086002848080700028950018b100c006308010a15a60875e0032d82096c0229103148891cb02004a2801892002848102882845008026020510400a296c10036090a14403021800a120201c15a82188050010a10101335a801ad800285041428080c604063040020a0020a00020c0020a),
  (0x70d14664570a91962828283808080808080ff, 0x142808014440180c0020a0020a00020c0020a),
  (0x70d14664570a93132828283808080808080ff, 0x51302285041428080061801122004140010500020c0020a),
  (0x70d14664570c918e2828283808080808080ff, 0x28c3000c424820626203001886050a2040068040a20c0464115841084600c9600449802452820620c086020319040a42845051860060430508a00621800c9480384910a48072810091480d6107089006212005c084211830212080c6142281001a10488c189840310c00061820098f8440040a2080145461201810c14228020510400a220051040a0840130ce41003092031090100e146104c402810028820505040c420051040a0840130ce402c6c200394081b08801702d440402216062610313025002c3390081c8240e502062120310c35101008858189840c4c09400b0ce402072090394081884804064040380201c0080c80030c030915184128c2040484cc402800851004285ce4002850414280800a240140c0020a0020a00020c0020a),
  (0x70d14664662b15132828283808080808080ff, 0x16c8005130228d805200880061801122000830020a0008280020a),
  (0x70d14664664a53192828283808080808080ff, 0x4052040320101480409801032004140010500020c0020a),
  (0x70d14664664a92992828283808080808080ff, 0x804610028be4103f6001fd000fcc006c7401e3800ad4100354116882001032000830020a0008280020a),
  (0x70d14664664b11992828283808080808080ff, 0xd0900288a31049c102205a822d10414803001032004140010500020c0020a),
  (0x70d14664664b14932828283808080808080ff, 0x100288207102009820051040232b30400b5045a2082d10114c4205130228d800188480061801122000830020a0008280020a),
  (0x70d14664664c548e2828283808080808080ff, 0x20051080a48182480c122081c40c42200061820098200510402338c0814402218a080c501000a240140c000830020a0008280020a),
  (0x70d14664664c550d2828283808080808080ff, 0x3f1003ba800dd20033148166a01c4030d0418682061648080c124052120c483002e0400512182061868080306400a228c40618682298240b2410060915100880061801212000830020a0008280020a),
  (0x70d14664668a91992828283808080808080ff, 0xca080103200414000418008280020a),
  (0x70d14664668a94932828283808080808080ff, 0x100288207102009820051040233f0103f8801fe000de6007f400359820acd002d1040a260451b000328201944000618011220020a0020a00020c0020a),
  (0x70d146646709519a2828283808080808080ff, 0x630200414000418008280020a),
  (0x70d14664670991992828283808080808080ff, 0x548800a24b4408e4810018c080c60801032004140010500020c0020a),
  (0x70d14664670a51962828283808080808080ff, 0x100288815042009820051040233d9001cc04018e04146820a36003040c03282019408014440180c00414000418008280020a),
  (0x70d14664670a53132828283808080808080ff, 0x11508028640051259204730040a2611880600202901014804099cc04028981146c000061801122004140010500020c0020a),
  (0x70d14664670a92932828283808080808080ff, 0x20051040e2040130400a2080467c8207ec003fa001b9c00d4e803d5000b441028981146c00006180112200414000418008280020a),
  (0x70d14664670b11932828283808080808080ff, 0x400a2081c4080260801441008c5a208144c08a3601ac040d60086b2000006180112200414000418008280020a),
  (0x70d14664670c518e2828283808080808080ff, 0x20051080a480c2441038818844000c3040130400a208046730103980414402218a080c501000a240140c00414000418008280020a),
  (0x70d14664670c918d2828283808080808080ff, 0x8014404064010a2620303101200c42400b82084248608183048800289080260801441008ce7020186820006180121200414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20180000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x70d14664964a92962828283808080808080ff, 0x7c8203e4101f208000d8100144964500302880598202e80b180a0401a4280192c8841400b02009800289081230e14048448448029041613180a084484591010301c017410500321810902058ba014030288800707c8202c74036b80104c3001114000619000e0209c2026180e15002009800289081230e1404105841004c0014481a81830684082c21c28081886030212b5c0082058ae450070a02a15400802628541142a02c00380c08484c5198c0605914040038128a20a0058062180c08484091808162c0038211210082a400512082c2400383e410173801a5882080262850914006228b82080260082a44138480070104e10e15018c060c42506001c164420a0058082c20014484091830290800707c8200604240c07018382251410e150030212a150150018a0119040a8800e18006c08827098c4045002c02058b181818c060c00382c8a02001c0800d000289211213ec0029005204c3001114008888500321814403d410166080030c040321c28096402542a08c00380c08494019094580082c2402323a00440986000e18019c100360441384c6060251049081898c0605914002cc10a0064302888007008026000618080640112400144808888022422005152e080014440180c0020a0020a00020c0020a),
  (0x70d14664964b11962828283808080808080ff, 0x101601b84001b02490c124941008898a404818141102a09009894a042048264360c16c8214a0c006a30249412490304128c03189104e10166080444c520245001880360409860011260284881209801c3018141102a08409180a124e80604920c3490214a04406e10081230604244128c06c180284888251801b02082c21c28081660830212181410812301b8402048c18109104a301b0600a12206e0403503081510040580028903708060e2004252209464920c0038603028210246028490090e0a405020544001448080b002142010a2081230815042048c00289010948815042048c00289290140084a490052082c20416080361000512102462901408151004058010a1008510042880214205092010949200a410584082c1006c2000a242048c05092102a20080b00487052028008508100c82048c06e1003509168420302120018608123020b0892502209c46900c06052040a8800d84000c3249031a48101024600144a94209d00225a009104a3003604105843850102cc10604242048c0028952e0816c821d0022250c252808924a09a4030d2408528090142480b10c06c18104e20036102048c002892d0840604243029000186102a2148030100921004c040248a0064da102102460812308150525c085a009035032940889251020946006c0820b0870a02181090c0a084091840a880202c4970208251801c30181410812314812004870480296001c0130c0a40502054401016004284021440598202849124a0401b08c42120370201b84001c301024624940be104070a80e9042fc8206941094a0245a1080c0848605200030ca50820802602012450032e80112902206051143284d24102d9203a0141d0022a5042528411685000660c0509103503124a204128c00d81692200a006430288520482d004b4902092504082c21c2808166083021210246249408042840b920c005842031003860804c400d810822c0120980a1220509200893140191000e0010a22003401ea0892484492822d00494812092484033824920c3490200b92000e1820131140191800b084062024130142440a12401126290242001c0800d020946006c092490806704924186920401724001c304026228032300161080c400d810822c0120980a1220509200893148121000e040068102a23490400847004c30290142001c0800d004032008930142440904c00d81102a2210189a4810022262013100428802142280190c0a2020b0870a02059820c084840918005125200c020190a006404058180c61c28429420892412d244069204003610925025224224014948110a40900212900850804288a405010246001449684203021200186100288014440180c004140010500020c0020a),
  (0x70d14664964b13132828283808080808080ff, 0xa5c02524410014454902405430002888150480071852028290060100c8005122801948e0364f01250032181440c0a408151041184208c1102a824701b2b805800704be0064701b2780991c06cae0161018850032208c20050ca001c0800d01814424014944118005125124210028a5f0032380d93c04c8e035800e406708c4222144448e1421a4820182861400c8e1411800704802929902000a252380d95c02b001c80ce1188444288891c2843490403050c280191c2823000e0900525320400144a934412f80105d1002cc081508800a2204032010949480a03021800d84024188084a4a405001026524088046900914205424290140080b00204c02129290140100c801b020051102a0314c808b4210532080c08480061801122004140010500020c0020a),
  (0x70d14664968a91962828283808080808080ff, 0x19410014440180c00414000418008280020a),
  (0x70d14664968a93132828283808080808080ff, 0xa0e508888a00311c2820e14400bb00020a90c1c2003c6148a2005d1002098801444302881810c240308823042048c1024610028840918100924a2090190300a0e401b02385081400ca800c470a08059a001054860a1894412059210c0861200a40640c04131011140088882048ca0031104610a0064105844806124014860510302901024610028b5d001e8a004a20901903003604044440051102a030110c010584208c1100288801442048c208c110028820b0800718082c240038080144050724006810460880144400a21024610460880144105840038c100288401300d252182860190312882407d04059211c6c006ca080bb0000d810141c80360470a1028019500188e14100b340020a90c1431288240b242032060c086004690023480413102a030046900a80c04424022181200a404450010266b81014c820a640405d040c0848006180112200414000418008280020a),
  (0x70d14664970991962828283808080808080ff, 0x100288201240a4620662801c490048a4005125220624014b100a00807004038182863f4003d8040040380c0863100c001b080318400850bb00400712428019041611200a4a00c802c240c0a200c4900807018148400380100e0a00c802c2400144820b080624848029290230036050508cac01176008060510302900452910028ad3043fa001b6c008229481ea0988050010a1010133b01003021203181018c10014440180c004140010500020c0020a),
  (0x70d14664a64b12932828283808080808080ff, 0x2d104000618011220020a0020a00020c0020a),
  (0x70d14664a68a92932828283808080808080ff, 0x25104000618011220020a0020a00020c0020a),
  (0x70d14664a68b11932828283808080808080ff, 0x5a20850c08a862052c808d60206b2000006180112200414000418008280020a),
  (0x70d14664a70951962828283808080808080ff, 0x18c08014440180c0020a0020a00020c0020a),
  (0x70d14664a70992932828283808080808080ff, 0x18c2000618011220020a0020a00020c0020a),
  (0x70d14a54368b12992828283808080808080ff, 0x60a0801032004140010500020c0020a),
  (0x70d14a54368c560d2828283808080808080ff, 0xc14100061801212004140010500020c0020a),
  (0x70d14a54370d128d2828283808080808080ff, 0xc14100061801212004140010500020c0020a),
  (0x70d14a54564b12992828283808080808080ff, 0xa924f40102588200c43000b2474a80000c322f40197800cb80101e820c2a08e8404f40407a10029004801032004140010500020c0020a),
  (0x70d14a54564c560d2828283808080808080ff, 0xf4010520113001600244c200d1080648182880c12420446044248c0160a04504006800816126024e841008849281142284843130218b807a00829008948024c005824c808158180183200c19022131d08080324804426452809d082003248502280c4c0862e01e8020200d152011290049800b04990124c049d08080244c02031331481261040fe00cb01110068a91018a24180658201c0c86260431700c005801c88bd004148024cb80124c809260240ac0c742020028880e445e8020a401265c009264049301205606032c81d080800a22820515304800f4100170400b8108124020505e8080f420003048800618012120020a000418010500020a),
  (0x70d14a54568a92992828283808080808080ff, 0x148820010320020a000418010500020a),
  (0x70d14a54568b11992828283808080808080ff, 0x1f3001eb800b8d403c68011da00cec00036820c2a0801032004140010500020c0020a),
  (0x70d14a54568b14932828283808080808080ff, 0x30a820188480061801122004140010500020c0020a),
  (0x70d14a54568c550d2828283808080808080ff, 0x2890400061801212004140010500020c0020a),
  (0x70d14a545709519c2828283808080808080ff, 0x6302004140010500020c0020a),
  (0x70d14a54570992992828283808080808080ff, 0xf8840840a0be8103fc001fa800ba5040c2a09e8080f4200018c080c61001032004140010500020c0020a),
  (0x70d14a54570a52962828283808080808080ff, 0x400382001c002248011213a1042001c1000e0011240089080ce040ea02742080300c800618400a400289040a204090810282f40407a1000014440180c004140010500020c0020a),
  (0x70d14a54570b12932828283808080808080ff, 0xc2a08e8410f40407a10000061801122004140010500020c0020a),
  (0x70d14a54570c528e2828283808080808080ff, 0x288308400a406518187012883080214c200d110029225111008c80550c7a00101c4245630220446100290100e18805040068500310042985032200e180201c12442431504500620c5c00138a061c048b420402323100a0800d0a006200892004484e94102005201888840909e0084f401044a220180644088c3021801a880c08482108c0814408121020505e808000b82005c0bd080116a000350401a80800a240140c004140010500020c0020a),
  (0x70d14a54570c530d2828283808080808080ff, 0x2031008133100a00170400b8155a800ad600e8410f40407a10000061801212004140010500020c0020a),
  (0x70d14a54570c928d2828283808080808080ff, 0x7b00000061801212004140010500020c0020a),
  (0x70d14a54570d118d2828283808080808080ff, 0x1832064181002900144450b04fd0009a9411d4a00e841002424102233100a1048a00845108064822124800d0040380060c8801480e64407b2003dc001b405e8020011260c4c09d088050b02742080028880428804848010a103682002e080170210248036820803440170400b810812402050410288f40407a10000061801212004140010500020c0020a),
  (0x70d14a54670c528d2828283808080808080ff, 0x803440170282051080648608181038210248040e100449002242c40285a00908034460424284123a1011d0821e80200112400890b100a152a04ab5000314881703050b04742023a104002e0400512182060c5410409201008c07d007a0203d08005080c0350401a8080061801212004140010500020c0020a),
  (0x70d14a64364b12992828283808080808080ff, 0x342400a2205492000c31b2a01d901028a887cc00776003d9020eca0069c0434f0005150403d04290062900480103200414000418008280020a),
  (0x70d14a64364c560d2828283808080808080ff, 0x221333c08322818e40183304c16682007830044260060c9ba2020324803d1010223001649a2030d1408321243909000244c518090c4c084091948084ae04002213001445480a0400680c522144120314881094408424ab8100a20900814628c04ab81003130218a44081232011904088c51048200340014441028ca405052021020308101826e880e100cb9006060c0c306122415429004800b24039110c483146024030520560602b121440a000a2201924001448040b0d8504ae02002213245031c80302e0a00c5060064900c1600102c001448048980884c03d0148e823908400884c00511361410080c4316086e28002213201190400a4012261012c29014007830044260060c9ea022f5401fa8008c4c0a08185008c8a4012002c9001444404b001226081231001a03148851048012908014440ac0c056060060c9001a00244cae04028824020518316086424228c82100988a00c851809570200626043148818b04081232011904088c51048200340014441028ca40505202102030810182d140428c823080a40ac4819b0452009001648072220442600c14815818a20500051100c922b80800884c03d01009130080c4005125100c01e820b82085c120ae080030488006180121200414000418008280020a),
  (0x70d14a64368a92992828283808080808080ff, 0x154100103200414000418008280020a),
  (0x70d14a64368b14932828283808080808080ff, 0x144410006180112200414000418008280020a),
  (0x70d14a64368c550d2828283808080808080ff, 0x10184080c108026156823ee00155a08be9004f6802fa401bf000ba9043d480000512080c20406084013001702065010014481848460c24189067e8007500a1d6040a441214049018484024500122202212020308101821004c005c08194040051201222022120080c4b341006504032880006180121200414000418008280020a),
  (0x70d14a643709519c2828283808080808080ff, 0x63020020a000418010500020a),
  (0x70d14a64370992992828283808080808080ff, 0x10029000a2420098080c17d0207f8003f6001fa800fb1003570005150428092018c080c610010320020a0020a00020c0020a),
  (0x70d14a64370a52962828283808080808080ff, 0x2005200144820308101821004c14049040131000e0183443212416cc01f4401fb000821190050c5880c0c4048080a4820518400a4022a240038080148306881b18102119164c10a620230a06400381485202009880070288a2000a25a8088a003208123310120400a40814600144840131880c0080c204060968c21531201830925104aa02c1c8410d400c001448c281850122591062d98016c40830704642226a20439008851304280920300cb6c402400a4002890406102030420098db100940490100e008070031096f80075c080a6208c4030288a2310181000e0002890406102030420098df000eb8101510300c062531046201800c4240405201121008920e2a086140c28d80006c2003244028621b1812d8c0000a2408464062980c1c40a360003164a4212144c08c381001c30c4060021190050c420292080c10c1a2000a240214ca00326d88042030810182280926f8005485200c032011240201c040130a2288531046201835c0800316400e1800a18b10181000e018344288a20c281800512010a601151040130a429006031298823100c004052011216b8100a024871504101490406088014806212001865a6080014440180c00414000418008280020a),
  (0x70d14a64370b12932828283808080808080ff, 0x144410006180112200414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 35940000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def b14 : List (Nat × Nat) := [
  (0x70d14a64370c528e2828283808080808080ff, 0x482a16a2081440a514142aa0a0321090180a40e85018a090c48300164801704001860cc86166821c84205980c14049040130800d0f480224150802e0506a80944500822c013098614244006872011350091a880864212288a40c301861c041014910029004299d448018984550282081441049210a48080a4802e05040a220052008531001a1c8044e420228884bdc003fc001b4c046b81035d0006180c1004c000c3004299880a0200526203000061820098080c20406081806554104080c2040608401301018418b08005c08405242108c00e12041248a1219400c420446550300a828928830500646200c2a82803130828092040608180640030c1004c62030040131a8018c40486200c2a8281540c0a42120300caa80883130882051041248a0144214901004c186030c38082029200186040608801480214cc402801a8800449020098010a66203000d440400a480070200340405246180c6a24175120062611540a08205104124842920800d01014908524190888800d0010a63e500566404b3402189090c4c0802e040984c30c060300c8401300030cc742010223004299880c000186080261001a010184080c1008920080c4e94100350401a80800a240140c00414000418008280020a),
  (0x70d14a64370c530d2828283808080808080ff, 0x2031040a3000a24101844006820034020304400a4c4028140490080c40204cf9040fe8005e6803f6001f54007a9000006180121200414000418008280020a),
  (0x70d14a64370c928d2828283808080808080ff, 0x6822208111850122081464a228041160200988154401a510090980c45000b820802602051850122018295b208146091440a006218005c10188a05012208146510211001a1a08882858220034042510800d0081461404888111944084080c2040609a8a0800512aa082730010100e144024c40286201400164850124a2012010190100e0022420112400288946411cc040e6010731000006180121200414000418008280020a),
  (0x70d14a64370d118d2828283808080808080ff, 0x5a904884a2042510120c28007008026020304400a48b12124c909266040a524050996b0022a420552042306065210c28904801d3000c197f0005ea803f600110944084a2024185000e01004c0406088014861d108b12124c909266040a524050996b0022a420460c0ca421851209003a6001832fb000884a2042510120c28007008026020304400a430e884589092648493302052920284cb5801152102306065210c28904801d3000c19084a2042510120c28007008026020304400a430e88458909264840a524050996b0022a420460c0ca421851209003a600183210944084a2024185000e01004c0406088014861d108b12124c90814a480a132d6004548408c181948430a24120074c003065f60017b100accc00ac6085624400e9824911124a0801832280920320c040918804c402131048310016482009800592084a202418420098081467f000710181000e01024620131208190042620059208026020519880c0090624003802030810182fb0009c341019060501223060600288862a200224c00289002c90a024800a2204038620182d904031304189810c5c006260400a22010a20085080428404848d60206b20000061801212004140010500020c0020a),
  (0x70d14a64670951992828283808080808080ff, 0xc604010320020a0020a00020c0020a),
  (0x70d14a64670a52932828283808080808080ff, 0x10461001444400a4202580050c800a242029210149620180207040224880070001448100e1000e0020290089080429820292284425a608403610410a228406002888801483040c010a60115080286400512182060101480448420292080460201c0080a5000e002029008532001c004052011210089231e083f048000a190014484052420292c4030040e0804491000e0002890201c2001c00405201121008530405245088400d84104288a101800a22200520c1030042980454200a19001448608180405201121080a482011973801d70200188480061801122000830020a0008280020a),
  (0x70d14a64968a92932828283808080808080ff, 0x2a820006180112200414000418008280020a),
  (0x70d14a64970951962828283808080808080ff, 0x18c08014440180c0020a0020a00020c0020a),
  (0x70d14a64970992932828283808080808080ff, 0x18c2000618011220020a0020a00020c0020a),
  (0x70d14a8ca68a928d2828283808080808080ff, 0x25104000618012120020a0020a00020c0020a),
  (0x70d14a8ca709928d2828283808080808080ff, 0xee000170200b06241140a084894418a003248018a890194482491510361040060a400b24c4030620140c024800a220403800890aa860b54305aa182d5441657400800d0100510412402090808070915100201c08014922a20204464801880164988060300922003408014800a22040385e0483f02000ba080403848a880100e0400a491510102232400c400b24c4030180491001a0400a4005110201c2f02400ba084ba8048a880811192006200592620181001a0400a4005110201c0e0a40705049150401d062a860b54305aa182d544165740122a804006808028820920104844aa82488a09001a010490082420412104014410192c4030180490a0848080704006804124244504800d008248041212400c410192c4030180491001a010490040385e0483f02000fc08105444801884151010192c4030180491001a010490040385e0483f02000ba0890031620180c0248800d0082480201c2f0241f810005c0c0201c0a08481048406606033120174100b818bc090760080a1818104841005101d062896094480c91501001449b08209045000b8200c14b100a00224202026760203b08006012203181018c1000618012120020a0020a00020c0020a),
  (0x70d15254368a92992828283808080808080ff, 0x1488200103200414000418008280020a),
  (0x70d15254368c550d2828283808080808080ff, 0xc1410006180121200414000418008280020a),
  (0x70d152543709519c2828283808080808080ff, 0x3050400414000418008280020a),
  (0x70d15254370992992828283808080808080ff, 0x18282018c080c6100103200414000418008280020a),
  (0x70d15254370a52962828283808080808080ff, 0xc1410014440180c0020a000418010500020a),
  (0x70d15254370b12932828283808080808080ff, 0xc141000618011220020a0020a00020c0020a),
  (0x70d15254370c528e2828283808080808080ff, 0xc141000a240140c0020a0020a00020c0020a),
  (0x70d15254370c530d2828283808080808080ff, 0xc141000618012120020a0020a00020c0020a),
  (0x70d15254370c928d2828283808080808080ff, 0xc141000618012120020a0020a00020c0020a),
  (0x70d15254370d118d2828283808080808080ff, 0xc1410006180121200414000418008280020a),
  (0x70d15254670951992828283808080808080ff, 0xc6040103200414000418008280020a),
  (0x70d15254670a52932828283808080808080ff, 0x51380081c1620182810c00214c010a6620300805445080c00511400382001c0040520112100892060818513800442c02119000e3010382c4028620182810c0402a25022801014800a240807080070400380080a40214c800700101480448402248e9840d6e006e6103530841820608121040920408a042049011511408883040c022a150218003605000e080070040e200429808070522886201810812404544502220c103008a854086000d81400382001c01038852288620180080a40224201124040e20805455b80128406040e20a101840888204500812402011953a0028d0401884800618011220020a0020a00020c0020a),
  (0x70d15254970951962828283808080808080ff, 0x18c08014440180c00414000418008280020a),
  (0x70d15254970992932828283808080808080ff, 0x18c20006180112200414000418008280020a),
  (0x70d15264a70951932828283808080808080ff, 0x18c08006180112200414000418008280020a),
  (0x70d1622c3709919c2828283808080808080ff, 0xc0c080c604063040020a0020a00020c0020a),
  (0x70d1622c370a53162828283808080808080ff, 0xc0c0b90101c8040e4010720040014440180c00414000418008280020a),
  (0x70d1622c370a92962828283808080808080ff, 0xc0c08014440180c0020a0020a00020c0020a),
  (0x70d1622c370b11962828283808080808080ff, 0xc0c0b90101c8040e4010720040014440180c00414000418008280020a),
  (0x70d1622c370b13132828283808080808080ff, 0xc0c0b90101c8040e4010720040006180112200414000418008280020a),
  (0x70d16234370992992828283808080808080ff, 0x6c601c8080e4020720083900203030218182018c080c6100103200414000418008280020a),
  (0x70d16234370a52962828283808080808080ff, 0x8530044900224880070006c20606101018230a060101488152440a920423200892004484101821004600144a6620806212e404072010390041c8010181810c0c10014440180c00414000418008280020a),
  (0x70d16234370b12932828283808080808080ff, 0x400b00642401016198030007180640c48e03266209338040310903303000a240ea0800d84044288203040c84880070010161980300c81800d8421026148819884440038c018860221440051220058040608401180214c0038c01886022145000e00202c001448801601018210046032120044900224200511298c2299041cc800e404072010390041c8010181810c0c20006180112200414000418008280020a),
  (0x70d16234370c528e2828283808080808080ff, 0xc541060604303040350401a80b90101c8040e401072004000a240140c00414000418008280020a),
  (0x70d16234370c530d2828283808080808080ff, 0xc0c1390101c8040e4010720040006180121200414000418008280020a),
  (0x70d16234370c928d2828283808080808080ff, 0xc0c10006180121200414000418008280020a),
  (0x70d16234370d118d2828283808080808080ff, 0xc0c1390101c8040e401072004000618012120020a0020a00020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22220000 in
private theorem ok14 : ∀ p ∈ b14.map Prod.fst, Impossible p :=
  of_valid b14 (by decide +kernel)

private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst ++ b8.map Prod.fst ++ b9.map Prod.fst ++ b10.map Prod.fst ++ b11.map Prod.fst ++ b12.map Prod.fst ++ b13.map Prod.fst ++ b14.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
  rcases hp with hp | h14
  swap; exact ok14 p h14
  rcases hp with hp | h13
  swap; exact ok13 p h13
  rcases hp with hp | h12
  swap; exact ok12 p h12
  rcases hp with hp | h11
  swap; exact ok11 p h11
  rcases hp with hp | h10
  swap; exact ok10 p h10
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
  let kD := kA - 1
  let kY := 5 - kA
  let kZ := 5 - kA
  (chooseList poolA kA).all fun pA =>
    if !(!(pA.elem 97) && pA.elem 104 && pA.elem 112) then true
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
          (chooseList poolY kY).all fun pY => checkYStep kZ pA pD r0 r1 r2 r3 r4 pY

private def checkKMod (kA n rem : Nat) : Bool :=
  let kD := kA - 1
  let kY := 5 - kA
  let kZ := 5 - kA
  (chooseList poolA kA).all fun pA =>
    if !(!(pA.elem 97) && pA.elem 104 && pA.elem 112) then true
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
private theorem checkK_2_0 : checkKMod 2 8 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_1 : checkKMod 2 8 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_2 : checkKMod 2 8 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_3 : checkKMod 2 8 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_4 : checkKMod 2 8 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_5 : checkKMod 2 8 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_6 : checkKMod 2 8 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_2_7 : checkKMod 2 8 7 = true := by decide +kernel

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
    · refine all_of_mod _ _ 8 (by omega) fun r hr => ?_
      have hk : checkKMod 2 8 r = true := by
        interval_cases r
        · exact checkK_2_0
        · exact checkK_2_1
        · exact checkK_2_2
        · exact checkK_2_3
        · exact checkK_2_4
        · exact checkK_2_5
        · exact checkK_2_6
        · exact checkK_2_7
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
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97) && pA.elem 104 && pA.elem 112) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA - 1) (_hfD : (true) = true)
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
  unfold checkYStep at h3
  dsimp only at h3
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
    (hfilt : (!((filterPool poolA A).elem 97) && (filterPool poolA A).elem 104 && (filterPool poolA A).elem 112) = true)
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA2 h0out hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h104 : ofMask 104 = ({3,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => h0out (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hf3 : (filterPool poolA A).elem 104 = true := (elem_filterPool_A 104 (by decide)).mpr (h104.symm ▸ hbr.1)
  have hf4 : (filterPool poolA A).elem 112 = true := (elem_filterPool_A 112 (by decide)).mpr (h112.symm ▸ hbr.2)
  have hfilt : (!((filterPool poolA A).elem 97) && (filterPool poolA A).elem 104 && (filterPool poolA A).elem 112) = true := by rw [hf0, hf3, hf4]; rfl
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hA2]; exact checkK_2) hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 :=
  R38Unit21Proof.solve_all
