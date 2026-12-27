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
  (0x68c5262c370d191c2828283808080808080ff, 0x3030200414000418008280020a),
  (0x68c52634370d189c2828283808080808080ff, 0x36080a0a08505020350401a880606043030400414000418008280020a),
  (0x68c52634570c989c2828283808080808080ff, 0x183000c0c002888140a406124062120121301b8400406404038037080014440484c5002600606000a2402062c6220018488606043030800414000418008280020a),
  (0x68c52634570d189a2828283808080808080ff, 0x50212180c210024820504400920814108023396801894100350401a880606043030800414000418008280020a),
  (0x68c52634570d19192828283808080808080ff, 0x140848603084009208141100248205042008cc52200c0c086061001032004140010500020c0020a),
  (0x68c52a2c370d189c2828283808080808080ff, 0x30302004140010500020c0020a),
  (0x68c52a34570d18992828283808080808080ff, 0x1f0400b022e02407010438080806a08035100c0c08606100103200414000418008280020a),
  (0x68c52a4c568c989c2828283808080808080ff, 0x6e800f760033b2009d80103a480154040c80c030910060600306001818064124ec800604240030cf028070120380821c04040550402a880c0a0860510004140010500020c0020a),
  (0x68c52a4c570d18962828283808080808080ff, 0xa099c0440400620121210018808070428524a80c12e240973009500901cc100f6009712003d800320625402497024088d20320c06042407304d02210280c81906030098900294a808a191400504ce022020031009090800c40242400818be8102307023028108024a65404800c4400620121800909001c18994414ca808604246018210049040a082051132a0218109000c33c0a01c0480e02087010100d41006a0230282181440014440180c004140010500020c0020a),
  (0x68c5322c370c989c2828283808080808080ff, 0x3030200414000418008280020a),
  (0x68c5322c370d189a2828283808080808080ff, 0x3030200414000418008280020a),
  (0x68c5322c370d19192828283808080808080ff, 0x606040103200414000418008280020a),
  (0x68c53234370d18992828283808080808080ff, 0x3e08016044303021818201a8200d4400103200414000418008280020a),
  (0x68c53234570c98992828283808080808080ff, 0x80c800512010316311031880851a0828d017812001e24060418302060310901602406124030910c0c0860610010320020a0020a00020c0020a),
  (0x68c5324c368c989c2828283808080808080ff, 0x5909007030154040c82405121022120120e04188800e0602a808190480183000c0c180848006180a24205501032030030609612020c44018488144840aa0200c180060601904860212001860221200c2c096140c02280320901448408848010312003112c208301121004904060b60901b0500182820c1408154100aa2000414000418008280020a),
  (0x68c5324c370d18962828283808080808080ff, 0x289110602820814618084b808192a08203d80512220038312a01266a042142336010401922fa200d12222991014c80800d816c02098a81801c184b84225c410c04300aa1266a021808480061944888a640401c492800b12a02205029480148231454c880a64086c020b008a18044402826240511001880484808d41532202990414c810d8041001c600061940058c0228601110036040504c480a2200310090900206266a02180860c04240c830e6a000c04484012410182d82406c14000d41006a02182820c1408014440180c00414000418008280020a),
  (0x68c5324c568c989a2828283808080808080ff, 0x30130190180051206026001448154040a242c2a20022120180980051205501022120040c5e54010512102a80818098054440442403013000a240aa02044240081880ea092203200a180050939a800061220512102a80a911400e340a4418615202e0480840a4a002c04063000e3007032183811c1c03008a006144084510802480c284061220602602a809001880c824c2a20022122911400e340a4418615202e0480840a4a002c04063000e3007032183811c1c03008a0061440309103209018098054440845102a808080c82009240062022120040c47021000a12000c330a8080aa08055101c0a00e04107020200414000418008280020a),
  (0x68c5324c570c98962828283808080808080ff, 0x40b0470210400622003104012402a480028900a9081b840205823810820031100188200920028900818b1888070280381041c0808014440180c00414000418008280020a),
  (0x68c5324c570d19132828283808080808080ff, 0x12e2081018c018a208161040b058049049c824801480361001b02040380320c01d8400143205218001448991414c0504105201c9200e2900071800289081612400a40c0580340600c5080628801b0803c1120829014860108a20302600c5100360400a22480a621a21000e3083184c52406290800e4440a4300340600c5100144406824fa040c70908184a52005210a512405310d1080b5040038c20c610429440680c0602c6292031484007a20900290290c00628800a220521203b08299101a05104105201c9200e29020584018a200c50803218118a4a6028480148180b0007180341204228800a240807010049101233e0901804840612903b082980a00a424034120852900d8318a420c52085320400f60001b0208c520290900f44007a08c5240530140e09080c058102c2480148401244048cc0242001c600d048005120403820031080130800c490029400340809198048405212001c60084c40682401032001448100e00486002424629100e050070208381081c0808006180112200414000418008280020a),
  (0x68c5324c668c98992828283808080808080ff, 0xa91001448a0818602183010902a820154400103200414000418008280020a),
  (0x68c5324c670d18932828283808080808080ff, 0x200922004c040233a0901d040400a19001448a0818602120350401a880006180112200414000418008280020a),
  (0x68c53254568c98992828283808080808080ff, 0x144840aa0208451681101001880030c00289018488180980aa020641202212021145a044040062000c3000a24061220641203013015404040640442400818803424108a20641246c80a06144a44243020c040a08205105ba0028d04140860154100aa20d02406810434080801032004140010500020c0020a),
  (0x68c53254570d18932828283808080808080ff, 0x340881a00c0540521022c210160118a4f0204042288e0a10703083020c1c0608e0308408b04b8c020c60950148a8424d02200078612e3000cc0c400e1400342804a5a0182a6410530120c114940252d00c15320829809070182380c22a029340880a8424a0129530120c0818800c4080c62a541014064971044b98001cd000e60407b00d006040034100189a04405405224ec02990114c030a6028038940180b00a03203c1201ec00062840624200d8100643019060118a40502901e09006284108a2480a67c020a9910003144080c6001c60140654c808a64101022c019060108a200d8118229398881a04403045273110152a08108a2d0220006c08198180a05203c1200c50900189ec400080c6100261061440734006418001c6120298108a20350168110003604800c4031214a10c00f04803142080c6680302001a0800c4a81214a10c021145a044000d81033032980a007824018a1031133e0104cc40cf620073102018898108a20350168110003604800c4031212a54101406460418002890189080d4054c08854052780222101600a0322004c04063000a241028808141532203c01100b42400a197011202d140408b084058001448211440c83000d8104629120690a80a40712801ec00036040190c100c92a0290e0a08a8424481a4240530231494c80803c121022c380891e04088105904063120298108a203501006c080c4849014c0845101a8080360403142a81281c061350140c0748304525301400f0480624260226181032508614c04874a02d3012250860a842405a1201cd00028646008c0641800144980898108a203501006c080628450212d0220701120a0e1070184380c11022c00f60020192f02044082c906305000d088129140848203180e25008451006c0819818005120641825e8012e6009034854052440949003854c088064180064300286450212080c6001448198494c8083004650032250860a8424d0060400342408a007824018a101890900188a9504800682003100c48406a02d022040034000a24408b010859006433988114c048a64047810220416410282081440280c8a043004848283846a1082a0490a842405a120050c9808980a03230046140860a04241018c4b8c01022c0e0610210b2204580201c11f04297300039a00320c08116040098080c614084a980914c808f00444a10c1508480b42405a110201c00e6800143206418001449508480b424040380050c9808986008c281090406312e3007050200a19140848100e1c0448f02044082c906144830a420458132221508480b424040380050c8188988f8214b98001cd00190600c44c002892a541014064007180845168110020504102824006201a80803604048480103101a8200d441a0480d02086810100061801122004140010500020c0020a),
  (0x68c5462c370c961c2828283808080808080ff, 0x606040b82005c0802e020c141060a0200414000418008280020a),
  (0x68c5462c370d151c2828283808080808080ff, 0xc0c08c141060a020020a0020a00020c0020a),
  (0x68c5462c370d161a2828283808080808080ff, 0xc0c08c141060a020020a0020a00020c0020a),
  (0x68c54634370c561c2828283808080808080ff, 0x400a2080c114048860510400a2080c108023256820d4104d12080300c9400980b8400601900816140098040626a08101e8201f4000b82005c0802e020606043030400414000418008280020a),
  (0x68c54634370d149c2828283808080808080ff, 0xd82000414000418008280020a),
  (0x68c54634370d16192828283808080808080ff, 0x20051040608a02443028820051040608401180906200d0903a040120c40205803d0403e8001d0800e820074040c0c08606080103200414000418008280020a),
  (0x68c54634570c551c2828283808080808080ff, 0x3030400a2081410290c00246450222c1060400340801441028210046289030a206451212052180060c00303030304aa901007030080c40051238580142820a140582440c1208609010606043030800414000418008280020a),
  (0x68c54634570c561a2828283808080808080ff, 0x244831a2408a6011009133008880113200e06001448040b00205806019689103128800205800a120050c0028600d16001c260344881782000512d1220008161400980a848020316ad0031282070b0028504142808606043030800414000418008280020a),
  (0x68c54634570c949c2828283808080808080ff, 0xe70207390031888070b0028504142808606043030800414000418008280020a),
  (0x68c54634570c96192828283808080808080ff, 0x203252018b180a0a240cd1208689021882c00152404829010588080c802058d7200631100e16003030218184142820a1404010320020a0020a00020c0020a),
  (0x68c54634570d149a2828283808080808080ff, 0x1cf001f3800f2d0031282070b0028504142808606043030800414000418008280020a),
  (0x68c54634570d15192828283808080808080ff, 0x400a20814100548800a242049830512104248120c40a0640213160920304181824801024c0054930418149082a4811180c929202409062050324003401b4405022218106100288205042008c010a900144803430f4a0052406628180062c4a240c600b10121800909070b00c12206090430480850a08285010c0c08606100103200414000418008280020a),
  (0x68c5464c368c961c2828283808080808080ff, 0xb808001050010500020c00828),
  (0x68c5464c370d131c2828283808080808080ff, 0x3608060a083050200414000418008280020a),
  (0x68c5464c370d16162828283808080808080ff, 0x403820031040124400a2080c16c120360a00513020742003a0801d0200e808182820c1408014440180c00414000418008280020a),
  (0x68c5464c568c951c2828283808080808080ff, 0x480148c00640183000e1200703003818088600442400703000a2471a003890128941344a0182440c1208609010a141050a02000830020a0008280020a),
  (0x68c5464c568c961a2828283808080808080ff, 0x1058860a183070200a180c0849c3602580622c1213c64054aa083aa0807c0428943004e9061504284920c1c08104c40244ca00394c88226440460032181090050c00061802058c7c0048014b008a01028828450040a208014450a20182865e080a6441132202300190c0848028600030c0540c00144815030011320540c01019002264020583089100703000a24c4124285824c8048006193220200a1201f0139e00208262c0260142880205100f8089002901058b008a0020580540c009130104c5804c0183814c88086042450a2000186040a2080145cf0010028901f0101f0080143006412010588082c43050c1838114288002860040642c121010588632198f80090029601142800e4582420203214288060a180f810900291800cb008a0014300540c4c88214aa09782020028901f0101f0093220218109000c339e0020f808044300221231e0818f400c2a0203e080a141050a020020a0020a00020c0020a),
  (0x68c5464c570c931c2828283808080808080ff, 0x92184c0242480148c006450984c6060631081041180c430005920406306042450a2000c184003402051068052183816303001683060032200d240034300909a04124b482031488188603021200592248c0924284508a041046310488030306805218381248920c0064840a4011a11422812430850984c6060040632001a180484d020925a41003030508a028510006060188603021200186040a2080145820580629160906340824c412207a08006060100e18f40007c2001a113188800f8200028903f0001f00871a003890101a030a141050a0200414000418008280020a),
  (0x68c5464c570c96162828283808080808080ff, 0x142808014440180c00414000418008280020a),
  (0x68c5464c570d131a2828283808080808080ff, 0x7c0800509019061804441810c14228020510400a270c82840a2040125480623089252014a400a58f80007c08005090100e00f80800289007030090c1804c0285104003402051030702c4a0268141000a2580484900291800c8190600234880068040630604240030c00289601212400a460032410460320c0048b19e041c0260142882001a0508a008144100288028480484866c108c0860a114010288200513864142051020092a4031184492900a40f01800289007030090c0048489002963e0001f0200142404038008133da003cf001f4a0063c1031e8018941007c1001a030a141050a0200414000418008280020a),
  (0x68c5464c570d15162828283808080808080ff, 0x142808014440180c000830020a0008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26175000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x68c5464c570d190e2828283808080808080ff, 0xa1140400a20403863c100c0a4431700080c60c084802e08800c408144142280100e002064c782001a090c0a4431184080c60c08482051020582052910301600d0480206404038008588626100c8300521860124300908508a000b82000c30084c402064400627381041906180490c0242142280040c8800c40403801098802e080030c181090c0860084c4508a000b8240034300909a0412414460294886261060522c5208308490040c80a4300602c01a0331e080508a0064181426101e0a0542420602c01a031842458a420c08460c461062e001018c18109005c12001a0800c4c02425a00482051020092f4a00fa9000178080fc0002424629100626040f8202850414280800a240140c00414000418008280020a),
  (0x68c5464c664c561c2828283808080808080ff, 0x1002880303020092100490402333680007a08000830020a0008280020a),
  (0x68c5464c668c551c2828283808080808080ff, 0x10028840124400a20804628941344a0182440c1208609010194100ca2000414000418008280020a),
  (0x68c5464c668c561a2828283808080808080ff, 0xd9a00fe4007e6003f5001cda00794400194100ca2000414000418008280020a),
  (0x68c5464c668c949c2828283808080808080ff, 0x400a21004910028820119dd001af800e8904344a012201200414000418008280020a),
  (0x68c5464c668c96192828283808080808080ff, 0x8014420092200510402333c0819e40005d04184088c20240103200414000418008280020a),
  (0x68c5464c670c531c2828283808080808080ff, 0x80c40234802031008132da4000030c620915b000b248089200c00414000418008280020a),
  (0x68c5464c670c56162828283808080808080ff, 0x20051080248801441008c28d04146c00014440180c004140010500020c0020a),
  (0x68c5464c670c929c2828283808080808080ff, 0x8014401818100490802482011973201bd800fcc006ee0038c4400020a0020a00020c0020a),
  (0x68c5464c670d119c2828283808080808080ff, 0xd82000414000418008280020a),
  (0x68c5464c670d129a2828283808080808080ff, 0x6a0800414000418008280020a),
  (0x68c5464c670d13192828283808080808080ff, 0x801442009220051040232d20059240449006184088c20240103200414000418008280020a),
  (0x68c5464c670d14962828283808080808080ff, 0x20051080248801441008c51281641033d480051304b5008146820a3601a2410d1280488048014440180c00414000418008280020a),
  (0x68c5464c670d16132828283808080808080ff, 0x20051080248801441008cd9280144c08a36000e8400741003a020006180112200414000418008280020a),
  (0x68c5464c670d188e2828283808080808080ff, 0x80144200922005104023362a01ea400b500164501062a08317000350401a88000a240140c00414000418008280020a),
  (0x68c5464c670d190d2828283808080808080ff, 0x400a210049100288201198a440189810c5c00006180121200414000418008280020a),
  (0x68c54654368c561c2828283808080808080ff, 0x3050400414000418008280020a),
  (0x68c54654370d129c2828283808080808080ff, 0x6c1068120340821a040400414000418008280020a),
  (0x68c54654564c561c2828283808080808080ff, 0x44260048c8038480c122060920014480164803848001862003128806402058d4210408323401801018c100c9681100100c8800c400186030488040b00884c01c24010189111186043289109320610196400b80c00e120048c800618601320609203048bd8200a8424d10445100c8030600181803d10142880205100884c060a203050807091a04402845020031003060800c4060a1030489111180030c00c18008161001880406200289040a208014457a0095a086ad0000f411a0480d0208681010a141050a02004140010500020c0020a),
  (0x68c54654568c551c2828283808080808080ff, 0x1a240000414000418008280020a),
  (0x68c54654568c561a2828283808080808080ff, 0x2e500142820a14040ca080651068120340821a040400414000418008280020a),
  (0x68c54654568c949c2828283808080808080ff, 0x88600442402212003060018180442400814af6003f3001bb800f99000b74000030cad90028941344a01a0480d0208681010a141050a0200414000418008280020a),
  (0x68c54654568c96192828283808080808080ff, 0x110c000718100c90406334088050a2080068100288205040051200186310492820a40b05202032022180040b00ba080540c03209340901a0410d0202142820a140401032004140010500020c0020a),
  (0x68c54654570c531c2828283808080808080ff, 0x101881b44054242035820300c950849a84204104600144803848012322851068030003061000d008144150908803480234228450681102001a002348001863104890411896b006b480150908803481018c28450681102001a08208c011a4000c30030600181800289040a208014404062010264ad0435680050a082850168120340821a0404004140010500020c0020a),
  (0x68c54654570c56162828283808080808080ff, 0x142808014440180c004140010500020c0020a),
  (0x68c54654570c929c2828283808080808080ff, 0x358801a0480d0208681010a141050a020020a0020a00020c0020a),
  (0x68c54654570d119c2828283808080808080ff, 0x1b04050a082850168120340821a040400414000418008280020a),
  (0x68c54654570d129a2828283808080808080ff, 0xd411a0480d0208681010a141050a020020a000418010500020a),
  (0x68c54654570d13192828283808080808080ff, 0x120c401a180640c68030100189000d002131012180084c5a044002430400340040995501206d10002c9002a480152228510040a2344810401a4d0060400341001880234241046300588090c03061802131184490048b0090520602c012120a8484b2504c722020823004685a044080068100692aa0240204cd9280145c08a11400152200289040a20801440030caa90101a030a141050a02d02406810434080801032004140010500020c0020a),
  (0x68c54654570d14962828283808080808080ff, 0x142808014440180c0020a0020a00020c0020a),
  (0x68c54654570d16132828283808080808080ff, 0x144c081d0800e8200740468120340821a04042850414280800618011220020a0020a00020c0020a),
  (0x68c54654570d188e2828283808080808080ff, 0x2b5000842300d410508a02005101a88002e08017020814468120340821a04042850414280800a240140c0020a0020a00020c0020a),
  (0x68c54654570d190d2828283808080808080ff, 0xd520068120340821a04042850414280800618012120020a0020a00020c0020a),
  (0x68c54654668c549c2828283808080808080ff, 0x10028a04124400a2080460060628c02450b04a6c10518088006194f20007d0028941344a000ca080651068120340821a0404004140010500020c0020a),
  (0x68c54654668c56192828283808080808080ff, 0x6c900340901a0410d02020328201944001032004140010500020c0020a),
  (0x68c54654670c529c2828283808080808080ff, 0x100288a164006944491440c0a4b40a05284301804c24013150848801c207c20102a20016480051200e120048cb40181000d0011240211912009800b24081c1102a23408800807080068001448024640846448026002c902070430098d02200201c2001a000512182062a1090108c800b240091908064860819a0440002894003408252450a0c0423208064860819a0440002890201c0024640721200e120211912009800b24081c1681100100e1000d00091908064a001a00846400e060c1033408800051200e0608064860819a0440002894003428612450a0c00592040e0840325a0440040384003400e4249230400919680302001a004164a39010314929e0040f8400112401018b9e00292288039090048c88151050a0c300994a10c1508480c03200e12080648608180051200c180060601309030098020310201c12009802248e7020942c8124218c4122e7800d202498d208c6b002b580031490a170040a88002890070928e4040183081149000c30030310909830292142830a144860132491064a10c0024642019200c182a10929e00401c0c1820600144860e0800b2400186118a08801441008ca7c0003e0801f40006a080350168120340821a0404004140010500020c0020a),
  (0x68c54654670d12992828283808080808080ff, 0x6a08d02406810434080801032004140010500020c0020a),
  (0x68c54654670d188d2828283808080808080ff, 0x10028a025912843006418680302001a004848542120c4e012009810382285825082481406406344d00c1142830627009004c010b2040e084032450b04a4049528208140640cc24186124a10c0608180051206418680302001a040a8203501012120040c4400a20804653e0001f4000f82018a8268120340821a04040350401a8800061801212004140010500020c0020a),
  (0x68c54654968c531c2828283808080808080ff, 0x3b8006cea0062091774004bb4014d820aa0115500480d6080030cae9005740081d6000ca0205406774004bb4014d820aa0115500481a42406b0400186574801882440eb000650102a0300303001830d828003282019441a0480d020868101060a0830510004140010500020c0020a),
  (0x68c54654968c56162828283808080808080ff, 0x334480a1424c412266980036c001503154a028f50014284a244240030c06892034c100d425a208862091334c02448300db000540c552808a142512218aa0113104881b6000a8185104644884800619f80811828110028b60a000ca08065010c141060a21a0480d0208681010014440180c004140010500020c0020a),
  (0x68c54654968c929c2828283808080808080ff, 0x2a82060a083051000414000418008280020a),
  (0x68c54654970d12962828283808080808080ff, 0x6a08182820c1440014440180c00414000418008280020a),
  (0x68c54664364c561c2828283808080808080ff, 0xdc1000020a0020a00020c0020a),
  (0x68c54664368c551c2828283808080808080ff, 0x124a0982440c1208609010194100ca2000414000418008280020a),
  (0x68c54664368c561a2828283808080808080ff, 0x601300044a4208b09104840034000a240c2420102c24051060e1155022080c210028bd2043eb001f8840e891001109010184080c114048860d10800c41004c04061080145cd021f8840fac00400a240ca020442401018800619a24081830c14048800e300030c9100c00509002861f1401fc800fd4007aa201ab4006a081689040194100ca20004140010500020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x68c54664368c949c2828283808080808080ff, 0x3099001448401308888c94c04086220a0245298083091844904800a2401c0c00919601210014440030c080c2249411a82040c824064060320900303001830b9808fc820724821fa001f7000dac040d74016b200eb200350410c341192500004140010500020c0020a),
  (0x68c54664368c96192828283808080808080ff, 0x80260c2424d40220038c000c30a0244511121024621029300908005121004c04061080145a241005d043504124403001032004140010500020c0020a),
  (0x68c54664370c531c2828283808080808080ff, 0x4062b4a08fa900400a2406b0894c044a40c1a82080d2480292914048804690012320018600144944819a2404948280060c0120b00984805a06208230038182188828091001448203080183080068140488205180051200186008d0a001a0018301004c208230431101018420051036088080c40204c95a086ad000c3410d4102004140010500020c0020a),
  (0x68c54664370c56162828283808080808080ff, 0x34481051b002809102a0c000a252201800d8464141255021a24106a081144c08014440180c004140010500020c0020a),
  (0x68c54664370c929c2828283808080808080ff, 0x80c204060840131f208149181350409241182188806e100048c8038180c43000511100289001880416204c30010190188600484c04038080260050c40807000511007032520a0d4102c620863120043111000d0400620c1a204091980484080c204060800a24c4160c6030010588130c00406406e100070300144430618c828264144000a240692400c0c0060c0a02440406406e0264140800a2401c0c0242635040b1884001232062180310900d2880d80cc820964140b180c09014204c300201c0090980051206e0235040802464040640203218688001445eb00130d0863101000618800c4002890406108014400a220018604060840130098600203200606320a200051203492630141882c0d4140020b1140488006180406400c0c0201c00448402248fd000fd8006d60206ba00b5c00186821a82098c440004140010500020c0020a),
  (0x68c54664370d119c2828283808080808080ff, 0x9210400414000418008280020a),
  (0x68c54664370d129a2828283808080808080ff, 0x6a0800414000418008280020a),
  (0x68c54664370d13192828283808080808080ff, 0x40130084641830c140290c24242c8880640c024148c350061a029120c6890402051840a8820550008d0b449009014440062008130409180680cc0242001448401301018420051012180db0406da00b6c006b81035c800010320020a0020a00020c0020a),
  (0x68c54664370d14962828283808080808080ff, 0x249411001880807040062012120040a49250400289040612590100a03281049680230405248508c06e10146c000386040a82080c168122124a08005121004c7e800481504005121004c040608205182009800289601212dd00092504080c210028b24821f60011004c214291109480e82206a12144230a26094a01228d80492222590212c808181890c186124a09924801024660121000a2420098080c210028b248200c830280917b8004006186ea00c9280144c08014440180c004140010500020c0020a),
  (0x68c54664370d16132828283808080808080ff, 0x1444080061801122004140010500020c0020a),
  (0x68c54664370d188e2828283808080808080ff, 0x406102030420098280910406100c484800c4800680406080d4040d80cd0a027b80069d0406ca0869082102a2294061ad00805019080262001a0800c4840586b40201406420098080c2100288090901018440062040610815114a030d6804005c081a0980c83006c060280c840130800c41004c04061080145ed001f700081a8080909002062001866b5001a4205a14100350401a88000a240140c00414000418008280020a),
  (0x68c54664370d190d2828283808080808080ff, 0x20308101821004c040a3020308101821004c778007ec002d210218a0c0181312028402064025216b900314840d2102d02060c4830c302450b02c5202641410030640680c052180085884091804262480a2200310100e00486005218601243009082009808146040610042c42048c8405801098920288800c4040380121801486180490c02420802602051810184200513484080d0480680c005110c582000a256d01036d005b6000c34118a4406908214048800618012120020a000418010500020a),
  (0x68c54664564c551c2828283808080808080ff, 0xe340182440c1208609010a141050a020020a0020a00020c0020a),
  (0x68c54664564c561a2828283808080808080ff, 0x38180c122008990014480286122018060a103048a64404cc10451206008948040b00244cc4a20689100170c0cc140910284c8809982080b84418384007030094c050a2004032001448128894d02266081030488110980406200a1873408264411322100018673c00756801cd100c4a02689040a141050a02000830020a0008280020a),
  (0x68c54664568c551a2828283808080808080ff, 0x2e500609103048218240406504032880a141050a0200414000418008280020a),
  (0x68c54664568c949a2828283808080808080ff, 0x1eb001001865e88038e801c710003a82615010a141050a02000830020a0008280020a),
  (0x68c54664568c95192828283808080808080ff, 0x38d00032090a141050a02c122060904304808010320020a0020a00020c0020a),
  (0x68c54664570c531a2828283808080808080ff, 0xd5a00625040a141050a020020a0020a00020c0020a),
  (0x68c54664570c55162828283808080808080ff, 0x142808014440180c00414000418008280020a),
  (0x68c54664570c919c2828283808080808080ff, 0x1c6800a141050a020020a0020a00020c0020a),
  (0x68c54664570c929a2828283808080808080ff, 0x31a8000d42006a08035010a141050a020020a0020a00020c0020a),
  (0x68c54664570c93192828283808080808080ff, 0xe34000682403406142820a14040103200414000418008280020a),
  (0x68c54664570c94962828283808080808080ff, 0x142808014440180c00414000418008280020a),
  (0x68c54664570c96132828283808080808080ff, 0x513022850414280800618011220020a0020a00020c0020a),
  (0x68c54664570c988e2828283808080808080ff, 0x2031850a20081440201c1001898048484058031090140640690c035840822c0a114020098080c6040a2080144c610400e12018510140640dc04630a00c08480c28402062630a03184101406401c2418109018508054900c42404038012130604303130806218000c301b019a1480620c20310901406580484630c0318480203183021206c06685010421180c42405019258430c0464c612018984040630604240030c1004c0802601886050a20081440360306260401612d0a4031061005490508a0400620310901406580484630c00310c18c2401018c181094202c30090801c3001524005c084292050a2040062031090140649610c424460c4c20203180c43018109000c3040130800c401031040a208014406122d6a0073900318881a14102850414280800a240140c00083001050010500020a),
  (0x68c54664570d119a2828283808080808080ff, 0x7b4007ce003ad400e5a00625040a141050a0200414000418008280020a),
  (0x68c54664570d15132828283808080808080ff, 0x28981609103048218240428504142808006180112200414000418008280020a),
  (0x68c54664664c549c2828283808080808080ff, 0x20051040e20006180c12204426400340040a40806400c18080260801441008ce7020738400c3411b0480000830020a0008280020a),
  (0x68c54664664c56192828283808080808080ff, 0x6c90024403001032004140010500020c0020a),
  (0x68c54664668c549a2828283808080808080ff, 0x7e400772101b9400e38806c1200194100ca200020a0020a00020c0020a),
  (0x68c54664668c55192828283808080808080ff, 0x6c9000194100ca20c1220609043048080103200414000418008280020a),
  (0x68c54664668c94992828283808080808080ff, 0x80144800c41004c0014486081861a020112c0320900342400a2201029022120040a40406435d005ac803609000103200414000418008280020a),
  (0x68c54664670c519c2828283808080808080ff, 0x1002888150400a2218e046094106081800512490860070900246406124005110129206081809848002894003400c0c94d82006d045200c92009802144630825100ca52061b008800c18080260801441008ce70206c1200c3410c61020020a0020a00020c0020a),
  (0x68c54664670c529a2828283808080808080ff, 0x801440142420051040233e6003b9400c4a086c12000d41006a0200414000418008280020a),
  (0x68c54664670c53192828283808080808080ff, 0xd92002480301a04401032004140010500020c0020a),
  (0x68c54664670c54962828283808080808080ff, 0x100288815042009820051040233609014e04028d04146c00014440180c004140010500020c0020a),
  (0x68c54664670c56132828283808080808080ff, 0x1b240028981146c000061801122000830020a0008280020a),
  (0x68c54664670c92992828283808080808080ff, 0x10028840131000d020051040233ec0026ba00b5c006c12031888001032004140010500020c0020a),
  (0x68c54664670c988d2828283808080808080ff, 0x200510280c920098061240621803109002e082109218206400340040c4005121004c10028820119ce400e702018682360900c6120c62200184880061801212000830020a0008280020a),
  (0x68c54664670d11992828283808080808080ff, 0x80144400a21004c040233ec0026d82036d005b600360900010320020a0020a00020c0020a),
  (0x68c54664670d14932828283808080808080ff, 0x3dc003fc001f7000bdc007dc003ee001f7000bdc005eb002d5820f7000fb8007f8003ee0017b800bd4807dc003fc001f7000bdc007dc003ee001f7000bdc005eb002d58206ad00354c03dc003fc001375007b8007f8003ee0017b800fb8007dc003ee0017b800bd6005ab041ee001f7000ff0007dc002f70017a900fb8007f8003ee0017b800fb8007dc003ee0017b800bd6005ab040d5a006a9807b8007f8003ee0017b800fb8007dc003ee0017b800bd6005ab041ee001f7000ff0007dc002f70017a900fb8007f8003ee0017b800fb8007dc003ee0017b800bd6005ab040d5a006a98032d403dc003fc00137500144c23dc00210388200510802602011800512f7000fb800420710200980804610028816824103881004c040230801440b502371010c103080144200984006260111294084518240503101218009091fc001081c4100288401301008c002897b800419060103881004c0402308014400512371010c1030401301008c2005102d04982284518240503101218009090cb102fe000840e2080144200980804600144bdc0020c830081c408026020118400a2002891b880860818400a21004c200313008894a04228c12028188090c004848fe000b56801aa601ee00137500146883dc003ee001fa040ff0007dc003f4081658817f0007dc003f4081fe000b56801aa600400a2081c4080260801441008c1004c04023080144005120641810028840130800c4c0222528048a30480a06202430012123f80020c830081c408026020118400a20028910028840130800c4c022252804982284518240503101218009091fc00106418040e20401301008c2005100144880144200984006260111294024518240503101218009091fc0016ad00354c0196a01ee00137500146880a261004848010297d800401445b048028981146c000061801122000830020a0008280020a),
  (0x68c54664964c531c2828283808080808080ff, 0x2031008d20604240030c060910060c00303000a22054060101880409871a0000414000418008280020a),
  (0x68c54664964c56162828283808080808080ff, 0x25210305086042402058400620c0a40036100030c080490802610018804a4280068200310815100205802521008162001a00904c06091330410a00643028806c900241301824401b0800d81224230120980c1424006220031009484400a2512240091330088800512660a048814244090800c418141330410a00643028840062100288080c4cd30002521030508040b00c14402521030508040b00406204032778007ec00390504385083304100d425a2404991080c0848036100030c66090689040014440180c004140010500020c0020a),
  (0x68c54664968c531a2828283808080808080ff, 0x540660114000a240c242010260221200409808848020317c4207e2803f9001f5800fd40058824522418d120414448aa8045a24041810c0c08480284801430d5a00754400194100ca200020a0020a00020c0020a),
  (0x68c54664968c55162828283808080808080ff, 0xaa0111400c86043001b08001863104895601912412002892ad010e140492504c92800328201940582440c1208609010014440180c0020a0020a00020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21720000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x68c54664968c919c2828283808080808080ff, 0x492821400c81904806122064064a4062400b000512bc8080370218c20406b04055816490434081806124c920244014800a252901849282032090a0065100520051148016000a240214400511008508e240401c0c30d04002c900c24801818010a10028880306192440010a1022122530100030c3890831841324a0071a0000414000418008280020a),
  (0x68c54664968c929a2828283808080808080ff, 0xaa0800414000418008280020a),
  (0x68c54664968c93192828283808080808080ff, 0x30d10480162200a40204c020b1002c901d0080030c005110c0860a2044510120742003a0801d0100103200414000418008280020a),
  (0x68c54664968c94962828283808080808080ff, 0x36080014440180c004140010500020c0020a),
  (0x68c54664968c96132828283808080808080ff, 0x800c40112901450a440a060a3006412032032540612a82006d10002888044a40514291028601110044a4051429102820031000a24400a2593040c1c208014430288628817b800700909f2081183844aa08320a08c4142002891c28401b4411005200d84014188190198044405038002888080c8022529102802218011091a24081810c33608320a080da200540c032090014458442428889001c624403030218002891400cbe48026aa08fd000e8901264421a2410628820c08480061801122004140010500020c0020a),
  (0x68c54664968c988e2828283808080808080ff, 0x28908154040c80c051210301301109040a8200b8202a088080c8400a240062022120040c4400a2080490802618c240061220512102a8080c8640e34006c18035090e141001c30d08244801622406530250a90093185018c20406144030a1018488180980aa02064120221200c8640e34006c18035090e141001c30d08244801622406530250a90093185018c2040614403091032090180980aa0202032022120040c5a140418b080c084800619a14100550402a88000a240140c0020a0020a00020c0020a),
  (0x68c54664970c53162828283808080808080ff, 0x80c404a4201c2401018804099ab40003d0401ec00014440180c004140010500020c0020a),
  (0x68c54664970c92962828283808080808080ff, 0xfd000e31100014440180c0020a0020a00020c0020a),
  (0x68c54664970d11962828283808080808080ff, 0x124a08e50854284603708124a0801c302054108123000a24c710428019081233009080051263882080260a0064100921004c040248190603028820cd0106e010430801b02400620085100428404848492821b6805da00ac7104492822086100428404860024240085090018850a120018610028bf0103fc00176c00fb4004e1404ef001ed200649400014440180c004140010500020c0020a),
  (0x68c54664970d13132828283808080808080ff, 0x20031080144100921004c440148100e03021802430008d20090900c25205612489063202255802228a825600494481807b00021310301600d01801b02011a4001c600909030218002890201c3f800310052010266b81035c801a240403d040c084800618011220020a000418010500020a),
  (0x68c54664a64c529c2828283808080808080ff, 0x61032060920c106060819dc100ec28073a006728208888c66090030488006194720200e060014499d2002188800c18222230a0a45222889110908622003848072120548603ac001d2400030c2809903049018245dc10018a18261093601114403200c1808026111118c8184660c03304801d2400eb000609108026003031472020018608622000a24400a2e780099e800c341006a080350164120320821904040020a0020a00020c0020a),
  (0x68c54664a68c519c2828283808080808080ff, 0x124a0990480c8208641010194100ca2000414000418008280020a),
  (0x68c54664a68c529a2828283808080808080ff, 0xea0000414000418008280020a),
  (0x68c54664a68c53192828283808080808080ff, 0x6c9000194100ca20c824064104320808010320020a0020a00020c0020a),
  (0x68c54664a68c54962828283808080808080ff, 0x8908c9440c104a301b60001b02209c25180480d42546082d82046482080386102092a301153a80081505124124928231048912119288180689251808a8c10401c181820c0802600d42440a828920924941000619124120028910028bf4003ee001c92800328201940590480c8208641010014440180c0020a0020a00020c0020a),
  (0x68c54664a68c56132828283808080808080ff, 0xd92000328201944190480c820864101000618011220020a000418010500020a),
  (0x68c54664a68c92992828283808080808080ff, 0xaa08c824064104320808010320020a0020a00020c0020a),
  (0x68c54664a68c988d2828283808080808080ff, 0x109445080c909118c4184630c0084a2002e04200980028910028bf2003cf001a581152c808154040206202032022180110c008848060267f0007d9003ed001a5d00186808030640aa02064061ae800c3410c61200309102a8201544190480c820864101000618012120020a0020a00020c0020a),
  (0x68c54664a70c52962828283808080808080ff, 0xd40590480c8208641010014440180c0020a0020a00020c0020a),
  (0x68c54664a70d12932828283808080808080ff, 0x1a820006180112200414000418008280020a),
  (0x68c54a2c370c561c2828283808080808080ff, 0x3030200414000418008280020a),
  (0x68c54a2c370d149c2828283808080808080ff, 0x3030200414000418008280020a),
  (0x68c54a2c370d16192828283808080808080ff, 0x606040103200414000418008280020a),
  (0x68c54a34570c549c2828283808080808080ff, 0x30600051200c0c002888c1018401a20814103e80210160608a03041231048940098c412250026010188080c40984862091280130040a4a004c04c24280130c1048108a2c0260026122001a002544010295a504001444e8c04e42080060c000a240181803911280130094900e03004c240048c8038180051200c184003401c0c06082400592002888803440183000289006060014446080c810490c0c10205042008cf4a00721010030600051200c0c002888c1018c4122500260381086060430308001050010500020c00828),
  (0x68c54a34570c56192828283808080808080ff, 0x28a244c412403d0128903344810c412264212689043908080f82007d00182090c10180a818068110c0c0860610010320020a0020a00020c0020a),
  (0x68c54a34570d14992828283808080808080ff, 0x21b2280d1120684c0064c1209609409c90080da20012a1002c90c10486080c00a91001448084c4303040051100548840930401a206d1003682004a886088407d0040824820505c848060032601243e8102f4104c10a110068880148102821024c30019300921f40811818245c80800a24e480430412182030034240c818024300c18601f040509220112c1c2c00e1208c006400a9100144b008a0e480450026030160c10486080c058280068480144404848010297f0007d8801c8404058090c0c08606100103200414000418008280020a),
  (0x68c54a4c368c561c2828283808080808080ff, 0x2e02060a083050200414000418008280020a),
  (0x68c54a4c370d129c2828283808080808080ff, 0x6a0800414000418008280020a),
  (0x68c54a4c564c561c2828283808080808080ff, 0xa130860132183825210c390820401a22044602d06021144400a40051102f02000a2437a00081413202119010810288100496090601683000a2205e04001448a12480181800c187d0407ec003f50019b808330480182440030c9b90001e82198209c840400414000418008280020a),
  (0x68c54a4c568c551c2828283808080808080ff, 0x401248888c18d040c680b809404088c900291012c0038180c24240062022120080c522412100494900c880149ce0416e480772004801480030c5128260920020511f408151282032809910483021200c0c0060c2ee0037d001fa800f9900344a000ca0806510609103048218240400414000418008280020a),
  (0x68c54a4c568c561a2828283808080808080ff, 0x200920018610223019404c808cf281018448a64405320128104c601240022642009292019000c3002860400a4e0a40040a23e8103fc001fa800fd8007ca801e510030a82705010194100ca2000414000418008280020a),
  (0x68c54a4c568c949c2828283808080808080ff, 0xe220268904344a012201200414000418008280020a),
  (0x68c54a4c568c96192828283808080808080ff, 0x400a400a9100144b009200c82400511100290205102009205d04711011880480103200414000418008280020a),
  (0x68c54a4c570c531c2828283808080808080ff, 0x4062284c272030340825a0502410463210939080800b24080c600144803849c848006d10102232400a401232181090060c2001a000a22081444003400061810282200520101880409957801af800ddc00796801ec40000414000418008280020a),
  (0x68c54a4c570c56162828283808080808080ff, 0xb40c28982001448150300c032c02420c084815060400a494019144c1264121320880750408164000a250209807501601240180658048405418100290401240a818102c2081608801482009208141040a2390901f408108144040a088014830212001867d0407f8002f5101fb000fb1000014440180c00414000418008280020a),
  (0x68c54a4c570c929c2828283808080808080ff, 0x1cc40000414000418008280020a),
  (0x68c54a4c570d119c2828283808080808080ff, 0xd82000414000418008280020a),
  (0x68c54a4c570d129a2828283808080808080ff, 0x6a0800414000418008280020a),
  (0x68c54a4c570d13192828283808080808080ff, 0x801480426203406012182001a000a2220052040a2040125ce040e72005a5043d28000103200414000418008280020a),
  (0x68c54a4c570d14962828283808080808080ff, 0x40062601212441202059040062000c30801481028810049601113008880484801029001449aa208511240018603284b448080e81262c100320618a0480c83028892000c3019424c58200640c31409014064511a000e0c106280a2244519203029131403060e04a2502d120200144b0090922090200520802484012410282081440280c8190600030c181097a900390809a2410d1280488048014440180c00414000418008280020a),
  (0x68c54a4c570d16132828283808080808080ff, 0x400a4080c604063390901c84209910160121300889804848405804063040124014320740800144804898c1144c022200144b00909080b0080c603a040401240807028c420201c100188400a428c820028890018802058e42200050c803c3051302288861046101d02000718e42401464104012400a2220052040a0820510e9500f4a00185410604240e8400741003a020006180112200414000418008280020a),
  (0x68c54a4c570d188e2828283808080808080ff, 0x7a90039a800313020350401a88000a240140c00414000418008280020a),
  (0x68c54a4c570d190d2828283808080808080ff, 0xc4808006180121200414000418008280020a),
  (0x68c54a4c668c549c2828283808080808080ff, 0x1422130090810384001861002900303020092100490402301f401a2410d1280488048194100ca2000414000418008280020a),
  (0x68c54a4c668c56192828283808080808080ff, 0x7d00032820194400103200414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x68c54a4c670c529c2828283808080808080ff, 0x28442100290030302009210049040233d88000f82007d001420300d41006a020020a0020a00020c0020a),
  (0x68c54a4c670d12992828283808080808080ff, 0xd4100103200414000418008280020a),
  (0x68c54a4c670d188d2828283808080808080ff, 0x40e1042504400a41004908024820119ea40007d0003e08062604317000350401a880006180121200414000418008280020a),
  (0x68c54a54568c549c2828283808080808080ff, 0x1020926a482142c100c0640183020052289410c3019a2402002890070301e4040ca02644060060c188340a2504200d1040a08205115d021aec00f74006be0020030c8f9006894001f4000ca080651068120340821a0404004140010500020c0020a),
  (0x68c54a54568c56192828283808080808080ff, 0x3e800194100ca20d02406810434080801032004140010500020c0020a),
  (0x68c54a54570c529c2828283808080808080ff, 0x3d0801a0480d02086810100d41006a02004140010500020c0020a),
  (0x68c54a54570d12992828283808080808080ff, 0x6a08d02406810434080801032004140010500020c0020a),
  (0x68c54a54570d188d2828283808080808080ff, 0xf420001a8200d441a0480d02086810100061801212004140010500020c0020a),
  (0x68c54a54968c529c2828283808080808080ff, 0xea0000414000418008280020a),
  (0x68c54a64368c549c2828283808080808080ff, 0x110c0088481004c1002904013006032d920468122340890d41022858114048ad281092504c9220601143008880051240062040610203040ca0204424008149910480721207908649040a02480181800c184a602003060020520390903c9001109002550c0228240511001880051200c1840824b0088850124080c10862200384892504c9240249412041252904810149040608801480f0600792001c84819404088480203103c84000618d410407d00649400194100ca20004140010500020c0020a),
  (0x68c54a64368c56192828283808080808080ff, 0xfa009100c03282019440010320020a0020a00020c0020a),
  (0x68c54a64370c529c2828283808080808080ff, 0x40130d410208249001448c380861824280511860300e424202920018608026020304400a497808006061241192f010746027a3003a8a01290186a081086220a02440181830e0400703000a2461c0800e060014480306020098b4a047514025203050124280512484319084820292200524102ca081649230284058080a48a0144400a4280920048c8c30192903049086721082d60122009874602358c0252030c84246a081187020c38400123200e0600144ad7003ea401fd000fb800403061ee00197c000060c2444249230230c063504080e4240030ce42403504084091801c0c00289080260030304088c10c4404061020305c8404060195a5043d2800d410407c1003e8000d41006a02004140010500020c0020a),
  (0x68c54a64370d12992828283808080808080ff, 0xd410010320020a0020a00020c0020a),
  (0x68c54a64370d188d2828283808080808080ff, 0x200980312101a80800a24062420028940034080148800c4080c204060820308101821004c03016002e0400512031212405131e083cf001a421872108002e0850124024240406102030420098f7000805c0800a2406a020242400818bd8801c8404050193484101f4000f8200350401a88000618012120020a0020a00020c0020a),
  (0x68c54a64564c549c2828283808080808080ff, 0xc682198209c840400414000418008280020a),
  (0x68c54a64564c56192828283808080808080ff, 0x344821c840466082320092440300103200414000418008280020a),
  (0x68c54a64568c549a2828283808080808080ff, 0x20031003c2401c18204464c820a444243060ca083870418382880060320112c042289001880884801029100688604304148400a1810029020505f80816440601c49041160509a0084510ea821b8408dc104593044102c80286180490620c2185062644053201230a061870230ea0182580c12817a402382901dc081620d0100688205042009808144040a088014932210991010050900061800512012a10014481848401430010290221201109004062064117e4007f4003fc001f4a00705010194100ca200020a0020a00020c0020a),
  (0x68c54a64568c55192828283808080808080ff, 0x1002918834050a0c2849210068800618400a408141080263f4003f9001f52000f680003424dc82018d040c0860194100ca20c122060904304808010320020a0020a00020c0020a),
  (0x68c54a64568c94992828283808080808080ff, 0x548800a2580450064120068486043000a2201029022120040a404064fd000fe4004006193b20018d04711011880480103200414000418008280020a),
  (0x68c54a64570c519c2828283808080808080ff, 0x63410c6104000830020a0008280020a),
  (0x68c54a64570c529a2828283808080808080ff, 0x7250000d41006a020020a0020a00020c0020a),
  (0x68c54a64570c53192828283808080808080ff, 0x1ea40018d047210101a0440103200414000418008280020a),
  (0x68c54a64570c54962828283808080808080ff, 0x1aa20851304990094c8809d2809c840428d041012c3009200051230a0610068860124a044ce420818503264025c8440c0222001448401313209040062100290205101028250226721040c281932012e422060111000a24302186a882038108205101028220052000c3020511040b2810494202c0831401028220052144490080c451124020314920cb6c083b600328892038180080c406032fa400fd8007f80033680207028354410a260932012001864c8809d2809c8404070097a5000014440180c00414000418008280020a),
  (0x68c54a64570c56132828283808080808080ff, 0xa304800a22e42104880606043000718002892405301d420519049540802a0c0150301028808141100290a31080244c01129081230821444088c9102800144a101604118420052040632001a0400a440062146210048980225210246102232440a00051284058200310801481018c08144040a08a32080514200511008160205101028220052006c08014440406264a8201018815091322089910872101018065ea400d1208314410006180112200414000418008280020a),
  (0x68c54a64570c92992828283808080808080ff, 0x731001880480103200414000418008280020a),
  (0x68c54a64570c988d2828283808080808080ff, 0xc4820006180121200414000418008280020a),
  (0x68c54a64570d11992828283808080808080ff, 0x10029184249825020640c312090a1418318a00845101a83304b0050924491820c08601b440c8424e42027212030092175081200d1000c3080148102821004c5d6006fa00377001f620072d0006341001032000830020a0008280020a),
  (0x68c54a64570d14932828283808080808080ff, 0x6f80047c4103ea00050197210130088932210024240c086060424d51040243001212019060c404cd0026146088644a00e248289845210c39084008070028a602d04816a040aa120501972101300889322101810c0c0849aa2080c83000d81002888090900205207124144c08a30185188428c82408248411600426206418002888801482048c991014c884300908208b002131002888801481018c18109081233009080c8301004c040a2020505804900814120031390901f4081fe000fd800500188800c408141080263f8003f60011810c0121800909132240c02280320c004aa008070a421872108060a1932210991014b208304a805182228981721103008880254400d810028880909002052002897b1000006180112200414000418008280020a),
  (0x68c54a64668c54992828283808080808080ff, 0x508a0284120c103060830200982005200548800a25f8400d824003e8001e4040702203809032820194400103200414000418008280020a),
  (0x68c54a64670c52992828283808080808080ff, 0xa9100144860830508242840601a8200d40401032004140010500020c0020a),
  (0x68c54a64964c529c2828283808080808080ff, 0x208a32908619051090064183090154180705289141081230811191005218141030488605100123200e0600144801648c802410c44000c310018801830200d1480162200a40c122c02280416100061830218181410c0a2228064c8044400620060c08014801232640220c0a20604243029000c18100291001880030c0609108622020124100926404201a8800449148430991040211c060a18302188a0194841c0c30180051230e02038c080246406a2000c180201900429932210660810c0848006180c122044263201100449004062e42023304100d41006a020020a0020a00020c0020a),
  (0x68c54a64968c519c2828283808080808080ff, 0x32418006b029006420830860505804848802910223018484040624006200144904308218881814448016081118401a2410c20c0a0819044800c40203101018804498400a4011262086108014910052181090812308111801c24c024260130000a24821841814440034080148800c49484420031018484800c402031040248110912904800289480160c3840c610230e0400703324881924100358144014818484040620442400850804288d2504644124a406324820302181810900606003061de00194c0401848880149920c090064440149041842048c204460014490430821888181440309090018801830200520c0a41a4a08061220804920031020124400a46928201ac080c2440ca02010a2008508110908888c948304a41218c2051241249282649103008a180444102461022300c244821840483808622060510800c400c180c0a4020124400a4035810328080428808848020310c084800619d640063082649400194100ca20004140010500020c0020a),
  (0x68c54a64968c529a2828283808080808080ff, 0xea000020a0020a00020c0020a),
  (0x68c54a64968c53192828283808080808080ff, 0x150180152200289030908040980884801026022120080c5ea4008a81145404b448083021818109032820194400103200414000418008280020a),
  (0x68c54a64968c54962828283808080808080ff, 0x831401009240062187080120998044404424601212240a0302881814110628020124100924006232403124a0401b020482600144b00888088480203164904324a011201206504032808014440180c004140010500020c0020a),
  (0x68c54a64968c56132828283808080808080ff, 0x32248183840c086228064c51023060618309344811c042400a190145081848406a12075086011101d420c5102628a002a0c0150300d34000a194881424409000512c022203280803604022520442401a84a440a122048002896011101940401b0204424010188a2a09a2404991086890418a20830212065040328800061801122004140010500020c0020a),
  (0x68c54a64968c92992828283808080808080ff, 0x154100103200414000418008280020a),
  (0x68c54a64968c988d2828283808080808080ff, 0x144840aa02064064a6820110900c04c62022005c0800a240aa0202032022120040c5ec400f60044480cb88808c610463090018488154100aa20189040c480800618012120020a0020a00020c0020a),
  (0x68c54a64970c52962828283808080808080ff, 0x1a808014440180c0020a0020a00020c0020a),
  (0x68c54a64970d12932828283808080808080ff, 0x1a82000618011220020a0020a00020c0020a),
  (0x68c54a64a68c52992828283808080808080ff, 0x1d400010320020a0020a00020c0020a),
  (0x68c54a8c368b149c2828283808080808080ff, 0xd8080020a0020a00020c0020a),
  (0x68c54a8c370b129c2828283808080808080ff, 0x1e8201b0400d81006c041c0600e0208701020020a0020a00020c0020a),
  (0x68c54a8c370d160d2828283808080808080ff, 0xf4100e8400741003a020e030070104380901c04080061801212004140010500020c0020a),
  (0x68c54a8c568a949c2828283808080808080ff, 0x1744102092204461806100164810288300d07e0207f1003f9001fd000be2400e124070b0030091006060006193b200c32806111030882184404032820194406141030a020020a0020a00020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20055000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x68c54a8c568b149a2828283808080808080ff, 0x6440660940a081300d8240640c0014481b80806344012a2408248c02486012200592000c308111806248d5820836030104c40624203382018d122c091040c8c10a12007098b80916042018b100703004a890209230092180488016480030c4006220031300921c148018510040a20c02440c818001860188600c4904088c0312120031020510200a2204460209880c430800c400186608508c02486012230a88033030088992206264412458242081300d82406c0645804882920c0064c02480c2880205106012200592018920006180621820446105210104c580490031210c288100188400a408144080288190300142400a1818048800618062186440668c1081b01916012dd020832060110c0088480442400814b7c003fa001dd800f050106141030a02000830020a0008280020a),
  (0x68c54a8c568b15192828283808080808080ff, 0xc03080030c00289180491001880e0648204c6092006144010288066061c0c08e1301040980038c040630c03080030c002891804888111808262c12400c288100188400a40814408028bd4043fa00161212005488c0248601220028901906191048c00640640c0221801b44104098c12400c288020510042528204c00854a001a0c006404131001c60203186018400186001448c02444088cc12400c28808014810288100515ec00584849210620320c022180080b1f90011ed000368230488182410c12020c28206140401032000830020a0008280020a),
  (0x68c54a8c570a531c2828283808080808080ff, 0x600321804888111904092009190c2880801480650c0318c02b1101a4240c06205e046012430090801c0c0038c040630c03080030c0028960111300908400a40091945084b908080b80c96021100290604440234408144019c401a4258044482049030188178100286400919008d10038186012430091001448016483022210051000c3020504800c404c30006060080a4040520102672d0006141030a02000830020a0008280020a),
  (0x68c54a8c570a929c2828283808080808080ff, 0x39880030a0818501611103088218440400414000418008280020a),
  (0x68c54a8c570b119c2828283808080808080ff, 0x92304a4218721040a1419040988204c0048c8038180a522c2244388483e4102ca504f508018048862424c0064c024860121020318007188204c0048c8038180d84000289008511c424070b0002129601213009201018c0202c0085081b0804088c3009100144803818312128204c0201c0100e06012220446601212500a470b0002129001448038180d050010a1200313e4103f2101001860c288020510312128204c60124300908007180091900703000a2470980410c2040631e52000a4324b28224843000a2401c0c009190406308014870302200520c0889c42040030c3009110223020510200a2fd000fa9001c420830a08185010360801b0200d80800414000418008280020a),
  (0x68c54a8c570b129a2828283808080808080ff, 0x7250006141030a02000830020a0008280020a),
  (0x68c54a8c570b13192828283808080808080ff, 0x120c46018220446006860190300286440062010948c030980490c0242001c60203180030c0028940034100189804848204c4d40480164860122001860c4848c024830a2008144024188034300c81801432200310084a4601840038c601243009081018c00186001448c02444088c1851010029020510200a20320c019030811188208c10849008d0b009098049018510400340205104088c41046008d0b009098049018510400340801481028810051005492520a06012430091010948006180640c0320c01016004099ce400c32200c2820614040103200414000418008280020a),
  (0x68c54a8c570b14962828283808080808080ff, 0xc2808014440180c0020a0020a00020c0020a),
  (0x68c54a8c570c560e2828283808080808080ff, 0x8104c002c90c0248601220541802a0600609801c240252460130060444017040018620031020510c4144381811c2210180640a818202580406300061860122204460070c0060980a830c024201292061140400a440062040a2040145c8480fa040fd0407f8003000d04006210029250064e41040601903a82300909000d0400621012c01806460122204466012102051010282e42407d0207e8203fc00100186008163009803022200b8208028800618800c440062040a2020504e410460032180490c02440a86006019200310401441028208144390410180640030c0102c7f00041509004a480203172d003d880183410185040c280800a240140c00083001050010500020a),
  (0x68c54a8c570c960d2828283808080808080ff, 0x39880060122185040c280800618012120020a0020a00020c0020a),
  (0x68c54a8c570d148e2828283808080808080ff, 0xe4202180490c024400b2400b82000c330090902092071300109881b01804262019a20280c99084902092e4202180490c024400b2400b82000c31001884088c0213160121100188c8424e42103001900384860124300910070c06144003348a4218721080684840a03200e18000c30c02444088cc02422003104014403348a4218721080684840a03200e18000c30c02444088cc02422003102051010282fa080e012408111804262c024220031190849c8420600326012406144010288021316012430090830a204006210029020510200a200e12180490c02440c830f8240f21203e810204848024240095080909002052fe000fd40079a801ea400185040c280800a240140c000830020a0008280020a),
  (0x68c54a8c570d150d2828283808080808080ff, 0x1ca400300916091030482182404185040c2808006180121200414000418008280020a),
  (0x68c54a8c668b14992828283808080808080ff, 0xa10186012430091018908016480030c0051148c08a288309440cc10a11c2410c2224c0064ca208651011b10080444c018311420900c430062120038c000c3000a2460122284060068481b4100c81804430006848080b000a22044240081481f4000103200414000418008280020a),
  (0x68c54a8c670a529c2828283808080808080ff, 0x401446018200186180488030600181800511142030401441008c00414000418008280020a),
  (0x68c54a8c670b12992828283808080808080ff, 0x802888014801a1200511142030c02449210ce402272030390881c8410e421065120208130200a20804601e8201f04002248011210188600f4100f84003d04021190050c40c860c022830019300888062180038c000c3000a2460122284121420301903009062011210101601f40001032004140010500020c0020a),
  (0x68c54a8c670c560d2828283808080808080ff, 0x6291005c0800a259240896011649011c8208e41200540c01e8200f4040fa0007c080060c81506000a22284061804880061801212000830020a0008280020a),
  (0x68c54a8c670d148d2828283808080808080ff, 0x200a22844408028820119fc0016a0060320c00306400a22284061804880061801212000830020a0008280020a),
  (0x68c54a8c968a531c2828283808080808080ff, 0xc0c010148110c0040520102665104328a0114012004140010500020c0020a),
  (0x68c54a8c968a929c2828283808080808080ff, 0x5504611103088218440400414000418008280020a),
  (0x68c54a8c968b119c2828283808080808080ff, 0xd80800414000418008280020a),
  (0x68c54a8c968b129a2828283808080808080ff, 0xaa0800414000418008280020a),
  (0x68c54a8c968b13192828283808080808080ff, 0x54120320600343001a1201026022180084a58644028a881c5400e22040641803206001c600061800512300920c4088620240103200414000418008280020a),
  (0x68c54a8c968b14962828283808080808080ff, 0x10018980484890481042310018810092c02220070c0038300904c03124032060080b000512c0222022120040a58048489048106220415100205210541040249001898048489048106220040a4800c4100515360230088809344382821c14432480861a081801928058993040c90448b00c24850924a04c900c06e0402419003831804440640c008148110c00884803109186480c024401c3020846082a08c03040c830c204624940860064601840028961103380849804842005261023380848925020028960121080148100928b1080188480061992410c9280448048014440180c004140010500020c0020a),
  (0x68c54a8c968c560e2828283808080808080ff, 0x4006224151060064e414000e1860c122041304088c2025860121041510601a00540c03090802e08400a404424010189001881009202031022180040b1f4081e5804390480c024411388301c4390409c82418108cc1a020070c30090934012075080c00c8c03080886081064008948068a001c24c024244014860064601848006800816011090040624006203280820125f408010544040248801480030cfe000f51403e8801834100650403288000a240140c0020a0020a00020c0020a),
  (0x68c54a8c968c960d2828283808080808080ff, 0x5d0444c049c8208e4120e22021804880061801212004140010500020c0020a),
  (0x68c54a8c9709929c2828283808080808080ff, 0x28058989019c8410700a200a188c02493b01004c300185100303006144031824ec040c024801818040385ec004044840807000c18180492760200630401121010133f0101f8400e6a001804880c604063080020a0020a00020c0020a),
  (0x68c54a8c970b12962828283808080808080ff, 0x2248400620201c30088800512c02424e00882c51003162180196012104151001b022084618048820b2000512c0222006c2000a258048400186040a6390821142900b14802a0c81542406212010a6006c20006184108c06424006c08415106012200186180490c030938012c024860121000a24062184006200c5890018802862e4030019830415119058000d81104230c0244601240018660121390841c84108a148040a6208130062180640c0201c100188022480112104024bf4003be001082c8006c200360400512482a24102601d0440ea0202226601110700c420a8801431008909001883806210544200310050c4022420202c0ea08820530062180640c04024819061380228a14864050a0813116042608265210c3908400660cc0248601213908806130410544180610c024830032018b1006c0882118601220640c104230c02446012400d84006c08c030830032014310e0188415100c818010a600853003610400a400186040a60062c4102981054400a188032444108c3009118049019030400a406418058a40150640aa12031090085301906001b0820052000c300c43060124200524a018a70084601849c0096012430090800512400620416400361001b0200289241512081300e8220750101113300888040581c031082a2100188800c40202c00a18875044102980310c03206080148080704006200892004484200a2fc0407e1000014440180c0020a000418010500020a),
  (0x68c54a8c970d128e2828283808080808080ff, 0x1a82000a240140c0020a0020a00020c0020a),
  (0x68c54a8c970d130d2828283808080808080ff, 0x8111800b24105440320c0180b00680c010260121210018804860010260201c3e03001128818019180610c03404088c089440c00c8415100c830034061804900409804848400620121800409808070010260121210018804860010260201c1f0209f8100968114f400820d18112889c011180610c024938012c024208028800a25000d0200520081300909004860024240201c01b4040d82218d01002888811184088c06c090081300909002344400620121800409808070f6010fb8007f800231a02630060060c81906000a220340600813009090023440051101a033009200c8304006201218004098080707c0827e04002291801704968114f400a7004460184300924e004b0090800512080497e0203f0801ce040e720018048800618012120020a000418010500020a),
  (0x68c54a8ca68a529c2828283808080808080ff, 0xaa080020a0020a00020c0020a),
  (0x68c54a8ca68b12992828283808080808080ff, 0xaa08c8240641043208080103200414000418008280020a),
  (0x68c54a8ca68c560d2828283808080808080ff, 0xfa00300910328201944190480c820864101000618012120020a0020a00020c0020a),
  (0x68c54a8ca70d128d2828283808080808080ff, 0xd41190480c820864101000618012120020a0020a00020c0020a),
  (0x68c54a8cc64c560d2828283808080808080ff, 0xec10030091030488006180121200414000418008280020a),
  (0x68c54a8cc68a519c2828283808080808080ff, 0xc180060600303008860044247e8007f2003fc0019e8080f68027a400e210418d04018448080a402142c32206194000ca080650200414000418008280020a),
  (0x68c54a8cc68a529a2828283808080808080ff, 0xaa0800414000418008280020a),
  (0x68c54a8cc68a53192828283808080808080ff, 0x100982005204026040145f0481c92407e0204f304279a01fd000810148110c004052010265e6007f20037d001ed2000f68027a40001032000830020a0008280020a),
  (0x68c54a8cc68a92992828283808080808080ff, 0xaa08c2220611043088080103200414000418008280020a),
  (0x68c54a8cc68b11992828283808080808080ff, 0xd212644122510306242431a100038c000c3000a24e2120fc010fe8007f20020da0871082651042280300103200414000418008280020a),
  (0x68c54a8cc68b14932828283808080808080ff, 0x2052514090308c00402604014580484fc040fe8007f8003dc400ca2086510122c4200621230882184408006180112200414000418008280020a),
  (0x68c54a8cc68c548e2828283808080808080ff, 0x4026304b006018400e18082a230090810098300d0645203f010393500d328060940bb2010065227209018048a4c02582482300c103884904b098258003019390600c03098048410541032088080c5804c0c02220070c01109001c24c02604003410018820a8206501022120040a4060320804c645203f01039100c810490180c820524100981005110029000619fa001fc800ff0007b2801914100650403288000a240140c00414000418008280020a),
  (0x68c54a8cc68c550d2828283808080808080ff, 0x184840884802031001449c8300200a20804c4900c863404e410449206719403b4011fa001ed2000f680063410e4120300910328201944182440c1208609010006180121200414000418008280020a),
  (0x68c54a8cc68c948d2828283808080808080ff, 0x286065110c388820005128980c69840a4406431830664020060c8190880c824bcc00fe4004064840205201029310113f4003fc0011dd00330032760213b20018d0444c04b88808e410472090180488006180121200414000418008280020a),
  (0x68c54a8cc709519c2828283808080808080ff, 0x6302000830020a0008280020a),
  (0x68c54a8cc70992992828283808080808080ff, 0x3710107704129012ca2020c484863420063049d8080ee802770006012430091018c080c61001032000830020a0008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26130000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x68c54a8cc70a52962828283808080808080ff, 0xdf000f65000014440180c00414000418008280020a),
  (0x68c54a8cc70b12932828283808080808080ff, 0x100e00c83006430450240100e0100984a2064700c390901484308b104651010205240c8308a0480402610018861180040380320c0190c11409004038040260c2300400a420446082a2001444800c4100510201c0080b000512e42200085300449002242fd00081884bb880194410308821844080061801122000830020a0008280020a),
  (0x68c54a8cc70c528e2828283808080808080ff, 0x3b2801914100350401a80800a240140c000830020a0008280020a),
  (0x68c54a8cc70c530d2828283808080808080ff, 0x3b480031a087209018048800618012120020a0020a00020c0020a),
  (0x68c54a8cc70c928d2828283808080808080ff, 0xe62001804880061801212000830020a0008280020a),
  (0x68c54a8cc70d118d2828283808080808080ff, 0xfe000df4007d4801dc4009e8080f68027b00031a0871082180488006180121200414000418008280020a),
  (0x68c5522c370c551c2828283808080808080ff, 0x3050460910304821824040020a000418010500020a),
  (0x68c5522c370c561a2828283808080808080ff, 0x60a08001050010500020c00828),
  (0x68c5522c370c949c2828283808080808080ff, 0x60a08001050010500020c00828),
  (0x68c5522c370c96192828283808080808080ff, 0xc1410010320020a0020a00020c0020a),
  (0x68c5522c370d149a2828283808080808080ff, 0x60a0800414000418008280020a),
  (0x68c5522c370d15192828283808080808080ff, 0x30302c122060904304808010320020a000418010500020a),
  (0x68c55234370c549c2828283808080808080ff, 0x3818410b00038c0129200948404062c022240824880544800c400289100a880381804a60005110211914009800718c0222001448082c80e060020311042c10018902092a480c012533ae003de001a78082494132482001c24208580129200948404062c022240824924a08402a240062001449202880406204c24100a880381804a60005110211901c0c00255004c2420031124a099244081049001c630088800512a4818250489400980205230406249412041240603202524012908080c4a004c2015120031013090a004c010297a40229301149030c92081042c0c10180183000c0c182c2060610101822045024941082160408a0810490129080e4240f2100701801292204124060320252401290809485804c00051100703124a04900c2009197a0223d2010a004cc92080c0a2081110402a2a4c0452406292060408a02044400703300889804c049281240510811404088800e06601113009800051220949280130080c40406204c2418203124a08402a220450408248606114901850026182030130900e06002031006060030600846484070104260038180984807030601302001a00254481049001c63008880051200c0c5240c0c1610402a230406102281282440e060025240380c204124410b000e060048c81309180444c024860114000a2401830a480c182030605104088818086280130040a4101821004603e80124a200e01204232100a88130c00e060012a80129210018892504c922040824800e3180444002895240c0c101809860480a20381800949180450c0222200310821606080c00919007033009200183000c0c25028a9304094122305840c0c2020304408a0042324203808213001c0c04c30601302001a00254481049001c63008880051200c0c5240c0c1610941224a0910c0a20602189250200289601112041243028820151021192101c04109800e060261201c0c1804c0800680095120412400718c0222001448030314903030584100a892824502092020b21042c0038180e060009190261200949180444c024860114000a2401830a480c0c0a20602180e02230406250488c10183028820444102280108c9080e02084c007030130900e060c026040034004a89020920038c60111000a2401818a4818182c20805446080c204502504881c0c004a48070184082488216001c0c009190261230088980490c02280014480306149018304060c0a20811103010c0700904060840118a004c07021649400606043030400414000418008280020a),
  (0x68c55234370c56192828283808080808080ff, 0x2a120080c4040620102c3aa02344821ee001f520053e0029e0214a01807c1003e800c10180a818068110c0c086060801032001050010500020c00828),
  (0x68c55234370d14992828283808080808080ff, 0x104a48c1610402a2181842003108114010182a64040c2490e160192090201516492030088902092492820054912028804262c0248601300805454c808720440c2490e16019209022064100a8b2490180444810492494112028801f1005a8801c908e160192090c9060110383249010209249282420380108c8402a20038c0054901981800512181441022208252410182100461820301903001a1800d09012182001a1000d020444102283d8080a004c3040602c140180b001a1200511012120040a592500058090c0c08606080103200414000418008280020a),
  (0x68c55234570c549a2828283808080808080ff, 0x50a08001050010500020c00828),
  (0x68c55234570c55192828283808080808080ff, 0xa1410010320020a0020a00020c0020a),
  (0x68c55234570c94992828283808080808080ff, 0xa14100103200414000418008280020a),
  (0x68c5524c368c551c2828283808080808080ff, 0x6c9000184840ca20065040c141011090040621828160910304821824040020a000418010500020a),
  (0x68c5524c368c561a2828283808080808080ff, 0xf3800ed42016aa00301121004904060b60901b0500182820c1408194100ca20000830020a0008280020a),
  (0x68c5524c368c949c2828283808080808080ff, 0xd920048804860a083050200414000418008280020a),
  (0x68c5524c368c96192828283808080808080ff, 0x1a120051103209015030301122045008024820305b0480d82800c141060a040103200414000418008280020a),
  (0x68c5524c370c531c2828283808080808080ff, 0x81140408882045000606003061de001fb0008c04484012410182d82406c140060a083050200414000418008280020a),
  (0x68c5524c370c56162828283808080808080ff, 0x1aa501824180750160903128248608320601902a0c02051860a122084602f040178104088800d84006c0add000301121004904060b60901b0500182820c1408014440180c00414000418008280020a),
  (0x68c5524c370c929c2828283808080808080ff, 0x30600181820444000c310018802242c62200c04484012410182d82406c140060a083050200414000418008280020a),
  (0x68c5524c370d119c2828283808080808080ff, 0x92104000830020a0008280020a),
  (0x68c5524c370d129a2828283808080808080ff, 0x1a82060a08305020020a000418010500020a),
  (0x68c5524c370d13192828283808080808080ff, 0x2c9080544900c20814601098802a480030c00511006860120a5200520640c01a031001880486020151040a300061801a18f68009b4809a814542c0c500a97381018414806c18e74005b6000622445092400a92532082990200d812480610321401903004860024240028880d0198240c9482848014804098301122045008024820305b0480d82800c141060a040103200414000418008280020a),
  (0x68c5524c370d14962828283808080808080ff, 0x36480122012182820c1408014440180c00414000418008280020a),
  (0x68c5524c370d16132828283808080808080ff, 0x29d00051b00d806000894a400a40e81000d84006c0860224800c41004910228020305b0480d828003a1001d0400e808182820c1408006180112200414000418008280020a),
  (0x68c5524c370d188e2828283808080808080ff, 0x305020350401a88000a240140c00414000418008280020a),
  (0x68c5524c370d190d2828283808080808080ff, 0x3130210941040a3060224200922044404060b60901b0500182820c1408006180121200414000418008280020a),
  (0x68c5524c568c551a2828283808080808080ff, 0x2850460910304821824040020a000418010500020a),
  (0x68c5524c568c949a2828283808080808080ff, 0x50a0800414000418008280020a),
  (0x68c5524c568c95192828283808080808080ff, 0xa1410010320020a0020a00020c0020a),
  (0x68c5524c570c531a2828283808080808080ff, 0x50a0800414000418008280020a),
  (0x68c5524c570c55162828283808080808080ff, 0x142820014440180c000830020a0008280020a),
  (0x68c5524c570c919c2828283808080808080ff, 0x50a0800414000418008280020a),
  (0x68c5524c570c929a2828283808080808080ff, 0x285040350801a8200d40400414000418008280020a),
  (0x68c5524c570c93192828283808080808080ff, 0xa1410010320020a0020a00020c0020a),
  (0x68c5524c570c94962828283808080808080ff, 0x142820014440180c00414000418008280020a),
  (0x68c5524c570c96132828283808080808080ff, 0x142820006180112200414000418008280020a),
  (0x68c5524c570c988e2828283808080808080ff, 0x14282000a240140c00414000418008280020a),
  (0x68c5524c570d119a2828283808080808080ff, 0x50a08000830020a0008280020a),
  (0x68c5524c570d15132828283808080808080ff, 0xa141182440c120860901000618011220020a0020a00020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x68c5524c668c549a2828283808080808080ff, 0x3831804842045004023040125f1081f8a00fe4007ea002a7102512816410334e801a2410d1280488048194100ca2000414000418008280020a),
  (0x68c5524c668c55192828283808080808080ff, 0xc2424210a200d0c142030034242009220450080248201192501251282689400194100ca20c1220609043048080103200414000418008280020a),
  (0x68c5524c668c94992828283808080808080ff, 0x548800a258044491028002888040a40884801029010191b8041a2410d128037200244024010320020a000418010500020a),
  (0x68c5524c670c519c2828283808080808080ff, 0x303020092204500802482011802144d70206b900164a09a250000414000418008280020a),
  (0x68c5524c670c529a2828283808080808080ff, 0x3e2103f2081fd000fcc007ec003ad400c4a081420300d41006a0200414000418008280020a),
  (0x68c5524c670c53192828283808080808080ff, 0x80c45080c20151000c300144401a184904208024881140200920804649408a400a404062010267b4007dc0032d010c9202034089240180103200414000418008280020a),
  (0x68c5524c670c54962828283808080808080ff, 0x146020014440180c004140010500020c0020a),
  (0x68c5524c670c56132828283808080808080ff, 0x10018804062002890201c100188020580540c0802488114020092080461468200061801122004140010500020c0020a),
  (0x68c5524c670c92992828283808080808080ff, 0x4829601212400a4210a200d0c00549002a4400b2406212000c3100188402a228406002888c2424015240482963101060c3180484900290c1c104214401a1828406006848207080030c020326310101a2c030618d00e0601212400a43070406212024148082c4210a2400e1006860a101801a12081c2000c30080c802242011247d800440124408a01004904023318880010320020a0020a00020c0020a),
  (0x68c5524c670c988d2828283808080808080ff, 0x40e1040124408a010049040233188803130218b800184880061801212004140010500020c0020a),
  (0x68c5524c670d11992828283808080808080ff, 0x30909142c212421801524a641053204299011a20826a404100a8b44900210a200d0c142030034240071800186001449043082009220450080248201192b410d5a002c941344a000103200414000418008280020a),
  (0x68c5524c670d14932828283808080808080ff, 0x1b020051153208344821a250028d04488048006180112200414000418008280020a),
  (0x68c55254368c549c2828283808080808080ff, 0x1828268120340821a040400414000418008280020a),
  (0x68c55254368c56192828283808080808080ff, 0x30504d0240681043408080103200414000418008280020a),
  (0x68c55254370c529c2828283808080808080ff, 0x60a09a0480d02086810100d41006a0200414000418008280020a),
  (0x68c55254370d12992828283808080808080ff, 0x30504d0240681043408080103200414000418008280020a),
  (0x68c55254370d188d2828283808080808080ff, 0xc1410006180121200414000418008280020a),
  (0x68c55254568c549a2828283808080808080ff, 0x50a0800414000418008280020a),
  (0x68c55254568c55192828283808080808080ff, 0x3448000103200414000418008280020a),
  (0x68c55254568c94992828283808080808080ff, 0xa14100103200414000418008280020a),
  (0x68c55254570c519c2828283808080808080ff, 0x50a0800414000418008280020a),
  (0x68c55254570c529a2828283808080808080ff, 0x50a0800414000418008280020a),
  (0x68c55254570c53192828283808080808080ff, 0xa1410010320020a0020a00020c0020a),
  (0x68c55254570c54962828283808080808080ff, 0x142820014440180c0020a0020a00020c0020a),
  (0x68c55254570c56132828283808080808080ff, 0x14282000618011220020a0020a00020c0020a),
  (0x68c55254570c92992828283808080808080ff, 0xa14100103200414000418008280020a),
  (0x68c55254570c988d2828283808080808080ff, 0x14282000618012120020a0020a00020c0020a),
  (0x68c55254570d11992828283808080808080ff, 0xa14100103200414000418008280020a),
  (0x68c55254570d14932828283808080808080ff, 0x14282000618011220020a0020a00020c0020a),
  (0x68c55254668c54992828283808080808080ff, 0x2ce007ee00106582536080006194f2009120914203144a0801522284060402308111000512182066894001f4000f2020381101c04b40901a0410d020203282019440010320020a0020a00020c0020a),
  (0x68c55254670c52992828283808080808080ff, 0x211a2a404c0c1c13403040b818100c92a029080544408a054212002c93d8043ee00100a9104023081110005121820673c0040061947202a780853e0001f0400fa00284060340880d41006a02d024068104340808010320020a0020a00020c0020a),
  (0x68c55254968c519c2828283808080808080ff, 0xd920068120340821a0404182820c1440194100ca2000414000418008280020a),
  (0x68c55254968c529a2828283808080808080ff, 0xea0000414000418008280020a),
  (0x68c55254968c53192828283808080808080ff, 0x14d8208a8115220600343006b04001865748001940401a120650102a0322a025b0500d0240681043408080ca08065100c141060a200103200414000418008280020a),
  (0x68c55254968c54962828283808080808080ff, 0x2240240ca080650168120340821a0404182820c1440014440180c00414000418008280020a),
  (0x68c55254968c56132828283808080808080ff, 0x191048c880ca71084500c81d4200d82406d80006c08032194ea00af10044884b60a000ca08065100c141060a21a0480d0208681010006180112200414000418008280020a),
  (0x68c55254968c92992828283808080808080ff, 0x55040c141060a20010320020a0020a00020c0020a),
  (0x68c55254968c988d2828283808080808080ff, 0xa24204424022120040c4408880804976c007bc0035b200ad80102a808040c40886004430030132b700153a00671024480c99904031302d2210005c1198048cc00c28d04146808030640aa02064066c14000c2440aa080551068120340821a0404182820c1440006180121200414000418008280020a),
  (0x68c55254970c52962828283808080808080ff, 0x350168120340821a0404182820c1440014440180c00414000418008280020a),
  (0x68c55254970d12932828283808080808080ff, 0x350468120340821a0404182820c1440006180112200414000418008280020a),
  (0x68c55264368c549a2828283808080808080ff, 0x1b3401cba00649400194100ca2000414000418008280020a),
  (0x68c55264368c55192828283808080808080ff, 0x2494130488182410c1202032820194400103200414000418008280020a),
  (0x68c55264368c94992828283808080808080ff, 0x164240225806412006848014440205204424008148080c937401cba0018682324a000103200414000418008280020a),
  (0x68c55264370c519c2828283808080808080ff, 0x9210400414000418008280020a),
  (0x68c55264370c529a2828283808080808080ff, 0x3e2103e9080f9040fe8007e6003f6001f4a006250400d41006a0200414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x68c55264370c53192828283808080808080ff, 0x80c5804c00051102b030110b06081800289102280203080ac0c0358402216003424007183040c00144a001a002348001861022802030420098f7000fe8004080c40204cf52001868201a0440103200414000418008280020a),
  (0x68c55264370c54962828283808080808080ff, 0x40130800c4012a8104230c1031804501004c03804ad101004a48012a224051300888800c4025210095408211860818c022808026009490041640701103804ad101002544480a2601111001880406200289006c0820308101822044424941004aa04108c3040c60114300888005121004c0129212028804a42010292003100361001b020102900144a001a0800c4204441022808114040888080c104061004aa04108c3040c60114300888005121004c012920082c801b0800d810105901c0c001b0800c911022208114092504480a20406088114040888080c1200310080c406a1200186649400014440180c00414000418008280020a),
  (0x68c55264370c56132828283808080808080ff, 0x40620102c7381069c0440e212512067b8004a2605ea400d1208001c624403000512060192544112a2046a808b50085aa000006180112200414000418008280020a),
  (0x68c55264370c92992828283808080808080ff, 0x641440d10909204c0442c012131202891552006a90631043188412005830d10641410120a40152400a91002c90006180c42400511007c43180a092304491816301800342401f10c6028248c11246058c06000592002888c103000512204440406102030420098001860101922a2c1b2410d020c630141282c030704480a10c1832440a40b85005c300330301a2c18c40406212024148082c40030c020320089080449173201bd800fcc006ee0026ba00b5c00186823188800103200414000418008280020a),
  (0x68c55264370c988d2828283808080808080ff, 0xc34118c4404b082018488006180121200414000418008280020a),
  (0x68c55264370d11992828283808080808080ff, 0x124208010320020a0020a00020c0020a),
  (0x68c55264370d14932828283808080808080ff, 0x408a0080c110222204124408a0080c1200312980c06081802430012120090900205249a825b00800361001b02b6400649400006180112200414000418008280020a),
  (0x68c55264570c519a2828283808080808080ff, 0x50a0800414000418008280020a),
  (0x68c55264570c55132828283808080808080ff, 0xa141182440c1208609010006180112200414000418008280020a),
  (0x68c55264570c91992828283808080808080ff, 0xa14100103200414000418008280020a),
  (0x68c55264570c94932828283808080808080ff, 0x14282000618011220020a0020a00020c0020a),
  (0x68c55264670c51992828283808080808080ff, 0x500a40051114209000a24610a295a08982060a01482029220151001c600061800512030911c3020608303040c20450184248e181168090b400c182060a10483040c1820c102280401301008c30d046c12001a04401032004140010500020c0020a),
  (0x68c55264670c54932828283808080808080ff, 0x1446120412404a480252100951300888500a400d81002888a1018600b04006248884809491804444006200814ad1041080b0c128820864b608118f40003a8203d4010a3080711228d01001448a2308500a400d81002888a1018600b00038c0c1c2100188025500702860114300888080704006200814820704007180028914461060830500a400d81002888a101860818101491c302060818408a000a191802c08054401b02081c41420304013000512204440c1030405241008cd8240146820006180112200414000418008280020a),
  (0x68c55264968c519a2828283808080808080ff, 0x4cb00c9240122903ac02d00303071006121681121d304070a0838508186090604240224cc022200851324880088482045010222020124800c4035810328080428808848020316c5047e2103f1401d9a00a4d411d3041680183040c3a4093e2103f1401f48106cd00526a09924101810c0c08480284801430b440401848881140100924006201848b008880214449a821c282324880088482045010222020124800c4492826c504766803f1081035810328080428808848020317c500460424014240018675c007ba003f5001cba00649400194100ca200020a0020a00020c0020a),
  (0x68c55264968c55132828283808080808080ff, 0x100928802901450818485000d040062608302200a405142181440309090018830290c10601022208114093504044241022808111010092400625b2802d104168808492820328080360408848002890101892ea0192500181090328201944182440c120860901000618011220020a0020a00020c0020a),
  (0x68c55264968c91992828283808080808080ff, 0x10a20085099904061a0800d090c08606042400a22b44045a00601904992404c9208480162200a406124010a100548b248800884800d090c08606042400a22b4404649013248812005888029022120124a401a121810c0c0848006198f04166012186820c1030cc820c92086810619901006062c92086110900342568808c9202649100c3410712108802902098819048007181810c0c0848006180051204430018490042840406403a82649400e34000103200414000418008280020a),
  (0x68c55264968c94932828283808080808080ff, 0x1b02005115a20232482192500890090c0848006180112200414000418008280020a),
  (0x68c55264970c51962828283808080808080ff, 0x49282601213008891e803cf400d72802b90417c8004f0814a2142d102168808c920801e8200f600408a0410c220031124a080224c0403820031020b081059003d80649200180640730418109081233009086083000289182060821184088808049012908080c402142010a27780040c2449250403d20012920094848218420852102281001884108c4006210222020125ba40149282649043bc002061229442801e900038602048c0601901292300888080700028948016082148408a003091006c2324820821840804910228081110800c44928201018809484061220203100850804289f8081fc2009c2843f800230212001861c28233c0819e400c928001cc08014440180c00414000418008280020a),
  (0x68c55264970c53132828283808080808080ff, 0x4062011a401018804099ee001fd000fa9003448080730203d800c08480061801122004140010500020c0020a),
  (0x68c55264970c92932828283808080808080ff, 0x1fa001c62200c08480061801122004140010500020c0020a),
  (0x68c55264970d11932828283808080808080ff, 0x7b000641820861124a0920058880290c086080544007183040c0201c1001880486002424008510042842048c0028904024881111f8081fc200ff0006d80119b400b6010006c20036056c800c92800c0848006180112200414000418008280020a),
  (0x68c55264a68c51992828283808080808080ff, 0x249410194100ca20c824064104320808010320020a0020a00020c0020a),
  (0x68c55264a68c54932828283808080808080ff, 0x810496403010018902092080c964030040130800c420444102281408980ca0200d81641100040a408848502260328080360590440044240101892ea0097102892094082480321820098180464490480286400512204440c103126a0922212c92800328201944190480c8208641010006180112200414000418008280020a),
  (0x68c55264a70c52932828283808080808080ff, 0x398101a8200d40590480c8208641010006180112200414000418008280020a),
  (0x68c5528c370a531c2828283808080808080ff, 0x80c20406092028994410c022260124185088410982044430a110581840c06205e04650243281804109800e06651200050c980444820490c0488c05044088810051040609001880986000c0c010148080a40204c4b282651400c141060a2000414000418008280020a),
  (0x68c5528c370a929c2828283808080808080ff, 0x128a0860a0830510611103088218440400414000418008280020a),
  (0x68c5528c370b119c2828283808080808080ff, 0x248410c141060a200020a0020a00020c0020a),
  (0x68c5528c370b129a2828283808080808080ff, 0xf8840fc8207f4003f3001e6a00625040c141060a200020a0020a00020c0020a),
  (0x68c5528c370b13192828283808080808080ff, 0x39c081ce400c3220182820c14400103200414000418008280020a),
  (0x68c5528c370b14962828283808080808080ff, 0x4928261103014a4512412492816490129902192410050190320600c4300051266a0203a8400c4245120c189810c048924a098440c0529144904924a0592410c92020280c819030301220310c006c22990200051266a0203a840626040621200186649400e260071a0030504182808014440180c00414000418008280020a),
  (0x68c5528c370c560e2828283808080808080ff, 0x225310209840062080288401441028cc022200c13002e0801c245a0c02003102030810492e5c0001292018a440a86005424044a6204130800c410051080288205198044401826005c10038498bc000543001292017820800c40824920031020308101820629102a0602030440888fe00081018920288040620102c0c04881509004a480540c0300c9682083043218091240511202883012230141200312001a09014418091180a0a001a010182080c2102222001a0800c4400620129086160460a02204440406104014402058fe000844a48038494a8400423240826300888104920102c0300c8082c80a86005424240510616040416408249007092001a1ce041185810300c8082c81049200e124003401d4800a8481858102a060180640416400e1204124a001a1000d008949007090209240205806019010590616040c032020b200709020925000d0324304003402252401c240824900816018064041640629102a1239e0020846480068240511001880807008249012920108c80a8600542424051061604041640824924051003849000d0480a200816018064104920252402f013dc0020a848480a2007092001a008464400620201c02092404a480423202a1801509090144400627d02079e002b410437500005c0b96080800c4301410c04890018810184080c11022210018840888080c208028bf8002040620018672d00168205834103050418288000a240140c00414000418008280020a),
  (0x68c5528c370c960d2828283808080808080ff, 0x1ce040e7200631101682083012230504182880006180121200414000418008280020a),
  (0x68c5528c370d148e2828283808080808080ff, 0xc082660111224825924103050100814b020998044489209649040c140402052c082660111224825924103050100814802e0801702cb804f3410326091ae041d7200fb800414a45cd0085928100950b00888901440102901218009091b34011809101218189018440c8066120a82482253011292a6410532040140c54c808185811c2c0324821804448104900709020924602824006201218120289000d018091102220090c00484801029200313dc00230b023050110222040145b340159281044a63248200a032e680464c22124a0401c24c92404082486024460282204440802882030410184001866e900126a09925003050418288000a240140c004140010500020c0020a),
  (0x68c5528c370d150d2828283808080808080ff, 0x925041809160910304821824043050418288000618012120020a000418010500020a),
  (0x68c5528c570a531a2828283808080808080ff, 0x70a0000414000418008280020a),
  (0x68c5528c570a919c2828283808080808080ff, 0x70a000020a0020a00020c0020a),
  (0x68c5528c570a929a2828283808080808080ff, 0x70a000020a0020a00020c0020a),
  (0x68c5528c570a93192828283808080808080ff, 0xe14000103200414000418008280020a),
  (0x68c5528c570a94962828283808080808080ff, 0x1c2800014440180c000830020a0008280020a),
  (0x68c5528c570b119a2828283808080808080ff, 0x70a0000414000418008280020a),
  (0x68c5528c570b15132828283808080808080ff, 0x1c280000618011220020a0020a00020c0020a),
  (0x68c5528c570c550e2828283808080808080ff, 0x1c280000a240140c0020a0020a00020c0020a),
  (0x68c5528c570c948e2828283808080808080ff, 0x1c280000a240140c00414000418008280020a),
  (0x68c5528c570c950d2828283808080808080ff, 0x1c2800006180121200414000418008280020a),
  (0x68c5528c670a519c2828283808080808080ff, 0x6b81035c800061120202900850b0c88186500305041828800ca080650200414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21030000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x68c5528c670a529a2828283808080808080ff, 0x142030c05041008c2044404023081110200a228406180a08201184088808046102220401440621200a120050c3f4003f3001d6a00625040c141060a2000414000418008280020a),
  (0x68c5528c670a53192828283808080808080ff, 0xc05041008c20444102220401459241001432182808a101801a1892821248110080a404052010264b4043248080d01249006182820c14400103200414000418008280020a),
  (0x68c5528c670a92992828283808080808080ff, 0x301410402308111040888100513ca803e400670302fd000dac008c242460a02284065ae0030888184410c2202182820c14400103200414000418008280020a),
  (0x68c5528c670b11992828283808080808080ff, 0x142030c05041008c2044404023100188408881005100144804288200a220450142030c0504408881005104023000618021420202c182820c144001032004140010500020c0020a),
  (0x68c5528c670b14932828283808080808080ff, 0xe340006212305041828800061801122004140010500020c0020a),
  (0x68c5528c670c548e2828283808080808080ff, 0xc05041008c2044410222040144935043050108028881140408a020444040233d900230b02acc0424d4124d4056ca00b6410182808a1019ee001d72004b800b228092e0403050418288000a240140c004140010500020c0020a),
  (0x68c5528c670c550d2828283808080808080ff, 0x3d8042f4a00520917b4006ca4046da0036c105b4008c14045080cb6c006091030482182404305041828800061801212004140010500020c0020a),
  (0x68c5528c670c948d2828283808080808080ff, 0x6b81035c8018c440305041828800061801212004140010500020c0020a),
  (0x68c5528c968c550e2828283808080808080ff, 0xd94000ca080442460910304821824043050418288000a240140c0020a0020a00020c0020a),
  (0x68c5528c968c948e2828283808080808080ff, 0x2052c08260221235c083ae401f7000e9d0079a011b64004928164904324a01120123050418288000a240140c00414000418008280020a),
  (0x68c5528c968c950d2828283808080808080ff, 0x40062200310811101009249282738102f2400cc0448920924941002e04005128802924851124288005121801929051199010cc00c520b0010588080c91005204430022120e340071202c928060910304821824043050418288000618012120020a0020a00020c0020a),
  (0x68c5528c9709919c2828283808080808080ff, 0x10228081110a2062420461828088111010092040380060c00303009860dd020018c20042840183004c300201c2001a001a1230501040248e2500408884928100144b00909ba0024204618280881110200a2fc040fe8007f200202142020266e9000e340192500305041828800c6040630400414000418008280020a),
  (0x68c5528c9709929a2828283808080808080ff, 0xfd000f350037280189410305041828800c6040630800414000418008280020a),
  (0x68c5528c970a53162828283808080808080ff, 0x2003130090810584082c845024082118800c42044404024bf8002bc1020603172901003605cb4004a2814f010300888040520202900813378800c300c9e00865104328a011401230504182808014440180c004140010500020c0020a),
  (0x68c5528c970a92962828283808080808080ff, 0x2f500094504ca280611103088218440430504182808014440180c0020a0020a00020c0020a),
  (0x68c5528c970b11962828283808080808080ff, 0x19e401fd000ff0007748019250030504182808014440180c00414000418008280020a),
  (0x68c5528c970b13132828283808080808080ff, 0x7381039c80186440305041828800061801122004140010500020c0020a),
  (0x68c5528c970c530e2828283808080808080ff, 0xa5c045b2802d90417c8003050102e03278005834043050418288000a240140c004140010500020c0020a),
  (0x68c5528c970c928e2828283808080808080ff, 0x406400b82005c08044918c4403050418288000a240140c004140010500020c0020a),
  (0x68c5528c970c930d2828283808080808080ff, 0x7381001884808070630220310c002e0400512e7200631100e340071202305041828800061801212004140010500020c0020a),
  (0x68c5528c970d118e2828283808080808080ff, 0x374801925003050418288000a240140c0020a0020a00020c0020a),
  (0x68c5528ca68c550d2828283808080808080ff, 0x64900000618012120020a0020a00020c0020a),
  (0x68c5528ca68c948d2828283808080808080ff, 0x810490060c806484480c806412180a08080c9000d00102940034100189f4081fe000fd800720180800c402032008148110c00884849282102221981080c80c05d016d82012ca4001832664107502200ca45134188920924941002e0460a022044400144840145b6400c928064120320821904043050418288000618012120020a0020a00020c0020a),
  (0x68c5528ca709519c2828283808080808080ff, 0x18c08c141060a200020a0020a00020c0020a),
  (0x68c5528ca70992992828283808080808080ff, 0x1ae08003e05140984204600684840144408a000a9100144ac6405f802135c101ae80062245fa001f5800fb8007b88016b800c8240641043208080630203184182820c14400103200414000418008280020a),
  (0x68c5528ca70a52962828283808080808080ff, 0x93501186c02910312e8205e810af440608125f80814ca0645104a4d40401b0800186522061c6240e30244ca06261092288240621200e0c0070c000a24d9404974012514108211840888cc2104202c2d504061304a440c000c324d404062125198165100803831144126c8060be80778100d940497401251410036044108c2044400144840145ea801f7000fe8007d6003bc400ca280641203208219040430504182808014440180c0020a0020a00020c0020a),
  (0x68c5528ca70b12932828283808080808080ff, 0x89212881904098108c16403010018809462508a2006c08c1404a11420310c03206004485062900541900a18900384315024a2064610c0c3049040c8108c1640300c0504800c40423203a84003610022480310c01884804299dc080064183ae004c05040143204038180a0800a244088818858251030c2701040980310c0320600889801432108c2019c2300a849440c8204c018860190300444c04a31750a041d085f80813cc1080a18b208800807001121008909001880c83000d811828088111000512100517b8007f4003eb001ee20064120320821904043050418288000618011220020a0020a00020c0020a),
  (0x68c5528ca70c528e2828283808080808080ff, 0x66a0003504180a084014406a022044464120320821904043050418288000a240140c0020a0020a00020c0020a),
  (0x68c5528ca70c530d2828283808080808080ff, 0x5618208e1002e0400512b29015b480230861900c0800681022200d60403452011a1208e123086001832c806040034009484017023050100144881110200a201026008130080c5da400b6c00641203208219040430504182880006180121200414000418008280020a),
  (0x68c5528ca70c928d2828283808080808080ff, 0xce20064120320821904043050418288000618012120020a0020a00020c0020a),
  (0x68c5528ca70d118d2828283808080808080ff, 0x4928264120320821904043050418288000618012120020a0020a00020c0020a),
  (0x68c5528cc709519a2828283808080808080ff, 0x630200414000418008280020a),
  (0x68c5528cc70991992828283808080808080ff, 0xe340060a0830510018c080c6080103200414000418008280020a),
  (0x68c5528cc70a51962828283808080808080ff, 0xd70206b9003b28005140c28e04018448080a402142c3220619400c141060a0203282019408014440180c00414000418008280020a),
  (0x68c5528cc70a53132828283808080808080ff, 0x6790077c003da4003050418288000618011220020a0020a00020c0020a),
  (0x68c5528cc70a92932828283808080808080ff, 0x7e8006e54000d504bd100611103088218440430504182880006180112200414000418008280020a),
  (0x68c5528cc70b11932828283808080808080ff, 0x807030141080288c140400512204447e0204b90109440ca6030184c08b9010042528a02845006000e3060a020202c001448100e002142010a27f0007b8801944105188228c40ab80215c8003050418288000618011220020a0020a00020c0020a),
  (0x68c5528cc70c518e2828283808080808080ff, 0x948404062010a1012908080c402142400626e9004f9041ee001d702001ac08a1030608221005110228104308200a2204500402600c244408a0100d2007090048a4608224006208028881140821848006801292100188200a20804c102223f0102a4124952097640230209910058fc010ee9004080c403258d5a008201c0100e006122f7000ff00075c0815805028418142060c124860a026cc045b2083b20100c052530826b81000c24404a4802031008508042880030cd720076500322820a61023050418288000a240140c00414000418008280020a),
  (0x68c5528cc70c918d2828283808080808080ff, 0x71a00305041828800061801212000830020a0008280020a),
  (0x68c55294370a529c2828283808080808080ff, 0x8533009098044400186102280203040123200e060014480429810182005115240c081110410b02084c55c806be003d7001a48480048c80381800a220814641024a9211030122010a60c0488205180030c00511040610203040123200e060c0488042981018200511182c100429800a22001861022802030440888f481012e82124604c084c94218382110c101949030a4c1045104b508080c032304122514132882010184080c1240511202886082418091182030805440214c080c110228001444098604a282130a4862e200f202381410c5c129e0816941003d0453c0229212060824014b20c049062e2071610a4848524060130c060824060196a03035080994090ca0606512032880980444820490406090018806212009190070302092400a220814624051300908101844a28265120300921a84403041218203082130408884a2821022808111001c0ca484801e8229203060824060316a101328121940c0ca2406510130088904092080c12003100c4240986001121008920e0504a844404232040a306024949030a48445260200381807a0207c0403e8001f040945100601941024802464080702085860111000a244109806019040a32081240123220858601110100e0005122084c0261801806430124e7020f3c00413091de001204440085329e020300a22045000288a08125080b0081460048c86024440888010a6018848130900807025d041820329206149820d42020300c8c104894504480a204060928a0801c2400e06104260c104800b24060194183200ce049220c1858203c808130c030122d40606a101128a0594410204440085300c42490144800686512032880800512c022241024820304800c4011240101480384994480c022241024820304800c42084c102220038480051200e06002c90811100030c381411c0c08e243149090d42025240632818194480c022241024820304200a4ca22060111000a2490144389091c0c080449002242ef000da5041d3040945045003265104020308101820112160111208124402a22045004060840149de00103d0453c08293040945040038c000c3000a2430124011240089080c424098604a282026181202880214c080c1007090130c090144010a64003402092400512c022241024820304800c42084c1022200384801c0c04c302405108213040888010a64003402092400512c022241024820304200a4ef000ba608128a0994410a3901524180e0605a8440a4c102514132888000718010a660111000618005121809253c040044900405230412006060030619450000414000418008280020a),
  (0x68c55294370b12992828283808080808080ff, 0x20d3031490c024804124b508409220c080c1040a32ae4035f001a604818209320a089210c080c204060860249cf0018204c03e0800f410062180834c248830629201028c0059251c8081981980490082494a548124219d7001af800ea1010190314b022a604801e822081300f820a780818209060248101820051110222124419a8090d40506a12029812041292d4202002c92ae4035f001eb80081e8201f0414f010304120c04908111041292304126a10101f04007a080310c000c3020304200a4a7c000c54101f4000103200414000418008280020a),
  (0x68c55294370c560d2828283808080808080ff, 0x942180091301e0600f0500028900816015090901440203102a120100e1ec021f7000ff000568205a840407c040300c8c1048301223040653c0429f0000f8105a08203e800006180121200414000418008280020a),
  (0x68c55294370d148d2828283808080808080ff, 0x89a0c00c90a0459060c3000e924a10c002e090309803d04520260c104830124050190280c801649ec080d40606a10132490030b04c022240824820304800c4080c11022232482092504480a22494100164800a220501940c26063a0831d10a60601c704350181a8404c90480c2c132418192480c920200c90b0088902092492822494121016102092d42025320201b4100a0323041204060900188101822044400144a268300436449281292092990414c81003d0402818a99010a0064c92082494112028803242021311820906024800b24005110320c226831a8404c022252c04a8e4114f010a78041820900f410301248104904060900188101822044444d0622482430b04d42025320201b4100c8180503164904124a08901440192101218009091022c8220641830c3501812843003d04520260a160403248304120c049014065a8404492816490402092401702c022240824924a0830b04480a224941004a8902092c022260130000a24018320641840034020304800c4080c1102220014440484801029649400006180121200414000418008280020a),
  (0x68c55294570a519c2828283808080808080ff, 0x1428200ca080650200414000418008280020a),
  (0x68c55294570a529a2828283808080808080ff, 0x50a0800414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24255000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x68c55294570a53192828283808080808080ff, 0xa1410010320020a000418010500020a),
  (0x68c55294570a92992828283808080808080ff, 0x50a08c222061104308808010320020a0020a00020c0020a),
  (0x68c55294570b11992828283808080808080ff, 0xa14100103200414000418008280020a),
  (0x68c55294570b14932828283808080808080ff, 0x14282000618011220020a0020a00020c0020a),
  (0x68c55294570c548e2828283808080808080ff, 0x14282000a240140c00414000418008280020a),
  (0x68c55294570c550d2828283808080808080ff, 0xa141182440c1208609010006180121200414000418008280020a),
  (0x68c55294570c948d2828283808080808080ff, 0x14282000618012120020a0020a00020c0020a),
  (0x68c55294670a52992828283808080808080ff, 0x403444129203d0103e0800c424402a20018603e8001f0110409238402080290e05040214c50032100a882d60a92302c20a125a4142f60292144100d1011510403440030c38141041261400c9804902107102119020704402a2c0260007c401aa20045442860c0014483d01a0224249184142c2000e3092288491c0248c11e018050c18d42086a110080545a80c007c20601241400c8022420742415a8252ca0807a0207c0403e080044900224200511000c300c4240e84803d0103e0201f0400846400a9204126008aa18045000289022161400c89004c081c1002c901a0a0402a2800680028880061806212011240101481f4010409238402040233508080d012384401c2080e1010010320020a0020a00020c0020a),
  (0x68c55294670c548d2828283808080808080ff, 0x40344a412248026012d135018004a4806c1103c80800a240e042070096a101304a089004c8006860111003a4928430025a200749350181a8480d42100129201b0440f202002890381081c025a84044802660111204125000d0102582904892009801704019245202601ca050e0c0386086a030304a080da02840580812c0082c80c032d4202005c0b008890209203d011c24080306593208d60a02b850063a08b8c0400e9251424a9e02148098542124a10c00f4040fa0007c080812c002e0402544810496a10101e0300c032025a20c7413f010001d24a484953c009482494809806019021192508600264cd42200129200f4040fa00c02600095120412580444002890201c1482449004c0403800c920080c4a4122480265202601ca050e0c0306184082481f0046092200c19012d13501800f202070096a101304a08032488006800144b008892843020151012980100e000512c02224082481f401a848020151002888409600406220859005c1001649a841018582522060170300c522870601830c30438010382025a26a104350181a8420025240360892009804164800686a12001e4040324800b8100144b008880e042070096a101204124201a2d42402a1093508409004c0203102313000a2593208d60a02b850063a08b8c04a404c24013000a2408464020310074928a50547202542124102c8096892843007c084202c0108c8025440203124013000a240b8180203100c92040960402a24938224ac15482449a80d59482a4ac15482449a80d5b480a4ac15482449a80d59482a4ac15482449a80d5b480a90489a5412d2b0149582a904893501a92b054d406a4cc096520a92b055209126a0352560a93b014d406a4cc096d20292b055209126a0356520a92b055209126a0356d20292b055209126a0356520a92b055209126a0356d202a412269504b4ac05a7403284308405802119080545804c08006800951000a2493304942184202c0108c80264cd422001298300981000d0012a2005c09482449004c942184202c0108c80264cd422003e040094c09004cc02600095101c0a00051205c0c03e100040a5a841003d0103e02061608201a2520910081492009807b02d42080c2c100f40400a2207c2000c920064840f820480260380c2001a0201a20703003e80204125a8404070111c20102011870880384101c2020006180121200414000418008280020a),
  (0x68c55294968c948d2828283808080808080ff, 0x36410448048006180121200414000418008280020a),
  (0x68c552949709519c2828283808080808080ff, 0x630200414000418008280020a),
  (0x68c55294970992992828283808080808080ff, 0xd09002888c10495b010bd800ff0007d880139410dca00018c080c61001032004140010500020c0020a),
  (0x68c55294970a52962828283808080808080ff, 0x186080014440180c004140010500020c0020a),
  (0x68c55294970b12932828283808080808080ff, 0x3bc002b9500dca000c54100061801122004140010500020c0020a),
  (0x68c55294970c528e2828283808080808080ff, 0x378801e94000350401a80800a240140c004140010500020c0020a),
  (0x68c55294970c530d2828283808080808080ff, 0x3dc0037e001f52006f10000061801212004140010500020c0020a),
  (0x68c55294970c928d2828283808080808080ff, 0x6b10000061801212004140010500020c0020a),
  (0x68c55294970d118d2828283808080808080ff, 0xdd200649400006180121200414000418008280020a),
  (0x68c55294a70c528d2828283808080808080ff, 0xdc20064120320821904040350401a808006180121200414000418008280020a),
  (0x68c55294c70951992828283808080808080ff, 0xc6040103200414000418008280020a),
  (0x68c55294c70a52932828283808080808080ff, 0x1121021190108c8508302840c182090c344061302d4220021190a10605081830412186880c2605a84400112400890881110211828b1046f100671820b8c0418606002888108c81048c108c2080290014440384c00d840350c33c8020e860074246a1100c24440c03208246100a88c10480f84401c26084608618180e8428a148448a22b10112843054212186088108c8204b001431006c080144430c0c304062b50112ca080c0324b0864102490018830c0c209c1084288036040190c074244a10c22c4100650c820491402c0c1048200a42015110228081110420e22805818209080545284308b104019c20c30442118218606448a200ce1158808942182a10906184861822108c10c30301806460824204441022815a80904092400620c303082704210a200d810064301d091284308b104019c2208124500b03041208029080544408a0083c476810520898022480038c0014490018806702a44300c3031003840454400d81001c6250860500b001c32104e088054450818304060846081f0191421882049200310811401009801121008533bc002a9504d42087e8004c2605a8440ed020f7800552a09a8410fd00080853004490040528b1016a1010100e104092c0222041230050c46008c108c2006c084014800a22304122584322c404a8424d4210180e20c34106008c30d012801902091802862108c260121003604200a400511040a492c6101009810052040260100e1a8410fd0008014482013004052010a66a00c0c340461302108510c3031400c9804904b0860354122c410500b030412100a8a08125a840400289008530080a4102920804c200310100e11620230412184888c340461302d422060111000a240214c0112400890b3c0839e401ef000880290201300051206019102220b5411f8080fc2000188480061801122004140010500020c0020a),
  (0x68c55294c70c518d2828283808080808080ff, 0x51a085308201848800618012120020a0020a00020c0020a),
  (0x68c55295170a528e2828283808080808080ff, 0xed020902220c01198048440062102220603407092030c0c142808c10180714418092005c11c009928430500320c049002e09a844038490186060a14046080c038a201150bf010230122022a1601110042999e401d420801884b1e08204052022a101884b008880405201121008923bc003fa001ed800fa500378800073022850414288000a240140c00414000418008280020a),
  (0x68c55295170a530d2828283808080808080ff, 0x46880524201026008130080a5fa001f520001cc080ee00301222850414288000618012120020a0020a00020c0020a),
  (0x68c55295170a928d2828283808080808080ff, 0x1ac40018091142820a144184440c220861101000618012120020a0020a00020c0020a),
  (0x68c55295170b118d2828283808080808080ff, 0x202c140a08a14046080c28141180230811106008c2850110222020144005120202c00144b5088002144010a16e900164208301222850414288000618012120020a0020a00020c0020a),
  (0x68c5622c370c531c2828283808080808080ff, 0x3030200414000418008280020a),
  (0x68c5622c370c56162828283808080808080ff, 0xc0c08014440180c00414000418008280020a),
  (0x68c5622c370c929c2828283808080808080ff, 0x3030200414000418008280020a),
  (0x68c5622c370d119c2828283808080808080ff, 0x921040020a0020a00020c0020a),
  (0x68c5622c370d129a2828283808080808080ff, 0x30302004140010500020c0020a),
  (0x68c5622c370d13192828283808080808080ff, 0x606040103200414000418008280020a),
  (0x68c5622c370d14962828283808080808080ff, 0xc0c08014440180c00414000418008280020a),
  (0x68c5622c370d16132828283808080808080ff, 0xc0c08006180112200414000418008280020a),
  (0x68c5622c370d188e2828283808080808080ff, 0xc0c0800a240140c0020a0020a00020c0020a),
  (0x68c5622c370d190d2828283808080808080ff, 0xc0c08006180121200414000418008280020a),
  (0x68c56234370c529c2828283808080808080ff, 0x9195200c12814861c0803909082290038180071820c50001448038198048408249601112881240c0524a0921860908252430b20480a2106282001a0800c420951601110c38400721200e0600144940099480500482c280130130900406202031400341001880224201124524063a8140940a2200580048ca90060940a430e0401c8484114801c0c0038c10628000a254809007c101002c003060018181818404060b009801049264212240309400986182430c06721013e41020f840009195200c00d44001830800682504880e4240f84007c1000606140098040621814418524003e10a004c0038c0c0c204093061c2030e0403e1000e424418a000e0614128990849c8420a4028240512001a030288181842504880e4240f84050026001448080c502292c022203e08003030400b02094918702390880418a000e0660111000e3000512200582504892814430308200580c0a200e4240f84007c10006061400980224801121520240203042008ce420803e80164208b2300181810c0c100d41006a0200414000418008280020a),
  (0x68c56234370d12992828283808080808080ff, 0xd4100103200414000418008280020a),
  (0x68c56234370d188d2828283808080808080ff, 0xc0c10006180121200414000418008280020a),
  (0x68c56234570c519c2828283808080808080ff, 0x996390901480a00482c520140a242460c0c18388320293909000d222060290048ca901400984800e060014480164800a22191242c8120411494805002031008509001880181800e060014480164800a22191242c812041148800c4800680c892140098108a200511012923008880224c4006203014898144614181830c72120041149480a0a4048024162001a0800c4191240822902114400a220252400893290140800c4a404802416108344a004c010a200850a900a00da080292c0384480d60432248104520422880144404a4801126520280120b1480504006252024108344a004c010a201018803030400b000c0c00893004288841a4aa848026122900a1000d050026008510080c4841a206d1003682290120018182005810628164300102820112652014004289000d028909721100108c8a004cc0222601300130c00051280068008930042880406200c0c1002c01b441480900814108023390820b210459180018488606043030800414000418008280020a),
  (0x68c56234570c529a2828283808080808080ff, 0x1c9400181810c0c200d41006a0200414000418008280020a),
  (0x68c56234570c53192828283808080808080ff, 0x80c51025288129018c92448900245864212520140080c40204cf52005340829a021a2404e42082c841164600a200c068110c0c0860610010320020a0020a00020c0020a),
  (0x68c56234570c54962828283808080808080ff, 0x31a08181810c0c20014440180c00414000418008280020a),
  (0x68c56234570c56132828283808080808080ff, 0xc0c20006180112200414000418008280020a),
  (0x68c56234570c92992828283808080808080ff, 0xe62000c0c086061001032004140010500020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21045000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x68c56234570c988d2828283808080808080ff, 0x39880006122181810c0c10006180121200414000418008280020a),
  (0x68c56234570d11992828283808080808080ff, 0x3c2605e1302f0981784c0932282901414809006d04146280644903071052412010988198180b5100602c024148c18185121205a28200310c1818410a201126400340411483071028c50721010821440da080602c00893190908410a2c0242008931001880905210452520282901200c05866412321210821458048401126200310120a4208a4a4050520240180b0a480c2645000893191848307100602c32121041148404a4c0242200310044983224806d0414628064490307100213103303016a200c0586405232109390808208a40059220031099141480a0a4048036820180b00905210452183030821440da08182c801098860e20c80a464212721010180b149012208511830304114800b2406d1001098860e20305900602c72120041148404a4c024220031004498322482ec10183030a24240b45000a920054880144436a08590c0040a08120a4024520602c001448211443061800f8260111040930015242084933209149048a480c7a440ac8600016480224ca4048400340205042008c7a480fd2006900a0f098128c4803206290120024523060618303002a44719801b504146280821440b122069090c1860a3140c8424e4202104248120a40c0587a480902260016480224ca4048080231e130251a1000d0c2c860060700f4181f2042556200e3300411a428d082922101b440518a020851036820991400da20021310c892003430800c428c50720210a34418250400f90002c92644300b12205a810c1863909004c8a004829520280180b0208a41b504208610205042008c800685201401b410c8424e4202132280180b149012fa400bd240464491000d04006200996060c3060c8410452132282901414809006d04321093908080c058a48097d2005e9203000d0104520c8920044980224c30606006860c1818410a21b5042c86002050401f0400a92104248c1819000d001126002c92901201028210046601302801c00224c202520054901b4400c818e42402c8600821441028264212008930108c84109200a92002c92901201028210046007c4003431480503060614484800a2401a12fb00081212060e2001f041024c005490044982008c06d0460111290120005120602c0c186060e2001f041024c005490044982008c06d045240481a4a14809005a2860111002a440d82205a220014481a4a030618c0222007c1002a480224ca404808229060e20c80a4042320c8920044982008c05a2260111000a240c0581830c0c1c4003e082049800a92008930401180da08a4809034942901200b450c0222005489e91020d8225245010428904304102820692413228300888005120292c0c892041148410a201126208610401181028240062400341e9203f4801fb000946088a3404a004ca40280068480144404848010a200850b90820b2104591800c0c08606100103200414000418008280020a),
  (0x68c56234570d14932828283808080808080ff, 0xc0c20006180112200414000418008280020a),
  (0x68c5624c370d12962828283808080808080ff, 0x1a820014440180c00414000418008280020a),
  (0x68c5624c570c53162828283808080808080ff, 0x971041810901cc12d8021c841003d0401ec00014440180c00414000418008280020a),
  (0x68c5624c570c92962828283808080808080ff, 0x731000014440180c00414000418008280020a),
  (0x68c5624c570d11962828283808080808080ff, 0x601213008892005238cc0132282900600807018109208612900a0302122005804668023700a2504100491002c020504800c402826006c080428802142024240121800909180484c022251222124098850a4264505201429006008070200580466810430811b80081412003100a0980192202424006c20090c004848010a100851144a08005124b8820c084800618119a0385011c2220e11400724801126040a202114482184a40282003102334070a02384441c22800e490821840112620031020510200924989224c4900f410cd82051282006c2003604021444989260121300889200523845020861020510108a20814120031004498931240392433608144a094805000d840064880428804848024300c084819061ea400e4208689400014440180c00414000418008280020a),
  (0x68c5624c570d13132828283808080808080ff, 0x2541881d820970604b8215a004a9902007b000640c0320c00d0180071800d810014492428892144642305122401903020092a40281c28202314870a02d00a17210808094804262490a202b061908c1a0142a40285122200c0c94c810a64101012902114401b020051101a0300e68002342202520109880d01802342a4028200311d2a00404a402131042288190300680ca4028601302001a0800c4080c672120300908404a40213101a032900a180484c0260400341001881028208144001c6000a240807002430008d20090900c25230a88532042400a461504642127210800f6000426203406006c08090c00c2526421272108298030072420213101a030090c0023480038c001448100e148050010267a500124219c841003d040c0848006180112200414000418008280020a),
  (0x68c5624c670c52962828283808080808080ff, 0x1a808014440180c00414000418008280020a),
  (0x68c5624c670d12932828283808080808080ff, 0x1a820006180112200414000418008280020a),
  (0x68c56254570c52962828283808080808080ff, 0xd405a0480d0208681010014440180c0020a0020a00020c0020a),
  (0x68c56254570d12932828283808080808080ff, 0xd411a0480d020868101000618011220020a000418010500020a),
  (0x68c56264370c52962828283808080808080ff, 0x1a808014440180c004140010500020c0020a),
  (0x68c56264370d12932828283808080808080ff, 0x1a82000618011220020a0020a00020c0020a),
  (0x68c56264570c51962828283808080808080ff, 0x100188400b000289008512400b1b200cd92021c280b908094c0124b8820129090430802142c02225201424019148030200580014486043004a42410c200850b0088948050900645200c080160005123040c60121004289200581810c1822210430820098002896012102051010282025210085080449861c20c022200893009484021423841148016060431480503040c1820c12e2094c022a60097210100e4900224c3850148016060431480503040c00144b0088802144020317a50012e601c841003d800184880361182504b440801cc08014440180c00414000418008280020a),
  (0x68c56264570c53132828283808080808080ff, 0x101880469004062010267a90012e601c84100398101ec00006180112200083001050010500020a),
  (0x68c56264570c92932828283808080808080ff, 0x7310000061801122000830020a0008280020a),
  (0x68c56264570d11932828283808080808080ff, 0x4038012180100e004860010a10085112e600302181810925c41304a0582504039811b20829006097024d80c16c1600168480190c08c52182240211440782499184248c0924219c04a03640410129000e3180484410c20c086040130400b01004c1002c02051010282a40487d0207f80026c820400624003402330892302490861b202000e3180484410c20c08608016010282304480406310018810288200580201c04013001b08024300121200428548090fa040ff0004d904000a220398100144bd8801c8410b60085b200000618011220020a0020a00020c0020a),
  (0x68c56264670c52932828283808080808080ff, 0x73020350401a808006180112200414000418008280020a),
  (0x68c5628c370d128e2828283808080808080ff, 0x1a82000a240140c00414000418008280020a),
  (0x68c5628c370d130d2828283808080808080ff, 0x1c8410491820c04880061801212004140010500020c0020a),
  (0x68c5628c570c530e2828283808080808080ff, 0x4062490c23210910411806322b60404b010ad80040c03205a18007090060b092184b60404b010ad80040c03205c060c2882001a010288818640d0909041180305800e120129230098030a2080068101290403480161220252007090060b0308a020058208231482480692496021008d0ad80040c052800680c2610612492c042011a15b0008180a40b80c02524005c1020510200a205c0600709306090c8424960215b00406144034242302921814880d6106052400e1260c121482480692496021008d0ad80040c0523029224892003849830485209201a490612492c042011a15b0008180a40b80c011a401292000619fc001a402801018804099cb400f6200721042d804183404185040c280800a240140c00083001050010500020a),
  (0x68c5628c570c928e2828283808080808080ff, 0x1cc400185040c280800a240140c0020a0020a00020c0020a),
  (0x68c5628c570c930d2828283808080808080ff, 0x731000e34000680c185040c2808006180121200083001050010500020a),
  (0x68c5628c570d118e2828283808080808080ff, 0x41c84491210d0908613080325808ac204063190849825020602c604320064a580484005920320c00384802452a401820861061440800c480068040a20048a54803000e120c2882001a0800c4302d02086106c6040170220c4660121020510200a2e42407d0204c0a45cd008385084a9049692418104cd52010d8c086d600b630094029532020180b0e852049a82146430c0a48c842430291721080100e148050010a102918a9901182504c02224a014924218a212230292321090c0a45c842001229520140100e00030c0243000850809091be001db800f35003d4801c8410185040c280800a240140c0020a0020a00020c0020a),
  (0x68c5628c670c530d2828283808080808080ff, 0x248c13908216c020c92022480300061801212004140010500020c0020a),
  (0x68c5628c670c928d2828283808080808080ff, 0x731000006180121200414000418008280020a),
  (0x68c5628c670d118d2828283808080808080ff, 0x491827210400061801212000830020a0008280020a),
  (0x68c56294370d128d2828283808080808080ff, 0x1a82000618012120020a0020a00020c0020a),
  (0x68c56294570c928d2828283808080808080ff, 0x7b00000061801212000830020a0008280020a),
  (0x68c56294570d118d2828283808080808080ff, 0x7a10000061801212000830020a0008280020a),
  (0x68c562a4370d118d2828283808080808080ff, 0x248410006180121200414000418008280020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)


private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst ++ b8.map Prod.fst ++ b9.map Prod.fst ++ b10.map Prod.fst ++ b11.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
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

private def checkK (kA : Nat) : Bool :=
  let kD := kA - 1
  let kY := 5 - kA
  let kZ := 5 - kA
  (chooseList poolA kA).all fun pA =>
    if !(!(pA.elem 97) && ((pA.elem 98 && pA.elem 104) || (pA.elem 100 && pA.elem 112))) then true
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
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97) && ((pA.elem 98 && pA.elem 104) || (pA.elem 100 && pA.elem 112))) = true)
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
    (hfilt : (!((filterPool poolA A).elem 97) && (((filterPool poolA A).elem 98 && (filterPool poolA A).elem 104) || ((filterPool poolA A).elem 100 && (filterPool poolA A).elem 112))) = true)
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA2 h0out hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h100 : ofMask 100 = ({2,5,6} : Finset (Fin 7)) := by decide +kernel
  have h104 : ofMask 104 = ({3,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => h0out (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hfilt : (!((filterPool poolA A).elem 97) && (((filterPool poolA A).elem 98 && (filterPool poolA A).elem 104) || ((filterPool poolA A).elem 100 && (filterPool poolA A).elem 112))) = true := by
    rcases hbr with ⟨h1, h3⟩ | ⟨h2, h4⟩
    · rw [hf0, (elem_filterPool_A 98 (by decide)).mpr (h98.symm ▸ h1), (elem_filterPool_A 104 (by decide)).mpr (h104.symm ▸ h3)]; rfl
    · rw [hf0, (elem_filterPool_A 100 (by decide)).mpr (h100.symm ▸ h2), (elem_filterPool_A 112 (by decide)).mpr (h112.symm ▸ h4), Bool.and_true, Bool.or_true]; rfl
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hA2]; exact checkK_2) hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 :=
  R38Unit21Proof.solve_all
