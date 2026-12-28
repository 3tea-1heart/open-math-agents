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
  (0x62952633868b0a93301a0a1808080808080ff, 0x3200c80b5020e404206891835018445010303690301834050030620550400d13200c8c1a808018307202103448c1a20c222808181b48180c1a02001e00201a006815e428001a03081220409102048401a0307012000780040580403440031080425000c41024200409b488081e1400f480072100390401c81000418000a08002840040c),
  (0x62952633868c8a8d301a0a1808080808080ff, 0x6214031120804240115801154400d1014250148140101508122200188080680a41206c4201429100344800620310a018890402120328306c50004551003440a02a400310100d0148242998106e008188500c4482010900456004551003440509405205200188080680a41206c420142901b8081024400e0280078043a020dc100201a01429014824020320201a0409100101a21d0106e080362800a16001c09000f008042410860084284b101037200e128000418000a08002840040c),
  (0x62992633864b0a93301a0a1808080808080ff, 0x100131012e084930010468122c00181601a0500d01840908091068407005206031048003c00202c020190210c1000c40842802019040908010266b408400d1000780c2a806020b69030240888e02066144469101101150148180403200605846540a04184004c4203801220c091240a40c06209006814a0418001e0010160100c8800980115400d0184091023228d220800d0a0068148009801154300a220060d080e0048830501a00680c204880b0a40620521268009160001e008c8a348820022a801a03300a20409100340a01a14010160080b0018168006235a040210c001816009520501a02903018824008130085a200189003065020c008aa2101c0232280a03406205212681a44108407002458006850018168006200d08a001880102601154300a21001300b502001e004218046451a441001a140060580204c108500843040031006844108608006200409804550c02880202c35a0400680c20488010150080a90013020488800620080a8080b0d68102014804214080425a440800418000a08002840040c),
  (0x62992633868a8a93301a0a1808080808080ff, 0x4551204442055005205031050a04186014400d02a006880202a4004c0201a00078040212084300201a0210c004054801a201015100130003c06014455450081540c0288801a2000f00080a8018161195028106100130080680403400d02880424108600081300d01840910080680843002858014290204881024200d018100d0402120843000409a00189a440400418000a08002840040c),
  (0x62992633868c898d301a0a1808080808080ff, 0x505942c100c4280c8a40644a258140401d0062240201a031050148140b49008182a581800812a0309110288800780140540c41400f0180078063a02103054b03000c20c02026084280050598241080098102440201a0210c00101a040340421800404d000c496202304a0182420c120200418000a08002840040c),
  (0x62992633868c8a8b301a0a1808080808080ff, 0x1001300202a4004c0421400202de320110244052090300b041206084280284888154010922001e0028428300b00202a102420080a8100d0800989620436a020142141805810242200261001302048801015744c07e2402003c020903746044100d01482404034006098210a001016f1900c003101424440a2220903000f0014214180580a4120080aa001882048401015200260805201085020109504c0a58808e128000418000a08002840040c),
  (0x62992633868c8c87301a0a1808080808080ff, 0x20488102420812100281401406d4a04eb500658808e1280000a10020c0005040040c),
  (0x62992a1b868b0a93301a0a1808080808080ff, 0x200869011500411a00c0b180a40c3048618064154408182a88888e0288008b208c8281d0141c808e22202622801d014084640222a50015040d10c048801a05010160050348021a008b207202008234800980403400409b88880988a0074050211910043404454a002a081a21809100340a0202c00a068022c81c8080208d00409900130022a8900a2084888380912014401015010160100d0808a804232004590045500342440454500150142140342830148301240390112014404034200262109c001026703403012200680dc440401154200869011500411a00c0b180a40c30486180641544511111c0511c44044644407202008234c04146020c200260100d00b5200140d006058c002c04058008b207202008234c04146020c200260045500806801a0500409816a0423602900a200d01b8890020206e220240132180910c0484e2220186019c0d01c448001a030701224068020206800620785003d2001c8400e4100720424060520380001410020c0002840040c),
  (0x62992a1b868c8a8d301a0a1808080808080ff, 0x843004214007024224a8709080310a180910812124090c40132018890812180080d401320188900202a70a08401320142440c4484090c180058310300101a0c41406c420040540101a8026403112029029203400a02a06c5000704403812084280311813f0030c4c001015042140100d00101a80264031122406800c444602440050580701418828900a2010190100d0108600d8840284a0310500c428062240520503621140054050942022a0045501482471e00480d00188500c448900a2052090290281b1080509420e820362800381201c11042140100d00202a4004c3850104040c1b108050a406e020100d0148240dc1030106029048812183000b00e08807024800980080d0201a0210c010850901a008081a001881b900709403858024060520380001410020c0002840040c),
  (0x62992a2b864b0a93301a0a1808080808080ff, 0x10160162510932011b0102d40a101c1c441001a03301050080b00342800c0b066480122c00405800c0b06648016a400216801a14711040122c10030684070024418210c001816048b04003100302cc048411111088a8040d080916080062400c1a009900342860244711042101c0091064004c000f0101150201c85010930105180830a0290103030882a000781000c400c0b0245820060dc440801a033012208042c108605014808181844150003c02004a7110420060dc440801a033012208042c040580101502d18008234840c8084891022908042c148186020c00d0a0280d0012a40c4121002501220d080e0e2208424d0000780012a40c4121002520060d080e005a81000f0016a800b46005a3008d809808281f140048b002d40816a10140680c4120085a20060d58060420643012208042c0340a6020a00d0a0080b00405800c0b478504088a8140680c02a42038108191400546024410085806814c04141030300d0a140424a02900202c0060594550002168100e402458000781400546024410085806814c04141030300d0a140424a02900202c0060594550002168100e40245800078100306840700244184415002168420643012208042c0340a01a14010160122c00216842064500341809104021601a0500d0a0080b009160801834203801220dc4404010b4210322801a0c048801a053010500685004058048b0400c1ab00c040216ac90256201031028140688f0a080605a00188080648407000a068108d00342880183024418068480b460048b000d0a0080b00405800c0b0101600302c1992005a900085a0122c109304048a2400310007800846801a14020191c0d01c44800403200d018210c1000c40081340132308831c4018ac408404b802903018814849a020026000780a0290110542002600078040094e2208560180280d01882400813400c1b888100340660244100858122c00181600c0b0245820018801816602420888884454020684048b04003120060d004c801a1430122388821080e00488320026000780808a8100e428084980828c04185014808181844150003c080062006058122c100306e220400d0198091040216040320421800204c220a850148000f0080129c4410801837110200680cc04882010b010160405102020a001410020c0002840040c),
  (0x62992a2b868a8a93301a0a1808080808080ff, 0x405408428301221808314404401015200260210c004054001e00201a2880290034460244510110007800342401a03010150142c0c0418001e000d09180910034060202a02852040390003c00208b6b1027d8803ad401d7200e7018256a01233029598028006844541500e0a20605101108340c018160a40a00a06a8802880098040340421800204c2028804034042180142c100306050a40285820060c0a14801a1200d01840414080680843000409a00189c4404001410020c0002840040c),
  (0x62992a2b868c898d301a0a1808080808080ff, 0x106304030a201841a0060c0c44406224400d1002034800980a02a064520434440812a030910807220c6080c44406224000f020018810850801a24003100078008068801a230105018850140540c4142848420018804064001e00201a0100d00101a084304003100404ce140870b00284a0142410a1202001410020c0002840040c),
  (0x62992a2b868c8a8b301a0a1808080808080ff, 0x240a140e5081519038501005034408a44004c00506818848180580a412028428142910030604034010190080c801016aa030088a80210c02222270a083010602b241004c8084890807214544082a1215190481428142140a14880183550181c28080281a00a0d102290445400806811111385041808300c4240c02c052090210a1000c400a0d102290445400806811111385041808300c4240c02c052090210a1000c44004c10485200188412066020c4003100202c010164004c0421418083022222084284003100202c8009804034385021809104120610144080829c2500e1600001410020c0002840040c),
  (0x62992a2b868c8c87301a0a1808080808080ff, 0x10860084280421400504402812802640311204240c2028800a0300502bc6403e940190981385021c2500e1600000a1000a08010600040c),
  (0x62992a33862b0a93301a0a1808080808080ff, 0xf2200381201c0810e0404001410020c0002840040c),
  (0x62992a33864c4a8d301a0a1808080808080ff, 0x408a4840520300980c2141882401c1100e028282a0e0090800621002510013010850020911850180484d00384001e01022900282c1882404032004560070441415008428480322b0140c14120988c0300982e210e04104004c01048802034178080a0a80181a01820c0380af00600211a08042d2044840909380240007804009400a0b0620901820c0c1060403217e0042e280141502010b48112102424e0090001e01002500282c171400c4120201901820c141500b8840184280282c4009401154381041201d08121201c052403a1828241882470208204849201d1e00c090222010b81c0120800982004a008aa0282a00606806083400c18100c90c3029006438480802234e00902004a381040282a00610a80183062050310484009448074004561c0820800980a0a805c5008114818824040321850182e2100101ad1a04b8e802408900115870208200260282a01714020452062090100c8614060b884481121011500380ae8c08a0e8082e210003c02010b5003400c214061480a0a848032102424e00902004a05c4200c214061480a0a848032031048e04102004a005058022b0e04104004c0505402e2801882430a033850082e211200c80080d05c422801a0022a803085018520282a1200c840909380241001304009400a0b400c18100c9d18114807430504831048e0410409092403a3c0180808a840909005058282a0e00904004c100250045500c10602170000f0018289003060403205e02240190e1202e8c0880f02a101c01782001c09042180082c0014160217060116218509200c880183008aa00484c808a8840520304901820c011580217060116218509080a40608305e02240191003060115400909808244808a80a8a4102290282a00242640454102292101480c10690064400c1a00708011584090c100858282a00416011152000f00310481782001c0900e048210c0041600842805c500445490c206042342022a08114803c06f0060480320c240c17108008ac400c1a508480e4240a0a80105800484c222a44090c05e08031048038120842800505a00188c1412702085e1012b0029f0281f0060480320c280c4021640909380240801280416002091000f00282a0108500b8a0381042001884009400a0b3560442f0401781004234008aa00484c1882440454000f020060d204484090938024080128014160b8a04203801820c0c14401c09042180082c0141500bc0400e0a02e2108009801015384a01c2c00171020bc80381201c0810e0404001410020c0002840040c),
  (0x62992a33868a4a93301a0a1808080808080ff, 0x82a00411201154510c1000780808a80c4140284a13f0021e820a002a00a068022c80a10a70208000f01001300a128aa8a003a0288042d400540140d028428300b0980e04010d08ca82026480a3a0c022c08181a501c1508a01195010085a0060c82a0a4c07003a0283d011400540140d006059301c084388901c4200868465401e10800c0b028428022c8e0410001e0200260100d00806801a0527e0063e202148120a0b00421800822401026800624003100680c1e1400f480381201c0810e040400418000a08002840040c),
  (0x62992a33868c498d301a0a1808080808080ff, 0x101150141120080d05208bb0180a140a31d010360283b011204440080d008099001300806840454204848085c0003c0409052022a0282a00101a0101303602802034020264004c0201a03b01003c064fc00c7c404210c0041600ec102022a0182141882890222204828282a0e009004034200261001300141601e03008098210c0041600ec10000f000c20c08068084300105800203408068084300105800404d000c483181384a01c2c001d1400ec80381201c0810e0404001410020c0002840040c),
  (0x62992a33868c4a8b301a0a1808080808080ff, 0x7a0801c2800e12007081381201c0810e0404001410020c0002840040c),
  (0x62992a33868c4c87301a0a1808080808080ff, 0x16820000a10020c0005040040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 27000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x62992a4b464b0a93301a0a1808080808080ff, 0x6d080362401b500001410020c0002840040c),
  (0x62992a4b86898a93301a0a1808080808080ff, 0x34220101504214008889003444004c000f0004550808a80c41400d0180681420212084300080a80888808068801a2000f00022c91d14105085008aa0022c91d1418e8a0c74504378400f420068b0474504310300c064050850620a004551400540c41418005940510800980115450015031050600165014400a06a00688003c0008b247450414214022a8008b24745063a2831d1410de1003d0801a2c11d1410c40c03019014214188280115450015031050600165014420026004551400540c414180059405100281a801a2000f00022c91d14105085008aa0022c91d141050850620a004551400540c41418005940510800980115450015031050600165014400a0683f8001f900078a000d0280680c0444451540400d1014290a2888084892603801e8410132480183280a2140034612a0514446101601e8410030610550400d1140510a001a3000b500153888200281a00c0b47c4040681403406050b00285200681403406022240111101e205c448060244106891880b1c405007a017103008340c61a0400c0b28aa00068140340602224280a2145440a2a02001e0200260100d02021208430004098100d00a160040340808480204c0a1606020c0040990013008068001e0080848210c01085007a0403c500142900340602224400313888080f50000418000a08002840040c),
  (0x62a32a33864b0a8d301a0a1808080808080ff, 0x5c420042d001416028a40144280a224140680c412020190042d1400d000a0b0145200a214051120a034062090100c900306ac0301008580078083a0201c09200a80210c100344001e020e80ab008805148028a8208a2101425003440c02a000f0100444108500843000e0a039841080e080183000f0040c0d200c8a00680211a03102810860ac0220050582f040402164015006209126604178100b881400d1039841080e0a00681008580a2a00846800a0b08181a40191003060c40a400d110054018824001e020e8080a2a0003c040111042140210c0933020bc0405c4400a224038280b8840080a804054040580202c00e0280078083a020bc0800e08900444108500bc0405c42007044140680c40a180260c202d20448c408301446007044148180c412208a21041500a5060288c00e0882903018824042340795000a224802a0052b00050588042c6009804234081818c0829200c8801830620520068814068401500201900078083a020b8a000e048210c100344001e020e80ab008805148028a8208a2101425003440c02a000f0100444108500843000e0a039841080e080183000f0040c0d200c8a00680211a03102810860ac0220050582f040402164015006209126604178100b881400d1039841080e0a00681008580a2a00846800a0b08181a40191003060c40a400d110054018824001e020e8080a2a0003c040111042140210c0933020bc0405c4400a224038280b884010160020342048800a0b181052c8900051124015005e021041500242601c1105206004054148280b8840620908042d640c09022405e021041500242601c1105206004054148280b884062090c24280511801c11052060310480101a042340795000a224802a0052b00050584091040094001e020e8082e280038120843001452007050014160c40a062090280d005112410541810504091017108010b40050580a2900510a028890501a03104802168a00680050580a2900510a028890501a03104900306ac0305b3001478041710884070500340042d001416028a40144280a224140680c41208181ac818040216102441002500078083a0201c09200a80210c0171080bc04590220c251061214ac402540380198501cc200bc1005e00a101c1400d02010b0211a040c0d200c880183062050280d0802a00c4121002500282c0cc28840705003408042c051500423408181a4019100306401501002500282c188240c40a05e0200a22403828028a4000f010740403812028a41002500a2a00381201c11062090007808022208428042180409100202a0202c400312c88081790000418000a08002840040c),
  (0x62a32a33868a8a8d301a0a1808080808080ff, 0x2c88081b90000418000a08002840040c),
  (0x62a32a33868b098d301a0a1808080808080ff, 0x14428390100101a10244400310020340806802889200a82001882048401013608c0ac88081d1400ec80072100390401c81000418000a08002840040c),
  (0x62a32a33868b0a8b301a0a1808080808080ff, 0x1e09081818390100202a001e00201a040c1460418b2060104a4082424802a004232644510078148220a801a20080a8108c80846490222208828007816560020948540192c81800e80aa006800a06882520412124015020088839010040580508520882839010040580202c0080a80484d656004d411228c08142444129040111004058409100405801015000f00100d0204882004a01016100444010160e024400312c88081e1400f480072100390401c81000418000a08002840040c),
  (0x62a32a33868b0c87301a0a1808080808080ff, 0x50448022201409072100390401c810001410005080081800830),
  (0x62a33233858a8a93301a0a1808080808080ff, 0x16c40000418000a08002840040c),
  (0x62a33233864a8a8d301a0a1808080808080ff, 0x104d200780d8810614074620d03102c0a2424b20280085a1206250421661450104a202621413902800620812100aa141310a61450104a4200188204842807459030259809644086ac08b0e080108d0041160848904c5200484c0405404234670502c88112cc0471e000294a20842d04312b206059110259809200c89421408485ac8811080a490064410d400780c01416209a4240c480822c0a5286145004e40a00188500e861c100211a00704441288102440080a98642041218209a400f01b1020c280e8c41a06205814484964050010b4240c4a0842cc28a02094404c42827205000c41024201542826214c28a02094840031040908500e8b20604b3012c8810d581161c100211a0070244121840150200888c2c10c32080e40204c522888a001158b22080050580484c20606b2060620a12101481c80480062400c190415013148a22285910400484c20606b2060620a1210149003060e4024003100282c820a82090c24cc0985140109128e06059102007044055126194000e0490054008468052941858220842d0431282068591021ab02364088c4092480322081a004116098a4009098108d01c8040202a0294931020d88124209a40211a00484c13148821891858220842ca260251211240d412062520506a22285903031020c041168018304c521441496441084052410252c8810d58110e4024003100282c500e848189240d404242d28428b2204420292401910435001e0300505882690080640208b0294a0108d0616086145007201081150500e809c8130e08007044a260251211240d412062520506c4083400c1826290a2026a2228591042c8181640888405200e0880aa241c8048006230ca000282c4129001c11104a4100444802a00423441085b1040c280e8942120085a026290024262045404e422c01a10409480183480320c781018c28b204462049310609040d00208b08181a4019100306098a4009098108d01c8040202a410858826a188026c41030a03a1205a01cc0851302288292c818164050b22200818180484c131482045404e4220060d644086ac088720120018801416b204401045840c0d200c88018304c5214414964410c414242029039009000c461940005058825204129040111200a8187010038286190400e048801302048801c0559101187004003c061d00072100390401c81000418000a08002840040c),
  (0x62a33233864b098d301a0a1808080808080ff, 0x14448020344129002a835910100a215003442206406015031029180d0209480080988013010850209094a94101420c084680c40a0601500a2a041290010131002602b0241580a0ac815f0102c88802060660d085910101420c0510a22064306808210c0003c0411030812200a2a00514801e030145400a29001416b2220104848409102048410303185840108d003c062045405644040c0c20488c40e0420380280d018814050830145400a214440d030b020211a02b2201a9203020a081818048541a91010244620702101c0140680c40a0284180a2a00510a2206830680803054412900140b00a0580282c440d022064081211003c0412900c40a062090280d0051480288502841a101c0412120101300809800780108500843000f01881150159101030308122310381080e00a0340620501420c0515002885110340c2c08084680ac8806a480c0828206060121506a44040911881c0840700501a0310280a106028a8014428881a0c1a0200c15104a400404c040580842800406b142808220680062608c080282c80a1222068104a20881900a160400f001442800781640500e604081818108d0c1a08229880090a8198281580a050a262070314300148280c40a000f008115164404840700060a82b22005150209480144480a2140510a028891103400282c0a14440509104a22006880510a028891103400282c80a1220944000f02b80a0440c805083608c090440d82302050b00145200a2140511222068028581003c0180540a4142028480a21441288001e002841a101c1823020140b1022a10440c080642206400809840910408a80ac8818105040c0c0242a10244620702101c0140680c40a0284180a2a041290028890144280a2240510a22064081220881a16440422988289088c24280242a30b0205602803054408a80ac8808122310381080e00a0340620501420c05150028851103408252002816c50a0608c090440d82302c50900285800a291080e000a0b02841a0060c05148801c2028580881a0412901024211032031028822060c4120501a00a2240281601013400311003c080a12001e0400c190440d000c40403200a058142c005148028850144483104814068405092082900a29002026001e020881b1428005112050b000a05882521000c422064062090280d080a12410520145200404c003c0411036285000a2240a1600140b104a42001882048410244042180210a0084680222a0090aa4088820606b204806a48314301080e00a03401452082414440d0050b006015014244801e002885000f00300a8188148c06802841b046048220601013081220c240c1a920042340090a840c0c6009410242620703142404120a220680501a0310280a12202885014520811501591010244620702101c00515002885110342c8808140680c40a02841b14281823024110300809a001884129008428104848824300a10640509400d108252018054411030145420018808064220640520a3350415c0602a0705912002b22005112c509062840b04605080e0c11810285800a224440c81024400406882424802a00843020088ac88118a30000418000a08002840040c),
  (0x62a33233864b0a8b301a0a1808080808080ff, 0x10026004054400980080b081220080b00202a0202c00405a00188040580080b010160409100202a001e0042140210c0040580080b004058100c8802a0084302008883f2016440800418000a08002840040c),
  (0x62a33233864b0c87301a0a1808080808080ff, 0x4091020484102440050180281564408004180010300050400142),
  (0x62a33233868a898d301a0a1808080808080ff, 0x101301015040911000c4001e004214002034400980843001015040911000c404034208818080a80101a102444003100203408068ae0300421800404cd982004034010152001882048401013410340825201085020909010150020342048880062004068100d15c0606cc1010484900540108604011107e402c88098230200418000a08002840040c),
  (0x62a33233868a8a8b301a0a1808080808080ff, 0x10026004054003c0040340101508013080222084280040584091001826050a40285800484c6160832064404c4ac81100445800a0d10086802834180580a4122088280304c080680ac880145400a22500384400f0014448300b0148240222c185820028340182661501202848100d0003c03020c200a80409084021a00a0d009098142900a10a801c220078014290a2206b2220000f00c2430616082010d00609904414802a02010d208828100d0802a00101508121080130da82008428400e11003c0003c0050a4009098c2c108220a10242100260801302048801015006099b5040802220842800405a001896440400418000a08002840040c),
  (0x62a33233868a8c87301a0a1808080808080ff, 0x5b5005b50416440400418000a080081800142),
  (0x62a33233868b098b301a0a1808080808080ff, 0x1003444110300e0184091003806800621b3020390115cc00be200595800801302048880062063092c8181644402010d400310409080101636604072022b98017c400b2b0000e0490054080222c9980000f010740582302b2204072100390401c81000418000a08002840040c),
  (0x62a33233868c868b301a0a1808080808080ff, 0x4b110185500c2a02c2103610a13086098434000c130520900680d204c090224481110007801085008430042140100d0e3a000e61030a8403105195300f190080d018342900812a0a8a80060980680d000c401a030812204090814814001e00201a005054632022114804214200188204840080b108860c681042218062144b1080c64202048810242240b430868080a12d6280108a42026241cc209621018d020c642003412001e003118084424802a00843020088a588086360000418000a08002840040c),
  (0x62a33253458a8a93301a0a1808080808080ff, 0x16c40000141000508010600040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26475000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x62a33253464a8a8d301a0a1808080808080ff, 0x61120308518830480183400d10826a1600c86190818122248180202169200a010150801300202a0080d100260080a80806401015400310200d010068001e030e020070500c85001c14032050308900c85001c14032050308500202a0202a000f00080a8100689200a104860080a81006808034004069a7040802a04011159101186404c3a0000141000508010600040c),
  (0x62a33253464b098d301a0a1808080808080ff, 0x100344001e04203800a2240a106c509008085882425644103020a400d1000780148284050905218014245080e09002a080858881a00510a050b02007800078100344001e03068208115014828204540520a0110a95c440be20002841882414100683090a104a208243018428c11812088190054010068800620520a1014241486002885028581003c041288001e002841a101c1200541010b20881a0018808064080340401a00203441212401504003100404d8a30000141000508010600040c),
  (0x62a33253464b0a8b301a0a1808080808080ff, 0x100260080b1000c404032010160080b00202a1094820088a001880101600141000508010600040c),
  (0x62a33253464b0c87301a0a1808080808080ff, 0x39880604900a42800a0890044402812b22404003100281401406000a1000a080081800830),
  (0x62a3325385898a93301a0a1808080808080ff, 0x16c40000418000a08002840040c),
  (0x62a3325386498a8d301a0a1808080808080ff, 0x1c20cc32800c4121002604042d080e03024401141a0819100306801a204e42027204408a801c09011120070141086030b080301a00484d080a40708318122008a0d040c8801830045600780c188248006259030014a4402426072810394220060d644080621218584031049000c461940005058c0830604881010b59030014a4402426072810394201884861610619400620900282d000c41004a400c1ac8090604881010b10026080130038121010b00909818848188243024401141a0819100306801a2104d42c80a00a52207281039420c2c20c3280012130050581884818824800620802520060d6404830244080858801304009801c09042140210c004448010153ce005870100382878c08bc6045f3002f181178c08be6005c3820f5011b2208031090100c8014169c0284e0182c8180a08160c40a00505831029000c41004a400c1818849040c807281181220a01d0b881200a0b0310902122418814800620802520060d040c8072811812204042c408a82094400e029e3022f501178c08bd4045e3022f18117c808bf0046006880380a3024401141a00188080640222206205040128c28a0b2240039409f102220094614501022a20891060488072814203827102020094614501022a208191080e0b202828205831028180541c448240b4040128c28a008489411220c091004506821854e2040100c820216b2028420380310280380a0720359120021224188148224401141a08908c28a06194018122082520f501101c0518122008a0d000c40403201111008890e1c103e40803118018850f181178c08bc6045f300338060c4083620492086900e40a07203420292c80a00380a5040b06209008a0c044480403201445ac8900c28a06194018122008a0c412901010b1022a2101c0188248018300e02882510412900403201445ac89000450601c05011418100c8044440222418122040128d3300499813d4045e30220e406900684203820060d003443024401141840128c28a0b2060080858310281881404032400c1a08190045061004a181220a01d0b881201c053d600431028080641010b590142101c00f9020720303940ac8900109126145030ca00c09104129078c08be4045e30220e406900684203820060d003443024401141840128c28a0b206008085831028500e801c053d600431028080641010b590142101c00f9020720303940ac8900c28a06194018122082520188140403208085ac80a1644806145042038186500604888407006205007015040c880183400d10188480450620948062050070144128801c05020190a01d1080e080183400d1031028412882045434e400c0910200947c808ce01831020d88124821a403901a101496405001c0528205818848188140403201445808a0d644806145030ca00c09102021690068420380310280380a82064400c1a006880c424022834e0181851400e406840704e014008a0d640c05040b0620514102c90350c4092410d22101c188106b224030a2801c80c0450606212062050100c82021601c051812204042c408a884070062050c09100450682064400c1a006880380a20944080251a66009330278c08bd4045e3022f18117c808bd4045e3022f18117c808bd4046c8900188140228341130208911044846145030ca00c091004506209480e2241205a1200d004032400c1a101c00e4066145006205082510408a8b224001141807014045060403201111008890604881004a5903001c80c202168407000e02a0060d003440c40a01141a08981044888224230a281865006048802283104a401c80d200d06145008085a101c100306801a206205082510408a8b224001141807014045060403201111008890604881004a3d4045ea402d3300499811f2040188c00c42830b08590142c88210430a07205042448411480c4240c4120085a08251060488800620802531020d883020720303940af808138060b206028205986410044486141430e080070241086078c08862090825102021630244062090310490030682064011418c091020216801a200f01831048412881010b18122082520200940c412104a20100c8202163024401141807044f181169c80282059206a004506b2240062090825102021630244400d12401a0188248018341032008a0c604885040b400d100780ca0816481a801141ac89001882420944080858c0910412901004a282059206a16448061c1006209082510080641010b18122008a0c038226998004e409ea022f181178c08bc60441024cf181169c80104d40711409035061450082290c091004506820646204181024c131481010b194940a01d16448004093411210c0911640900121308085ac80a1040c807203282059206a188124c4083410d201c80c202163024403940a0819138810801a240031031028fc0113e4084103220060d0034402283080250c091020216062123c6045e3022a08161010b1f01414102c90350c409262041a08690202163024403940a0819165210b224002049a0890860488b20480090984042d64050820640390194102c90350c409262041a086900e4061010b1812201ca05040c89c4083f00460819100306801a201141840128604881010b03109278808500e861c1000e0894102c903500728103901ac89000c4240c40a104a204042c604882094804e40818850f18117a808bc604418850f18117a808bc6044188506161078908880252c81810030682064011418c0910a0816098a440031040128c32805040b30a282089082009420944080858c0910045060403200909a78808a08166145030e08031049044841004a104a20100c8202163024401141807044f181169c803d40454102d88124c4083410d2210149000c41004a104a204042c6048807281410321e3022a081661450104d41206a188124c4083410d2210149000c41004a104a204042c6048807281410322710212c414801a2104a2082521000c4040320620514102c41350481a862049210149881060660a04c52185141044841004a104a204042c6048807281039018310480806401213282058826a090350c40924202931020c0cc14098a430a282089082009420944080858c09100e50207203062090100c8c382001c113d4045e3022f18111004a104d427110090350c408302049826291640500728130a2804042c208a482242181222c8821080a480062080251865010034420944104a4200188080640c40a3e2045f8022f90116145008229081151044841004a104a204042c604880728103901831048080640121330a28041148408a8822420802508251020216302440394081c80c188240403230e080070447c81061c101812204042c1881480062080250825100382801c11031090188501882402283411210c0911000c41004a104a204042c080643292808085a101c10448880183062090c0910045060403200909831049044841004a104a20100c8202163024401141807044f181169c80282059206a01314802283411210c0911000c41004a104a204042c0806432928400d10825106048820948400310100c8188245040b04c52104948903506145041121040128412881010b062090c091004506040320090994102c1314841252240d4185140c38200c412411210401284128804032080858c09100450601c1134cc01ea022f181178c088802514102cc28a0209a84e2041206a008126c408304c522c80a00e5021010b42029208908604888006208025186500f88117e008be40454102c41350481a808025082510202163024401141a0819188106098a4062050300a8a0816209a8240d4310249080a4c408304c52185141044841004a104a204042c6048807281039018310280806401213282058826a090350c40924202931020c131486145041121040128412881010b1812201ca040e4060c40a02019187040038221010b062052089086048880062080250825100382801c11031090188506161009c8100505ac81800a522012130394081ca100c42430b0830ca003104801416800620802520060d6404861c041812204042c038286190400e04840128f18111004a0e2281206a0903120c61403852041148188241010b59014310248081260621230a2831024818c28821a4020499851406048802283410322400a80c4240c412400d12001881f140b20280385221014808126614500822901884818824800620802500282c0a5286145002049a401a00c4240c412400c1a081900450600a0b080250826a0f580161940400d12001880242678c0888025031048188248018341032008a0c200943024408085831049003448006207c50031048045061004a1812204042c188241010b4e030031048045061004a1812204042d388800c4124202901884818824822421812220018820094801837c404608190f980161940400d1200188024267ac00880251e30221882402283080250c0910202160c41208085841149080a4062120620920890860488800620802520060df1011820643d6005865010034480062009099e3022d12504998118584040128a0816481a801141ac89000c4240c412080858c0910a0816481a804c520310482021632928400d101884988124821a4020499851406048802283410322400a80c4240c412400d1200689200d0062120620920060d040c8022831812214102c131486bc00880252c80a10030682064011418c0910a0816098a403109031049000c41004a00505986501003448006200909840128f18111004a0e2281206a018c28070a40822903104820216b20286204901024c0c424614505901401c291080a40409330a280411480c4240c41240031040128014160529430a2801024d200d0062120620920060d040c80228300505840128413507ac00b0ca0200689000c40121334e40040128188241010b18122031048202160621218122008a0d040c88018306209200688188241010b031090c09100450682064400c1831049003446bc0088025186501003448006200909840128f18110c41201141840128604881010b0620904042c208a4840520310903104904484302444003104012900306f8808c10321eb002c3280801a24003100484cd390078c08b44940c2c2013902b20280294881ca040e50830b0830ca000484c014160621206209200188200948018359012187010604881010b30c820070240382208428042180088900202a79c00904860210c0003c0b2028591042086140e40a084890822901884818824010b4104a20c0911000c41004a62041b106040e406072815f0102700c1640c05040b30c8208243004448070a40085a2401a1080e00708303109031048080641010b1812201ca08014161004a30a28186410412882090c1022a0a01d01390279c0081112007014c382001c09000f0100540108604011159101186404c3a0000418000a08002840040c),
  (0x62a332538689898d301a0a1808080808080ff, 0x1013400d1200188003c0084280111100780c408a80c414400d10007801085008430400310088880806830b080310a10440c03c0a2c0700390280502c408a80c41400406a00188044440080d0201a2b80c0108600101336608200688045063024420881808888080682004c08025040128044440101328a08800780a2a0290068104a40210a04121201e0500a05881150188280080d400310088880101a0403436608082424802a00843020088b046056440400418000a08002840040c),
  (0x62a3325386898a8b301a0a1808080808080ff, 0x400980101510026100444108500080b484d00028340182610452028580142440202a2010d04244904414003c09098200a068c80b1640500228359030042424802a0801c2000f0080131003844110508025000780400982004c0080a80304c2129040111004059b50400a14801e03004058100d01086008428011122001896440400418000a08002840040c),
  (0x62a3325386898c87301a0a1808080808080ff, 0x11120088880444400a05005019b504164404001410020c0002840040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26880000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x62a52a1b868b0a8d301a0a1808080808080ff, 0x3f00120302901c0072100390401c810001410020c0002840040c),
  (0x62a52a2b864b0a8d301a0a1808080808080ff, 0x178080a41400e0a029030171080bc80362083b0009d8800001410020c0002840040c),
  (0x62a52a2b868b098d301a0a1808080808080ff, 0x748812006881c808001e00701210440c20288040340040690014804058101050201a00404dd08040e024400313d48021d1400ec80072100390401c810001410020c0002840040c),
  (0x62a52a2b868b0c87301a0a1808080808080ff, 0x282201409072100390401c810000a10020c0005040040c),
  (0x62a52a33862b0a8d301a0a1808080808080ff, 0x1f100001410020c0002840040c),
  (0x62a52a4b464b0a8d301a0a1808080808080ff, 0x5e0202e21017900001410020c0002840040c),
  (0x62a52a4b86898a8d301a0a1808080808080ff, 0x22b060016a002a0040698102803812a0068621282c05808262230b0408482842510e08060d88800909a801a1800e0008ac1012610044cc08902024c00505904c4441688199813020510044c0101a040343022813d0429f80107e0107f0031881104348822447420101ca101b108050a4011120e70067380379c009012600282c8262270403620323a10084160620b44600381811404049800a0b209889c100d880c820b44742013000c8c0824801a201849b001c00141660412084a20c002d00306c60243d800d04c45880c8e84023020520068802426c007000505981140212883000b30224008a0d8c0c079c0082858007030080680d8a003f02014291602c04131128209ba1008c08246040a200898100d01b14051b01770100c2c11602c030b01751010666041b8022024c00505904c45602c030b04084a214104c022a86040a400d112d00eb68036045027a0853f002333020fe006310220869104488e8402039420362041b108050a406e020088900380a001e008e808370400101a02222028520088900101a0403408e808370401b1406045002858007024003c008430042140362800380a050a4009099810481b14005091028581810280381801c0502852310191602c09008b5804502982841688181917403000c24c04506820646003814104dd08043000b08e220370101915001213028488022b01b1406040a00e04802034a0826c8412064540300b00a12201c0c00e0281ca11800e08206401141880930024260d8a0101262801a1800e0c6024580b03a1008024260d8a006e00ba01806001601c0928209802034c0814c406448045ac022814c1430b400c0c880c24c1b8080c8a8004563001c0c081401c090040688093004506c6060580b03a1008024260d8a006e00ba0180a0826301030842600780cc0824040343022100078023a020dc10028520142c0c08846041230205007044038120080d0201a0007801086008428011122001888262230b0408482842510e0806012131012610044d400d0c00700201a0809308022605094004561811409e8214fc0086e0401f8041fc00c6204410d2208911d08040728406c42014290044480c41400e060100d01b1080d881302280142440551401e03511052c06046141810944382018881b019150c019163028019831908a0050b0039423001c1040c80228310126181048802260403420988ba8808333020dc0806e008300b00444801c0520089880128c0890001e008e80807044202900842808084b188081b90000418000a08002840040c),
  (0x62a5321b864b0a8d301a0a1808080808080ff, 0x440c80a0340620900704408064901a004214200990a0026028a42012a004055880240115410484882430a26800c40a0501a00a2900380ac4012620283100c0108600101500406a88910a268000a0b014448070140510a8026401452100950a2406cc410008aa14054188024c4050620180210c1004c81034428980904c50a2620209091103202e20417108028a440132040d10a26020b88401452104c50a2620209091103200a225004c800a0b0080a880131a8104209440808180282d884280202c28205940541880a0c4030401320c280c440c80b881104a2004055988040c40a0620902e210051480b8840145202f010038280c41205e023101080514830a0318580a8891043a022206405c408825100380a80264104a2040d1041212209055113000a224178080a414062050108d0022a8501501048488819040098802641022a0825100382801c0505e020811501710801154280a8082424440c880264104a20070440202a0a034062050108d005118028890295802e210178088026410026004550412882090910482a88981a81045015001444a00990408a80288910026004550a02a02094400e0a007014021680c4120050582e2801086008428480d004040d000c42bc0805e4024060520380001410020c0002840040c),
  (0x62a5321b868a8a8d301a0a1808080808080ff, 0x82431000c41014208081829048148140d88406c4200822c0a1280c41405205082424038122090c280a814004d203402004c010150080a8800a40d8a004214040d10614180208b280a80824300381240052100260100d0412881010300e02bb88001b820ee40006e4024060520380001410020c0002840040c),
  (0x62a5321b868b098d301a0a1808080808080ff, 0x900a21103410095005112c802a104860c28286160800c151022a3001c04120a0e404480510100d0a2220028851048283901120144040341002600a224020262094400809900148400980080d010160100d0080680080d100260080b0800a40403400e0983809120340800620745003b201a230051140288811444041c8400e410072042406052038000418000a08002840040c),
  (0x62a5321b868b0a8b301a0a1808080808080ff, 0x801300202a2004c0040584040ce3c00c426000f019c7400a1806901a00701204040d000c471b000785003d20120302901c0072100390401c810002060020c00028400282),
  (0x62a5321b868b0c87301a0a1808080808080ff, 0xa088050241c8400e4100720424060520380000a1000a080081800830),
  (0x62a5322b858a8a93301a0a1808080808080ff, 0x530143280a14c410c007004218006844003c0a6220180848c0520a342001a140085a090190804a80c03405205102508080580202a000f0298880a3404301481808494684003428a6208400c1b001c010860801a240031029028180680620a00d01800780408a808489052050300d00c4141105400d018c0424201c8001e0400c1806844804a8c0070204a810250840098801a2000f0018888188180c41465011081151800e0800620060581889010860801a2000f001888818828ca0221022a3001c1000c408430042180080a81086008428006058100b0a34080101520489200689000c40a40a0601a01882803406001e01022a021224148140c034031050441500340630109080720007810030601a112012a3001c0812a04094210026200688003c00622206206031051940442045460038200188018160622404218200688003c0062220620a328088408a8c0070400310210c0108600202a042180210a0018160402c28d020042d1040940c03405205102509000c4400520882a00680c602902004c2012a298820a340880183600380210c0010261014408082946404a3600001410020c0002840040c),
  (0x62a5322b864a8a8d301a0a1808080808080ff, 0x101a2004c200290100c822222c401218406100148014167121438d020080a8080640202a202858c740063a00010b408072200708003c04044a6a80a288191040940fc0104e40b10109000c4400521403a0441500380a31814184840c740002168100e4400e100078080894d5014510322081281f80209c8118c0a044150612102004c62021200188800a42807400406807024014163080c18484044540038223080c0882a00282ca26805124426228338101880a0c4042400310100c801416001e0400310100c801416111110211a1c6810e36003982408072000781003068026400505840390003c08018340132144845004c800a0b2890a10142c6134031d0004e42021244988a00409301045a081a18802480183000f00a01d003c0651214000f0144c04a242200a0b04a4a0c701010922204541012520812988084100e4400c1a00990014160423420029200708201c8001e020225354051440c88204a07e0082720588084400521403a04444401416111110630a039810f320131c04000f010142ce340871b001cc12200708201c8001e020225354051440c88204a07e0082720588084400521403a0c6050038220202a00e08a88191040941111101045a0060d00384a2064410250444440411680183400e10042d002168100e4400e100078080894d5014510322081281f80209c811403a0c6050038224005262021200188a220601c110882a0c2420400982004c00e048040559c004ce020672000390801c8200e408184a00c241061202001410020c0002840040c),
  (0x62a5322b864b098d301a0a1808080808080ff, 0x282c084680423400f01835240612100202c00a05b100c00a16005091042180881a00a1600c412062050280d00510a512140050580282c0846830908005059448501a920c8068208a8104448140680ac09094c08c242004058050b0014448881900101a0202c00a05b100c010860010131944200a2900a106c40606201120018882206c5102184a00c241061202001410020c0002840040c),
  (0x62a5322b864b0a8b301a0a1808080808080ff, 0x4009801015100260210a0010160202c04214004054040580842800405a00188080640080b0421800202c04058101440808283f200e3600001410020c0002840040c),
  (0x62a5322b864b0c87301a0a1808080808080ff, 0x108600842800a088210a0028128006208481bc6403e54011010500502aca81121302001410005080081800830),
  (0x62a5322b868a898d301a0a1808080808080ff, 0x1000c441103770103b9001dc4000fc80184a00c241061202001410020c00081800142),
  (0x62a5322b868a8a8b301a0a1808080808080ff, 0x2004c0080a8100d0040542004c0421400202c800a4010150201a10014840098084282002908013040098010150421400202d000c44005204214200188400982004c0421400202c2028810105754807e2403d3201ee800f72003b8800e3600001410020c0002840040c),
  (0x62a5322b868a8c87301a0a1808080808080ff, 0x282201409772003b880121302000a1000a080081800830),
  (0x62a5322b868b098b301a0a1808080808080ff, 0x64c8110440c1c80810144400312001882020a01c03785807ca803e3401f4a00872100390401c81000418000a08002840040c),
  (0x62a5322b868c868b301a0a1808080808080ff, 0x4009801a0a18884080130108500080b63110318900034060c02c052090c4030108500094a04248901128622102004c0310a10014803406001e06311030818081a06c20120620a029048080680403400609bd2802108500080b400313188086340831b00188a00c441062202001410020c0002840040c),
  (0x62a53233858a4a93301a0a1808080808080ff, 0x42a88c08a2288a2146404018160422a48111029024003c00a82a0620a2d08080116420454006058282c01481201015100261465000340a01a0308122200188e08905114402115240888042d001154400c1b000c8a3402060a400459140848408a800c0b00d0a01ea05684042c44802115102449003060115418105006850a00a8060a40601a006814018167154038e803001c0a340290222000f014650003406102440812204090803406060a4400310282c0a2288c003228d0088115001816008b200d0a1408481416000813008aa0b1120a328080183288a220060c0181651a0428d00a40888003c00d0944003100680c0c148102440080a804054148120402c010540210a05e810b42040785003d200a360000418000a08002840040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21900000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x62a53233862a8a8d301a0a1808080808080ff, 0x620818020340c81650054281092401902060690222591040875000a14820909000f000822d940c0ca022600191c65001b14001c09042180102c0044585005420089810244082e05021218106037011200c801c0510ea0029028181500842800e04b2910004116801832802a004054011580208b281090302a008122c00705111408740443a8001c09052050070246041820909052050210c0081600842875110338281940c05110359110000780a26040d8a0010150370404128800a0b62081b290204128800a0b650241281c1940a04a45003205836280412120c0a806c42029028003c00202a252240855400141621d4006054036210148142045438f002c8180e34020d8a028901944c05f4080c4181650303281400411601c09042180102c00816004091650303001c194090b204403205ac8880a042420909104a4029028003c0b204465028082424412900a40a000f012912120448ca0486503000822c1b14008430020580302a00816004091060540080a8108500d8a06503001902d644400a40a000f00102c0081220c0a8010150210a01b140ca06003205ac8880003c021d40052050871102060639844976045c65004121220948104a200282c1b8104a4482810908115014814001e010e8200282c4128880183590223281801b14001c09042180102c0181500dc04010458362100202a0dc10100260409100445850054200898105c0a04243020c06e022401900380a21d40010458070241b808c0070020b814015080226012131022a2401900380a0d88401045807024412122094810026007024181505130206c5020060c4128871d0038f001c7100e38020d8a028901944c05640c0ca06025228329100055062004c05205040911800e08204a010459011280381201c05060540142140101a01015081210a01d0148144005200505b001c0011585021201045b105080445801c09181060409100101a400520080a802034204842004c2002900822c044585005400e060c0830400980dc0408122007015003060d8840080a900148204842004c00e0484740d940c040052100260409100380a8018300456029028604182090c20029080130204880080d0320581429004116ca06006c50007024148140c0a838e802c8881882844044a03205840c0d64440c007028109100148041162094806054080130800a401015100260302a001416c4142081210409119c140ca0607d010338280c3e0006e03185822c818020606b222038e80014291940c0c007065024140848800a4801835902201902c20606b2220104a40302a00a0682004c1002600282c2048801c05052051001480202a102420080a8801301815001c0906c50144c0843a02001e0004560022b00445801c0918106029028400985005428809a888a16444040052009098409100202a0d8a006054010244081600dc10100260409100101a30b04289880105c0003c0ca060410253001c0a04284a448104a40409100202a4a4506522001902c0a0682090c104848c2c10003c01090b591100409102048400a0b06e08036280038120a40a042180102c01085080062591010362041b900004180010300050400142),
  (0x62a53233862b098d301a0a1808080808080ff, 0x14449401500510a22064620b00824240101a85181628a031440882206209440050581b0140242a00c15062088210a00511202885590242c882003c06084300060ab2102818822001e0642050811516440430a05104a4040c0c82206209051103400502c003c02a4480090a831045aa420b204818502ac8120a2604c41606003808252082206209051103403104401416084300760800a214a00a8c5140428c081420c6140a090aa591012c812018aa001215011151401512044451302076083144404129020909400c19045410034441103104828881900510a00c1502841831044081220842802058088190082e0209441048290454082206c0070428c081420ca042450214590242006880a106001e011032082424412904110320889082510014160ec10014448102c01086001013036028048540182a0c411020488210a005112b204859104140150028160222a181050881a0440c890222000f008115041288209050818290440d800e0028892802a0102c01086001013076023145010a302050830744203b02040098102441048490440c4120a220640501a002034188222a4481848183b0416440401215062a803a210a00a8b2048289813105818a280c0070202250825208220620905110340310440405800a0b00f01ac89008089410242020b8082414822a041111000f03201a0822060c4110101600a2241d11085181028418102c01086020454104a20824142060a001e020881b001c00101a851812810a00282c028160a414028418105c041288001e020881882414822a02090911032101128a042805083281092c8120014160140b0501a00a23003c06b22400760803a22005112040b00421800404d000c4b22040745003b2018a300004180010300050400142),
  (0x62a53233862b0a8b301a0a1808080808080ff, 0x1002600405440098084280204880202c1e82010244004058210c0081600101504214010244010160202c38d0103d041000c471b005910203c2801e90000418000a08002840040c),
  (0x62a53233862b0c87301a0a1808080808080ff, 0x1a820002060020c00028400282),
  (0x62a53233864a4a8d301a0a1808080808080ff, 0xd420205e0402e20417900004180010300050400142),
  (0x62a53233868a498d301a0a1808080808080ff, 0x104a40825100141650054481110048540281600c150204a80a214161060c894100260825204128800a0b0090a80502c148120080d0204a80a2140182a500546a03010454082222001e017e0063e2021d120084280105402c0a9821447044800a0580485401416c0070050580030541481204095185029c1110408a890222058150078141882802885042140082a00812a0c4140144288013010850020a8004068100d00806830a05114c090454041212ec0606a0303001c0a2406fc040052048282c0108600208900809840910020260842801054002034003c02004c081221001481086002089008098100d1000c42ec086a10103a2801d90000206000a080106000142),
  (0x62a53233868a4a8b301a0a1808080808080ff, 0x801300202a2004c042140082a0010160f41008122100148003c0102420080a8100d0800a4102421002603d020051060c02c042140082a0800a42004c0080aa40890e3a0001e03160343509001e81005091042140082a00101671a0207a08200188e3600829816a10103c2801e90000418000a08002840040c),
  (0x62a53233868a4c87301a0a1808080808080ff, 0x16810002060020c00028400282),
  (0x62a53233868c468b301a0a1808080808080ff, 0x80130422900c41405054029044003c0040341002600202c6340831940108a200680c20488102440812100680c08068800626a1010210c0041600f4100785003d2006360000418000a08002840040c),
  (0x62a5324b458a8a93301a0a1808080808080ff, 0x62180310500c44401a1400d01804550812a030144400d10040544009808034000f0040424100680202a0401a200188836201055000605805034188180c4300204682421401164011540310600681403406a624001045880130040541055006206143048622a041b01530300188300340a01a035312000822c4009808034694410c0510188600c414180a2080131000c40202a0401a10014804054001e00310510014881206c007020d88298820812a0101094003100204ddc400001410020c0002840040c),
  (0x62a5324b464a8a8d301a0a1808080808080ff, 0x401a0242918802440052100260100c8100680080d048580007800c8500640a6203010044c03822801831002600455018428010152002901024c12148012130204982424412160090a40090980822c014160080d2002910014840098080340080a802034400980642800e08880131241140409320029248228622a01191100456024290081260208b00406900148800a42004c0401a03089018428010151002602429002426cc22041034310180802260642810026024290121600643003214310180802268018300406880130800a40803463201030850400980101502049a0060c1214801213661102081a1880c04011320029080131880c040113032090190c144058080340321400078010068c40120080a802034100688006210026080130800a4c401201015024250184480c2140321400078004116b280a5941424802d040d00115420029030890184280642800e08b100480202a0202a010150200d0612083080c771003308086381031d00184a00c242061202001410020c0002840040c),
  (0x62a5324b464b098d301a0a1808080808080ff, 0x401a100148003c00202c0401a00404d98440028a402841b1018188044028850285800a224440d0402540610a0308c01846000a0b1941410440d8804430904400310100c810068080340040690454082222cc202184a00c242061202001410020c0002840040c),
  (0x62a5324b464b0a8b301a0a1808080808080ff, 0x10026004054400980080b01016004054100680202c00405a00188080640202c01016004054202901010938e8033080921302001410020c0002840040c),
  (0x62a5324b464b0c87301a0a1808080808080ff, 0x3988014850114480888880504420290014096612003e2055c440a226038c80b30881000c400a0500501baa80398404004180010300028400282),
  (0x62a5324b85898a93301a0a1808080808080ff, 0x100344001e018aa00c51114c404204540620600302c812062004c008aa10254008058001e0400c1b001c081206409121002604154001816c0070180a21024480340a2004c008aa1025400102601a05180829001486028850c0328680906c04812064091121c9810254007160a62080310500e0d100306038a400d0a0c05100340a0620c07c5000302c003c003a84411210300d004506084890085a30260480894001e02048190645007068a620820029004550034283014400d0280302c812a003a84411210300d004506084890085a3026048089440052008aa10254081222001e02048190645007068a620800d0a00302c602880101502016200189000c401a0300d028c0414800a4301442860194340483602409032048890e4c0812a0038b053104018828070688018301c520068506028801a050310603e28001816001e001d422089081806802283042448042d1813024044a000f010240c832280383453104100148022a801a14180a2006814018164095001d422089081806802283042448042d1813024044a20029004550812a040911000f010240c83228038345310400685001816301440080a8100b00340602224011110f502062a8030144400d1200189000c400c0b6003810240c0202a80183400d110244820aa000c0b600380c0510812240081320029004550018168006220029004550602882004c204a800e2c0022a810550180a2200689000c400c0b204a800e0d00342800c0b4003100e24404506801830085a00302c80894084910601a090190404948224220488806845000c400813008aa0c05104009801a0501c1a2089080450601a14400c18c05100340a00c0b400311001480340a0101540031100148022a84095001c1a0068510030601a0500605a001880712200c0b20225021244180682406410125008a0d044844091100d08a0060d000c4008130080a80455060288010b453104018831000c401a0300d028c0414800a4301442860194340483602409032048890e4c0812a0038b053104018828070688018301c520068506028801a050310603e2800181601a03011120088887a81008430000f00210a00202a00813100262001880444401015020160f50208122210148042140404254c40800418000a080081800142),
  (0x62a5324b86498a8d301a0a1808080808080ff, 0x3188086381031d00184a00c242061202001410020c0002840040c),
  (0x62a5324b8689898d301a0a1808080808080ff, 0x20029008888a2806309042002900888882206ef000800f0145404822a00843020888bb8081dc400c6202184a00c242061202001410020c0002840040c),
  (0x62a5324b86898a8b301a0a1808080808080ff, 0x1e7003f300171d007710031880921302004180010300028400282),
  (0x62a5324b86898c87301a0a1808080808080ff, 0x1cd401e6a00f350079a803cd401e6a008050280280c04448090b00620a02524012910022240050180a2880444400a050144180aa08055083d408000f03b88018c404002060020c00028400282),
  (0x62a53253262b0a8d301a0a1808080808080ff, 0x3e020801302009400a0b00e0a01e21018106c8050640180102c06041480062080250105c00a0680c083640283200c008160001e000505804551900a0c8022400310c082861602b2044104a20080b1982200202c02048882424440c801015640090102c008122001e00604181f010038280c08303c422c8111900a02004c0802532004964090b22085912001e2040f900001410020c0002840040c),
  (0x62a53253458a4a93301a0a1808080808080ff, 0xc007002115005034202160600d400c190240c0340a010150401a102540018165040a1022a031050188183020c000f00801301212801015100260082a00411250450282090c08300340a001e010026004550812a041b0120481b001c00411200813100260c0829684104091128205000780a08a001015020160082a01006850450282090100b0003c02004c0401a00822401026f824020481b20981004c8942225a10103c2056848030244490510c0911241443020c181220c0830a08a00140d282281410486048801a050201603c2041e120008b20401a03d01018818001e010026141140a08243020c282281410486041801a0504d4803c2041e12050450282090c09100340a008b202016005034188180f084078480310c00c01a001e0100260242500411201a11400311c1901684043024428221200188a18067064028680be0901000c4409036413003c205684808006200d0183c2801e90000418000a08002840040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26940000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x62a53253462b098d301a0a1808080808080ff, 0xec040520a03a2100a1060ec040520a03a2100a10604091020580200d008160800620520a200188100680803400406ac89001d8200a430014448102c1000c401013628c003a2801d900001410020c0002840040c),
  (0x62a53253462b0a8b301a0a1808080808080ff, 0x2004c0080a880130010160202c0080a840128100680202c00405a001881e8200f480068500342401a102001410020c0002840040c),
  (0x62a53253462b0c87301a0a1808080808080ff, 0x7064002058141140148500141102048805025d5401b222038c80be0901904c00f0815912003d041000c400a050050183c2801e90000418000508005040040c),
  (0x62a5325385894a93301a0a1808080808080ff, 0x60038141028a08a01010b400c1a0068881206c0070400c1a006888120601154008aa10254181304802644a1112d080968480402541812200685007502084301022a141140a08900d488100260ac150400980f08810a84800780500e8b42020601a0210c1684080f40400605941028408a80d4880114180c2441e1109002a18105006845800e03024408085a0060c1806808430400d110240d684083024408085a0060d0034440903008aa0100b00202af82405a1012d09006048801a0328680906c05b00a040903600382d082060414001e028680b21140408a850c03008aa36014081206c00706044189841418068d800a40132008590080589422206a4403d200e0c80d8440008aa302608408a84025400d0a1411400181641a505a10101822568480b420818122106c05b00a0c08925a1020022c8022a840903600382d08206041401154204a8043424022a81010b6c220081150a08a000c0b00d0a080131f04800fa8020d2820099128444b42025a1200c091007502f82405a1012d09006048801a030421800204df0480038835a12000680d000c4008b22820910254001816c007028205200188a1a040309107806035240003c02004c06a4403d200010261004a600382d08206041401a14086848022c84c302001e02012a008a8803428b4208008aa20060c01026b420260038081150a08a02c44401c419c1111b08808006200605b6018021a12008b2130c080455020216001e038320008a0c5e409008135a101081150a08a02c44401c41b61101000c45040a07a020352201e1100c034062060210c1684080f40400605941028408a80d4880114180c2441e1109002a18105006845800e03024408085a0060c18068801a220481ad0810604881010b400c1a00688812060115420d80b6004968408c00325a1040c08280342810d093822236018168014b404828224000780045064025400d0a2d08218006450d016c2200022c84c3020f4041022a141140018162f1046003820060d003445040a20481941048a08a03024408085b001c0a081450412282280c09102021680183400d110240c022a8060890601a00204d87408d806028601ad0811684100f014030540210a01a9100f48018105006850018165040a062122001898110694222008aa00684801026b42020115103d010408a850450010b2141121000c40c4242820510095003428b42080780a0182256848080183401320c0910034060402c01052008215800e040903042180182a006122409500080a8100b010850c00701203220060c81206020a4008aa1411401881850412181060068144009802085008aa102540836020f09020481b001c01086000813100260c0829000c480062080251001480410a01a035a1042d082060414b4048600380182a0109120c03401052006814400984095020481b001c1684100f090383081c1809680c000c0b28205141048a08a050d01400311001480410a01a0304218006844003c003a815a12003c2041e140001410020c0002840040c),
  (0x62a5325386298a8d301a0a1808080808080ff, 0x2224011110302a00fc025040a00e04800780e0c8030244383200c2d010030650450181220102c0081220c0a8620a80c2824038123020c004068210a061610b2208185a0008890003c020944005058ea223f4101504120090990044c044489002a620a8036280a082401c09060540210a008122040b028205000780045060dc100050588251020216c007006054014214500e87061010e80800780804a85040a0111200455041288209091022a141028a089040254282280c0910500e87061010e808007800444801c0506c420142900a10a00a0b104a204042d800e0050a4060541c5c00e1e0001c05104a2008a141815002222011123e820243a025040a282090007800450601c09042180102c02021640113400c1a006884121220944005058302a01b8082045428205141120804a850450181220370101b108b220860019036280604881010b104a2082520014160503406054187c0063e0021d01000f02c88201b1403024408085b001c0412882094800505882424181500d88428209141028003c00228306e02008a0c1b1080c0a8020488102c0038120dc0401141836210038120c0a80421401024410860022240080a83704040098706402012a0c0910045065044206c421410280381220944104a4100148604883020c01142808a0c02426401132828180780db00c0d8060085818362801b14000a0b08085941028038120c0a830f800c7c0043a02001e0383200302a0014162045400e0480203440098402541812214110964048801c2181220040542160621d01620c120060c003c00d8a00281a00780ce0c205040a011419410481b14001213282090302a008122040b006e08036280014165040a00e048210c0081600842801112200189f4080fa200591010362041b90000418000a080081800142),
  (0x62a5325386494a8d301a0a1808080808080ff, 0x2b904401320c09100e4222004c01444ae22221391001015595042ca42165600b2a0203841a0099060488072111002604012805112b888884e4400c245570095040a0080a81024c804a803034014448c09204009801154282210085910034430244104a2000780a0a061010b7c0a07100c00381280264005058c082860418001e00224580282c06160c4030018488c0828003c0302480390a0401280891602889100260801302009401c090080a94102988024802641812201c84405150010152828184042d600c821d014801514102900344010154003101024d200d001c097c0a0770080171400842804218100950060680288918124080130022a850442010b22006886048820944000f014140c20216f8140a82053100498806001c090421800704417900802642012a0c091188304802642012a004550604883024218105082424560a89c0286390800c0d188024c40300421801c8440e4280b8143830102f01100344001e010e80b10609004c840254008aa0c0910604843020a104848ac1501702803034620093100c0108600309115c2220099001416040930141600c24403822c01d0620c1004550108501010b18105200709b03803020c000f000a224b881001c092012a0a01d02009400a0b620093100c00e422402540808588251043a02084280390888740401416402544003131004938050dc02005c500210a006068001e07c0221710200e4280b81428281887404179005040a10e820085900e1061004a008aa08251020216f814085c0a00c0d188024c40300421800c2440511201c0910026007015f048007281400c197104017108dc0026e02037100017102001410020c0002840040c),
  (0x62a532538688ca8d301a0a1808080808080ff, 0xda102181220c0830a08240080d008aa0c09106041850412004068100d1b4204051c4005058c0828604881010b008aa2401a0802269002a6202a0322a0a0824050940080a8100d0400982004c282051b7003b420420944410e0002034400980101562032208700800a4209446c03010044c616082090c181060100d008068504126d0812001880202a1004a0201a080130580d00dc084803400702443a02050a40090980282d2005401154104a210044d880c8c4244064540022b00a12801015580322087000101a4005210026310191b00c040113400310022b0a08149006800e04814250a0814820e00080aa00188a08246dc0090e80814290108500843006e082401a0022a84011308085a400a9880a80c8a800456014251600c80509428209080130a0814821c00284a141029041c080062200291b7002604883020c28205141049043802004c200290100d1b42042094410e808210a0400980842800e048370401b102050a402842a401a0022a84011308085a400a9880a80c8a800456014251600c80509428209080130a0814821c00284a141029041c080062200291b7002604883020c28205141049043802004c200290100d1b420421d0410e808210a0400980842800e04b68408412880dc1006c408142900380ad840206c42200188041440208306e4020860504340001410020c0002840040c),
  (0x62a532538689498d301a0a1808080808080ff, 0x288901052008214a0814504482012a0c09200410a02889100260c0910822062090910486104444041480080d10026141028e0c804025418122008a0c045440140b042488300b00101a2004c01444941028041480c4146c0112400a8a2a2041150208888007801d028801a2000f010454082206209481048488251001416802646c20101c890045443020a0390a00502c0101a060150740a02520c8220620948000f010444440098028890664403b200a0814020a4104a208252001416022a2181050c09200e4285040a1002610454082222001e0400d1141140822062090910486000780822a0302441002601c85060414204541002602422c40098084890740883a0501d8202004c014448082900182a0e89047c404210a10034441103000f010440c82222c007048015018054003c008489011510c09106049041103208888c092001416ef000e394003ea01b08045040a1022a0c08281215407214030580242a80242a02283181050b01c00e10606c050744083a220822064111128205000780408a83020a181240242a80e4280b883160340182c01d1100cc880300a80a2250034441103000f00825110034408489208a810440c41290001e0104a200282c045063020a0390a00502ca0814204540305800a2240182a209050620a0210a0822062094820888b001c11f10100c150620a080130108500080d010428100d10034441103104848007810034408489208a810440c41290001e0104a200282c045063020a0390a00502ca081420454104828182c0051120c414004068082140101a2004c010428100d01086001013008098210a00101a2004c200290210c00202604034010522001881d140001410020c0002840040c),
  (0x62a5325386894a8b301a0a1808080808080ff, 0x4009801015100260210a001016400520080a8100d0800a4001e010026141048108504005208025000780400982004c0080a8210a001016800620385001c2100e102004180005080081800282),
  (0x62a5325386894c87301a0a1808080808080ff, 0x42180210a0028220842800a04a0a6041e140000a10010300050400830),
  (0x62a54663458a898d301a0a1808080808080ff, 0x40130100680402c000f01844082121808034020160080a804054010130245401aa052c0509620841034042520091120402c084848501901f402c806403540b208912c408048856d90077880142302e1180308a0184440c220200141000508010600040c),
  (0x62a54663458a8a8b301a0a1808080808080ff, 0x401300202a001e00401a0080a8200980080b02016004054003c0080340201600202d000c41004c20029100148010162015010088b78800e3a0000141000508010600040c),
  (0x62a54663458a8c87301a0a1808080808080ff, 0x36a803bc40000418000508005040040c),
  (0x62a54663464b068b301a0a1808080808080ff, 0x100c82009880062000f0080444080640202c052063100480341401a030802600c2a006148c40420185400c2918808401a0a00d018068280340640052000f00200d0040588006208d8433084022290201114003100202d9840400141000508010600040c),
  (0x62a5466385498a8d301a0a1808080808080ff, 0xc00260c40a200290425100381201015084860070444022279410bce0058040c632086014206205208908420a84005240031100149000c40408b700c0a58181040c80408b300098310282121821144400c1a0890809512e01814b030208191000c40620a07c5001a2a06328001c09100a8100148402a00983406205200188212886010318e0218040c038283190407c5000282c0c41431c0418c8218004c03822201113ca084310280805401c09080261e70020380a001e020029200188632088404a2012a0212248089421144108829805081881401c1400e08a0060c0450640052400310425212c0c00408b100a8180508109120c40a400c1900149000c41094410882807014402a0010154a1222509200450696060020458042d0014160620a0204598004c188141090c108a220060d0448404a89700c0a581806328082064100a8100148402a00983406205200188212886010318e0218040c038283190400505840131000c420150080260188281f14079c0080406807024003c00843004214378081bc400962024b1100c640463a00004180010300050400142)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25800000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x62a546638589898d301a0a1808080808080ff, 0x2580a00915010948042140122252c0501094804214002035b40c09606003502812215bc04096220034418c1511800e0048a8102a42006880450604885030150501a06180a1045408026200189000c401e03035410048540c41482242034418a160461a10c00700245402124500384048850a0320c3405c02c04044a0601a200189908140402c0060a81a8140450696028186840122a00910a1406818680b80580080580222401111184409000c40222200809b201a0212900842808484a5881142302e1180308a0184440c2202004180010300050400142),
  (0x62a5466385898a8b301a0a1808080808080ff, 0x79c00fcc005c74012c408002060020c00028400282),
  (0x62a5466385898c87301a0a1808080808080ff, 0x11120088880444800a0300502bc64032c408000a1000a080081800830),
  (0x62a546638689868b301a0a1808080808080ff, 0x80260088900444401a03088a4040130108502011100405b18901f808101415410320025290448406214004058100d022218201110201a100149f1081111443ce004d4490236083d0241e85018300c003c060d01004058100d010860084286f010046c040340602224400313e2403f1801fa800fe4007788018c404001410020c0002840040c),
  (0x62a9321b858a8a93301a0a1808080808080ff, 0x100150034242004c2002a0210c001026a622028d0100680c82288101032088a029028108606d10436202298808d80480402c052050210c001026901a008081a00188d88105190128d8024060520380001410020c0002840040c),
  (0x62a9321b864a8a8d301a0a1808080808080ff, 0x1864101c80461c04480d018740120302901c0072100390401c81000418000a08002840040c),
  (0x62a9321b864b098d301a0a1808080808080ff, 0x302280824140101a4005402848b1098003c060d490028580210c0c08286045010482900150800a80080d00a05a101c010860010136a940354808d4810028a4480b020018820284950824a8c024060520380001410020c0002840040c),
  (0x62a9321b864b0a8b301a0a1808080808080ff, 0x201900405408064101420040580405408064400540080a840508010160202c020190040540806410142004058210c0108500202c0421400202c8220a9016040031040508c08880fc803520424060520380002060020c00028400282),
  (0x62a9321b864b0c87301a0a1808080808080ff, 0x210c0108500842800a08805025cd401d4a023520424060520380000a1000a080081800830),
  (0x62a9321b868b098b301a0a1808080808080ff, 0x1b90001c8400e4100720424060520380002060020c00028400282),
  (0x62a9322b864a898d301a0a1808080808080ff, 0x2002a200708003c02024a2890a1c2050612102024a2890a1c2050612102004c00406a381800281605091410250222d06114870d0010125181120c08a000c1500505840c0d444505001541085a101c00e8065015041025354810a242805091400e1181050003c0604482800a80502c612103080c184841400550030660448302282007080a1220080d2002a039009000c460414072010c2421000c4400542002a002034e1a00001e030228200188020260f0a007a400390801c8200e408184a00c241061202002060020c00028400282),
  (0x62a9322b864a8c87301a0a1808080808080ff, 0x282201409072100390401c810000a1000a080081800830),
  (0x62a9322b864b098b301a0a1808080808080ff, 0x3022200700c2028801c034003103704001016800620808280202c080640dc1006c500142c00381208430042141a90201b900001410020c0002840040c),
  (0x62a93233854a4a93301a0a1808080808080ff, 0x2002a104540604180a409050580007804009840054010448210c00102651a0428ca010451003406102440812204090803406010b4050580082a01d8100c40a3020a0210c0012a480183100868050340c1060c41218106140148188140b0a40085a181140c0890801c20085a0c0830a04282010d004a91a01c0a1284519015a110000780a328001a0500d01840908012a480183100868050340c1060c41218106140148188140b0a428ca0006814034066045030224040908400982004c004a9006814a00a41024200d01904540604180095210026040908822a02010d400e1080130204844115030a821c1810c0818801830585202c0b0188240422c28d02006848e3a006807028c80ad0880003c0400540760402902414160020890421800204d000c4b42020745003b200a3600002060020c00028400282),
  (0x62a93233862a898d301a0a1808080808080ff, 0x2002a00203440098400540421800404c1e82010244400e108252018822001e008121200708412900c411000f0181140204844005400a058302a0db8016c8143401a0322900a1060a40a3020a0210c15c141af080a002a080130204880080d0104581d00c1e802084300080983d041000c460414104a4040c0c003c06045018502940850014160c8a403a0183d004041160f4100605400502c1481480062004068409080101a40054042180102c008122b2202428c083c2801e900004180010300028400282),
  (0x62a93233862a8a8b301a0a1808080808080ff, 0x1015010150210a0010164005410026238380003c06802c511140028340a10a0222c302060c0830c0890604480620880202de488001e0334852114604a00a4b2a80302280242b0c081860448289029141c001826820681810614014818822010151002600202cd2148050a408e818c7404e3a0010303000f000202c1086008428590302001881d804ae880900261a00b0c081850052181063a81802060630909184069811401bc028a070076082081a0604185005206208bca802d005851205100262c81801d804084284003100a229644806040c08181a00708003c06044828902ac8181040d006c030760100304c0a10a800620812108013040098102440080a831044108500288907444080130800a8001e010026100150003c050052281092caa00d00586154030a808c2c04c08a0090ac00f01ac8181000c44005402842a0018801016ae88085209080130800a810303184848c2034c08a00de01410340801306041850052750301a00b0800a85120559030029049000c48006200445ac89001d8200e888014448210c008160040915910103a2801d90000418000a08002840040c),
  (0x62a93233862a8c87301a0a1808080808080ff, 0x1a820002060020c00028400282),
  (0x62a93233862b098b301a0a1808080808080ff, 0x3022200700c2048801c0340031080130010161024400405a001890a3400d8a000e048210c0108508006200e018c0830800a82004c000f0040910d48800208d556046bb0031f801eac00b5202037040400984005408122200189000c41024200e01a00188204840080b06e0800702410860040b002048a366016440885181352040362041b90000418000a08002840040c),
  (0x62a9324b464b098b301a0a1808080808080ff, 0x100c80405800a0d661080070499a821fa400f96006570084160a30b01661082101c0148603010530228100454080640202c2008a8290a0c08901014808084ba88108260ace420673001c1501000c401c0377100242604d4808001410020c0002840040c),
  (0x62a9324b85498a93301a0a1808080808080ff, 0x44480222200d0184052020212411143020a031028628127111038882031028012a4411052088a1001500281a714084c4c8298681281128404a61c88039810081160cc9001142b081c1012e0821a403105147840302e008489302060431488234831409388881c44108220a411143020a104450012a479c00804a90310284009831409388880c05108220a0140d10026100150012a400c0b2002a0068142021200813000f0272280c3c20941a028f00906c04e28107111004244981140e22024111121c9800e2c0018160620a06205040424003c0084300421400680c0444880062531011c4500e2a00002060020c00028400282),
  (0x62a9324b8649898d301a0a1808080808080ff, 0xf0181428861208801a204214008889dc040ee2006312001ca080a106c7280630302089080e4060508377010008891000c408428000f0318808e181070d00184a00c24206120200418000a08002840040c),
  (0x62a9324b86498a8b301a0a1808080808080ff, 0x8013020290010152002a080130003c008428080a400202c2029010109084819c4410188246040c000f00210a14409468068039408332058c0c08224207e4000780ce28106044820888800780108501014800405808891000c490981631011c4500e2a00002060020c00028400282),
  (0x62a9324b86498c87301a0a1808080808080ff, 0x889004444022220050280280de3201c620238a041c4500e2a00002060020c00028400282),
  (0x62a9324b8689898b301a0a1808080808080ff, 0x809900150400980080b084818c051003806022244003120018803806022243620200078023a022004c40031200188010160080b0201a0088900444411d0100e048210c0003c0084282002a0801300806802224400312001880444401013000f00474040382208428080a404042533300ee2003620831881121302002060020c00028400282),
  (0x62a9325385298a93301a0a1808080808080ff, 0x800a841150011121045100340a01a03062048302c0003c02004c2002a0210c0081120081302641831204021680c0b00205410015020094040a80060598105060490b202818106006814021689006800605a0060d300e010d0320d80800780e0c1003a817d02003102418160040890040980302c188120c0b004218010224108500f8a000d01808891000c4de800fd4007e88016440400418000a08002840040c),
  (0x62a9325385494a93301a0a1808080808080ff, 0x800a841150208a201320c003c00408b0264900302c188140140d4a0050801300410a400540421800204c800a89404202641981050188149400a0421820070928084001e03022202c2a0109120140d4a02101022c099242004c0585401022c10912801c24a0211045104009861504302280804348220a80992400c1800780061601004a208a804042d00306431a0218c081022c018160c40a4a005005034c081804c835a1202d08800616001a1200d0190015010860008130105220018968404001410020c0002840040c),
  (0x62a932538588ca93301a0a1808080808080ff, 0x800a841150208a2006814034063020a181062d09000811a808f000d090c09100340641144302220100b0c088800c0b1002610015001026821c001041900150604843020a5a11000680c0216841150208a20c0910400980402c2002a1001501a10a0f88106a0483520568480980700040984340c04106800622002a1045408228801a0500d018c082860418b424002046a023c0c088800c0b1002610015001026821c001041b068c01a1489210a01d1800ea8042a12615015a1010c0829f80409a8a00060584042c0410680062042180210a1f8800fc2003620420860504340001410020c00081800142),
  (0x62a932538629898d301a0a1808080808080ff, 0x1001500101a2004c2002a0210c0020266cc100641a00780cc08280508304218040128800a8400540040683e28003c060843000809808891000c41004a00406808891000c40080d2002a0210c008160040912de0057e002f7001db800fd1002c88090a302001410020c0002840040c),
  (0x62a9325386298a8b301a0a1808080808080ff, 0x4009801015000f010015040098040910421400202cd22486040c30224042520181500101510026010244212126040c30224042520181501004a10026004054081220080b208829ac092de041eb020c9501be81001980645124228d000078021206fa02007c5000780c01016040b0042180210a004448800627d4007e880164404004180010300028400282),
  (0x62a9325386298c87301a0a1808080808080ff, 0x1a820002060020c00028400282),
  (0x62a932538648ca8d301a0a1808080808080ff, 0x108600842830e8020860504340001410020c0002840040c),
  (0x62a932538649498d301a0a1808080808080ff, 0x10015020094084304003120018802026801c240031100150003c0400540802500203420094001e02002a374803ba8010843040031014249000c405083080250210c1000c4400542002a0210c0020260508301052008215be001001410020c0002840040c),
  (0x62a9325386494a8b301a0a1808080808080ff, 0x2004c4e0142700c04021a0140d08229104414081269c06005844984430042c810909208a2100150003c06044430222021225380c084052026419001506041830244484c10425090030640054400e100078021206801c2000f00801301882408428010522001890038480062080250007800410a2004c100260082900202a084284003100821401016004180005080081800282),
  (0x62a9325386494c87301a0a1808080808080ff, 0x210c010850014110421400502505302000a10010300050400830),
  (0x62a932538688c98d301a0a1808080808080ff, 0x4005400406880130800a801013410e00100d00101a040340080984540d000c404034004068100d0020261150301041808288e3a004005440031008289000c4020a2008099c740010850084303620820860504340001410020c0002840040c),
  (0x62a932538688ca8b301a0a1808080808080ff, 0x10026004054800a82004c0421400202cd882041144410702001880414492902494c020860504340002060020c00028400282),
  (0x62a932538688cc87301a0a1808080808080ff, 0x210c0108500140904218005045e3201f4a00b620820860504340000a10010300050400830),
  (0x62a932538689498b301a0a1808080808080ff, 0x181111000c48006200e01900151000c48006200809807044108500843004c4180700cd8808020a401042bbc002d8820004180010300028400282),
  (0x62b11a1b864b0a8d301a0a1808080808080ff, 0x808a04044805e4024060520380001410010300028400830),
  (0x62b11a1b868b098d301a0a1808080808080ff, 0x404502022403b20120302901c0072100390401c810001410020c0002840040c),
  (0x62b11a1b868b0c87301a0a1808080808080ff, 0x61404000a10020c00081800282),
  (0x62b11a2b858a8a93301a0a1808080808080ff, 0xa3c02515012403810114005906a6060580c10c6501400c880183400d10445400340648070202280809102028820242073040210c023d033014202016200188041160d48805644035240900e00ac8118ca02981800bd0211e81980a10100b1000c40208b06a4402b2201a92048070056408c65014c0c005e812ea400c0509000c410105080a22001882020a01a0308f40c1fa0005906a6060580c10c6501400c880183400d100680c4048810144101210210c0808a001a11531012c058063408001e0531100c640463600001410010300028400830),
  (0x62b11a2b864a8a8d301a0a1808080808080ff, 0x1464059c040ce400072100390401c810004180010300028400282)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26040000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x62b11a2b864b098d301a0a1808080808080ff, 0x159108518206a4803520900306050830060a8212240a160028a8400c180a2919804430302073080280d01cc040ac09420380020341a8060c40a240382801906040a415032842a14254004058109480284881420d9881000c15500320425206040a0202c00a0584242421290301031818114254080a220202c042140210c0003c0f1900c203820060c0a106028a44203820060c0a1060ac090501a04a60405112028850946203524160380028a4080720080b00a160801834203803500c1881448070202849425400405810909000f000502c08064f19008421800404ce328001e0338ca01c65001581200a0b00a059011408089020244080a2101140251c0850e0580e003102900384404500211a0c0c0440488101440060a80a290412163010373030334281980c0cc030428c11014250030610909000f002b22005112050830285804a3810a1c0b01c00211a0c040c60602a00640060aa101c0188144807020284a00708003c00ac88428c100a2240a160028a8400c181420c0514801e030564404a190253400d4820520a0c040c60602a00640060a901424900e00848942870214609080e0028890285800a2a100306050830145200282c808a04044800f02ac0580602843020510121101120404880660a094e004a60425310b038042038003054201c830302202889201a1400c83020510122200708003c00ac88428c10280d018814028a8400c181420c4048820242033050280d01881405091101220809080242a4044808484807815602c030142181028809088089010105080a20080b19809084070094e0101444900d00e6040211a2147000242a0660a0060a8c05086040a20242080721c740160380001e006a480280d01881402885014520142c00a122129c0408c8a1470120702b01c0084a42101c00182a084910144280a29140448a00640285820060d980504806820a850048540cc14b016018102b301200242a0660a094c0901445602c084070240342801906040a20244101213301200242a0660a420381201a1400c830205101220c0508140680c40a02841840414040584044800a058210c1080e00c40a062090280d005112050b00145420060c0a106028a400f01a007080a106028850520a1201c080a12b0160180a10c0814404842024408484a007080a106028850520a1201c080a12b0160084848c05086040a2024208082840511080e03010318180a8019100306050830145200780c4048810144004068080b002816404500421800404d000c4001410010300028400830),
  (0x62b11a2b864b0a8b301a0a1808080808080ff, 0x4fc00bbc0079e0021f900001410010300028400830),
  (0x62b11a2b864b0c87301a0a1808080808080ff, 0x61408002060020c00050400142),
  (0x62b11a2b868b098b301a0a1808080808080ff, 0xf1900872100390401c81000418000a08002840040c),
  (0x62b1263385898a93301a0a1808080808080ff, 0x12440400418000a08002840040c),
  (0x62b1263386498a8d301a0a1808080808080ff, 0x124404004180010300028400282),
  (0x62b126338689898d301a0a1808080808080ff, 0x12440400418000a08002840040c),
  (0x62b1263386898a8b301a0a1808080808080ff, 0x12440400418000a08002840040c),
  (0x62b1263386898c87301a0a1808080808080ff, 0xc2810000a10020c00081800282),
  (0x62b12a1b86898a8d301a0a1808080808080ff, 0x808a04044806e402406052038000418000a08002840040c),
  (0x62b12a2b85898a93301a0a1808080808080ff, 0x30e03544c13a25000ec0a5140500d0293019041a06e806005e4083f2014c48092282490c1154190080586040a06a5020060d00344001e008d8080680d00344001e0011110088900102640448202280405100202a0402c100250212250030610144240381011401a1600c034302050210c01a9200d481042449201c0080586040a0085a2081900450611054400c1840510400940848924038006850c08140402c0201600382c808a008430004098007802360201a03011122001894c40400418000a08002840040c),
  (0x62b12a2b86498a8d301a0a1808080808080ff, 0x1084c00406842520222220621200e04831048c08142004a24034101120900e009c8100e08808a0d00306801a2410322482912434051d00660181b1040d8810e8048660181b10400382248070240341b1021d808009c8136208007044900e0084892022810112013902cc030362081b1020109224806800e089011200381201c05362080070441085008430000f00c2c050034480062000f000888804448e8048660181b10400382248070240341b1021d808009c8136208007044900e0084892022810112013902cc030362081b1020109224806800e08901120038126c41000e088210a010860001e018580840510044481010576010146405d880000418000a08002840040c),
  (0x62b12a2b8689898d301a0a1808080808080ff, 0x100d100344001e00818194215003c066040a20228200688c08140c41408484802034003c00080d0201a00780c808a0010130201a00203408068404500080983e28003c0680062008098100d00101a001e008484a5c28003c120843004214200689000c4001e00111100889100344001e00818194215003c060621430205101141000c4010130421400404c0806810144011120404152e50000418000a08002840040c),
  (0x62b12a2b86898a8b301a0a1808080808080ff, 0x54580a2812921a0031090142440a1600c414062061201a0109122024c01141a081900281aa00680285220060d00344001e03068100304c22222604122882614452003c0640448070150300b02a30206032028488142142a1885104c009098c2831d006000c132403410144408068111113068418340920702050a40807200078100306a00682022400202d65404801c220288800780808a0209420a832008a0d040c801e0506a480c28300a1221111105c540342a003c12a202c202280188516504802283410320040541f140801c220288800780808a0209420a832008a0d040c801e0506a480c28300a12211111028580100d00a16048070302090100d0808a000c135003410112001016970a05950128260900306050a400f01a0018803c06404484003120018801016b2a020285800782410860084284003108240d0034420903400310007800444402224028521801484128480062400c1821225d00a00d490028520212441805808489400310403910030684254185a002f804c1a0411f01194162cac001a822e80603068410144420606001e020228054680a281251109490d003105081a06e806002848ba01402a0c80c02c04244808a0d040c880183400e10142904128480062202280881b165050012130090981429041284800621002504039100306a00682022400202d651405141128a0a031050c1a10921a000909882428003c0111110285210114041284800620807220060d6504830a0c009098444440c42801e11042141441301c054e8060740143a00c01805815181030190142442a18860d0228aa018342120702100e420288800781000c4050a4400c1aca8100242630a0c20228101121000c400c131850600304c40498404484003100202c1086008428595010444440806820903080a20088902020a00418000a08002840040c),
  (0x62b12a2b86898c87301a0a1808080808080ff, 0x2224011110028152130292a045950124aa0125300001410005080081800830),
  (0x62b12a3385894a93301a0a1808080808080ff, 0x22a8020a401042a0060dd006000c0b00d0a00684406122060a8181050068440202a0402c2203a20060c0414801154490e002f8041e102e806028e809c740023602b406010681937042003c003a8100d01981028808a01024408122040908034066040a01052200188011643020a1810602122404148440740601a0082900281a921c005f0083c204900e0405091870180a8c8a0c28011540305403c2416c28020d0308182ad0181d0060a002a38e80248511243800be010464183c204900e041505302050050341881802085020161101d0a0c28b406049180a4851124380011544918100a8c81e8200f08800a0683105010912008b23068403c204900e04050900a06821224900e040509008aa0022c8188180402c00a06821224900e040509008aa0022c818818020850105200302c003c003a8100d01840910204881024200d01808291000c410244081211101d0c1a100c034078409201c080a12011540060582122460098b42084910180685124602921815a0303a1021d0050e80300601a03c204900e040509008aa20060d6808820d032203a141851680c092301490a2248700022a8923020151903d0401e1100848900d0a0022c8c1a100c034078409201c080a120402c30205000780075028006200d018409100414801a05202282001882048402085004098050344021680183008aa0310500340a01015010429101d01e10248070202848007800750200c0b00d01981028808a01024408122040908034066040a0105220018880a12001e001d409201c01a9020d49006a4403d20020488020a4004590045510030690064481110c08280342801a0500605831050c08148006200d0183c204109124807020284800780075022004a000f0040908204880f088010521101d0c1a100c034078409201c080a12001e001d40a00188034061024401052005034808a080062081210082140102608430042142d08081e14000418000a08002840040c),
  (0x62b12a338688ca8d301a0a1808080808080ff, 0x4406c18501840c0d203883020a18309240191d08100dc081002500820cc0824a0068240342087002048840448052099101b01481641d404003104444c20606901c4005058c0829043800ba8174030007025d005071d004803218102804106102440040681424401158404502022402f805043800ba8174030007025d005071d0006c40a4019004106102440080a8c2814e0c0401213004560c0130c082402083302051101b06160290064742040370201b102a006824034208700204884044874030240710c08143020a00456007024900e040450240341a3423043800a413011520c08280115801c0924038101140900d068d08c10e002904c045483298126e800c280c61602ec06020228101121d00c0901c4302050c08280115801c0924038101140900d068d0898501bb0181d03800be012ae80447c04abc01821c005d40977002e3a000d8814803200820c204880080d0201a0362100a1482010b008aa18102860414008ac00e04a08700808a0480687403020018802426821c005209808a90080682010b302050c08280115801c09410e0101140900d0e8060410e02001882222632981102898100d083a08e8060480e218102860414008ac00e049201c0808a0480683468460870014826022a4740301810280115801c0924038101140900d03020c3468460870104380404502403400703014826022a41028990741060414008ac00e049201c0808a0480683468460870014826022a400456007024900e040450240340c0830d1a11821c0410e0101140900d001c0c05209808a9040a2641d04194c08142509ba0030a0318580bb0180808a040448740302407100a1286040a181050322a00381248070202281201a0d1a1130a03760303a070017c0255c04aae80447c04abc01821c005d40977002e3a000d88106c422401900a148020830812200701483a02008ac30209007014880d8e840806454037021400d010244060161201a10438040448052099101b01481641d404003104444c20606901c4005058c0829043800ba8174030007025d005071d0006c421810280115890064010418409100101a050912022810112017c02821c005d40ba018003812e802838e800362041b10890064010418409100202a0f8a0202888210a0108604dc1006e402086050434000418000a08002840040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22695000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x62b12a338689498d301a0a1808080808080ff, 0x1280a8e8050740240c08280e4280140b014448020340e5020e8140664403a24004506615013820a01ca802060a9022238302008a0c604140721403902a800a924288921c000a058182c005112405092403800203408068084300060a831050c2a027041403950040c152044470604011418c08280e4280720550015248511243800140b01444901424900e00080d0201a0210c00182a0c4140300a8100d080a220842800a0581c850045064f8108060a8048554005402283400c181805408068405110421400a2240182a0094c0090aa800a804506801830300a8100d080a2208428004069014441085008430042140100d0080680843000f08a487001bd000c41400a0580a2246041448068202888210a0900e00cc8806648000780e3a00921c0000f001c8514005492144014448020340806801e11490e00007808d0a8022830390a2800a92428802889004068100d003c22921c0481110007808d0a80228338d8003324080a1210303490a2248815d00900722401141a4088860414012150040683a05005112480680424483322019920040340620a002034080680843004214033220045440cc90481110100d080a22001e004a419101b1204440c02c0201a0030546041401e110421400502c1d1020ac09004a620060d200c840511181050100d00101a028890760403b0412438092380481111c740018828001e004a4182b0240129880183480321201a080a223020a0201a002034051120ec0807608248701247009022238e800007800e428a002a490a200a2240101a0403400f08a48700003c0468540114181c8514005492144014448020340806801e11490e0240888003c046854011419c6c001d110001e00114180a2241d8200cc902602a002034080680843004214040c0cc2a2070054500152408890030648068202888100d10034410303204aa0c082803c220842800a0581f804c081401e05011418c08280e4280720500a058182c0051126040a0620a0100d0080680080d0421800404ce328001e0338ca000502c014166040a181051011408089010244008098210a00101a404500421800404c08068800620115100859100344001e038e802800a8e382071e00481110c082803c2201e0330205101141000c4010130421400404c0806810244010520082141d14000418000a08002840040c),
  (0x62b12a3386894a8b301a0a1808080808080ff, 0xe38060d1030209101444900d00b0890784424870124604a006848111040c0d00306209033068400304c900e0084893020901c240080680140d021190c01312044420948104849014241086008428000f0282288018260c414180260100d00202ae805050034183024900d0084890380a0352401e900011540620a0100d080a22480680424481c0501a9200f480491c001c700c1a04a006808181a0060c4120660d08000f00210a141144e8050500340c0130c1812480680620a0212240e0280101506a4803d2004120620909180262487000281a084910384802c224900d040511000f000304c1085004232042180210a0c1a1092144104a42826080e3803004c490e00007801a9200709007844008a0c1a92048068042488310300e12001015010b2008a0c003c060d08104a40352412430292160490a2208e04900d0084910620601c2400202a0216401141800780c1a1020948400c1a801a0412064dc08806098210a003c1201e03202241101b003c0a48068202889834201c150001e006a48007814188180c02c0bd0240304c0e1204406c24034101444c1a10001e0046418300b00202a01e03202240210a001016102442022810112003c0660d08010b2008a0c20488001e020288a82680c0824e80600620a0212241c1503020c0380a0040541a9200f4802022800484c045061024400506821245204c0070900080aa40890222263020c18581282609d00c0e8028306841834090030640511000f004444c0a3a04406c3830200484d2044840511005068c2c0860098a0982306841201a0c1a04a0068400c184091100384001e000909a801a0900d0801832028888252041284001e020224040910808a017a0486a4801c24008068a0068104a40212242060a90064010b2008a0c20488001e0400c1ba00c0900e060412038480100d0808a000c13104818210a003c06801c2104818825080e12001015100250007802048410244202240210a001016800620385001c2100e10200418000a08002840040c),
  (0x62b12a3386894c87301a0a1808080808080ff, 0x40910204840208500502a0a6052540496a040785024ac0125300001410005080081800830),
  (0x62b1321b85898a93301a0a1808080808080ff, 0x6c408531022406052038000418000a08002840040c),
  (0x62b1321b8689898d301a0a1808080808080ff, 0x3c06012150310a0210a0614141111100809882415044c0822444914108251020206040340421800404d040c820905480d004040c044488006207e401830244121248070042182b8181dc0800fc8004244901140808906c4103620424060520380004180010300050400142),
  (0x62b1321b86898a8b301a0a1808080808080ff, 0x71e004003100202c212120843004214240680d80880115400609a08910212120c4140080a88013008068050a400f018188481085001015100260100d00a14801213006099201a0108500080b480d00088900444480062080a100888820206b2a020284298103104484901600080a808891000c4101420080a880130e32024806806a408210a010912f1a00b8d801b520165500b298006a481b0110022a80c4140080a8100d00a1480121300609a109480c4248224208484a40580108500222440031040509000c4101420111100202dd848071b0036a402caa01653000d49004244901140808906c4103620424060520380004180010300028400282),
  (0x62b1321b86898c87301a0a1808080808080ff, 0x4950124060520380001410005080081800830),
  (0x62b1322b8689898b301a0a1808080808080ff, 0x20228101121000c402222400310404140444401c0300e01818850602902004c00405840510808a080062011112001882020a022220080980704410850084304b9401b1040d881000418000a08002840040c)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)


private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst ++ b8.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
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
    if !(!(pA.elem 97)) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !((decide (pD.countP isIsoEdgeMask ≠ 1) && decide (countBit pD 0 = 2))) then true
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
        if !((decide (pD.countP isIsoEdgeMask ≠ 1) && decide (countBit pD 0 = 2))) then true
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
private theorem checkK_1_0 : checkKMod 1 16 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_1 : checkKMod 1 16 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_2 : checkKMod 1 16 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_3 : checkKMod 1 16 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_4 : checkKMod 1 16 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_5 : checkKMod 1 16 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_6 : checkKMod 1 16 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_7 : checkKMod 1 16 7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_8 : checkKMod 1 16 8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_9 : checkKMod 1 16 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_10 : checkKMod 1 16 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_11 : checkKMod 1 16 11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_12 : checkKMod 1 16 12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_13 : checkKMod 1 16 13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_14 : checkKMod 1 16 14 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_15 : checkKMod 1 16 15 = true := by decide +kernel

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
    · refine all_of_mod _ _ 16 (by omega) fun r hr => ?_
      have hk : checkKMod 1 16 r = true := by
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
        · exact checkK_1_12
        · exact checkK_1_13
        · exact checkK_1_14
        · exact checkK_1_15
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
    (hD : pD.Sublist poolD) (hlD : pD.length = kA + 1) (hfD : ((decide (pD.countP isIsoEdgeMask ≠ 1) && decide (countBit pD 0 = 2))) = true)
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
    (hfiltD : ((decide ((filterPool poolD D).countP isIsoEdgeMask ≠ 1) && decide (countBit (filterPool poolD D) 0 = 2))) = true) : False := by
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have hfiltD : (decide ((filterPool poolD D).countP isIsoEdgeMask ≠ 1) && decide (countBit (filterPool poolD D) 0 = 2)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by rw [countP_isoEdge D hD_pool]; exact hDne, ?_⟩
    change countBit (filterPool poolD D) (0 : Fin 7).val = 2; rw [hc0]; exact hbr.2
  exact solve_case hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex (by rw [hA1]; exact checkK_1) hfilt hfiltD

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 :=
  R38Unit21Proof.solve_all
