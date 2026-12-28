import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def pMasks : List Nat := [3, 5, 9, 18]
private def base12 : List Nat := [127, 1, 2, 4, 8, 16, 32, 64] ++ pMasks
private def poolA : List Nat := [97, 98, 100, 104, 112]
private def poolD : List Nat := [21, 25, 14, 22, 26, 28]
private def poolY : List Nat := [35, 37, 41, 49, 38, 42, 50, 44, 52, 56]
private def poolZ : List Nat := [67, 69, 73, 81, 70, 74, 82, 76, 84, 88]

private def symFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 3, 2, 4, 5, 6]
  | 2 => ![0, 1, 2, 3, 4, 6, 5]
  | 3 => ![0, 1, 3, 2, 4, 6, 5]
  | _ => id

private def symInvFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 3, 2, 4, 5, 6]
  | 2 => ![0, 1, 2, 3, 4, 6, 5]
  | 3 => ![0, 1, 3, 2, 4, 6, 5]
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
  (0x61a33254670d192c2424283808080808080ff, 0x1000c28006100416282c04700841004a200289001441008c00083002090008240020a),
  (0x61a5324c670d192c2424283808080808080ff, 0xb0b00140070c0c046061000412000418008240020a),
  (0x61a53254670d18ac2424283808080808080ff, 0x1000c205221001450148449080c068241c024080131000c240450080252001840624200186018889410280d0503804410026200184808a008046004160020b00206200083002090008240020a),
  (0x61a54664670d162a2424283808080808080ff, 0x242031803048088420051100289011401008c0180e5d8807e8103f4201fe000fd400581208c092000083002090008240020a),
  (0x61a92a4c670d192c2424283808080808080ff, 0x308444c0838052a203c1100d60490b02004910260701a0500d01894211501510c0a08a06229022101a0a1210185104c90b080018622068430702054182002a20018420482f8840fc402460e04068284840600416005088204820561101a88a80a88960484b0440c1c08108c4408b0401514811080c0980d04800186002489211102029805418040e08c082802844800612002a0409041008c90b080018622068408070f8900fcc007f2003216024b410140070c0a0460510004120010480020c0020a),
  (0x61a9324c670d192a2424283808080808080ff, 0x826c20530928422a032425a2012d0100030c503110c1c098016000d30004910211892110920442081c1080650c0831000c2102410812082011996300cb12048544000a291034205c0802118a4088400514881a102e040100e00105490a8125a080a00380b84005c1002e010c0c0460610004120010480020c0020a),
  (0x61a93254370d192c2424283808080808080ff, 0x800a82004c610a810d141129040540a44a408e05108088c08451314221005444068240054330282001840d05018288101a0840128ab80400186714820a0e0420094080c2040608042c400618203410201c1001508088c880a103414060a200105880061040608203044009851c06000c3157008a081c07c2000248bd2803ed001f5800f3480282c04cd0206680418007060a043050400083002090008240020a),
  (0x61a93254570d192a2424283808080808080ff, 0x4003082050510242282480101a200184800a800186040a08401280b8101004a08025020511000c205c080201c0108c4005140082a0c1c0802aa0021620028a000c3040b04040684044624028a204845061004038004152001851024228248100260020a9000c2001860802504012810288081410c1c08170200092290a81650820c00380b84005c1002e010a0c045060800083002090008240020a),
  (0x61a93254670c98ac2424283808080808080ff, 0x320c200185000c240054040231210509080c0082c505808020b006142024220041600908802062fa800ef40040d2080692000083002090008240020a),
  (0x61a93254670d18aa2424283808080808080ff, 0x200184406900030c00551000a280a42204c1802605121140015440028a0290881306009814014a1242280012440484c031211c024080131000c21004a008188040c40105400083002090008240020a),
  (0x61a93254670d19292424283808080808080ff, 0x141602380441c0060e00192150200083002090008240020a),
  (0x61a93254970d19262424283808080808080ff, 0x3000e01e1000f040078042830114184060a043051000083002090008240020a),
  (0x61a94654670d162a2424283808080808080ff, 0x40030a00184020581004a100288801441008c00083002090008240020a),
  (0x61a94664670c962a2424283808080808080ff, 0x207080030c601112422101b021000c28006100816080144400a2080460361001b0400d80400083002090008240020a),
  (0x61a94664a68c962a2424283808080808080ff, 0x40030804ca00061860141202230040b1000c20243000415080144400a20804a4cd04354411ea20000083002090008240020a),
  (0x61a94664a70c96262424283808080808080ff, 0x1bb001fd000fe40053f000bf00000083002090008240020a),
  (0x61a94664a70d15262424283808080808080ff, 0x100e0020540049102a0c0461180301c892810c007158060c02885600c710a0180505f80812005110028820129f8401fe000fe4007d84000f84000083002090008240020a),
  (0x61a94a4c670d162a2424283808080808080ff, 0x244c040301c90a81342201a1040d0804004120010480020c0020a),
  (0x61a94a54570d162a2424283808080808080ff, 0x80061040630006180154207030038142204846081440054008160100e0408848006100415000c312158034c101a6100d2121140a20242608164002a840e048481142402898105004068400540024881f0811024280061400308020a80030c2045008025040128009220814410221020505215020180e449808d30099420800412000418008240020a),
  (0x61a94a54670d16292424283808080808080ff, 0x2206840f2401004a40030900150d0808aa0a25524132860533600999020198a0140713310490a82484513084440e050008aa440d0806c10020580102c005140028840145000a210250c0a16080030c1004a340a09a0604608146840400248a00184205908006108025242a20094300028a440d081e48001442040380c007242a04d08806841034201006c0403610004120010480020c0020a),
  (0x61a94a54970d16262424283808080808080ff, 0x18f201f08c0eac8048034430504004912002a000618408a0118466698033c401e90813040a44984000c310138208241040a622088400618009a1038180100e0800a88006140030802098305042045004120840129e9801f6800fe4007d6002c58200180e44980860a043051000412000418008240020a),
  (0x61a94a64370d162a2424283808080808080ff, 0x5090400412000418008240020a),
  (0x61a94a64570c962a2424283808080808080ff, 0x264c0030602183040361001b0400d80400412000418008240020a),
  (0x61a94a64670d15292424283808080808080ff, 0x250c006288014420102a40030840d20d08088006108026242c2000618881a1005108100e17e001fb0008c007242c04d08806841034201006a0403510004120010480020c0020a),
  (0x61a94a64968c962a2424283808080808080ff, 0x4c980060c043061000412000418008240020a),
  (0x61a94a64970c96262424283808080808080ff, 0x4c980060c043061000412000418008240020a),
  (0x61a94a64970d15262424283808080808080ff, 0x5bc004de0800092237c003bc0001f0800301c8928131608060c043061000412000418008240020a),
  (0x61a94a64a70d14a62424283808080808080ff, 0x4898086003912502004120010480020c0020a),
  (0x61a94a64a70d15252424283808080808080ff, 0x40030840d21012821004c40030881140100940030c100688a102901282004910201c081109000c28006110228020128084620028a008150040a801248009215bc006fc00385202fd000800c335a4005a804892810c007242c058520800412000418008240020a),
  (0x61a94a64a70d16232424283808080808080ff, 0xa0c81242071e014050814001862002a081140a6088570087b000de0110206821004c7e020674823a62080102c000c30080d0005140403800451002285ba40189b8061090809098ae0404840e00493004c90006186040600145002284011420102c4e9044b320959500acc8069882121039ec00378044081a0840131f80819d208e9882000619ba4012840a002489d9041fc001fd000ced0075c400ae02057004489808600391150200412000418008240020a),
  (0x61b15234370d162a2424283808080808080ff, 0x1115020180e338080606043030400083002090008240020a),
  (0x61b1524c670d15262424283808080808080ff, 0x5109801e091a840207c02154120aa0191130802131004d2000618040680082603e10350820009222ac04444c08060392250200083002090008240020a),
  (0x61b15254670d16232424283808080808080ff, 0x889810c007242a04ce02000083002090008240020a),
  (0x62a3324c670d192c2424283808080808080ff, 0x10288400698002ca000a280030c00491040e08c0c1004068800620402310014420482a88424003101a0c0a042230304200288409044009802131034180150611f0408b42054403304184a04228144201a0a01a0c06060801430400311001442048240051001450409041008c0082c2c1c0b2d201829048b402140070c0c0460610004120010480020c0020a),
  (0x62a33254670d18ac2424283808080808080ff, 0x8006208025100144800a208046004160040c57108000083002090008240020a),
  (0x62a5324c570d192c2424283808080808080ff, 0x7060000412000418008240020a),
  (0x62a5324c670d18ac2424283808080808080ff, 0x4038004160100e0062420018601888b290098290418381140070c0c046061000083002090008240020a),
  (0x62a54664570d162a2424283808080808080ff, 0x6063007301340c20080d0098301830803890921218502220018602650809099409420702400550a001880986004c1814088901108400a21004c7d020460c211270289a817d0024ec411ed0011004c040a210110810282042310c184004c8450222001860101a0130c0099420028a1818c009098c0c30020340260c3a92011014c07301340c2060c200e242a04a1140888006180e04800aa1400310130c009830281112022108014420098fa0408c184224e0513502fa0049d8823da00220098081442022102050460630685803030c1a06103061007121502508080d009c2202426039808a04440030c0702402710800a2809d02881a1142c09818600484c071211818c00061809942a04a10101a002a853310428111440d08a1604c0c3004e110121301c4846063028111000c30132854094200aa10261801c031898409782048c05006e040301c800622022104013010288404421002881c091000c44044208026020510808842005114088860c2002642070300099080061801542281110101a0130c12f0409180a00dc08060380e0600082a4bc1001f081fc001604816b60035e00189804183010c182181208c092000083002090008240020a),
  (0x62a54664670d16292424283808080808080ff, 0x121018c0182080462022104013080884200517b4006de0020f24007a080051081c0a00e0300700c0802620018880884fa040942c0921018c0902fa400cc8030600386560237a0003d1001e8200f6000028a7f0007a9201948046048230248006c0403610004120010480020c0020a),
  (0x62a92a4c570d192c2424283808080808080ff, 0xc1808c0a0460510004120010480020c0020a),
  (0x62a92a4c670d18ac2424283808080808080ff, 0x5221181410148440d0300680c018908006180a442302820290881a0600d018031110291080124490828302820290881a0600d0500680c018908006180a442004912420a0c0a080a422068180341401a030062220082c7e400460e040105801031140070c0a0460510004120010480020c0020a),
  (0x62a9324c370d192c2424283808080808080ff, 0x30502004120010480020c0020a),
  (0x62a9324c570d192a2424283808080808080ff, 0x70600004120010480020c0020a),
  (0x62a9324c670c98ac2424283808080808080ff, 0x190600a4220602a0320c12105001058ea804fd4007ba00001058030a1012110020b0048440103165201060e045001c0348201a480c0c0460610004120010480020c0020a),
  (0x62a9324c670d18aa2424283808080808080ff, 0x15440028a0290881306009814ca4203300c2a20899480403121008188040c40105418381140070c0c0460610004120010480020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x62a9324c670d19292424283808080808080ff, 0x19680018381140070c0c046061000083002090008240020a),
  (0x62a93254370d18ac2424283808080808080ff, 0x1890a202880030c031110340a0040c40d0480680c02908860a043050400083002090008240020a),
  (0x62a93254570c98ac2424283808080808080ff, 0x1001502058408141080253e210293602699044ba403090518480c072810240e2c202996102cb4801c10518007070504383027e4004006180b602f4c000320c00d205ed0000028a02908a590086001c0348201a480a0c045060800083002090008240020a),
  (0x62a93254570d18aa2424283808080808080ff, 0x522100a508020a801054010314aa08807a080bd0005e0100248b09051215040028a02908a53008962083000e484050a0c045060800083002090008240020a),
  (0x62a93254570d19292424283808080808080ff, 0x40054000c320018820582102c102a0c1001500030c80062004550a0c2010282102c12002a000618102821004a48451040b04900a2054182002a205108506101004a7a220040b04800a8e6404000c32001882009408144040a0816a04011540028a081609201440a8308144214184200188102820814108025000619cc8086a90402d40b0d01006828e740000248a472083070204a1100a1120018802844908c214492016285001c20213124088820318205848144202a0c000a280286080062004960a0c20102820814108025000619000c401422484610a2491001c20213140a21015060021624811104063040b080051401430400310024b05061008141040a08401280030ce64047aa00016a058680800491354822472083070204a110101a015844800a80018640031040b045061008141081609001500030c081410802500c09923904908a20c1c08022a8094220561102d40b0c0900d602c302203492242a04902222892400496242288011540403850017060e0409422001860101a0012440284400a2800510b5d0018682095402180070a0c045060800412000418008240020a),
  (0x62a93254670d18a92424283808080808080ff, 0x442a01213007a040bd0005e022420312105194880ca06048460a42a087018230382440130e0a0807602031210300e00c490005140030c08160820704800a8380421c0050e0018cc028908a20320719803008854024260189200c48528814ca404242030012440f240001866520212034521504908a224228040b04700183800a4401320038400d3002426002489005440030c80062200a88e002840682001860816081a8300061890a813c20232818194820ca404400311e11002009480062200a8a200980294248450000c30012440484c2004c3301201e0900c03848450101a0800618205820028a00248921050800a8380421c0050e0018cc028031140300e000c300c0586600c6520100c4440b420908c13000e0e003070014081c100186040b052114401e8101d8081e4811004c03124004551210189082805a100101a100151000c40049102215329100088540242600f40817a000bc04908c14401312101890828ca44048541000c3020582908a201d8081e48006248008aa02d080080d0800a80442a01213121018009221004a000c300c4440c0580103102d100168200b402004120010480020c0020a),
  (0x62a93254968c98ac2424283808080808080ff, 0x180070a0c04506100348201a48060a043051000083002090008240020a),
  (0x62a93254970d18a62424283808080808080ff, 0x6001c182810c1440a0c045061000083002090008240020a),
  (0x62a93254970d19252424283808080808080ff, 0x6001c182810c1440a0c0450610002090020900020c0020a),
  (0x62a9464c670d162a2424283808080808080ff, 0x121018c022860111000c3001245211840180e4003101c0c0604220030c081208201181008c1024810028921018c022860111000c300124521184302110101a080144006181024110028800a28204820804600c0701c0c001054004120010480020c0020a),
  (0x62a94654570d162a2424283808080808080ff, 0x813040092204c18484211a0440006181004a08025080145298049080a340a01a0410d020200083002090008240020a),
  (0x62a94654670d16292424283808080808080ff, 0x1211080092248406300a0840128400a22005104023006c0403610004120010480020c0020a),
  (0x62a94654970d16262424283808080808080ff, 0x50422180c210028820904400a20824108025200188104821004a2002a01c0c00e06007014038180020980301cf4c00fe0207f1003fa001d5c006bc00060a043051000083002090008240020a),
  (0x62a94664370d162a2424283808080808080ff, 0x101a000618200988006248c212001880e0608006202618002a840301cf700083e100130a12f040d78001424802030820098080c210028860e05ec80157004026050a12085090200083002090008240020a),
  (0x62a94664570c962a2424283808080808080ff, 0x2001880d142080c601058802a84005140531148c051400712101ca2061434302091080d810800620201c060c2131184182c2282070012440d810020b10055081b0200807018248000c300124501584c240643430000a28084628006200816060920a0038fc040880261a044020098200512a806289208f060006c200360801b0083060218304340a01a0410d020200083002090008240020a),
  (0x62a94664670c562a2424283808080808080ff, 0x40031080144400a208046010188080c40105400083002090008240020a),
  (0x62a94664670c96292424283808080808080ff, 0x40e1080144400a20804675240000618c0222ca40251241006c040361000412000418008240020a),
  (0x62a94664670d15292424283808080808080ff, 0x1000c400a21008150207080030c60111242030128600a860204c102a050120c4035040403840031000c300144202034040e1000618c02224840602a05001244400a22005104023006a040351000083002090008240020a),
  (0x62a94664968c962a2424283808080808080ff, 0x200188048440413151070006038050708084a2800e20038404162080ca000c30104c5048840641401218200188020585500c512413190418c8047804814108980450c02221820c1002884013010490781403c180060c043061000412000418008240020a),
  (0x62a94664970c96262424283808080808080ff, 0x30b009449047804814108980450c02221820c1002884013010490781403c180060c043061000083002090008240020a),
  (0x62a94664970d15262424283808080808080ff, 0x40825006039001c25001c00950802684058280540a02a0c0100e010194020344003108130400922d6c006bc0001f081858047804814108980450c02221820c1002884013010490781403c180060c043061000083002090008240020a),
  (0x62a94664a68c562a2424283808080808080ff, 0x200188400a22005104025013038cc2405500c03090a22088010540082a01018b99401cc82000186330882892051101400083002090008240020a),
  (0x62a94664a68c96292424283808080808080ff, 0x229029441c00018602098a003841058402430400310028840826260144000c31400703001c286810121820018823680888c2102608012459680401b04005108040b1cc900db00255440a64109115029900a0c0070d2c046b6000028a2a806319008c0282200511002882012955900c641051241006c040361000083002090008240020a),
  (0x62a94664a70c56262424283808080808080ff, 0x1bb00000083002090008240020a),
  (0x62a94664a70c96252424283808080808080ff, 0x3b9003fa0010049167a0037c0015c900a248247201006c0403608004120010480020c0020a),
  (0x62a94664a70d14a62424283808080808080ff, 0x1818841800e2800e0016500582860114000c3101118c0282103410018630b01112114006980160300124400514890c204161000a280a43020051100288201297a401fd000dec0075b001bd00000083002090008240020a),
  (0x62a94664a70d15252424283808080808080ff, 0x3da0020030c769003148223500912014004120010480020c0020a),
  (0x62a94664a70d16232424283808080808080ff, 0x270c0c0c448088c082c140460bf0103115024840e50640b74020400a220051040253f1003fa001ecc00ef80015c020c0222001865664015c0114190400083002090008240020a),
  (0x62a94a4c570d162a2424283808080808080ff, 0x3060200083002090008240020a),
  (0x62a94a4c670d16292424283808080808080ff, 0x3a90000360201b08342201a1040d080400412000418008240020a),
  (0x62a94a54570d16292424283808080808080ff, 0xb48c018341242a0830702102c100c922440380e0300701400cd1242229001c2a04221802c242288094229100e5a02424238121190800e100d820080d00f24000a21488072d0121211c0908c840070806c10014420102c7b200181050800a8aa1a044cd0060e040e048019244880738901110342e20605a03028968144b04e2580552c00a868533014881a2142c13f010203344908a202508a81088042620192400d82100150032480203400d82181050800a8200d15c44162660921504048310381801284510344e206000cd12422880f41004a1150211060e08543429980a440d1118161c40c0019a2484510128454084402131142c13b81020681c6818124088b5502133014019a24844522648850b04fc040da030012845408440028a03c900028852201c908e048464200384c0828200d10241881c0c0401a24005400d8200288402058e74006ba000c102800922001861022804012820094004911022102051010282e24105a201006c040361000412000418008240020a),
  (0x62a94a54970d16252424283808080808080ff, 0x12201c800e100d84002484800a8800622002a0108c460814e244003d1000248402058e204403c9001e4100f600401510148880061800922e240418341060a08800a82045008025040128009222044204124020905ec800fd000eec006d1009c4820182810c144006c040360800412000418008240020a),
  (0x62a94a64370d16292424283808080808080ff, 0x5090400412000418008240020a),
  (0x62a94a64570c96292424283808080808080ff, 0x51201006c040361000412000418008240020a),
  (0x62a94a64570d15292424283808080808080ff, 0x4a1100c510040a8031440102a00d4101284490222001860101a0040a80807000a2800510ade00200922b74007b800295009c4820183010c182006a040351000412000418008240020a),
  (0x62a94a64968c96292424283808080808080ff, 0x14480400412000418008240020a),
  (0x62a94a64970c96252424283808080808080ff, 0x14480401b0100d82060c043061000412000418008240020a),
  (0x62a94a64970d14a62424283808080808080ff, 0x71600060c043061000412000418008240020a),
  (0x62a94a64970d15252424283808080808080ff, 0x490804aa00522802034001450100e00030c00921008152768033f001bd80080248add001ee000a540271208060c043061000412000418008240020a),
  (0x62a94a64970d16232424283808080808080ff, 0xa0c8271208060c043061000412000418008240020a),
  (0x62a94a64a70d14a52424283808080808080ff, 0x360200412000418008240020a),
  (0x62b1522c370d162a2424283808080808080ff, 0x30302002090020900020c0020a),
  (0x62b15234370d16292424283808080808080ff, 0x100160108a2304501002a00649110144021313380419c010709044025118203080545000c42015104228a20185000c4880a24444519c080ce01007a08038060084c4800b0e641003c900110a8042620700c22038121228440e0384821c2a0180071008e040251042288c11406080c2015144051220185000c42005400d820040b00205800a28005108801503010c04a1100145040118400a80028a2002c020308101820049179a003dc000ce020181810c0c1006c040361000412000418008240020a),
  (0x62b15234570d15292424283808080808080ff, 0x9422018a2008150120c403504180c20201c2001882008c4005808023020510102820030c0101a0040a80406800a28005108120c4094220483100d410062880906201a82008150040a80145000a21592023150206080c0540a00248bcd001ae80001a8100d4406060430308002090020900020c0020a),
  (0x62b1524c570d15262424283808080808080ff, 0x3060200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20520000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x62b1524c670d14a62424283808080808080ff, 0x2ab0011100c00083002090008240020a),
  (0x62b1524c670d15252424283808080808080ff, 0x10241040e2140860800b00018600248aa9010400a80028a0812082011800618012a8281088403281038402034001450012458a8100403800186040904400a80030c0201c0080d1001c20291402a140a1050080700030c1002a0080d15480844070110380150285080c00491001450409041008c0018600815399040020540092400490b9d0019e80000412000418008240020a),
  (0x62b1524c670d16232424283808080808080ff, 0x807080062081208409041008c90a8100dc2000c3008462001860101a3ac010ce0085021828108800a29cc8200102c000c30080d00051404038004510022853310419b804ccc0006e05000c4102411002a3e4103f6001670203a904004c840051402131038140100e00051401321400310084c40e0500403800145004c85000c42015140430840904402a207028404308801500051410241040230016500030c0102c008160080d001144008a11420a3990400061890a8100dc0aa90105080c0049173a003bc000ce020004120010480020c0020a),
  (0x62b15264370d16232424283808080808080ff, 0x111104004120010480020c0020a),
  (0x64992a4c670d19312424283808080808080ff, 0x340030c0a046051001c8200e48140c04a061000083002090008240020a),
  (0x64a32a4c670d192c2424283808080808080ff, 0x20704601840030c0402310014420482400510812088012810382300c200186020118800a210241200288409044009406828140070c0a0460510004120010480020c0020a),
  (0x64a3324c670d192a2424283808080808080ff, 0x108c4021620203444031200584a0422034140034c00165000514001860024882070460608080462002884090480982100ca0024880b039310c2a60181443102c1880604cc21140300e20058584228603140160722c181002c2034060101a23e08196202a8842281088c0c10800a2102411002632c4800b8104005110026040921f0281fa100fc4805216080030c6021c000c30162840581c8b0601c061007a080c038404c2040e08042c400514042312810880d050606080203420028840904800a20028a0812082011804262eb100c7c1032c4800846250211001451206440807004231005541408440b0500028a0201c001244038140082a2c1c08a00380b84005c1002e010c0c0460610004120010480020c0020a),
  (0x64a33254370d192c2424283808080808080ff, 0x814602a0c080d0406828480910c045200190800a22004c08025020308101825d48003e08002c840030c60311021188050894d040a68042c3400c0039410184848224240860a043050400083002090008240020a),
  (0x64a33254570d192a2424283808080808080ff, 0x44030a20184080700082a440308100e1000c80601c08e210100e0010540049100e053284056108448111141841001441028240051000c30205042009458381650820c00380b84005c1002e010a0c045060800083002090008240020a),
  (0x64a33254670c98ac2424283808080808080ff, 0x903805218029088e002810382081c200186040b0420094400512002882011971080b88045040600d2080692000083002090008240020a),
  (0x64a33254670d18aa2424283808080808080ff, 0x80982004910260c0e01082009440051200288201197108000083002090008240020a),
  (0x64a33254670d19292424283808080808080ff, 0x207080030c603110847101286090b02382c0458300162880c0380561100f40840b0800618081c10c007141a040115404a1802a0c1013040145000a217ac0050130406828081c2000c3180c440682804a1802a0c0028840092201422040e1000618c0622a09410250c080d040061800a210101a0e0108200944005120028820119cd20000083002090008240020a),
  (0x64a33254970d19262424283808080808080ff, 0x3000e01e1000f040078042830114184060a043051000083002090008240020a),
  (0x64a52a4c570d192c2424283808080808080ff, 0x3060200412000418008240020a),
  (0x64a52a4c670d18ac2424283808080808080ff, 0x29108c0a080a422068180341401a030010580312103c900006180a442302820290881a0600d0500680c018888020b00206218381140070c0a046051000083002090008240020a),
  (0x64a5324c370d192c2424283808080808080ff, 0xc1408c0c046061000412000418008240020a),
  (0x64a5324c570d192a2424283808080808080ff, 0x7060000412000418008240020a),
  (0x64a5324c670c98ac2424283808080808080ff, 0x64180320c0148840c8300028a029088180a89080c0082c0041600c284048440082c012110040c430702b0904585800a0039410180348201a480c0c046061000412000418008240020a),
  (0x64a5324c670d18aa2424283808080808080ff, 0x4c22002488130280a4420028a0261100124409814052117540100c4840206201031004153ea003dd00018381140070c0c046061000083002090008240020a),
  (0x64a5324c670d19292424283808080808080ff, 0x242030c0c10103824045058424020704606082004c242030c0c1116048081c1081208409200d608485825001600c6840b14204e0a01ac0b2c1016109048406040e08409049080c800642420322c0902048280064181062800b00682848406040e08c0c10204828006402c508162880c038b084801a0a121018103823030408120820118808844045000f4110114010382b0848040e0840904204901024140032080130808a010241040230c08309080c30304458121418600b14204e0a28308a42485002c2a092465880b2c1009080c102412420320019010382102415842432c101612804840610026020704808a01024120221121019160488b02418106007a080030c4858102e408140a806a229092128340807a05960808b024584242800b09080c3020c1002604092161090a002c0843400d0509080c081c118106080130204904044220228015061313024b402658082200980943001422040e092d04004262001860101a0050c14c03006b0103506007a0941248b084844070b2410896820484062022112d00810382cb04045892062685960200340601098820705040e0001860101a12101802860404500250c0c0c1040098081c10812084092096804031a100a180050880a83004038242030c0c111004c014220014532c080307020351158490141a05160484b4026580832c08009430054180201c000a291004c18381500160028a00284400a2100a1122c48516048cb0200250c060e040284400a2165880815060968204b4022420300124596800b0b00140070c0c046061000412000418008240020a),
  (0x64a53254370d18ac2424283808080808080ff, 0x24241060a043050400083002090008240020a),
  (0x64a53254570c98ac2424283808080808080ff, 0x544820c003941018283011418200d2080692000083002090008240020a),
  (0x64a53254570d18aa2424283808080808080ff, 0xaa2008188040c401054d5c00fac00557201ed0008b10400145014844a980418381180070a0c045060800083002090008240020a),
  (0x64a53254570d19292424283808080808080ff, 0x1000c8102c1141840205042058280064000c3101140102821004a20831000618005144045008160a20491100c22830840032020504820c488124440308a0c20005141004a000c3101140205820814110026015845860485582102c50815060a0814008aa400320022a8820c400594000c3200190aa8800028a08160a001900115441062002ca000619000c85544000145040b04808a0008aa20831001650808840018608160a001900115441062002ca1011080030c102c144030a00191102488a11400f410f68020115441062002ca00061800514102c1400321011400a83028308040a08022a8820c40059414184000a282009440442000c3040b04102822004c02d4080d050a0814004910c1c08128440ac220561161812141a0803d0406311000c3013a0406828b68208181329809030702a002c004550128440092200a280051080508801442020342aa0815500951208a8b00180070a0c045060800412000418008240020a),
  (0x64a53254670d18a92424283808080808080ff, 0x200688e0030406823800a040e082070800d308006400248818071062c0400d11c006000a28406823800a040e0820709000c8004910300e200584062420442a242c100d60470828ca042452030a0e040760201e810189081807001258008aa44013298050a0d04485822420310034470018203411c003040b05000c80601c012132200980624248406200688e0030406823800608160a0019008854a602401892000c300f24000186400320052845001c081c1040e2000a28406880030c400320110a87008808046002488190394c01803111282050207080061820341000c300c4440c0385040a242030e01081008c40442202280180b0062480092c001860022a8005142004c400321003449080c004910300e2980314128288026282050e012070018081c100186080d0406b027840200f4092101801154800640024880d60490b0248406040e08e0120011542004c002488110a94c04803b010301600c4900624207920000c3019039416027840228205121019000c82004c400320006180092202426534822980900f0480601c00455040b0400514481910221514102994820ca0141c0050e00194c028031140300e000c300c058a600c018889011402009405a10504a0a2009870018081c1040e1000c3040682035813c201007a049080c008aa40032001244088545040a040e1000c3040682800642022110114007602079200189201684001154102c1101a0816840040688006400145001244088545040a0018610114008070a094144013141028700903800c040e0800c3040682035813c20100ec040f24001e81018921210180115405a100101a2001900092203581242c080ec040f240031242420302070470090008aa02d080080d040098004910221510114020094a6024000c300c4440c0580103102d100168200b402004120010480020c0020a),
  (0x64a53254968c98ac2424283808080808080ff, 0x3000e5040600d20806920182810c1440a0c045061000412000418008240020a),
  (0x64a53254970d18a62424283808080808080ff, 0x6001c2830114184060a043051000412000418008240020a),
  (0x64a53254970d19252424283808080808080ff, 0x6001c182810c1440a0c045061000412000418008240020a),
  (0x64a5464c670d162a2424283808080808080ff, 0x4840630060800c30204820804620221020118204904044210028981208c092000083002090008240020a),
  (0x64a54654570d162a2424283808080808080ff, 0xa0814281110260c180304006180814108025101108200940814420221080145e9801f6800ba6401410285022204c180381801c060c01824044210028800c301028220051000c3020504808a01004a038180020a80301caa1042a601181208c092000083002090008240020a),
  (0x64a54654670d16292424283808080808080ff, 0xa0814600c104023040128808841004a202210801440f24000a21282051803041008c1004a20221040128808842005100d82002884020586048230248006c0403610004120010480020c0020a),
  (0x64a54654970d16262424283808080808080ff, 0x10028840128808a0082483c0601e1200f0500182810c144181208c092000412000418008240020a),
  (0x64a54664370d162a2424283808080808080ff, 0xd090000083002090008240020a),
  (0x64a54664570c962a2424283808080808080ff, 0x1322089100c0361001b0400d804183010c182181208c092000083002090008240020a),
  (0x64a54664670c562a2424283808080808080ff, 0x984448406302408130280c42200aa1004150020a8040629980448806181208c092000083002090008240020a),
  (0x64a54664670c96292424283808080808080ff, 0x121018c01820804620221040130808842005148c82246c01220186048230248006c040361000412000418008240020a),
  (0x64a54664670d15292424283808080808080ff, 0x242031803041008c4044208026101108400a2fa100fd80077c0016d2006048230248006a0403510004120010480020c0020a),
  (0x64a54664968c962a2424283808080808080ff, 0x220e10320a000618010540102c400b0b181800f84007c100280e2645000581428211300608209051224260618009909081880581491060004150090880f0600501c040652645000b8280180e2546112b2080c828282113006082090420098404420802610110810490200514c882264c01220186048230248060c043061000412000418008240020a),
  (0x64a54664970c96262424283808080808080ff, 0x181450441c2420620201c2005840f8400028a4042301f0400a0389914014108819060c01824044210028820904441c26051421031009088101940028a0201c224485ab0082821130060901108400a208241080263f0103fc001024300121100b018a081c078303105080b01850d02686800280e00269122048891210099080603801342064180201c00b6083245002c06008160100e00030c0132148c03019029858040423114108800a2804860008264c882264c01220186048230248060c043061000412000418008240020a),
  (0x64a54664970d15262424283808080808080ff, 0x35e0000f840183010c184181208c092000412000418008240020a),
  (0x64a54664a68c562a2424283808080808080ff, 0x90814600c104025101108100944044210028802a84026480612400186000a2806622a6110488120006180a0380180e004150020a804062a610148806181208c092000083002090008240020a),
  (0x64a54664a68c96292424283808080808080ff, 0x24205180304100944044208026101108400a2b590048c82246c01220186048230248006c040361000412000418008240020a),
  (0x64a54664a70c56262424283808080808080ff, 0x4840a0310c01884410582600c104025101108100944044210028a660800406202031004133f2003bb0009980448806181208c092000083002090008240020a),
  (0x64a54664a70c96252424283808080808080ff, 0x2464112201801b0100d82181208c092000412000418008240020a),
  (0x64a54664a70d14a62424283808080808080ff, 0x4840a30060820128808841004c20221080145f80813d208de9007f40037b001de8005b880181208c0920004120010480020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24840000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x64a54664a70d15252424283808080808080ff, 0x121028c01822005104025101109f8081fd000ef8000006196d200a290426a01181208c092000083002090008240020a),
  (0x64a54664a70d16232424283808080808080ff, 0x448130606300370201b880101a0108c40061802131001450100e1442220703000451060039d900360481242053b3003dd001fc800800c31b32012e0409700448806181208c092000083002090008240020a),
  (0x64a92a4c370d192c2424283808080808080ff, 0x70500004120010480020c0020a),
  (0x64a92a4c570d192a2424283808080808080ff, 0x30602004120010480020c0020a),
  (0x64a92a4c670c98ac2424283808080808080ff, 0x7c4026e2411f5001484060320c00d205d5008ee8006ac80060e045001c0348201a480c0a0460510004120010480020c0020a),
  (0x64a92a4c670d18aa2424283808080808080ff, 0x9844c20142420a0012440981405221181410130898402800491026050148458624003121000c30130880092204c0a029108c0a080984400491026050148440622218381008188040c401054c3104140070c0a0460510004120010480020c0020a),
  (0x64a92a4c670d19292424283808080808080ff, 0x20704802a2081c1000c3308051160444b40218141080129960800030c0812090054410382001866100a22c08896804cb0404581132c10184028484062002a200191000c80030c181410409041008c4b41065810012860a06224b402030163084446050490b01658080006198402888026610120128600145000a210c1c0805089000c80030c040e0840905002c2c2050040e0800619840288802640032121018a0622f81048300e308050800a800186200a89210191004c801616102800061984088081c1200a89210191004c801616102830811010382001860300e016285002c2081c1000c3308051840a08b02225a0100c684f2901c2050040e0800619840288802640032200190e0c1880161040e080061984028c20504581112d008063427d4009a7040c18603134280064001860c0a08204822004a02a0c12d0080426205418000c30080d09080c3028200a18005088094301838125a0832c0800144204038544920c1a4121242058a102d408801281038200186281888180b1840a0800640201c31806184028302824581132c405000c80030c04023000c31000c81024808120a6260402844cb0200250c060e040284400a2800510a42c040a8304b4102420300124596008cb400140070c0a046051000412000418008240020a),
  (0x64a9324c370d192a2424283808080808080ff, 0x30502004120010480020c0020a),
  (0x64a9324c670c98aa2424283808080808080ff, 0xd810030a1008188040c4010541838103e400a00380051405211181808c0c200d84006c100360100d20806920004120010480020c0020a),
  (0x64a93254370c98ac2424283808080808080ff, 0x1c900828381180072820300a4220348201a48060a043050400083002090008240020a),
  (0x64a93254370d18aa2424283808080808080ff, 0x1cc008c3104141c08c00380092204c0a02908860a043050400083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x64a93254370d19292424283808080808080ff, 0x203404061020304800a8080c2040609001503ad00058a261821060e1140058c2044101a0821144080700030c02b08a9a0858600cc340201098980c45cc040660183000e3980200ac2205a816101220019000618203414cc4150d141860841838402c50a005840426240151101a0800c300ac226001c610120211440604c8006401a030022a9f2081660183000e3980200ac2205a816101220019000618203414cc4150d141860841838402c50a005840426240151101a0800c300ac226001c610120211440604c8006401a033e41020a8140502a101a084012840682080c10406127600a101846001c02a050022a984048020340018604012840682e6040040609001513110cc30222820712161006a22e6008004550100e0042626031461811180c453b0051d8220c1c2180c458480ce6020618110100e001154603112820714103986804603113018a2980a1cc040040380c4511216113b005bd8008ec11060e11860446031401098815844c0628881a1018d0b9808031144c30223000e0084c40a8140502a01a03000c300604c1d48261821060e1140058c2044101a0821144080700030c02b08b0c019868040213130188b98080c0038020345048630d0080ac2205a816101220019000618203414cc4150d141f2081a090c61a0120c1880ac2205a8161012080d05000c802034001860084c40a830c30420c1c20162840426240151101a0800c300ac226001c61012015060108a2030264003200d018011542034108025080d0410182080c2101a0880d04200941004a101a0b9810184088203410406082030986084058a13000e0022a8042624015161030308110406822034108025080d0410182080c261821016284c003802131200a88022a9840c0c2044101a0880d042009420341040608203094d24040151610300401284068208451400320080d0042620213100455080d04108a2080c10406101506006a226031161a01020304406822004c0406084012810182203411002602030420094f890083490820304406822004c04060840128c062806921242432980a00634205418242c20e0c10c00389002e0c451180c500d242e602061811308091cc010031a10c4510084c40a830040380406104012840682e6040040609001512111c05a81040611800700a830008aa610120080d0006181004a101a0b98100101824005450486180c458600cbd800d3480b0c10830708a002c61022080d04108a204038001860158458600cc340201098980c45cc0406001c0101a282431868040561102d40b08091000c80030c101a0a6620a868a0f9040d048630d009060c40561102d40b0809040682800640101a000c30042620541861821060e100b14202131200a8880d0400618056113000e3080900a83008451018132001900680c008aa101a084012840682080c104061080d04406821004a08025080d05cc080c2044101a082030410184c304202c509800700115402131200a8b081818408820341101a084012840682080c10406130c1080b1426001c0109890054401154c206061022080d04406821004a101a082030410184a6920200a8b08180200942034104228a001900406802131010988022a84068208451040608203080a8300351130188b0d00810182203411002602030420094080c1101a0880130101821004a7c48041a4841018220341100260203042009460314034909212194c050031a102a0c121610706086001c48017062288c0628069217301030c08984048e6008018d086228804262054180201c020308200942034173020020304800a89088e02d40820308c00380541800455308090040680030c08025080d05cc080080c12002a282430c0622c30065ec0070c10940058c2044101a0821144080700030c02b08b0c019868040213130188b9808133105f9040d048606218831144c3402418310158440b502c2024101a0a00190040680030c0109881506186084058a101098900544406820030c02b0898007184048054180422880c099000c80340600455080d0420094203410406082030840682203410802504012840682e604061022080d0410182080c24cc41420304406822004c040608401293b005603147301030c088c0038880a6018d086228801154603110c4510100e001154a002c610120084c43a904c304202c509800700426240151004553081818408820341101a084012840682080c10406129a480802a2c206008025080d04108a2800640101a0084c404262008aa101a082114410182080c202a0c00d444c0622c340204060880d0440098080c108025180c45868040541802b08980c500d242e602061811308091cc010031a10c4510084c40a830040380406104012840682e6040040609001512111c05a81040611800700a830008aa610120080d0006181004a101a0b98100101824005450486180c458600cbd800e1821100545840c0c2044101a0880d04200942034104060820308c0622c340202b08980c458600cc3042200a8b081818408820341101a084012840682080c10406130c1080b1426001c004550084c4802a2c206061022080d04406821004a101a08203041018440151610300401284068208451400320080d0042620213100455080d04108a2080c10406101506006a226031161a01180c45868040561130188b0c01840682203410802504012840682e604061022080d0410182080c24cc41420304406822004c040608401293b005603147301030c088c0038880a6018d086228801154603110c4510100e001154a002c610120084c43a904c304202c509800700426240151004553081818408820341101a084012840682080c10406129a480802a2c206008025080d04108a2800640101a0084c404262008aa101a082114410182080c202a0c00d444c0622c340204060880d0440098080c108025180c45868040541802b08980c500d242e602061811308091cc010031a10c4510084c40a830040380406104012840682e6040040609001512111c05a8130188b0c0197b001bca00d0584262e01117026601860a212821844068203026400320080d00061804038730040084c4c0622e60203000e0084c4802a2203410018600d050800a8400544c443198061410c2a090c61012080d040604c800640101a000c3004262188a20045526620a868a002034242c239808004262660183000e3980200b502c2024101a0a001900061840151101a090015000618c20243300c016284042626601850430a824300b502c2024101a0a00190040680030c010988622880115499882a1a280080d090b08e6020010988084c48088c4015161022000c31000c84005401098901118802a2c204400186200190800a8998828aa21100544068284005400186308090cc030e604002c508241c42a0c4660183000e398021cc080c202440032000c3040682008aa01a03015845f20816001c01098900544406820030c01a0a100150800a8988863300c28218541218c2024101a080c099000c802034001860084c43114499882a1a28198060c0038e600802d40b08090406828006400186100544406824005400186308090cc030058a101098998061410c2a090c02d40b0809040682800640101a000c3004262188a24cc4150d1400426240446200a8b0811000618800642002a0084c48088c4015161022000c31000c8400544cc41455108802a2034142002a000c31840486601873020016284120e2150623300c180071cc010e604061012200190006182034101a03015845f20810540a02815080d0420094203410406082030933105f9040ccc417e41020a8140502a101a084012840682080c104061180c45aa80499882fc82066620bf20810540a02815080d04200942034104060820309cc080c206061022398020802a220341101a084012840682080c104061180c45aa804a0b08445c0a62e0133105704140c4510022a8e081848486018d0b98081860440213161012180c5006a220030c01a0a2622193b005aa901cec017e041210184080c12002a0801313110cfc040901a082030410184660507c42042030810182c10623000e100544406821004a61811308090c0628383040018600d050800a8988867e020480d0410182080c2730203d6002e0828188a2242c200d05008070008aa61090b0c08800618c2024301889c10314d04205611504860080d0c0630c202400186180c611014c6601850486180071840480302600186020304406822004c04060840128e0828c30223018a00d44406342e602061012180070006180341448447220684c0630880a63300c282430c0038c2024001862206840ac22021313018c19806141218c20240101a000c3004262188a202a050140a8c0622d54024cc415c105031144008aa3820612121806342e6020618110084c5840486031401a88800c3006828988864ec016aa40610184080c12002a0801313110cfc040901a082030410184660507c42042030810182c10623000e100544406821004a61811308090c06280030c01a0a1001513110cfc040901a082030410184e60407ac0052161031144034140201c0022a984242c302200186308090c06227040c53410815844e0828c30223018a00d444063420341400186308090e0830881a101098862288802a22034100186308091cc010e604004060880d04101821004a50492062288c00380213150486141038c0622e60087301019d0414d042881a1010988622894d0420561102a050140a8c0622d540204060880d0440098080c1080250203044068208451100260203042009460314242432980a006342035113000e00d050006189002e0c451020304406822004c0406084012804262188a20201c12121801154188a23820a1c103006342e6020618110084c5840486031401a88800c30068289088e30188b55008c0622d540261a02015844802a22034100186308091cc010e604004060880d04101821004a50492062288c00380213150486141038c0622e60087301019d040c0622d540261a020158440a8140502a3820a121219cc040c302201a0a308090c0622e60084ec015c105186044603147301018007006828880a650492180071cc0406741000455180c45aa804484866181100d05184048603115301439802001154188a230188b550098680805611301888622880ac22a002c0045530809006342603110c45101584408070008aa5001630809004262603116aa0130d01006a229d802b820a30c088c0628e60203000e00d0511014ca09243000e398080ce820603116aa0130d0100ac22603116aa0130d01006a22031a10c4510084c40a8140502a50584222e05317001d48203188b0c10830708a002c61022080d04108a204038001860158454d042c300661a010084c4c0622e60203300c2824300ac2205a813000e308091000c80030c101a0a6620a868a0188a202c508241c5860841838402c50a005840426240151101a0800c300ac226001c610120211440604c8006401a030022a9f208166018504860158440b5026001c6101220019000618203414cc4150d14031144058a104838b0c10830708058a1400b08084c4802a22034100186015844c0038c20240422880c099000c8034067c8204150280a0542034108025080d0410182080c261821060e1140058c2044101a0821144080700030c02b08b0c019868040213130188b9808141218c340202b08816a04c0038c202440032000c304068299882a1a280622880b142090717c820682431868048306202b08816a058404820341400320080d0006180213102a0c30c10830708058a101098900544406820030c02b0898007184048054180422880c099000c80340600455080d042009420341040608203094d2026601860a212821844068203026400320080d00061804038730040084c4c0622e60204cc41598060c0038e600861012080d040604c800641c1820022a933105434500101a121611cc040021314cc41662219f0089660183000e3980200b502c2024101a0a0019070608008aa4cc4150d1400406848584730100084c431144c144202c50a00585840486001c0109890054400618f8044c003210015070608988867148200d050cc030e604050486180071840488006400186080d0431144058a1048388022a80680c056117c82066620acc0306001c730043080904068203026400320e0c1133105434504cc41662219f0089660183000e3980200b502c2024101a0a001907060899882a1a2806228982884058a1400b0b08090c003802131200a8800c31f0089800642002a0e0c113110ce290401a0a198061cc080a090c3000e308091000c80030c101a08622880b1420907101a03015845f20810540a02815080d042009420341040608203080c6226601850430a82430406820302600186282490868a00561102a0c0100e0108a2800640101a0080d09090c6031173010398021820c480161200a8800c31f0089800642002a0e0c11cc010c1062400b09005440d610660183000e398021840480302640032000c304068299882a1a28200584c003802131200a8a00190040680030c3300c1981414121805a8161012200190040680030c101a0998061412184345050430816a058404820341400320080d000618a09210c451198060cc0a0a090c61012080d05000c802034001860084c431144058a15341081ac040680c188a202c508241c40ac22f9040ccc41600190040680030c200a8800c3184048c20607300400d01804262800640101a0e0c10120e24015100186308091840c0e600801a0329a4040a8141886250486308091000c80203400186080d04108a20541800455080d04200942034104060820309ae800c30420c1c22800b18408820341042288100e0006180561153410b0c019868040213130188b98080cc030a090c02b08816a04c0038c202440032000c304068299882a1a280622880b1420907161821060e100b1428016101098900544406820030c02b089800718404808451018132001900680c008aa3300c2824300ac2205a813000e308091000c80030c101a0a6620a868a0188a202c508241c5860841838402c50a005840426240151101a0800c300ac226001c610120211440604c8006401a030150280a0542034108025080d0410182080c24ec01420308c00380540a00455308090040680030c08025080d05cc080080c12002a26221810182203411002602030420094188a261811180070042620540a0045530c088011546001c0109880d445cc010c302261a01180c44c0622c340201a88a980a1cc040008aa0201c0084c43b0441838430188b0d0080ac22188a261811180070042620540a0281529a0840680c0030c0181307520840682203410802504012840682e604061022080d0410182080c261821016284c0038008aa01098900545840c0c2044101a0880d0420094203410406082030986084058a13000e0084c4802a2008aa61030308110406822034108025080d0410182080c253490100545840c01004a101a0821145000c802034010988084c4011542034104228820304101840541801a88980c4586804080c1101a0880130101821004a30188b0d0080a830056110406104012840682e6040040609001512111c05a81040611800700a830008aa610120080d0006181004a101a0b98100101824005450486180c458600ca69013300c305109410c22034101813200190040680030c0201c39802004262603117301026620acc0306001c730043080904068203026400320e0c100115499882a1a280080d090b08e602001098a6620b3110cf8044b300c180071cc01005a8161012080d05000c8383040045526620a868a002034242c239808004262188a260a21016285002c2c20243000e0084c4802a20030c7c022600190800a8383044c44338a410068286601873020282430c0038c202440032000c3040682188a202c508241c4011540340602b08a6620acc0306001c730043080904068203026400320e0c1133105434504cc41662219f0089660183000e3980200b502c2024101a0a001907060899882a1a2806228982884058a1400b0b08090c003802131200a8800c31f0089800642002a0e0c113110ce290401a0a198061cc080a090c3000e308091000c80030c101a08622880b1420907101a030158440a8140502a101a084012840682080c10406126620b3b005ea104cec017e041210184080c12002a0801313110cfc040901a08203041018499882a002a02030440098988864ec016aa407d52019d802fc082598140406820341408025020304800a8040380045530848400618c2024301889c10314d042056117c420682430040686031861012000c30311440213102a050140a8c0622d54020ea41018c453310599882840611800700a830008aa610120080d0006181004a101a0b9810010182400544c44330c088c0628988864ec0166620bcc080203410406082030890b08188a23000e0100e001154a682102a0529a4040ac220692101a03000c300604c998828318892161006a22188a20045500d05008070c212103580b98081860440030c61012180c44cc030054185b40442030810182fc040f50826762020604c8006400186080d040d6021d88261022100150101822004c7e0204024b18404808451018130100e1000c80030c200a89980600a8309088e0ec41308110800a8080c1100263f01037d001080c204060bf01033b005bc9008eb403e0412cc030a0861101a080c099000c80030c5049098007008070e600830188b98081cc010c1062400b090054400618f8044c003210015070608660183000e398021840480302640032000c3040682008aa4cc4150d14004068485847301010d141410c2a0921400b080d0180426240446200a8b0811000618800642002a200584c003802131200a8a00190040680030c400320080d0006180213101a03054188cc030e604050486180071840488006400186080d0431144058a1048388022a80ac22e600860831200584802a20030c7c022600190800a8383043300c180071cc010c20240181320019000618203414cc4150d141002c20340601098901118802a2c204400186200190800a8801613000e0084c4802a2800640101a000c31000c802034001860084c40680c150623300c398101412186001c6101220019000618203410c451016284120e20561102a050140a8406821004a101a08203041018499882a424300c685cc0406001c00455062289860440213161012180c5006a220030c01a0a2622193b005aa901cec017e041210184080c12002a0801313110cfc040901a08203041018499882a002a02030440098988864ec016aa407d52019d802fc082598141f1081021316a811121219cc040c302261012180c5000618034144c44327600b3b005f8104fb40067600a101846001c00455308090040680030c0802528250410182400544c44312161070608188a201a0a0100e001154c212100186308090c06227040c5341080d0180ac22080c204060840128802a26001c048388e0c1004262034142002a000c3004068988867e020480d0410182080c22002a08013000618020344c4433f010220094080c204060be2103cc0806031801a88998061412180302600186282490040685040e30188b9808031144881a150490b0c088042620030c61012180c44a081c603183300c2824318404802034001860084c40680c60318242c219806141218c20240101a000c3141242188a202b088150280a0541d4827348035d0017b001c30420c1c22800b18408820341042288100e000618056116180330d008042626031173010282431868040561102d40980071840488006400186080d0533105434500c451016284120e2f9040d048630d009060c40561102d40b0809040682800640101a000c30042620541861821060e100b14202131200a8880d0400618056113000e3080900a83008451018132001900680c008aa101a084012840682080c10406139810184088e600801098980c45cc04099882c003210015070608a090c3000e3080900604c8006400186080d0431144058a1048388022a8c0038008aa2002a0080d14121805a8161012000c30802a2d540261a02015845f208199882c003210015070608800642002a000c30802a2d540261a02015845412186001c6101220019000618203410c451016284120e2f904082a050140a8406821004a101a082030410184063114cc417980208088ca096050492060e118600cc30420109890054440682a090c3000e398080080704015100186308091cc01099882a1a2828243004262c202401813200190040680030c101a0b980208088ca096050492060e118600cc30420109890054440682a090c3000e39808031144008aa7c8204022a80807005418004550140a8080700541802b08821144406821004a101a082030410184d7400101a0880d04200941004a101a0b9810184088203410406082030986084058a13000e0022a8042624015161030308110406822034108025080d0410182080c261821016284c003802131200a88022a9840c0c2044101a0880d042009420341040608203094d24040151610300401284068208451400320080d0042620213100455080d04108a2080c10406101506006a226031161a01020304406822004c04060840128c0622c340202a0c015844101841004a101a0b98100101824005448447016a04101846001c02a0c0022a984048020340018604012840682e60400406090015141218603116180339810184088e600801098980c45cc04099882c003210015070608a090c3000e3080900604c8006400186080d0431144058a1048388022a8c0038008aa2002a0080d14121805a8161012000c30802a2d540261a0201584533105800642002a0e0c11000c84005400186100545aa804c340402b08a82430c0038c202440032000c3040682188a202c508241c40a8140502a101a084012840682080c104061020304406822004c040608401289090c031a1730100e0c10c0038008aa0c45130c08804262c20243018a00d444006180341448447180c45aa804603116aa0130d0100ac226001c01a0a0080d141218c202400186062288042620540a028150752080c62299882f3004101119412c0a09240c1c230c0198608402131200a8880d05412186001c730100100e0802a20030c61012398021cc010058a1504b028251030708c30066182130c088c003802131200a8a00190040680030c504a230c08830708058a101a030084c4802a2c204400186200190800a80d8617c42050d14141218021316101200c099000c80203400186080d05cc01040446504b028249030708c3006618210084c4802a22034150486180071cc040188a2004550022a8080700541804228880d04200942034104060820309cc080e6008500160140a806828084510201c000c318208c0213161803180c45cc04099882f3480062188108a20541802a050022a806828400540101a282431840480302600186080d05400580092c04228a001900406804038004550140a9840480302600186100545cc010e604002d44080d04200941004a040610203040ac22d74005ec0070c10940058c2044101a0821144080700030c02b08b0c019868040213130188b9808133105f9040d048606218831144c3402418310158440b502c2024101a0a00190040680030c0109881506186084058a101098900544406820030c02b0898007184048054180422880c099000c80340600455080d0420094203410406082030933105f9040ccc417e41020a8140502a101a084012840682080c104061018c4533105008aa0201c3080900604c0030c200a8b98021cc080f8044fc8204022a8080700541804228880d04200942034104060820308068289888673020020305f0089f900482b08b5d00040682203410802504012840682e604061022080d0410182080c24cc41420304406822004c04060840129860440213161012180c512111c1d48261821016284c003802131200a88022a9840c0c2044101a0880d042009420341040608203094d24040151610300401284068208451400320080d0042620213100455080d04108a2080c10406101506006a226031161a01020304406822004c04060840128c0622c340230188b0d0080a830056110406104012840682e6040040609001512111c05a81040611800700a830008aa610120080d0006181004a101a0b98100101824005450486180c458600c9988284060880d0440098080c10802512121806342e60203000e0022a831144c302201098b08090c0628035110018600d0512111c603116aa01180c45aa804c340402b08a8243004068188a261012000c30311440213102a050140a83a904063114cc417980208088ca09605049230c0198608402131200a8880d05412186001c730100100e0c00384015101a0a000c30800a84005448447282430c0038c2024018132001900061820341004550022a8080700541804228880d04200942034104060820309cc080e60080c4312800b00a05403414042288100e000618c104601098b0c018c0622e602001a03000c300604c021310c4310211440a8300540a0045500d050800a802034504863080900604c0030c101a0a800b00125808451400320080d008070008aa028153080900604c0030c200a8b98021cc08005a88101a084012820094080c204060815845ae800bd800e1821100545840c0c2044101a0880d04200942034104060820308c0622c340202b08980c458600ce604061030308111cc01040151101a0880d04200942034104060820308c0622d540203188b04188108a26001c200a8880d0420094c302261012180c500ac22034144c443398101f0089e604061030308111cc01040151101a0880d0420094e6900101a082030410184d740061821100545840c0c2044101a0880d0420094203410406082030986084058a13000e0022a8042624015161030308110406822034108025080d0410182080c2200a8b08180200942034104228a001900406802131010988022a84068208451040608203080a8300351130188b0d008c0622c340202b08980c458600ce604061030308111cc01040151101a0880d04200942034104060820308c0622d540203188b04188108a26001c200a8880d0420094c302261012180c50068289888673020020305f0089e604021a2830c10984088e600860831100544406822034108025080d0410182080c20c45110d14186084058a13000e0084c584088e600860831100544406822034108025080d0410182080c202a050140a9cd200034144c44339810010182f8044fc802415845ae80020341101a084012820094203417302030811040682080c10406126620a10182203411002602030420094c302201098b08090c06289088e0ea4130c1080b1426001c0109890054401154c206061022080d04406821004a101a082030410184a6920200a8b08180200942034104228a001900406802131010988022a84068208451040608203080a8300351130188b0d008101822034110026020304200946031161a01180c45868040541802b08820308200942034173020020304800a89088e02d40980c458600c9988284060880d0440098080c1080250084c5aa044e602061811308090c062803414484470140a80a8140561130188b550083a90406311101a0880d04200941004a101a0b98101840882034104060820309331059d802e1821016284c003802131200a88022a9840c0c2044101a0880d042009420341040608203094d240008aa01098900545840c01004a101a08211452111c40054101a082114410182080c202a0c00d444c0622c30064cc4167600a0c622ea104f508267600a3b104ea104d74806fa003d4209080c1101a0880130101821004a01098b54089cc040c302261012180c50068289088e0ea41018c456d011c106202a05021144c003840151101a084012986044c20243018a00d0513110ce604004060be011210182203411002602030420094021316a81139808186044c20243018a00d0512111c080c1101a0880130101821004a01098b54089cc040c302261012180c50068289088e5b404475209cd200e604061030308111cc010c3006200a8880d04406821004a0802502030810182056116ba002f600379401a0b084c5c0222e04ae820080c1101a086092040098080c1080250100e00b144080c1101a086092040098080c10802529a40410182203410c124080130101821004a04060880d04304902004c040608401293170088b8104060880d04304902004c0406084012808070058a20318882030440682182481002602030420094080c1101a086092040098080c1080250100e00b144080c1101a086092040098080c10802529a40410182203410c124080130101821004a0201c0162880c622080c1101a086092040098080c10802535d0017b001080c1101a086092040098080c108025020304406822004c0406084012810182203411002602030420094080c1101a0880130101821004a30188b55008c0622d540261a0201584541218c20240101a000c3004262188a202a050140a808070058a203188820304406822004c04060840129ae800bd800de40442030440682182481002602030420094080c1101a0880130101821004a04060880d0440098080c108025020304406822004c04060840128c0622d540230188b550098680805611010988622880a8140502a0201c0162880c622080c1101a0880130101821004a6ba002f600379011080c1101a086092040098080c108025020304406822004c0406084012810182203411002602030420094603116aa0130d01006a22188a202c508084c40a8140502a03188820304406822004c04060840129ae800080c1101a0880130101821004a30188b0d008101822034110026020304200946031161a01180c45868040541802b08816a04c0622c300604060880d0440098080c108025180c45aa804c340401a88862288042620540a028150100e00b1440631104060880d0440098080c10802535d0017b001bc80884060880d0440098080c108025020304406822004c04060840128c0622d540261a0200d44431144058a1010988150280a0540631104060880d0440098080c10802535d00010182203411002602030420094080c1101a0880130101821004a30188b5500986808035110c451016284042620540a02815018c4410182203411002602030420094d740004060880d0440098080c108025180c4586804080c1101a0880130101821004a30188b0d008c0622c340202a0c0158440b5026031161803020304406822004c04060840128c0622d540261a0200d444311440213102a050140a808070058a203188820304406822004c04060840129ae800bd800de5006e28214161098b80445c095d04030114001860ce410a0e04800a86601860a212821854160220341400320080d0006180403873004180c45cc040021313300c282c04c0038e600802d40b08090406828006400186100544406824005400186308090cc030058a101098998061410c2a0b0150486016a058404820341400320080d000618021310c45139802141608a09240c4513051098280c1838402c50a0058584048800643000e0084c4802a2203413300c282c04c0038e600861012080d05000c80030c01a033e4102cc030a0b013000e3980200b502c2024101a0a001900061840151101a090015000618c20243300c01628404262f9040ccc415001513110cfc040fa820075208cc030a0b013000e398021840482034140032000c30802a22034101a0a10015000618c20243300c01628404262034060ec110022a8cc0306001c73004282c05868046031102d40b08091000c80030c101a0a6620acc030a0b013000e3980203114405a81101a0a0019001154c20241c18210015090b08f904080455308090040680030c200a898007090a28400544c44312161179081203410aa213d41003a904063113300c305109410c2a0b01101a0a00190040680030c0201c398020c0622e60203300c282c04c0038e600861012080d05000c80030c0045501ac040680c069213300c305109410c2a0b01101a0a0019000618a09213000e0100e1cc010603117301006228982884058a161012200190c00380213161a01200584802a2800642002a000c31000c8400541c1823e4102802a20030c61012198060120e2188620aa2107620831144c144202c50b08091000c86001c01098b0d009002c24015103584198061416026001c73004016a05840488006400186080d04cc030a0b013000e398021840482034140032000c3031144058a10109881ac040680c008aa2ba0839810184088e600861a01282505820c4a002c200a88100e001154800642002a000c30802a24005400186308090cc030e60400c451016284011540213140032000c31412829088e4c44300d050cc030188a202c508022a9410c2a0b013000e398020c0622e6040610122001900061820341504a23041880b14205a81200a8b0811000618800642002a39802186804a094160831060e10c003840151001861001513110cbc840c00320080d000618401510201c398021cc040a086102c50998141f1081a0944608310162840b5024015161022000c31000c8400547300430d00941282c10623000e10054400618400544c4432f2103000c80030c400b08084c4310c46001c0201c398020c0622e602002c50998141f108198b804cc41682511820c4c104602d408022a80807002131200a8b0811000618800642002a0761080d602034063300c0622880b142008aa50430a82c04c0038e600830188b98101840488006400186080d04ae820b9840a1a28200190800a80030c200a8b9802186084a002c200a88022a9840c00030c6102239810184088e600861a01282505820c418384200a8800c3140058008aa004550241c40c622b9840a1a2830c10940058401510045530818000618c204403580815029cc080c20447300439808141608a002c200a88022a941218034140045500d05004068a090c50584308091000c80030c101a08022a804262e604001098b08111cc0106031173010200190040680030c200a8800c3184048c20607300400d0180426202131200a8800c3184088e600873010062288120e2800640101a000c30802a20030c61012308181cc0100340601098b9a4000a8141886250486308091000c80203400186080d04011545741002a0c000619000c840054000c3000c31cc0800018661022398020c0622e6020048388084c48088c401516102200d018021622034400186200190800a8a090c61012080d05000c80203400186100544406820030c61012308181cc0100340601098b9a4000030c0540a00455100151000c84005400186100545cc010c30425001610054401154c206000186308111cc080c20447300430d00941282c10620c1c210054400618a002c004550022a8120e2063115cc2050d14186084a002c200a88022a9840c00030c6102201ac040a814e604061022398021cc040a0b045001610054401154a090c01a0a0022a8068280203450486282c21840488006400186080d040115402131730200084c584088e600830188b98081000c8020340018610054400618c2024610303980200680c021310109890054400618c2044730043980803114409071400320080d0006184015100186308091840c0e600801a030084c5cd2000540a0c43128243184048800640101a000c3040682008aa2ba0800061830d20006980c1440024b184048010b101a0330811000d301828840032100150006182004c000c3080d04200941004a0406102030433904283810024880508992302586140c30c0150600061805a8101a0a282490f0c20283814c4c1282c052005c485810c45101628809d026001c004550080d00030c60311610120028a0009220142200510b9804009422e600418007060a0430504002090020900020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 74100000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x64a93254570c98aa2424283808080808080ff, 0x6c08018508040c4020620082a6ba0075e003922081838103e400c003800514052110361001b0400d804283011418200d2080692000083002090008240020a),
  (0x64a93254670c98a92424283808080808080ff, 0xc0540640a0301500d20406142078a002d080090880c05403481012110040c40b44005a0802d0080d2080692000083002090008240020a),
  (0x64a93254968c98aa2424283808080808080ff, 0x18007060a0430510283011418400d2080692000083002090008240020a),
  (0x64a93254970c98a62424283808080808080ff, 0x1800700d20806920182810c1440a0c045061000083002090008240020a),
  (0x64a93254970d19232424283808080808080ff, 0x3904182810c1440a0c0450610002090020900020c0020a),
  (0x64a9464c670c962a2424283808080808080ff, 0x8130400922484063008a18044420194204c100248921018c022860111040e108130400922484063008a1804440030c108e2040e1000618c022248406002488108c5f420106c08040e1000618c022248406008160c084400618102410402302011820490200510361001b0400d804004120010480020c0020a),
  (0x64a94654370d162a2424283808080808080ff, 0xc028204c18040a30a0244301148006410028820304400a2080c1080251a06040030c60111282070108c4015420180e038180020a9c4208c7020638020e1a00098142848214240860a043050400083002090008240020a),
  (0x64a94654570c962a2424283808080808080ff, 0xb280069800145040b05000c85040e242830a1604d0b0088061448863e81032f04012c42036040100e001054004912820725e0800030c00aa1008161a0440006181004a08025080145ec801f7000ebc0001b0800d82006c02340a01a0410d020200083002090008240020a),
  (0x64a94654670c562a2424283808080808080ff, 0xaa2001451805040030c6011124221001244098140621104023080144400a21004a010188080c40105400083002090008240020a),
  (0x64a94654670c96292424283808080808080ff, 0x242210012449080c6014104023080144400a21004a7b4007e8103f4801fb000ef800006c040361000412000418008240020a),
  (0x64a94654670d15292424283808080808080ff, 0x242210012449080c6014100186040b053200cc201404023080144400a21004a71082006a0403510004120010480020c0020a),
  (0x64a94654968c962a2424283808080808080ff, 0xa0844301842005104120880144104821004a72082060a043051000083002090008240020a),
  (0x64a94654970c96262424283808080808080ff, 0x6bc00060a043051000083002090008240020a),
  (0x64a94654970d15262424283808080808080ff, 0xa0844301842005104120880144104821004a6160200b01850422180c20201c0801441048220051041208401280104ce210403e10060a043051000083002090008240020a),
  (0x64a94664370c962a2424283808080808080ff, 0x60144000c318045122048800642800e3a8104540c20082a02118801a6000514aa12115030921219aa0409102428207060e05002c2c240624243354081226402a06103510804c8400d300028a15050a00585220485001c004150082c40301cf51006a820001650c022860111000c304013050920080c208026020308400a2d50044880601b0800d82006c08036010a12085090200083002090008240020a),
  (0x64a94664670c95292424283808080808080ff, 0x62880350404a1100c510120c409422018a20105881e2800e8100483100d410040a8400a220051040230040a80807000491005140028840e8400741003a01006a040351000412000418008240020a),
  (0x64a94664970c95262424283808080808080ff, 0xfc0406a0240203280030cfc1003c0240a0844c0228601110c10608014420098082483c0a01e0c000e8400741003a01060c043061000083002090008240020a),
  (0x64a94664a68c95292424283808080808080ff, 0x1212c0909240320a0a1a05002c26014100186020b043001c5001c6200a31009003144024220201a200190441c202430012110012440681400a214003200124408068220e1102608100d0009220340a5a580000619002c2d400c720a0180505000c804034001860a1a0806d04082c200d410090c0014420102a1002888014410094f490072082006a040351000083002090008240020a),
  (0x64a94664a70c55262424283808080808080ff, 0x20b0800514204c1002488150280c4222005110028820128020540203101018802099bb00000083002090008240020a),
  (0x64a94664a70c94a62424283808080808080ff, 0x5040e016c124450450d02010aa3008a244580105821800e2800e00b018c02820030c00910802098048443d208910708c0c44c0288001862800e202188409828016101603180504206820030c00413009088005141800e15860804884080705840a0c007244504c02820030c110708a1a0804162082c20201c0090c00051400826012110048840580c00491102608012440c830bd04084161000a280a43020051100288201297a401fd000dec0073b001bd00000083002090008240020a),
  (0x64a94664a70c95252424283808080808080ff, 0x483110111802542012a240032020b043001c5001c3008881d020006180092100815140070c0222103410c007020b0410584800642800e180444206821800e02118820b05000c80028a1107082d1080e8100030c004908100e0084628006404160860038a0038020b100dc4242431c128001b81300a0800c300807066c10c0430bb90029081c6011105a2101d020012420049104025020128400a2fe000fe400400619e9200e090403a1001d0400e804004120010480020c0020a),
  (0x64a94664a70c96232424283808080808080ff, 0x590400083002090008240020a),
  (0x64a94664a70d15232424283808080808080ff, 0x204c1000c3200190105820049102a0c264109c42201800e2b00c358021ac080601110018620058440982004910c00714007000d30054186100a30809010582004910101a2001900030c0540a00186374021be0006014100d440022840846201a880201c002284020542005110028820129ec200e21046b002006a040350400083002090008240020a),
  (0x64a94a4c370d162a2424283808080808080ff, 0x3050200412000418008240020a),
  (0x64a94a4c570c962a2424283808080808080ff, 0x3060200412000418008240020a),
  (0x64a94a4c670c562a2424283808080808080ff, 0x31109a10100061840054001450188440030c04c22081240012440c4420028a03108800618098140082a004150080c5ed001d7100342201a1040d080400083002090008240020a),
  (0x64a94a4c670c96292424283808080808080ff, 0x6588272c41396209cb104e588272c41396209cb104e58824040b001450108610cd053141800cc22c50240c107012861c4060ea020084308100e001442024300121135640006e28a21a14c461314180307080501c4ccc03880c009062108610201c0090c1d40400242200510b2c412de800605111954092d413940480102c7501022018809422024220121832c412de80002422084308090880144202e816588252d41333104c5060628120608380416204038710183a808060d040483101218009089962096f40033a08009088210c2cb104a5a824040b004162200d1002ca0120c40486002422658825bd000ce820024220843080fe000484400a210024881b82196209cb900e5882412845962096f400658827880c1800e0c0034024188090c0048440102c00248809088210c20102c005140012440484400a21658825bd00007f00c0070010588016500092204a18600383a80818a0480640a02508ba8080401a20059400816001244094300640a02508b140c002058020b1002ca00124409430c0070032050120c40486002422008160012440484410861008160028a000922024220051080ba09cd021066110280e01906000922ca024008163a80818a06006611002ca31405194048ea02060098b880c1d40400102c0cc253880c180068ea0201954080d039d4040020b16281200165006e28e211101a07181445c4060ea020628120190280942202a91002ca001244094300640a0250880ba099404804a180320c0040b1d4040c0070710183000d1800e002430012110040b00092202422084308040b0014500049101211002885333009184844807156820d0b0018381037400006180cc22918480320c32809180068ea02048c240190600486002422084308028855404488062012113a8080210c200a21008163560218a01804a180c1c09a12051201c00491484a0b2c41202058587042c3c02425051201c108610c1c0a20188048440102c005140012440484400a2100145006c10d0808020b1032050120c404860800640121100288523208200d134202001244800a8cb104ed8804a1608401a24005400d821a10100092255218400b0aa8089d4040306181830c0a86880d50228582400b0aa8089d40400501c10068806c10d080840054008163664020370402e8248c900128600364002422035408140700370428582400b0aa8089d404004a180c1c0819a09800e0081c1024188128600370406a810280e006e080a03806a8102418860e04543441838203540b3c01006e0c28582400b080ba040d5020501c00dc120058554044ea0200250c01aa040a03801b822c306066e000e04c07406400b0b10070290b0c00700250c006e080cd040501c02418a8a2872309003706400b0aa80883070403706400b080ba040d5020501c00dc10a1609002c2aa022750100128600d5020501c00dc131007123280801610a42c3001c00943001b82033410140700906206a810280e006e08290b0801615501101aa040a03801b826200e246501002c2148586003801286003704066820280e0120c51201c91940400b08a1608543441838201b830a1609002c202e815349041aa040a03801b8201741156821ce040680c1035408140700370404a18035408140700370404a186003801aa040a03801b820381320058588038148586001a01286003704066820280e0120c4b0c185860c0cdc001c098290b006682600380120c40943001b82033408140712309003706400b0aa80880d5020501c00dc1012861800e006a810280e006e080e04c801616200e0521618006804a1800dc1019a080a038048312c3062240392328080161142c10a868806e0c28582400b08c1a043070203706142c120058405d0206a810280e006e08b0c1819b800381301d019002c2c401c0a42c3001c00943001b820334101407009062a28a1c8c2400dc19002c2aa02203540814070037045860c0cdc001c0980e80c801616200e052161800e004a1800dc1019a080a0380483144807246501002c228582150d100dc1850b04801611834080dc1850b0480161017409a030460d04200d100d821a10100a038200d12002a0128600a038200d12002a0128600a038200d12002a01407009422200d12002a0120c40a03804a186003810015004162ea0203e204460e040a03840054010588a86883060c0501c100689001500a03804a11100689001500906206a8103341014070401a2400540250c014070401a2400540250c014070401a2400540280e012844401a2400540241881407009430c00702002a0082c5d40407c4088c1c0814070800a8020b1150d1060c180a038c00702002a0082c40906204a180174101ba000d502d51042c306066e0005d0207406142c120058588038148580c1c0860e080cd040501c6003810015004162048310250c006e080d502048310280e1001500416206a8175010014070401a2400540250c01aa040a038400541006881aa040a0384005403540ba80800a03804a181006890015004162918480c1c0aa80880cd0204831550112461200a0384005400248a005840d502048310280e3001c0800a8020b11830c01aa04090620501c2002a0082c4543440501c6003810015004162048310250c00ba08b0c1819b801834080ba040e80c28582400b0b10070290b01838103341014071800e040054010588120c409430019a218341006c10d08088006410068900150036086840400248954861002c2aa022750100c186060c302a1a26cc80406e0805d0404a18012110090c12324000a210201c36c4031201c28582484a082070406e0c9184800d821a1010800a8004910320c100544802a20018600145020118802a2064180320504090420490ea04075200246c000360201b08342201a1040d0804002090020900020c0020a),
  (0x64a94a4c670d15292424283808080808080ff, 0x9430054220024881502809062018a202a0501508809062c2014610180120c40a814004910250c015088009220540a0250880628803414a7820c8582308090210c26243002b413080918406005422024188150c00943004a1102a11006288034140049102f04000c302048204a1831218015a08094300030c610123080c00a8600542200248815028090621086100d410409041008c00a2131218015a0809430054300201c040920009220540a02418b080c000618c202400d4100288402054ea040750023a90000350201a88342201a1040d080400412000418008240020a),
  (0x64a94a54370d16292424283808080808080ff, 0x5090400412000418008240020a),
  (0x64a94a54570c562a2424283808080808080ff, 0xaa2010188080c401054ca104001450188446980400412000418008240020a),
  (0x64a94a54570c96292424283808080808080ff, 0x40a094103830702064182408a12014450b0428581342c00c1028033440501c034508a1604d0a0468580182050128440c83048114240288090880486089920005108923840d142d7004024188090c16d04100a21008163da003ec080f64003020a100150a081c183810320c1a1440900a228582342821a1600033440501c034509a1408d0b00604142408a080344800a804a110320c12014404844024304409080288408070019a22408a12014450b046858008160840b200484401b8203a0a01a2840681c880613020a080344800a8019a20280e01a284d0a04685800320c120450900a2880613020a012844401a240054012110120c4014420102c7b02035d0006081400491000c3081140102821004a7b8000d90406c8048990444d80006c040361000412000418008240020a),
  (0x64a94a54570d15292424283808080808080ff, 0x65082006a040351000412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26250000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x64a94a54670c56292424283808080808080ff, 0x132014c500c00d82220099842821800e340a08c102850b048016118205080344d08084005400c92000a2800922024a261028b1403184242c2111200a8a2648850b0430058040e0860038331440721401251088385d00c0200d134202006c10800a80102c200a88006182009406a10008160080c40f60006a200350401a804d08806841034201006c0403610004120010480020c0020a),
  (0x64a94a54968c96292424283808080808080ff, 0xcc82001b0100d84060a043051000412000418008240020a),
  (0x64a94a54970c56262424283808080808080ff, 0x10490082412002a0080c404062008260c141018845ab008fc040fe4007f8003e9800f580067880060a043051000412000418008240020a),
  (0x64a94a54970c96252424283808080808080ff, 0x244039130c08094440430a00190104820669071022389010c080c282911820508034430504004912002a081140104821004a00d84002485451423040a4880730245060d04386803020a0090881954304038514508c10292201cc09141c34018105004844042310c105100150408a0082411022124403981228306821c34018105008070046a10320c28a2840c8303040a6e804406c2003450220620c06104012840884306821c340388110408840824804120809088a680c0340e18205001245012883040a0c06102090420094204427e0204108c4041623040a0201c001244c08286040618341060a092201cfc080ae9046025106081408241080253f010208462020b1100688881c02009480861182050100e010482004913020a18101860d049100e7e04057482208462020b1404308100e06081460406100688881c000922400541022802090440884384820211881906004162004913020a0b0a84a081c3040a00d840068a1012883040a0c06102090420094fc04082118880344440e01004a404308c1028080700824100248981050c080c306820c141244039f81015d208c04a20c1028104821004a7e0204108c4401a22207008025202184608140403804120801244c08286040618341244039f81015d20882118880344080702207008025202184608140824100248981050c080c386801c2410108c5010c20403818205181018401a2220700c141001244800a8204500412088110860d04604140c1410108c4009220641818205006c2003450400541022801906060814220623020a081108800a80423110068860a080092240054102280603080846206418404308c1028401a21828200248900150408a01004a080251001500092220442041240209040f540062a1033503d90019b0400092100816376003ae008df000fb8000006199b200364101b20122641113600182810c144006c040360800412000418008240020a),
  (0x64a94a54970d14a62424283808080808080ff, 0x5040e200a88026880981c073040c0610068380370201b840c30c38a1000c038304182002a081140120c24821c7c0604209049062802d84183410c01600981c8914104830806838037024015100dc138a1000c038182822002a081140104821004a48c5128a0880a430c2014484070c10284098280161041209005440c0380521801603308050800a802131400b0802688e9804306820c141081140104821004a004d08100e1f808162c1071410000c300244204c0e300e1224c100a4300503100dc1018070800a8809e01834138a009c5040c20140101a000618042623040a10260a005840134280064001860241841048201b8244890b8a1000c03842070016033080500406840054000c30084c4013420030c18341024184408a008241080253f0102c5820182820201c0048840104c601c1100688100e0800a80521103f0401b0a00e60206c0c7148086030840884c2141300e0941039f028189141400b08209040981c01b811834138a101840a0c20440c141081140104821004a71410000c30c03225040e0201c00061912242e2820001860c1a0830504008267e02040209802450012214498098b0400580c3040a00248bf2003ed000e280471600060a043051000412000418008240020a),
  (0x64a94a54970d15252424283808080808080ff, 0x61482060a043051000412000418008240020a),
  (0x64a94a54970d16232424283808080808080ff, 0x8a10201c141038c0322033146382028818800618c20440c061081108401a208241282070c1a08802a2200d10c141000c30800a8204500412084012984028005943020a08034405b0800a2a400b081c0c184028c205040834000c30c080c4015110068840128a081c60406300c89816400061804e28016430028a9002c2070306100a308141020d00030c30203100544401a2204501022108110810490082412820718064512418c20143020a006838088540030c005150028a8042625040e300c8a24831840286041400d070110a80061800a2a005150084c41048208248102280c1a085950201a0e016430110a805b0800a2a01098800c3000b2800a2a038180a0a44104822045004120881108a081c60406300c8981640088540030c041208209044088400a2a28207180645840280059400186181050042625040e30203180644c0b200442a00186020904104822044200515141038c0322c2014002ca000c30c0828021311e6400e12401048208248102280028a80e060282910e70408034430184204420412082090420094180c210221020904104821004a1414882090410482204420e704060828a081c6040661088b890400590c0442a016c20084c40e060c20144ec0447702203702040380201c00a6446081400491000c300228402058008a1038142f6003f9001c702063802060a043051000412000418008240020a),
  (0x64a94a64370c562a2424283808080808080ff, 0x5090400412000418008240020a),
  (0x64a94a64370c96292424283808080808080ff, 0x14241006c040361000412000418008240020a),
  (0x64a94a64370d15292424283808080808080ff, 0x14241006a040351000412000418008240020a),
  (0x64a94a64570c95292424283808080808080ff, 0x244039310c08812444030860c21000c80814100c51006a080906201a820250882050420098078a003a040028840906201a82005108040a93120898b0003a1001d0400e80401a8100d44060c043060800412000418008240020a),
  (0x64a94a64670c55292424283808080808080ff, 0x350800628804062020310201c0040a80f50068404080260012440a81406a200350401a804d08806841034201006a0403510004120010480020c0020a),
  (0x64a94a64970c55262424283808080808080ff, 0xa8440540a03108860c10025420180e004d08026880c442009a1004d1000a280c4220541802a050012440104c02031010188040a95f001bf000fac00060c043061000412000418008240020a),
  (0x64a94a64970c94a62424283808080808080ff, 0x13440521811038100150005142206271410019060c0828001860290c019060802a2052180320c081108408a00906104120a8a0880a4300028a110310881c0c082801b8471028081141c50800906104120840130c580402c0624188a244840a4300028a5141138a080c580402c063020a009088048601830400d83015a040ac1403681488922645000a430c0034016031810503060840054000c3100544408a0e28407141038a009002c20824114305120c45320900906100d0710054403704204507142030a0900a430c0034004d238a080c5804f48040c18202090420098009a10320c0100e00051402430004133f0102cd820008260091400908802442483110014528a089c50406041401211100544120c220450041208082c4048606041410068800a289062201b8100dc22401a1c40a0401511022838a100120c208241080260100e1122421830414305224484013420641801058900544c0828200d11022802090450d04483114489080b6080370201b843020a0803440ad2007610032050140c40341c99048480343001c0802a22045071420060c10104821004c010588100e1c50400028a01218002099f8081024220091098b040c580402c0600248bf2003ed0009930071600060c043061000412000418008240020a),
  (0x64a94a64970c95252424283808080808080ff, 0x49087682205b040299101058801244084620028a038140100e0012420102a5ec007760020030cdc9004c482262c000e8400741003a01060c043061000412000418008240020a),
  (0x64a94a64970c96232424283808080808080ff, 0x1641060c043061000412000418008240020a),
  (0x64a94a64970d15232424283808080808080ff, 0x24403901382809c42b00c389009ac02028681027088012440681c0631130023120c4413184c20440c0a23705000bc1005418200a88150280681c0631102a0529f00208462c20301006898101890622d601002a050138440bc2001b8471208020328802a2c2014488070108c4020540102a004510022840a830020340034c1005440a814006981006880124584060e202202a0518908984048604062418882032800d30200d1002488108c56e04004231008150040a801144008a11e90440d0380c6220540a53e007f0102c080c4831114e410108c584060200d130203120c45ac0200540a0270881784003708e241004065100545840289100e021188040a802054008a2004508a7a01f808127e00fe02069f00253d0003e84004508108c40a8140542800d1400124408070008a1008153f01034f80129e807e02049f803f8081a7c0094f4000fa1003114bd040eb020060c10200980018602f4004013000922082480412082090440884bf000dec007dc001ac008183010c184006a040350400412000418008240020a),
  (0x64a94a64a70c54a62424283808080808080ff, 0xfc8000391001c8200e402004120010480020c0020a),
  (0x64a94a64a70c55252424283808080808080ff, 0x4a880061800921008150040a801248020317e8000006180d602c2904001450188445a80400412000418008240020a),
  (0x64a94a64a70c56232424283808080808080ff, 0x416102012840884400547e0203f400050d04604140018628a6040030c06a8100145018845aa0089100c1420500b2080590200412000418008240020a),
  (0x64a94a64a70c94a52424283808080808080ff, 0x360200412000418008240020a),
  (0x64a94a64a70d14a32424283808080808080ff, 0x350200412000418008240020a),
  (0x64a94a8c670b15292424283808080808080ff, 0x300e000c31404446090430490342201a1040d080402b0101584006a0403510004120010480020c0020a),
  (0x64a94a8c970b15262424283808080808080ff, 0x40650040a8005140403802a05000618c08286040603e10368501f808104038004d080e0300ad020814c0c340818070a028860414000c3140444c008c080ca182408c0304c08280541818060815a0407018009a140032000c303c503056820300e0100e0005140601c280a2140504a0222600463020a0150c008070080ca1824081502808462501110018620019004642600463020a00e0300a860009a10201c020328609020540a000c30020983042204038004d080e0900701805681040a6061a040c038501443020a000618a0222600460406506084460902082480412088110808070009a101c1200e0300ad020814c0c340818070a02886041404065060844800a80018628088980118609022044204124040145fc001de10040032004a840030c0030c004d08100e0a02820030c004d0800618a022260046400321810500a81405418180608100e0101946041402a0501506060182056810300e0100e0005140601c004d0800c31000c8012a1280a2140504a0222600463020a0150c008070080ca1824081502808462501110018620019004642600463020a0150c00134204038040650c12040a814001866f08000a038c08280541818060815a0407018009a140032000c303c503056820300e0100e0005140601c280a2140504a0222600463020a0150c008070080ca1824081502808462501110018620019004642600463020a00e0300a860009a10201c020328609020540a000c33f8003bc200038060c108815a040670201b82404230180700a860800640119080e03007014009a1040a6061a04a028860414000c3140444c008c04038040650608446090208248041208811080ad020338100dc12021180c0380543040032008c84070180380a004d082053030d02501443020a0100e010194182112002a000618a02226004618240881108104901005101c110c12086092000412000418008240020a),
  (0x64a94a8ca70b14a62424283808080808080ff, 0x601820804a10221081108200a2fc040fe40073b000508143048177400006e040501c304821824800cc0406610004120010480020c0020a),
  (0x64a94a8ca70b15252424283808080808080ff, 0x50814300c104025081108100942044208028bf40027a900d090416a01006e040601c304821824800ac040560800412000418008240020a),
  (0x64a94a8cc70a94a62424283808080808080ff, 0x10098501411022102013040884100510f9047f20020030c5011177400006e040501c304821824800ca040651000412000418008240020a),
  (0x64a94a8cc70b15232424283808080808080ff, 0x280a0940444c008c60414000c3015028c08280804c040260c0304408840804c10221040145bc200ce004015c080c039140183048218248006a040350400083002090008240020a),
  (0x64b12634370d192c2424283808080808080ff, 0x5050200412000418008240020a),
  (0x64b12634570d192a2424283808080808080ff, 0x50602002090020900020c0020a),
  (0x64b12a2c370d192c2424283808080808080ff, 0x3030200083002090008240020a),
  (0x64b12a34370d18ac2424283808080808080ff, 0x340601484406222181810c0c10a0a045050400083002090008240020a),
  (0x64b12a34570c98ac2424283808080808080ff, 0x105805221012110020b004844010317d400400a280a422f6800332080a0e046001c0348201a480606043030800083002090008240020a),
  (0x64b12a34570d18aa2424283808080808080ff, 0x5221001450148440984401031008188020a8cb41065e0045882001244c981028381180070606043030800083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25575000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x64b12a34570d19292424283808080808080ff, 0x80b04301840030c100250205042008c8006410160800c30102824005810160a00190006180814110160860609000c80030c2002c02050440094058a10300e015060c0814008aa2ba0815d0418c048900266300a181a04068283828848013220490a0838c601430344000a28063420601c02a050140a8ae82065a0832f00080b05000c80028a201288606082008c1004600145100161000c808144040a080c09800618058a240032100944006180814120128880b043030408141100250140a8011540028a0250c3d6003ea800f700032a010128458c018c604849a01220491102421859058015120c458c0508a11401ac818112030304400580014508012800618202c1040a0b1803184098c60484443424d00910248881210c2c82c00a98c0500359030224100161000c80030c32704120c45142280028a20128860608102821004632a0400d050c081400491141c0860308006182004a040a08205042008c934101c4510e0a0910248181824508a0128600051488b01498120a0e052004c0049100514002884028440814132a010140a809422008aa3020510094410498202c8001451009440a81404a113020502093040590008aa0014531803184098c20686302400d640ca8109340200145100944c08140049144030b180a18c018c604801ac8195021268046040a3022400124400514202c144030841150c089018514580150042c4068280341402418815028c081460448440308042c4009220028a00a1800508914228181822002c0205044009428b81001860028840406865410180070606043030800412000418008240020a),
  (0x64b12a4c570d19262424283808080808080ff, 0x60c040784003c1001e010c0a0460510004120010480020c0020a),
  (0x64b12a4c670d18a62424283808080808080ff, 0x16110012440580c03121000c300b0880092202c06018888040c4020620082645c82154820307022800e444030c0a0460510004120010480020c0020a),
  (0x64b12a4c670d19252424283808080808080ff, 0x84540148a00d050a04300403800248981028a00a230282400320006181008c0030c040e0840904108a80291401a0a140861000c80030c000c3020704800b00403800248981028a00a2302820812088012830702052a14858422d00860504042310300e00a4500506288982444c0b180c0068280203400858995020c08140030c021188c0a08a042290b0145a010180b00680c02831444833180c004068010b132a0418102800922040380c1c08050c00030c01422040e08c0308006180804608120880129000c8080460018602070420482400580c1c0802298800b02004a040e0820704800b0001860148a002298d6805e704032a20000c3020482800640018600061810382302822002c0409041008ce7400738103bc000307020602c0181300a444080700049100a110024900124265410140070c0a046051000083002090008240020a),
  (0x64b1322c370d192a2424283808080808080ff, 0x3030200083002090008240020a),
  (0x64b13234370c98ac2424283808080808080ff, 0xc8300641802910800a280a4220602a004160020b006142024220041600908802062e5a00141c08c0039410180348201a480606043030400083002090008240020a),
  (0x64b13234370d18aa2424283808080808080ff, 0x6601873008398020507023000e018888606043030400083002090008240020a),
  (0x64b13234370d19292424283808080808080ff, 0x40058004550100e1002c20541802d443980814005804038010988162880b11405c8233500a0c188c0622e600473020398021cc008e6040730102801a14005802131010988022a9c9410e60082002c15d04006a2206314243409218440a0540540a2ba0800d4440c6284861102815015028ae820035110318a1218440a0540540a26e01127209ed001f70003350439a80005622d700230188b98010094220030c500340022a8800b0e60080045518007004068084512820739810009422e600420128b6410bb2085660303300a0162848a8a0b894073010016a04880e004038004552005840ac2298b8002c510150280b1420601c01098a0058401154660303300a1151417128098b802ba0836410bb2085d9042804550100e1002c205418484472e2501cc04004e8802d409101c008070008aa400b0815845317008016102a0c0100e12111cb89404c5c015d04093904e600873020398010c003860151101a0b98011cc0400213102c50816a05cc080203417c02455d041c94109888a73004100161cc010056110300e180071002c20541800455080d04011544005822a283981000b1425741004838a4c10805622e60080250c0162888a0c46031173010100945cc00804a117c820798011cc080e6020101a0a801a00807040058004550022a8800b0e604002c5095d04006828021313350439a8000562203406101a0a4018800618900260c0c2080d042008c0028a10026000a28800b0080c204060a652080b142a006802a0c0128440a8140319149a01015a41c80909006201098b98021002c24044a002ca2801a00b1420589102d409011280a8140319172024398020800b0a006802c5080165009d1005c8272024398020800b047c10ec82176410ab780159c80d003401628400b2804e8872024398020800b004a1102a05193822f0c10e6020400b0b6410a00b28054182002c398021cd0020540a5001610016000b2802131730100162880b904d50423350400ac45ae0040540a02508a82505b20850069802a0c3980200d242e404873020016285412c0021317300420058404068185900101a120a44930c2e60206c82179808009d10a0068400b080165140058058a17302001ac05cc0100541800858927209b2085e602002c50b981000d6024869073004015060f14110069802a0c0100e0800b0e6008530302980900426202034730100042c4ae8200540a530120084c5cc040058a202e413981000632202b116b80101502809422994826c821401650800b08016102a0c3980200d2420203402508815029b2085e404802c50801a6000b28400587300401506140058a092173020298091cc040786100101a0128440a814498617c420682c11b2085d9042ade006801a00b1420059402744390121cc0104005802508815028c9c117860873010200585b2085d9042ade006801a00b14200594027440172080bd00e4048730041001600bc2064e08bc304398081002c205e086c8214016500a830400587300439a0040a814e602002c51017209aa08466a0801588b5c0080a81404a11504a0b6410bcc040d9042f3010013a21400d080161002ca2800b00b142e604003580b980200a830d904283580a4d009002c21859073004015060f1411010b1730100042c4ae8200540a730100162880b904e6040018c880ac45ae0040540a02508b6410bcc040d9042f3010013a21400d080161002ca2800b00b14205a817302001ac05cc0100541800858b98080021625741002a05006a4532904d9042802ca100161002c2054187300401ac05cc080058a10101a0128440a814d9042f2024001a6000b28400587300401506140058a0921530123981000b142e60203c3080080d0094220540a24c30be21034160849a816c8214022a808070801610034c015061cc01006b0141831015029b208501c8a730100162880b904e60403350439a80005622d700202a05012845b2085d9042810988080d1400588016173010016285cc080e600802a0c015029b208501c8a0034c0084c54005880161730100162880b904e60403350439a80005622d700202a05012845b2085d9042f30100162840b502e6040730040150600a814d904280e453980800b14405c827302019a821cd40002b116b8010150280942249a8124245101129200c40028a001860120c4040680403800145012844800b0e4048327045e38032004ca602426d00800c30800b0e6008010988080d001154400580018610094400514901a4720241001600061844a413270441a4909a0a2900265049200165002162048312002c000c30040680028a02508912185cc040058a16c821593822f1c01a602426d00912905cc08005a810018624c18000d30005940101a100944094220028a00186101129400d0005940201c10016002162e602003588013a20880d004831004552801a004262e60082002c000c30804a2010b10014500165000618020340201c100161cc010021310014524018800d30005940250c0080d0804a20028a00186101129b30059002600858a8218409d2005a900018610094400b284044a0014501ac41cc01004a187b40075410941602d740033408a4c108ae820005942002c3901200061844a413300c3980200d6021b48222a21001650800b0021312022539802140058a0921530123980800b142005942002c3901200061844a41010989141888a884e604003580a4c108cc03004038730043ea00371600574106c821401650040684025100186001a6000b280203420128800c308089449c8250016100944800b00059420225000c300ad2002131730100162880b904d50426aa0119a821cd40002b116b801012844804a204a18025088022a8012580030c2022524018890d04005942002c3901200061844a413300c3980200d6021b48222a21001650800b0021312022539802140058a0921530123980800b142005942002c3901200061844a41010989141888a884e604003580a4c108cc03004038730043ea00371600574106c82155d041b30054044a1c18436410a00b280203420128800c3000d30005940101a100944006184044a6c8215011287061049c8250016100944800b00059420225000c300ad2002131730100162880b904d50426aa0119a821cd40002b116b801012844804a204a18025088022a8012580030c2022524018890c14d9042825088080d0800b0e4048730101101a00d2484da0122520b981000b5020030c002ca10094526084a0b0149a010128440051400594001860080d00807040058730040084c4090620028a48031001a6000b280203420128812844005140030c2022510094400514010b10101a000c30880d04044a73020016285cc040900620349081a445cc010054186c8215009440216204a112002c0080d12004c0692426d00912905cc08005a8100186001650006180203420128a4c1094160293402480310128440051400698002ca0080d0804a204a1100145000c3080894402510101a000c30011540028a00858b98081200c40692103488b980200a830574100034c015060040680030c20225001650804a29304249811282c052680404a1124341001a600a830020340018610112800b28402514982124c089416029340202508921828cc030054187300401ac040a81420341500340042c400b28040385058439012004262e600850580800a28c06220213150034100161cc01080161017c2141038804a2e602036700400c309bc004545076420412845d9401ee800fe020798101cc008f9040a0835121828c06227044803580921a412280c056905050600d0180216204831480312801a00a8140030c505060120c40a0540030c2012880d64030b20031a1015888172400b520058a202a050162852680893402400b09c112090d2018590480132800b0006184025101098b98011c8090e60082002c24c1094c048a002c400b0b980800b14405c8202a0501ac100426280161500340162880b9040540a03582390120808944005833504198141cc04005c82500342800b00b144440700201c0084c4ae820f70006aa0101a8300d6080540a3350080d018c06226031128207282c11200c40030c28207398101cc0084025173010017209400d0a002c02c511101c008070021312ba083dc001aa80406a0c03582282c1005622d700230188a40188006184025173002015028094220028a01a0a06061006322e600402b41015029c8090e60080c0c2000c30400984005800145080d042008c2004c0406102030400922283813300c0042c40a83004038730040a0e04042620028a00a180050892004c0049100a110028a001442e6010180070606043030400412000418008240020a),
  (0x64b13234570c98aa2424283808080808080ff, 0x3000e001450148440d84006c10036010a0c0450608181810c0c200d2080692000083002090008240020a),
  (0x64b1324c370d19262424283808080808080ff, 0x30502004120010480020c0020a),
  (0x64b1324c670c98a62424283808080808080ff, 0x160300c2840104c024220041300908802062552080c1c08a00391100c303011818400d20806920004120010480020c0020a),
  (0x64b1324c670d19232424283808080808080ff, 0x3904004120010480020c0020a),
  (0x64b13254370d18a62424283808080808080ff, 0x268802062010310041319c8400730204c0e4448300b01800922889822c241161a000030c031115b402398041cc0083000e02908860a043050400083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25320000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x64b13254370d19252424283808080808080ff, 0x888a2730201411080807008451101a0860a20406821004a101a082030410184888a2730201411080807008451101a0860a20406821004a101a08203041018489c8230188961208c06225040a301888100e0108a2080c1101a0820304200940561150486121845414506001c730100108c40680ca002c33a080100e0108a280944101a082030440682080c1080253d40214121889c825348201ac04aa8040302601a0301ac040a054035113018881ac04aa8048b8823018881ac04aa8048b82230188961208c06225040a0201c020308101824005801c51020308101824005804061020304800b003d8001e410602280061888982444c1060a20071420283101a0a0080d00030c0291173004222605e8810ea041fd020575201cc080038a1014188080d00061802911444c100e285cc0105544001a0a120a44804a2660182c3401c1031cc0400403873004202511010c2a090c0300e00a0c511144660302c3401101c008462600542012880d050021628006473004161a00880e0042313002a00a0c406828010b140430a0019101288a090c201288100e000618603117c820460a2010182080c110026180c440030c554082820500124450702e60202aa010a0e04084620018600a180050892005ce600850016222604012480049100a11002485cc0205541018007060a0430504002090020900020c0020a),
  (0x64b13254570c98a62424283808080808080ff, 0x602a0320501488406142008260121100209804844010312b208060e046001c283011418200d2080692000083002090008240020a),
  (0x64b13254570d19232424283808080808080ff, 0xe410a0c0450608004120010480020c0020a),
  (0x64b13254670c98a52424283808080808080ff, 0x40b08a0884203411c0210401281008c504c103950159101416026001c404a22001901008c102c11c0060e002911302a002c3c2201001611120c05b012b0140028b003b02008a6029140148840051405211030151590202058450442101a08e010820094080462826081ca80ac880a0b013000e202511000c808046081608e00307001488981500161e1100800b08890602d809580a00145801d81004530148a00c8300028a029088180a806902030a100c88840b08a0884203411c0210401281008c504c103950159101416026001c404a22001901008c102c11c0060e002911302a002c3c2201001611120c05b012b0140028b003b02008a600c888148a00c8300028a029088180a80690200924004908090882058450442101a08e010820094080462826081ca80ac880a0b013000e202511000c808046081608e00307001488981500161e1100800b08890602d809580a00145801d81004530064440a450064180201c000a280a4220602a01a4080908801248010312b20800d20806920004120010480020c0020a),
  (0x64b13254670d18a32424283808080808080ff, 0x14540028a20128880d04700183800608160800c300a4425041800515000a280a4220601c43c907980200484c039810300e016a040bc40052282820c0028a80051405211022150090980624205211029108180b000618052212820c040b04800b000a2a001450148440c038e60080121300e6040c03805a8102f100148a0a0830102c12002c0028a800514052110221500909806242402513000e0148600a422504180034c000c304068240058001453980200484c039810300e016a040bc40a002c3000e0148a0a08300030c040e0900160014540028a029088110a80484c03121444c1220099cc020380060402300249806248001860300e2081511004c08454029108090980124c0312440032000c300030c081c108160900160700843800a1c0031980600a4505041800515000a280c81ce600402908b980200622201c900045100e6040b5020602c001450148440885400186018888090980114401031282050072080390200083002090008240020a),
  (0x64b14634370d162a2424283808080808080ff, 0xa081c92414510888c0650230c407c086380431c1018e008006983010c180844005141184a48c21006038a081c92414510888c0650230c407c0863804001a60c0430602110014504612923084c704000551180920c04820028a28207180845af0000301c038888c0651200c4c70100380c0060380e02804c1830120800a28c04225040e638020080d0501221808610028820304400a2080c1080231410392480c1820e0c0c2000c300406804c1851098220684005140132103e0431c0200e01807028010988060380e0600082a638100e16000981428482142408606043030400083002090008240020a),
  (0x64b14634570c962a2424283808080808080ff, 0x14088860308400a208141100288205042008cc7820036040a04443018420051040a088014410282100460081635e0000d84006c10036010606043030800083002090008240020a),
  (0x64b1464c670c96262424283808080808080ff, 0x283050140700c830020b148890901129002c20132100c0700268400514913047d0204813040104c0049101603001a600051400186002488026840301c91121202252005840580c06418004130090880486005c18016c8244504a84500180e044310a14500c830285c0040e0820708880d005c18016c8244504a8450088621428a01906050b80081c1040e11101a1222420180e004d08090892224208862142c8004c840301c80161004d0802688880d04044a012110082c400922040383818208838450a2808862040e09101a00134205c18488a09508a0110c4285140320c020704880d091121142431c1808e0504204c200c073e4012e060834061012111418288089406418012180d0184026420180e400b080268408070009a1444302041a18a0304044a040e080a6440c830aa811444c0a441840c830088621428a2041a0880d04044a040e08a161122242340610121101e0c00f8200180e0c1c092103800922001867e020666410aa4180028a489823e81020486002422016030040b0e04200030c04023020118400a288806381201c0820e0402004120010480020c0020a),
  (0x64b1464c670d15262424283808080808080ff, 0x104c020340024880b019442420540a01098a00584307048ac04001450108c5110c002c060160a0080d002054fc040e300a1c08400061808046040230801440f84088806381201c0820e0402004120010480020c0020a),
  (0x64b14654370d16262424283808080808080ff, 0x141028c0422182810c1410a12085090200083002090008240020a),
  (0x64b14654570c96262424283808080808080ff, 0x28205180860c04220028a0201c0801440061808141040a084012911308001860c1072204851120c30682383040140700c830009a2282050100e0041621828634180a24c10e0d000030c009908060380051460211004d08a044533208978200160325e0800580c0242201218040b080051460211282050a0444080702005100186020504400a200186040a08401292f040024300041335e000ac82000083002090008240020a),
  (0x64b14654570d15262424283808080808080ff, 0x2a8050108c40255060211001450100e00205407c2055082001244aa81000083002090008240020a),
  (0x64b14654670c56262424283808080808080ff, 0x4d10188840406202031004130006194422299804001451988411100c00083002090008240020a),
  (0x64b14654670c96252424283808080808080ff, 0x40982102c1081610012440c8301004a100288801441008c7a480fd0207e9003f6001df0002b208006c040360800083002090008240020a),
  (0x64b14654670d14a62424283808080808080ff, 0xa088400491282051808440061801221004132881844a0c20601c73810060039110c0012210201c22a051f20811004a100288801441008cf7000f38081948211100c004120010480020c0020a),
  (0x64b14654670d15252424283808080808080ff, 0x30120800a28c04225044204023080144400a21004a51482001244aa81000083002090008240020a),
  (0x64b14654670d16232424283808080808080ff, 0x204c1000c30080d0009225040a3010c180844005145040a30120840b08009220403800145180844a0884c7004000c30040b0e0d000102c004510022842009420051100288201198e04000083002090008240020a),
  (0x64b14664370c96262424283808080808080ff, 0x15428388921404310026840301c01328400b0804c8400b2804231488120108c40301c8016101058804c85220480403801218009089332088898477020460e04a081c550186a8200006180c5220030c7d02075401000d30064183010c18084400514889212800e20218808462009a100c07004c8402650006980320c180860006184044a400b08108c40301c8016101058804c84048600242202118806039002c2020b1009908090c00104c9990400145222611dc081d50406a8023a8107f408100594000c304013050920080c208026020308400a202c06488060a12085090200083002090008240020a),
  (0x64b14664370d15262424283808080808080ff, 0x6902235810090914d60206b00201f0200061880161002ca000618025420180e44430940071010c402c1400815002098084620069802a0c180860c04220028a30120800a28c04224044a6b020358011ac040d601003e040060391124280161404310150600205400826010988016500582800186080260a1240101841004c040610801440f84002c0602a050a12085090200083002090008240020a),
  (0x64b14664570c95262424283808080808080ff, 0x11846444c0a021180301cf9040bc0220a0444c0430602110c08608014420098081443c1201e0c00306021830403a1001d0400e80400412000418008240020a),
  (0x64b14664670c94a62424283808080808080ff, 0x50a2801a0e20225019061158201086a0c1c1060b09101c288984444c0980c51200d0220e1488308207043001c5001c0290c1808440061801221004130090888089488824102610813040c83060241004130090c0441c2012210201c3dc0024098202c06129208140c5a8018aa1812420718090404860081c16a024350031543024840e301088a06448089400594000c30082c42068260241012180c0c443001c0641800186004885220c25040e2022502070511308889816a006350051ea0806661024207194840c04220030c11070a2268005b048a8302800e101129110c0009a1001862220900c830081c1010588207080061800186140c89011280416204038242071809040486001221004133dc0020580c00491100288801441008c0028a7a9001948211100c002090020900020c0020a),
  (0x64b14664670c95252424283808080808080ff, 0x82c4005143031140430a2018880894602482800e161019320c02858101058801244005143031120225180920a00381800e4c830040d04a081c2858121a21060038a0038103483012081d0200061802d90444c0a42c048089460248301208c0c45010c29002c0c0070a16400416207408002488100e005a284044a30124088384a081c088e1142c0860e083001c5001c0105881d02141062940343808a3400d005a2888981485808c0c45010c29002c0c0070a164080894602480105881d020009220403830120800c3006d040028a0168a101128c0490220e12c20302238450a28285810c1c1060038a0038020b103a04000c31410620768012130a500d0e0228d00340018600b6411130290b0140430a400b03001c28590202251809200416207408002488100e0c04820028a021188a16081038400186008150040a80124800491004908201181008c2005103a1001d0400e80400083002090008240020a),
  (0x64b14664670c96232424283808080808080ff, 0x5904002090020900020c0020a),
  (0x64b14664670d15232424283808080808080ff, 0x1b6008d600430108806a040350400083002090008240020a),
  (0x64b14664a70c93252424283808080808080ff, 0x204c10024898090400514602112420500d018031440092100813009088c04820028a30108921028c04820028a301089210280314401026012110090c000618009210201c080144400a20804a272080066040330800412000418008240020a),
  (0x64b14664a70d13232424283808080808080ff, 0x6024100145180844908140049110260801244908146021830108800a28080700198400450881304009224840a3010c180844005140403800450804098400a220051040250066040330400083002090008240020a),
  (0x64b14a2c370d162a2424283808080808080ff, 0x50904002090020900020c0020a),
  (0x64b14a34370d16292424283808080808080ff, 0x50904002090020900020c0020a),
  (0x64b14a34570c96292424283808080808080ff, 0x332082264111360001b0100d840606043030800412000418008240020a),
  (0x64b14a34570d15292424283808080808080ff, 0x2508806288020540483102508815028031440102a44030a4412914228304060c0610401184088440058080230205104088408141001860080d00205400a28005108120c409422018a20c0c100d0380d242fa040fd0806204840314401a820101a01284400618e702082418806a08020540102a00514002884a081c606822242881ac040942201a8222524080344800b00340e67420000c3060b041818210228040119cf00120442040a0817821116026540802a050c101800922fb000f9a003dc000ca82001a8100d440606043030800083002090008240020a),
  (0x64b14a4c370d16262424283808080808080ff, 0x5090400412000418008240020a),
  (0x64b14a4c570c96262424283808080808080ff, 0x3060200412000418008240020a),
  (0x64b14a4c570d15262424283808080808080ff, 0x3060200083002090008240020a),
  (0x64b14a4c670c96252424283808080808080ff, 0xcc8209190448d80006c040360800412000418008240020a),
  (0x64b14a4c670d14a62424283808080808080ff, 0x2a904000a29226022ac02554022ab0011100c00083002090008240020a),
  (0x64b14a4c670d15252424283808080808080ff, 0x2002c000a281008c10248102283e4102006180092100954180128a00a2284060806502070800618080460014510016020490204507c8204080d00030c009210081500124401242012a83002514014420194081c20101a000a28401a204038000c30024840205428406102283e4102006181024140032222418e04147060238141208150050626b402758020108c4880e0012a140032000618025440030c00490a22419040e00283135a011101c00030c00921008153d41020051410241102280201180a814fb000f3a003bc000ca82000412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26175000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x64b14a4c670d16232424283808080808080ff, 0x203408120840904408a00804608120840904408a0080463c8c0440904204822045004023040904204822045004023244c20e011410241081208811401008c10241081208811401008c7918088120840904408a00804608120840904408a008046489841c0228dc82010241081208811401008c10241081208811401008c7918088120840904408a00804608120840904408a008046489841c0228204821024110228020118204821024110228020118f230110241081208811401008c10241081208811401008c91308380451b904069904cb104c898422009804068042316380222e412e0d0000c31242072a8090c0814913084401314084404068042316380222e412040681818c37208140860204821024110228020118204821024110228020118204821024110228020118f230110241081208811401008c7008a08120840904408a0080462810c1b9040204821024110228020118204821024110228020118dc82034c8215641154c21b6201d990080dc4000c309081c0203402708806e1009d02aa03015211141a20c081450218281088403298e0800340e48982222485100c48016114203000c301008c204420402304092040884102411564131c020084620700c01098800619cc82019b804ccc0006e04401a2020342810c1c0308c0814700c11a540813a2000d30604182810c060a30c0d20200d1002ca009098b0d109112155201060e05100c49130163820001a60037020340e400b0b1c02004262001860034c181060a043002d84444c200b641040e0200d1002ca001a60037020340e400b0b1c02004262c7004000c301c09000d30604182810c00b6111130802d904103808034400b280069800dc0804c840681c80161638040084c58e0080018600992000c301008c20442102210409045080c004911022108110820482006983020c1408605080c0049103818000a2808070d9104fa42074c41122608183841a4308100e000b280442a03188a22611113028106815218006839100c400a2a10068818c440e6020442a444c22a80c1020d001b84440310108c40341c200d1002ca10016001454400580318881cc040885400594444c22226058e0808106803188a2261111282889c04083431c100084620442a002ca080344401a2400582810c0100e009c500442a0201c001651a6208913041a430806e11540c02a43000d072041a1100c400a2a100689001600c6220730102215222611540608806202118806839020d0200d10201c001650401a28706010068b54501aa600d710002215121e103370004038332484100e000b280442a03188a22611113028106815218006839100c400a2a10068818c440e6020442a444c22a80c1020d001b84440310108c40341c200d1002ca1001600c6220442a002ca0108c4a042200a2a3020c1810285530206311022150016500846250211005151810600c62288984638202041a0084620442a002ca1408440c6220442a002ca0108c4a042200a2a2002c0aa6049081c2a98124207181028e0182aa060100688a90c03050c1086a03188b181411201c9998002714006e04800b0700c1280289210391128201b8465a02354501aa600d710002215121e10cd90188941550302a9081020d08806202215001650c0830400580201c32c4139620904038002ca00b61008854063113b020dd82069081ccb104e58824100e000b2802d8402215018c44ec08376081b8241222505540c0aa420408342201880885440058040e0801650080704840e38241181028e0182aa06000d070028a80c6220442a444c22041a00370882070440310068380846200594380609408449081c50218444c2006839020d08806202118880344080700059402215018c44401a287060031888110a800b2888984444c0b1c101020d0700c128108921038a04308898400d072041a1100c404231100688100e000b280442a031888803450e0c006311022150016511130888981638202041a0e01827048228348080345aa280d53006b8800110a890f08664908cdc0018c45100c4aa060552100110a800b28aa06000d070028a80c6220442a444c22041a00370882070440310068380846200594380609408449081c04038100688421a83050c06311630282240393330004e2800dc0900160e0182500512420722250403708cb4046a8a0354c01ae2000442a243c219b20311282aa060552102041a1100c40442a002ca181060800b00403855030006838014540631102215222611020d001b84410382201880341c04231002ca1f0122c083006311444c231c101020d00442a002ca2a81800341c00a2a031888110a9113088106800dc22081c1100c401a0e02118801650800b0fc040954c0921039540c001a0e00515018c44088548898440834006e11040e08806200d070108c400b286041803188a226118e0808106802215001651540c001a0e00515018c44088548898440834006e11040e08806200d070108c400b284005803188a226118e0808106802215001651540c001a0e00515018c44088548898440834006e11040e08806200d070108c400b28400583d2407f01025530270482444a0aa81815484081068440310110a8800b0081c1002ca0100e09081c70482302051c0305540c001a0e00515018c44088548898440834006e11040e08806200d070108c400b28fc040b80609408449081c50218100688028a8401a20403855030018c44307083486100dc2354501aa600d710002215121e10dd8016e41035048de2206e012260418302050aa6045486001a0e0318881cc05100c4aa060552100138a00885488984550182041a00370882070440310108c40341c00594380489810600c62288984638202041a00885400594281088a90c00341c0631103980a20189540c0aa420027140110a911308aa03040834006e11040e0880620211880683800b28700912002c0aa6049081c2a98124207181028e05022a98124207181028e0182200d115218060a18210d406311630282240393330004e2800dc0900160e018270281280289210391128201b8465a02354501aa600d710002215121e10080700059402215018c451130888981408340a90c00341c88062005150803440c6220730102215222611540608106800dc22201880846201a0e10068801650800b00631102215001650084625021100515181060c08142a981031888110a800b2804231281088028a8c083006311444c231c101020d00423102215001650a04220631102215001650084625021100515100160553024840e154c0921038c0814700c155030080344548601828608435018c458c0a08900e4ccc00138a00370240058380609401449081c8894100dc232d011aa280d53006b8800110a890f087068003188a20189540c0aa42002215001651540c001a0e00515018c44088548898440834006e11040e08806200d070108c400b28700c128108921038080700403830348080344210d41828603188b181411201c9998002714006e04800b0700c1381409401449081c8894100dc232d011aa280d53006b8800110a890f0806311440312a8181548400442a002ca2a81800341c00a2a031888110a9113088106800dc22081c1100c401a0e02118801650e018250211242070100e0401a21086a0c143018c458c0a08900e4ccc00138a00370240058380609401449081c8894100dc232d011aa280d53006b8800110a890f0870680444a0aa81815484081068440310110a800b28604182002c0100e1540c001a0e00515018c44088548898440834006e11040e08806200d070108c400b287c048b020c018c4511308c7040408340110a800b28aa06000d070028a80c6220442a444c22041a003708820704403100683808462005942002c3f0102553024840e55030006838014540631102215222611020d001b84410382201880341c04231002ca1810600c62288984638202041a0088540059455030006838014540631102215222611020d001b84410382201880341c04231002ca1001600c62288984638202041a0088540059455030006838014540631102215222611020d001b84410382201880341c04231002ca100160f4901fc040954c09c120911282aa060552102041a1100c40442a2002c02070400b2804038242071c1208c0814700c155030006838014540631102215222611020d001b84410382201880341c04231002ca3f0102e018250211242071408600807060690031888110a800b2888984444c0b1c101020d006311444c22225051138081068638200110a800b28200d1005150100e1540c006311022152226100341c88062410382041a008462200d10201c001650a0d20200d16a8a0354c01ae2000442a243c20421a8e0502500512420701cc05448600442a002ca0068383070218384410382041a0014544005810068981a40337006ec00b72080d2a040590c06311444c22225058e0806069002215200585020d088984638200110a9002c28106800dc20068380c62288062550302005855484018384022151c1240c0814502111a4308421a8a00a24840e140c88901a95482001b8100dc22041a1100c48016102215018c440145400a2a303481001600c62288984444a0a2270008854801614083431c100c0d20200d1156410016500426204038014c88012440e0501086a080650501c4410e20906a12035018c440e050040384cc902666012260888861550302a80c1100c419b8000dc0806e11540a001b8100dc2181a40088540059410068a081c18e080183810c1c20a8189540841086a027440821c55406001b8438140840328080700059428108921039552027858012035244c1122602aa06044031121e100885406311084350901a8a00a24840e00dc0806e10800b0200d1488b02a904030702183844403120058408854063111564100a6440c62270488444c0a041a003708889412810898102850322aa060152112a9080088548016144031060e0410382063112834422261008854801614083431c1000370834861380609408449081c006983034800165004262006983020c14086005b0888984016c82081c0401a2005940034c006e040681c80161638040084c40e0500049112035244c80a00a26004a140c8806e1002642183812002c2041a0103828900e55208220189002c20442a031888ab208053220631138244222605548200442a400b0a041a18e08001b841a430940844c0814281910c1c08207040c62250688444c20110a9002c28106863820006e10690c2700c12810892103800d30006983020c1408600e05060690002ca001244084620028a444c2181a400341cc5050638200110a9002c28106800dc2100160a043040058140c89210392260818384302051c024408854704901a43092107050322604182810c0028a890d28033144403131c0413328060690100688ab208053222406a48990140144c00942819100dc2100161020d0081c14480700cc500e640013212434a2a9041100c480161031888110a85590402991031889c122111302c7010552080110a9002c28106863820006e10690c250211302050a064430702081c103188941a2111308c701002215200585020d0c704000dc20d2184e01825021124207001a60c0d200028a0034c181060a04300028a038140016500092207030142030100e004262801610211881c0c0c081400a2a0c1c0a240398c0a001b81638202a8180559040059462828006e04c0d2080161408340028a800b280703000d0701382805322400580201c080344009220702814203000a28408a0204420018604090408070aa060152112a90803370001b81002ca006a19aa2808900e280289210380370201a86408342a8140307021838455030018c44c0d200059401098800c300426281068400b081c0c0c081400a2a0270500a644800b004038100688a1018009220702800145040904408a00804663802000618020580102c004510022858e04000412000418008240020a),
  (0x64b14a54370d16252424283808080808080ff, 0x5090401b0100d82060a043050400412000418008240020a),
  (0x64b14a54570c96252424283808080808080ff, 0x11120800412000418008240020a),
  (0x64b14a54570d14a62424283808080808080ff, 0x910a00190401a2800640024880061820584c60300101a000a28024420082638204000c31040e088061444830c1a08104982819101603080344e0810004912002c000c30024424005800186200190009220a0710160333c081100c288906630181101c0024420082620128800a280030c1004a080250012441028808141382201c1040e080400412000418008240020a),
  (0x64b14a54570d15252424283808080808080ff, 0x11120800412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25770000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x64b14a54570d16232424283808080808080ff, 0x28344000619000c89102600493120c45142228930151212060e205032204a91444c0a201858e010c70401a211018c44e0580024260816080165000922020344003200d0391422218388140c8a22605126108930144030a441880092204231002ca00124408462c7004000c301c0912204c0092624188860e2050322888c1449842201854484804a916380800cc458e08034422031889c0b000484c102c1002ca00124404068800644881300cc440e620a202602548b1c0418e0803406238160040b05000c880064002ca0012440846200594002488108c58e008001860381201c0603358001b8100dc41c0b00a0d10700c103818001a60804a27040800186020504804a207024000c3020504200940028a6588232c41000618c7004000c30040b001144c7020382201c1040e080400412000418008240020a),
  (0x64b14a54670d14a52424283808080808080ff, 0x360200412000418008240020a),
  (0x64b14a54970d13252424283808080808080ff, 0x120144401a2482110c061006288401a2004910201c244039012820291424028860a08084620601c0148a00d0c008070034220024880d01805062480510c1410108c40c0380291401a180100e0009220340601418806608031440030c48807222c0401242480510c1410108c40c0380291401a1820019000618040380024880d018050620198200490804098b8c10780c038204120144305041004a080250012441049008241382201c1040e0804182810c1440066040330800412000418008240020a),
  (0x64b14a64370c96252424283808080808080ff, 0x14241006c040360800412000418008240020a),
  (0x64b14a64370d14a62424283808080808080ff, 0x5090400412000418008240020a),
  (0x64b14a64370d15252424283808080808080ff, 0x5090400412000418008240020a),
  (0x64b14a64370d16232424283808080808080ff, 0x5090400412000418008240020a),
  (0x64b14a64570d15232424283808080808080ff, 0x3dc000ca82001a8100d41060c043060800412000418008240020a),
  (0x64b14a64670d14a32424283808080808080ff, 0x350200412000418008240020a),
  (0x64b14a64970d13232424283808080808080ff, 0xd0c106040a343008108c408854810462802a120844005140403801098a8c018c8860d60206b008121a040186203430002488100e1002c28016140831200584a003848211100689810612201cd6010014c881d0a00885403414002ca0c1038068280059424028981028401a2040382e3046dd00000922a291130205308c4511702d601003188af400a0c622d600840823358040ac060a3420143408a122809d0248681021188110a8a00a804038010988030c4068600049101a0a12084400514034067e0207f800208070820703020508034408070d601048807130885ac040d60046b0200110a807b00d6008404e0a005856e800004913820600b445ac020809c15120a1a0a20c0814680c101ec0121a20880e0042310201c0016500885406311400b0b58021ac0800631102a07000a295f001d601051a0228c180a0038029916b004206700d01820442a4083100165000d30004910201c20658090422604182402892014406828034060c182060511722810442a400b0a041880682803406002ca001a600092202131400b0801a6000514040385b8807f8003ac080074182410898106040884204500412088114040884fc040a6030b581016e008a340456c10418c4409c220442a031888108c40885400c3138206358020d05106040a3406082032807b000442a03188921a218c060d604002118818c44084620540e5ba0000b444080700059403188b58101ac008d60200274800a6440885480161002ca0012440426288b816b008018c455b0050028a57c007180c008070d6010408312065800c628a30605b802358081ac008ad840d7c00520844900a24805101a0a100160009220540e6b01035801009d04d604001a0a12014400514204501022100d018306080824108026006610080700700e6b0020108c4904220028a11e413580200092203406010988040980204c008a200450ade003ee000183010c1840066040330400412000418008240020a),
  (0x64b14a64a70d12a32424283808080808080ff, 0x330200412000418008240020a),
  (0x64b15234370d15292424283808080808080ff, 0x4cc410261280bc1001a8202508a22e056480830414182030150600a814005940c043040118009224005808023001244800b0080c204060a44039cc020181810c0c1006a040351000412000418008240020a),
  (0x64b1524c370d15262424283808080808080ff, 0x3050200083002090008240020a),
  (0x64b1524c670d15232424283808080808080ff, 0x6031173002141a20880e011862014ca288181cc01018381202250a105000b28020340c146007a400bd0002131440310108c400d30b4301400b0800619002c2100ca552020a10180a814004914cc41224038c0628303110c1c0860a31100c40423173002398081440c000186510123980215400c021312810c006a2001142e6004552021101a00b90405a3000618806a20800b02015144461222611440c0a2024550030084c5113040049102a050108c4011420102a00186040904204820804673008006a0403504004120010480020c0020a),
  (0x64b15254370d15252424283808080808080ff, 0x51482222604009225540873008060a043050400083002090008240020a),
  (0x64b15254370d16232424283808080808080ff, 0x73800060a043050400083002090008240020a),
  (0x70952634570d192c2424283808080808080ff, 0x14180980a04c0510004120010480020c0020a),
  (0x70992634370d192c2424283808080808080ff, 0x50502004120010480020c0020a),
  (0x70992634570d192a2424283808080808080ff, 0xd0600004120010480020c0020a),
  (0x70992a34370d18ac2424283808080808080ff, 0x340601484406222181810c0c10a0a045050400083002090008240020a),
  (0x70992a34570c98ac2424283808080808080ff, 0x38005120c04906080348201a480606043030800083002090008240020a),
  (0x70992a34570d18aa2424283808080808080ff, 0xe0014181810c0c2120c049060800083002090008240020a),
  (0x70992a34570d19292424283808080808080ff, 0xe0014181810c0c2120c049060800412000418008240020a),
  (0x70a32a34570d162a2424283808080808080ff, 0x80b04301840030c100251001441028240051040a0840118507020711165010860609940220030c65080a930205070204c180260501c090009220501c0380c0020a90e0603180a1800706060430308002090020900020c0020a),
  (0x70a33234370d162a2424283808080808080ff, 0xe611060018a9c020078140700c010988080d000618b7800341c0802a8800514603110041529c0800301ca70102c2c00c00380981448482242408606043030400083002090008240020a),
  (0x70a33234570c962a2424283808080808080ff, 0x3000e0361001b0400d804181810c0c20a0c045060800083002090008240020a),
  (0x70a3324c668c962a2424283808080808080ff, 0x5080e3000c490b0406582016051216040f060312281c0830e06080a0380180e0320a0082c40154200aa8000c32390098482205038032030104c40030c00aa100c0700124402642502112c1c08020a8020580243047c1023f0015f0008e410140070c0c0460610004120010480020c0020a),
  (0x70a3324c670c96262424283808080808080ff, 0x100ca0014512064515820d40410280e1408446060840051081209001440051410241040230a60191580418381140070c0c0460610004120010480020c0020a),
  (0x70a3324c670d15262424283808080808080ff, 0xa782002a0512160400922a7c0057c000a60180f84018381140070c0c0460610004120010480020c0020a),
  (0x70a33254668c562a2424283808080808080ff, 0x3090802a84010540082a01018a310511880c02e8156c022f60000030c0611152806000c3090b0200491486050e60218402200083002090008240020a),
  (0x70a33254668c96292424283808080808080ff, 0x103840018630188806c10406823804204023100144800a21004a47208006c040361000412000418008240020a),
  (0x70a33254670d14a62424283808080808080ff, 0x40e1000618c062294418610a0880d04006188ac040160322b1000c038f5040fa9007dc00315820f9040f38080e0108200944005120028820119eb001004120010480020c0020a),
  (0x70a33254670d16232424283808080808080ff, 0x207080092202034000c3180c4400514102c220261001650006182034100515001244080700028a3018880061802058a7010004510e01082009440051200288201194e04000083002090008240020a),
  (0x70a52634570d162a2424283808080808080ff, 0x5060200412000418008240020a),
  (0x70a52a34570d16292424283808080808080ff, 0x102828705004d24208150405900028a012d08132840e0300701400cd1391080507020049130205141609080b018182040a090114040094bb80083c90012860014423102a040a0813285a480407a080381401c03114222e4048282033910800f240202c10412601328406628070180380a006688a080ce44204202c01e480094303102a400380a0e04009226040a282c1060608102824045010025006c100144202034692083910406001c01b0100d840606043030800083002090008240020a),
  (0x70a5322c370d162a2424283808080808080ff, 0xc0c08c0c046060800412000418008240020a),
  (0x70a53234370d16292424283808080808080ff, 0x242410606043030400412000418008240020a),
  (0x70a53234570c562a2424283808080808080ff, 0x6001c181810c0c20a0c045060800083002090008240020a),
  (0x70a53234570c96292424283808080808080ff, 0x18482000412000418008240020a),
  (0x70a53234570d15292424283808080808080ff, 0x18007060604303082830114182006a040351000412000418008240020a),
  (0x70a5324c568c962a2424283808080808080ff, 0x7060000412000418008240020a),
  (0x70a5324c570d15262424283808080808080ff, 0x7060000412000418008240020a),
  (0x70a5324c668c562a2424283808080808080ff, 0x3311260130006180a0380180e01740804c840c2484840661208b3100830702024a1030908080c4040620082a00248bb3001db000cc410140070c0c0460610004120010480020c0020a),
  (0x70a5324c668c96292424283808080808080ff, 0x18482000412000418008240020a),
  (0x70a5324c670c56262424283808080808080ff, 0x14a01848590016c830824400b280442a242030012440a038062280099081888400514009a20310c0188446060801321000c300cc443070202031010188020985300cc8c02140070c0c046061000083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x70a5324c670c96252424283808080808080ff, 0x1848203030118184006c040360800412000418008240020a),
  (0x70a5324c670d14a62424283808080808080ff, 0x19580018381140070c0c0460610004120010480020c0020a),
  (0x70a5324c670d15252424283808080808080ff, 0x4908040a801242040385dc007e600200922e7400778003290418a82018381140070c0c046061000412000418008240020a),
  (0x70a5324c670d16232424283808080808080ff, 0x1cc820e64100380629c0409080c004910101a020704201948007020221040904204824045004023006e100406802034188472d4c0128422ca402538040108c40e01802131000c30e660003702070300101a000618042622b40655a023ad0007330001b8103818001a6060608080462022110110820482ee400242030012440051404038652080e0e0001142a7020140070c0c0460610004120010480020c0020a),
  (0x70a53254668c56292424283808080808080ff, 0x816090114020094081c11c0220e00307000c92a8152814006e080a038c2490528060022a80030cad900dec007310419880407828015088184500c22201a0c010188040b0014500792003d80006c0403610004120010480020c0020a),
  (0x70a53254670d14a52424283808080808080ff, 0x360200412000418008240020a),
  (0x70a54664570b15262424283808080808080ff, 0x2b500689800f8406051462830018c446063004231009510040a9400c2c5408142c08180700a814281110c184101108400a208141628300c0c61800c46051402118804a8802054a0061628240180700a814182486cc20776002372082858114088901108400a2081410802600e03002542012a200145018c458a8102858102a05004a88005140631102a110a0444306100102a000c33030180ad4007c20342c03010c18a8100601c0c1840100e0005140423162a012800c4070180380600950800618070440232101016000a280464228111004d08006180ad02d18066ac042580318180cc540862a012800c40104c604816ae0035e0018a8206048230248060c043060800083002090008240020a),
  (0x70a54664668b15292424283808080808080ff, 0x1807181208c092002b0101584006a0403510004120010480020c0020a),
  (0x70a54664670b14a62424283808080808080ff, 0x9080c600c104023101108400a24840630060901108400a21004c019820048840134204038001450048840104c1a80664601006e040501c0330101984181208c0920004120010480020c0020a),
  (0x70a54664670b15252424283808080808080ff, 0x121018c01824044210028880144808a00804662a08006e040601c604823024800ac040560800083002090008240020a),
  (0x70a92634370d162a2424283808080808080ff, 0x5050200083002090008240020a),
  (0x70a92634570c962a2424283808080808080ff, 0xa0c0430302181840361001b0400d804004120010480020c0020a),
  (0x70a92a2c370d162a2424283808080808080ff, 0xc0c08a0a045050400083002090008240020a),
  (0x70a92a34370d16292424283808080808080ff, 0x18007060604303042828114141006c040361000412000418008240020a),
  (0x70a92a34570c562a2424283808080808080ff, 0x4c22002488130280c4420028a026110012440981406211009908606080662202031010188020a86301428381180070606043030800083002090008240020a),
  (0x70a92a34570c96292424283808080808080ff, 0x801282008c081417c8207ec00200922f34007b8003490403030448114532080a0e046001c181810c0c2006c040361000412000418008240020a),
  (0x70a92a34570d15292424283808080808080ff, 0x128600314400a21008150040a808070a540865080860609940220601c52c501410194a8400030c005108080d184028018a200d410128440a830018a202418b080c0035040102a008150028a001442a540869202015028a080c00491145c0b490406001c181810c0c2006a040351000412000418008240020a),
  (0x70a92a4c370d16262424283808080808080ff, 0x70500004120010480020c0020a),
  (0x70a92a4c568c962a2424283808080808080ff, 0xc1808c0a0460510004120010480020c0020a),
  (0x70a92a4c570c96262424283808080808080ff, 0x3060200083002090008240020a),
  (0x70a92a4c570d15262424283808080808080ff, 0xc1808c0a0460510004120010480020c0020a),
  (0x70a92a4c668c562a2424283808080808080ff, 0x1731016d00649450800c31244223988200cd1002a840301c0501c18348331080c083801b820280e283061a6202928a118141000c312550204c0e0099092101800922bd800f68022b30095b040adc0076c00060e040c24200186039840c1a400ca0c065820125120814401544c40502420312111060504004912002a02011800618081c10812080ba0860c30024a241028802a89880a030282081208801298c220001865ec007b401159804ad82056e003b60003070206111010188080c401054cc410140070c0a0460510004120010480020c0020a),
  (0x70a92a4c668c96292424283808080808080ff, 0x3390005001c3028118144006c040361000412000418008240020a),
  (0x70a92a4c670c56262424283808080808080ff, 0xf5800f2c08397001cb008ed8001c0c100061806622062111814135c0405300c18381140070c0a0460510004120010480020c0020a),
  (0x70a92a4c670c96252424283808080808080ff, 0x1001501008c102417c8207ac08090b0248406004908a40980484410241404a892809994804008a62420310054420298081c40320c0c0a0804844001862002a0409041008c01b08004908100e1f600118b817cc00401245ce800ef000652082990405001c3028118144006c040360800083002090008240020a),
  (0x70a92a4c670d14a62424283808080808080ff, 0x19580018381140070c0a0460510004120010480020c0020a),
  (0x70a92a4c670d15252424283808080808080ff, 0x40905280a2a540802a0c0150280a8440540a0358800ac60802a20291100453040530103880018600248809099000e080070002488006180254418381610280c0a08800a81024104023000c30012429423000c872950080a814042311c1c00e06094a84002ca1014188180700ad40012a102a183080500406800491242033080c00061804038000c300248402054ca410140070c0a0460510004120010480020c0020a),
  (0x70a92a4c670d16232424283808080808080ff, 0x1008c4005400186020704204824015161028020704605040030c2002a04090440094c2111014c880165184028484060381400061802058004910045100228408070bd800fcc0071c0818e020ca410140070c0a0460510004120010480020c0020a),
  (0x70a9322c370c962a2424283808080808080ff, 0x3030200083002090008240020a),
  (0x70a93234370c562a2424283808080808080ff, 0x130880092204c0a03110800a28098440049102605018844040620203100415006039ca02028381180070606043030400083002090008240020a),
  (0x70a93234370c96292424283808080808080ff, 0x602510364401aa20094220028a0320c01a2840e04ce500472028209140a08840242272810390140ca01821a48101a0806491c80a0e40500345101a2840943006418012112001c0014425a1a052d04394081080b08a0a169202019061048a0585803000e0128600051460311200a894101803608024224003800288402058e40507282001a2840681cd240469220161600e0818e502072804229240903220640a002ca01906114062c241404125209141000e08007008d253e21027360060311728203490100cd20d244010d24001651ca08021a48240c8a1016114142d24046922001a284b0b006001c0320c2001c00360801924301288221a914904a502872810120645000e0210680345081aa040e8180740669220161600ca018e5004002ca2001c1040c48244269202229209090c201b0400816180c4400514e40507282001a2840681cd240469220161600e0818e502000145180c44094220483103a06348180c06220641803450a08188432c0d244003348006c10434904819130188800a29a40c02106800816019061140c28206200d820869200cd204819100145180c44094220483102a07194031ca008e5040002ca10054401442e502002418800a280486000a210121135d000a080c004910c0c2020304c00380845141228001244a080c401510c0c2006c10400980028a101a08203042008c28b81728083490406001c181810c0c1006c040361000412000418008240020a),
  (0x70a93234370d15292424283808080808080ff, 0x730080a0e046001c181810c0c1006a040351000412000418008240020a),
  (0x70a93234570c95292424283808080808080ff, 0xc00380e8400741003a010a0c0450608181810c0c2006a040351000412000418008240020a),
  (0x70a9324c368c962a2424283808080808080ff, 0xc1408c0c0460610004120010480020c0020a),
  (0x70a9324c370c96262424283808080808080ff, 0x30502004120010480020c0020a),
  (0x70a9324c370d15262424283808080808080ff, 0x30502004120010480020c0020a),
  (0x70a9324c570c95262424283808080808080ff, 0x70600004120010480020c0020a),
  (0x70a9324c668c95292424283808080808080ff, 0x3390005001c3030118184006a040351000083002090008240020a),
  (0x70a9324c670c55262424283808080808080ff, 0xc4220541802a051210509080cc8c203000e0a60880104c02031010188040a85300c18381140070c0c0460610004120010480020c0020a),
  (0x70a9324c670c94a62424283808080808080ff, 0x19580018381140070c0c0460610004120010480020c0020a),
  (0x70a9324c670c95252424283808080808080ff, 0x4908100e00030c00921008153e60037b001ca4100c1c08a00380e8400741003a010c0c0460610004120010480020c0020a),
  (0x70a9324c670c96232424283808080808080ff, 0x16410c0c0460610004120010480020c0020a),
  (0x70a9324c670d15232424283808080808080ff, 0x101a1211080a8600542224203140c4420194c2014040e08080d1000e00423133006398020042620018661018001a61000e00632103a12210161840a0503110806502070405322804624202c00165020194ca44028188812a4400d3002131000c32af0034e810c6211454908ad019d6800af400652021210180a8300540a00248860e0403510008a1242210012449080cc203000d440100e0011420102a181820409042048208046730083290405001c3030118184006a0403504004120010480020c0020a),
  (0x70a93254368c562a2424283808080808080ff, 0x186181c1840110980c2480030c5ac043d60000b814019a245048860a211414200aa172810318480ca0188a481141c08184840030cc61207a208017028e082802e8801740806e2000d30c4422301888622898c22018288000c322aa0400618b58087ac00002a85ca0406500c141c0818444040620203100415006039ca020e500418007060a043050400083002090008240020a),
  (0x70a93254368c96292424283808080808080ff, 0x632080a0e046001c182810c141006c040361000412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x70a93254370c56262424283808080808080ff, 0xf580002e0332b004ca0180180e72808394010507023000e03108860a043050400083002090008240020a),
  (0x70a93254370c96252424283808080808080ff, 0x2002a080d05040c48a0614b0302091400c83001b0840038002484108a20602a41228080d04080704005445030a081880c8304851132806394011ca080c08514b011012c4490b02e401472028180070108a220a61101a0900151000e08a061728020869812c0c06001c41228208188406820641800d84100151000e001a28004908040b00124202422000c33d6002507021828800492228185048a08206203015012c4490b024851172802390140414c20092100816390140ca018d7020012112001c1eb001283810c144006c202009420341000c308013020094080c204060801245ae800f7000728082590406001c182810c141006c040360800083002090008240020a),
  (0x70a93254370d14a62424283808080808080ff, 0x398041858202838118007060a043050400412000418008240020a),
  (0x70a93254370d15252424283808080808080ff, 0x1cc0202838118007060a043050400083002090008240020a),
  (0x70a93254370d16232424283808080808080ff, 0xe700018007060a043050400083002090008240020a),
  (0x70a93254568c95292424283808080808080ff, 0x63208060e046001c01a8100d440a0c045060800412000418008240020a),
  (0x70a93254570c55262424283808080808080ff, 0x205822824810026000618102821004a7c4207f200205b02004915ae003d60006301418381180070a0c045060800083002090008240020a),
  (0x70a93254570c94a62424283808080808080ff, 0xd6c002408a2590418582018381180070a0c045060800412000418008240020a),
  (0x70a93254570c95252424283808080808080ff, 0x4ba000c00380e8400741003a010a0c045060800083002090008240020a),
  (0x70a93254570c96232424283808080808080ff, 0x590400083002090008240020a),
  (0x70a93254570d15232424283808080808080ff, 0x101a0150c00a830118c202118a550099422048114240888e0308035108007003016308140900a2080c600d442001c0080700203402f101011180a81404231010988040a9000e0102c114184020504102821004a000c33080c002054008a200450b2810400d300213108831308140cc018e60040101a012a459408204a910034c0084c4220c4c20500318899803194082ca10101a07000619b10837040a6403080b64000b2800186330063981012a0c09544002548801a6023184c806124088920145000e00541814184020504cc0189445064030812a440484cc205024028801a600a830283084003810015040098102c1000c30205042009401a8802118b080c0020540102a004510022856b801e74005ba002550200a814004910c5c0b980406001c01a8100d410a0c045060800083002090008240020a),
  (0x70a93254668c55292424283808080808080ff, 0xa8440314400a21008150040a8014500203166208006a0403510004120010480020c0020a),
  (0x70a93254670c54a62424283808080808080ff, 0x82061402311800707008420341002ca1210509080c00698000c302011800922804623000e0e010840682005942420a001a600092240151644032081840030c400540014502070433144199820085500268870090081c1012508012449080c40151040e0800618049424845000248921050800a81004a03908000c300104c0082601018bd6003e9800fc8000391001c8200e402004120010480020c0020a),
  (0x70a93254670c55252424283808080808080ff, 0x25440028a02a110012440a8140621101488800c30012420102a008150024900406200083002090008240020a),
  (0x70a93254670c56232424283808080808080ff, 0x41030a0814420094fd000728020188600c422006980014501886000d300028a03114208145ca0080622100186040128802a2f90407e800394040802a238042200a89001501008c48414002ca0006180205802c90004510040b001144020312420300b2080590200083002090008240020a),
  (0x70a93254670c94a52424283808080808080ff, 0x360200412000418008240020a),
  (0x70a93254670d14a32424283808080808080ff, 0x350200412000418008240020a),
  (0x70a93254968c55262424283808080808080ff, 0x6001c182810c1440a0c045061000083002090008240020a),
  (0x70a93254968c94a62424283808080808080ff, 0x3000e0c140860a200d84006c10036010a0c0450610002090020900020c0020a),
  (0x70a93254968c95252424283808080808080ff, 0x6001c182810c1440a0c045061000083002090008240020a),
  (0x70a93254968c96232424283808080808080ff, 0x590400083002090008240020a),
  (0x70a93254970c93252424283808080808080ff, 0x1800700660403308182810c1440a0c045061000412000418008240020a),
  (0x70a93254970d13232424283808080808080ff, 0x18007060a04305100198100cc10a0c045061000083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)


private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst ++ b8.map Prod.fst ++ b9.map Prod.fst ++ b10.map Prod.fst ++ b11.map Prod.fst ++ b12.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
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

private def checkK (kA : Nat) : Bool :=
  let kD := kA - 1
  let kY := 5 - kA
  let kZ := 5 - kA
  (chooseList poolA kA).all fun pA =>
    if !(true) then true
    else
      (chooseList poolD kD).all fun pD =>
        let a0 := countBit pA 0 + countBit pD 0
        let a1 := countBit pA 1 + countBit pD 1
        let a2 := countBit pA 2 + countBit pD 2
        let a3 := countBit pA 3 + countBit pD 3
        let a4 := countBit pA 4 + countBit pD 4
        if !(a0 ≤ 2 && a1 ≤ 3 && a2 ≤ 4 && a3 ≤ 4 && a4 ≤ 4) then true
        else
          let r0 := 2 - a0
          let r1 := 3 - a1
          let r2 := 4 - a2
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
private theorem checkK_1 : checkK 1 = true := by decide +kernel


set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (true) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA - 1)
    (hY : pY.Sublist poolY) (hlY : pY.length = 5 - kA)
    (hZ : pZ.Sublist poolZ) (hlZ : pZ.length = 5 - kA)
    (hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 2)
    (hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 3)
    (hd2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = 4)
    (hd3 : countBit pA 3 + countBit pD 3 + countBit pY 3 + countBit pZ 3 = 4)
    (hd4 : countBit pA 4 + countBit pD 4 + countBit pY 4 + countBit pZ 4 = 4) :
    Impossible (canonPack (pA ++ pD ++ pY ++ pZ)).2 := by
  unfold checkK at hok
  dsimp only at hok
  have h1 := List.all_eq_true.mp hok pA (mem_chooseList hA hlA)
  simp only [hfA, Bool.not_true, Bool.false_eq_true, ite_false] at h1
  have h2 := List.all_eq_true.mp h1 pD (mem_chooseList hD hlD)
  have hle1 : (countBit pA 0 + countBit pD 0 ≤ 2 &&
               countBit pA 1 + countBit pD 1 ≤ 3 &&
               countBit pA 2 + countBit pD 2 ≤ 4 &&
               countBit pA 3 + countBit pD 3 ≤ 4 &&
               countBit pA 4 + countBit pD 4 ≤ 4) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle1, Bool.not_true, Bool.false_eq_true, ite_false] at h2
  have h3 := List.all_eq_true.mp h2 pY (mem_chooseList hY hlY)
  have hle2 : (countBit pY 0 ≤ 2 - (countBit pA 0 + countBit pD 0) &&
               countBit pY 1 ≤ 3 - (countBit pA 1 + countBit pD 1) &&
               countBit pY 2 ≤ 4 - (countBit pA 2 + countBit pD 2) &&
               countBit pY 3 ≤ 4 - (countBit pA 3 + countBit pD 3) &&
               countBit pY 4 ≤ 4 - (countBit pA 4 + countBit pD 4)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle2, Bool.not_true, Bool.false_eq_true, ite_false] at h3
  have hz_mem : pZ ∈ genSubsets poolZ (5 - kA)
      (2 - (countBit pA 0 + countBit pD 0) - countBit pY 0)
      (3 - (countBit pA 1 + countBit pD 1) - countBit pY 1)
      (4 - (countBit pA 2 + countBit pD 2) - countBit pY 2)
      (4 - (countBit pA 3 + countBit pD 3) - countBit pY 3)
      (4 - (countBit pA 4 + countBit pD 4) - countBit pY 4) :=
    mem_genSubsets hZ hlZ (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 := List.all_eq_true.mp h3 pZ hz_mem
  unfold checkTuple at h4
  exact SetTree.mem_all certTree_all h4

private lemma base12_in_target (k : Nat) (hk : k < 4) (T : Finset (Finset (Fin 7))) :
    ∀ m ∈ base12, ofMask m ∈
      (insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {0, 3}, {1, 4}} ∪ T)).image (fun r => r.map (symPerm k).toEmbedding) := by
  have hp_mem : ∀ x ∈ pMasks, ofMask x ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))) := by decide +kernel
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
    (hdeg : ∀ a : Fin 7, (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => a ∈ p)).card +
      ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card = 5)
    (hsubP : ∀ t ∈ A ∪ D ∪ Y ∪ Z, (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)
    (hex : ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {0, 3}, {1, 4}} ∪ (A ∪ D ∪ Y ∪ Z)), ∃ i, L i = r))
    (hkA : checkK A.card = true)
    (hfilt : (true) = true) : False := by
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
        (fun t => (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) =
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
  have hPdeg0 : (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => (0 : Fin 7) ∈ p)).card = 3 := by decide +kernel
  have hPdeg1 : (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => (1 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg2 : (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => (2 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg3 : (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => (3 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg4 : (({{0, 1}, {0, 2}, {0, 3}, {1, 4}} : Finset (Finset (Fin 7))).filter (fun p => (4 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 2 := by
    have h1 := hdeg 0; rw [hPdeg0] at h1
    have h2 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (0 : Fin 7) ∈ t)).card := hdeg_split 0
    omega
  have hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 3 := by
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
  have hlD' : pD.length = A.card - 1 := by omega
  have hlY' : pY.length = 5 - A.card := by omega
  have hlZ' : pZ.length = 5 - A.card := by omega
  have himp := checkK_sound hkA (filterPool_sublist poolA A) hlA hfilt
    (filterPool_sublist poolD D) hlD' (filterPool_sublist poolY Y) hlY'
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA1
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hA1]; exact checkK_1) rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 :=
  R38Unit21Proof.solve_all
