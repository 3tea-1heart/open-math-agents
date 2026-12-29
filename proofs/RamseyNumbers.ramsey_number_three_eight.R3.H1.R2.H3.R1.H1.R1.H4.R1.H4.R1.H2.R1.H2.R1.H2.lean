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
  (0x62c3324c670d191c2424283808080808080ff, 0x1f0411680418381140070c0c046061000083002090008240020a),
  (0x62c33254670d189c2424283808080808080ff, 0x52110340a000c30005140081c60060880d10006188a40602b4809a111a050207a101c022000a2840098c00c1040232510280d0280680c600608e0110700183800668140b40a091480c0028a02908800c300d0300680c03c08803038009220018660060880d20006189440a640c081e440700900018610026300304200948a4060060700124400514052110340c01a0300622200083002090008240020a),
  (0x62c34654670d161c2424283808080808080ff, 0x10381004a100288801441008c0782003c0801e0200f00800083002090008240020a),
  (0x62c34664670c961c2424283808080808080ff, 0x2c5000618642410040e080144400a208046552413892000b01800083002090008240020a),
  (0x62c34664670d151c2424283808080808080ff, 0x104929c01220028a005888030380a81410348002ca0012440030cc00c1001862041280d0280081c100288801441008cfa100ff0007ec0020f82000083002090008240020a),
  (0x62c34664670d161a2424283808080808080ff, 0x103840018631088a2901980184c00c110260880144400a2080467d0207e8403f6001fa800cfc000012440181400083002090008240020a),
  (0x62c34a4c670d161c2424283808080808080ff, 0x264850221008160040b0800c218381448073d01040030cea0c0752400a1019548800028a01d82000c30204820081c00992000c300846200c0e440130080d0a0442c00a1008160a10180092254051023511085440030ca0422600510040b0800c2ea48075060000a28408a010241040232a9008a26020782003c0801e0200f008004120010480020c0020a),
  (0x62c34a64370d161c2424283808080808080ff, 0x2848203c1001e0400f01007804640603202099010200412000418008240020a),
  (0x62c34a64570c961c2424283808080808080ff, 0x51201060c043060800412000418008240020a),
  (0x62c34a64570d151c2424283808080808080ff, 0xf7000802488df0016f00007c1052a01060c043060800412000418008240020a),
  (0x62c34a64570d161a2424283808080808080ff, 0xb2600183010c18200124401814002090020900020c0020a),
  (0x62c34a64670c561c2424283808080808080ff, 0x40b00c4420102c0101881e8200f600e2480001450188440b01800083002090008240020a),
  (0x62c34a64670d149c2424283808080808080ff, 0x1c92281088824820482c20030a400b850b02aa4100842c0030380162200b180290c0048a11004cea08114203081140842a22858128984003038210b02840608026020704408a008046600511001851004c00b110058c3002880a422068300341204216082482284062003088114020098ea0a0600508048840807036c107d0407a92000d030001860040e0a160401038010aa081a400061810382039246005101a0c00d0483884201d8200303940844412410402320018840884fa040c80172a90411004cea08101c9200ec1001630001860040e0042a98014406830034120048a00244257a001c6010e20180760207a1003d0401ec0000514880265021110490580144c00a1102280080d0800c2800620101a081108401a2081c1000c301e405488142819160940b04a095482003b0101c888100e000514200d1040e08811400103800186005888044b180182c00c20290881a050005140081c100688207080030c00b11100688207080030c00b110101a281089000c4fa040fb800480344103820018600588a81088800c2020340201c2400b91004cea04110228081108824820030c008550044b180182c00a2600700148440d0280030c00145002070401a220450040e080061801622068307d2007e8103d40822045004023200188040682044210068860e091004cc00c1040e0840130401a2183820c183220099d4082204500402301e0440051407a01000c301e40408854a0422009140048846d820b6c00006070a101800922fe000d5201060038a260200083002090008240020a),
  (0x62c34a64670d16192424283808080808080ff, 0x803441038400491000c30084c40264800e820241881c0c05080c0030c0101a0811091004c9900c6005081c090800c2400610081601288404068200d1000c3040d0401d0444851289808600391004cc00a26005081c0905080c1004c081a2000c3001d0204038002488a1018200980102c502110040b0800c220450040233da002af4005790055201000a2801422004120010480020c0020a),
  (0x62c34a8cc68b151c2424283808080808080ff, 0x804c08028881141e0180f0480034060c120860920004120010480020c0020a),
  (0x62c34a8cc70d160e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x62c3524c670c961c2424283808080808080ff, 0x992140884800c24006100816000c30204820081c00186080150841a22084c142c8144c11a0504d0281552080a11405082800b110c087309241841225130855208002c44508882005400186002c44508a0c00a260050a091400205828444281108090880484440061033482a904001622284440018600207057808a7c0003e0801f0203070430851185808c25040181c00491100a88006180051410241040233e4403f6001fd000a8980aa90080b018004120010480020c0020a),
  (0x62c3524c670d151c2424283808080808080ff, 0xaa40402b500090990209420151142030a11411004c2085800588804a880a84406818600513002840030c0081c40825080544410b0012a20340c300284005148104a100a88821600254406818600508a1018508a00028a408250805445080c2845044013082160025440681860051300284084628104a100a88821600254406818600508a1018508a00028a408250805445080c284504401308216002544068186005130028408462c00a160060a04128612a01838440825080544410b0012a20340c3002845080c2845000145204128402a22840614228220098410b0012a20340c30028980142042310ed04460e04016220423100588b0030980182100ca00145004e900846200b11600508403280051406818034060084c40a844001860101a000c3002544054220340c30028980142001860040e000a281008c51281281108409201008c102482003081f0800092202131100a88821600d030284501422100061800922aa404289412041280d060020340095130028400514012a2600513002840051402426142032a91000564806824310908821600d0300081c02118944a04a04424006100186040904025445022160051300284800c20028a081208201180a81400c0e001450108c40a814c00c1142030012440181c0540a1420300124400514042310340c01a030042620018668841144a04a04420203420030800c302048240061001450409041008c068300081501f041a250000083002090008240020a),
  (0x62c3524c670d161a2424283808080808080ff, 0x400a8080464401330030596141eb020942280040b0800c2c00a200741000618400a808046001861206851201caa40460050940884800c20403800741000618400a808046001861206851201caa40460050940884800c207028552203e4102026480702428110900184800c20102c3198219cc0154880284427c820400c301008c0028a0402304092020482f9100fd8007e60034f800af8002898080124401814004120010480020c0020a),
  (0x62c35254370d161c2424283808080808080ff, 0x48807360a000f0400781003c0401e01190180c808264040860a043050400083002090008240020a),
  (0x62c35254570c961c2424283808080808080ff, 0xf70009b6080012446f800b780024980a590080b01800083002090008240020a),
  (0x62c35254570d151c2424283808080808080ff, 0x800c208141081642440889024240061000c30205042009451288001453002840181c05428002488100e0084620028a034183002840205407c1000186320604d42089540268841344a012201400083002090008240020a),
  (0x62c35254570d161a2424283808080808080ff, 0x800c2013282409081c0a0800c20102c0018602050490242020342003081c0a00e0300700c350808a01456b010183824a424003a08006180028a08160a440398018220054000c302050420094fd000d3e002de000926026a1044a6010012440181400083002090008240020a),
  (0x62c35254670c561c2424283808080808080ff, 0x81601888402058020317e8007dc0020f41007b00001450188440b01800083002090008240020a),
  (0x62c35254670d149c2424283808080808080ff, 0xa250202034400310a114000514aa40228940880544103821004a0340c0a11400030c0081c7c2204e310154880004911c602200188508a088026600512a900922114d1082100a8814860103821004a0340c002c440163028450000c30080d1d4208f84409c6202a910000922aa404289409049040061851281184072a8141903020030c550222a910154804512811042c08054410382001860040e00124471808aa410640c0b442044109800186100a881a0c001622c00c1001862a90100181c28450142030a105000922068181422830030401038200545502222009807608200545522001e8200762007b005520108054401622081c1000c300124471808d108228940904904005140804628940b442818014451281480152a904000514040385520222009800618c81816884101e045a21409002a28940800a280f4020018603c808110a80181c0242614203001244024500122128940860039a2500004120010480020c0020a),
  (0x62c35254670d16192424283808080808080ff, 0x55220320700508a0102c10c0070207040061800e8100248aa90118018202131100a88207100030c2005444013264028cf020e7020f5a007a9201d6009eb100f7800400c3001d02004915520230028980142aa404142030a111180144c00a1002488084c410388c00a260050803a040807000491142030805440030c0703000186080150020580102c20030840128d720177800a00309206840760804831038060084c4402a2081c4000c30801511004c9900a038182a90080760804831038060084c4402a2081c403818000618400a8013246005110018420094fb000fe800400c3001d0200491552023002840e050f5800b3c80000a280142200083002090008240020a),
  (0x62c35254968c961c2424283808080808080ff, 0x6101c05b0424982190511849046415014588299008410b02015100588802c600030c0081c1442881f0400f8082084c1002a0006180162200c0e00248a99040926021820a08025020921b0180d828002c06060a043051000083002090008240020a),
  (0x62c35254970d131c2424283808080808080ff, 0x4109800c0e01a03001244400a820151000c33f02036a804fc040fe8006d70006f80007c100c10504012810490d80c06c140060a0430510004120010480020c0020a),
  (0x62c35254970d16162424283808080808080ff, 0x3f40036b800b780024980a8b040304141004a04124360301b0500182810c1440012440180c00412000418008240020a),
  (0x62c35264370c961c2424283808080808080ff, 0x229208610180580c6406032020990102002090020900020c0020a),
  (0x62c35264370d151c2424283808080808080ff, 0x2440380f820368101b402124a05925003080c6406032020990102004120010480020c0020a),
  (0x62c35264370d161a2424283808080808080ff, 0xb78003b8800dc01190180c80826404080124401814004120010480020c0020a),
  (0x62c35264570c951c2424283808080808080ff, 0x1c4820c20300e8400741003a01060c0430608002090020900020c0020a),
  (0x62c35264570c961a2424283808080808080ff, 0xd820183010c1820012440181400083002090008240020a),
  (0x62c35264570d151a2424283808080808080ff, 0x800c20814124090860920800c2081410802629b0400b840012a10101a2440398014205c200201c0108c4005140102a7f0007da0032f800b7800350820170400b804183010c18200124401814002090020900020c0020a),
  (0x62c35264670c551c2424283808080808080ff, 0xb18001861884840103802031010188040a86101800083002090008240020a),
  (0x62c35264670c561a2424283808080808080ff, 0x9284c422228581240d0a6403050828284066005080928402058c00a2008160080c5ee001e7800dec000012440181400083002090008240020a),
  (0x62c35264670c949c2424283808080808080ff, 0x1a860450b02064180290c002c440163088026006070148600c830c00a100588802c6002442012286385030028804844ea0a06385001906154840c00a1009108100e00030c0081c1c60200303800922ea480100a88042a81038200b11000c30a1050800c280062422250a130450a2205134288920631080c0540112c440130120d104884052111840a300305801842841400588820705000c428450176082a90418250218c060060730114409058010aa0201c30028580182880262c9c0164611b210430b104122101486001630284504003108054401622001860040e0100e11004c052180320c30030400d300081c142280207040030c00b11006071001840092241241142280a1050103820081c1002a0805441038200b11000c30100e11004c308506006082070400d3000186005888030380a430064180040e0a11405088840061002489049041008cc00c100588820705000c4284501420a2400b954820c12810c603003038a224830b1060228b003051004c0482c412210042a80a430c00a20058c0100e0508a080062100a8802c440030c0081c209208a114050828081c10040e080150402a2081c1005888006188248208046002488048a00244201221012110c2c10005141800e28980aa90086101800412000418008240020a),
  (0x62c35264670c96192424283808080808080ff, 0x55420501c0251080247000618481a1552020a10511004c9900c0320c300284800c2800621002a1001841008ceb020f780052068532018aa4041420a30028402058c00a201211100185000c4200540280e0128846121828414440130c00700c830c00a2012113ac083f2081f9004fc8807f4002a26100030c240d0a640318014204038012180006180484482442200308201193200c064181420a000c3090342aa404600509001845088804a28081a22091400c0540018601058b00304080701004c001860801500484440061040230040b0f2209f9040fc8807f4002ab4101800e5520220910801d0488026600508040b050888400617c8207ac0820906200e82025108120c40416288026100a88a1141048a0c00a2412212a9011801420102c200308120c51004c28450600513002840205828444200308201180030c0540e75810403a08cf04102430012113e4402cf80155a0857a00144c040092277800bcc807d6002eb4007590055201000a280142200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26565000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x62c35264670d149a2424283808080808080ff, 0x2005428982000c3001c22ba804552023002898014205218552100140c40b41420151552010084c40986000e82000c30080d11004cc00a1080260100e01008c4124104023100185ae041f7000d36083e81035480801ca2012130044b0402a2300580290c0042a85080c001861420a0a11411004cc00a2600508100e0508a0aa404440130006180406841241200308a11405082888026600513002840406820054000c3080545548044124120030820119ae041f7000d36083e810200514284501420a22009802154052180089610490580182c00e0040e0800618c4222d7020808550148446c048d7020808550148440c058d70208290c0042a9ee001aa402040233e81038014403311289820e201954840aa40214288b04a05821500602c60051000c3001d020482a029088042a85082802034480172a90400b5100028a0201c0048a002442fa100fd4006db0017d0001800e289808012440181400412000418008240020a),
  (0x62c35264670d15192424283808080808080ff, 0x800c2012a2600510c244544860300580c0072a9080042628104a100a88150c0508840542202a050006180406802034142282a9100800c21004c6f800400c3001d020049155202300285548088104a600613003041038400e82024188150285080c0049118488a890c154880300580c0072a9080508a0aa404100a8aa9008042628104a600508150c001d0204038002488150280030c57a00801860080d0800c240061040230040a8ef001d7800bb480000a280142200083002090008240020a),
  (0x62c35264968c951c2424283808080808080ff, 0x30380681400491648441904440f80400b113209080d0294c840a64022494406286000514c00a1740c0c40131801821004c20030a9f00020098c00c10802610018420098c00c108026100184f920074904080260209201048204a31532020120b00181c0340a00248800618c82226403153201324208904420028a0c50c300284048600102a64840a440380103807c1053208324a007120838b0018406060c043061000083002090008240020a),
  (0x62c35264968c961a2424283808080808080ff, 0xb2600183010c1840012440181400083002090008240020a),
  (0x62c35264970c931c2424283808080808080ff, 0x100e00092200c0e144888e24400030ce30a001a0328d0809044228911005888030380680c004910201c38c28004860010267e80078d2014f80007c100014528d0087120838b0018406060c043061000083002090008240020a),
  (0x62c35264970c96162424283808080808080ff, 0xb2600183010c1840012440180c00412000418008240020a),
  (0x62c35264970d131a2424283808080808080ff, 0x2de0000f820183010c1840012440181400083002090008240020a),
  (0x62c35264970d15162424283808080808080ff, 0x200308209040406820c500c106100184104821004c6bc0075c0820f8109782002a0501f0809044220c50104230605100030c20054001450100e0104821004c08026020920800c202c3001c0728a090306084c21124940b2420992140c00a10201c000a280846207c02516010084c40030c020340081537c0032f800b780003e0828b04192500183010c1840012440180c004120010480020c0020a),
  (0x62c35264970d190e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x62c35264a68c551c2424283808080808080ff, 0x330903082440564249288022130030380c248006980014530028512044004910040e0080c4040620102a000c3198440cc202c9082649400c20311201400083002090008240020a),
  (0x62c35264a68c561a2424283808080808080ff, 0xc00a1010188040b173010d9208289843092056b008751047381079c403cf001bd8003b8800012440181400083002090008240020a),
  (0x62c35264a68c949c2424283808080808080ff, 0x925021800e28980b24a006101800083002090008240020a),
  (0x62c35264a68c96192424283808080808080ff, 0xeb200c828253208000a280142200083002090008240020a),
  (0x62c35264a70c531c2424283808080808080ff, 0xfd0009ee002f60006101800083002090008240020a),
  (0x62c35264a70c56162424283808080808080ff, 0x5ec000012440180c004120010480020c0020a),
  (0x62c35264a70c929c2424283808080808080ff, 0x100942015160061300304822820049100145002c5000618082c1000c30d641010094fc0409002a3f8003fa001308140040e0bb0415d8001800e28980a390086101800412000418008240020a),
  (0x62c35264a70c96152424283808080808080ff, 0x1fa001719043ad001d64015e800bf0004720100061801222004120010480020c0020a),
  (0x62c35264a70d119c2424283808080808080ff, 0x6d020308140c007124a05925003080c6085030420982102004120010480020c0020a),
  (0x62c35264a70d129a2424283808080808080ff, 0xf7000d36082db0017d000001863b880233008c62081800e289808012440181400083002090008240020a),
  (0x62c35264a70d13192424283808080808080ff, 0x3f40036e800bf0003b480000a280142200083002090008240020a),
  (0x62c35264a70d14962424283808080808080ff, 0x24940860038a2602a2c10649400012440180c004120010480020c0020a),
  (0x62c35264a70d15152424283808080808080ff, 0x1801420102a600508080d00681c004917b4007f8002c5202fd000e4840860038ed020769003148223500992104c92804480500061801222004120010480020c0020a),
  (0x62c35264a70d188e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x62c3528ca70d160e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x62c3528cc70c960e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x62c3528cc70d150e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x62c35294970d160e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x62c35294c70d148e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x62c362a4370d160e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x62c362a4570d150e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c32a4c670d191c2424283808080808080ff, 0xf82018381140070c0a046051000083002090008240020a),
  (0x64c3324c670d191a2424283808080808080ff, 0xb82030301181840012440181400083002090008240020a),
  (0x64c33254370d191c2424283808080808080ff, 0xf8202838118007060a0430504002090020900020c0020a),
  (0x64c33254570d191a2424283808080808080ff, 0x2e080012440181400412000418008240020a),
  (0x64c33254670c989c2424283808080808080ff, 0x148440c0540028a0320c00a0b80b6400482c02d808148a00a4420641800186000a280a4220602a000c30020700505c05b2002416016c040a4500641800186000618010380028a029088180a806902030a101850900184069020602a02908800a280505c05b01701820e30103050c38c101c60108216040682a002c029140190600c05438048040e080d2040a4420030c0014501484549018c81844401330050580248c0144000c3002070820a2380420121100a0b80b6400482c02d808148a00c8300030c000c3002070080700028a029088180a806902024220081880d2080692000083002090008240020a),
  (0x64c33254670d189a2424283808080808080ff, 0xb82205c11014170148840a4420482a20030a20098218a0c01411c006080d0470014081c1040e2000c300030c0601c20a608170440b8220282e02910a981200614c41051701822980607180838c400c1430e30407180438048101a08801301038205221030162800b11004cc0141001860006180c0381004a02914003a0800514c0141101a0880d10205822004c200308e010870014a6014618882980303180c0028a0300e00c4500c0580482a029088170440b8220282e02914003a080051405211030160052840622202034000c30170440b8220282e02914003a08080700028a029088180b00622201031618900012440181400083002090008240020a),
  (0x64c33254670d19192424283808080808080ff, 0x28d6000d05021d80001860816130049000618081c11c0220e00307000c89442086610180b14005888026040e1020119168808b40445a0130050470018203411c0050207051004c001860816130049180242203411c0220e00307000c51a812ad40566302eb4010341400186015060219828205401a0a300491000c80018604023000c318028288026081608e0030700144b0c131580a980900c0580502a01a0a000c30103828b024018130150600a05405c1100740900184800c204a2800a1110018408070cb14028d409085441038408046314a0803a091688062b01640e022d01116804c01411c006080d0470014081c100687003a08a3580a600c7018422d10116804e03015300a00061820584203411c0220e00307000c51a812ad4000d050006188b440087600180b140058880261c003040b040030c102c2600920080d0108a80341460090800c3010382894420866130049000b280602c5001622009810384020340402322d10116804c01411c0050207040061851a8101a0a040b043081c10cd00101a000c300030c203411c003040b042058400e82025141001851288410cc2600920016500c058081c245a2022d04140058084544c01532070116804c01411c006080d0470014081c145a20043b000c058a002c4401300061820584c012460090880d04700883800c1c003146a0400618081c11c0220e003040682380060018600d050219a004a28200308050880286005c9002a0c001245c0602481a2141c0860e080a54405c115001600d050700183800608160b0049001d02c0121001863005051004c820546586002d1411688010cc1500162200980604cc01411c0060e0028103820030c01a0a01704401d02054180aa28140a88890a244a41028152400b8208b0e030850016320605903048b4025300a014a8821d800030c0281522d00821c90a002c0822c000c300a830c012102e08947300063440b450640c0b004854005828c5131580800c3001d0203414480172800b190302880265300a0140a8cd0226291128151003a0490342c0124040e08e00307000c8b44045a01043b0140058880266009230048470018203411c003040b04006188b4405001622009980282380481c006000c30406823800a040e080c68406828054180866088013116804a002c0822c0150618024205c810181302d14090344448510018611290580248081c11c0220e00307000c54a812ad4001807140058880261002602070470014380060862884116180248502a15001622009840098081c11c0050e0018412a22004c45a2022d011168040541800740be05018028200186101a4000c3180242880260822c015060700902004c025142400b99030400186101a08e0110700183800628d40b80c2190302880265300a014a88068280030c4102a00d0518024880064001860006198028288026081608e0120700183800a258c098ac054c0480602c02815020704cd022102c1480170e1140890a2a6048701822800b190302c818205a2822c05006828081c103488880d0540058c0141040e080061810382380481002600d050006188b024018130150600a05405c1102514003a04800c201422101a40080d000618c0121440130411600a8303804810026005088800c204038452222200980426210cd01c1840178200b5022800e0422a2081500a8300540a081608e0111168808b40260090800c300030c8b44045a013005040061851a81081608e003070014081c10101a000c300030c203411c003040b0401d04040380251422d10116804a002c44013300491802423804845a2022d00940058880260251430050440682380481c0060e0028103828b44045a01043b014005804a2844013300491802423800c101a08e001820582020340018622d1011680488026600a080061840098c01411c006080d0470014081c160090a2d101168808b4045001622009980248c0121000c322d10116808a002c440133005040030c081c1600a08e003000618203411c005020705802428b4401c024080131168800602c50016220098068280203460092300484103820030c5302222d10116808a002c44013300504006182004c040e0800618e988176840aa540b9a1007001438006334209121448948210e481c1a00e0a080bc1005c90500160084c51004c010b10822c3005046001c3800a101a0800c30040680018610026043b000906200e82025108150280680c40061200308050c0028440049108025000a280142200083002090008240020a),
  (0x64c33254970d19162424283808080808080ff, 0x1e08060a043051028301141840012440180c00083002090008240020a),
  (0x64c34654670c961c2424283808080808080ff, 0x40e040128400a220051040233e8103f4101fb000fd40067e0000b01800083002090008240020a),
  (0x64c34654670d151c2424283808080808080ff, 0x20702009420051100288201180f82000083002090008240020a),
  (0x64c34654670d161a2424283808080808080ff, 0x813042188408046100288801442009430c82187400012440181400083002090008240020a),
  (0x64c34664670c951c2424283808080808080ff, 0x2086519084400514020b1001860040a80030c081c160090a641083001c30b010060701d020800c2004910040e0201181008c2005103a1001d0400e80400083002090008240020a),
  (0x64c34664670c961a2424283808080808080ff, 0x36080012440181400412000418008240020a),
  (0x64c34664670d151a2424283808080808080ff, 0x7d080400619ec20005c1002e010012440181400083002090008240020a),
  (0x64c34664a68c951c2424283808080808080ff, 0x200308813040030c0049101a0502d108800c202430008153e410292502990440040e080144400a20804a5a4823d24000f82000083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x64c34664a68c961a2424283808080808080ff, 0x10260820128400a2fc040fe0087f0403fc0015928847c010196080a03800186181888a2a2000514a258135540144c21a22021800e146408160380f804064063124081e029ea200e410168882344c005190428e80488060012440181400083002090008240020a),
  (0x64c34664a70c931c2424283808080808080ff, 0x1630082c20018630050400514810460040e080144400a20804a7e0207f0803fa001fc800c7e0027e0000f82000083002090008240020a),
  (0x64c34664a70c96162424283808080808080ff, 0xc0c44c490451308321088a1a203001c28681001450190600c814ee400f74007bc002dc900d11014fc00189205a2208d1300488060012440180c004120010480020c0020a),
  (0x64c34664a70d131a2424283808080808080ff, 0x409822005110028820129f0281e21407e0207f0802f9401fe000fe8007d84000f82028c82147400012440181400083002090008240020a),
  (0x64c34664a70d15162424283808080808080ff, 0x4138207c0802b40815a20c42221800e14340924308925800601c006c10006180a814c0144600a0881304100940804a10028b88501f8081fc200fe4007f4003ec2009f80003e080012440180c004120010480020c0020a),
  (0x64c34664a70d190e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c34a4c670c961c2424283808080808080ff, 0x4c90a0442c012460090900184800c20102c28980800c30204820102c00248900184800c20243001211000a28204822045004023344c000b01800083002090008240020a),
  (0x64c34a4c670d151c2424283808080808080ff, 0xb5808c242c015a800426200c0e60092300484080700030c040230040a8020545022103e100040a8800c2e70208340c00061801038012a800588840328a0442c01246009081a0c00807040061000c30080d002054b58088040e1001840205402034000c3002c440181ce702083e02000c301008c0028a10228040905f2081ab80420030b00484800c2054282c9c0300504408a0102417c82041f0200f808d0301006070a10180a814004917c8407ec003f3001a7c0057c0001f040a2502002090020900020c0020a),
  (0x64c34a4c670d161a2424283808080808080ff, 0x4c900e04850221600923004845080c400610018602011801d0400e8108124100184006180804608124081108408a0513812c9c0364600026480702428110b00491802422840620030800c301008c00e8200740900184006180804610221081140408a0204420812401c06001d0408046081240811401008c1024810221100184a2702593806c8c010018400618102410074110018420482204500402301c06002058013240381214088580248c012114203100184006180804600741003a040406840061001860201184088420450040230409204088410241289c0964e01b23002045010221004c900e04850221600923004845080c00e1120030800c301008c204420074108114040884102480380c0100e0026480702428110b004918024240061200308040b0a260228406007408811080061810241081208811401008c0028a689800012440181400083002090008240020a),
  (0x64c34a54370d161c2424283808080808080ff, 0x14241060a04305040782003c0801e0200f00800412000418008240020a),
  (0x64c34a54570c961c2424283808080808080ff, 0x80250811080030c7608101e030198440181c6248118340802c44016280028a00248adb0012f010b78000c1c08020712201c364101b201124c05926000580c640a03204119020200412000418008240020a),
  (0x64c34a54570d151c2424283808080808080ff, 0x800c2054280095401a0c1902400028a0201c081108800c20102a00186110944a251006814001450020700030c20450080253d60036b0100049153e002de0000f82035402640a03204119020200412000418008240020a),
  (0x64c34a54570d161a2424283808080808080ff, 0xc300990280c8104640808012440181400412000418008240020a),
  (0x64c34a54670c561c2424283808080808080ff, 0x816018884020580203103d008e30080f41007b00001450188440b018004120010480020c0020a),
  (0x64c34a54670d149c2424283808080808080ff, 0x240d0a2009980242281911c6080c10285080c004910201c0080d00061806830140c8944a087182005a0c03c0881e8040030c07901022150090980d0603040a14203000c3004068004910201c0048a0024420028a221288a1608a25100548a02b440630500b602052110340a10490460814102c800145000c3001038200d11420308114010382010aa0340a104905802480203400145000c30010385128203c08800a280f402079014a60629b0415d800b6c00640c12a900980288c0141142c101a060401a20081c20030a00190a2504078110014501e8040f2020442a209209001852005cc818264083220099d408202426001860c10285080c00491022150090980a422010aa209208c1029000c8200d10024881a0500d0480680c3a9400042a80d028412411402a2001900051400491142030e304002258c012400186144a080051403b0101213104904608148006410068b004905080c004910040e31c4800d060010aa0340a104905802480028a00186002070040685128203c08800a280f40207901022150090986081428406002488048a002442f8840902280201180030c00b110c007144a0471804004120010480020c0020a),
  (0x64c34a54670d16192424283808080808080ff, 0x800c282054022150128a008070200d1182050811401008c40061008163a8300800c2070280099081c06009442070300380a2640295480430851142030c320461502308c10c0073a8480903428104c4401326402804b42070180074080124460814c012128150981288890a204a21225208d1088610a2308c1142030c3204615021800e350c0aa811190144820545500301a4440b41803b04185240c0160500a82840618640a44038103828900e01c8a20413180288c0141025140100e00807000186012d0803a04009223040a240d0a2403902098c0121038140040b068860183821521801c0c00030c42151601a4320289040a82a42200248aa90800b6108104c600a222009980282481a1185240c2b0061d001800e18540803a04009222840660090804c840030cc01414c8032641106149030ac0187400600386150200e81002488a101802058421511a211300d219014482054152112a90800f44005b08185240c29045080c0700c0251080247000618481a1408263005111004c081c14c80520815102098c0144440132a904154804c1320009908084c4842a234422601a4320289040a82a4225521001e8800b61007014025108024709034230a48408263005111004c1800e185208c2b0000618aa4024102a304c80026420132401098a04131802880030c1420301c061826402815118428a0815102098c014400990804c90042620030c185408c23043001caa420552010c10285080c00e81609900a0544610a28205440826300510026420132401098800c3061502308c10c0072a9081548043040a1420300124401d02284061a21101e8800b6100701403806012884012380030c240d0a440a92201c8104c040e0940a843001c421511a211300d215484030a48187400c2a0554088c80a24102a01d0880f44005b080380a01c030094420091c00186120684103828900e408260100e00b61007901186480110a90209801328038140024701038204a280c0070c2a0461d000030c750a0208150842a2aa420552010c10285080c00491600a20040b1802820030e00816100184408a01004a18641000a2801422004120010480020c0020a),
  (0x64c34a54968c961c2424283808080808080ff, 0x800c22045010221009088408a00243046c823244109260248221200308040b0104820242200816000c31000c8004910121110018460d04182821022802090420094c930002c06060a043051000412000418008240020a),
  (0x64c34a54970d131c2424283808080808080ff, 0x204c00b1800813000c300204c021310201c3f01020d030001860040e23a04460d041828203508b04418709041828277000ff0202f85000018600588bf01039060207c04006070c10280680c004917e8007d60036b800b780003e08060a043051000412000418008240020a),
  (0x64c34a54970d16162424283808080808080ff, 0x10018410482604a1210a88c016068844183840380c00968401b0205c0a4102a0084c4026480030c5142201f00902098c0144600a08006182b01c604a1210a88c016068844183840380c01c03004b4202131006c10036040b814a285000992000c314508805c224082630051180282cf10001611011a89f8081493011834112088430414400611022802090420094013286009080360800618c914002e1400b284058442084630250b2441092602180c2022152081500e0503040a24110881140800c208241006c10006199228005c224102a00b088410a8604a164882124c0460d04482210c141100184408a008241080253f0102800c208241040a63005040061800d8118407011a88600b03040a30250b24410926023068224110860828800c22045004120840129f808104038008163f400392600182810c1440012440180c00412000418008240020a),
  (0x64c34a64370c961c2424283808080808080ff, 0x5090400412000418008240020a),
  (0x64c34a64370d151c2424283808080808080ff, 0x5090400412000418008240020a),
  (0x64c34a64370d161a2424283808080808080ff, 0x142410012440181400412000418008240020a),
  (0x64c34a64570c951c2424283808080808080ff, 0x2009880064200308040a80181c6248158c0501d80401622c8060102210006180e9020028a00248a9f0016f0000081c48807252031b06000742003a0801d00990280c810464080860c0430608002090020900020c0020a),
  (0x64c34a64570c961a2424283808080808080ff, 0xd820183010c1820012440181400083002090008240020a),
  (0x64c34a64570d151a2424283808080808080ff, 0xf7000dba0001720401d02b780048807360c000b82005c020c180860c1190280c8104640808012440181400083002090008240020a),
  (0x64c34a64670c551c2424283808080808080ff, 0x2544c012460090800a280061805422000c30012440a814062110040e0080c4040620102a7b80079e0037b000004120010480020c0020a),
  (0x64c34a64670c561a2424283808080808080ff, 0xc414228406600908040b002058024a1008160080c5a2208d1300488060012440181400412000418008240020a),
  (0x64c34a64670c949c2424283808080808080ff, 0x90c00484451301480162a90091004c0028a0201c000c3000514c81813105108818850b02aa41001b41015a0401630052180201c000a29548043884268880b44091a20c0d1120600a0a400b0a260218c0602416002c440030c0081c00914009088800c2004910360a2500d0480d46248101b409003880c0540521100855003e219030228581550280120b00ad10aa41002d843444112005851301289842200980225841241040e08006180061800b11001450100e0006180028a00588800618010380049100914100184800c20028a009108090c00484400c0e289808600385080c0482c00607220098016220602a0290890490401628081c1001450012440245040061024160030391004c400e200588904904016280602a029088042a8103820028a002489001840245002422012180bb040a26021800e14203002070408842045001211003e219030262411142c0aa8140710a00590c2898400da04069140482c02b44000c300162200c0e552083444811004c010aa001450020700030cc014148016144c05a22085130102416003038210b09002c44013002c440a430c0141600b00207040030c0081c0201c000c300051441241289808600385080c80064002488048a0048444006110228020119a2600004120010480020c0020a),
  (0x64c34a64670c96192424283808080808080ff, 0x1868c0a1609220480091c001860040b1d4140284060320c3a920190340aa410552010c3460094420540e440130e106050b04910240048e000c3002058620a1600908a10180c83000e812ad04156c000484440061081a41001842009805b0828984000c31802420403820030840d20800c21004c02d84144c2000618c012120030809088800c22045004023156820ab600c0121008160a101800922d11010c007320605a2208d130048806000a280142200412000418008240020a),
  (0x64c34a64670d149a2424283808080808080ff, 0x3944010aa008962200998024205211040e10006180984438842012130a1018408a004c30007410100e00051404c221c42101682804262c01210290c040d20006182084a02618003a08080700028a012130a1018408a0001860101a104904800c202426209208a1018200984006110228020119ee001da104ed8807e8103f42010122128980944c0471804513010c0073f8003ae040d7100689800012440181400083002090008240020a),
  (0x64c34a64670d15192424283808080808080ff, 0x77800df800000a2801422004120010480020c0020a),
  (0x64c34a64968c951c2424283808080808080ff, 0x1218009088408a0f9040dac02300490020540049101211100185fa001f9800d3e002de0000f820492810c10604013010490d81406c180060c043061000412000418008240020a),
  (0x64c34a64968c961a2424283808080808080ff, 0x36440122018183010c1840012440181400412000418008240020a),
  (0x64c34a64970c931c2424283808080808080ff, 0x400611022110018404860010267e080652031f8081fd000fac0069f0016f00007c100c10604013010490d81406c180060c043061000412000418008240020a),
  (0x64c34a64970c96162424283808080808080ff, 0x36440122018183010c1840012440180c00083002090008240020a),
  (0x64c34a64970d131a2424283808080808080ff, 0x1ee00137c005bc0001f040304181004c04124360501b0600183010c1840012440181400412000418008240020a),
  (0x64c34a64970d15162424283808080808080ff, 0x2045000145000618408841004c04124360501b0600183010c1840012440180c00083002090008240020a),
  (0x64c34a64970d190e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x64c34a64a64c561c2424283808080808080ff, 0x142050006180103830c1401d881448a0a261000c0e00588802c51802420028a0040e0040b002058060a133050011088020580442201018b44411a260066480488060192080c92000412000418008240020a),
  (0x64c34a64a68c551c2424283808080808080ff, 0x58c018444010380030c008150040a804062f7000f3c006f60018c240004120010480020c0020a),
  (0x64c34a64a68c561a2424283808080808080ff, 0x146010012440181400412000418008240020a),
  (0x64c34a64a68c949c2424283808080808080ff, 0x513010c007124a05a260000083002090008240020a),
  (0x64c34a64a68c96192424283808080808080ff, 0x620a12898401905000618c0121600a0900184800c21004c600908040b0d590055b006ac800a3a005081400e8153208344411a260028c8248806000a280142200412000418008240020a),
  (0x64c34a64a70c531c2424283808080808080ff, 0x17b000004120010480020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26865000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x64c34a64a70c56162424283808080808080ff, 0x5e40101884400514e2c801c601144c200061800d811c405060039a2202bd80014205189205a2208d1300488060012440180c004120010480020c0020a),
  (0x64c34a64a70c929c2424283808080808080ff, 0x6180c03486688143444200b62000c0e00588802c500484400186172408a1a04c4902bc80803308800a2800922aec005f400252030010382e41017201060038a2602d1300608903044118220200412000418008240020a),
  (0x64c34a64a70c96152424283808080808080ff, 0xc01411420502012840884fc040fe8007f8003f9001d5900172080b9009a2208d1300488060006180122200412000418008240020a),
  (0x64c34a64a70d119c2424283808080808080ff, 0x8006410228000a2808070001860101a1001852508896808608c081a0c008070020341022108034582304410c140032000618016224928230a410030385081400491080263f0102c21220112660092000618016224928230a410090980181c0442a1420501a06000922040380040e2200b802144010a17e4007f40037d000968104b4020600389250200083002090008240020a),
  (0x64c34a64a70d129a2424283808080808080ff, 0x1460100124401814004120010480020c0020a),
  (0x64c34a64a70d13192424283808080808080ff, 0x1fa001bf00014641000a2801422004120010480020c0020a),
  (0x64c34a64a70d14962424283808080808080ff, 0x144c043001c49281689800012440180c00412000418008240020a),
  (0x64c34a64a70d15152424283808080808080ff, 0x7b4006fc001ad200c290416a010006180122200083002090008240020a),
  (0x64c34a64a70d188e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c34a8c670b151c2424283808080808080ff, 0x2840618060800a280103808046102210201184088410051034060c120860920004120010480020c0020a),
  (0x64c34a8ca68b151c2424283808080808080ff, 0x14b00c49281144070a102860902a5c0256c0125a4400d620492822a088a5a411ad20006911000c301a05116014d4101034060c120860920004120010480020c0020a),
  (0x64c34a8ca70b131c2424283808080808080ff, 0xa102860182001860040e020128408840804a102210401455b800af800034060c120860920004120010480020c0020a),
  (0x64c34a8ca70d160e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c34a8cc68b151a2424283808080808080ff, 0x1bc20000e81144073284040f014d410165082328c011401830482182408012440181400412000418008240020a),
  (0x64c34a8cc70a931c2424283808080808080ff, 0x57c000c12086092000083002090008240020a),
  (0x64c34a8cc70b131a2424283808080808080ff, 0x100980804c10228081109f8801a140618544000a29823025ea00fe4005fa003bc20000e81144073284040601cfd000e5082328c011401830482182408012440181400412000418008240020a),
  (0x64c34a8cc70b15162424283808080808080ff, 0xc01410802882013040884fc040fe80041502894610fc800806c08a203994202af80065082328c011401830482182408012440180c002090020900020c0020a),
  (0x64c34a8cc70c960e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x64c34a8cc70d150e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x64c3524c670c951c2424283808080808080ff, 0x481a1552202a8090a250420151000c30082c40103828450001450108c4508848802644807300491802420030c009510a11400051408046281108409201008c102482003081d020c02621820e0c1c088054580248c01210c1c1144a08508a00028a02118940884508844006100186040904800c20028a08120820118020545128103a1001d0400e804004120010480020c0020a),
  (0x64c3524c670c961a2424283808080808080ff, 0x360800124401814004120010480020c0020a),
  (0x64c3524c670d151a2424283808080808080ff, 0xa101801d0400e8114221000618040688802644807300484a0442a202420030800c3020482012a2281108a114001d0440061001450409041008c05c201420301708001d0400e81142212880900030c0203420030800c3020482400610201c000a28204820804600815388410a250205c1002e0100124401814004120010480020c0020a),
  (0x64c35254370c961c2424283808080808080ff, 0xb780002c06060a043050400083002090008240020a),
  (0x64c35254370d151c2424283808080808080ff, 0x2c940060a043050400083002090008240020a),
  (0x64c35254370d161a2424283808080808080ff, 0x31904182810c1410012440181400083002090008240020a),
  (0x64c35254570c951c2424283808080808080ff, 0x8462012a864090000a28080700102a00815100185ec08136c1000186244038a25805128808160800c30205900028a0040e0801500030c1004a7b40065e0200092297c005bc0001d0800e82007402640a03204119020200083002090008240020a),
  (0x64c35254570c961a2424283808080808080ff, 0x360800124401814004120010480020c0020a),
  (0x64c35254570d151a2424283808080808080ff, 0xea10002e0801700990280c8104640808012440181400083002090008240020a),
  (0x64c35254670c551c2424283808080808080ff, 0x10018402544c012460090800c300051405422600a0800618009220540a03108900184200940081c010188080c40205400083002090008240020a),
  (0x64c35254670c561a2424283808080808080ff, 0x24a120030900184400a8080461420a009284020580102c01018be4103f2201fd000fb80079c081ce200e21011c6010012440181400083002090008240020a),
  (0x64c35254670c949c2424283808080808080ff, 0x100e11004c2015120920b0050580288081c4142282001900030c20054040233e81037500836c10240d081906180248c0121000c300207008070024300014500908801630052180301510490420584284501422102011800618081c1000c3002070508a020054001860020700030c00b18209208a114050884080460018602070401038010aa029088180a80030c0482c00588a001900030c20054040230a11400a430010aa600a08207040061803681001450a1140005140081c1002a000618400a82015100588b005040030c081c114228000c30005140081c1002a000618016223880614228000a280103820054000c30180a8200941004a600a0a20098016220521814228000618010380081c000c30401298028288026142280020700215405211000c30120b0016220028a1c6200a1140005140081c1002a000618400a8800641002a0a11411004c2015100588b005040030c081c1400320a11411004c20858100a8802c4580282081c1000c3002070021540521103015020119f408138c40400320a11411004c20858100a88042a80162200b1402908b00504103820018614228000a280103820054000c3080151000c8284500014501486001628c0141000c3020704508a00028a0040e0801500a4220602a02d0602011806d0205b082b8502ea0106d82080064000c30801501008c1004a14228040128508a0388441d6082ea010a25100028a0201c00908802450012217d4006db0017d000004911c602060038a250200083002090008240020a),
  (0x64c35254670c96192424283808080808080ff, 0x77800df800000a280142200083002090008240020a),
  (0x64c35254670d149a2424283808080808080ff, 0xf5801fa04094288be84026d8203ec007d4005a940582602ea5002ad04156a0001d0220151040e2000618400a8880260261810490401d02c01210802510018408070d7020eb8047dc003f4081285113d2806ea010f580136c101f6001a9405d4a0018c06142c08100e0c4222001861420a3e2802d4a0255a082ad402400b91004cc13015520200909801d02c1301510280401280030ca2014600a0a2009892702052180290c0120a944028081c1200308080d020094284501c6201049054402802034000c33005051004c493811c620014860508a0201514401302070580282001861002a1049041008c00e8200740863019440480030c609808180b002258102c2510281049041008c001865100a2200988248208046142280a1304a21440521800186020704508a00028a0290c0042a871880284501420a22009944028081c11002a080544508a088026040e0b005040030c510a20290c014860508a000e82001862001900051441241008550401292005cc8181030161884451004ce2110000c30080d14404801228009108e3009c42081800e2894080124401814004120010480020c0020a),
  (0x64c35254670d15192424283808080808080ff, 0x20030920685440882005444013264029c4240c01210101a000c300254440061080252880918024200e8202510815028508a0054281420302070410384102c2001860080d01008c004910201c100184800c21004a00815156820ab500e210428941000a280142200083002090008240020a),
  (0x64c35254968c951c2424283808080808080ff, 0x2c940060a043051000083002090008240020a),
  (0x64c35254968c961a2424283808080808080ff, 0x1218009088402a2c0141000c3080150218840782203e0129900831430a64100320306320831d00a40442411090018410482f9040fc880524c04400a84006104120be4103f2201c012148807124c054802806414012110090c002058fb000f688039041192600182810c1440012440181400083002090008240020a),
  (0x64c35254970c931c2424283808080808080ff, 0xb780003e08060a043051000083002090008240020a),
  (0x64c35254970c96162424283808080808080ff, 0x5bc003b440192600182810c1440012440180c00412000418008240020a),
  (0x64c35254970d131a2424283808080808080ff, 0x400a8400610081310018408070082415102200468410298482210842c0130c180282034220201c000618400a801026008130100e0800c2182820074102090420094fd0009be0001f041c4208182810c1440012440181400083002090008240020a),
  (0x64c35254970d15162424283808080808080ff, 0xb2500182810c1440012440180c00412000418008240020a),
  (0x64c35254970d190e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c35264370c951c2424283808080808080ff, 0x1291040704cb48100c1c08211440092200c0e184888c20512201cc012460090bd0501e9200b48205a4201202840030c080c108026040130101844006103a040203056904018381142c08211440181c020b103a042400b0402a230814488070124c569080c012460090920284800c20018604060840130084620028a008152d2010925023080c03a1001d0400e804002090020900020c0020a),
  (0x64c35264370c961a2424283808080808080ff, 0x36080012440181400083002090008240020a),
  (0x64c35264370d151a2424283808080808080ff, 0x406082030420098fa100a6d4025e0200701c760110c1c0800c3050b023001c488073206059030405a8802f402880500030cf61005b0023884109250205c1002e010012440181400083002090008240020a),
  (0x64c35264570c951a2424283808080808080ff, 0x3e000012440181400083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x64c35264670c551a2424283808080808080ff, 0x92840b84002031010188040a80f41007a8000741000a280c42205c1002e010012440181400083002090008240020a),
  (0x64c35264670c949a2424283808080808080ff, 0x36080012440181400412000418008240020a),
  (0x64c35264670c95192424283808080808080ff, 0x200308178205080c0483101058803a0801d0203c8214221004a8401c140483101058804a88800c21004c03a0400f20801d04048310081501f2000e8400741003a01000a280142200083002090008240020a),
  (0x64c35264968c951a2424283808080808080ff, 0x7804183010c1840012440181400083002090008240020a),
  (0x64c35264970c931a2424283808080808080ff, 0xd820183010c1840012440181400083002090008240020a),
  (0x64c35264970c95162424283808080808080ff, 0x40a808070c01214880728a0180cc22a281421260b004900e81000d82000c33f0400925021820c08026020921b0280d830003a1001d0400e804183010c1840012440180c00412000418008240020a),
  (0x64c35264a68c551a2424283808080808080ff, 0x730800012440181400083002090008240020a),
  (0x64c35264a68c949a2424283808080808080ff, 0x24940860038a2602e4104689800012440181400412000418008240020a),
  (0x64c35264a68c95192424283808080808080ff, 0x400610c007080544108b030058081a080061804162c012100740800c3008068012a201a0529009020098024222003082012944884183820466800f240041620340a00248800618402a2b400c2494086003920058a4024600a08100d000618020b101a050012440030c20151600a0800c30400a8a402452018081118e96000b44213228020b08800c240061040250090c002054f490025e4012ea0092504e410401e41000a280142200083002090008240020a),
  (0x64c35264a70c531a2424283808080808080ff, 0x1fa0013dc005ec000012440181400083002090008240020a),
  (0x64c35264a70c55162424283808080808080ff, 0x6221001450188440a8300540a012508040a802054020315ec000012440180c004120010480020c0020a),
  (0x64c35264a70c919c2424283808080808080ff, 0x690400083002090008240020a),
  (0x64c35264a70c929a2424283808080808080ff, 0x1b04182240c1104608808012440181400412000418008240020a),
  (0x64c35264a70c93192424283808080808080ff, 0x3f4002fb001af4005f800000a280142200083002090008240020a),
  (0x64c35264a70c94962424283808080808080ff, 0x144c043001c49281689800012440180c00412000418008240020a),
  (0x64c35264a70c95152424283808080808080ff, 0x1d2044614223001c4c805002871c1280490c22496030050410094b40487049030048401b04f484006a2401d020100940423100954020b040e0500028a001860100e0100940102a00815100185ba401df000fe8007f2002400a80423104160820b08400a8420d1010588108c4005140b442001860100e002054b40487049030048401b04f484006a24040130020540804a040251001840e810004917a4803824100e8400741003a0100061801222004120010480020c0020a),
  (0x64c35264a70c988e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c35264a70d119a2424283808080808080ff, 0x406804038200309884449251005c11012132400b0006182015151012003a05000c80203420030900184006180482a31088924a200b8220242648016000c30402a2a202400740a00190090540203401098840d041188404038081a08201280051436c107f0004172080030c8802e512030c0c447182038c0401a4300909830518b600831088924a200b42205a814801628809001d020482a001450100e00030c0203400851004285ec200c11815b0082d8011c42081800e249408012440181400083002090008240020a),
  (0x64c3528c670b151a2424283808080808080ff, 0xa10186022830111082608201181008c20054080288a10186022830111082608201181008c10051018073e8403e028005c1002e010012440181400412000418008240020a),
  (0x64c3528ca70a931c2424283808080808080ff, 0x2c600103810051001860401440030c0804a7e0807f0103f9001fd000c7e002be001e028000083002090008240020a),
  (0x64c3528ca70b131a2424283808080808080ff, 0x1de001fd00097e002be001e028018c820c7400012440181400083002090008240020a),
  (0x64c3528ca70b15162424283808080808080ff, 0x30d10104230c04440a8300540a006c1003604209820030c04025020128200a2fc100fe0207f8003f9001af800780a00012440180c00083002090008240020a),
  (0x64c3528ca70c960e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c3528ca70d150e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c3528cc70a931a2424283808080808080ff, 0xfc040000c33f0401e028006c10036010012440181400083002090008240020a),
  (0x64c3528cc70c950e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c35294370b151c2424283808080808080ff, 0x3090400083002090008240020a),
  (0x64c35294570b151a2424283808080808080ff, 0x4231009508421280b840c8120200308108c4025421084a02e10320480800c20102a249c0817a0001d0400e8120960a0c12850228a40585001a000a28884a2054a10095080061882582a40585001a003a08005144425102a5080061882582023242c940f6610201d02f9040f700429803060a224938165805328120aa8421858100741000a2882582185810ac24000618210940232400950803a0801d02412c10c2c08421600030c28114450860170819024040061200308080b0608282005400741000c3000514412c11820a080150208a0001860822100c03894602ca30002e0801700990280c8104640808012440181400083002090008240020a),
  (0x64c35294670a949c2424283808080808080ff, 0x30a2019410064c40d01c05a0c032180190880c814050316009080ca080061805218000c30020700d8180018602d8081d8200e94000c0e20920819028708084006100248804884032620680e02d060190c00061805218600908006180103804038002488190280a06203282009108080a870880384101c20100ca0406510004120010480020c0020a),
  (0x64c35294670b149a2424283808080808080ff, 0x209208140c409860c0144600a08042a81038838044001450100e00030c2005404023020118800c20320c010160048a186240c33001c2200e10407080403301019840012440181400412000418008240020a),
  (0x64c35294670b15192424283808080808080ff, 0x1129040d60205a8122520a98090c026206b0102d408168294006800e8202a1114628580248c012100186146a040030c412c122520b08c054c06006b0102418a98090c56020300e02a181129040b41400e8202418a980900a860012a21c2021129040906205430009510150881008c08046002489001848948205a0a007410120c54c048054301c2020080b0800c240061040230040a870880384101c201000a280142200083002090008240020a),
  (0x64c35294970a931c2424283808080808080ff, 0x23420028a001861308456200cc1181608c22b24400f80428911032180100e00030c200541ae082c41100f840011a160090800a280061800b110201c0006180103835c101458080f0192f008011a160090800618006180081c0201c000a280846207c0203e100190c090442011a118023300485802c0001860040e0100e00061880064001450046858024204038000c3000c30400a80028a021188100e0005140030c0058880468580242c0160000c30c10506080c8006403e1001f008800c20102676020978a000cd1000186564808a2c040f808c1181641808030380c814c014100248b5c08210298c0144000c3001245802820030c008d0920884400a8010262003090018404054d7020801450411402088435c106b81041f040945100028a145880a2c10078440643001e0301f008945100338410426002c4402342c0121600b00080a80650c0030c008d0b00484080700028a001860108c52f008b1044180232081390208c011a160090804099ae041001860040e001244208840824804120b5e003be00197c005bc0000c0389450200412000418008240020a),
  (0x64c35294970b131a2424283808080808080ff, 0x81046600a20801500780c0018603e01003a0801d020601c084250c105000618810460074100384420884104507c0a0700504104824a301650a03f0102946020300e1ae083f8003fa001ee100651800012440181400412000418008240020a),
  (0x64c35294970b15162424283808080808080ff, 0x186080012440180c00412000418008240020a),
  (0x64c35294970c960e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x64c35294970d150e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x64c35294a70a531c2424283808080808080ff, 0x5ec000e30409450200083002090008240020a),
  (0x64c35294a70a929c2424283808080808080ff, 0x20030820b20005140081c1002a000618402a238c025e4200190c1822804006108228020129bc0410030c02118800a2801038001860101537a0033d010004914f6002fa0003c80438c106089030441182202004120010480020c0020a),
  (0x64c35294a70b119c2424283808080808080ff, 0x568128818803e2002862033881820a000c31802421840a5140600ce0545028a00346e840475208ba9005d28002118802070005140202c20030820b2082182400611002a04114010094ee200fe0207f2002718040423100588800a28080702015100a1881a0a180288c014120860861028208a0040382003088054402862c0144600a0904304800c210450040253b8802dd40138c020058a000c300846200b11001450080b00030ccb3005341001ac200a9140310e61180815a20925100338802118800618016220030c60090800a286032204038001860048a80d0500028a00588b004840030c0202c146060e30118230200c0e0c20500124404058010a200850bf400379800be8001c608124a040d01800083002090008240020a),
  (0x64c35294a70b129a2424283808080808080ff, 0xc6010012440181400412000418008240020a),
  (0x64c35294a70b13192424283808080808080ff, 0x7e8005f60037a800bf0000c641000a280142200083002090008240020a),
  (0x64c35294a70b14962424283808080808080ff, 0x186080012440180c00412000418008240020a),
  (0x64c35294a70b15152424283808080808080ff, 0x18070608280541800186080150201a2082c20014501a84516014e09400c20530050420884fc040fe02044114010094fd000ff0007f2003cd200e09040ea010006180122200083002090008240020a),
  (0x64c35294a70c560e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c35294a70d148e2424283808080808080ff, 0x101c004120010480020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x64c35294c70a531a2424283808080808080ff, 0x7e8004d70407b800bd8006518000124401814004120010480020c0020a),
  (0x64c35294c70a919c2424283808080808080ff, 0x40061000c320019010098fc040fa8807c4405823020030c60090a7a021ea04103288008508108c4021420202a6f40077c0037d000ac8041440600ca040650400412000418008240020a),
  (0x64c35294c70a929a2424283808080808080ff, 0x2458022a80842501b0818228000e8120030800a28080700202a00186108b04608280804c082210048b004550304140842501b0818228000e8120030841108005140403801015000c3084582200546f8007f80020030ced100019c0a2803892602c93000360801b00982240c1104608808012440181400083002090008240020a),
  (0x64c35294c70a93192424283808080808080ff, 0xdf000df800000a2801422004120010480020c0020a),
  (0x64c35294c70a94962424283808080808080ff, 0x6182003281019440012440180c004120010480020c0020a),
  (0x64c35294c70b119a2424283808080808080ff, 0x1452045101c4a308021188a0071400683041400186300484028628a02402618004284021420202c02e41016a200b50205e80600908050c4821828a02408425013088800c240061001860080b15c080c014104026300504106820834804026041140208840202c0211885720980242010a100851000619dc200ae0040014530460594208ca300450060012440181400083002090008240020a),
  (0x64c35294c70c550e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c35294c70c948e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c35295170b150e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c36234370c961c2424283808080808080ff, 0x29b040400b00845104228803039490a0a581000607001245f6001b780000588800a294b0101808608023020309b0280d818002c060606043030400083002090008240020a),
  (0x64c36234370d151c2424283808080808080ff, 0x691103e082921200f808a68086c021000a280162200c0e02a050012454d020492810c04304011810184d81406c0c00606043030400083002090008240020a),
  (0x64c36234370d161a2424283808080808080ff, 0x264800e810018608094580248c01212405088212809860084510101a000a28400b00102c00816100184800c2070245381029c0403010c1004604061360501b0300181810c0c10012440181400083002090008240020a),
  (0x64c36234570c951c2424283808080808080ff, 0xb140018601b050ce8026720132108a920300e9020028a00248acf00167010b78000040e244039b03000742003a0801d00990280c8104640808606043030800083002090008240020a),
  (0x64c36234570c961a2424283808080808080ff, 0x6c10640a032041190202181810c0c20012440181400083002090008240020a),
  (0x64c36234570d151a2424283808080808080ff, 0x2005800186104b04303048a114698817b80414c0a08a1140c0c1040119f6001f7000c88073606000b82005c02640a032041190202181810c0c20012440181400083002090008240020a),
  (0x64c3624c670c931c2424283808080808080ff, 0xfa010fd800652444614180030c00588924609d7001af80055e000a305030702c9101146061d08040b81807c080060700d01800922a48183a104000a29a060207c10648823246011200c004120010480020c0020a),
  (0x64c3624c670c96162424283808080808080ff, 0xc01210141a0190606043008c42040e0800c301008c024301002c000a295700450221012180090880205818381144073ae00202058024222003092b20401b020580e03e013444100f00c183813a100840904a2602f9040fc8807ec0035f00074208689800012440180c004120010480020c0020a),
  (0x64c3624c670d131a2424283808080808080ff, 0x65a8000d6054c0300030c45a02003a0800514d030103e081d082192208c91804480300124401814004120010480020c0020a),
  (0x64c3624c670d15162424283808080808080ff, 0x1d700175600254c0b2a4111201cca901001860036040b01c078060c1c0815028e8402ab80453e002be0000f82074208289408012440180c004120010480020c0020a),
  (0x64c3624c670d190e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c36254370d131c2424283808080808080ff, 0xf808386805340201a0500d01806a11648810006180162200c0e01a030c102800922a6810648c0060a043050400083002090008240020a),
  (0x64c36254370d16162424283808080808080ff, 0x10018410182480a10422881c0c030510200582003082030420094040380422880360801b023040a10128b0051180282480a103814060a20800c2080c118407060d114e010c0144600a080360801b023040a10128920284800c2080c1080253d4802006182861102215208150404a23040a03814060a20800c2502a8601a401f0400f8408104c600a2300504026500030c006c08c2038709043825003814060a20400b03040a10128900184200941004a0422884012810184080c1240508108c5eb001a7004008162de0014e040182810c1410012440180c00412000418008240020a),
  (0x64c36254570c931c2424283808080808080ff, 0x3b2008c1a040680c762013210881f0080162200b14001450012452f800978085bc00060e04010389100e1b20801f04092302c9180640a03204119020200083002090008240020a),
  (0x64c36254570c96162424283808080808080ff, 0x5bc00060e052201c3641024980b24c0190280c8104640808012440180c004120010480020c0020a),
  (0x64c36254570d131a2424283808080808080ff, 0x40128800c2c8120008130c21200051420058000c30401286188004c3001a030084c5902401004a200308080d114228183814880701f04092302c9180186080c300990280c8104640808012440181400083002090008240020a),
  (0x64c36254570d15162424283808080808080ff, 0x36080051420058000c3040128006187560003e080d502190280c8104640808012440180c00412000418008240020a),
  (0x64c36254570d190e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c36254670c531c2424283808080808080ff, 0x20030b00504800c2080463310412460984222c01210040e0080c40406201026648823246011200c00083002090008240020a),
  (0x64c36254670c56162424283808080808080ff, 0x19888006180a0380621833108000a2990302b580802c071d4823eb001f7000dec0039c081ce400662011c6010012440180c00083002090008240020a),
  (0x64c36254670c929c2424283808080808080ff, 0x2084c00186000618016223880a1b201080944205901004a7d0205402a8c84223880a00588802c5004844024307d4006eb00175010be80000145001244718100081c1b20806003892302c9180608903044118220200083002090008240020a),
  (0x64c36254670c96152424283808080808080ff, 0x7d8005ee0037e000e5a001b2080006180122200083002090008240020a),
  (0x64c36254670d119c2424283808080808080ff, 0x248c08e30200181c3040a00248a9a0419230000083002090008240020a),
  (0x64c36254670d129a2424283808080808080ff, 0x10128800a2820582502a10201c364029cc220e71004c0150d20a00905488026008530080d0800c2010a600145040b05820c002034200308201180061841141289c0a244186188088026040e20048b0a0542304c1007410100e000514642411a4140120a91004c010a60101a100184618802025108160800a28400b051381608a0224418200940403800186140a8404068001860188a06003892302c9180608903044118220230c10186010012440181400083002090008240020a),
  (0x64c36254670d13192424283808080808080ff, 0x30048406828034061822800247001d0204038002488c1028410a204a28000c3020118800c208046002488100e0800c20203400813000c31802822005800248800c31840a203406324088821446141400e82734081246080030cc01410802519282192208c918044803000a280142200083002090008240020a),
  (0x64c36254670d14962424283808080808080ff, 0x10128904904a254002826600920c1140404a20112c001860801600a43035a08ba9402d6012608902005808025000c306bc010028a0290c040b08006181004a18228014860205841004a10128800c3008854071245bc007d60038e048510e0006c0840b208248230450001860c112001b020028a1002c0401280905c0602c00914100184800c20028a1002c04012800618012210101a02070402154081c1600a08c11400061830448006c0800a28400b01004a024170180b082482012284541200a0992005c8a8064401338c4040c0580122820030b9c4000030c38c4040032100184404a205218289500c114001b040030c040e0880944824820028a7b8004042a8824820028a009140801600215441241001450048a00c038200580201c000a28404a24124120030800c30024420203410128814860824820028a1002c1085451500c081c1600a08006181008ce7020329008e3008ca4101800e289408012440180c00412000418008240020a),
  (0x64c36254670d15152424283808080808080ff, 0x3d4803ea401350187a9007d48026a0303500a7c9007d4803ea401f90409aa083d4803ea401f90409aa080d4029f2401ea900801453ec003de001e6a007ca005af002eac0075208001860036040092235408614820006180122200083002090008240020a),
  (0x64c36254670d188e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c36254970d13162424283808080808080ff, 0x842a234422600a2304680d80a08384464180940a89040a82821818228060a08608843040a1402892088407840400610081310018408070082414880720e11190602306824102a000c3001b023080e1410c0c114060814280510c141080160104821004a36104060a043051003c1001e010012440180c00412000418008240020a),
  (0x64c36264370c931c2424283808080808080ff, 0x18028208146081a210018410182080c108026000c30d4502c910424050860a309014200f84648820a184450d02a4830033088100e0016280030c3211081f00830702b4810252408012440181c00b11000c300d0180b80c286812524080303949060b481068180a2441892304c9104021188020700416203406240508006180486002422600908c2c2129048b481068180a24419922084a0910105880d018009220483403205000c30090586423001ac1002c440f804491820211880061980242024300081301f041922020028a5a40432460061018002090020900020c0020a),
  (0x64c36264370c96162424283808080808080ff, 0x1802420102c600908040b004860024225a02804013010184080c101c070036056a0201838168880ade00000514c818125241129205a2208d1300488060012440180c004120010480020c0020a),
  (0x64c36264370d131a2424283808080808080ff, 0x8016020688c0144600a0800c300204c04aa85b02001e0a0923020102620030883140108a240061008d212028580248c01210101a1001840204c49181000c3040130005141004c0014508016010184080c12c9c0060e040f820b6010648c000124401814004120010480020c0020a),
  (0x64c36264370d15162424283808080808080ff, 0x16f00007c10249408012440180c004120010480020c0020a),
  (0x64c36264370d190e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c36264570c931a2424283808080808080ff, 0x6c10640a032041190202183010c1820012440181400083002090008240020a),
  (0x64c36264570c95162424283808080808080ff, 0xf5008fac004006196801867401640900036056b010a7c0003b0081d2056f0009100e6c18001d0800e82007402640a032041190202183010c1820012440180c00412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x64c36264670c531a2424283808080808080ff, 0x800c21034400741003a0400618062210241508314020098400610402312428892304c211101ac08092858024201026008130080c592208c9180448030012440181400083002090008240020a),
  (0x64c36264670c55162424283808080808080ff, 0x6221001450188440a8300540a012508040a802054020317381079c803ee001e7800dec000012440180c00083002090008240020a),
  (0x64c36264670c919c2424283808080808080ff, 0x690400083002090008240020a),
  (0x64c36264670c929a2424283808080808080ff, 0x36080012440181400412000418008240020a),
  (0x64c36264670c93192424283808080808080ff, 0x20030820704400b040061040233004840680c01026012113280c406b048b0300c1c100343892304034060320c0090c00030c0091c325100c2c21120480030c600908100e1922021800e5a00c100185802424006101218004099f4081c014160090882144094500030c08026009088800c24006101218004098cd82049182000c33005041008c034060024899282192208c918044803000a280142200083002090008240020a),
  (0x64c36264670c94962424283808080808080ff, 0x109304ca402b400c5a02422b0091500c9110c60090b4448082482c012421260a2b0091004c0028a64060b44091a20c0028260462100360801b02d112048016009088800c2424c14560122009800514c80c1688123441800504c08c42006c1003605a22409002c012110048a00244251301040e0b4418006d022044a200710801600061841241688122400b00a43006418006c08100e0800c2c01241002c109304a260208c421002c0207040a430202511c4033444100c8140661101b40803604800c20112c20920800c30408949002c1c6011d4c00a260208c421002c1948400c054052110290c0042a8118a0081c13290834409040894010aa032050148440a430d106000688b444812005851301200710207041188440061132280e2019a22080602a0330880da04404a200d81200308044b0824820030c102252400b07180475300289808231080ad100748800186104905a220800d8160092109144118a040061040e0944c05a20c040061001861049041038208c42132280042a8ca420040380201c0bb040927028ac0244013000a29f4081388061002c100185200580521860090880160800c2040385a0061948054d820b4018640c0b4440411884c01410014522a018903428a830456011840c522218d11201022522009805068052180281881906180242081c1046210801611004c0028a68882144c048248240061009108048a0903428a830456011840c522218513016889008112805068052180281881906082482081c10462130049180242200580201c1001840051402430009108090880030c3001c1012880a098110a8880260089601486082482c012120030804885a2240c012401211100185000c8012210201c144c0401b040018600186020704400b03880628980880944824820028a04023144c043001c65208689800012440180c00412000418008240020a),
  (0x64c36264670c95152424283808080808080ff, 0x1f2081d91407c4207e2403f5001fc800fcc007d28000e8400741003a0100061801222002090020900020c0020a),
  (0x64c36264670c988e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c36264670d119a2424283808080808080ff, 0x1246043001cb6010648c00012440181400083002090008240020a),
  (0x64c36264970c93162424283808080808080ff, 0x7804183010c1840012440180c004120010480020c0020a),
  (0x64c36264a70c53162424283808080808080ff, 0x92840384402031010188040997b00003c8201ec00012440180c004120010480020c0020a),
  (0x64c36264a70c92962424283808080808080ff, 0x121800908801b02bc808576002fa0005c8201800e28980b44c0182240c1104608808012440180c00412000418008240020a),
  (0x64c36264a70c93152424283808080808080ff, 0xc2844071428104614221080944600a8042310c007000a28041620030c0201c33c0820680c011a201a033004840484402430200309908a182304c110630118a04118404a2042310c185060039e904028442001860100e0800c202430008130046880680c0602a600a20401300484440061200308090c00204c00d8100248a3d0085c804c01417a420020129ba201df000fe800776003e94002e41001e4100061801222004120010480020c0020a),
  (0x64c36264a70d11962424283808080808080ff, 0x3f00238230464218249443f2002078220028a01e4080360579010be8005b0043046056c0201800e249408012440180c00083002090008240020a),
  (0x64c3628c670c960e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c3628c670d150e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c3628ca70d130e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c3628cc70c930e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x64c36294370d160e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c36294570c960e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c36294570d150e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c36294670d148e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c36294970d130e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x64c36294a70d128e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c36294c70d118e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x64c362a4370d150e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c32a34370d161c2424283808080808080ff, 0xc0038016220782003c0801e0200f00828281141410606043030400083002090008240020a),
  (0x70c32a34570c961c2424283808080808080ff, 0x6181400c0e00588802c50507020423101218180a840181c05828012110108c40162200b14141c08040b1f6001f98008014500124567800b78000040e299040926023000e02c060606043030800083002090008240020a),
  (0x70c32a34570d151c2424283808080808080ff, 0x81c00248a95021940a0c0051309410a0e04303040028a10025000c304058200c0e0822a002c4440582012a20341801a050040680081c52228295101940820030c65080b001454a81007c0802a051b0a06084620683001213002c440181c840581022c001244010384425104126000a28d8503ca10100588803039080b02045800248802070884a20824c00145138c0408462021314102a3000c40d06000b11041260080d0005140081c0024881f020d85036d280b6d00404a88d8503012a20101a002c440181c068300024881a060d85036d280b6d00420930c2510012a236140c04a880406800b110060701a0c0009220681836140db4a02db401012a21c12402093070510012a2009511b0a060254402034005888030380d060004910340c1b0a06da5016da00809510e092010498202c11c0641b0a06084620683001213002c440181c840581022c0012440103844251001451b0a07940820242600588803039080b02045800248802070884a20028a52a04015a200d4220242625028802c440181c06830002488080d1080b0c0051280d1184a809c602042314102a3000c40d06002034001450020700092207c0836140db4a02db4016c28180607300145080b0204580340c0012440103806830434282950200d42203c0c012133281400162200c0e034180080d0009228405860028940688c05426c281b69405b6802c25106c28180607300145080b0204580340c0012440103806830434282950200d42203c0c012133281400162200c0e034180080d0009228405860028940688c05426c281b69405b680202544382481c144004a88d850300c0e60028a10160408b006818002488020700d0608685052a0401a844078180242665028002c440181c068300101a001245080b0c0051280d1180a84d85036d280b6d00404a8870490202c11c064000c300484c2045802118804a88a0344382481016081a8459408200b1100186328405800a2a540803e0401f0100181c004910340a0150889024240061200308040a8507021818208023040118102880814159e0025f000c250207c101800706060430308002090020900020c0020a),
  (0x70c32a34570d161a2424283808080808080ff, 0x202c1240908606084009440061040a092845001d0400e1101213208151080b0c0051280d1124920926103824804126080b049024218182200308205042008c644a104126080b043020c400611002504011810288081417cc00524c10902420030c03812180a854984028381040a09802a8005141085c52610061450a03444a1110381402093040582481210c083100184102822004a24982000c30c05422838100816020504c01540028a0842e29308030a28501a2250888084c4507020702804126080b04902421810620030820504400944930400186180a8404068fb000d2608124c046001c181810c0c20012440181400083002090008240020a),
  (0x70c33234370c961c2424283808080808080ff, 0x264808451412280012440181c0423100588820929f0281f9100ad241184c2180062480a1200309001840205800c0e04125120284108a2824502003090018402058c424152428002c44406826130460028802071f80810824a00145184c8180062480a1008161001840486002422141c086061010182a485045248003038016280640a002ca001244010386130465041329201941022838160028860610006182004c00145080d04101821004652c08296020c26023000e02c060606043030400083002090008240020a),
  (0x70c33234370d151c2424283808080808080ff, 0x29a0409250228381180070606043030400083002090008240020a),
  (0x70c33234370d161a2424283808080808080ff, 0x605102008c04038008162001c090144c0051001862e6023248a0a60502003081c0a1f2081f9100fd800564e00507020845100145004c9001d0400e810018602296190902613081c1840084c5800a220348001862121280984406311041250090980406808451530281202840e04840061200308040b1e6201283810c0c20801302008c080c204060bce0036f000a702053808184c046001c181810c0c10012440181400083002090008240020a),
  (0x70c33234570c951c2424283808080808080ff, 0x3000e03a1001d0400e80428301141820606043030800083002090008240020a),
  (0x70c33234570c961a2424283808080808080ff, 0xd82028301141820012440181400083002090008240020a),
  (0x70c33234570d151a2424283808080808080ff, 0x6001c05c1002e010a0c0450608181810c0c20012440181400083002090008240020a),
  (0x70c3324c668c951c2424283808080808080ff, 0x11f80007c10289408020711c82018381140070c0c0460610004120010480020c0020a),
  (0x70c3324c668c961a2424283808080808080ff, 0x38980060e045001c303011818400124401814004120010480020c0020a),
  (0x70c3324c670c931c2424283808080808080ff, 0x400610058a0082c4009220081c41228140884800c202430008131001840204c0242203e0135080400514da0418058a000a280103882450281108040980204c400613c8c0350104016280028a0040e209140a04424006100813017030e941000b140040e209140a04420102620030801245a808250221080650207040234800b11000c3002c50800c20028a0201c0040980092205c0c6a0208100e02019450221040e09001840204c0049102e0612468096b0007c206a10081f00861620c005141228002c440030c00b1400145124611800a282450000c30020700092203406181823501040b81810951006072091400680c005940058a001244010384918418182080130103824918260028800a281008c183810402304092020482d420103e01060e04016220028a6d040e2561196300d40186120880d01831a223030400145002c440f804d40117c8807a64029230818381000c30020700092207c0847e001246040f8208b402140070c0c0460610004120010480020c0020a),
  (0x70c3324c670c96162424283808080808080ff, 0x1c4c005001c30301181840012440180c004120010480020c0020a),
  (0x70c3324c670d131a2424283808080808080ff, 0x10018408070100ca040e0804690a0442001860101a1001840204ca780875880460e0460608081c100813004098080704006118182080131a84104b58053c043ac4023070200e82001450201181008c1024808120bae0034f800af800248c081f0405001c303011818400124401814004120010480020c0020a),
  (0x70c3324c670d15162424283808080808080ff, 0x9034218381008150080d00030c0213115c033000c557008512880014512068430702040387d80069f0015f00007c1028940a2b0405001c30301181840012440180c004120010480020c0020a),
  (0x70c3324c670d190e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c33254664c561c2424283808080808080ff, 0x102c0221130808584022dd00282c07184c040c1420203102211308181840a0c20411c0210e00287000c6130100607019045bb0019dc005ec000192080c92000083002090008240020a),
  (0x70c33254668c551c2424283808080808080ff, 0x16300030c03090a92031840420081c010188080c402054f9040fcc006b70017b00000083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23115000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x70c33254668c561a2424283808080808080ff, 0x24a1030908006180c222a500c61010809284020580102c01018bb4403f2081f9800dec000012440181400083002090008240020a),
  (0x70c33254668c949c2424283808080808080ff, 0xc2602380441c0060e0018a250200083002090008240020a),
  (0x70c33254668c96192424283808080808080ff, 0x1001858414202aa10320a184c10c2602c005114007020704103880030c46222209140205823804401211020118800c20102c7c8204104c580062020b108160800618406823000e00740803828080680132400186238090208b006026412280801300484440061009942091400c8280030c000c3020704205823804410026009088800c20102c20030b08284055426130460028820704006188405441228040b04700884006100816100184020580030c0320a004c900c82806026412280207047009040061200308040b1da0410102c20030a091400c8283800c08160880d04006182004c20030b08284055426130460028820704006188405441228040b04700884006100816100184020580030c0320a30828405542613046002882070400618840544122801905020582380440081610018401d02013240320a018099048a0081c11c024100184800c20102c768104040b0800c2824500320a0e00302058220341001862091400c828081c11c0240040b0800c200e8110026003a0804844c20a101550984c11800a2081c100186210151048a006414081608e01104009802422200308100d0a55048245000741082544882a28e402101a080061804162081c1001862101518414202aa1081608e0110020582004c30982000c300c8284938241228100184800c202430012113001440030c9b40200248984c0470014f9040880253e4803f6001fd000fcc00596c01cb2007930047208000a280142200083002090008240020a),
  (0x70c33254670d119c2424283808080808080ff, 0x92302380421c0050e00194d02000083002090008240020a),
  (0x70c33254670d129a2424283808080808080ff, 0x9230238c021c0210e00287000c613014a60800124401814004120010480020c0020a),
  (0x70c33254670d13192424283808080808080ff, 0x140a8409450102c11c022020118800c201026200308100e1f20819440a610a08207101008c0540e03488b12104923804918262500b00144406823800c1c0050207040a81c49181040e0b12804068280030c45a0200d01800922081c4000c3140a8409450102c11c022080130800c24006100813040129f6001fd000fac00400a280142200083002090008240020a),
  (0x70c33254670d188e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c34654668b151c2424283808080808080ff, 0x81c04023080144400a21004a47e0027e0000d01800083002090008240020a),
  (0x70c34654670d160e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c34664664b151c2424283808080808080ff, 0x9280c70020802070400a2200510402323f0013f00000083002090008240020a),
  (0x70c34664668b151a2424283808080808080ff, 0x4fc000012440181400083002090008240020a),
  (0x70c34664670a931c2424283808080808080ff, 0x58a000c30c84829480c70020802070400a2200510402325f0013f00000083002090008240020a),
  (0x70c34664670b131a2424283808080808080ff, 0x9604801e03003c500601c523010c0070a1604921844918232108803a0801d020030c32120a5803040982e004104023020118400a29f8002d8820012440181400083002090008240020a),
  (0x70c34664670b15162424283808080808080ff, 0x4098220051100288201193f00028c82146c00012440180c004120010480020c0020a),
  (0x70c34664670c960e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c34664670d150e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c34a34570b151c2424283808080808080ff, 0x200d100248800a28016280030c209608c10194a8800814162120b8030527804b3c00280930c10180ad020049101e0500f0889449000b112518411094410498412c10c1640108c40051407c082512402093002544200d100145002c4494610c003152a040030386080c054a15ae000c16094086005422240908040a804058400610c0c1020504408a0100460040e2950400601c4a301034060606043030800412000418008240020a),
  (0x70c34a4c668b151c2424283808080808080ff, 0xa46020681401807144a040d018002090020900020c0020a),
  (0x70c34a4c670b131c2424283808080808080ff, 0x5b18052e082b7001a8022491840340c0006180103801026008d08100e00d0300081c52e08000c3117808abc0047e000030385080c0049100145350804923020300e29180aa50080d01800083002090008240020a),
  (0x70c34a4c670d160e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c34a54668b149c2424283808080808080ff, 0x2c88802c440030c00491476020c1a0800514ac40276020af3000824822840610228144a0807430c00510014501109940844a0430182050803445080c00491000c30164440f24041241200308048840b2220413100145002c4482482081c4000c30012445080ca0430400380048840405820450040230e300801038ac4100c007144a040f20807b000340600cc0406610004120010480020c0020a),
  (0x70c34a64368b151c2424283808080808080ff, 0x5090400412000418008240020a),
  (0x70c34a64370d160e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c34a64564b151c2424283808080808080ff, 0x52208060c043060800412000418008240020a),
  (0x70c34a64568b151a2424283808080808080ff, 0xb4600183010c1820012440181400412000418008240020a),
  (0x70c34a64570a931c2424283808080808080ff, 0x2de000005140049103e040020714c8200300e248c0860c043060800412000418008240020a),
  (0x70c34a64570b131a2424283808080808080ff, 0xb4600183010c1820012440181400412000418008240020a),
  (0x70c34a64570b15162424283808080808080ff, 0xb4600183010c1820012440180c00412000418008240020a),
  (0x70c34a64570c960e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c34a64570d150e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c34a64668a949c2424283808080808080ff, 0x5f4000020703001c513015620800ca0406510004120010480020c0020a),
  (0x70c34a64668b149a2424283808080808080ff, 0xa660003301019840012440181400412000418008240020a),
  (0x70c34a64668b15192424283808080808080ff, 0x3f4003bb001bd4005f80015ac01ad2005b30056208000a2801422004120010480020c0020a),
  (0x70c34a64670a531c2424283808080808080ff, 0x206882045004023040130800c20030c008d22810c05080c001860040e0100e01008c2044220030800a280204cf9040808130088a004442f980080248ad70017b0004918154a01060038a460200412000418008240020a),
  (0x70c34a64670a929c2424283808080808080ff, 0x248c0860038a2602004120010480020c0020a),
  (0x70c34a64670b119c2424283808080808080ff, 0x4038442133109040ad020308e29124148c2129060948500058a0020709204ca148170a008050c40181c410c1142032810c0408841034120030840d05408601004c400380811401008c00b11248c13000c4a46084908660018802c440162800186001860080b0040580403802118800a28040580028a0201c004288021424b3806a408948c1000d300081c00186194a058842218c0c708089246080030c00b11001453842040181c2840600248948c052d0201800e248c0a5a0200d01800412000418008240020a),
  (0x70c34a64670b129a2424283808080808080ff, 0xa660003301019820012440181400412000418008240020a),
  (0x70c34a64670b13192424283808080808080ff, 0xf5001ab50401d019ad200a4c11142031a520892304c48117e8007ec002923020300e2918081807001d020049102a070a1019c9820c4811248c1000619b6201df000fd8005246043001c523010d8033d6003ad4005b10454a01000a2801422004120010480020c0020a),
  (0x70c34a64670b14962424283808080808080ff, 0x5180403301019840012440180c004120010480020c0020a),
  (0x70c34a64670b15152424283808080808080ff, 0xf5040946c00803445080c0540a006c08207081008c204427c4207ea003f9001f9800ab58035a800b6600a5410146410006180122200083002090008240020a),
  (0x70c34a64670c560e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c34a64670d148e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c34a8cc68b150e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c35234370b151c2424283808080808080ff, 0x124a040601ca6810034060606043030400083002090008240020a),
  (0x70c35234570b151a2424283808080808080ff, 0x1192000c308258248121200308205050b880e8050182280c1018502282805124090860608800c220054040a08401180b8404812102e100603080405840061200308801502008c10046040a2020504020540300e251808170400b804181810c0c20012440181400083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x70c3524c668b151a2424283808080808080ff, 0x148c05588200300e2894080124401814004120010480020c0020a),
  (0x70c3524c670a931c2424283808080808080ff, 0x40061008d20a1140080700018600248aa501140068a900660018948a080051404231281109001840204c0030c080a6000c3002342502211002a004098800c24006101015000a281008c0804608124040905578008fc00248c080c038a450200083002090008240020a),
  (0x70c3524c670b131a2424283808080808080ff, 0x100ca28110800a280234204c3000813100184800c20202c00186040530a04420030c008d08207100986004038000c3080150800c240061008132a5100508a000e82001450201181008c1024808120bac403d7001fb000d5e002be000923020300e2918080124401814004120010480020c0020a),
  (0x70c3524c670b15162424283808080808080ff, 0x2894080c038a460228c10146010012440180c004120010480020c0020a),
  (0x70c3524c670c960e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c3524c670d150e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c35254368b151c2424283808080808080ff, 0x5928003406060a043050400083002090008240020a),
  (0x70c35254370b131c2424283808080808080ff, 0x1246040601ca681003406060a043050400083002090008240020a),
  (0x70c35254370d160e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c35254568b151a2424283808080808080ff, 0x102230a045001d0220054184073b0004218840780a00186020504a25805128260028880150102821004a37082144a040601c4a3015200a00061923804ec040760800012440181400083002090008240020a),
  (0x70c35254570a931c2424283808080808080ff, 0x25f0000092207c082914080c0389230200083002090008240020a),
  (0x70c35254570b131a2424283808080808080ff, 0x128c040601c491814a6080012440181400083002090008240020a),
  (0x70c35254570b15162424283808080808080ff, 0x543004063000618400a80028a0201c0040a8040580030c02a11040b20006180540a4aa2008314001b040202c1002a000618200944812108025100185ae041d72008802502051010282d7800cbe002de000a25020300e251808012440180c00412000418008240020a),
  (0x70c35254570c960e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c35254570d150e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c35254668a949c2424283808080808080ff, 0x2994000ca0406510004120010480020c0020a),
  (0x70c35254668b149a2424283808080808080ff, 0x2070406248040341002a000619c8202c0051462112b108082482400610091088054482482081c45201800cc100030c200542003080488404058a4050080253ea003758005128836280afa00050b021800e28940ab10407180403301019840012440181400412000418008240020a),
  (0x70c35254668b15192424283808080808080ff, 0x39a0400a81c18382000c32450280601c5128172008800c31588082840600248b6c803be001fb000edc0079a400b6500ac41028941000a280142200083002090008240020a),
  (0x70c35254670b119c2424283808080808080ff, 0x491810c007144a040d01800083002090008240020a),
  (0x70c35254670b129a2424283808080808080ff, 0x42980030c102c1208a08a1140400a81004a20030be810206610011210201c000a2808462001862815080448404058fa800fd8006eb0017d00038c020c0071246052982003301019820012440181400083002090008240020a),
  (0x70c35254670b13192424283808080808080ff, 0x1f6001b74005f800000a280142200083002090008240020a),
  (0x70c35254670b14962424283808080808080ff, 0x90342054a2018d1223089518400601c0198201a098a251028c81006c081a0398a0420521800910920684a2510031a2446112a3080519020442a006c081a0380a9440601c628108148600660801221010162ea0100d01cc502160018aea010a2510052180014512068402442040387d4006db0017d0001800e289408a30405180403301019840012440180c004120010480020c0020a),
  (0x70c35254670b15152424283808080808080ff, 0x951000c3000514512c0040e0860038a21820300e7d020440128800c24006101016144b0000618c092160018a10160208b0081c1081640801500a8300540a14228144b0010382102c802a18020704508a00030c02a0c003608410a228406002488801500a84466b0073500040b2000514012a17341006c0883001c51281018073e8102800c24006100815020119f6001fe000fd4004006180122200083002090008240020a),
  (0x70c35254670c560e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c35254670d148e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c35254968b131a2424283808080808080ff, 0x40061041208205300a844482210c105003a080204c40061000c3080150104821004a02a50928c214a8400030c008d0808ca000618411c152a20120884800c20824102a03015089480a0482210c141003a080030c2005420030820904200940202c7d8007ce00367800b780001807128c054a820182810c1440012440181400083002090008240020a),
  (0x70c35254968b15162424283808080808080ff, 0xb2500182810c1440012440180c00412000418008240020a),
  (0x70c35254968c960e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c35254970b13162424283808080808080ff, 0xb780050e0800c03894602182810c1440012440180c00412000418008240020a),
  (0x70c35254970d130e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c35264368b151a2424283808080808080ff, 0x1908820845102e03018c440f02849282600288805440030c1004c03c0635e002b2700a405008026000618400a8080c204060ade000ec208f61005b0082d8010a46020300e249408012440181400083002090008240020a),
  (0x70c35264370b131a2424283808080808080ff, 0x5bc002d8040a46020300e248c08012440181400083002090008240020a),
  (0x70c35264370b15162424283808080808080ff, 0x80150800c20542824050803604108a220054010160100e0800c20102a29184060e20005140030c03098a10944a42485230402a0c01502990882c00315b0042980c16c080078242492402092804642480a1200309001840405820c50042288401302009820054100a8964e000030c1004c000c308015010184080c15bc00060e056c0200300e249408012440180c004120010480020c0020a),
  (0x70c35264370c960e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c35264370d150e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c35264570c950e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c35264670c550e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c35264670c948e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c35264968c950e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c35264970c930e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c35264a68c550e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c35264a68c948e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c35264a70c530e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c35264a70c928e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c35264a70d118e2424283808080808080ff, 0x101c00083002090008240020a)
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

private def checkK (kA : Nat) : Bool :=
  let kD := kA - 1
  let kY := 5 - kA
  let kZ := 5 - kA
  (chooseList poolA kA).all fun pA =>
    if !(pA.elem 97) then true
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
private theorem checkK_2 : checkK 2 = true := by decide +kernel


set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (pA.elem 97) = true)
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
    (hfilt : ((filterPool poolA A).elem 97) = true) : False := by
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA2 h0in
  have hfilt : (filterPool poolA A).elem 97 = true := by
    apply List.elem_eq_true_of_mem
    refine List.mem_filter.mpr ⟨by decide, ?_⟩
    have h97 : ofMask 97 = ({0, 5, 6} : Finset (Fin 7)) := by decide +kernel
    simpa only [decide_eq_true_eq, h97] using h0in
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hA2]; exact checkK_2) hfilt

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 :=
  R38Unit21Proof.solve_all
