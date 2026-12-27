import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
  (0x70c52634370d161c2424283808080808080ff, 0x50502002090020900020c0020a),
  (0x70c52634570c961c2424283808080808080ff, 0x1418086060430308004120010480020c0020a),
  (0x70c52634570d151c2424283808080808080ff, 0x50602002090020900020c0020a),
  (0x70c52634570d161a2424283808080808080ff, 0x141808012440181400083002090008240020a),
  (0x70c52a34570c561c2424283808080808080ff, 0x2071849200081c01d82399201e2804b1c0878e002d7000e201407a01006070012440f41007b00141c08c0038005140621102c060606043030800083002090008240020a),
  (0x70c52a34570d149c2424283808080808080ff, 0x10d0a00568242830949019a48080782102d8081e805080b0500260340c0012440103800b1100783390141c80c0e44403094101484430304800700014508012800618202c1040a0802c50006180203400855014844005140081c43428184a080f022382480014501e8040f042024267221034908180844e444002d8080303800922202c100855080b040051461281292033490080484c8685032205391101c88106108a300153910400b6100112c00186002c440181c0049143428349100c2504078210014501e804a480cd2404280133910400b60200b11006070012440103805211400380606081028210046141c0816c100d048840581022c1400980d0300521800588860608800c48007000186080b04102826124830941184a0410498c042203418080b0408070800700290c016c200f220079040340601e4050d0a0d24400c0c10205042008c0028a05d80a2e404a480cd2404722080a0e040181c004910340a002c50005140081c0101a001245a48400030c309409400980245001221180070606043030800412000418008240020a),
  (0x70c52a34570d16192424283808080808080ff, 0x1090a25240669202012884c8814e440800740803829c888005b0820070860609000e01004610160800c3010282204580822a003a0401c14a4430720180084c410498202c1001860080d002744204580822a003a0401c14a4430720180084c40e0600824c101608120c40061802034722100e09200484c1045404126080b05140a2501a2240d0b910400b61007b0003c88212145c88048f8100251081c0c14886003b040109881c0c180844c043004126080b04090620030c0101a004e880d222104547222001288404262204586022801d0891d0225240645028bc5009ae80000e8138805004c840a038481a129203349100c8814e440202d80b9110004262204580822a30114001d0200e0a7221000ec1010498202c102418800c3004068013a21022c04115001d0200e0a522183900c0042620703004126080b04090620030c0101a39108070490024260822a020930405828a051280d1120685c882005b0803d8001e441090a2e440247c080128840e060a443001d820084c40e060c0422602180209304058204831001860080d002744069110822a39110009442021311022c3011400e8448e81129203228145e2804d7400007409c4028026420301c038060080d010498481a10101a000c30e2014070301016081a444208a8e4440025108084c4408b0c045003a1101d0191d0225240645028a28145a484007024722103491000681cf9040fca007c5009ae8007100a00990801245c80c005b080048e000c3149502e440203d8021098524828382480822a10038401d0438858009920128840e048602a1009d1349040a0344481a16920814068890342e440202d90016c200f6000791072030100385c8840e441060228011a8890342d24205220c00909801c1400e8169220016c21040a807b0003c88212145c88048f8100180e082344801c2202c17c820592a0402744e44100251081c090c05420030c38805004c85000e0fb0008c0c102050440094e406001d82016830094426440a72204004c84c0054400e10c0c12001c0400940030c10160820504a034400e81002488811600d222070280201c120684e2014382480822a14901840582d244072201016c200b6020790403c9001ec01c8880c04503881114901870490202c1690303490400f220e441072011016c200f600e406060228180a89000e0fb0008c0c10205042008ce4420008160a2e046001c181810c0c2000a280142200083002090008240020a),
  (0x70c5322c370c961c2424283808080808080ff, 0xc0c08c0c0460608004120010480020c0020a),
  (0x70c5322c370d151c2424283808080808080ff, 0x3030200083002090008240020a),
  (0x70c5322c370d161a2424283808080808080ff, 0x3030230301181820012440181400412000418008240020a),
  (0x70c53234370c561c2424283808080808080ff, 0x52c040a0e040f41007b00652400c0038005140621102c060606043030400083002090008240020a),
  (0x70c53234370d149c2424283808080808080ff, 0x14d02028381180070606043030400412000418008240020a),
  (0x70c53234370d16192424283808080808080ff, 0xa681100992301141808c008451101a0803a09000e04006201c9200e431b4900a790042428a981419090484058038120040b0303082004c0802302030810182080c1101a4002470104940059400186004c85ce800a68110121329e401909048cc1802510880d04104948007000992000c30040680702400816060610101822004c0024892028851702f70005381029c0406001c181810c0c1000a280142200083002090008240020a),
  (0x70c53234570c551c2424283808080808080ff, 0x6001c181810c0c20a0c045060800083002090008240020a),
  (0x70c53234570c561a2424283808080808080ff, 0x180070a0c0450608181810c0c20012440181400083002090008240020a),
  (0x70c53234570c949c2424283808080808080ff, 0x3000e0c0c08606105060228304612103090418480400083002090008240020a),
  (0x70c53234570c96192424283808080808080ff, 0xc003984840c2410612010a0c0450608181810c0c2000a280142200412000418008240020a),
  (0x70c53234570d149a2424283808080808080ff, 0x180070a0c0450608181810c0c20012440181400083002090008240020a),
  (0x70c53234570d15192424283808080808080ff, 0x18007060604303082830114182000a280142200083002090008240020a),
  (0x70c5324c568c951c2424283808080808080ff, 0x70600004120010480020c0020a),
  (0x70c5324c568c961a2424283808080808080ff, 0x1c1800012440181400083002090008240020a),
  (0x70c5324c570d131a2424283808080808080ff, 0x1c1800012440181400083002090008240020a),
  (0x70c5324c570d190e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c5324c664c561c2424283808080808080ff, 0x1200980162201324181820040b0010380028a49d800006195b008ed80000816018284307020102c010188cec018c9002800e0324101924060602303086221031104188804004120010480020c0020a),
  (0x70c5324c668c551c2424283808080808080ff, 0x660113090449004c06124030908092840030c0081c010188080c402054bd80080248ab7001db00018381140070c0c0460610004120010480020c0020a),
  (0x70c5324c668c561a2424283808080808080ff, 0x76c00060e045001c303011818400124401814004120010480020c0020a),
  (0x70c5324c668c949c2424283808080808080ff, 0x672000a003984840c2410612010c0c046061000083002090008240020a),
  (0x70c5324c668c96192424283808080808080ff, 0x339000307022800e61210309041848043030118184000a280142200083002090008240020a),
  (0x70c5324c670c531c2424283808080808080ff, 0x2588412c44018381031140188840162200b140014500c64512828c941002a07060e04088540622803110800a280162200c0e00248924088010380203101018804099928042800e248030c0c0460610004120010480020c0020a),
  (0x70c5324c670c56162424283808080808080ff, 0x10382301441002602011820482013210099201888400514029a1006888160380a038062117c82052068584822c24810c1c092009804942024a1008160040b004062f9800f6c003230085001c30301181840012440180c004120010480020c0020a),
  (0x70c5324c670c929c2424283808080808080ff, 0x207006322c640861030100189000e0c244010026040921f2081fb000a5203060e04606080081c1ad800100e00162200c0e008908012456b010001865cc806f6003f30010028a5ad000a003984840c2410612010c0c046061000083002090008240020a),
  (0x70c5324c670c96152424283808080808080ff, 0x1ea011f9100fe8007e60026b60035a08001452d6800307022800e6121030904184804303011818400061801222004120010480020c0020a),
  (0x70c5324c670d119c2424283808080808080ff, 0x20340201c0084c40d01804231040e0904309000e000b1418182040904204820804600588800a280030c068300058881a0c00051404038000c30080d002144010a11c1c00084c40807002034300171242189004c011260091530110810382410c21818210018820482080467d0207ec003f48014a40628940944a09948200028a0201c004499829204918260a4101a0600103800186005888ab413252224908603488b052094d010031910340a0020700030c6002e25203144a04a2504ca41000915000a28923044a4062401330524182904011260340c0020700030c00b11156827990814d040068300c1c0b990814d040ca4200c1c080909808854c04220085100428555808e6c005760000303800922a6810140070c0c0460610004120010480020c0020a),
  (0x70c5324c670d129a2424283808080808080ff, 0x3e2103d5080f9040fd8007e6003cd800ee80062608060e045001c303011818400124401814004120010480020c0020a),
  (0x70c5324c670d13192424283808080808080ff, 0xcb4000c1c08a00389200c3030118184000a2801422004120010480020c0020a),
  (0x70c5324c670d14962424283808080808080ff, 0x65600060e045001c30301181840012440180c00083002090008240020a),
  (0x70c5324c670d15152424283808080808080ff, 0x39c0800a8300540a006c0801245ce800ef00062a10060e045001c303011818400061801222004120010480020c0020a),
  (0x70c5324c670d188e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c53254668c549c2424283808080808080ff, 0x10aa00145000c300103800c0e00248b310080c242032110091080ec040f24000186019088042a80051401228410288207102058238044100262081441008c8205161208b31041980c030c0a006073011409004c024a214007080d04406880028a040e20e011040098820510402301e48002442010aa52c8229e400a21440590c01d8081e4100f220001860040e00ec040760203b0103c82000c300770200c0e00248b310080c22203b010060712009804960c043060211001244080680792003c808006180c2220482c009140080c40f600004120010480020c0020a),
  (0x70c53254668c56192424283808080808080ff, 0x24a20018608013020094400e12620300382801d02cc44041028840b04027445900a030d11400a98414284054040e0880d0470088024a210026020119040a20501c02c8601e41002058cc402008160184840030c0790824013100385080a80091c081608e0110049442004c040230184500061848026200708e0030103822034120031041161808a000e8176a003b4080b2044ad9008125129e400027445900a2801530828410382081c403c842101502058238044012510801301008c0790400816015038009228205101251000c30400981004a2007093101801c1400e816622020814420582013a22c805018688a0054c20a14202a0207044068238044012510801301008c820510280e0164300f2080102c000c301e44198804061110081600a884f200403b01008160080c5fa0007904003d80000a280142200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20220000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x70c53254670d12992424283808080808080ff, 0x6586012430996900fa0404a20c32910007602102c11c022003829090a2491824a20c35110060614183820048e1001880061894c810c6c129c8814c03038450248e0151029a888003b04252033290080f41007a0165220100385808c000e82200310825447038038918081608e003070014081c102d8081807001238102c1000c3000c3010382400621c0220e00307000c010a62a20512901801d0200e0a6522000ec05040a80601c025108e246070610400e100853002470205823800c1c0051001880061804a282815132904092144d444001d8232910001d024a406240133510419480405b01030160048b006222010a6025140e0030406823800a040e08207100030c0030c0188a21214528830079010c1c12081500484c0442a602110e011001d0200e0a08160940a8892304ca0500048e10018800618081c12485132910007602010a601888a12144923049441801d80a081500484c0442a60211003a0401c14d44400c1c10e011020582d406065208120098062280091c000c310018800618490a26a220329008108a80804601d8201e8040f410ca4400085300c45001238c045000740b290809004c102c11c0060e00281038205b01030160128a00224801121424288a107092304383086a03001e404094425440a6a20400ec049480c4a41465202003a0401c1400e810422a3bc0029210c102c11c0060e002892144031140048e1001887008420341007051001881008c80070000c3002470094425440a6a2043291000760238042101a0803a08800c408046400380006180123804a210300e0080d0801c20030c008908100e1cf001491c02a205351100108a803b040300e001650801c24a4066520101e8200760207b0065220301141808c000e82200310825440945007a0803016329100307043838020070920098108a8081c4009161400a9808a0c046000741100189000e0800700251408254408070a78101c006080d0470014081c1181851400a9940a08205400741040b0470014380065302800ec04205823804400741212144a8814d440801d80929018606141838228015129051948084802601c863511000b610a605018185060e09a80c005b0841830840b047008800e82424288c0c2830704d406003c808110a9060c22841c084688110a8801c200e0a081608e0030921825440a6a2010180700b61007901530280a04399488003b012520312905194808480260048e1246080030c40062248e0151029a8880400e1040e20024709480cca4020300e01e8200760207b0065220021151808a0c04600074120c1845083805b086a0300423449480c03b010300e0110a8801c20091c2a2053510094b402a1b014520a32904001d0408454418308a1070211a25440a6a201129018940a805b08007410211509004c0790403c808110a94c0a003b014102a350180a0054108d1007413511000b6020602c248511246080030c2095104023040b04700183800a040e0a1214450838108d1248c10e0c21a80c00790100853012884a881403b012520312905001c1408454081608e003070014490a26a204329010801c20091c200310128a0062280091c280151003840622800e8240038301141000e0502a20048e1400a8801c200e8240038301140a0544490a20188a0a003810382081c4000c33510801008c102c120070803a09808a05002a0048e2001c0012380403860228100384a8814d440252d009400a801238c04500201c1003849480cca40203d0401e8054b402820545300a00247008070c045020070951029a8804a5a0151c82021150012380403860228100384a8814d4402248c1021150012380403860228100384a8814d440203c82016c04103820091c0201c301140801c25440a6a201296804a00540091c602280100e0801c24a4066520101e8200f402a5a014102a298050012380403860228100384a8814d440252d00a8e410108a80091c0201c301140801c25440a6a201124608108a80091c0201c301140801c25440a6a20101e4100b602380c120070803a09808a05002a0048e2001c0012380403860228100384a8814d440252d009400a801238c04500201c1003849480cca40203d0401e8054b402820545300a00247008070c045020070951029a8804a5a0151c82021150012380403860228100384a8814d4402248c1021150012380403860228100384a8814d440203c82016c04103823038140038124288012385002a20070803a09000e0c04502815112428810382081c4000c3351080700880804640038000619094823841400687124608a8814d44086503012901994880ca4106520200ec040721805b080c1c1040b04700883800c280151003840030c400624003800247040682a78101c003151028940a82800e6503012901801c144a4440300e00c450094420091c1c0222001c01008cca0600300e00c450094420091c4003800061820584203411c0220e00307000c102c153d0035102194808400e1025140080d000618848514a20c002470211a2491820c1c10e011001d04102c16a2102290519482004a2860230100188040680030c040e0b290800f02207a01000c301e4040484c0442a6021100449002242e780080248880130801c20442a1c00528e104a8814d440253c2032d201288308a41400705003a05948802004c08160b0118006b0205b016a22004116002458c046000186003a049480cca40265220016c05080b01045800916000c3001d02ca40465003301089450a2c04601c68806360871228491820c1c110038410382380441c4888110a8801c25440a6a20129814070830944184520a003a0401c14ca440081608e012071222303810c0070e0019090a22841c248c101e404094425440a6a20412901801d0200e0a652200e0c20801c2820540048e040b04700903800c1c005000c3009450502a26520812428806222c046010026040b0401c14848514a20c2290500f2020242602215301089808c018d11248c10801301038218381281513290409214403114025140044900224203b01424289246092883003b012520332901001d0200e0a6a2200c0e0460614183820048e000c312990218d8253910298060708a0491c02a205351100076084a4066520101e8200f402ca44020070b0118001d04209511c0e00e246070014081c142428a510611482800e0a00740b51100024580030c100260801302058294c810c6c129c8814c03038450248e0151029a888003b04001861290199480407a0803d00b29100801c2c0460081608e0120712223038153028210984708284918203d0092901994808183824202c1003842058238048101a0b511000123838044007410636094b402a601853408803a09090a2ca40253028124609a888018382104a8af20427000c2004c08160803829090a2944184520a01e8040484c0442a60211063445f8080491826a220080130103821838102514012884a0544ca4102485100c45040098102c100705212145288308a41403d0080909808854c04220c688bf010092304d44401002602070430702502a2652081242880622804a28008920044840b6020601c100262532054e440a60181c228124700a8814d444001d82000c309480cca40203d0401ec000f402400e1602300128840c038ca4400074108254470380380481c006080d0470014081c102d8095102892302490864a20c22905001c1400e816522000ec1070282303841c1820128a0103820030c1c0220e0030406823800600853004298094503804810026020704022480112128151329040921448115165201016c040c0580122c01888804298094500030c0089200c4500030c203480101a080131090a22841c248c10e0c21a80c00790102510951029a881003b01252031290519480800e8100705003a04108a8ef000a0070840b04700903800c1c0051242889210c031140048e2001c000618011210201c39e0029480c07910240130180b1808a00242601888800c3006228010a61c02400061840098c0450602181400a8040680030c0201c000618412a204a281c0240e0030406823800a040e0b510209480cca40402d82016c040f600183820301621016001c1410458009161400a840098108d103c80951028703023030a0c1c10180b0a0054848512a205100384211a23818118185060e09a80c005b08418309290180c0580091c6834125382129d00fa04053d0022905001d040845410026000c3040098102c1248c1000618406900030c420343510099488003b016520100061840098081c1650030024700761003b011c0c08c0c280c0588205408160800c31080d0c04224242886360830704d40601002602070492304d4440000c3016c0408854ab900d7c00729040211a205b012a205351021948201838200741041160a00540122c10026042344703023030a0c1c1350181940a0ca060007413511000b6108306101d80a08151a80c05002a08468803a09a888005b0103016080130006182004c0816092460840098081c108468816c04a8814183822801512460801d04102c1040e0880131060c2490864a20c329100076024a40665202120099a88200122c0018600165006a0c490614520a328089940c0ca4202401306364194820183826a03008013010382491826a2200006180b6020442a2485100ec100c0380059420070821150103820091c252033290080f41003b0103d80329101808c0102c1652201400a80245810458081608e01200030c203416522008498594880c04600816080061808854102c1000c3080d0400618104581c024000618103820030c101a0b50181288305440a6a2100e24454f008d440203c82016c05948805002a009160411602058238048000c3080d0594880212616522000ec100c0380122c002ca10038440682380485c408e980a1148284a4066520100ec0407608ca44060230040b040030c0442a08160800618406820030c03d8008013179021ca44010026040b0594880480264102a021150400982004c08160800c302058200186101a0841160700902004c00916000c3000b28ca44010930b2910040098102c14a44880ec1002458a390452d00a980a09480cca4020301600ec0594880480264102a021150400982004c08160924700a8814d444003d04060e087061038380081608e01207060278060650302290514b402a6028252033290080c05803b0100186040b04700902004c000c3080d059488003b01252033290109004c0122c001860016500f6002004c08160880d05a88800018602d808110a892144b6810da6087510409004c400e14102a021151808a0102c1100260034380061849182000c328e404076022004c0816080061840682ca44001d80819038a8814480264102a018070801c20845400853301141808c0102c110026002470006180442a6a2010d680601d04848514520a124288211a205b012a20535102194820303811c180803828208b00122c280150e012040098ca06001d80a08150072184802620070b2908070610ca4102801504234401d04d444002d8420c18450838108d102215100384921825440a6a2010180700b610079015302800ec049480c4a41465202003a08108a8480260048e080130006182004c081609246080030c209511400700ec100c038400e10422a020704012384a406000c33290080f41003b0103d80329101808c0102c115c824e0110572092004c55c806be0039482000d0e248c101e404a8814d440865030229050307045002a65208002470700883800c08160800c3040682ca44015c827290419488084058280150411601038238048009163011414c0a00122c42130b2818006a0c5440a248c0a2905194820183826a030040b05a8880840681c024080d049004c842612a2052101a001a1c183826a03022905194820ca06001a83124609a88803800c08160880d0400618ca44000916301140006182126101a83124304024588a414252033290094c0c0842612a205329040307048406828015003438923043800c08160880d05a88800790103c820ae41394820ca44060228124304a88148a41465208060e08205821045828015124605080b038048101a0920099084c23841425203120098921825440a248c122905194820183826a030351101080d0102c11c024080d0402458842611c20a003438a8814d4408252031290519480818382240131400a892182491826a2200e0030205822034100186298180024588426100687151029a88104a40665208329010307044802628015124304923043800c08160880d05a88800790103c8208f412473032004c01d80924700a8814d44400422a00ec1070018081c10048e1290199480407a0165220301140424c2084541c02200343806a0c491822a205351021148280390c0c1c11400a801238380441c006040b05a88802034155c806be00394820ca4400c1c1208150108a85002a60228020704700882034165220060e0870610383014102a021150a0054c04501c02200343806a0c5440a6a204328181148281838228015329040700883800c08160b2910007218203410048e329101040a808454602280207047008820341248c112009994880480264102a021151808a03804410930924700a8814d444003d040e0c201038238044101a0860e08f00c0ca0604520a296805801a2a602825203329008076020122c12d40c0d4189218203b04009162290509480cca40253028210984a8814ca4100c1c12101a0a005400d0e248c10e003020582203416a2200801300b6020602c252030207100760807b0003d008180b194880ca4042401330114070018081c1101a0b50180705805002a1c18232904194044ca0604202c040b040030c203416022812009857209ca4402401330114070018081c1101a08e0121948804802660228080d04700903800c248c0951029a880405b0403016016c05948804802660228298141084c2490c102d80951029a88104a40665202120099948203830408160841160a0054491821c02400061840682a605042130924304a881449182252033290109004cca4101c182350181080b0102c11c02400061840682d444002d808180b047a0903b04100260048b0006180059424860a101a020582380481002600343806a0c8a414252033290080484ca6050248c132904030704d4060101a0b511000030c05b010221512428801d04d440865220129019948080602c03c82016c040f60018382022152101a0a00543804810026002470a8814a5a0153d0000d41830704d4060252033290094c0a08a4146a22028a144801c2102c11c024080131060c205b08530283291009480c0601c0048e151028a88144a4061c060818070801c200e0a0422a00247020582380481c0060110a953403a7a004520a3510080b6020030c55c806be0039482003506248608048b1148284a40665201298141084c2102c100741212144a8890079012a2053510219482018382280150e012040098830611420e04234401d04102c11c006124304a8814d4402252031290519480805b082401301e4100f202a60506522000d418921828a41465208060e09a80c04a406652012101a14c0a0d444051428816c214c0a0ca4402520312009801238c00d15300a124304a8814d440202d808e0030205822004c0018600ec04921825440a42034040b04700902004c00687003a09090a2035064520a32904030704d4060252033290094c0a0d444002d808180b1450a2102c11c024080131060c205b0800186151029a8804ca40403c820180b00f2020442a53028329041940c0ca44001d808090989214449182000c30825447000c491c02a205351100108a803b0403d04329100801c2c04500074108254470018203411c00502070406a0c490c12a2051246051482818382420340e0030406823800608160803a09090a2d44106a030100385a88802004c104a8a9806050838d406008468a08150024580059465208328180801c200e826522001e82092380380481c006080d0470014491812a2050006180b602010a6002ca0c00387001420341000c30801302058296c10c2130803a09090a2d44106a0303511000c81c2004c2486092418406a0c491816a2200e0608706045440a28015329040700143800652d00a8e4114f01005b0103c0601e82000b28a6c10f32083d9001ce041ef000904a8a9806050838d406008468b28141940c0400e100741329101040a807a08248e0020710700182004c101a08e0028923025440a000c3016c040c0382004c2486092418406a0c491816a2200e0608706045440a28015329040700143800652d00a8e4114f01005b0103c0601e82007218005940048e000c31a80c0382c01c182210160801c25002a081608e00304009800186101a08e0019a8820ca06065208016c04076080602c0091630114000618031142520310038410382380441c0060e0018a05448a414252033290409214400594040e210038401d04ca44003c0601e82092380380481c006080d0470014491812a20512901808854a7900000c312428800b28ca42055c8052901947208a780802d8081e0300f4100390c0048e00c4500484cca40201888a1214450838108d1248c10e0c21a80c00790102510951029a881003b0125203129050801c200e0a0422a040b04700903800c1c0051242889210cca4040188a0024700061804a28400380801302058200e824003821214492304ca41002514060e09a8840ca4406521001e0440f4020018603c8080909808854c042200892004485cf0010049108025000a2801422004120010480020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 36165000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x70c54634570b151c2424283808080808080ff, 0x568803e040108c4005140081c002488030380a814012a8001450100e00205400491006070080b18a84028b01034060606043030800083002090008240020a),
  (0x70c5464c668b151c2424283808080808080ff, 0xc08440d028100ca001450020700061808046040230801441008c1024808120803038009228fc0067c000c2c040d018004120010480020c0020a),
  (0x70c5464c670b131c2424283808080808080ff, 0x6073810440601c06818000c30020700181c0049118580ad004400514b420164a0101a0309200c004120010480020c0020a),
  (0x70c5464c670d160e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c54654668b149c2424283808080808080ff, 0x20701008c20051100288401280f20807b000340600cc0406610004120010480020c0020a),
  (0x70c54664368b151c2424283808080808080ff, 0x824a0040e0401300051400b11000c325a010501222005104060ba1101d090000c0e034060a120850902002090020900020c0020a),
  (0x70c54664370d160e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c54664564b151c2424283808080808080ff, 0xe2c0188840c441062201060c043060800412000418008240020a),
  (0x70c54664568b151a2424283808080808080ff, 0x35e00183804183010c1820012440181400083002090008240020a),
  (0x70c54664570a931c2424283808080808080ff, 0x1c580060c043060800083002090008240020a),
  (0x70c54664570b131a2424283808080808080ff, 0x35e00189820183010c1820012440181400083002090008240020a),
  (0x70c54664570b15162424283808080808080ff, 0x35e0000f8100540a0101631508051302183010c1820012440180c00083002090008240020a),
  (0x70c54664570c960e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x70c54664570d150e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x70c54664662b151c2424283808080808080ff, 0x9280c722083912014802200083002090008240020a),
  (0x70c54664664b149c2424283808080808080ff, 0x6149002834099243111000624840062500188048854006200b146203000cc10009220028a20031004884040580081c100288801441008c33b003624139120188840c44106220100cc040661000083002090008240020a),
  (0x70c54664668a949c2424283808080808080ff, 0xc2c040181ce04112d0030020703001cb5810566087f01037b001be800cf40227b001bd00035b005ac8000ca040651000083002090008240020a),
  (0x70c54664668b149a2424283808080808080ff, 0x6f40006003850b0203301019840012440181400083002090008240020a),
  (0x70c54664668b15192424283808080808080ff, 0x37c000b60041800e18580800a280142200083002090008240020a),
  (0x70c54664670a531c2424283808080808080ff, 0x5032230b040058a000c3112828c94100c0070c2c040181c4904200248802070400a220051040233da003ee0010028a5b5003250089200c00083002090008240020a),
  (0x70c54664670a929c2424283808080808080ff, 0x18c8040482c50018a101a00c8140423120070802c4401628081c2000c3004484800c4c0442001451243080906805a2102c18881309400620030c632043190418c0c00028a00588803038800c4081c2000c301902802242004910040e080144400a2080465cc806f6003f3001bb8009ad802d68018c84000083002090008240020a),
  (0x70c54664670b119c2424283808080808080ff, 0x81c220861000c300030c081c2208608006180162200c0e70a00b2101801628c04420040e080144400a20804676a00785009484220028a4b4043852000d01800083002090008240020a),
  (0x70c54664670b129a2424283808080808080ff, 0x3e2103f2081f9800fd80077a0018982003301019820012440181400412000418008240020a),
  (0x70c54664670b13192424283808080808080ff, 0x40e1000c300030c2819144a0a325040009220601c24821082904400a2200510402335c081be0005b0020c0070c2c0549022c940224803000a280142200083002090008240020a),
  (0x70c54664670b14962424283808080808080ff, 0x10260880144400a2080467a8207e4103eb001f8840fc6007ea003bd000e8c80646010a320851b0003301019840012440180c00083002090008240020a),
  (0x70c54664670b15152424283808080808080ff, 0x61602c54200d80616c0203001c28981146c00006180122200083002090008240020a),
  (0x70c54664670c560e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c54664670d148e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c54a34570b149c2424283808080808080ff, 0xf4100680c0c0c0860611c0880e04107020100cc040661000412000418008240020a),
  (0x70c54a4c568b151c2424283808080808080ff, 0x3060200083002090008240020a),
  (0x70c54a4c570d160e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c54a4c668b149c2424283808080808080ff, 0x7620001a030066020330870220381041c080400412000418008240020a),
  (0x70c54a4c670b129c2424283808080808080ff, 0x40e32d012b600ca9490434240a064406704491064ac209d0a089401c742814560a0c1a08307049581102d089244180d03005a110058880207001038200d1006070a10181008c102410024880061937201db800cfc00400a292f40007a0803d8001a030066020330470220381041c080400412000418008240020a),
  (0x70c54a64368b149c2424283808080808080ff, 0x50904002090020900020c0020a),
  (0x70c54a64564b149c2424283808080808080ff, 0x1c8800002090020900020c0020a),
  (0x70c54a64568a949c2424283808080808080ff, 0x40e0012456d800f68000ec82076c000030c9d90070220381041c08040328101944060c0430608002090020900020c0020a),
  (0x70c54a64568b149a2424283808080808080ff, 0x36600182480c182060c040660203308040a0840131c0880e0410702010012440181400412000418008240020a),
  (0x70c54a64568b15192424283808080808080ff, 0x12a20081501a445488280601c700302001c0046420300e00950804a8808068bd800fe400460d0001d02004917aa003dc0000030c9e9000c180860c11c0880e041070201000a2801422002090020900020c0020a),
  (0x70c54a64570a531c2424283808080808080ff, 0x2221011108040980d610183084b504000a2801038001864dc8067e00377001004915ae003d6001c0880e041070201060c043060800412000418008240020a),
  (0x70c54a64570a929c2424283808080808080ff, 0x399000306021830470220381041c080400412000418008240020a),
  (0x70c54a64570b119c2424283808080808080ff, 0x30a4101a030306021830470220381041c080400412000418008240020a),
  (0x70c54a64570b129a2424283808080808080ff, 0xe4c000c12402050420098e04407020838100806602183010c1820012440181400412000418008240020a),
  (0x70c54a64570b13192424283808080808080ff, 0x300e1003840945004a210048e3801800030c400620119080c039ea08006b080c184185018801c2011a270030000618800c41004c008132580c0923041838232205391020415821a260142c0808c8402868048310300e00c038921c0490a40048e2001c00204c614060358410038430610e006000a1a002471000e00102630a0301ac20801c2011a101807301285080b00143401807008c840234201026200709850180d602a4c1102650818071828480691170240a10161000e00143402418818070046420300e008d08046900204ce14047c42066a411356000018600a1a0024700906280070008131850180d6020601c0180710038430610182487c82071d081c0840d7020080260100e1fa0011834000740801245ea800f70000c180860c11c0880e041070201000a280142200412000418008240020a),
  (0x70c54a64570b14962424283808080808080ff, 0x200980814470220381041c080403301019840012440180c00412000418008240020a),
  (0x70c54a64570b15152424283808080808080ff, 0xe54000c180860c11c0880e04107020100061801222002090020900020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x70c54a64570c560e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c54a64570d148e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x70c54a64668b14992424283808080808080ff, 0xec40070220381041c08040330101984000a280142200412000418008240020a),
  (0x70c54a64670a529c2424283808080808080ff, 0x330170220381041c080400412000418008240020a),
  (0x70c54a64670b12992424283808080808080ff, 0x2121449238013144040e080247009442200d11420a003a0401c144006240038040d0450b0400186322053910203001c490e020070b8018002242e006070210003a041008c004911420335c0820030c939044bc0201e880022420202c200310a1609c00c0048314003810018801a1c20ac1000c3191029c8810103410c007124380801c2e0060081a4004485c00c001121010160a101820098df000ebc0065e8000f41007b0070220381041c08040330101982000a280142200412000418008240020a),
  (0x70c54a64670b14952424283808080808080ff, 0x10a0a205681098a20148440670496050352051f8020500a800d81002488a1019c01825a00c3220532270148830289c0081a086003810382081c22d003104b083060c6440a642120a230451b0048026006c0820704b4018e00c17202404c921c0840850610300e00ce08ae411052185bc007d600390848288c102818b81081000e0480262d006191029c018213248146c021016001b024a00e0300e00c6880a062e0420400380e0160c8814480267006084c92051b0084058006c0840d043001c288c1040e12de003eb0010312401906020708401a29782000910b801800660801221010160a1018200980028a4bd0001ec000f41028c8270220381041c080403301019840006180122200412000418008240020a),
  (0x70c54a8cc68b148e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x70c5522c370b151c2424283808080808080ff, 0x3030200083002090008240020a),
  (0x70c55234370b149c2424283808080808080ff, 0x1e8200d01803301019840606043030400412000418008240020a),
  (0x70c55234570a949c2424283808080808080ff, 0x81c140888603080103810046200312001c00a422032821458081d82070a0800c0e18203019028102820122100248bc11018c840181810c0c200ca040651000412000418008240020a),
  (0x70c55234570b149a2424283808080808080ff, 0xfa040f94203cb001ed000c4c10782200606043030803301019840012440181400412000418008240020a),
  (0x70c55234570b15192424283808080808080ff, 0xa04503018408141080232001c00254404a2102a0c01502850222180c2040a0840119000e004038009510c10506080c0202c010160040a850222180c2080232001c008070012a2145808e14100944205e0802a0c0150286082830406040a0803a04040580102a140888603082008c80070009510a2c0470a0804a2102f040150286080c0814100248bc11018a840181810c0c2000a280142200083002090008240020a),
  (0x70c5524c368b151c2424283808080808080ff, 0x30502004120010480020c0020a),
  (0x70c5524c370b131c2424283808080808080ff, 0x30502004120010480020c0020a),
  (0x70c5524c370d160e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c5524c568b151a2424283808080808080ff, 0xc18080124401814004120010480020c0020a),
  (0x70c5524c570a931c2424283808080808080ff, 0x3060200083002090008240020a),
  (0x70c5524c570b131a2424283808080808080ff, 0xc18080124401814004120010480020c0020a),
  (0x70c5524c570b15162424283808080808080ff, 0xc1808012440180c004120010480020c0020a),
  (0x70c5524c570c960e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c5524c570d150e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c5524c668a949c2424283808080808080ff, 0x7620000ca0406510004120010480020c0020a),
  (0x70c5524c668b149a2424283808080808080ff, 0x1d880003301019840012440181400412000418008240020a),
  (0x70c5524c668b15192424283808080808080ff, 0x76200000a2801422004120010480020c0020a),
  (0x70c5524c670a531c2424283808080808080ff, 0x3a50009200c004120010480020c0020a),
  (0x70c5524c670a929c2424283808080808080ff, 0x102410058c019060400a880070001450409041008c0640a00186002c501038404038001860409041008c80070000c30080a8040548007000145040904800c400491008920044853f001bb800edc00719081d0880004120010480020c0020a),
  (0x70c5524c670b119c2424283808080808080ff, 0x1490a0410c2100a8b5c102612225b0822d8c006ce0050b0800f84019c20006180ad020338100248804284402a20122a0058a001650508280081c00248a001c0800c406828000c300428404058f6800801450c2c040181c28406001860409040214204038002488a1018402a206828000c3004284040580028a08120820119f6001df000d34083a11000d018004120010480020c0020a),
  (0x70c5524c670b129a2424283808080808080ff, 0x741000618400a80028a04023040921d0880033010198200124401814004120010480020c0020a),
  (0x70c5524c670b13192424283808080808080ff, 0xe940024803000a2801422004120010480020c0020a),
  (0x70c5524c670b14962424283808080808080ff, 0x7460000cc040661028c10146010012440180c00083002090008240020a),
  (0x70c5524c670b15152424283808080808080ff, 0x2101609004c400e10050e004a88410a2284061420a01506010382800700014502070800618102414202c120098801c200a1c009510821445080c2841402a0c020704006182005440038000a28204820804602a05020708800c410241040230100e1000e0e806002a0c01502800618081c2001860409041008c0403840038004a880051430b011420a0a101804058c5408742083a1010519200300e24013002871080b0400e100951015060103820102a400380207080061806a110c1c0860e098a0c0e8404742080a32400601c2841474030004a880a8300102a400380201180051430b01104a08a10180a8141024100248b15021d0820e84041464800c0389004c00a1c4202c1003840254405418040e08040a9000e0081c20018601a8443070218382628303a1011d082028c90018070a1051d00c0012a202a0c0040a9000e008046001450c2c044128228d04142030150282048200d815d4806fa003f5001c54207422000061801222004120010480020c0020a),
  (0x70c5524c670c560e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c5524c670d148e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c55254368b149c2424283808080808080ff, 0x520461860629050590904a6840322033911001028c001860058880303800d300081c00248a9014030510080c1100a8802c44016280018664241391009024a2182485202802030420094a6810534023910400f20807b002c841164a000d0180330101984060a043050400412000418008240020a),
  (0x70c55254370b129c2424283808080808080ff, 0x1480389210cd441064240b510089230200b110058c000618010382005418407060a214d010a111164240b510080030cb4c1008025000618400a8080c2040609246040b422f700080248adb001ed000a681003d0401ec000d018182810c14100cc040660800412000418008240020a),
  (0x70c55254568a949c2424283808080808080ff, 0x1b0300b218102c102d843910100181ca405000248800618016300030c040a0bb0205248300030c4092884c9200b422ac1011042c0411600d81818382145808a0144c880ce440400588803039480a000491000c302050420094d24020040e391040a6104532802900500ca040651000412000418008240020a),
  (0x70c55254568b149a2424283808080808080ff, 0x40a08110980c038102c10816400c49008068c04607d0207910800244230c1428870342121582020601c288642a0184500a2644062007080cc11000e0012210101636c203a3900a40505200a0801500030c08141080253ec003b7001e6c007b400343009c882003301019840012440181400412000418008240020a),
  (0x70c55254568b15192424283808080808080ff, 0x1c88205128228805000a280142200083002090008240020a),
  (0x70c55254570a531c2424283808080808080ff, 0x16b80000083002090008240020a),
  (0x70c55254570b119c2424283808080808080ff, 0x14803851608032862a205305204006180028a005888c20394d010001861408a0a044569820d44022d84106ce00b6500033817b020000c3020094a68406a22004012810288081415a60801ac040670200c0e00248bec003be001b6c007b40029a0400d01800083002090008240020a),
  (0x70c55254570b129a2424283808080808080ff, 0x1a980003301019820012440181400412000418008240020a),
  (0x70c55254570b13192424283808080808080ff, 0x7b800000a280142200083002090008240020a),
  (0x70c55254570b14962424283808080808080ff, 0x3da001c182003301019840012440180c00412000418008240020a),
  (0x70c55254570b15152424283808080808080ff, 0x144820006180122200083002090008240020a),
  (0x70c55254570c560e2424283808080808080ff, 0x101c00083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x70c55254570d148e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c55254668b14992424283808080808080ff, 0x1d88000330101984000a2801422004120010480020c0020a),
  (0x70c55254670b12992424283808080808080ff, 0xfa0401002a168108508282840600740801245ec800fe0007422001e8200f6000330101982000a280142200083002090008240020a),
  (0x70c55254670b14952424283808080808080ff, 0x53028144a080ad020601c019c1214144a8814d440874202144304066080028a08160860038410a2284061420a020704400a85a042006c0801245ec800fe0007422001ec000f410033010198400061801222004120010480020c0020a),
  (0x70c55254968b119c2424283808080808080ff, 0x4284f4109fa8009748236c083b6101fb000a984316c600a401c0338102098a900c0016300081c006070012445162000b11000c300428404058e44105340829a010b21045928003406060a043051000083002090008240020a),
  (0x70c55254968b129a2424283808080808080ff, 0x7d4007cb001ed000d0c027220800cc0406608182810c1440012440181400412000418008240020a),
  (0x70c55254968b13192424283808080808080ff, 0x1ca800182810c141000a280142200083002090008240020a),
  (0x70c55254968b14962424283808080808080ff, 0x7260000cc0406610182810c1440012440180c00083002090008240020a),
  (0x70c55254968b15152424283808080808080ff, 0x801c2082410358402053122830a016124850811098208b0400e128811012491000e0012a102a070a28454902200d8210428991019c8808004911002a01ac11480a008241080250080b00c07004831104a0808c840601c012a101016100384b2180082414003802090420094a4030008153ec003a2804e44102c841164a00a2014182810c1440006180122200083002090008240020a),
  (0x70c55254968c560e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c552549709929c2424283808080808080ff, 0x16d800182810c14400c6040630800412000418008240020a),
  (0x70c55254970b12962424283808080808080ff, 0xf68007060800cc0406608182810c1440012440180c00083002090008240020a),
  (0x70c55254970b13152424283808080808080ff, 0x1ee000182810c1440006180122200083002090008240020a),
  (0x70c55254970d128e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c55264368b149a2424283808080808080ff, 0x7b4002d8011c882003301019840012440181400412000418008240020a),
  (0x70c55264368b15192424283808080808080ff, 0x1c8820492825b002000a2801422004120010480020c0020a),
  (0x70c55264370b119c2424283808080808080ff, 0x92104002090020900020c0020a),
  (0x70c55264370b129a2424283808080808080ff, 0x3da0018982003301019820012440181400083002090008240020a),
  (0x70c55264370b13192424283808080808080ff, 0x7b800000a280142200083002090008240020a),
  (0x70c55264370b14962424283808080808080ff, 0x3da001c182003301019840012440180c00412000418008240020a),
  (0x70c55264370b15152424283808080808080ff, 0x801500a830800701002a10018802054023210034c0028701028c400621002a015060412881818a24940920184a60141838101016004a840601c06a1103580815028009220028a0406082030420098bcc00fc60075d001ae040f700062a1000061801222004120010480020c0020a),
  (0x70c55264370c560e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c55264370d148e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c55264570c550e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c55264570c948e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c55264670c548e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c55264968c550e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c55264968c948e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c55264970c530e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c55264970c928e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c55264970d118e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c55264a68c548e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c55264a70c528e2424283808080808080ff, 0x101c00412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)


private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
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
    if !(!(pA.elem 97) && pA.elem 98 && pA.elem 112) then true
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
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97) && pA.elem 98 && pA.elem 112) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA - 1) (hfD : (true) = true)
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
    (hfilt : (!((filterPool poolA A).elem 97) && (filterPool poolA A).elem 98 && (filterPool poolA A).elem 112) = true)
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA2 h0out hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => h0out (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hf1 : (filterPool poolA A).elem 98 = true := (elem_filterPool_A 98 (by decide)).mpr (h98.symm ▸ hbr.1)
  have hf4 : (filterPool poolA A).elem 112 = true := (elem_filterPool_A 112 (by decide)).mpr (h112.symm ▸ hbr.2)
  have hfilt : (!((filterPool poolA A).elem 97) && (filterPool poolA A).elem 98 && (filterPool poolA A).elem 112) = true := by rw [hf0, hf1, hf4]; rfl
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hA2]; exact checkK_2) hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 :=
  R38Unit21Proof.solve_all
