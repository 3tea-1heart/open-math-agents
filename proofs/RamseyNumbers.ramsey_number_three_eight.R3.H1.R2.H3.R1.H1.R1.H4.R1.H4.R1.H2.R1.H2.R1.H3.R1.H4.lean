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
  (0x68c92634370d191c2424283808080808080ff, 0x50502004120010480020c0020a),
  (0x68c92634570d191a2424283808080808080ff, 0x2e0800124401814004120010480020c0020a),
  (0x68c92a34370d189c2424283808080808080ff, 0x622200b110340a01a0300a42228281141410606043030400083002090008240020a),
  (0x68c92a34570c989c2424283808080808080ff, 0x3da000507023000e0290880d208005140081c01a480606043030800083002090008240020a),
  (0x68c92a34570d189a2424283808080808080ff, 0x149030a480a2801312049009054031210c0c100c4440c03805aa002415016a040c0384b101280130148854b4102838100741000a2896202a4c1000186000a29490305002624092003a0406242181820188881b0500c0584b10152608000c3000514a481824092060608062220602c28013003a0402942014a102415296821490142838102908816a800905405a8102914003a0800514052110301612c404a004c020340081892c4106001c181810c0c20012440181400083002090008240020a),
  (0x68c92a34570d19192424283808080808080ff, 0xa1100c6840c0388405801a0a00c6854a04406914034888180714a0c003414018d0818071080b003414104688042c4840e00341401a030120c40a814010b102a0c293820b4a080142224090a001a001d0400e81018d09406894a0440341402a05005088902428006863012320c118c0280601c4202c210160408b00341402a0c0080d00b92004a216301200c6840c0388405801a0a00c6854a04406914034888180714a0c003414018d0818071080b00341410468a9382001c14058914202c0128840c038031a229a0104d14030a28501a22508a00d050408b0010b1010989081c00682803406024188150280216205418400342001a0902420203402e48318090094504812100a112001a0902428006800a18005288009a2f80c078024060608400940030c10160820504a68200601c2102a0128a0408b000e810822a0080d00b92005c827a820280a8410498a1a8129a08018070840a80824c0822a0128a00a05400e810201c0012440a814f9080f4140be03000c038021314202c0811600a814040380822a04115002162a502263012120485ae040f7000280d1149110a604450026641808614514a044a544002d40a800a9080b004a210300e00c688309a05340209a2814009840582104540442e00c688a680405a811c1240120c40c03802131008588100e0a0344104540101a01506094228010b102418b180918c088a5811522240951400c81c4a11425088817240408b04812102e0880c68494228031a25281101ac04840a82045828013041150800c8020340442e01720810498a5060007051001914a880a540252c40820931f01808405802c50816a040b9020601c018d088234401d04202c1200320012440c038d70207b80000c6854a04406914034888180714a0c0031a10300e210160411a2f80c000705080b0406342a541029828006a85080b000e0a40130a94088056420601c025108e306030a28f00602003201704406342c8301018d12940894a0c0a544029a0104d141080b0202c10822a0614500b12205c8102d408128840c038e7020280d1128450408b0010b1008588012440a83048121400343c0120208a80885c600262001a0861c2a02a1641808024700354205e8024030803828800c81045400740814a8840582f5200cba081d5009ea080f500200d508e3060b4b0080068101608411500945000e814003408116090242f00480822a022171800988006821870a80a859060201aa102f40003828800c81045424090803a040a544202c17a9005d50094a0a0a54107a80114c14094228800680048e006a840bd0000e0a00740841150800c8802615281100c685ae040f700010160920490800c8a506052a20016a0409442a54020442e300131000d0430e102f40003828208a8501a25282829504001238a5a20630123a0a0590482c822164180bd4008ea804202c150c289406898c028a02a1528282950400354205e80007052009854a0444006450c28b208a0b4b00f82086418414d008861c25b0c050150a941414a820a502200d50817a0001c14400640822a140688840a8202c11022c128451ee001a5a01400340024700354205e8000705041150800c8c826029a0112018430a28f00602508a00c6840f82205a810300e294180704904806160026080b054a8800091c0048e00c6859d0088e81452f00280a880c038a002a63012016a0409442a540250d40b18090902480885c6418080d608411a20691429203210160900c2c004c4003422a1511d028a5e0050150806a840bd0000e822003220098440582104547a90075c080408b0800682983004115001d04a185152d103180918c028a1a8110160a86144208a8501a210468880b040a54401aa1630123180514350205a8252828286a058c04804a282409200c6854a8204a1147b8004823454a820069145283014c1800bd0000e8220032041151f0410c82286418402c34440582f00486301414c180208a800e8210468b0013040582a5050018d0b000b18c028a1a8103e4814c180208a800e8210468b0013040582a5050018d0b180318c028a02a1029510180b1ee000a54102508a0128a00c038a502252d00801245594110358252830120185000d0104541c12430013040582202c1630222ba8031d018ada00c740a33a0114bc0005c1102d40bc002808070010b124030803a094a044a5a204bc086d6803eb0018e81452d10318051405420213160026002470408b01045464130016a080354200e8129a010281c40c03804038008589201854a044f50207b80029680404068a5a080018600c6880a54405c820412610815041982063240348a14c091080b0a002a280130128a1000d0031a11022c12049006b020601c02e0880d6040c64806914029510180700b90205c82028152101614005420c51106608128a0902488006802a0c3c01200061800e810101a001244800c8031a201ac100d0198c0a0a50504202c3e03014a820010b1630120042c409062c6024630222960440680c4a11152224095140408b0208d14202c003a0840582400641022c0128840a830021312103800d018090620541800858820930800c8202c1010989081c00680c010b11022c080b04800c82045800858a95021d84036d41090160900190408b0010b152a043b0806ce820021312103800d01802162204581c1240e3240408b0202c102a0c100190021620340663030132144990a20824c10468803828411a28405800741080b04800c8204580251081506009062501a2400343f01020a8148006824090bc01200b920004910018600d05003542021310300e0120c401238a503002a0c0100e00216203414101608080d000618f0048630182101c1e00144806100a180050883030408141080230a2e046001c181810c0c2000a280142200083002090008240020a),
  (0x68c9322c370d191a2424283808080808080ff, 0x30302303011818200124401814004120010480020c0020a),
  (0x68c93234370c989c2424283808080808080ff, 0x108a22034140034020305c0088e481072410016c800905805b01280130148a00a4420602a0320c060610006180081c001450180a80c81405211141c0821144406828006804060b80111c9020e482002d900120b00b60228381280130148a00c830181840018600207000514052110301500d204061420242204228880d05000d0080c170022392041c904005b2002416016c04507025002602914019060303080030c0040e0100e000514052110301500d204048440103172d003920206001c0348201a4806060430304004120010480020c0020a),
  (0x68c93234370d189a2424283808080808080ff, 0x5221024150100e0090540203400a50b94804ce220524061c184000c3092b0289a821c1c00c20700c038031145300c2ca0300b82200e82001450148456d010e6020730040c003806222181810c0c10012440181400083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x68c93234370d19192424283808080808080ff, 0x4060920684118b04016109a2100d018108a20601c010988100e1ae040052a202e41398101ec401fc2009822c380c0400618e024101ac08128a04068280068240d0940098cc0280601c0101a02114400618764047b800398010412a2e014102514080d05000d004038018d0814a880b5020203440130820928406820030c0c2a8023160a004c04a28101a0a001a008070031a173008000c3006828185500462c1400980945020341400340100e006342a601873008000c300c038e6004104a8b80504cc0a066014480170231604068280068041252001a0406820030c7c820412885ae040501a4298121400992005c500260c2a8023160406828006842524140691000d00824a101a0a9a82006342fc040f682054c610b6300e604002510b98010006183041c4801714009830aa008c58101a0a001a00807084a48280d22001a0080700824a101a0a9a82006342fc040f682054c610b6300e604002510b980100061802034441512101600b822481a10018600d050a28845340229a08160680412a204a2804228a001a00807005418104a8b805040945020341400340100e006342052a202d408080d1004c205e8004125080d0400618185500462c1400980945020341400340100e006342e60100018600d05030aa008c58280130128a040682800680201c00c6854c030e601000186018071cc008209510462c220a85c028206b0133028198050a004c04a28101a0a001a008070031a156500d6c6011b0828d881730200180700061889a811820e082545c02829002e28013061540118b0882a202510880d05000d0040381360c61292010494203415350400c684b6300800680201c00c685648188da011820e0024710949005a8104125080d0400618fc040f3020398011f20819002e2981214009830aa008c5802510880d05000d00403876020fb40071b4028d88170120ac9031094900824a101a0a9a8200680c031a12d8c0398101cc0080030c01a0a2101600a83000e8103488880d0490342530142981200c0980945008451028152001a0080700541800186003a040092202131200b09081c00680c04831002488150600a81480068042288140a801d02800680201c0012440d2220540a01813000c300682850062200b0a001a0a004c0059400858b60a08b29043041c70180800c31c04820541856500e36104006188da01730201980514c030481a109a21018071080b00213100858940188802c280068025142001a008070031a102951017209080b0031911b206012885b0504304586c8214128a1000d004038018d08d90318e04304a28400340100e00634206a0c09a280084c40944240161030160180709630204a28400340100e09034202131024188080d0802c2040381822c015a0806342481a109a28006a840426204a2802510a1418809450800680201c00c6846c818d504203488b6c00a09450800680201c00c6846c818c7021825142001a008070031a10350604d1400426204a21200b08180b00c0384b181025142001a008070481a1010988120c404068401610201c0c11600ad04031a1240d084d1400354202131025140128850a0c404a28400340100e0063423640c6a82101a44406342481a109a28006a84042625002602514012884a00c453022025142001a006342031915350404d1400b92005aa0025109005840c058500260300e298121b2085031a173020120685080b050062200b0a001a0035421345002d50012884802c20602c280130180714c0904b181018c88128a1000d0031a15300c0c1071aa044052a202e483541080d2225304200858803829b2085021310201c0080d0608b0800680201c00c6854c030840581820e36410bb2405a6018007c2017a00268a002131030160180714c0904b181007052001a008070481a16d8014084c408070020341822c2001a008070031a15300c21016060838d9042ec90169806001f0805e8009a280084c40c0580601c5302412c60401c14800680201c12068406342481a109a280084c4a004c50062298112001a006342a601802e482101606083850026400341206854c0300601c018d092068401f088006809a2835c080cc60805c9002e41354109ae00404a214003400c6854c03005c904202c0c1070a004c80068240d0806a84021622095174500d65209c06020030c70120815061cc02020951700a0a400b8a004c185500462c220a8809442800680201c00c685080b003191535040150294d4100691100186020929000d038c5042524398040a682005891400340c116071a2004a21007c206164001c14304584283100c685080b005418535040084c41049480068535040c11610a0c400f844202c0084c40a830010b1041252001a00906200e82025108361440406880068280d22001a090342481a14202c012884042620091c002ca2001a10a8840540a03488ac9031e48088da0142524016a04104940030c101a0bf0103cc080e60047c820461540118b05002602514080d05000d004038018d0a980600b9208405802a0c3980412005c500260c2a80231600944220341400340100e1d80838da0146c40b809056481884a4804125080d054d410031a17682056c601080b0054184801702316006b20e6010280130615404068280068240d0a10161004c2800684252402092840682a6a08018d0bb4102b63000632102a0500c6854d41020951240d0861640a68209002e425243980400b1228006802a0c012884021629002e700a0a11128a6048500260c2a80231600944220341400340100e00634284058018c88150280d222034067e020798101cc0080030c01a0a00524430308080c110026020305c009028b8100a113980806001c181810c0c1000a280142200083002090008240020a),
  (0x68c93234570c989a2424283808080808080ff, 0x36080012440181400412000418008240020a),
  (0x68c9324c668c989a2424283808080808080ff, 0x320a0431440ab02183813019201449020482e0060700143800912045030304007408144840c8280018602888818098050540242208628815604c0648051241818201905008068001860288881809801d020282a48114040905c00c0e00287001200908802062ee8001400700d2080690230301181840012440181400083002090008240020a),
  (0x68c9324c670c98962424283808080808080ff, 0x641802910a408a001b0400d810320c000a280a4220602a0c1c080a0980484402826006c10036040c83004038001450148440c0549022808120b80181c0050e0024012110040c49500c952081400700d2080690230301181840012440180c00083002090008240020a),
  (0x68c93254668c98992424283808080808080ff, 0x1f00800348201a48000a280142200083002090008240020a),
  (0x68c94634370c961c2424283808080808080ff, 0x240d0a001a02008c080c2040609c2613e510118184240d08040b1e7001fa800ebc001e9200f43000242262c1031602070b000028a005888030380b01828482142408606043030400083002090008240020a),
  (0x68c94634370d151c2424283808080808080ff, 0x2034001860084c40f810012a20081531a08070b000028a005888030380a81428482142408606043030400083002090008240020a),
  (0x68c94634370d161a2424283808080808080ff, 0x50902181810c0c10012440181400083002090008240020a),
  (0x68c94634570c951c2424283808080808080ff, 0x50222180c20040e0801441028220051040a0840119f5001f3800ebc000a2c040e8400741003a010606043030800083002090008240020a),
  (0x68c94634570c961a2424283808080808080ff, 0xd820181810c0c20012440181400083002090008240020a),
  (0x68c94634570d151a2424283808080808080ff, 0x281110c0610801441028220051040a08401180b8400102a14088860308400a208141100288205042008c02034350820170400b804181810c0c20012440181400083002090008240020a),
  (0x68c9464c668c951c2424283808080808080ff, 0xcf80003e0801f00861602004120010480020c0020a),
  (0x68c9464c668c961a2424283808080808080ff, 0x400340040b1000d00102c012110090c050b0230e80080650c08440c82800e8210260800c30204820804604023040920400a2cf8001854080124401814004120010480020c0020a),
  (0x68c9464c670c931c2424283808080808080ff, 0x4c8431d244189030c480c248c20006180103800c0e00248be2013f1201fa800e5c0231e0819f0000028a7a50001f0416840207c0218580ad08209200c004120010480020c0020a),
  (0x68c9464c670c96162424283808080808080ff, 0x10260800c302048208046040231001902049020051032052d0805820480102c10260800c302048208046040231001902049020051032052d0805820480102c012180090896841028c82146c00012440180c004120010480020c0020a),
  (0x68c9464c670d131a2424283808080808080ff, 0x207080030c621116810612d0116840207c04142c08c3a00201943021101a03003a08409820030c081208201181008c102481002881f0416841030a812480300124401814004120010480020c0020a),
  (0x68c9464c670d15162424283808080808080ff, 0x102608150280061810241040230201182049020051354822d08200f82028c82146c00012440180c004120010480020c0020a),
  (0x68c9464c670d190e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x68c94654664c561c2424283808080808080ff, 0xdd8006c8200192080c92000083002090008240020a),
  (0x68c94654668c551c2424283808080808080ff, 0x40e040128400a220051040233ca803f1081f8a00fcc007ba003bb000e6a0073408000619cd2000028a51108b641012201400083002090008240020a),
  (0x68c94654668c561a2424283808080808080ff, 0x10260843108200940804604023080145b208030c82187400012440181400083002090008240020a),
  (0x68c94654668c949c2424283808080808080ff, 0x7d40077a001cb20000083002090008240020a),
  (0x68c94654668c96192424283808080808080ff, 0x102c210028820118200945900632088800619f4101fb000e08140040b19e040df0006c8203640103001c30a8118740000a280142200083002090008240020a),
  (0x68c94654670d119c2424283808080808080ff, 0x10381004a100288801441008cfb000fe8007e60038d04000083002090008240020a),
  (0x68c94654670d129a2424283808080808080ff, 0x813041008c04038100288801442009401124738102d2820c620830c82187400012440181400083002090008240020a),
  (0x68c94654670d13192424283808080808080ff, 0x40b08414820030c040e0820118400a2200510802536410149402d9004525040600386150230e8024803000a280142200083002090008240020a),
  (0x68c94654670d188e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c94664368c951c2424283808080808080ff, 0x1028c0018600588801a61a00c028091012181001900103820051001450209280051400b110320a340181a0090280910201a0090c00103820051000c3040130e92081004c040610203041028c00b110034c0a0244010382005100145020305a0090e48213a4820170300f808892814490500165004162284900040e0100d00b8180640602098800a2801622001866a4100090c002054f490018580b520100f82000c0e01a050a120850902004120010480020c0020a),
  (0x68c94664368c961a2424283808080808080ff, 0x14240b44101a2040d1008688020012440181400083002090008240020a),
  (0x68c94664370d131a2424283808080808080ff, 0x142408012440181400083002090008240020a),
  (0x68c94664370d190e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x68c94664568c951a2424283808080808080ff, 0x7804183010c1820012440181400083002090008240020a),
  (0x68c94664570c931a2424283808080808080ff, 0xd820183010c1820012440181400083002090008240020a),
  (0x68c94664570c95162424283808080808080ff, 0x800c8204c114088860c2010282204c114088820504200981004c20032020510400a22898103a1001d0400e804183010c1820012440180c00412000418008240020a),
  (0x68c94664664c551c2424283808080808080ff, 0x1034800186000618c4222a22116c802340120005140081c100288801441008cdd8006c8200192080c92000083002090008240020a),
  (0x68c94664664c561a2424283808080808080ff, 0x1038400186310889310509880c204c1100288801441008cd104068810344021a200806482032408012440181400412000418008240020a),
  (0x68c94664668c551a2424283808080808080ff, 0x20ac101e40817019b200866101680240813041008c0804610028b76001b208003c8201f400012440181400083002090008240020a),
  (0x68c94664668c949a2424283808080808080ff, 0x1000d00122840034000a280486001221012113f0102f8a016e5000c0070a1605dc80106414680240813041008c0804610028bf20037d001bd800fa8800012440181400412000418008240020a),
  (0x68c94664668c95192424283808080808080ff, 0x20a410048e000c3010382d0060400340100d0400a220051040230090c002054cf0206f80006003861602d904001e41000a280142200083002090008240020a),
  (0x68c94664670c531a2424283808080808080ff, 0x1038408046040230801454d5000018631088a98805b2080d9004248030012440181400083002090008240020a),
  (0x68c94664670c55162424283808080808080ff, 0x409822005110028820119b208028c82146c00012440180c004120010480020c0020a),
  (0x68c94664670c919c2424283808080808080ff, 0x690400083002090008240020a),
  (0x68c94664670c929a2424283808080808080ff, 0x36080012440181400412000418008240020a),
  (0x68c94664670c93192424283808080808080ff, 0x1a83049230230b0468024000c3145502011a400813200985a009000491008d2004099004c2d00480024892409001238020b1008d080469009450010264013088130440984490240048e0082c402342204c2008d20128a00204c80261142c08046900204c8026168024001244023480102640130b4012000922490240048e0082c402342011a402514004099004c2204c11026112409001238020b1008d08813080234804a280081320098450b023091402514200985a00c0490240048e34012092308a2a811858212409002342011a4008130100e1004c2d004810260802470503224b410145c092409001238020b1008d08046900945001026401308a160409450802616803012409092048011a1008d2004098080708026168024081304012382819125a080a2e04920480091c010588046840234804a280081320098450b023091415a411a860461608a2a81248c2124605a00900091c036480024700204c0030c400340100e0009220640a000c30046900204c802616802401902800b2800491000c3020705004c2d0060008130090880486049181680240150380c81400e81102608207040061800e810024880d018414822005110028820119b2080a4a016c8022928203001c30b0124803000a280142200083002090008240020a),
  (0x68c94664670c94962424283808080808080ff, 0x10260823108400a220051040233d48014a41028c82146c00012440180c00412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26850000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x68c94664670c95152424283808080808080ff, 0x804610028b64101b20101800e144c08a36000e8400741003a0100061801222004120010480020c0020a),
  (0x68c94664670c988e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c94664670d119a2424283808080808080ff, 0x81a4000c30d6a00d004810260820118200982005155e007ae0035f001bb800eb0100012440181400083002090008240020a),
  (0x68c94a2c370c961c2424283808080808080ff, 0x5090400412000418008240020a),
  (0x68c94a2c370d151c2424283808080808080ff, 0x50904002090020900020c0020a),
  (0x68c94a2c370d161a2424283808080808080ff, 0x142410012440181400412000418008240020a),
  (0x68c94a34370c561c2424283808080808080ff, 0x50904002090020900020c0020a),
  (0x68c94a34370d149c2424283808080808080ff, 0x142410606043030400412000418008240020a),
  (0x68c94a34370d16192424283808080808080ff, 0x14241000a280142200083002090008240020a),
  (0x68c94a34570c551c2424283808080808080ff, 0x39e00200514062117ac000606043030800412000418008240020a),
  (0x68c94a34570c561a2424283808080808080ff, 0x24a1037080120a80c42200e8200740800c300265006228240908606080061803311001450140700b01c0482a031108c101982050024a1008160040b004062181810c0c20012440181400412000418008240020a),
  (0x68c94a34570c949c2424283808080808080ff, 0x40034001244010388124800248802070401a20503100145080344009220081c00588a001a1024900503140034080344009220081c001450a384525818e6820007c401d2219220884070008552001a0900c2d000e46d0081c2280e51006c14292031c8109f1401183882498094009860b040521100145002070401a200b1100186016c043018400c0e182032001a00181c0521100145002070401a2304060c0c1081140408840814140034001244800c800491006070c1608303040814110228040119f1081040380024880207008070200d1648301201843018400c0e7c4204c1018016280030c409242041846080c180c2400340012440103820442102280205040103804038002489c900860b04c9060240308606081028220450080230140c4048600028a01211124c04a004c010aa02908800a280103800491012110048a002442fa800fb4000606043030800083002090008240020a),
  (0x68c94a34570c96192424283808080808080ff, 0x2a0729a205ae0409100e0345081aa05080b072402240921204851b4109100e46d80016c040a81c06c110c06104d60a27b0133482d344086030801c1480261488072101611b410a404a44980803829004c2c910464890324c0060b04840580c0c100f45109490a688103641236820709043858024092304090441c2068a10354081b2040a038064185320432441030b203858024090b04031004c20132102d062981800b228a60300281a01b240090620640a010588012451b4104d8117b0202981098a060185141c2c000382802648c102411031120484e40844930401e8a01f44109490068a10354081b2040c83006c900280e09f04230184200d14003401d018a40689938040130b244119260084058520251480d19260084058280130120c40e80c8da0824092304091004c2481246080612048409062013a202d84299041080b0c910424030b04091820188026101bc104f602a40689938040130b244119260084058520251480d19260084058280130120c40e80c8da0824092304091004c2481246080612048409062013a24013081288490248c100c24090a368200e80c27c8082d84299041080b0c910424030b04091820188026101bc10cf2020d822520344c9c0224c05004c2c910464980210161480945203464980324405080b0500260241881d0191b4104812460812290128a4068c93004202c140098090620740646d041204918204880261240923040309024204831009d1004c840b61013d80a901a264e01126028026164882324c01080b0a404a2901a324c019220284058280130120c40e80c8da0824092304091480945203464980210160a004c0483103a0323682090248c102440130920491820184812102418804e89004c204a2124092304030902428da0803a0309f2020264205b0819e405480d1327008026164882324c01080b0a404a2901a324c01080b0500260241881d0191b410481246081220098490248c100c240908120c40274405b0853208210161922084806160812304031004c20378209ec05480d1327008026164882324c01080b0a404a2901a324c01080b0500260241881d0191b410481246081220098490248c100c240908120c4027448026102510920491820184812146d0401d0184f90105b0853208210161922084806160812304031004c20378219e4040ee0407b0203d8252160a24c0401c148026164882324c000d14206a8103640a101600a03838e8052025224c2192600c91014203801d019480948930864980324405080e00501c2801301d0180a0380483114f046a3a03455028da0800740803829004c24812460812088384303040540e46d0429012890248180c2007052009852201c068a103540a10161004c20132102510920491820184812146d04004e894c0c0185146488221016090242c1024608062009840264204a2100705060608301840540e03608a3682148094481240c061003829004c29100e4202c23682148094893010070520098592208c9120649802101603030403d140345081aa040d9020501c0048e01906007a28068a10354081b2040c83006c9003740061450090620501c0320c0082c401d0400e8140130b04090440c4481213902101d0500e8184930100990a4403801a1c059145301828902992208384901103112018582018802610281a01b240090620640a010588012440123827c108c061080344401a2004910320c2001a11b4104d81173810200b880e82805b0124980804c84440c49100e02510a98089922083848224030b04031004c20102c145c0882b0400618c10600c061060608900c22207060806304091004c200e0a02a070120c466905180c20c0c112018582018c102440130803828090620501c0320c0100e00a038020b1032050120c401d0400e8140130b0403182050480610c061080345820c002430012110c10180e8184930100990a4403801a1c20ac15320432441030b203858024030b04031004c205a0c530300164514c06005034036480120c40c814020b100248a368209b022f6040530213140c030a283858000705004c918204822062240909c81089260803d1403e8821292007a2828b810048e082b0400618068a10354081b2040c83006c900280e09f0420e8184930100990a4403801a1c20ac15320432441030b203858024030b04031004c205a0c530300164514c06006c90024188190280416280068002488120c401d0400e8140034000c300944203d1403e882981800a038e7020008163041800a038020b1032050120c401d0400e8140130b040318205048061608300090c004844304060c061081108408a00814103a03014071488140501c2409081288582048c100c40130804c859908284a414202c01d0180a038a68816b8101480d0a004c481246081201d0180a0380483142520a980889260820ac10374021016090248c10240241881407027b017240264890120490902420483153011291029094909100e53018124c104158203f8013e0844d60b09482a602224982082b05004c2481246081201a2840d502840580280e04d60a0e80c074062498201ba0041582a602252205236820027447240224030a44039080b033c8093e08404c8401c1406c1110560800c300e80c20ac12901a320904a004cc1024530112910280dd00840580241881d0191b410013a242520a98088e40608026144906120484e4044068a103540a101611241848121608062009840554204a2103a030120c40b418724026489030403090242a6022522052980c00906202aa102d0601ba004158220ac139011061451080b004a215220532441090242c100c40130924c109024806c11105609480d0a004cc1024530112910280dd00840580241881d0191b410013a242520882b040dd0005a0c53011120484e40447203051450a440394c0604930442520a98088e40608026144906120484e4044068a103540a101611241848121608062009840554204a2103a030120c40b418724026489030403090242a6022522052980c00906202aa102d0601ba004158220ac139011061451080b004a215220532441090242c100c40130924c10026424812401ec0a129054c04448121390111c80c1004c29100e24982082b040d14206a8103640a101600a03813582c2520a980889260820ac14013092049182048068a10354081b205080b00501c09e8241d01826b050740603a030168309260806e8010560a98089488148da08009d11c9008900c29100e4202c0cf2020d82213582b9201324480902484812102418a980894881484a48488072980c09260820ac101fc001d0180e80c05a0c2498201ba0041582a602252205236820027447240224030a44039080b00132119e4040f6044f82120ac10018600f4194d10297022280130e3820e40a04930400992000c3109482a64024242881b2080d14206a81036408150391b41048124608120883840c83084a4110560a98088e40447203064890224c0401c140030c40130b2441192600068a103640a10161000d0800680201c00d038094420483101e8a2129054c0447203040130a2483090242720222498201a2840d902840580320c2001a00061820ac101ec12440394c0447202224030b04031004c204a210374021290441582a6022390111c80c19224000e0a0018620098592208c93000345081b205080b080068400340100e00681c04a210241880f45109482a602239018200985124184812139011124c100d14206c814202c019061000d00030c1056080f6092201ca60223901112018582018802610251081ba010948220ac153011120484e40447203024982003829004c29100e0345081aa040d902840580320c2001a00b61005b010320c00247000618800680201c1201858201880261025109c90080d8228405860806120185000d0800680201c00d0380c8300091c60814000c31000d004038240309c8088491c27202264890124c10090620030c4013081aa040d9028405860806120185000d0800680201c00d0380a0387240203608a101618201848061400342001a0080700340e0320c002471820500030c400340100e0900c272022124709c8089922404930402418800c31004c206a8103640a101618201848061400342001a0080700340e0280e1c90099224006c114202c304030902420641840034016c200b60200e8246d0401d01826b0584a4140130a440389260820ac15301101a2840d50206c814202c019061000d020ac153011324410900c2c100c40130812884006180501c196416001a0080700641811070b9c08002058200d118203022170e48044930464904324c00e40a0185143903001ba000a038200d1009d1016c81488308405800740803829004c201321530182980880c8148da084003401b821004c29100e03648061641080e00640a01058801244110b800d0e53030016c209221889308009d12001a0027440132102d842990414c0600501c0374021016001d0200e0a40130a980891b4108006853018300131004c2062a20364121016112610220700048e004e89000d0220e1400340100e00c830200d102a072990414c0600640a00741003a05004c2a602202510800c31004c20641800740801244e4804c100c60814120185ce04030406200320c1609820c0802610320c003a040092272402182c13040318205048061608300090c00484418182102280205042008c181810c0c2000a280142200412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23220000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x68c94a34570d149a2424283808080808080ff, 0x2a508172800b90405c8102f400148454908405a0a0c0610c1609126028920c1c2c02921200e24805c81029088db04004b427241000e509c9080926080030c10560803a040d82802426409241204900a942840585242101308860b042084a0078a061451080b0810e2012d0b181800e6027241039201224830a00c44930164824324181020c205e800c061003a08006188124802d44016a040b902840580300e00968430590724103921006030860b043858044980a248309260848124001860829440484c01ca11042c20492001c2206c140290c2001a14908404c22182c108212801e28724100c28a0084c5080b0810e2012d0b181800e602724024490614018892602c9048648300148443018400e82409242041840a94205a8802d40817084301843058244980a2483070b00493041042c0148440984404c3040924003a040d82880068001860080d06080c8006800741204921020c2054a102d44016a040d82832422524052920600a4302085840034000c300484c00e82409242041840a942840581042c016a200b50204c3040924000a28410b000e810360a2001a000618020347d0204c16086080c18182102280811080484c4812418203000c30410b005ca04202c0172080b90205e800300e007289080b004c22249809400983071001ca20300e017a011261000e8200708809098902480030c1042c0042a804b4481248565046ba8020394485a8859601060b200e24281248001452ca029fc001a5a086781000968949014a48181042c2cb00894228724025261030013030a28c912024092120484305900712140924000a2965014025a2524052920600394484058026112049209024800e82007089001900484c0030c00741204921020c2054a102d44016a040d828a480a5240c000c300484c304141802a04217149804c60240c1c42101600e24201ca20300e017a011261081248240920c015001d0400e112003200909800618208581b6080c9089000d036c020290881b01841590071300318a0c9088e480418514182032930414901405c8252424224c058009802131240908042a8005142085800e5101484409860a484802611009689024900824c02a5081807004b44cf02052405292060410b00680e526080084c549030a480a02e410130899e04072022390031c900992240481210360a0c90880394405e1002f40003a04e4804493041820302093004b440028a00741000a290249080068001860080d1f4081305820c0c10811402008c10046102210205101028201ca21042c0e1600840a884058409240209309024818106080231001901028840064040a2081108408a0fb00080186149090e48207242002d05124c049260200e820290c124c0400514500260101a0048a002442181810c0c20012440181400412000418008240020a),
  (0x68c94a34570d15192424283808080808080ff, 0x9510128840205420450102210c1019e6040d106000951012884020540483119e40481140408840030c1820339c0818c0c005e8002d4081807010282e702052a101c9008e400cc004c24090a95080e48047200640130b001300a86004831240308100e002054a5a0804126000c3001d02304067d0207ec00260b0418182102280205042008c020340095101288402054e70200101a0150600254405418025108040a9ce040020347d0207ec00294228180c21022108034410282200d102a180120c4104980030c0101a004a880205448124738100c16083030420450040a08401180bc103040602a05001245ee000181810c0c2000a280142200083002090008240020a),
  (0x68c94a4c568c951c2424283808080808080ff, 0x30602002090020900020c0020a),
  (0x68c94a4c568c961a2424283808080808080ff, 0xc18080124401814002090020900020c0020a),
  (0x68c94a4c570d131a2424283808080808080ff, 0xc1808012440181400412000418008240020a),
  (0x68c94a4c570d190e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c94a4c664c561c2424283808080808080ff, 0x16280030c481108a1018020580028a00992000c30005149221100816000618010380102c0305093641333411cd8042cc82766023f108193a08022110040b008844020317b4007ea003db000d3a0069c800192080c92000412000418008240020a),
  (0x68c94a4c668c551c2424283808080808080ff, 0x1db00000412000418008240020a),
  (0x68c94a4c668c561a2424283808080808080ff, 0x494280068081242001a0006180804608124081108408a0c102814203009284020580102c010188012440181400083002090008240020a),
  (0x68c94a4c668c949c2424283808080808080ff, 0x12241000412000418008240020a),
  (0x68c94a4c668c96192424283808080808080ff, 0x5c8206e00268904344c00dc02020450102210409202048230a8128980b44821a260000f840281c2408a1200c280068008160104c40030c06414040230c2304b27006e04028982144c05a2410d13002203802583a802c20fd0098460b44c00880a8081c408428820118440e0c102848114240185000d00102c02098860e09be0010132448110b040900030c04034008160881c01008c108510c10700d0380b602c106000705081140408841024808120800c306150202430172080b90085080c00e8167810003e100a0709022848030a001a00205804131000c30190501008c308c110068964e00dc0805130428980b44821a26004407004b075005841fa010960ea00b083f4020c828308c1689801101501038810851040230881c1820509022848030880345000d00102c02098860e09be0010102c0c1c10a16080826240161400340c2305a24409006128982344821a26004405408428820118440e00403401058860e100681c05b0160830003a08408a0204420812404090404860cf020001860c2a045c8202e4021420300124430702ef00037200000a280142200083002090008240020a),
  (0x68c94a4c670c531c2424283808080808080ff, 0x3da003db0000028a6b5002588209200c00083002090008240020a),
  (0x68c94a4c670c56162424283808080808080ff, 0x146010012440180c00083002090008240020a),
  (0x68c94a4c670c929c2424283808080808080ff, 0x20450102212001a1000d041141001860409040103804038002488a302892308491810014508114020482080467a4047e21032b41004038002488a3028923020028a754017d2023f1081e68204ad042980c050b040018601218009088408a02044210228081109000d080068208a0800c30800c8f4808fc4206568201008c2044208124040904009220112401211004485b3201db800fcc007ba001ab40000412000418008240020a),
  (0x68c94a4c670c96152424283808080808080ff, 0x34441182048c100c5a060b44481a26008405802d06000a280143803e140280e264e019201418381530111a90092260248026689802980c0440c43068800992002871200c2c102408065000a280534228d800320c003605000d06a402144e010058407e0807e8048980a240380c5420668203340b44481a2600840585a1408c1a0860d0291301689802101c00264890061608120883840b41800a1c014d0819060d4804289c0200b080fc100fd00062a103340a98089226029130468890344c01080b005a0c0050e00a685000d0220e1400340100e00c830e7020008160a230400514081c2040e1080345820c028406040e13041805080c2044210228000c30204826a402144e010058407e0807e8048980a240380c5420668203340b44481a2600840585a1408c1a0860d0291301689802101c00264890061608120883840b41800a1c014d0819060d4804289c0200b080fc100fd00062a103340a98089226029130468890344c01080b005a0c0050e00a685000d0220e1400340100e00c830e7020008160a2304401a228406001860168300a038062a114460802870401a21085c48980b44411a2600d11204202c2980892b410800680050e004e89000d0220e10050e0881c00fd00013a25305081ae045118207e800050e018a8522602d110468980344481080b006682033409a80c0510a218306183410421700cd02a602248980a44c11a2240d1300530180881c001438013a211070880344441c23060a146c0344820802c200d81689800168614c8209022153011298180d48046a050350300881c00c542288c10280e080344027440132102d060100e008070029a1400340100e00092206418530180082c40c81484070489840881c001b023060a02d9034441122640013210105881906122610d1300530180881c0027448006803150804e88802c24405c014d08c1a0460c303060a0280e018a85a22089132000990a44c21a26008405802a072001a0441c2d12086898025084460d0405b20200b08c1a054c8209022153011298180d48046a05035030018a84511820501c009d1004c84440e0800680201c019060401a230b810018639c0805080c4006460830000a28204822045004023020709820c0100ca48110b040905080c204420014500a6840c8300403800186040904053423068202d90344411226400132148984344c014c060220701420310019000618064180201c00a6843060c00a1c18305100584041620641848984344405200c2c9006689802980c0440e080068200320c1828802c20132448030b04090006184006431450924038d5102064180201c080344802c228d80204388a10180092240871352013041800051410241102280201180486002422146410006180122200412000418008240020a),
  (0x68c94a4c670d119c2424283808080808080ff, 0x1f1081f884080851004285f2081fb000fcc007ba0018d04000412000418008240020a),
  (0x68c94a4c670d129a2424283808080808080ff, 0xc62804ea002415003c500484c100ca040e08207080214c03111018888100e006b02c60286001612d411204500122c40034144c048228248026040e08207080214c03111012132408a00245804c30026112001a0022480112114203003a0801d0201121400342001a002242020340360a0a101801d0400e8110221081140006181024100741000a28408a010241040230012440181400412000418008240020a),
  (0x68c94a4c670d13192424283808080808080ff, 0x1294100030c185408ad008d60086b40024803000a280142200083002090008240020a),
  (0x68c94a4c670d14962424283808080808080ff, 0x489040012440180c00412000418008240020a),
  (0x68c94a4c670d15152424283808080808080ff, 0x12a2001450028700a8300540a0101a08034401b02012a20050e0080d0401a20028a040e100a4905080c081c20101a0a1018408842045000186040904401a240064002488080d0006186a00652a042101c0084620540a02a0c1a9008810e2e70080095080a0c4025440028a081208811401008cb5208102280811085080c029240201c000c30204826a006200b08a25100c038054301402a0036045080c040380101a080344080700030c200320080d05080c0049100145040904408a008046014188040a9ce040ef000146410006180122200412000418008240020a),
  (0x68c94a4c670d188e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c94a54668c549c2424283808080808080ff, 0x1d808e30080f600004120010480020c0020a),
  (0x68c94a54668c56192424283808080808080ff, 0x1004c20611403088b04090800c80091c001861001900a81c06121200320a101860814013a2030908006180a81c06111142030c102804942013a202c860184840030c8006802a070164300c22228406009d10a16080b21806121000c30150380b21806111142030c102804942079040081608034402058013a2638900006180a81c06111142030c102800922204500280e0150385080c3040a00248804e88401a2284061820500124402744204500280e0164300f2080102c008160184858e2400018603c880040b00544203b01008160080c5b208030c8203d80000a2801422004120010480020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22335000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x68c94a54670d12992424283808080808080ff, 0x4484022420442a240310128a0022424802635208124308d48044114102d06016c100c03805b0102d808110a92005404a28008908042980484cc002c240131045040245804a28018888042980224803114248611a8140d40840442a240311045808228205a0c02d820180718c0c0011210251400c45001f08011210201c3e810129c1003b04040e1020118611821800e040e0800c3061d002840610068803a046158030e80007408a101850b0400186001860207043001c308c110068840b0860814102c214203020118408842045001a51108151000d028151352080a90880484c9002a4202c108151000d0081c10c0070c2a0461d0000e81142030803440f4100601c4202c2400a85080c00e810816086003810382200d101a510c23040b4189002a00740840b043001c081c114203080345000d04205400916016c04d40a01800e2102a00ec100b4180122c187402129206192005b01142032001a0401a2004910201c016c040030c0442a01a512001a0842a203b01184608a101801d02102c10c007020705000d030c812102a040b043001c2858100740a001a00885405b010300e0a90880760242054400340207043001c308c102d80a400a8205821800e040e0a001a008854f4840b36084c3205ed001ee0207c4204c3205080b09002a0816086003850b028006802215016c040b41842054007408a10180214c0403818460840b043001c081c10201c080345000d005b01022150a10180092228582600161081500214c800686002600d218842a2183827c0283d804168820342a201d80b180616950084a48248c08c2b0061d001800e18540803a045080cc004c2102a1001900214c0091c0221512d410d4820c5a085a5402129209230230ac00c0070c2a0461d0028406002488100e1000d06a4201a21112d410d4820c5a085a5402129209230230ac0187400600386150200e81002488a1018040680030c0048e100191000d030ac0401308c3a003001c41061185409a8051680a005b0835018060e09b00c0f8840801860a16080030c411410c0070207042058242054012130024705080c0030c01ac080ec043001c081c10816080d2880b602420540300e00d28806944285825a0140c292007608300581402a0a1018619029002a0816086003810382420540048e004298615803005802d8401ec000f2020601c401308207043001c102c12102a0090980214c0091c14203000c31000d030ac01802c016c200f600079010300e0090983001c8026108160900190012384106114203000c31000d000186208a08024700214c001862102a0a9088d484034422208a0816c206149030ac00c0070c29045080c0030c0201c21292001d02004911820539e0038f04028581022152129205080c18344140a8904511000d0081c10c0070c214450b0241144040e0860038610a230058400340c10289214403b012102a0a9088d4840284060c1a20a0544610a230058208a22001a0103821800e008530a1604103821800e186408110a9080b0285815a2080d1088103821800e18640a101603001c081c108160a10160088540122c0c007200984103820122c08160a001a050b021800e186408110a9080b080068105e08c320408854800680816086003892302c602842520816c040c03803b01142c08110a9080b080068040e08600386190228406142c0860038619020442a4202c064a8850b020442a4202c0207043001c30851142c0860038619020442a4202c082f041038830c810816086003850b02420543500300ec105080c2a4224202c0110a80b6020601c01d8086003810382081c40816080d288840a8285815a2080c2144103821800e1a2112101603001c081c108160a101600885449184186408110a9080b0102c10c0070a05445294428511152112d1040610a2081c10c0070d1089080b00442a02d8081807007602280544013080429806b0203b010c9510a1604103821800e186408a01506884430c810816086003850b023005802d808180703001c081c1040e2040b04069446a0063502200ec10500a828406142c0ad1040610a2081c10c0070c016068844010a64202c2001a06081481341480150128a0502a203b0102215120098840a8024266001610451009450010a64003400d604822826a402350300128840214cc004c40130a001a0d4840f8240dc5207b80800b6102b0a17c0283180618009841144248c21a90818009842054208a21a8180d40440601c025140128840214c491810048e00d60580098490a1142c0904504d48046a0600300e200984094420091c400341a9081f0481b8a40f70103001300690c42151248c09045049004c2815101d80ada04368820342a25a54021292061490081c10c0070c2a045080c0030c18460840b043001c081c140034016c040885404a285a2012009840123880068008531081509230203b0115211104504d4840802615a2080d0a88012380442a5a540212920103821800e185408c3a00006183040a14203003a0406b0203b010300e0128840214cc004c248508a1604822826a022350302d1009004c2490a2140a88180708228804a21240131a8141688202a4307c1207e8100d48406a06001d808a90885614204a2100853360110822880601c158508128840214cd8044208a201807092144b4410152181a9080822886a060350110180700944248026352082e29025614204a2100853360110822880601c5c5204a05445614206918158508128840214cd8044208a20180700944240064152111045100c03803b01158508128840214cd8044208a201807092144b4410152181a9080822886a06035011018070094424802635208012884800c82a422208a201807007602b8a40958508128840214cd8044208a20180700944240064152111045100c03803b015c5204a05440f60005b080101a0d0a89dc040b4a80425240c292061d00081c10c0070c2a0401d02284060048e000c300807005b01022152001a16880480261400342d1009004c20203460910ad10098069049181208a09a9080d40c003b01152110080d068544ee020022152d2a010949030a4118740000c301038205b01022152001a0611820030c18540860038608142840600248924418080700442a02514001244080702a422312181081509220c34422208a2200985b008884a48185240c2b0061d001800e18540803a040807000491142030080d00061800186400340012440030c308c102d808180b001d02102c1400340090998005841144208a080c4440214c0018618448860038502a2e7800a40131ac4100484c84058600161200988228228406208a200c4440214c00e8140034000618009223040a009160128a0503221800e186481045100030c05b01022150c1029000d0200d114203001244080700030c0188a0c2b003001c9002a0048e0c102820582284140188a1001900061880068000c310451006222010a6000c30a015000618284061a21110451006222010a6000c30a01500061828406140a88600392005430c8102215212921000d0081c1248c11a81400f40207901022150042980622202426182050a101801d022858101d808207043001c30c815a0140c2921080b09002a2102a0c0160608140122c00186003a04608140122c00740800c30205821800e040e08a1018840a80242618560016c200123828406200320207043001c9002a184608c1028024588006873c0040c4500214c30ac001d80860039200540091c18205040b045080c0311420032000c31000d000186208a0bda003f108148026025140100e0615801800e0048e040b0409450200d10101a1001900061880068210a8ad0141288509002a0c1c11a81409220c0781103d008006180f2020442a012130c10285080c0049100892004484408a01004a18641000a280142200412000418008240020a),
  (0x68c94a64364c561c2424283808080808080ff, 0x5090400412000418008240020a),
  (0x68c94a64368c551c2424283808080808080ff, 0x5090400412000418008240020a),
  (0x68c94a64368c561a2424283808080808080ff, 0x1424100124401814004120010480020c0020a),
  (0x68c94a64368c949c2424283808080808080ff, 0x5090400412000418008240020a),
  (0x68c94a64368c96192424283808080808080ff, 0x14241000a280142200412000418008240020a),
  (0x68c94a64370d119c2424283808080808080ff, 0x5090400412000418008240020a),
  (0x68c94a64370d129a2424283808080808080ff, 0x1424100124401814004120010480020c0020a),
  (0x68c94a64370d13192424283808080808080ff, 0x14241000a280142200412000418008240020a),
  (0x68c94a64370d188e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c94a64564c551c2424283808080808080ff, 0x1cf00100c0e02a05019205eb0000648203248060c0430608002090020900020c0020a),
  (0x68c94a64564c561a2424283808080808080ff, 0x2c8820120a9a20800102c022110080c5a2040d100868802060c0430608064820324080124401814004120010480020c0020a),
  (0x68c94a64568c551a2424283808080808080ff, 0x12508080c4040620102a53e007bc0036f001f58002708200f20807d00183010c18200124401814002090020900020c0020a),
  (0x68c94a64568c949a2424283808080808080ff, 0x204501022104013010288591046c820364801b2200183010c1820012440181400412000418008240020a),
  (0x68c94a64568c95192424283808080808080ff, 0x201a0090c0075400340a0320a004a84041620403401218004a88408a020442680243400a1a00180540e002ca28d009b06006640201f4000e8a0082620018601d5000ea040c82804034012180040a9eb001bd800f38103dc00007904183010c182000a280142200412000418008240020a),
  (0x68c94a64570c531a2424283808080808080ff, 0x2e030188a009054024a1031108080c40406201026778007ec003eb000183010c18200124401814002090020900020c0020a),
  (0x68c94a64570c55162424283808080808080ff, 0x12a2001450188440a814024a1008150040a80406267c00bbc007d60000ed00183010c1820012440180c002090020900020c0020a),
  (0x68c94a64570c919c2424283808080808080ff, 0x6904004120010480020c0020a),
  (0x68c94a64570c929a2424283808080808080ff, 0x248820012440181400412000418008240020a),
  (0x68c94a64570c93192424283808080808080ff, 0x90c0048446340203740003a05004c2d000c2403081906008070020b1008d13401800484400d0e01ac10006186081c200d100248802470c6804024220155081b8200dd0000e8200740a00985a00c0d000c240308128a0048600242201a03200985a00c0d000c240308128a0094420091c0320c081108408a018308040a0a4403892308491816c082360900900c2d000c40130b40180102821004c10228200985a00c0d000c2403081906004162182c20c1c118d008c682049184248c081b241b0208d824068022120185a001880261680300128a0401a2020b1002488811400807018308040a086092030610204422403080aa840c830020b11022120098409450020b1002488100e1ce8006340231a08360900102821004c7e80040d018401a24006401058860c21000d004038488072990400d50204a215320118d008c6820491816c082340031004c218308037040ad2089024828b8110560b60900800c83040e100688082c430610800680201c060c2030490183080201c0082c4305846341031a011246109230206a816c082340031004c200e820241881902856904d8240240921001906081c00186100688082c430610800680201c06092030610200d10c1842001a0041620403815a4136090090248400641820700d609a00c0200d1200320082c430610800680201c18d0089220c06e806c1200120c401c14802616802434003090248480610c18401906008070200d1200320c103806b04d0060000c30811404088420442040a080d01801d02024300081339c081ee000183010c182000a2801422004120010480020c0020a),
  (0x68c94a64570c94962424283808080808080ff, 0x20450012110090c004844204500201c1204900245001221200322990094c820d00440c08604013010288591046c820364801b2200183010c1820012440180c00412000418008240020a),
  (0x68c94a64570c95152424283808080808080ff, 0x81141b0280d81046c180200984902484006400954000a2851122088510c1840100e1000d00102a0201c2001a0005140102a1ab04572411ea08035e009c7400a2305b04808026110068920490800c83040e182070a2605a00c000d82102280811081028207408006c0bdc0014e040a74000c180860c100e8400741003a0100061801222002090020900020c0020a),
  (0x68c94a64570c988e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x68c94a64570d119a2424283808080808080ff, 0x80d00807080068012130108c5ac008d81042508a2930094901405c8235a010a1604c480c4b50163018124605b0480d00480c124040130408841004c040a208110810282fa04080145000619fc001fb000fb400004285ac040183010c1820012440181400412000418008240020a),
  (0x68c94a64664c549c2424283808080808080ff, 0x21540028a40034003039a00c028406102282001a00181cd006000186000a282068228406200320811401008c001860040e31e082064220482e01b40802c600030c0081c0085500c84402450012210241700da0401630001860040e0042a8064220648100914018284088440482e01b40819204024500442201018b9e003dd001fc80001d808192080c92000083002090008240020a),
  (0x68c94a64664c56192424283808080808080ff, 0x540e037400a101801d0200e0a40130a009845080c08046102210811400d83020450102212001a0200988006808026081140408846e480362081b100801d020540e142030040b00205802a2100816018284088440102c022110080c4076020648203248344101a2040d100868802000a2801422002090020900020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26280000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x68c94a64668c549a2424283808080808080ff, 0x1000d0800681022108114007d0000e8201e50003a080884cd0048008962049205080c8006840034081108408a003ca000741011099a00900112c409240a10182009880068102280201180905c07301638900184900030c0482e0308880e28804942024a10085500c8440794000e82022133401200225881248142032001a1000d0204421022800f28001d0404426680240044b10249028406080262001a0408a0080460241701cc058e24006124000c30120b80c222038a20085500c844024500122101e50003a080884cd0048008962049205080c8006840034081108408a003ca000741011099a00900112c409240a10182009880068102280201180905c073016389000e2880215406124019088100d00030c0482e030888048a004062fc80001d408012440181400083002090008240020a),
  (0x68c94a64668c55192424283808080808080ff, 0x7e800364101b200803a8101f40000a2801422004120010480020c0020a),
  (0x68c94a64668c94992424283808080808080ff, 0x2430009140090880244203a810c007144c05a2480d12086898006003820682081c1400340104c40030c06414350211980c0dc0401800e081a0820705000d004131000c30100d0080680030c680300038280486002422009108b90401008c20442172010a101801d02fc0400c007040d0410382081c2400340881c00c828d00480201a080345000d0081c2000c30104c4080680030c68030003a0804860024220091082011840884fc040172080b90085080c00491172011b80080b602fe00037200000a2801422004120010480020c0020a),
  (0x68c94a64670c519c2424283808080808080ff, 0x9150188a000514200d1040e10006180061800b1104023081109f10808006800145000c3001622d0060000c30803441008c204427c42000207006920010a22a40a0120b00e502074280091500d240010388802e000c301ac05a902018c0c0c007120098923020028a031088110a8021440203173c007f2001a901000c0e1420300d20806902004120010480020c0020a),
  (0x68c94a64670c529a2424283808080808080ff, 0x10228081108049424114114203082160206828006840034081108408a01004c4891400c44549030d1101524051896043001c48026248c095007122450010a6142030048b00622201124008908044840c45001121024150811404088441061026112001a082282d004801250904184098441034840034081108408a01004c01888881140408a02044240034040d05fa001bc8087e0203f2000077021800e24013124604a8038912280085300c4440c4500482a008920044845080c0030c081a0840131000d0800681022108114122450010a6142030048b00622206228008920188858e44000e82001452001a1000d0204501022101b84001d0400e81001860811404088480068400340811401008c06228738104a10180214cd0028012511045041038228406081a0840d20200988006840034081108408a003b8100853003a0404942024a102611000c3009054031116801400928882282081c114203040d04206901004c400342001a0408842045001dc08042980622200e81024150044900224206211680141045045080c10341081a4040131000d0d0028208a08a10182068210348080262001a0408a02044201dc0803a0409054a6a206a00a0a160949820a481868880a248a8310381800e248c0950070a2602491060398080aa880d54091228008530a1018024580311103114003a08080700028a031088120a80d8220112401018840d20200981034808026081140408840030c01ac08012440181400412000418008240020a),
  (0x68c94a64670c53192424283808080808080ff, 0x1250800c3001d02004911420301a88004062020310081339c083ee001fd0006c8203640109200c06a0803500800a2801422004120010480020c0020a),
  (0x68c94a64670c54962424283808080808080ff, 0xa30080e44007208039008012440180c00412000418008240020a),
  (0x68c94a64670c55152424283808080808080ff, 0x150880061800d81002488150280c4420028a02a11000c3001b020049102a05018844052420102a008150080c5fa000d9040146410006180122200083002090008240020a),
  (0x68c94a64670c92992424283808080808080ff, 0x1a90089238091301289820128a008070200d100741003a04206821800e680060a10188228841141040e0b449009004c0091c000c3040d040945004038200322009845080c00e81002489a9008d4084d000c248609243809230806c11688823000b122482d12400048e040d045080c04a28007408100e0800c80049120830800c31a00c080261200320a101801d0204038002489a9008440e06a04224883000c30103821800e68030340030820c2001860121800908892182490e0248c201b045a2208c002c48920b44900012380030c081a0b401805080c04a28007408100e0800c8004910089200908802242fa040142030803440092206418105608024700061841141350213449000c8302840604023081108408a06a402248e0244c04a260806418025140100e0401a200e8200740840d043001cd000c208a082070569411b5a0090560b4490000618490c1248701246100d822d110460016244905a24800091c00186040d040c83004a28007408100e0009220112400890ad28236b4010030c00890a001a1a00c04918168024024384006184918103648344411004c24106168024003a08090620640a01058800c31000d0200d1002488100e14c06028582040e0860039a00c000186008908090c00484428406248609243800d822d110460016244904440c404a28007408100e00092201124208308024700061841141350213449000c830b4a08dad00400c3002242800686803000d45092308513010c007124605a22088026120830b40120206900091c001862001a071a20d401440171299008a2602fc100be8807f0101fc000103410c007124604923085401c24013082b054c08403581352081a900892308513010c0070a160401d02a440a68882040d20820c2d000c401308024700061804a28142c108818806a2822062142c101644409442a6402248c2144c043001c4918168882040d20012380030c40034104185a00188026103608a001a00c83003514110310a16080b22204a2153201124610a26021800e248c0b4441020690064180048e000c31000d0410616800620098400922490c12487001b045a2208c002c48920b44900012380030c081a08881880c83004a2800740a001a0009220112400890b40180048440243014203081108408a01004c4ad04000a2801422004120010480020c0020a),
  (0x68c94a64670c94952424283808080808080ff, 0x122602d4018680063401209538003b811c20c0a27000c8300030c00145040d043001c081c1040e11281c0940684802635018144c043001c481a10014501f4118806805b0153018291060a26028405868980015a20005144a9810290c1280d0511821800e2501a000a2861c304ad042401320492001438a60304202c244c05224180560a4092408818871c104ad8028980860038953020028a60890b44411a26008405803e82204920014388938240871299008440e00028a0050e204921a2208d11014202c016c0512704810e2532010881c00051400a1c40924344411a22028405802d808f30227d8018938240871016c054c804a6410409242041840b418220700014500287095a08513010c0070a23040fa084ad0435408b500514c044a440a02d80944c05080b0d13004092400287000514481a1240310a23043083807d04520250429614c04400a1c02b0520418548814070a203850a980c1080b09130148906204920440e038e08256c00e1060a26021800e254c0800a280a43018f804ad0401f41095a084a9816201a016c040b2484a03453018144c100ad10810615220c0a23043001c513014202c344c009004c18f800290c000a280534203b8168024019061000d007d0425682016c05080b00521835408a99040a2602d130002b44120098005146a881680242001a00fe002206203e823500500b602029a15220c144c05080b0d130002b44000a29a0090800682cc824164914c820513014202c344c000ad100028a680240c3860440c403b810089601fc00440c407d046a00a016c0405342a441828980a10161a26000568800145340121000d05990482c92299040a26028405868980015a2000514d00481870c088188077020112c0c7c01674020a4305110c68884340121a0018a605042038088189080b055b006ad00299040a26020568868904344c000a4300028a0201c1aa044d51026a0422501a2980c1a240284070240132001a001f104a41435028299040a22189130802b44000a280c830288c1688823444040e1420560a4202c000a2869c2111f808ce82547412a2602d0048400340100e1000d0070a102b4401d2082b819d110468006244c05a2600070a102b052101c0080700028a085288100e1000d0070a102b4401f05122610a605001dc08db043a2208d110142038340121000d010a51007c4015a2000514064187e020344411a220284058680242001a02bc110560a03a41014861a2208d11014202c340121a2208d000c48980b44c01080e0d110468880a10161a009030e18110310100e069c210028a1b6084a2305f80805590403205016c043001c35e00c8984204921a2208d130053208299009a001881061001860a36014c0a0070a124013100584014380521142038244c05a2410289c002b05204185a0018d004835460000a29a2208d1101146c001c285080b00503102b0534012102490103410c70600a684080700028a0852880ee043083806418489840881c102490d110468006244c05a26008407002d8081c2840a0623ce009c7400610700c830040380014504294451b00103410018606003851182081c200910803605a00c005924350281a8108a221881241532082101c1226100030c014d08aa2845118228d80006c08207043001cd00600320c0100e000514012210121800908810384200d1142030207085080c204421022818a144a260248026350300028700051410a510290c244c0451380070a1420380140c40ac1448026200b0b40121020c2d000c354600881c001438029a100145344411a220228d8003850a101600a0620560a6802420492001b02103410c70600a6840051410a510201c2001a03083803b8140034019061226102207040924344411a001891301689802101c00b602070a1028188f380271d001841c0320c0100e00051410a51146c0003604206820030c0c0070a2304401a228406080262001a14c0a0d1208489808a27000ac14103410c007204185a001840161040e0a001a005342800680320c080344053420641800855298141a24109130102b0500da083001c81061680061005841038280068014d0a001a00c830a641068904244c04513800560a01b41060039020c2d000c040e0b40120802c206418146c02001a00ac140760240830a980880b602a605068904244c04513800560a01b41060039020c2d000c200b0820704401a280068014d081906000922029a1146c0340121000d01034102b0501902801b02a6410289822448312260281061530112981803001c288c11006884295005342064180085501b8500c830029a168882344c0051b00072814202c01906001b0280068200b0b40031020c203682001450429443001c288c110068840131f808005b015303001c288014380521848982244c05a26001800e144608a3601080b000d81200b08140c40051400a1c68024204920401a21004c5303001c2854c04495a0801dc080a6840c8300403814203000c30800c8d1101688822981400ad020560a01b41144504a2602289c00c00712009801438052180320c0100e0006180028a081a08207045080c00d81200322001a0009220122800910b4018005342288c1006c08207045080c4006400186019060401a2284060320510019000618004910320c0082c4401a22840620032000c3000922040380c007340180005140122101218009088408a0080461464100061801222004120010480020c0020a),
  (0x68c94a64670d11992424283808080808080ff, 0x201c081141000d005a8103016081141000d005a8103016060038408a020450401308803441038210341400340811401008c2045010228200984401a2081c1081a0a001a0408a0080461c648081140408a08026110068820704206828006810228020118408a020450401308803441038210341400340811401008c38c9002e480e3240802c20091c040e0840d0440884200d1002ca2001a09004c200d1040e0a001a0408a0080461c648200984900c4d000c200b080247010382103411022108034400b288006824013080344103828006810228020118ec82020450102282009858064230d9040034200984900c48006810221080344ec820200d1040e0840d05000d020450040232001a1004c24806240034081108401a28006840130920189000d020442100689d9040401a2081c1400340811401008c05e8002e480038280030c200d108026081141000d0103414b50406003892302d600853c00c00c314b40205a81022152da0420245404a2810068881141000d0001860101a2001a040884200d1080260100e1cf001a7c00fd0200a1018009220403844017358041ac0084a4240c00712009892302d000c5b400c2011840884fa040022150090985080c00491008510042856f001fe0006b010000a2801422004120010480020c0020a),
  (0x68c94a8c368b151c2424283808080808080ff, 0x7090000412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26940000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x68c94a8c370d160e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c94a8c568b151a2424283808080808080ff, 0xf820c206000e18000a2943030185810c08881f041840c001c300201a000a2943030185810c088820504102882084a10221004a84800c807c20000c3228c05144900824c0c2c0803a044109408144102210401456b801f5800fe80057048090248023212508632882030b02081c24f008b0812041094204422508606044404642012a10095102093030b02c20480074090019041094081441022104014543030c200c2e080818070038445c10165100b08180025420030c0209881807184018f80c0fe0207180c030b02181110360a061605840c018111040a0820510410942044203e100070c00384407c040c2c0b0818004642012a104126003a04410940814410221040145bc040040347f000400619bc2000300e040a2020504408840824c040a2081108200a2f5800dae0046160400618012a1000c3060445fa001040344b0189f060184050c200c2e08081807008068001866f0803180c00601c9023100741286061204620028a00815286028b820830482182408012440181400412000418008240020a),
  (0x68c94a8c570a931c2424283808080808080ff, 0x1cf00007c020c5808c12086092000412000418008240020a),
  (0x68c94a8c570b131a2424283808080808080ff, 0x26180108c401d0280261000c3120490046420028a008d0928431944100601c20831308030900c2490e045110800a29944404104600740920184942188a308001860046840846200e8100186200984046420028a008d0904189840184806104063124381800988a22145184000a299444000e812403090418800618011a102118803a04006188026101190800a280234241062610061201841018c07d80000c30203180030c0601c200322a620b69410a480a5240c05098492184490c145184128c0460a2800e8202118b08090900c2c200c40130800c3004642b4a805a640000618284c230514248c2124308921820232145106128c0594208c202424030b080312848200e8203188a92029490304a30118740120484820c40030c008131041898401848061008130108c40c6220028a7283001f011681c0b4a804a1302509200c0380018603188a24b08946024a30100741292029490304a301001451041186d8210300e7c82041f041840c007c1004871292029490300601c6103000409809860185810c088a5092060a2814261248608108c4046428a20c65082308091840189424100741128c049220c142612486112430401d040423101190a2883094602ca104610121201858401894061048712d2a0169900001864a1240c1450284c24918424861124304046428a20c25180b2841184048480616100625090401d040631152405292060946024812120831000c300204c41062610061201840204c0423103188800a280782803c0603e0230818007828490a25240c29202801e28ca1200119080c03802342011a2250863288200c0384106261006308120900c201026026180616043022208141040a22001a04109420442610241204840984418111008d0804688046420102602618204138921c0490a1248c2060445490300028a30a0301f0400780c07c045240530013114442ca22003e10228c21840c0800682409081308830222011a1008d10130c1840c0c204861022008c84800c818b810412606160401d022084a040a2081108200a230482182408012440181400412000418008240020a),
  (0x68c94a8c570b15162424283808080808080ff, 0x2118808c9000514012a1451243081200f8400780a528242950814a8108a30801807228c0594240ca300650822041280f0500543045180b08030900c20423140130a04188025440232101807018071840c0012a102a14015028006189421103e10000a280c0380568103e012941214a840ca120610302001a010498a540800186004a840601c8a3016518032841102094078185280c28508902094ca12004126008c8494218ca20852a0400c0380a9420601c61030308030900c205422008150150c0800c8208460406306044401b0400d81040a20811084108c18111006c10036044088408144080288e26007190030482182408012440180c00412000418008240020a),
  (0x68c94a8c570c960e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c94a8c570d150e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c94a8c668a949c2424283808080808080ff, 0xee8006ac800c12080030c0081c1824800ca0406510004120010480020c0020a),
  (0x68c94a8c668b149a2424283808080808080ff, 0xbcc00d76002470440030c91c81770022ba021dd00003304007408a203830b0238580142030c12086090203301019840012440181400412000418008240020a),
  (0x68c94a8c668b15192424283808080808080ff, 0x5080c300c1040230811081008c2044208028bf40039601028406610300c03040806808046102210201184088410051008153bc001960403048218248000a2801422004120010480020c0020a),
  (0x68c94a8c670a531c2424283808080808080ff, 0xe06040061800b11006070a101860902e5808648063d6003db000962016240631206092308001860040e000a29ad40096208248030c12086092000412000418008240020a),
  (0x68c94a8c670a929c2424283808080808080ff, 0x5080c300c1001450020701008c2044204023081108200a259904ecc807e6003b7001ee8006ad000c120860920004120010480020c0020a),
  (0x68c94a8c670b119c2424283808080808080ff, 0x201c0a1018601820081c10221040144200a22045004023040144408a010051102280201180162200b14000c3000c30040580202c0201c0108c400514fc800fcc004080b00051404038008510042858d040c6808034060c12086092000412000418008240020a),
  (0x68c94a8c670b129a2424283808080808080ff, 0x201184088408046102210401440661018581144070c3a0001d0400e81142030c12086090203301019820012440181400412000418008240020a),
  (0x68c94a8c670b13192424283808080808080ff, 0x28406180608201184088408046102210401452941094a016581032c0109200c3048218248000a2801422004120010480020c0020a),
  (0x68c94a8c670b14962424283808080808080ff, 0x146010c12086090203301019840012440180c004120010480020c0020a),
  (0x68c94a8c670b15152424283808080808080ff, 0x7190030482182480006180122200083002090008240020a),
  (0x68c94a8c670c560e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c94a8c670d148e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x68c94a8cc64c560e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c94a8cc68a531a2424283808080808080ff, 0x32a023201200a8280540610425020130408840804c102210401457b001be800f68023b6001bc20030482182408012440181400412000418008240020a),
  (0x68c94a8cc68a919c2424283808080808080ff, 0xee8002e4823724019900803281019410c12086092000083002090008240020a),
  (0x68c94a8cc68a929a2424283808080808080ff, 0x20450102213201219001800e812a880aba021dd000001866e8801544114501430482182408012440181400412000418008240020a),
  (0x68c94a8cc68a93192424283808080808080ff, 0x7780032c080316023048218248000a280142200083002090008240020a),
  (0x68c94a8cc68a94962424283808080808080ff, 0x374020c12086090203281019440012440180c004120010480020c0020a),
  (0x68c94a8cc68b119a2424283808080808080ff, 0x100d1004c208348001860104c40c0384e01400a1888212800514800680201a020130408840804c102210401440030c0202c000c30100d002144010a17aa007f4003eb0013048218240b2810194040ca008650020012440181400412000418008240020a),
  (0x68c94a8cc68c550e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x68c94a8cc68c948e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c94a8cc70d118e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x68c9522c370c951c2424283808080808080ff, 0x1818103a1001d0400e80400083002090008240020a),
  (0x68c9522c370c961a2424283808080808080ff, 0xc0c08012440181400083002090008240020a),
  (0x68c9522c370d151a2424283808080808080ff, 0xc0c08012440181400083002090008240020a),
  (0x68c95234370c551c2424283808080808080ff, 0x4a88006180028a02a11060610009220540a031088020700406202031008150606043030400083002090008240020a),
  (0x68c95234370c561a2424283808080808080ff, 0x928402650062280241501888400618385040c0c2160288c422230414182033040a0049420102c008160080c5ca040181810c0c10012440181400083002090008240020a),
  (0x68c95234370c949c2424283808080808080ff, 0xe5209a6c102d2411e8600402a272006724082001a004162304140040e3920418b402c582172c00a248298224238580186060190280b6027240402818800a280162200c0e1820300124512502f28040c0c2020304800c8084510c0c2000c30010380403800145002c446101ce4808002488c1018402a2080c1080233e81020807000491086250164300b60805b0144940b92011c9080e4820100a8820928608a081248182210211440103800491006073920807090438580042288020700092230c0c40034060610108a218184200320020700092230406100a8a001a02008c084510c0c2100190010380049118203080545000d0080c1040610140c4048600028a012112400b9c9008c002c44940b92040a004c012280024880908802442fa800fb4000606043030400083002090008240020a),
  (0x68c95234370c96192424283808080808080ff, 0x41628026160830020928402a2005940406088054400b282005404060840119f4081c10240048e0e14106082830406036088190280b6103858000186004c90108a2c10240320c0c11400061800e8100248804c91820480030c041250016500c814020b10024880247060828c102440130b04180104940030c240d09206840d920005941820a02092800922201511820306061002648c10240320c000c3001d0200491182030805442008c100460406102030402642fb00082510a9682002648c1024024188190600061800e81002488c10180486002422728040016500c814020b10024880247009442304141820300908800618481a1728043041803030880068040608090c00484400491182030805441018210046008163dc001ca040181810c0c1000a280142200083002090008240020a),
  (0x68c95234370d149a2424283808080808080ff, 0x5a8800145018071080e00213102618204185000d00030c0101a00488404068580a27d08069b04112502d004a3920218805060828285111c2c00805446080c304501820a004884b0144304501820a0084c5cc010481a12c0d02001a1c8090481a1400340e1501080e004c30182280c11086080c20151730200c11406082802131730041206840a4308006802d44160288005143858000186004884040686201404228860610101828928202d050172040a062e600473008120684a034866018390030084c4080700028a0452890019003942385101c2c018811102490181841002a0e15000061800e81184070c1018024422015104060840119cc040181810c0c100124401814004120010480020c0020a),
  (0x68c95234370d15192424283808080808080ff, 0x592823100a021144608a00030c007408012440484c0845102a180120c40a8443045002f402101c1124140824a100a88080d090342e6008010988080d00061828b81009510040a86080c1818404060a24a08702a0c004c4202c0120c40a8444016104228988140c402872006010988150c008070720060109890058408070012a21c2410801503010c0030c007408012446080c2015104060840119cc040181810c0c1000a280142200083002090008240020a),
  (0x68c95234570c551a2424283808080808080ff, 0xc44205c20010188080c4020546a10403d0401ea0001d040028a031088170400b804181810c0c20012440181400083002090008240020a),
  (0x68c95234570c949a2424283808080808080ff, 0xd820181810c0c20012440181400412000418008240020a),
  (0x68c95234570c95192424283808080808080ff, 0x9510128840e8100102a00951012884902483045018221000c3001d0230406140288a04500254404a21240920c11400061800e81182030a0450500a2181820c0610205040254404a21240920c11400061800e81182030a0450500a2181821002a0205042008c074080201c06030830304281110c0610a014410282280510c0c10205042008c28b011820301d0200092207c8003a1001d0400e804181810c0c2000a280142200083002090008240020a),
  (0x68c9524c368c951c2424283808080808080ff, 0x30502004120010480020c0020a),
  (0x68c9524c368c961a2424283808080808080ff, 0xc14080124401814004120010480020c0020a),
  (0x68c9524c370c931c2424283808080808080ff, 0x30502004120010480020c0020a),
  (0x68c9524c370c96162424283808080808080ff, 0xc1408012440180c004120010480020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22770000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x68c9524c370d131a2424283808080808080ff, 0xc14080124401814004120010480020c0020a),
  (0x68c9524c370d15162424283808080808080ff, 0xc1408012440180c004120010480020c0020a),
  (0x68c9524c370d190e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x68c9524c568c951a2424283808080808080ff, 0x1e0100124401814004120010480020c0020a),
  (0x68c9524c570c931a2424283808080808080ff, 0xc18080124401814004120010480020c0020a),
  (0x68c9524c570c95162424283808080808080ff, 0xc1808012440180c004120010480020c0020a),
  (0x68c9524c668c551a2424283808080808080ff, 0x24a100e110080c4040620102a49d0424ea00cc20803c8201f4000124401814004120010480020c0020a),
  (0x68c9524c668c949a2424283808080808080ff, 0x489040012440181400083002090008240020a),
  (0x68c9524c668c95192424283808080808080ff, 0x172083e8103f4081fa040fd02046ea020205493a086f80060c1c061038d020c6818080fa0001d02012a248030a04128b27000340a4003402070861222108512c941364a0061602284063200a0100d03070802430172081b81000061810241370013000b00826240161200322001a002054012a14811099009001d020030c0201a0a1018402a218382489050090c05c8201085108120820119f4081fa040bd480644829200c2640140201a080150210a2080467d0207e8103f40812ed00fd0205ea40275301fa040fd0205ea40261282284447d0207e8102f52019120a48030990050080682005408428820119f4081fa040fd0204bb403f40817a9009d4c07e8103f40817a900984a08a111007920fe000810588040a8c8048040342c9c020c1c00c344d020c68180a44304071429006140825004a840a81c641211840e19005008068020b140034020708210a210851040233e81020030c309110c1071b810000618fa0408095119005008068020b10081524088502094081c2184888421443041cfa0408c1c23b84039e401593806c9403648205c8800030c1422200da081008c10248081208c2c04048602e4101420300d0280092218381678103bc000079046e00437200000a2801422004120010480020c0020a),
  (0x68c9524c670c531a2424283808080808080ff, 0x11a2000c3188444d280828414142030092840204c0102601018bda003ee001962082480300124401814004120010480020c0020a),
  (0x68c9524c670c55162424283808080808080ff, 0x3110800a280c4220541802a05009284020540102a01018bdc0032c41028c10146010012440180c004120010480020c0020a),
  (0x68c9524c670c919c2424283808080808080ff, 0x690400412000418008240020a),
  (0x68c9524c670c929a2424283808080808080ff, 0x360800124401814004120010480020c0020a),
  (0x68c9524c670c93192424283808080808080ff, 0x4a5040ad008d60086b40024803000a2801422004120010480020c0020a),
  (0x68c9524c670c94962424283808080808080ff, 0x12241028c10146010012440180c00412000418008240020a),
  (0x68c9524c670c95152424283808080808080ff, 0x3c4825e2412f12090bd80840e08c2c10d5208012a2010589ea402053420740864805290071a04185032168190244a800254200e0e72012060e0502094900610c1c10a114010384e4060185809801c0410a228906006c100a68404162074080201c0040a800514c032414682120098084628104a14228082144508840069800248a5086122510100ca040e1000a28053420740802118a0412920442100ca040e1000a2805342074080201c0040a80205404038014d1340581080b000e0e0c1c11a9040d480887060200b08207041038428d04146480a1140d40c003682009510040a8041620028a185808821445080c074080024880287000618c900a24013100584610b028cc014483060e04d488028450006c08a1018616023081c720300501c50e0c09128201b412101c0280e230b0100707060e04d40c06a44014228340581a0608910e001b41244a81200c291282300380821445120c84070006c1004a88d520800a1c014d0800c30400a8029a11850a1a91012250484058200b0920098508a000a1c006c0800c30800c800491142030c2c05c80c08706001b41004a8804162074080a038a40185224148407000815000a281008c08046081240409040e8400741003a0100061801222004120010480020c0020a),
  (0x68c9524c670c988e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x68c9524c670d119a2424283808080808080ff, 0x201c0a1700802c2100ca0101a2101c0900c404231010988130c00807084058021189201880286204c30142282001a008070100ca4202c0108c4900c401431026182001a0402a228450102e080d44460622e6040730020a16045088402034142c2000a285098202426086608172080c05805a1102d180a11400bc20284066001612009820194902284003408054400514040380101a00428802142a6c10248c1398040080700203448831124218900c4620140101a060238508a0100ca18188a9806050b022844235202100585cc01004231010988050c4098600143102618188050040681808e142c22408a0508288006800a1898805004068020340c04701ec400b9043031101a888a16040b4222844202f080100e00030c0028a02d180130c00905405a11142280a11080bc20c002c080652408a1000d020151001450100e00030c0203400851004285cc080e600448940800c3020482010a2008508100e0508a000e82001450409041008c95a08730100012440181400083002090008240020a),
  (0x68c95254368c551c2424283808080808080ff, 0x1cd2000368102c070012440b81406b10330823920400162206111000c3392011324109928048805060a043050400083002090008240020a),
  (0x68c95254368c561a2424283808080808080ff, 0x31904182810c1410012440181400083002090008240020a),
  (0x68c95254368c949c2424283808080808080ff, 0xa6c1004228803038369045108e0058c000c30402a230c067240800303800922080c11840708054502482080c1080253ce003b7001f680000588800619c9008992084c940060a043050400412000418008240020a),
  (0x68c95254368c96192424283808080808080ff, 0xc141000a280142200083002090008240020a),
  (0x68c95254370c531c2424283808080808080ff, 0x1eb000e480403108860a043050400083002090008240020a),
  (0x68c95254370c56162424283808080808080ff, 0x75804728103940100c422182810c1410012440180c00412000418008240020a),
  (0x68c95254370c929c2424283808080808080ff, 0x7b400060a043050400412000418008240020a),
  (0x68c95254370c96152424283808080808080ff, 0x3dc001ca040182810c1410006180122200083002090008240020a),
  (0x68c95254370d119c2424283808080808080ff, 0x73400060a043050400083002090008240020a),
  (0x68c95254370d129a2424283808080808080ff, 0x31904182810c1410012440181400412000418008240020a),
  (0x68c95254370d13192424283808080808080ff, 0xc141000a280142200083002090008240020a),
  (0x68c95254370d14962424283808080808080ff, 0x20054144c20100e0108a220c50200320080d00061820151146410a3601080e03080e012d0803605288306280640830b98011cc080190a2146410084c4108a220c5031022398020802c2201511840e25106032144020343548201c490402a23080e730023981014c0309924004228883140800c80030c00855288d40d52089440a0822c080d6001b023080e5300c398011cc08028c8204228883140c4088628064c92008054420094001860802502030810182e6008146410a2540402a228d1031022000618400a8084510406080b088800c80030c01098b00131cc010190a200855264900519042895014688080544c4088001861002a021144101821004a0290c020304108a220c50000c3188111000d0080c10802500a09851822190a200855014860080705002e480150048a002442e60207300826482132500182810c1410012440180c00083002090008240020a),
  (0x68c95254370d15152424283808080808080ff, 0x31482398081cc020e60044c904264a0122014182810c1410006180122200083002090008240020a),
  (0x68c95254370d188e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c95254568c551a2424283808080808080ff, 0x6e100488050012440181400083002090008240020a),
  (0x68c95254568c949a2424283808080808080ff, 0x360820012440181400083002090008240020a),
  (0x68c95254568c95192424283808080808080ff, 0xd820803c8248805000a280142200083002090008240020a),
  (0x68c95254570c531a2424283808080808080ff, 0xdc200482a03108803a0801d020030c02e032520280905406221012508040980204c020317e8007ec0036b800f5800350820012440181400083002090008240020a),
  (0x68c95254570c55162424283808080808080ff, 0xc4420028a031088150600a814024a1008150040a8040626a104488050012440180c00412000418008240020a),
  (0x68c95254570c919c2424283808080808080ff, 0x690400412000418008240020a),
  (0x68c95254570c929a2424283808080808080ff, 0x360800124401814004120010480020c0020a),
  (0x68c95254570c93192424283808080808080ff, 0x7b800000a280142200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x68c95254570c94962424283808080808080ff, 0x6b81075c083ae041d7020eb81055a088926028930144980b5c0832c0449120a44980a4428830702d702083851000c300030cf60200290c364209c8048a401c00688a590080b24c059265200e00a6890248296402006c1164308f9009fa040ac843224c20502223890c1c7040e1b00900c25480e3b40101c2880cc220590e40920a590089221889308240920036080030c102c26b81075c80206d02768047b02024910922184c924044984023305200c4102c2240920034450248228114106283dc0020b21ce40143001a124c04922188930140920a448280a23818382142608a01446d80403681033411da011ec08048124106280036080030c102c20290c040b04800c80030c040a08c302830702029a21408a0a014431d040030c49360016498b201c066116c9400144d122504893010334101d80902482e40240c107060e08c00680590e5200e014471024829640244984124c04e90181810e001860e1921ec0800283402c93290071080e0812414b201224c20926027480c014d101c2880cc2203681014130e38203021c0030c1c32401486031d04284c1144831e2412f120959904bcc80465b02b320930c0a1402886043902490791048eb045664120b24ca401c249809244300534284058014130c30280e14428051186052101c0c5044066113140301c288500a2289063001a0c30280cc226280614028860438926024910c038512101c070c90183826b8104a0960618146282214028860438926024910c014d12591012c804070a20330880a0983370128258314110c30280cc2262806140288604392c804070a24b220124c04922181b980c8905016499c802860034249809244300534284058014130c30280e144280510c1c12448280a4302890614028a101c1080b0964020290c24482892602c900c64882224c043790179900838508a24180a42228051420382101612c804493016480632441006d027680440920966412f3201070a114483014844500a2840704202c25900892602c900c6488200da04ed0088124102c932900700504c280510c087259008926024910c4202c224c2005342812481e6044fb002759010030c1408a040b049024820c50006c10801500030c08141080250190600807036c100201c08314006d020282600896120490af1010390e4b9041aa410500a2628063140a3d8101c80c005681029088db803ec08036c024b90401984406d027680408160a4902851308628144203824422806914600700320c2491092c80449301248860044b09024800f180320c040b0401f10c9201648060044b071e0028d80648120190602058204038488452101c00f21807b08354822580292488400d1148031249028c5028840704884500d228c00e00641849221259008926024910c648820a3205200c40112c240920036051260228111033089da011ec0800641808160863a200225848124648140a26100215404038492050a0444c500c924426481212018471e00183810078c040b0401f10c9201648060a360192048924421b6040a0444618140112c29c41644228513088407029c41403c612488428111314033248040cc2206418240308100e0ab41100f18492210a1304c500cc92010330881906008070d000e5201a324091080e0d90821408a0a26102058255a80c88450a2611080e0538828078c2491085022262806649008198440c830480610201c15682201e30924421426098a01992402066110320c0100e1a001ca4034648122101c1b210428114144c2040b040ad026007048031224c0401a2236c024b20124018912602e4024489441801c00e14407482144c20db80206d0276804081608591086dc01972080b22100da040d01c00f8800896060e2051b0048061006c0a59009080e091288249809801c00c8144910c48031224c200a430281111b6010148440030c92442480312591012c810924424886125910008070628141464098a0180ec0296408680073400999248005681008960148452c80404038449840c20385182218e812409200360502482d90060816081c289c8048c900c146c03240910248228111006c100360592208b6600ab4113d88020905c36e00db9007d81006d804972080330880da040504c92442488613249011261008cc148031019060080704812400688a049040a430102c11408a083140800c80030c040a0ae190271c1095608254c1164038b220c029a24b20101c2892c8808920c0290c01906008070102c840924000c300504cb86409c704255820b201c59106014d12590080e14496440449060148600c830040380816420492000618028267b0100e382124d80079062c80716441948038029a24a20501c28928890052180201c040b2102490926c0254c100ee040cc22079062c80716441948038029a24a20501c28928890052180201c040b2102490b864080896000c3071c10926c003c83164038b220ca401c014d12510280e144944480290c0100e020590812482cc036511212c880628144885101c2840807091288489602101c00504c0661102908a5900902482926c001dc08198440f20c5900e5200e00a68928814070a24a22401486008070102c84092412443124d8003b810330881e418b201c591065200e00a68928814070a24a22401486008070102c8409240604380061838e084936001e418b201c591825200e00a68928814070a24a22401486008070102c840924249b00077020661103c83164038b2304a401c014d12510280e144944480290c0100e0205908124802c8729007102482964020385125910092218386480290c01643902482964024b22001486092218102c8248860148600a4228124840920964418022580030c3001a1fa00370c8159806bcc0256441922580b8640acc035e6012b220c912c07b0102e1902021540030c081640100e00e14207481029089f201271c109560803c83164038b220ca401c014d12510280e144944480290c0100e020590812480c08729007008070c900c0141322483102482964020385129007128814c900c4490601c289080b0028260201c040b2102490864504202c0100e020590812480018600a099080e0a40345200e01c28948068052180201c324031080e002826449062049052c804052112cc416558200a430040382c807244b000e14284058014130100e020590812484b22001d2040a4227c8049c7042558200f20c5900e2c8c1290070053449440a038512511200a43004038081642049203021c600343f40040da052e410840700018621016148038d90820290c01906008070040384b220244b01080e096402449840148600c830040380c6451e241200618102c86801334003912602f8240942608a241805342628220201c1444986181462806140289644180a4300641808164204920f1209284c13001a0a0144b220c812480c0870a1304500a23080e0290c01906031d10800684b201244b00c00684910c420383244100c8140112c0290c2049210248259106142608a0144ed0040661101b4080a09800618800680201c18a088504b030c0a314030a0144b220c052180320c040b210249078904942609800d0500a259106409240604385098228051184070148600c83018e88400342590092258060034248862101c1922080640a0089601486102490812412c8830a1304500a2768020330880da040504c0030c3f40040a684c50440403828893164e00c5304e40184b201224c05c8018e40481860518a018500a2591060290c01906020590812483c4826001a0080703080e0330880da04c500c280512c8c11800d1000d004038184070a0144b220c070a20330880da04c5028600342c9c02001a0080703080e0330880da04c500c28906142609244300c8140112c0290c204921024825910601b409da01050982280513b4010140c450982600341402896460895304e40184a20521016112602c900c409240604385098228051184070c30280e1440661101b4098a018500a2591064a20521016112602c900c6490420492092610052180320c063a20a005c4910c032050044b00a430812484092096441850982280513b40101984406d0202826001862001a008070628221412c0c3028c500c280512c883251029080b089301648063248200a4300641808164204920f12098930140920b244100ad02070a203850a101c0f9009800680201c0c20380cc2203681314030a0144b230460034400340100e06101c280512c88301c2880cc22036813140a1800d0b2700800680201c0c20380cc2203681314030a2418509824910c032050044b00a430812484092096441806d0276804142608a0144ed00405031142609800d0500a2591827200c251029080b089301648062049203021c284c1140288c20392c8046281403a410a3205080e02805131403244b0006d024910c64884204921024825d8089860501c2880cc2203681314030a0144b220c9440a4202c224c0592018c920840924124c200a430064180c7441400b8922180640a0089601486102490812412c8830a1304500a2768020330880da040504c0030c3f400524c0450228102c12409208314001b0420054000c30205042009436c10001450401280b21c912820290c124c04922188930140920b90091c80c0284c13001a0a2418502281838208160920490418a000d82000c3040b0800618926c0033410198440ec04028340c741164039b2500051340c107244a09225028930140830b90091c80c0284c13001a0a241850228183822409208314001b0400186080250db04010282400640320c0100e0048600028a0121100a6880e1440560a14483210160208b00641800896040b042058428114006c10801500030cc910140920a448280a4300028a2498098a0880504c20c501402880da04022580030c4801520490402258102c100186040b2001b0420054000c30401280504c1004a106280db041225100028a0201c12049010282029a20385101582992402628224202c00a098022580521808164204921000d01004a18407060e052c05089301144832400a8418a0280511408a0a1304c0068010aa02908b90050c5028c002c48944000a2808070481244498081984406d02102c10816120490401b040030c400341204909024820c501402880360850222768204b0142400a802258102c100186040b21080e0280513001a0042a8418a0052117200a32409192082c920164880b000b1225100028a0201c00a09801b0236c1048944224c20926028407002b4400da040c05405211008550a3204502226007060016040b04418a00028a0201c2400a9024820112c2409200360430710c9024649008042a8502226007060016259009080e0912880301501984451308102c110628000a28080709002a44980a0490401b020112c01b4080a0986d8200030c080250006181028240064012110048a00244276c007b4000012440180c00083002090008240020a),
  (0x68c95254570c95152424283808080808080ff, 0x144820006180122200083002090008240020a),
  (0x68c95254570c988e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c95254570d119a2424283808080808080ff, 0x350820012440181400083002090008240020a),
  (0x68c95254668c549a2424283808080808080ff, 0x1800e030908805442058248062040e08a11100061848026040e0800c310248281061480150e3040c80482841424031020118508a003e80007412400a80c222102c140920803a0800618081c1040230a114050828480263201200928404942010aa019088092840642201221009142400a80c222102c140920803a0800618081c1040230a114050828480260085500c844c804804034009140080c471880024a1019088048849004c480260125100c844c8048081c1400340100d002450020311c6200a114001d040028a001860092840c2420321140034000c300244248026240132400a80215403211320120100d00245002031142608e3100508a038c04040e0860038205822005408025190050710280112c01f403000b03001c024a148031204904508282845024013040b04205846402404023000c30103828106100186204905200c438c101420a1201881008c20151012508042a806422024a101908804884024500482e2401319009002450020311c620080544200946611003088800618cc20838c0201d4080124401814004120010480020c0020a),
  (0x68c95254668c55192424283808080808080ff, 0x9510080c4040620102a6c8201984100750203e8048805000a280142200083002090008240020a),
  (0x68c95254668c94992424283808080808080ff, 0x7d020060e081038400186100a88b90080b6022e41037020040b043001c081c11720100f20401d0228406100a899011102490081c4000c3080151f40802e41037080a4f201b00881800e0816081960804844020b1300380090c0024424006437080a4f201b00881800e081608196084168220151100a8860e08dc20293c806c022016c043001c102c1032c1009088041620243000910900190402a2201510c1c1016c1007904812414890500e244402a200186320220a1110400a8fa040172080a1018009221004a7f000000c30075026e00437200000a280142200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26640000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x68c95254670c519c2424283808080808080ff, 0x915000a28c90280482c02215018845224149002a724080a30309004c2841400893000c300030c00b1103580a44a0861830001860394081d88120054c002c022150188a00c4420122a00186000a280c422e480472408120098718200081c01a4800428922502e4804039408100e006122f680081dc081ca04090580018603580800a280c4220442a008510080c47180800c0e1420300d2080690200083002090008240020a),
  (0x68c95254670c529a2424283808080808080ff, 0x12508044849004c28414001860a16043001cf7000d1980b9c4009220ce7010031140120a9c8030948184a4050a14440d82294828480150e30409220c0122c001860a10509004cc002c0085300c4440c4500112403110b1c8800494203111026110188845082802031001860044840807000e820014520098409054024a1008909200985082806e100310c040b042058410c4200186040128103821800e7b80079c4009220c011240089080c444049420311102611040b04040620030c008908100e129030a33012488329c841ce40006e100014501b841004c2c002c008530092840224200e111420a0a114008070480620310c040b04205840030c040e0860039ee001948185198081b84000514024a1026110080c40061801121024150e3100402a21004a7388000c4440030c20151040e09244180224801121018888092840622204c22081608080c400618011210201c252060460a2031112488301b840103821800e08160800a28400a820151018888006181008c9480a03108b9c080c620238c023188200124401814004120010480020c0020a),
  (0x68c95254670c53192424283808080808080ff, 0x4688400a8001860c0072400a9004c2284061420a040b04023440018608161080150009220091c001860207040234480068040e0860a1800618802616c802060039b2040024a114228000c3001d02004911420a0801502009406a200081300409804062f7000fe8003641009200c06a0803500800a280142200083002090008240020a),
  (0x68c95254670c54962424283808080808080ff, 0x81c2146200401281008c910a24202c01c4905098218c0a4003400a6880e144620510822c040128d1048384480822c100585000d00028a08025063028205821800e040e0a44289080b007124014d101c288208b01004a310288a130410382029a114640820704708901045808025063028c803862121008960a3100400a800d82000c318844406d0248026040e10a31002009408046014d11a20900e1440368114260a101612005410458040e086003802258024a208160a04921000d01004a040e1040128c40a228c401002a0036080030c62111240130042a80494207210040e10a31002009408046014d11a20900e1440368114260a101612005410458040e086003802258024a208160a04921000d01004a040e1040128c40a228c401002a000618c4222480260085501c84020582102c141128a400a83071007680008962049058005848026300380a2611080e020151000c3040b040061818c0a400340a3100800c8912880c0070042a80e4200028a0201c0120b801b0202031146080a30080e44007208039008012440180c00083002090008240020a),
  (0x68c95254670c55152424283808080808080ff, 0x150880061800d81002488150280c4420028a02a11000c3001b020049102a05018844052420102a008150080c4c5208d9040488050006180122200083002090008240020a),
  (0x68c95254670c92992424283808080808080ff, 0xf600814260860e08d4808284061002a00061800618081c10c0070a114020582102c24b504003a040c830fa0405b6007da0025082820054001860207043001c102c10816125a8214b4020018602d8081b2400c8300640a7d0202db0025080c00491400341ac410d620828582401308600385080c2841408160800c31000d00641800740802470400a800186208308190600c0548006808660816c04205821800e248509a8090400a8490a4352081a900982448c002c009160128a00061800e81142030805452c05006c11480151200983001c0091c142030a10500c8300602a08160800c31000d020054000c300429882288081c420032000618400a86a024352081a900982448c002c00916000c305080c2015102514003a04022480112101211003a043001c04831040e08190602058200186012180805445080c6b1041002a000c3002242040387d0202db003ed001800680201c1001900061820054358820100e0d4048600340241892009801c1480261010588207040c830040380c0070a10502058220054001860805440224241144142220207040c81480068200320100e00061820054352021041849220c60070012180044840484420151000c33da003f4080b6c009420300124420094b7800ff000000a2801422004120010480020c0020a),
  (0x68c95254670c94952424283808080808080ff, 0x2070820094080467d0200036040c8300030c0816086003810382fa040354823e8100d4880284500320c000a2810384800680201c000c30205821800e040e0be8100d520800d81012110048a002442200547d0200082c40a0620403800186100190400a8f604072030040128a69055b402aba04416c04ae80557c00bba00604185ec8006a404200b08825040c8300028a00186040b043001c081c1040e1082504d5208fa0407d0207e8100ed801fa040bbc007e8103f408076c00fd0205de002005146a4041422200488401438284140105888214420094064180201c000c30d404818e82304909a9011f4080f6020350120600380a430102c1409240028703070405b08014d08a26040b60210458200b09a9010508282005401058a001a1f4080f602003205390180c00e02085104023000a280486001221012110a34105080c004917f0000006180122200412000418008240020a),
  (0x68c95254670d11992424283808080808080ff, 0x2144010a10201c000c3001d02004910201c040b0800b2808046000c3120098c40280030c040e0816a040c05828444200b0809098c40a062014240130044981038400186100a8820704400a80804600186040b043001c05a81730023000b120054e6010012131881400061862014240130805440030c1004a73020017a00088540242600741040b043001c40161008930207080030c2015114228120098c40a062044040e0804499000d001126100a89ac410800c8280d10c007244a05225042845024013398041cc00805c900089300c644402a2001860802500ee04402a2081c1040e20805442009428584000c3016a040c0580030c1420a0128a01038228450001860a10503001c91281489413981018005848026310281881100c058102c21420a0201180061820151000c3398100088546204401213004499000d02015114228000c30508281800e48940920099cc02091282730020180b0402a20018608025017240080706a404002488042885080c95a0873010000a280142200083002090008240020a),
  (0x68c95254968c531a2424283808080808080ff, 0xc24200186030888150180494201026008130080c4cc208182810c1440012440181400083002090008240020a),
  (0x68c95254968c55162424283808080808080ff, 0x26482122014182810c1440012440180c00412000418008240020a),
  (0x68c95254968c919c2424283808080808080ff, 0x1a41060a043051000412000418008240020a),
  (0x68c95254968c929a2424283808080808080ff, 0xca208182810c1440012440181400412000418008240020a),
  (0x68c95254968c93192424283808080808080ff, 0x8d11900500030c924420c60c001244802c22cd04865c0e36823e60808cb0146506132c10516085102a4903839006051608c830403288801245906029002a0c1c20156104688404131102230805440030c5102a4903839006051608c830403288b20c05200541838402ac208d1080826220446100a880061804162200541760840409851228900620c60c1900500826220446100a8904188023440102644110b900300092240161008d0a208a0a27045100e102e10a207006b0418c180c740104188c8028200540105880409910450020b11002a0040991045040161368824c10385d0233040e364808c103851602001861820708054401d022891401ac11900500030cc8301100a8863061a20509002a1c6820a2c11104505100e200b08082c4c8028512a26881400d6080030c9002a1c6820a2c1190602401614411080124548038c820c01ac1320c80c802804034000c30104c4802c2011a1441140012451044201026132280082c4c8028512a26881400d6080030c9002a1c6820a2c104c8a040161008132208846081cac81101ac10006186081c20151288070038299028200e8159e007ce003e6080640441002a000c30110a20824113228190140006186404400741022144104821004a7b80019c080ce0086740003a1001d0400e804182810c141000a280142200083002090008240020a),
  (0x68c95254968c94962424283808080808080ff, 0x449040012440180c002090020900020c0020a),
  (0x68c95254968c95152424283808080808080ff, 0x26482122014182810c1440006180122200083002090008240020a),
  (0x68c95254968c988e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c95254970c53162424283808080808080ff, 0x4880700f2051c40218282031089d6011eb000639044710400f20807b00182810c1440012440180c00412000418008240020a),
  (0x68c95254970c92962424283808080808080ff, 0x40064041208401292c04406418001862400a91260200d82006c08090888228820c5000853060828400a81004a04124020904800c8893010320c00360801b0240064041208401292c044893010320c00360801b020242201218000c3008070fc0409b608224c04071449002a0141300360801b02040380089200908802242fe000fe8005db001ed000182810c1440012440180c00412000418008240020a),
  (0x68c95254970c93152424283808080808080ff, 0x3dc00007904182810c1440006180122200083002090008240020a),
  (0x68c95254970d11962424283808080808080ff, 0x4038008510c20380790403d8001e40a98061fa001e60207300826482132500182810c1440012440180c004120010480020c0020a),
  (0x68c95264368c551a2424283808080808080ff, 0x494201c22010188080c40205466110040608184440030c8ba80330823d0101e800803c8201f400012440181400083002090008240020a),
  (0x68c95264368c949a2424283808080808080ff, 0xc48842044633201199041e801020151008960a1611a00c004034200321202980a63005138142c0b44480400a80112c100a8989108cc820d1021680140e3900c4884664107a004080544206820598c31221199041e801020151081a08044b0ea20840064029888120b802154400644092080ea2007d0064024001860a1604cc8082015131221189140a221891308320120100d0800c80030c032c08104c5020c21838101c4500f209a00c0010aa0298881901801d0201228009108090894d82008451001452001a0c4884664021802c0805442069051124688108e3901050b06244201c51124e04cc820d004818407080544206826244233208340120c4884d120168880b44084c80283005868024040d046101c20151008960042a8ea2086402440920989108cc804664107a0040805440225828584680300100d0c4884664107a004080544206820598c31221199041e801020151081a08044b00a6220482e008551d44100751003e80320122049040061880068142c0999010402a2624423122814443122610640240201a000c300cb020413140830860e0407114d006040034144490600b028581020988044b0402a26244233208199010071446402468024204921000d0010aa4ed0040f2080a6220640604228803a0801d0201228007410100d1000d00028a0121800488404844a6c1008026040130400a8080c20406080061912502f40407a0020012440181400412000418008240020a),
  (0x68c95264368c95192424283808080808080ff, 0x203043050c00f84330110c2c1061228d03013200a0100d1060e08906140825100585a00c0892414494080e2840a81c06406020988100d00061803e8001a05003a04048601828601d500c0160c80480845100740800c30080680540e01c508104c4068140243000951060a1801f0866022185820c2451a0602640140201a20c1c1120c28104a200b0b40181124828928101c5080fa0004860012a102a070190180c3420540e030d08c2450012380824a45520a2ea01a048203a8101f40019050c80280030c00951009088041620340a00248a001a1000d0664103320100ea80c80480845100740800c300806880068009d20a1604612220340a33201224a09124148104a60190bd00412807003aa0100a8a001a0600b0183843201202114401d020030c0201a015039000d0481a101c508082c402748285811848899801806814664024494122482902094c03217a0082500e0075402015100950a001a0600b0183843201202114401d020030c0201a0012440c80c04131012180040a9a00900018604060840131e8080f400401e41000a280142200083002090008240020a),
  (0x68c95264370c531a2424283808080808080ff, 0x1ba006003820151200b08120a9a00c00845140034000618400a8080c103108803a0801d020030c3a00a100585e80103001c100a8800c31004c2f4004036410188a00dd000482a680300211440051480068000c30801501018206221012508040980204c0203155e006be00377001f58007a0200012440181400083002090008240020a),
  (0x68c95264370c55162424283808080808080ff, 0x18885a009020c5004228800618200980028a03108815060101840540a012508040a802054020317a0200012440180c004120010480020c0020a),
  (0x68c95264370c919c2424283808080808080ff, 0x690400412000418008240020a),
  (0x68c95264370c929a2424283808080808080ff, 0x36080012440181400083002090008240020a),
  (0x68c95264370c93192424283808080808080ff, 0x4060a00984090620091c04125040d2000618491a001a03019060048603005803648340181000d0491a01802c1005840680cd0060008d20190600807006c9001218004099fa001f4004248c2124605a00900018604060840131ce040f70007a020000a280142200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26835000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x68c95264370c94962424283808080808080ff, 0x20054200320120b902482f4004449440180a80a422052180085500a098024500598c28886244c21024820030c5a00c0c00700a430064187a008060e04c500c0568831601344105a2402d1101184073d00205190420151310311801c00e142066813140318b009a241028c82200b08805440b318052117a00418a018c48846206214641100584402a25110c689043d0041e80106280631221188189a241028c82200b08805443071005218032050148440b11c0568868030204184024420122853608224a05e80084006404228900190418a00122101211000618005146a98018128bd0040307028902a03340b444040504c800680091401c2840e90228984146410a3204600b0511240320c004885000d00122802cd201c2858224228984146410a3600600b0d00600320c2001a0024420728101413015a040b70800d1103850b044845130828c82146c00a3204600b0d00600320c004885000d00728101413015a0400618012280091081484402450012210290c01c2899e0414938144905304484006180824a240d0819a080e144070a10385081d20831d04628142c8c20c30283070262c101802c1801c00a430d006003851019a040ed00028260c7c00e34200a2385918418605060e052261030058146c034018001b020030c02cd2124e040c830012210201c1d4411a00903031131403244c040e14205b8102b4081c288a2218d00480290c2d904095904f4010350c08c0070d42426a9012c9c018a018c50286a90403dc001906031d100568860890b40121000d06a1811800e1a8484d5202593803140318a050d520807b800320c063a2182242d004802dc4015a200225818f802ac825d4410ab6011db0082dc0815a040e1448006803dc01a86045190228c82146c001c2880a2680640a0334098a0503011cf401031608015a218224260070680242001a00b7109d2088290c060e040b708d0060400340632280b11c4ac82354900c0c5030702183843141100a4c40ad10c11210320c1801c1000d0059a440034144491000d0e6011c781098b040d530028c82146c00c0070d524018c8a02c4700a4c40ad108244a0c1c0b04485000d0059a440034144490513088006802c47014c50307021838401498815a21822420640a40034016691000d051124029089d4410a2608d00480018622990514c820668103b40016e100504c0112c6803000360400618800680089634018001b020030c400343d00403071000f883160801da01a24025110c489840a36000c054052110290c0042a9a00c000d81001862001a00b348cf020fa008060e040ad1062c1048980944490a26080602a029088042a9a0090800680018622990514c820602a0334081da000b70804038014130048a0024420028a03851019a040ed00028260290c0209289034291308081a4000c3005342064180201c004884a224800d8118407060e04600b0800685a00c0042a8600b03001c0290c019061e8020183813140318b009a2402d11011840734018005342c11212889210058401b023080e0298a060e0430518f401002b440148600e1440640a03850a001a0802c2300580290c2001a00b5180640a02dc2340180c104c62c0228982000c30618140482e0c1c0860e11e8020056880290c0148440215400d81400341005840c81405b8431031189108a2608d0060001862099440504c62062081a08044b001b02800683141118a018c5804d120168880bd00800245001221001453d0020519042015102dc20c302912414051340c1c0860e10600b06a980254c0b0448492702481a1200b0b401200c83081061400340042a9000d08106102dc2144c100ad02070a27a00401c285020c262062314033448205190420151680240148616c8204ac827a0080c30280905c183847a008015a2001b0280068200b0819029e8010052180385101c284c40c462806316010a3208402a205b8428982204184307020028a680303d0020c500c62062312210a320800514d0048200b08805440c81405b8428982340181020c20122100914000c3102482a6c100289a060e04c50281828631228019a085190430058300380148600a0628920a60890b40181020c20030c04125020928802c2a6c10249c0920685a0090064180201c000a28048600122101211224a05e800820c5004228800618200981004c000c308015010184080c17a0200012440180c00412000418008240020a),
  (0x68c95264370c95152424283808080808080ff, 0x892a0039500a26046003881062200b08028701028c2094100248880150084622044640130815a21a00c007408200320108c4020548928844940b40110005141004c040613d01000e8400741003a0100061801222004120010480020c0020a),
  (0x68c95264370c988e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x68c95264370d119a2424283808080808080ff, 0x7b0000012440181400083002090008240020a),
  (0x68c95264570c919a2424283808080808080ff, 0x6904183010c1820012440181400083002090008240020a),
  (0x68c95264670c519a2424283808080808080ff, 0x1a408012440181400083002090008240020a),
  (0x68c95264670c91992424283808080808080ff, 0x1a41000a280142200412000418008240020a),
  (0x68c95264968c919a2424283808080808080ff, 0x6904183010c1840012440181400083002090008240020a),
  (0x68c95264970c91962424283808080808080ff, 0x1a410012440180c00412000418008240020a),
  (0x68c95264a68c519a2424283808080808080ff, 0x1a408012440181400083002090008240020a),
  (0x68c95264a68c91992424283808080808080ff, 0x1a41000a280142200412000418008240020a),
  (0x68c95264a70c51962424283808080808080ff, 0x1a408012440180c00083002090008240020a),
  (0x68c95264a70c91952424283808080808080ff, 0x1a410006180122200412000418008240020a),
  (0x68c9528c370c960e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x68c9528c370d150e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x68c9528c570c950e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c9528c670c550e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c9528c670c948e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c9528c968c950e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c9528c970c930e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x68c9528ca68c550e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c9528ca68c948e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c9528ca70c530e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c9528ca70c928e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c9528ca70d118e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x68c9528cc70c918e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c95294370d148e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c95294570c948e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c95294968c948e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c95294970c928e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x68c95294970d118e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c962a4370d118e2424283808080808080ff, 0x101c004120010480020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)


private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst ++ b8.map Prod.fst ++ b9.map Prod.fst ++ b10.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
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
    if !(!(pA.elem 97) && !(pA.elem 98) && !(pA.elem 112)) then true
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
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97) && !(pA.elem 98) && !(pA.elem 112)) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA - 1) (_hfD : (true) = true)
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
    (hfilt : (!((filterPool poolA A).elem 97) && !((filterPool poolA A).elem 98) && !((filterPool poolA A).elem 112)) = true)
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA2 h0out hbr
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => h0out (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hf1 : (filterPool poolA A).elem 98 = false := Bool.eq_false_iff.mpr fun h => hbr.1 (h98 ▸ (elem_filterPool_A 98 (by decide)).mp h)
  have hf4 : (filterPool poolA A).elem 112 = false := Bool.eq_false_iff.mpr fun h => hbr.2 (h112 ▸ (elem_filterPool_A 112 (by decide)).mp h)
  have hfilt : (!((filterPool poolA A).elem 97) && !((filterPool poolA A).elem 98) && !((filterPool poolA A).elem 112)) = true := by rw [hf0, hf1, hf4]; rfl
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hA2]; exact checkK_2) hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H4 :=
  R38Unit21Proof.solve_all
