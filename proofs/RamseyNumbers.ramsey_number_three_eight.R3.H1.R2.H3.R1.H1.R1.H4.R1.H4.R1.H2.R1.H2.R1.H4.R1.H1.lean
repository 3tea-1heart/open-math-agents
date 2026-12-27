import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
  (0x64c5864c670d0e1a2424283808080808080ff, 0x3e0800124401814004120010480020c0020a),
  (0x64c58654570d0e1a2424283808080808080ff, 0x3e0815300950280a81045408080124401814004120010480020c0020a),
  (0x64c58654670d0e192424283808080808080ff, 0xc8006500a098030409450600e0040e0820710442a2ca05003a1104314540288800642a02c151028e05025002a340c0b20088c018204a28028161802859000ca0141080251802899000ca0121300508100e00281c00e8103c8801c06003608001860080e0050380092201b0800d80800a280142200083002090008240020a),
  (0x64c58654970d0e162424283808080808080ff, 0x1f041402821820a08025020920f0180782800380c060a040030c0101c0c1440012440180c002090020900020c0020a),
  (0x64c58664370d0e1a2424283808080808080ff, 0x3e0825c010d018068082340408012440181400083002090008240020a),
  (0x64c58664570c8e1a2424283808080808080ff, 0xd820183010c1820012440181400083002090008240020a),
  (0x64c58664670c4e1a2424283808080808080ff, 0x2a0604440a2c8042500920188a14024240062500a0840131d0180e81807405001b0440d8220482a039808060380c450062214a80618028804942a012450090980288c014204c22031108080c40807000e8200186000618020380028a280173210500e2184484a58180ac0c80c49401984201251027140440a2c802464003180304c01c0081c104e2801b20990048c8006300609803802009806228012510881454028208046540c08600392a0280502c5009200705001d02a012100186000619442220482a0014528050410382c804264011003a0409054600a1640032884440030c0101c300511400b80e2184484a0cc21009498440a2681826420a2c0c8160602c8024640031803042009809c50540c08600392a02801c1400186000618026220028a540c08074443001c1105811028b20108c0144062280201c000c3000514013110402300061802038a0124500a09400b80d90422051340c13a041190828b0301640223200919000ce8041540c08600392a02801c1400186004c44005140101c000c3280504800c40502c007408120a8040629500c031088012440181400083002090008240020a),
  (0x64c58664670c8e192424283808080808080ff, 0x24851652082c0c049480c064180301501b044220b09002c540c08140b0094504244250092003a054024240062500a0b2011190048c8006018170190600c05406c11028160128a001d02600a1300510090899000ca0121300508100e003608001860080e0050380092201b0800d80800a280142200083002090008240020a),
  (0x64c58664670d0d192424283808080808080ff, 0x3e8083d0140c80605d4806da0803001cb68105b48025016032038ca4400018632901160602ca014480162a06054024804a280281528048590048600e0000c328050590088c8006124288128a00a054600a164021180288206900203400186280485900482006164022320018c01420403800d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x64c58664968c8e1a2424283808080808080ff, 0x1f040304181004c041242e050170600183010c1840012440181400083002090008240020a),
  (0x64c58664970c8e162424283808080808080ff, 0x1f040304181004c041242e050170600183010c1840012440180c00412000418008240020a),
  (0x64c58664970d0d162424283808080808080ff, 0xf8200945104a6084013010490b81405c180060c1002d020180e0c18080360801b0218308002488050280180c00412000418008240020a),
  (0x64c58664a68c4e1a2424283808080808080ff, 0x201a0080c40030c600e040032000a280203804034000c3100188400c20030c500a0980381000c80028a0080e0100d0400c200186500a08201292a01806111530900012440181400083002090008240020a),
  (0x64c58664a68c8e192424283808080808080ff, 0x482a29500c6c0063001194028810951081a0b6002940282600c1600131200a920058a0124500a2180304c014424151630110231440cb0860451581823180c0d0502084580c0070425440c04c42450080261803058004c1034148016080184400c20243001211254031402820804a00a07003a0403608001860080e0050380092201b0800d80800a280142200083002090008240020a),
  (0x64c58664a70c4e162424283808080808080ff, 0x1400b8988141818a4a80a189281606401800e581809200a98004c62481028162804914024200d82000c3000c31442229500c03108800a298004c06228500a0980304c01c003324014d21a0a81c034001a8602816280491402c0024a2110289200a83001c08458006c0806038220b010341480160188a020098600c130050b00099402820804a00145000c3098830682810c1c086506090054e01817005225406060458b030402215009289402486248103114000a280061806211028160036040301c600a100988bf20020030c0101c3005130009940282600c13007000cc9005348682a0700d0006a180a058a0124500b0009288440a24802a0c00702116001b020180e0882c040d05200581004c30060b00099402820804a031141802880030c0030c0080e0100e0005144c422024170110a80c460a0124312409400b9f8401bd200d8180b720080fc201818a4a80a0036080030c0030c00988800a28c4902b032058180ac0c10d05024802a700c0b000994422206228300510100e0005140030c00988800618020389d8044a8060140b00c422020316ec000012440180c004120010480020c0020a),
  (0x64c58664a70c8e152424283808080808080ff, 0x42945c0340062a8301541391009c820103410c0070108c58004c600a2600231a0a058004c600a230050b00118c014242442600131a0a209c8201818a0c007044150dc14010a51700d0018aa09c8804e41002118840d058008c11054600131200a9b00146808a3414418030560250b010c581842804900281c6e4804a806139100848a0424420181700c0b85c5026e0a030051282145c0340c04543414418028810582b03200c0072c0c0560610a0141600131200a8c01820140e372400140b140248a012127220180289000c8082c12401510914084884b0301500a0b00098dc5000532818194019a040605c0140e372400140b14024820061085289391006064211054081a08600380281cc004660013282145c03404e41024015282145c0340082c15819006003960602b0308500a0b00098d05104e41037050005038dc9000502c50092180284484a2400623005100908804860fc040fe4005a0a043001c10a510882a060e209c8204245008026180304d0114a012400a07080184048600242231241090944100940140e006c0806c20005140101c00a070012449c80401b0400d808006180122200083002090008240020a),
  (0x64c58664a70d0c962424283808080808080ff, 0x1881c04a60b807018584001b8100d07006e118508882054614033001183001c10344500a230009890054600c102914180381402824802a0291428049140242600e0006c104013140282d800c0c0070b4a04310380442a03888825305c0380c2c2000dc080683803708c28444102a30a0183001c4802a02910840d11402881004c10030b0009940282001866b40230a18003708c0026081a0a400b00504c00d810422c280505402c0001863007020019020688a0141500a22001902009809451616082c0c10c08a2682a07c0a0006a19402c01115160013040d0520058a0141000c3040130c01824802a0291418028410094600a210030b60121b0018d800a6140318028540242040386f400000c3002d020028a009088012440180c00083002090008240020a),
  (0x64c58664a70d0d152424283808080808080ff, 0x68281081a0a400b0c0142c004604a2128050490054600a1500908180b00c0389604402954025108484a26828160013040d052005809442500a09a0a058004c8205403016014aa01288424251400320801846942234a11035088d28446942206a111bc084058443001cf6800801451a0a040484c0865100dc4006e0420682082c130050b000980a5500028a4b00c2580a12c018a0851514283806809a8200945034140935040d0540c0026081a0a400b012884a014134140935040d0540c002648016280504128842425100dc4000a28c0182600a1240153da002c01c0fc04092128800a2810094a2920300512580600a550052a14b006208151c034030321514901350418008c1800e04a281200a8c0144a01214b0060219440e828052a84102a38068060642a292026a08006e20037021034160023060038128a04802a30051280484084620028a0201c080184400c21004c300508080d16d200a290426a01000c3001b020049100a050006180122200083002090008240020a),
  (0x64c5868c670b0e1a2424283808080808080ff, 0x42b0430b020780a51180ba03000262201314500a0b2001801d0201c1408260980308c01820028a0080e040144200a208046038060012440181400083002090008240020a),
  (0x64c5868ca68b0e1a2424283808080808080ff, 0x104c1000c3004070200a210051040252d04043190418e80038060012440181400083002090008240020a),
  (0x64c5868ca70b0e162424283808080808080ff, 0x82c200145000c3002622a0144500a080360403830070183006118030420982001860080e02012810094100516e60077a003f9001cf800038060012440180c004120010480020c0020a),
  (0x64c5868ca70d0e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c5868cc64b0e1a2424283808080808080ff, 0x1d050326202a248500a098030401d0201c0600988804c50005140101c04026020130209822a3083a0601803081009810051550822a8c00a890474480450060012440181400083002090008240020a),
  (0x64c5868cc68a8e1a2424283808080808080ff, 0x10690104c104026000c30005140101c000c30d04456820207c0200740806038c01840804c08028bf80033a208bd10003e080012440181400083002090008240020a),
  (0x64c5868cc7098e1a2424283808080808080ff, 0x20d200404c0804c00186000a28020380018658088b88301840c0c204230061020130200a2fe00083e080012440181400083002090008240020a),
  (0x64c5868cc70a8e162424283808080808080ff, 0x20d10006180028a0098898030401b0201c18000c3004070100980804c08260bf0102c01840804c08028bf2003bd001cf80003e080012440180c00083002090008240020a),
  (0x64c5868cc70b0d162424283808080808080ff, 0x7e40073a010e0904b0c11786400a8c2002d0401681001860036049f010cf80038240aa8411546008a00c00a050012440180c00083002090008240020a),
  (0x64c5868cc70c8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c5868cc70d0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x64c58694570b0e1a2424283808080808080ff, 0xe950000e8100c07004c440262868181282110108c4c014204c30300508080b18401c0028a0080e3f0103c41146a288325208bcc00e0904e804212128992a04d0302600c161025004c518401c0731000740806038026220028a340c09803040e030c200e600230040700e61010442000c3153040a98042a3015518001c03150280a8104540808012440181400083002090008240020a),
  (0x64c58694670b0e192424283808080808080ff, 0x1e8200e01801b0800d80800a280142200083002090008240020a),
  (0x64c58694968b0e1a2424283808080808080ff, 0x119201c090a0844600a2500920a088408262a012100741000c30104901045004120841108ab82055c026ae0035108001d020180e00988980284c0182600a161015228431402822822104120aa8501402880180e009888421281029850422500a20a088401d0400e81200310411081049020061151808104c404058001860080e1a0a058008c01c140380a000c3002038001860098880603801d02082480412084110800514aa300038060012440181400412000418008240020a),
  (0x64c58694970b0e162424283808080808080ff, 0x412410018800618800640412408018408462082416002318028404058fc04084120841109f8101d0c0200145004071a100c8204c500a2008c90c0144282212821108018410482c004650090800c31a100c04231040a6300098c01445042260023280504504422006104120aa85014028800d8100c07004c44c0142d080641026280510c0144282212821108018410482c004650090800c31a100c04231300511410898008ca0141040a60a0884400c208241550a028051001b020180e00988980284080700202c151c081c060020387041168601006e11a108401314001861a0a04c0182c0046500a082090454602aa140500a20036040301c01311001453f01038401c70482684031c1205a18042a301550a028051140282070180080e000a28208a00824108221000619fc001aa300038060012440180c00412000418008240020a),
  (0x64c58694970d0e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x64c58694a68b0e192424283808080808080ff, 0x693031045008221062144300b08a00e30060b2802940282104500402501e44001d02001860080e001244308140790403d800632080e01801b0800d80800a280142200083002090008240020a),
  (0x64c58694a70b0e152424283808080808080ff, 0x1b8222f81106808a341441710405471007a10006c0800a280203800491500a2020128208841045003d08003604005140101c00248805038f89005c40203d0401ec000e01801b0400d808006180122200083002090008240020a),
  (0x64c58694c64b0e192424283808080808080ff, 0x2a201000a2801422002090020900020c0020a),
  (0x64c58694c68a4e1a2424283808080808080ff, 0x41140208842006101110bb8083dc201aa1400018608890410098fc040ff0004a8c051e208af100551800012440181400412000418008240020a),
  (0x64c58694c68a8e192424283808080808080ff, 0x3f8003be00001b0800d80800a280142200412000418008240020a),
  (0x64c58694c68b0d192424283808080808080ff, 0x202c10030a80504100980202c10030800619402820804c082280411085d6000202c50090bf8003a8804ae9006a2082a8411546008a00c00d41006a0403d000049100a05000a280142200412000418008240020a),
  (0x64c58694c7094e1a2424283808080808080ff, 0x2013020884fc040ff000634030a982054c0215180aa8c0144240a2104510808012440181400412000418008240020a),
  (0x64c58694c7098e192424283808080808080ff, 0x3f8003be00001b0800d80800a2801422002090020900020c0020a),
  (0x64c58694c70a4e162424283808080808080ff, 0x660a084e09c12098008ca0144006c080706010688104c16840334300854602aa140500a0800c3002622600c1000c3004070c01820403830050b00118a084406211082213720084448220061011108a8c05dc041d0c0200145041140208840804c7e0207f2003fc001dd800551800012440180c004120010480020c0020a),
  (0x64c58694c70a8e152424283808080808080ff, 0x7f00077c000ac80401b0400d808006180122200412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26835000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x64c58694c70b0c962424283808080808080ff, 0x1009810442500a0bf0103b9800de800179040bcc01e1900d0c10686011c120954208aa30045006000c3002d020028a002488048440180c004120010480020c0020a),
  (0x64c58694c70b0d152424283808080808080ff, 0x208a00804c0822128050579801be800fe4006ba400aa82055402382410a8c2154208aa30045006000c3001b020049100a050006180122200083002090008240020a),
  (0x64c58694c70c4e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c58694c70d0c8e2424283808080808080ff, 0x407000a2802422002090020900020c0020a),
  (0x64c58695170b0e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c586a4370b0e1a2424283808080808080ff, 0x802a28050400618a01214b8041a0280400c220061010163d8083ec081fc040d40c0861605260180701800741000c300051401318001860616040e030680a07b010480184800c4280a16001328049140242013180380c1a0280084620028a4b8100108c40e0500028a0201c0130c004058f7000aae0815f000af010d7800007408060380262210054000c301c030d018068082340408012440181400083002090008240020a),
  (0x64c586a4570a8e1a2424283808080808080ff, 0x10054740603a06012a0289500c740600140d1200684204a0802a020318302221104c30061020930c0182600a160013003a040301c01311000c32a04818004c600c154090080184200a800186200310108c40d840042310101501aa20005143013102118804c44045420028a4a80c2c04c19010cc004660013108128c0142950180882c2c04c19010cc002621025180284c0182600a1600130108c4026220028a0406306443001d02023a403a120074440f0184485831150008a843241811058580983202198004cc00462102518028401d040028a00186004c440301ce804260013108128c0142600a24a80c064830890b0b01305c0883a01099010cc00460014530009884094600a1011508108c4045420028a4a80c2c04c170220c8086740213001198004c4204a3006081b2052601c0513160013108128c0142622a064043180284045420028a02118b00098898a046c400c906188a80890b0b01305c0883202198004c4204a30050800a28484a29300e035408144c5d00847c840fa4206541202209800e8160013108128c0142622a064043180284045420028a02118b00098898a046c400c906188a80890b0b01305c0883202198004c4204a30050800a28484a29300e03540bd210201d020180e02898ba0109f80819504808427254030322181811154090044130c018418111040632a048001d028006400c07004c4400514600a1600230801840d840950182242c01d090026221920c0882c2c04c170220c808610030b0011884094600a10201c000a2804748074242242c188a80045421920c0882c2c04c170220c808610030b0011884094600a10201c000a2808462950182242c01d090220b0b01305c088320218400c2c0046210251802840263004038001450108c4026220030c02118804c440455006828001450100e00986000e81011d201d09003a220780c2242c188a80045421920c0882c2c04c170220c808610030b0011884094600a10074101b080080700028a00186004c440301ce8042540900080a80030c0101c540a02a04115020206c10036010012440181400083002090008240020a),
  (0x64c586a4670a4e1a2424283808080808080ff, 0x30060888904200a8c8042640032540514460210151500a228050410388222416402101cc400e41854c11aae08004c50006186228151180b200183380400e8100c07004c440030c06a88001450088a004442a012111120b20090400c2c80446400318028409860022210201c003a08005140030c2242c2a0611d0300950180350501b0440d5020720c00186188a0430b080984a74020980305b0808222416c220000a2944602c8042080a8840544c0182c8006500a08201183380400e8100c07004c440030c0101c0ce080012440181400412000418008240020a),
  (0x64c586a4670a8e192424283808080808080ff, 0x19000ca012450090980288c01420202a64003280484c01420403800d82000618020380140e0c2030190280092201b0800d80800a280142200412000418008240020a),
  (0x64c586a4670b0d192424283808080808080ff, 0x28048404058600e0000c32c0444b600cdb0047f0005280396d020b6900500a0b201119000c0202c300509802894028220061640220610503080c0030c50090b20018c01420403800d41006a0403d000049100a05000a280142200412000418008240020a),
  (0x64c586a4968a8e1a2424283808080808080ff, 0x7c025a0900104c401d020180e50090804c442209894024007408060394028202c2200988820530800c4001864a00a2804858008c9404400186100188504422006120031020904104904ac8230218980284941146a082151440a8a04504420202a00145008a88c014402c2202098a54031c0340b4120350501802840f0140180e0281c180285a800cd44025a0900104c40405455c10551c02a0c045450200e8200145000c31ec801e4481650431282293a20862c820c9821ab2012e8080131854180b806052601cfa800abe000aaa046822207c020074080603802622b4110000c30040700f820b41043514000124401814004120010480020c0020a),
  (0x64c586a497098e1a2424283808080808080ff, 0x50442a012101013180285840c0c2044500a0b0810810298a01440406518030810490082410802a3f0102006180018602618280485840440030c000c30080980404c0423101013180284584220780a34140803a040301c01311001450080998400ca0121300508100e1f808100e8200186000a28080700028a16108a88611c4104e218050090980285840440030c610032744417a20007c0234140803a040301c01311000c3004071fc00157c0003e080012440181400083002090008240020a),
  (0x64c586a4970a8e162424283808080808080ff, 0x2a0c05a1028d08060c9808036080030c0030c0098881e0180c8142c211250450a8a04d41100028a011510a088540248a0121300510080a98401cd0806151409a8281402420403800186000a29602222a2813504127444000514a830161c0331f0018f008bd10003e010036040301c01311000c300407004544a012450090980288c01420202a011510c04c4326026a0820c888b4201940242600a10201c3b8082ab8200030c61007342018d4140600a160023043141402c0600e0100308108c40263050c3068610342091a100c6a08235050180284080700202a5e080af44000f80400d8100c07004c440030c0101c6001301902801b020180e00988a804914024201318300509802880030c0101c04065003608200a80030c0080e0006180262207c02350410190880c81404231141108108c4220980640a00186300118218a000d8100c07004c4450442a0121500b0100188200a800186400321a8300c01424204a1003082032801b0410054001860040700030c0131103c031a82080c81404231141108080a800514600a2200310080a8d4104a014458088aa0c050409c1104c00dc20070600c81400d8168428000c30005148204e0c982006e1000618c004658088843140322886a0824e8882f44000f8041104c006c080603802622ee020cae083b8203dc081001860802a1a83008409408248041209a8205fc00107c10351400012440180c002090020900020c0020a),
  (0x64c586a4970b0d162424283808080808080ff, 0x1fc00155c102be0035e0017c200aa300002488050280180c00412000418008240020a),
  (0x64c586a4970c8e0e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x64c586a4970d0d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x64c586a4a68a8e192424283808080808080ff, 0xc0182a014104161080184400c20804a010150080a8c0142b4104350411a8a009401401b0800d80800a280142200083002090008240020a),
  (0x64c586a4a68b0d192424283808080808080ff, 0x32801944442b410162211351081a8808c800e24015288c8128028c002601016180284c0144d4006580a80233041398006038240150405440030c1005460023280504c0182600c130050b50019602a010151500a0800618200a80804a4a022020128400c206b046822135001803708c00460466084054410582a014130060825141ae004074064b006328029a800cd440204160824160118a210151500a082012810094341507d0207f8003f41018a286551c03a8a0154504369105a08800061808068544140802a1a0b00a8828d440430060b0009928048600a10201a080184400c20202c0802a020128d0504fe000ca00a020b08c018409442080a8b500180d222b41100300e32802940282600c103488a08131ae004682810c807258030c0182d40066a201040545402820804a040252d0500200a8082c24a00a180308128840030c500a0b5c010c0182069114102635c00800618682810c807258030c0182d40066a2012d0500202a2a01410402501ac11a0884d400600dc2300118119821015104160a80504c0182094506b80101d0192c018ca00a6a003351008105820905804628840545402820804a040250d0541f4081fe000fd040628a1954700ea280551410da441682200030c0048e000c396d200b410400d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x64c586a4a7094e1a2424283808080808080ff, 0x202a2020a6300511802854428040062000c304015011884fc040b10c0980304bb800fc8008ce01003a040301c07211001450100e0006180028a0098886700864222e20a0710c02c84400030c0101c266201a0b003388019c02007408060380e422082c104164180304005140101c0802a0082980445800e820201c000c30020380028a00988866029c404410151510a000061810094fe000a660106704144240a2104510808012440181400083002090008240020a),
  (0x64c586a4a7098e192424283808080808080ff, 0x7f00067d001be00001b0800d80800a280142200083002090008240020a),
  (0x64c586a4a70a4e162424283808080808080ff, 0x802a0006180061801311300508082a80807020061011108a8a05dc041ee08080145300099402820212c11120806038218a000d820802a0006180061801311001450100e0400c20222115140bb8082c01821015150090800c3002622600a1000c3004070080702a28811120880184044422a281770105a8208b980400d81080a8a80511402820028a00186004c440030c100544ec020a8a04d41045cc0200c07020129f8081fc800ff000677001bb00019c10351400012440180c00412000418008240020a),
  (0x64c586a4a70a8e152424283808080808080ff, 0x804a30060840151f90012a28800d84000a28020380140e00248bf80029c804b0904350411a8a009401401b0400d808006180122200083002090008240020a),
  (0x64c586a4a70b0c962424283808080808080ff, 0x6f400000c3002d020028a002488048440180c004120010480020c0020a),
  (0x64c586a4a70b0d152424283808080808080ff, 0xfe000db48017d001be0004d40258482000c3001b020049100a050006180122200083002090008240020a),
  (0x64c586a4a70c4e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c586a4a70d0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x64c586a4c708ce1a2424283808080808080ff, 0x20d2000618a012160013188300100980804c100308108c40486204c3000145004c500061801c1400c0701aa040dd001901458088aa0c053a020c0026026182c044510058a83014a8182740418004c042317e800557040bb800dd8000350881aa0401d020180e0098880061800514040384e802064030c4140620823104080124401814002090020900020c0020a),
  (0x64c586a4c7098d192424283808080808080ff, 0x3f8002be800df00000d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x64c586a4c70a4d162424283808080808080ff, 0x1542408802c5009228048410098a014160611018860c01441980a550900150c18004ca012450090980284100980403860611000a29a18402224155090088905402484006204026280505100582006155090088905402484006204026280505100580222801110820131a18802a30100c0700360801b020030c151842a842002d040030c006c080603802d02fc800ff000577001bb000aa3000024880301802814004120010480020c0020a),
  (0x64c586a4c70a8c962424283808080808080ff, 0x22a201015372011e0940a2382551c0380681506089c01403a408140c404542ca00c0c00e0190600c81400d82000c306444432602ca00a68403280484c0142040386f400000c3002d020028a009088012440180c00083002090008240020a),
  (0x64c586a4c70a8d152424283808080808080ff, 0x650032a0d0044582622c021a2106243010682c0046500a09803059400ca834011160988b00868841890c500a09803041068208348040263a850161280600c218418a400d0210a29c04822a28108128c0184c002650090820d200e84094058682212c2140312181801c4801a3806808a8a04204a50090820d200e8400403802118800a28c01840202a7f0004080a8400c2600c10802a2f2401612080741003a01000c3001b020049100a050006180122200083002090008240020a),
  (0x64c586a4c70c4d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x64c586a4c70c8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x64c586a5170a8e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x64c586a5170b0d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x64c586a5270a4e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c586a5270b0c8e2424283808080808080ff, 0x407000a2802422002090020900020c0020a),
  (0x64c586c4370b0e162424283808080808080ff, 0x10058511a02a0605d0280a0144040a3280504d01408006402118a8048408462a0121340500080b1ec40101b8100c072dc80144602d28060882a0d08440e61097010006c1000c30020380018600988800a29ed001d78004b80401c030d018068082340408012440180c00083002090008240020a),
  (0x64c586c4370d0e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x64c586c457098e1a2424283808080808080ff, 0x600c1100309a8205d4080ea002750103a8401d4100600a16101130801950280a8104540808012440181400083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26160000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x64c586c4570a8e162424283808080808080ff, 0x600c15409008018408462c002601015180285ec04154450340c0bd80226cc1076600000c3000c318004c04231021188080a8ec9000202a30050bd8082ecc000030c7b00441f008d030201311001451a0604ac8101930108225019028684a06208a2b204151140ac8806818130060b00118ecc009500c001450d08606842207c0200988800c300030c0101c7b4004036052f01097c006bc0001f04150280a8104540808012440180c00083002090008240020a),
  (0x64c586c4570b0d162424283808080808080ff, 0x2081318008c600c230060840161ad0100780a00c0700360801b020030c00b40b5e000aa8202a301551802a050150208a8101002488050280180c00412000418008240020a),
  (0x64c586c4570c8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c586c4570d0d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x64c586c467098e192424283808080808080ff, 0x140e00248a5406069410aa104350413a8401d410001b0800d80b2810194040ca00465001000a2801422002090020900020c0020a),
  (0x64c586c4670a4e162424283808080808080ff, 0x45c82688c05d018005034640122805059000c600c1006c10006180262219c02039060d0940204a208c4220031080184006182224145c82688c04d0304e8104740c00110a8808e0c8024500a0b20018c01820212c006c10006180061801311028160d0940204a208c4220031000c3044482020aa0111400888544602e80c0500a0b20018c018211054006c100061800618013110cc030d0940204a222241040233f80026c4200028a64003280504c0182081c10802c000a2800618022280111081886010382040380802c000a28800c40222810030bda0020061822241081288889040e418362010ce010036040301c013110802c067008204a200d8100c07004c44444820028a4b904000c30c4502c8c02740a01803059000ca0141040230006180203819c101b1040012440180c00083002090008240020a),
  (0x64c586c4670a8e152424283808080808080ff, 0x3425004660928038d0304e81042a2281591012a0285640208128806c2001b020028a0080e001244ac810e80c0500a0b20018c0182a0141040e0a804859000c600c10014528050540242c800630050806c20200b020061100308080a81008c01b0400d808006180122200412000418008240020a),
  (0x64c586c4670b0c962424283808080808080ff, 0x2b83115c188ae0c406e040030c600c1089240231081008c10058740a035a0212c0301005874060003609f5001de8001a904000c3002d020028a009088012440180c002090020900020c0020a),
  (0x64c586c4670b0d152424283808080808080ff, 0xa8600028a0802c32001940242600a1040230080b1d02400202c10030ada8016d02001b81340c1045141d0280e81802aa08000c3001b020049100a050006180122200412000418008240020a),
  (0x64c586c4670c4e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x64c586c4670d0c8e2424283808080808080ff, 0x407000a2802422002090020900020c0020a),
  (0x64c586c4970d0b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x64c586c4a70b0b152424283808080808080ff, 0xdf00000cc100660403b0000186002488024440280c004120010480020c0020a),
  (0x64c586c4a70d0a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a),
  (0x64c586c4c70c4b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x64c586c4c70c8a8e2424283808080808080ff, 0x4070006180222200412000418008240020a),
  (0x68c98634370d0e1a2424283808080808080ff, 0x1f0418e040c700454140b1c0403010c10046040611e0500f0300181810c0c10012440181400083002090008240020a),
  (0x68c98634570c8e1a2424283808080808080ff, 0x1b040303020028a0080e060610d028068104340808012440181400412000418008240020a),
  (0x68c9864c668c8e1a2424283808080808080ff, 0x1f04160480b0208581008012440181400083002090008240020a),
  (0x68c9864c670c8e162424283808080808080ff, 0x1f04160480b0208581008012440180c00083002090008240020a),
  (0x68c9864c670d0d162424283808080808080ff, 0x3e082c090160410b0201002488050280180c004120010480020c0020a),
  (0x68c98654668c4e1a2424283808080808080ff, 0x100d0040620030c00988800a28020381800e300a084314021884081c1040e200aa880494422051240132808a140442601444003402071033880a0241628061805042009402031028160080c40905c07d1003088803a08006180101c00145004c440030c661200ce010012440181400083002090008240020a),
  (0x68c98654668c8e192424283808080808080ff, 0x401283001c1045800a07120098c02481004a60016021545820b04e4106081c1a061020094081c1300922821440a058a02416001612009940450a0221080250215449c820c103834043180491410a20502c50120b000b09004ca0228100308431449c82068086581408c0a88c0248a0851028163000b140450a024150110b6c0089004c02422012181805046054460124300a209054549602d8048028163000b010382480265011428088404844302a230092180510482a2a4b016c0240140b18005880068040e0920099404500242210030be050140482db002b00a0820119f60010140e00740806c100030c0101c00a07001245be00001b0800d80800a280142200083002090008240020a),
  (0x68c98654670d0c962424283808080808080ff, 0x240133000b0c02c040064100308453049500c681c0081608600381038260141340d00110a9404829002a60016180490c0242d80600c1c10c0a89080b0b02a02540a04116001b0400186300a0a001a0400c24a8242401301c450307044ac4025608018070840a8f4220981512101616054010458006c100061860542e032000dc0840b043001c6012410030a400a9420a20601c6002621016160540681820822c02314001b04b0281300a2003608208b0b02a000dc090019140442a024160026022150d0380b02810068884116140482a022160026022150c02884a984354c01e0a098c050302a2110a8a001a1b0090681c0000c3398880088541800e4801504116010aa24ac10340c2006e10037020602c4202c2001a010382a024150110b000b0118a060124300a20885440030c4a814758204672083001c9002a2102a020704103886014460026280884400c248026300a0be81029500c1004a5291008018540442a024160026120099b0090200610802512a018c02420403852904000c3002d020028a009088012440180c00083002090008240020a),
  (0x68c98664368c8e1a2424283808080808080ff, 0x7c106a8020012440181400083002090008240020a),
  (0x68c98664370d0d162424283808080808080ff, 0xf820d6020002488050280180c00412000418008240020a),
  (0x68c98664570c8d162424283808080808080ff, 0x3a081a0500d02086810100a050012440180c002090020900020c0020a),
  (0x68c98664664c4e1a2424283808080808080ff, 0x19c10240131c0c04440a2d002450114280980c028201c1400740980485a0018a024111028b40111a0048a0228501301805040382800e8130090b40031404820804600e0a1804900905404422262032888c00a05c681810ce08063108338804802638180888145a004860124300a0b4003140482a026011028b40111a004860124300a0b4003140482a0260040232808a00382800e8102415011088040620030c300a08207042068220061680223400900262860121680062808840a05ca0228024150110880a05ca0228024150110880406200e8100c07004c44005140101c31088860e10330301980c38180860038d0302681846880c1a0700307081980c0cc0c3c05003001ca02416800618050410382081c468024003a08006186014110030b40111a004860121680062808840a05ca0228024150110880a05ca0228024150110880406200e8100c07004c44020386014130090b400314044220061028172808a00905404422028172808a0090540442201018b400314048260141081a082011801d020180e00988800a280030c06482032408012440181400083002090008240020a),
  (0x68c98664668c8d192424283808080808080ff, 0x38180a001a1e0082f01017810092009806054a02214e8061b920140450a022148016000618006180403404023340180048600242204023180505fc0014e4100c0071a06040654460124018151804840c828d00240201a280980006186014168022340030449820302a50110a808a0c0242a02286801234003140442081c1000c3000c300806808046100308090c004844d004800d41006a0403d000028a0024880284402814004120010480020c0020a),
  (0x68c98664670c4d162424283808080808080ff, 0x241700b68004944024a102a110120b80a8440203103a0880603801b0400d81001860120b805b40024a2012508120b8040620542200c0700360801b020030c03b0801884402d04a622000a050012440180c00083002090008240020a),
  (0x68c98664670c8c962424283808080808080ff, 0x158c0cac606563032b181958c0cac6061038210341300a08801845630302826080260e66025630318381200320231401008c062a200dc0bc0105e044001b8101413023141404826012408026180505a0050a0221680303400903b8211f8108c00701d0449582019d10024170180a80e8220282650110a408b0e060800d82006c0819060c02826012110030a001a0d03401800e340c0b40120c02821004c24013294880048442006168024340030c02420403852904000c3002d020028a0024880301802422004120010480020c0020a),
  (0x68c98664670c8d152424283808080808080ff, 0xe820001860024880244402814004120010480020c0020a),
  (0x68c9868c664b0e1a2424283808080808080ff, 0x22182001a184048c200c50120803a0403828104c1001450040701008c0804608028a770033f001fd000e7c000012440181400083002090008240020a),
  (0x68c9868c668a8e1a2424283808080808080ff, 0x20812940490a024100740807050209820028a0080e0201181008c100517e80067e0031f800cf80003e080012440181400083002090008240020a),
  (0x68c9868c67098e1a2424283808080808080ff, 0x85608d084568420b4240501242809040262201314300a0803a0403828104c1001450040701008c080460802881f040d42086a180250030012440181400083002090008240020a),
  (0x68c9868c670a8e162424283808080808080ff, 0x8260800a280203808046040230401440f82018c820c6c00012440180c00083002090008240020a),
  (0x68c9868c670b0d162424283808080808080ff, 0x41304200a21005104023063208319020180e00b41005a040061818d8000a050012440180c00412000418008240020a),
  (0x68c9868c670c8e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x68c9868c670d0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x68c9868cc6498e1a2424283808080808080ff, 0x834800186000618026220028a0080e02013010098104c1040260401440f8201930103e010012440181400083002090008240020a),
  (0x68c9868cc64b0d162424283808080808080ff, 0x202c010160110c00884434481551041a8411d4400ea1006502032808194010ca004002488050280180c00412000418008240020a),
  (0x68c9868cc68a8d162424283808080808080ff, 0x209821005164024320030e820207c0200a050012440180c00083002090008240020a),
  (0x68c9868cc68c8d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x68c98694368b0e1a2424283808080808080ff, 0xc2410012440181400083002090008240020a),
  (0x68c98694370d0e0e2424283808080808080ff, 0x101c00083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x68c98694564b0e1a2424283808080808080ff, 0x88600442261014308030d0280681043408080124401814002090020900020c0020a),
  (0x68c98694568a8e1a2424283808080808080ff, 0x6002620812805844022a1501109a0481404c001c140201a000c300030cc004c4102500b08804542a0221340902809800382804034001860006180262207c021608881d018214a26c11002098b000b02109401c060098880061808068c004c41025280884d0240a026001015000a280f0142c11100c07004c44d8220001860080e35d001d0480a0248511600b0444d82200131100e0a004c50005140101c000c32a0c05d0480c004c50120a0812940490104420822837c003ee00100e816bc0001f040d028068104340808012440181400083002090008240020a),
  (0x68c9869457098e1a2424283808080808080ff, 0x8560b2043180098a83015a5081490180f8044a10600e0a000c300030c34c112508301e0280301c0131103e08000a28104980403800186000a28026220180e026181a04808408c200611821881d018215829484202118b000b01018c021a400c07004c4540442a0260001450100e1000d04006410030800a280807004c3034090008098ae820001860080e35d001d0480a024812128a521418a01807c1008560ba090003828c004c50124280904005140101c0822800061820884df000fd80075c02001d02d7800150c09a8600d028068104340808012440181400083002090008240020a),
  (0x68c98694570a8e162424283808080808080ff, 0x208a010442600262081282108c2006120032020930d02400030c0080e000a280262210442006c12590800cd02e80480c6c0005e05080b0c004c41025042118400c24006404126000c3002622080c6340900411080030c0101c0201c000a2804054a830101015280885ee0015780803e0400603801b0257c006bc0001f040d028068104340808012440180c00412000418008240020a),
  (0x68c98694570b0d162424283808080808080ff, 0x1404822006155100ba8101d4010ea020751003a840140442c2028610061a0500d020868101002488050280180c00412000418008240020a),
  (0x68c98694570c8e0e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x68c98694570d0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x68c98694664b0e192424283808080808080ff, 0x140e0c203003a0801d020443050110b08030c02422006102211080184208a008046010163f4003be00001b0800d80800a280142200083002090008240020a),
  (0x68c98694668a4e1a2424283808080808080ff, 0x31180b000b0c024248026010551804900425804034000c3000c30026220028a02098b000b0c0248601602a218171008c028207d040842c1f140008262601240842c08018580058544302e20130883003a22623016388201cc10208a0c220c6082c01cc114450401d1160026180504208a0080460822828890001d040030c00145004c440030c0101c7e8007740113b800dd8000ce0806700944440a22085110080124401814002090020900020c0020a),
  (0x68c98694668a8e192424283808080808080ff, 0x1be00001b0800d80800a280142200083002090008240020a),
  (0x68c98694668b0d192424283808080808080ff, 0x20118208846014104023041108400c21840600186080184c0282a024850120880184208a008046010160080b0c024268181300a0820119404c0c202400186180485840180804650120a80920c02820030c30090b0803140490a02411003084114020884c202800d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x68c9869467094e1a2424283808080808080ff, 0x1200980414c0222c50114003a08080700030c000c3004070005144a106585408a8e206094201d81501109200980a068948300c2c1003a0403828184064a608288c058a0184a10603908800a28006180101c000c3004c443382019c02150c09a8600c4240621043108080124401814004120010480020c0020a),
  (0x68c9869467098e192424283808080808080ff, 0x281c18406002488d3045b6008a4a016280631406001d0200186002488d3045b6008a4a016280631406001d020018600248805039f408101b040080e3ec003be000a4a08350821a86009400c01b0800d80800a280142200083002090008240020a),
  (0x68c98694670a4e162424283808080808080ff, 0x6300944440a2208511008012440180c004120010480020c0020a),
  (0x68c98694670a8e152424283808080808080ff, 0xa07006c20005140101c080688610180c81400d8108228180505b6005fb000d0120890944084620643050124280904036100028a0080e00503800922c004c03218180510c0282a024850120806c2001b020028a0080e0012443080c06422010150080a8400c2104500402337c0003190401b0400d808006180122200083002090008240020a),
  (0x68c98694670b0c962424283808080808080ff, 0xc601000c3002d020028a002488048440180c004120010480020c0020a),
  (0x68c98694670b0d152424283808080808080ff, 0x400c2c20246100628090402d040028a50120b08120400c2c202861006180504208a0080460c641000c3001b020049100a050006180122200083002090008240020a),
  (0x68c98694670c4e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c98694670d0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x68c98694c64b0c962424283808080808080ff, 0x54c101a2412a8820d4208ea1007510032810194040ca00865002000c3002d020028a002488048440180c00412000418008240020a),
  (0x68c98694c64c4e0e2424283808080808080ff, 0x101c002090020900020c0020a),
  (0x68c98694c688ce1a2424283808080808080ff, 0x20884e814074180000c300380c013110098a003a0801d020030c04026041108c0282cd00850120819445f808195c10041a42001a0208a00804c02816003a040380c0131100145004c60006188006804026041140006180028a009888140b00884ca024103288bf01032b8200403401051008285fa001fe000cec083760000030ca2281668020012440181400083002090008240020a),
  (0x68c98694c6898d192424283808080808080ff, 0x1fc001df00000d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x68c98694c68a4d162424283808080808080ff, 0x4114020884c80446400628888144410a2201002488050280180c00412000418008240020a),
  (0x68c98694c68a8c962424283808080808080ff, 0xbf000ef400000c3002d020028a002488048440180c004120010480020c0020a),
  (0x68c98694c68a8d152424283808080808080ff, 0x1fc001df00032482000c3001b020049100a050006180122200083002090008240020a),
  (0x68c98694c68c4d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x68c98694c68c8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x68c98695168a8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c98695168b0d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x68c986a4368a8e1a2424283808080808080ff, 0x1104c4102501109802622540240161128092010494280a12a02204015010184a0241020988a02840051402c22300b0000c30800c8aa24041025150110200a8080c21003081e0280a070741206a8040a8a08082620101c001450080a92b8200202a50110803a052b82095c1008e282809052b82095c100101519168004054041311a08881f0080262295c10010151916809470805c300101528088404054280a13a2c0280904501420824a100308104c40051402c2250110950090200a895c10362c0257040238a0a0241140508104c5404905404450120800a294044280068140508080a92f800d50080882c28088430b02a024114050950111000d0341306a8040104c40051402c22501109500909450c200610882c0d04440f804013110101508018540482540442a022280904501420824a400343540200826202c22251430080a8400c2a0241009888080a8400c2a02412a0220104c54049054044501208a02841049480068010150441600f8400202a50110a57040f8a000202a3a090128238200a834150546088ab2080061800e8103c06108139aa0102a28200741000a280061801311088260d0445544808204a2a02204015010184080c103e0201f040d0302741046a8082a88040030cd50045514000124401814004120010480020c0020a),
  (0x68c986a437098e1a2424283808080808080ff, 0x1005461007008098c02422a1a0010130801840030c0780a00740806038026220028a0c2c0861444202a297808040608a8605f4081fa100b50823f80032f800d780003e0835401150502d5010350c00012440181400083002090008240020a),
  (0x68c986a4370a8e162424283808080808080ff, 0x200a8d500430092300131404820423103e01063204108a210c50006c0806038026228a20a410253d048154480c004c006c0806038026220824a50110a08128200a810151000c32a882054502280a10321101902850142080c104061354101480626818403344006e103182210c50006c080603802622064220014506261154090aa0604203818058000618400645512020812954402a022160026000618200a8080c210030b54081aa0082a2815511001902808462a022100145004070038300824a03205000c30026220180e0c4c0863601544102a2814202c0a028402038040386a802062605544101891115140aa8880026300030c032050108c401b020180e00988a808840051420061040608203080030c0202a03e08354020d0302d5010551400012440180c004120010480020c0020a),
  (0x68c986a4370b0d162424283808080808080ff, 0x35802150502e2120300920150c140442c200c300908150c0040580202c1405086344031b000168100c0700360801b0270150300a20a02840030c1005404061180504d008c07c1003c03388881c42088407002118a80885404c010c5061030100190c02887011102a18062444501421898108827000618200a8080c2100309a0604c0242d60080c48a0a028408462d6004340c0b88880c0242c200c501108080b001b020180e00b41005a0400618d60200024880301802814004120010480020c0020a),
  (0x68c986a4370c8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x68c986a4370d0d0e2424283808080808080ff, 0x40700124402814004120010480020c0020a),
  (0x68c986a4570a8d162424283808080808080ff, 0xa22c00c4c08624183022810054000c32081294cc02a760003b403a09015060200d8100c0728092002d0401681041262809054044246924d011080360801b020030c50120a081294044200d8200688800c31404828204a0c08a0431418401cc820c00b408060394044200d82006c0800c318401ca02410862821c121d0090c004c34090288a041018c1811421027208128218a0400640412600360402d046812000145000c314842218984000c304015140442c004c1003081d080084620180e50110805a0802d020030c02118808a85404420168200b40800c3001b02c200e741202809049501d4b80aa540768088540482d400c2a00e0c04c457105d400c18098a80b09d0480a02415115021016060262680c22801a15a03057901301313406106360008462500346a0063a0901404820fa08951c08604500474829381836d0043140400c24006410030b50031d0480a02410862808018410498d4048011d2062610200a8a830150110a08129d009000d8100186005a040301c074200201c0108c5404420028a34090003608040540741003a011a0500d020868101002488030180281400412000418008240020a),
  (0x68c986a4570c8d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x68c986a4668a8d192424283808080808080ff, 0x45441844201150808a8940482ca00a340d01d0440c02420030c000c30100d1fc001540242e0030104c49004c184500c203040544a8048001860201a300130c0242040340018620e92140490a024101a11008a881008c0804610030861018308845402400186000618080682006110030820118040547410400d41006a0403d000049100a05000a280142200412000418008240020a),
  (0x68c986a467098d192424283808080808080ff, 0x80460802a000c31000d020061300908080981008c100542003208018400618601210201c3d2101f4081fa100ff0007da0021008c60141525041a8410d43004a00600d41006a0403d000049100a05000a280142200412000418008240020a),
  (0x68c986a4670a8c962424283808080808080ff, 0x4544a0221300908080a84a48207481240132101600a062064224102530803940482601240c6200801844a48248026300920631018009884058501208140c40c84420061040230190c140442a024165005162090c024818c40100308801841008c022a2300908100e14a41018c100c601000c3002d020028a009088012440180c00412000418008240020a),
  (0x68c986a4670c4d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x68c986a4670c8c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x68c986a4968a8d162424283808080808080ff, 0x300a0980485800988204a2a0122a08800030c1005441025080185cd04104ca101a110130c068062aa0426408604314180098740212a0181500902108cc002c41025043108a804860121000c30100d0098608204a10030aa0880040545404400b41005a040061800d816100735a010e820200d82006c0800c3002d020180e03e0801f008e82082a281551402a090150410a8201002488050280180c00412000418008240020a),
  (0x68c986a4968c8d0e2424283808080808080ff, 0x4070012440281400412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23985000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x68c986a497098d162424283808080808080ff, 0xb08804342021a23009082053002d0401611001860036040301c05430541100100e0058440180e40034020531504400168200b08800c3001b0252844600261804848408c2006154061230860400c20030c0802a040150401c4054a1016110150c002d020180e006c080b0881029880068100308401500846200d8100c072a088002d0401681001863f04000030c0423154110005a0802d020030c006c08108c5504400028a310d014a090a0068528063009218048401b0400d8100186005a040301c054300201c0080980404c4006402a18008690c0242a8220100308100e12f401f6800fe080040151ad008d78004be00006038218a000d82006c0800c3002d040028a16108bf8003f808007c1003e012a090150410a8201002488050280180c004120010480020c0020a),
  (0x68c986a4970c8b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x68c986a4a68a8c962424283808080808080ff, 0x804a50120820128400c2a103100dc08130c004054a02213a0820a8a0954410aa28045005000c3002d020028a002488048440180c004120010480020c0020a),
  (0x68c986a4a68a8d152424283808080808080ff, 0xe92005401445005000c3001b020049100a050006180122200083002090008240020a),
  (0x68c986a4a68c4d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x68c986a4a68c8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x68c986a4a7098c962424283808080808080ff, 0x3f8002bd800de80052904000c3002d020028a002488048440180c004120010480020c0020a),
  (0x68c986a4a70c4b0e2424283808080808080ff, 0x4070012440280c00083002090008240020a),
  (0x68c986a4a70c8a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a),
  (0x68c98b0c57070d162424283808080808080ff, 0x1e08160500b020858101002488050280180c00412000418008240020a),
  (0x68c98b0c66870d192424283808080808080ff, 0x601c02b0401580806a080350201e800018600061804038004910014500284402814002090020900020c0020a),
  (0x68c98b0c67070c962424283808080808080ff, 0xa002a48120823108400c450141280909a0090d000c781804202c023108d008450141600162001a060182a002a4a9008180b060142300a2180509a0088d00846800628090a40884200c2040380be087000b14005490241046280c028808070300a1180609a0088d000c50141280b00201192a4405012450015240904118845012428090880188a028268044340121a0018f0300c002c500152548040c058300a14a9100c02886014268022080309a0108d000c501210221c2548200370200d8101407005a04066080330100186000618040380049100603000a2802422002090020900020c0020a),
  (0x68c98b0c67070d152424283808080808080ff, 0x200321e0104f02028802e03016021150a024850141600162800a8601444006418050a40904d0088080465280529412007904a004a481240233055001c780c048120940504d008868006040230c030403702016810180700ac200560200d8100186000a28040380049100a050006180122200412000418008240020a),
  (0x68c98b0cc6270d162424283808080808080ff, 0x3c10002488050280180c00412000418008240020a),
  (0x68c98b0cc6470c962424283808080808080ff, 0xa0282983014c190360c0120482a002a300130d12040c05c3448212221140490088445012140034140504100986002664014240904a0248501600221124088590018300c1280a0b20121204506002618060a40904a02c0c8048640142408a120442c800c300133200a120482c800c18060940504a02c0983014c190360c0120482a002a024130911099009020062280a09800980c05c048261a24082013120450501211a24114049130602983206c1802800a92045050121300131800999005090241640060c0304a0282501604c18082816130640d830048120a800a80904c2444264024080188a02826002603017012098689020804c481140c02846014450124022110130c00370200d8101407005a040660803301000c3000c30040380028a002488048440180c00412000418008240020a),
  (0x68c98b0cc6868c962424283808080808080ff, 0x280e006c100360406504032810018600da000051400491009088090280180c004120010480020c0020a),
  (0x68c98b0d16870d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x68c98b0d26870c8e2424283808080808080ff, 0x407000a2802422002090020900020c0020a),
  (0x68c98b0d46868c8e2424283808080808080ff, 0x101c004910014500484404814002090020900020c0020a),
  (0x68c98b0d47064b0e2424283808080808080ff, 0x101c0028a002488088440280c00083002090008240020a),
  (0x70c58634570b0e1a2424283808080808080ff, 0x300510080b0400c2ee200ff000592a04a401c2425103c05003a040301c013110098a313040546021810608023020510f01807818003806060604005140101c0c0c20012440181400083002090008240020a),
  (0x70c5864c668b0e1a2424283808080808080ff, 0x2038001860098880701801d0400e816622001cc10006186808619182000c309880ca005166201331101808a000e82000c300407000514080460402304092020482fa800ef40063f0019f000323010380600124401814004120010480020c0020a),
  (0x70c5864c670b0e162424283808080808080ff, 0xb404119182020704c0184600c14202c280145808a00030c08120b110600e81400d8100c07004c459182032304001861c0a05808a068086040e22d0105400a210241040233e8203fc0017a1801d1c001c0600030c0101c001452d08059180432301038060012440180c004120010480020c0020a),
  (0x70c5864c670d0e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c58654668b0e192424283808080808080ff, 0x198880c045008160860038c0182081c1040e233110198804c045060211280144f41040202c100308401280281c00e81770404ba602fc10107910000c30040700281c0049103c8201ec000e01801b0800d80800a280142200083002090008240020a),
  (0x70c58664368b0e1a2424283808080808080ff, 0x20098a00514b80201c030d018068082340408012440181400083002090008240020a),
  (0x70c58664370d0e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c58664564b0e1a2424283808080808080ff, 0x746000202c6221031104188804183010c1820012440181400083002090008240020a),
  (0x70c58664568a8e1a2424283808080808080ff, 0x3104530b08140062c043001154180284c0184281210c184080184102821824801154180284c018428121000c30100d0400c208141080262800c404054fc040801452b04043262007c02340c0803a040301c01311000c3004071fc00197c006bc0030b0080f820183010c1820012440181400083002090008240020a),
  (0x70c5866457098e1a2424283808080808080ff, 0x20380028a0098881e029898046a08250028a5e020102822a1817d0207f80032f800d780003e08313040d4300183010c1820012440181400083002090008240020a),
  (0x70c58664570a8e162424283808080808080ff, 0x3d8083ad04097c006bc0001f0418c840183010c1820012440180c00083002090008240020a),
  (0x70c58664570b0d162424283808080808080ff, 0x1d180060c2001b020180e0c180805a0802d0218304002488050280180c00412000418008240020a),
  (0x70c58664570c8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c58664570d0d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x70c58664662b0e1a2424283808080808080ff, 0x8ca000618001860098898028401d0201c140014500407004058c04225200898028804058040316dc000012440181400083002090008240020a),
  (0x70c58664664b0e192424283808080808080ff, 0x20705400a21004c7d0207f8002b4018fa100d95800c8c1003608001860080e0050380092233b0000d84006c0588840c441062201000a280142200083002090008240020a),
  (0x70c58664668a4e1a2424283808080808080ff, 0x2070420688c0460020988140b0220b0c0442602112801440301c3230411120a001c020098622810c1433310818086000e82001862888440884c183844a81801c4c00a058c042250018bf00120e620680860098c3010c11b8206818131140b3108001d020180e00988800618020388dc1066208280144c0144600a130060b0108801d020180e0098880061802038222415002890018844482600a260211003a040301c013110098a000618c0182020aa0201a1400b9988208007030051280144c0182c04220074080603802622001860080e0801840806800186040e0b010c1000e0600a250028b0108801d02020aa0201a000c300203800186009888060384448208046001451a06100a0580180e00988804c60c45025002e60218000618080688dc106621030108944422198147025038120464250cc410300510084b003828020aa00145000c300203800186009889400b92a060622810c1433010c18084400e8200145000c3002622001860201a3720813b0080180e007408088a004442fc800ef400677001bb0001800e191808012440181400412000418008240020a),
  (0x70c58664668a8e192424283808080808080ff, 0x7f00067d001be00001b0800d80800a280142200083002090008240020a),
  (0x70c58664668b0d192424283808080808080ff, 0x37c0006d600b690000d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c5866467094e1a2424283808080808080ff, 0xa86043001c32301350c00012440181400083002090008240020a),
  (0x70c5866467098e192424283808080808080ff, 0x1c08222a18400740806c100030c0101c0024881d01949022ca402350411a86009400c01b0800d80800a280142200083002090008240020a),
  (0x70c58664670a4e162424283808080808080ff, 0x240130084b1000e0600a2531102988214c4021981430061280145808a022241006c1000c3002622081c130060800a28020386808600dc208890464608a005160228000c30020380028a00988800619918803230800dc40140b0200980212c24013301140118a0081c130060a001c0c0144a6220531042988043302822241006c10006180061801311001451a0218037082224119182323100220b0c045008026000a280061801311040e080061802038a0051040230660183001c32301646010012440180c004120010480020c0020a),
  (0x70c58664670a8e152424283808080808080ff, 0x88b04c411400d8100a070108c49004c600a2032050080a8c0184a005160228040d04a401c01b08001450040700281c0423100d840441603001c480260014518028804054600c250028b01140206820640a00248bec002400c2d70206b80435d001be000600c13104518028940062c640802118803604036100028a0080e0012440281c103410c007120099808a0600c103205040130400c280070010150201198c84001b0400d808006180122200083002090008240020a),
  (0x70c58664670b0c962424283808080808080ff, 0x119218028404058001860300e01a0380e418a5011300510a0684b4018600a10201c3dc0036f001de8001b9800dc8216e400c8c0219182000c3002d020028a002488048440180c004120010480020c0020a),
  (0x70c58664670b0d152424283808080808080ff, 0x18a8040603402118a800c5808440028a30050b6c0118a840db0042d00618028404058ba804dd4806ee003f5001df0005b5000dac00d0304c541019184000c3001b020049100a050006180122200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x70c58664670c4e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c58664670d0c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70c5868c670b0e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c5868cc64b0e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c5868cc68a8e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c5868cc68b0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c58694570b0e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c58694c68a4e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c58694c68b0c8e2424283808080808080ff, 0x407000a2802422002090020900020c0020a),
  (0x70c586a4370b0e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c586a4570a8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c586a4570b0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c586a4670b0c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70c586a4968a8e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c586a4968b0d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x70c586a497098e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c586a4970b0b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x70c586a4a68b0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c586a4a70b0a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a),
  (0x70c98634370b0e1a2424283808080808080ff, 0x10160801858a0a0c7020638080602182008c080c23c0a01e06000e018181810c0c10012440181400083002090008240020a),
  (0x70c98634570a8e1a2424283808080808080ff, 0x2628180c200186088b04026280030c52120a801443030410046290073140500d51078180340a01a0410d020218181001450040703030806c10036010012440181400083002090008240020a),
  (0x70c9864c664b0e1a2424283808080808080ff, 0x110c00884418384662021804859880432301500188c8c106044200e8200186004c451b804db100c6e080110c004058001860080e0110c00884420061010160c8c04006181024108120820119b62010028a4fc007ec0031f800cf8003918000124401814004120010480020c0020a),
  (0x70c9864c668a8e1a2424283808080808080ff, 0x11f80007c101914080124401814004120010480020c0020a),
  (0x70c9864c67098e1a2424283808080808080ff, 0x98c000c31c0222c501800741000618020380028a3818081f040d42086a1802500300124401814004120010480020c0020a),
  (0x70c9864c670a8e162424283808080808080ff, 0x405404038300922801440030c0101c1914439a0828f40907824046212d0105684020640a006c0ad01040f018cb804010150801840061810241011510c0884400c2800700201c0080a830702081c1250071805040030c0101c001450409041008cdb800fd80071f0019f00007c10191408012440180c004120010480020c0020a),
  (0x70c9864c670b0d162424283808080808080ff, 0x1804858c0507a1801d1c001e061918200028a646013d84000f0143230100c0700360801b020030c64601005a040301c08c42006c1003604006180804608120be8103f42013230100b413f8003ec040723000024880301802814004120010480020c0020a),
  (0x70c9864c670c8e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c9864c670d0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c98654368b0e1a2424283808080808080ff, 0x632080e018182810c1410012440181400083002090008240020a),
  (0x70c98654370b0e162424283808080808080ff, 0x6bc0031c0800e018182810c1410012440180c00412000418008240020a),
  (0x70c98654370d0e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98654564b0e1a2424283808080808080ff, 0xcb104618061a0609800a8a0051422281081302059000186080251a8421fc001f7000da600ad280569102d780003c0501f00801d020180e00988804c50307020028a0080e1480392982094c02151809a8c00d0280681043408080124401814004120010480020c0020a),
  (0x70c98654568a8e1a2424283808080808080ff, 0x40540202a500188c8a20005140101c000c324b0080f820ec040760103b0400d028068104340808012440181400083002090008240020a),
  (0x70c9865457098e1a2424283808080808080ff, 0x12f800d74001a54081f0400f80400e8100c07004c44026281838100145004070a401c94c10150c09a8600d028068104340808012440181400083002090008240020a),
  (0x70c98654570a8e162424283808080808080ff, 0x6bc0001f040d028068104340808012440180c00412000418008240020a),
  (0x70c98654570b0d162424283808080808080ff, 0x1b040018608025000c3002d02d78000c1c09480392a8202a301351801a0500d020868101002488050280180c00412000418008240020a),
  (0x70c98654570c8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98654570d0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c98654662b0e1a2424283808080808080ff, 0x8ca1480426012100740807050006180018600988800a28020380202c0101601128404058040317d80066f001b7000073010ce010012440181400083002090008240020a),
  (0x70c98654664b0e192424283808080808080ff, 0x1be00001b0800d80800a280142200083002090008240020a),
  (0x70c98654668a4e1a2424283808080808080ff, 0x1828603888803a08006180028a00988800618020388dc1003980a77000338041800e191408012440181400083002090008240020a),
  (0x70c98654668a8e192424283808080808080ff, 0x281a12d005249029c8240601216600339048008262c402450018b100c0c02420202a00a07003a05f600101b04000c30040700281c0049167a0037c0006450401b0800d80800a280142200083002090008240020a),
  (0x70c98654668b0d192424283808080808080ff, 0x20061011941804840061800186040e08600382198211cc00402308018404058681826621001a430c4610c4030000c30024709004c4a00e5051084314421982084542102618051141482a005167802065018c02820030c340d02310c0c460811a4862018188c81988404204c2401336c021c82406818203486188c2010382c4030000c3002470c028862320662101200989401ca0a210422a108131414820030c50028b3c011be000601212901501d0880e054a0a4134051390481c82804204c300a09a0609400629142248a18188c1023490102c1001860207102058260144300a0800618605420232800186000618103821800e0866084730084098623012d0030c0a846054260121000c3180505880a0c40142d0030c0a84b4088302a10c007000c303280cc4030010160080b0400c21004a00d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c9865467094e1a2424283808080808080ff, 0x1818a4a60101c845c40604a106000c3000c30026221980a00145004071298201800e150c09a8600c4240621043108080124401814004120010480020c0020a),
  (0x70c9865467098e192424283808080808080ff, 0x38071a840549022c501800d82000618020380140e00248bec003ae800df000350821a86009400c01b0800d80800a280142200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x70c98654670a4e162424283808080808080ff, 0xc88066440a28014464510102c8046280207044448200d8200186000618026220028a040e0b0c5400e4184505800e0c02154403708081c11112084012986222c71106280c1a061064504a00516cc020231403050c0030c00145004c440030c0101c4ae080c8a2001b040030c0080e0006180262232282111208c8a209004c62301310940084b02059060124400380082a8006180131111120800a2802038001860080e1001900807000186009888c8a08444820131111034180504c02c00101c000c3100190080700028a11120b5e002037020131111120800a2803830400640201c000a2844482d78008281629880400618081c10201c000a2802622081c1300a08036080203804038000c3004c44645042224100988820704440d060141300b000061802038400640201c000a2844482d780080dc0804c44444820028a00e0c004c44440d0081c1300a09805800030c0101c200320100e000514222416bc0075608001b020730810030b66101400a2d98044ae080c8a209004c62301310940084b02059060124400380082a8006180131111120800a2802038001860080e1001900807000186009888c8a08444820131111034180504c02c00101c000c3100190080700028a11120b5e002037020131111120800a2803830400640201c000a2844482d78008281629880400618081c10201c000a2802622081c1300a08036080203804038000c3004c44645042224100988820704440d060141300b000061802038400640201c000a2844482d780080dc0804c44444820028a00e0c004c44440d0081c1300a09805800030c0101c200320100e000514222416bc0075608001b02073086cc20257041400a2d980481114008885f2081080466ae003760003300c1800e191408012440180c00083002090008240020a),
  (0x70c98654670a8e152424283808080808080ff, 0x23304d030468181006c0a590212c804e0850040e0860039400a2102c1081640909458a01800d814b204259009400a2080467d0204c8a20036100028a0080e0050380c814004917d80075d001be00001b0400d808006180122200083002090008240020a),
  (0x70c98654670b0c962424283808080808080ff, 0x6054468122039062940454a4021800e029108a0684d0340c8c2064608323008c46400232101192180484400c2c8c2064620323041918040442a52820a80145800a8623200822c008c84c024200d82000c328128401b0400d1102215294105400a2c6028300a2180504605425200e300a218050404744081c1039060a06840464260121029143e8102605421800e10030820119ee001b72008101608018450342480262d0053e8102400c21004a7b80058048408070b7800ef400000c3002d020028a009088012440180c00083002090008240020a),
  (0x70c98654670b0d152424283808080808080ff, 0x7b0107f8003f5001e68204aa08000c3001b020049100a050006180122200083002090008240020a),
  (0x70c98654670c4e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98654670d0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98654964b0e162424283808080808080ff, 0xd780035180060a040030c0101c0c1440012440180c00412000418008240020a),
  (0x70c9865496898e1a2424283808080808080ff, 0x110e0948038c028200e820c141000c30443825200e300a0804c6010482064060321131011140062c4030300a20a0884400c22006101013148038c028200e820c1410209042009497c0003e08060a040030c0101c0c1440012440181400083002090008240020a),
  (0x70c98654968a8e162424283808080808080ff, 0x1d140060a040030c0101c0c1440012440180c00412000418008240020a),
  (0x70c98654968b0d162424283808080808080ff, 0x2006104120811684082620780a50028b1300989880c4c200c90c313040840980180e0119098051004648601211411080360801b020030c00b41060828400c20824108025040128104906014108025020920400c26012129007313081898202a30100c0700360801b020030c300908058440061860141290071a8410546021921808a210a08843018420061041208209042009401682010161a8c003050218288002488050280180c00412000418008240020a),
  (0x70c98654968c8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c9865497098e162424283808080808080ff, 0xd780003e08060a040030c0101c0c1440012440180c00412000418008240020a),
  (0x70c98654970d0b0e2424283808080808080ff, 0x4070012440280c00083002090008240020a),
  (0x70c98664364b0e1a2424283808080808080ff, 0x323084624123120401d0201c1456240280144a40880030c300a0821145088a00101c08026211140200988007056010a3104518902ac40102415180484040586012114050821145088a01004c400380080b0088600442200740806038026220018608026020308101820028a340c0b4c010e4208723002900600124401814004120010480020c0020a),
  (0x70c98664368a8e1a2424283808080808080ff, 0xaa0180180e0098898051001d02601410098c000618020382a28854220a80144108a20028a01015180490501422006163a103d8083159043530438182004c500061897a0083e01003a040301c01311151412801440030c1004c0802602030810182fe000cbe0035e0000f8202a2816a80200124401814004120010480020c0020a),
  (0x70c9866437098e1a2424283808080808080ff, 0xc1c401f0095088200e8100c07004c44026302a18250028800c312f0102a18104228800a2830710a005100145004c6000618978080452881e0285430200e8100c07004c440030c1004c0802602030810182fa040fd0807f80027470097c006bc00060e040f820d5010350c000124401814002090020900020c0020a),
  (0x70c98664370a8e162424283808080808080ff, 0x1af00007c10151408012440180c002090020900020c0020a),
  (0x70c98664370b0d162424283808080808080ff, 0x606283580115088232308006c080603802d020030c300a0821144c0242280a1010162001c1a80a0d60406b0022a1104c028208451000c304013020098080c204060b5e001ac0400028a340c09c8410e46005200c0024880301802814004120010480020c0020a),
  (0x70c98664370c8e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98664370d0d0e2424283808080808080ff, 0x40700124402814004120010480020c0020a),
  (0x70c98664564a8e1a2424283808080808080ff, 0x36010012440181400083002090008240020a),
  (0x70c98664570a8d162424283808080808080ff, 0x6bc001480380ed00783000c1840036040301c68140340821a04040e8200740200b41005a043060218304002488050280180c00412000418008240020a),
  (0x70c98664570c8d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70c98664662a8e1a2424283808080808080ff, 0x112840030c0101c020188100c404054fb000c7e0066f001b700006c82037400012440181400083002090008240020a),
  (0x70c98664664a4e1a2424283808080808080ff, 0x1a203068181300a0b31009a62202a38168828060a186460200e82001863b14000f7002a38150260b440603050c72048340c206700823094721401918081aa080d43006a8142228000c30444827210450028a370099b80000e8100c07004c451b820cc006290860c8c05400a2721044222801b208e428060141080260207041008c001860080e3300180d90406e80290861400b180068a441100bc08120a99800cc003450018980484e424006c82037400084b19800c06c8203740148430a0058c0034522088084b1088a0222414003802070444482081c1400380201180d11401781300922001c00425884450111208207044448208046010553300180d90406e80290861400b180068a4411400380207041038210348400380201180d114cc0062908601a2280d5105002c6001a2800c4090542c5816600301b2080dd005210c280163000d14882280070040e082070420690800700402301a2299800c5210c0344501aa20a0058c0034500188120a858b02cc006280163000d140062058340364101ba00042586012446e083300180dd005210c280163000d14882206a88660031484300d5105002c6001a2800c4090542c581400380084b1088a022241040e08889041008c800700109621114044482081c111120820118717016012401055006e20647103a3800c1c08660509004c01c14001860040700030c0131100c07003a04044500222102211000a28646021800e391800012440181400412000418008240020a),
  (0x70c98664664a8e192424283808080808080ff, 0x45440640a022112800c59e0047030400740806c100030c0101c002489804840203800491300a0800618c024800e8100d82000618020380049130090880185000e00804650018a3d008088600202a67a0037c0000d90401b0800d80800a280142200083002090008240020a),
  (0x70c98664664b0d192424283808080808080ff, 0x30090800c302009800186040230801840405808046100308080b008860044227d0207e8403fc00108046300a09c84043001c68181662081c8410e46005200c00d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98664668a8d192424283808080808080ff, 0x3f80033e800df00000d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c986646708ce1a2424283808080808080ff, 0xa86043001cd5010350c00012440181400083002090008240020a),
  (0x70c9866467098d192424283808080808080ff, 0x20118400c26012101013020118800c820061001861804840807008046300a09a8410d43004a00600d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98664670a4d162424283808080808080ff, 0x100e0005140482e53010a5e023af001b7800951c0b230819188032304042a8860e1191820a0051646010c8c100c43008c500201c0082a89004c081c1081a21805041008c0804611120820118400c219c020c007008884646020180e006c100360400618040386460801ca20d0302601212a4071720196c6002a381024171200980a844a62010ce0132300801b0400d8100186005a043300c1800e191808c8c049004c0222801110805a09ec040723000024880301802814004120010480020c0020a),
  (0x70c98664670a8c962424283808080808080ff, 0x4544601210101508018450342a0031644120231089004c5a00c3009208018420098fa040fb80058048408070b7800ef400000c3002d020028a009088012440180c00083002090008240020a),
  (0x70c98664670a8d152424283808080808080ff, 0x84620028a140d09200983001c34b017a4801d2c010a8a06012430090840d200e84020061140d08600386960274b0042a2801d0800807004231001453e8403fc0017a900b00921804841038420061010151a0609a80a01990611160890944200980190e00dc0806e090e8807a1407b4007d21001008c0741003a01000c3001b020049100a050006180122200083002090008240020a),
  (0x70c98664670c4d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c98664670c8c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70c9866496498e1a2424283808080808080ff, 0x10030b19009400620640600741004c4410194021a442228000618020385200e3c0241400b0504426012430090880184088600202603e0801f008304181004c041241e0500f0600183010c1840012440181400412000418008240020a),
  (0x70c98664964a8e162424283808080808080ff, 0x668250028a111400030c0101c001450040700030c0131169c0231f001af00007c1003e010a8a04304181004c041241e0500f0600183010c1840012440180c00412000418008240020a),
  (0x70c98664964b0d162424283808080808080ff, 0x7a10029006060c1002d020180e006c10036043060218308002488050280180c00412000418008240020a),
  (0x70c98664968a8d162424283808080808080ff, 0xa08840405404034010150100d0400c297c006bc00148038230940945104a6081f0400f8042a2816260804013010490781403c180060c1002d020180e006c10036043060218308002488050280180c00412000418008240020a),
  (0x70c98664968c8d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x70c9866497098d162424283808080808080ff, 0x1c48828d48156a00b5b00158402a00516200e350060f0090621814bc0435e00000514c2c027e08001ae100fb001184a42a2801f0400f8040945104a6084013010490781403c180060c1002d020180e006c10036043060218308002488050280180c004120010480020c0020a),
  (0x70c98664970c8b0e2424283808080808080ff, 0x4070012440280c00083002090008240020a),
  (0x70c98664a6298e1a2424283808080808080ff, 0x4aa10074080705008942a4021001450040700404c0202602018bec0031f8019bc006dc000012440181400083002090008240020a),
  (0x70c98664a62a8e162424283808080808080ff, 0x6dc000012440180c004120010480020c0020a),
  (0x70c98664a62b0d162424283808080808080ff, 0x202c0101601128404058040316dc001c8410e46005200c002488050280180c00412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23025000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x70c98664a6494e1a2424283808080808080ff, 0x20b20200988007004025148431000e0621400cd840606280030c0030c02218004c44330140028a0080e233041198041800e191809c8c00c424062104310808012440181400412000418008240020a),
  (0x70c98664a6498e192424283808080808080ff, 0x1a201804aa104660860038e064042046100308110c18c044c600650028a11140e06807030400740806c100030c0101c00248980504400c20443063011318019400a2703040074098050403608001860080e005039088a00640608026000618c0282004910402533d001be00001b0800d80800a280142200083002090008240020a),
  (0x70c98664a64a4e162424283808080808080ff, 0xc8c043001c2a281391800012440180c00412000418008240020a),
  (0x70c98664a64a8e152424283808080808080ff, 0xa005150028820129f4081fa20095144006c20005140101c00a0701902800922fb000e7a0037c0011c80401b0400d8080061801222004120010480020c0020a),
  (0x70c98664a64b0c962424283808080808080ff, 0x313040e42087230029006000c3002d020028a002488048440180c00412000418008240020a),
  (0x70c98664a64b0d152424283808080808080ff, 0x46500202c022183b8083dc801ef00096a413110515a90001b8100b4081c038e4202fe000f74007930051a820e090146a010c8c20e42087230029006000c3001b020049100a050006180122200083002090008240020a),
  (0x70c98664a64c4e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98664a688ce1a2424283808080808080ff, 0x403415045004c5002038a0031300a2023108026220222a081a08104c454450a24110098c280145400626014404621004c440445410341240170104c408068d50206a820088305880c02a28230092280144220b05002c0442c000c3020098220c1011150040700051410341400380201280030c4802e2801600061808068020a201050803a04330185500c310c0b540403001c2a2816a8020012440181400083002090008240020a),
  (0x70c98664a6898d192424283808080808080ff, 0x250070e0450c60064202a2800c4c038400186381901280a8b40140944204660968030e0680621c0300a2180505a8018c6404500289081181058409442620223e8802d45046a3803d1400190500c80c0030c4a00e1c08a18c00c84054500189807080030c70320300a21400b0b4014621c0300a0a500718c80884054500189a8a08f45004204603203019050080680030c041610251080404c0202610030bf80020434406414620220190180061800186310e0128038e06021800e04660827300200982006110030808099f10810804a1415082510811982082c10c80e02514050544a00516b802180510c028210341250151280388408c09442084a8980510c028210341250151081181288408cc125007180510c0282103410c80e0251405054434911010d1008685fc0010641403203000c303001c20061100308401300404cc403000d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98664a68a4d162424283808080808080ff, 0x1918086003854502723000024880301802814004120010480020c0020a),
  (0x70c98664a68a8c962424283808080808080ff, 0xc084602618310110040542006162012280144e06806014104161180504206820804a50028800619ad0081004c7d0206ad200f4500703040115118048404054c40305d9007ec00377001de80015141000c3002d020028a002488048440180c004120010480020c0020a),
  (0x70c98664a68a8d152424283808080808080ff, 0x100308a828802d0401681022133921003001ca00510482c00d08810582082c862012180484206900804a0201a080184200982b4826b810378011ac80819a180c1c40a8a20045509401c55940006e040686001611038071c0c05c9002601212d006060038545402a28250018808a858806004034010151d241116804e482072480000c3001b020049100a050006180122200083002090008240020a),
  (0x70c98664a68c4d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c98664a68c8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98664a708ce162424283808080808080ff, 0x6ec00003604330185500c6a804188605aa0201800e151408012440180c00083002090008240020a),
  (0x70c98664a7094d162424283808080808080ff, 0x6ec003d8080338045210c00b41005a040061800d810cc052350403001c3230139180188480c42086210100a050012440180c00083002090008240020a),
  (0x70c98664a7098c962424283808080808080ff, 0x6f400000c3002d020028a002488048440180c004120010480020c0020a),
  (0x70c98664a7098d152424283808080808080ff, 0x7f0006fa0033e800df00046a08000c3001b020049100a050006180122200083002090008240020a),
  (0x70c98664a70a8b152424283808080808080ff, 0xdf00000cc100660403b00001860024880501801222004120010480020c0020a),
  (0x70c98664a70c4b0e2424283808080808080ff, 0x4070012440280c00083002090008240020a),
  (0x70c98664a70c8a8e2424283808080808080ff, 0x4070006180222200412000418008240020a),
  (0x70c9868c670a8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c9868c670b0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c9868ca64b0e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c9868ca68a8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c9868ca68b0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c9868ca7098e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c9868ca70b0b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x70c9868cc64a8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c9868cc64b0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c9868cc68a8d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c9868cc7098d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70c9868cc70a8b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x70c98694370b0e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98694570a8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98694570b0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c98694670a4e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98694670b0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98694964b0e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c98694968a8e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c98694968b0d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70c9869497098e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c98694970b0b0e2424283808080808080ff, 0x4070012440280c00412000418008240020a),
  (0x70c98694a68a4e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98694a68b0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x70c98694a7094e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98694a70b0a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a),
  (0x70c98694c64b0c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70c98694c68a4d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x70c98694c68a8c8e2424283808080808080ff, 0x407000a2802422002090020900020c0020a),
  (0x70c98694c708ce0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98694c7094d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x70c98694c7098c8e2424283808080808080ff, 0x407000a2802422002090020900020c0020a),
  (0x70c98694c70a4b0e2424283808080808080ff, 0x4070012440280c002090020900020c0020a),
  (0x70c98694c70a8a8e2424283808080808080ff, 0x40700061802222002090020900020c0020a),
  (0x70c986a4370a8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c986a4370b0d0e2424283808080808080ff, 0x40700124402814004120010480020c0020a),
  (0x70c986a4570a8d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c986a4670a4d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c986a4670a8c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70c986a4968a8d0e2424283808080808080ff, 0x40700124402814004120010480020c0020a),
  (0x70c986a497098d0e2424283808080808080ff, 0x40700124402814004120010480020c0020a),
  (0x70c986a4970a8b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x70c986a4a68a8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c986a4a708ce0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c986a4a7094d0e2424283808080808080ff, 0x40700124402814004120010480020c0020a),
  (0x70c986a4a7098c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c986a4a70a4b0e2424283808080808080ff, 0x4070012440280c00083002090008240020a),
  (0x70c986a4a70a8a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a),
  (0x70c986a4c708cd0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c986c437098e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c986c4370b0b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x70c986c457098d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c986c4570a8b0e2424283808080808080ff, 0x4070012440280c00083002090008240020a),
  (0x70c986c467098c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c986c4670a4b0e2424283808080808080ff, 0x4070012440280c00083002090008240020a),
  (0x70c986c4670a8a8e2424283808080808080ff, 0x4070006180222200412000418008240020a),
  (0x70c98b0c57070d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c98b0c65870d192424283808080808080ff, 0x601c02b0401580806a080350201e8000186000618040380049100a05000a280142200412000418008240020a),
  (0x70c98b0c67070c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98b0c95870d162424283808080808080ff, 0x3c10002488050280180c00412000418008240020a),
  (0x70c98b0c96870d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x70c98b0c97070b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x70c98b0ca5870c962424283808080808080ff, 0x804a180608100b008058300a1040250100b0200c2cf800c7e007ba0000370200d8101407005a040660803301000c3000c30040380028a002488048440180c004120010480020c0020a),
  (0x70c98b0ca5870d152424283808080808080ff, 0x70114300a248018a810c0080583808a020162400c552840a04301c0452400c5408600432847d006a50080370201681018070036040561002b0100186000a28040380049100a050006180122200083002090008240020a),
  (0x70c98b0ca6870c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98b0ca7070a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a),
  (0x70c98b0cc5868c962424283808080808080ff, 0x501c4c00c006c100360406504032810018600da000051400491009088090280180c004120010480020c0020a),
  (0x70c98b0cc6270d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c98b0cc6470c8e2424283808080808080ff, 0x407000a280242200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x70c98b0cc6868c8e2424283808080808080ff, 0x101c0049101205000a280242200083002090008240020a),
  (0x70c98b0cc7064b0e2424283808080808080ff, 0x101c0028a002488088440280c004120010480020c0020a),
  (0x70c98b0cc7068a8e2424283808080808080ff, 0x101c00491012050006180222200083002090008240020a),
  (0x70d1930c35870d162424283808080808080ff, 0x3c100024880301802814004120010480020c0020a),
  (0x70d1930c36870d0e2424283808080808080ff, 0x40700124402814004120010480020c0020a),
  (0x70d1930c55470d162424283808080808080ff, 0x3c10002488050280180c00412000418008240020a),
  (0x70d1930c56470d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x70d1930c57068b0e2424283808080808080ff, 0x80e012050012440280c00083002090008240020a),
  (0x70d1930c64c70d192424283808080808080ff, 0xc0385800c02b0401580806a080350201e8000186000618040380049100a05000a280142200412000418008240020a),
  (0x70d1930c65470c962424283808080808080ff, 0x100a860288081c428120820118602489003128124010a845d00c90031300160c0490a0490502410462102011808054fe000d74806ba0080805430121040230100a8200c28fc00f74002bb0000370200d8101407005a04066080330100186000618040380028a009088012440180c00412000418008240020a),
  (0x70d1930c65868c962424283808080808080ff, 0x280e006c100360406504032810018600da000051400c06009088012440481400412000418008240020a),
  (0x70d1930c66270d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70d1930c66470c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70d1930c66868c8e2424283808080808080ff, 0x101c0049101205000a280242200412000418008240020a),
  (0x70d1930c67064b0e2424283808080808080ff, 0x101c0028a002488088440280c00083002090008240020a),
  (0x70d1930c67068a8e2424283808080808080ff, 0x101c00491012050006180222200412000418008240020a),
  (0x70d1930cc6268b0e2424283808080808080ff, 0x80e012050012440280c00083002090008240020a),
  (0x70d1930cc6464b0e2424283808080808080ff, 0x101c0028a011088012440280c00083002090008240020a),
  (0x70d1931435870c962424283808080808080ff, 0x100b130940582484c240990c107010ce20506002c22f042112a287c109c043398041800705002a320141609207028858282280150e0611cc0086402432006398040079043002604228aae4031f201904220c051160909178210895143e084e0219cc020c0038280151900a0b0490381442c1411400a870308e600432012190031cc02003c8218013021145572018f900c821106028810182080c27a4103981001018480070586102410c1cc0806406032024398101800b0640603202419011010184080c17a4100211446008c180a22c124261204c8608380867102830016070302e204432012190030b04825824848211060288b0484e6040400383881406008cc005828025060284301440824a4003802030810182f4820586102410c07010c9042218023398041800b058282321902c21107010ce60106002c16082870288904220412522f0423850c582821c0c2241088301445004a320063881406d00cb68040c050816685cc0808007071028300160a0094180a10c05102092808642e6040180232001c010184080c17a4102c308120860043a42c141388111c40a05828258610388110a0054e20501c0430e061120844180a218023160a0961840e2044280153881407010c381844821106028810182080c21c0432410886008ce60106002c160a08c8640b08441c043398041800b05820a1c0a2241088104948bc108e143160a0870308904220c051140128c8018e20501b4032da01030142059a11c043388141800b05820a1c0a224108830144080c1040613d2081618406402873020020309000e090430021163980800370200d8101407005a040660803301000c3000c30040380028a0024880301802422004120010480020c0020a),
  (0x70d1931436870c8e2424283808080808080ff, 0x407000a2802422004120010480020c0020a),
  (0x70d1931454c70d192424283808080808080ff, 0x601c02b0401580806a080350201e80000c3000c30040380028a002488028440281400412000418008240020a),
  (0x70d1931455270d162424283808080808080ff, 0x3c10002488050280180c00412000418008240020a),
  (0x70d1931455470c962424283808080808080ff, 0x2c3080d0608d442048218020931800b05428234106150109800b080070180232424c4a8044aa904fa4102ea403d6010e20485c480b2c82131302181a1040630a0485208609046014092020931800b089981d5482704144079040b2481c0c22c2090a8540142c26002c010a84085440824c140922c308161820b0c4034182351100a80c05404847c8072e40396220eb10065980150029208849043014092020931208a0683016002c020318a80905404202150810a89610c0b0844586202411401049828121180232411081028808141586101a0c11a88409043060828ac2090a058208cc12a110b51081a8880c0038300160e06105024890442482280205046008c9044248218020510502482812104063020504800d05402818023020319208609046014092020931800b0c003818023020319208609046014092020931800b0c00383200738812171202989811c0c22c2090a8540b0c20041262c3100c0098d4440341808c0118a8090c10516002c241141000e0c10516002c241141000e0080c67588032cc019622003c82140923040c4a8014904421c0c22c2090a8540b0c20041262c3100d0608c0058180232411401018c2812130026351100a80c0540482a0212411081028808141021508108a80370200d8101407005a040660803301000c3000c30040380028a002488048440180c00412000418008240020a),
  (0x70d1931455470d152424283808080808080ff, 0x3818218013388140a8090800700a0252001c010288081410321331484596421c02316a80400f208a80505400a45d086550412a8049540265d006550099e401281246a81035500003702016810180700ac200560200d8100186000a28040380049100a050006180122200412000418008240020a),
  (0x70d1931455868c962424283808080808080ff, 0x280e006c100360406504032810018600da000051400491009088090280180c00412000418008240020a),
  (0x70d1931456270d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70d1931456470c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70d1931456868c8e2424283808080808080ff, 0x101c0028a002488048440481400412000418008240020a),
  (0x70d1931457064b0e2424283808080808080ff, 0x101c0028a002488050180442200412000418008240020a),
  (0x70d1931457068a8e2424283808080808080ff, 0x101c00186002488090280222200412000418008240020a),
  (0x70d1931465470c952424283808080808080ff, 0x76000028a009088006180122200412000418008240020a),
  (0x70d1931465868c952424283808080808080ff, 0x1b0100186003604065040328101b400006180051400911009088012440481400412000418008240020a),
  (0x70d1931466270c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70d1931467064a8e2424283808080808080ff, 0x101c0028a011088006180222200412000418008240020a),
  (0x70d19314c6264b0e2424283808080808080ff, 0x101c0028a011088012440280c00083002090008240020a),
  (0x70d19314c6464a8e2424283808080808080ff, 0x101c00186001450088440222200412000418008240020a),
  (0x70d1931613864b0e2424283808080808080ff, 0x80e000c3000c30080380028a011088012440280c002090020900020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)


private def allReps : List Nat := b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++ b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst ++ b8.map Prod.fst ++ b9.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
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
    if !((pA.elem 97 || decide (4 ≤ pA.length))) then true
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
private theorem checkK_3 : checkK 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
private theorem checkK_4 : checkK 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
private theorem checkK_5 : checkK 5 = true := by decide +kernel


set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : ((pA.elem 97 || decide (4 ≤ pA.length))) = true)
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
    (hfilt : (((filterPool poolA A).elem 97 || decide (4 ≤ (filterPool poolA A).length))) = true)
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA3 hbr
  have hle5 : A.card ≤ 5 := by
    have hc : (({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7))).card = 5 := by decide +kernel
    exact (card_le_card hA).trans hc.le
  have hkA : checkK A.card = true := by
    have hcases : A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by omega
    rcases hcases with h | h | h <;> rw [h]
    · exact checkK_3
    · exact checkK_4
    · exact checkK_5
  have hA_pool : A ⊆ (poolA.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).image fun a => ({a, 5, 6} : Finset (Fin 7))) = (poolA.map ofMask).toFinset := by decide +kernel
    rwa [← hEq]
  have hlenA : (filterPool poolA A).length = A.card := filterPool_length (by decide +kernel) (by decide +kernel) hA_pool
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have hfilt : ((filterPool poolA A).elem 97 || decide (4 ≤ (filterPool poolA A).length)) = true := by
    rcases hbr with h0 | h4
    · rw [(elem_filterPool_A 97 (by decide)).mpr (h97.symm ▸ h0)]; rfl
    · rw [hlenA, decide_eq_true h4]; exact Bool.or_true _
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hkA hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 :=
  R38Unit21Proof.solve_all
