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
  (0x70c98a2c370b0e1a2424283808080808080ff, 0xc0c08012440181400083002090008240020a),
  (0x70c98a34370b0e192424283808080808080ff, 0x7a0803806006c2003602181810c0c1000a280142200083002090008240020a),
  (0x70c98a34570a4e1a2424283808080808080ff, 0x5154092843044590a4c0242128b14140e0084c805152424003a0403828a04c1039841e0410303040030c51540888b2001d0201c1450260928c04e000c013146280a1e030010282a2a815260121094401d020180e628283201458a028073083c0821e060000618c504452424293100f0180781806001a28aa0490248800704ae082d70000a84ca6a010098a31411149090a4c403c0601e060180068a2a81240922001c12b820b5c0002a1329a804006184a301280132810880a058a0422240921c0180e004402228011108088a1498404a30138003003a040301c013110c0c10205042008ca4c1003544060604005140101c0c0c20012440181400412000418008240020a),
  (0x70c98a34570a8e192424283808080808080ff, 0x80e0050380c8140049153210006c2003602181810c0c2000a280142200083002090008240020a),
  (0x70c98a34570b0d192424283808080808080ff, 0x640289284314a8400232101192281088902420202c52805008c8403a280601c02815210160840d00091c3c082080384e00c048061025140080b140844c80510c0c1080188f01800814152805008c8403a280601c02815210160840d00091c3c0821e0300401c27006024030b00150094500202c50211320144303040814108023320145800a84a3040350629508140844185140442e3c1100e00880091c200321e0300f03004806100e8a1e0410840d0780c002815210160401c2c00540048e0080b140844c80512403094803804744a04a16301430015094608a046000e8a008e8884098480610cec0022170401c2400640882e01ac200d602a5402029511c0110046500091c001862101614a8040202c502112121440c0380700e011d12950080c03804a2152805008c8403a280601c02815210160840d00091c3c0821e0300401c27006024030b00150094500202c50211320144e004418182040a09c01086401c023a23c0820c009940942c604864088b180c180068c80515021132014540844181820c0613ec0029421848121390061e0410401c2780c0040a0a001c140844c80510c0c10205042008c7a2800882e02217009062c602420032008e89a08884a30138011120484e40144a304035841e0601080b0c00543d140044170110b8d044429007120490047444a304035809e0300f030004ca1380113001500e01c06b084202c080385f4081a04a1640289c0019000e0a04220c0c1020504e0084a54200201c295040303021818400d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98a4c368b0e1a2424283808080808080ff, 0xc14080124401814004120010480020c0020a),
  (0x70c98a4c370b0e162424283808080808080ff, 0xc1408012440180c004120010480020c0020a),
  (0x70c98a4c370d0e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98a4c564b0e1a2424283808080808080ff, 0xc1808012440181400412000418008240020a),
  (0x70c98a4c568a8e1a2424283808080808080ff, 0xc18080124401814004120010480020c0020a),
  (0x70c98a4c57098e1a2424283808080808080ff, 0xc18080124401814004120010480020c0020a),
  (0x70c98a4c570a8e162424283808080808080ff, 0xc1808012440180c004120010480020c0020a),
  (0x70c98a4c570b0d162424283808080808080ff, 0x183010024880301802814004120010480020c0020a),
  (0x70c98a4c570c8e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98a4c570d0d0e2424283808080808080ff, 0x40700124402814004120010480020c0020a),
  (0x70c98a4c662b0e1a2424283808080808080ff, 0x10241340211a0088d000c0028a0080e0080b004058044a1010160100c42f60197a00ebc006de0033f001573006b88000124401814004120010480020c0020a),
  (0x70c98a4c664b0e192424283808080808080ff, 0x40700281c0049149d04000619b6201df000f78003b0101d8040ec400522102910414880401b0800d80800a280142200083002090008240020a),
  (0x70c98a4c668a4e1a2424283808080808080ff, 0x1114008885000e00028a081209a0108d000cc403046e082b7001d8080ec020762000012440181400412000418008240020a),
  (0x70c98a4c668a8e192424283808080808080ff, 0x115131009004054c4030084289a0110d000ca045004023040920204820140e00740806c100030c0101c00a07001245be001ef000760203b0081d880001b0800d80800a2801422004120010480020c0020a),
  (0x70c98a4c668b0d192424283808080808080ff, 0x183820422a148c100030c0413121026020118080686800662018281088210b006b20291902811809401c1838102098860e08108a85220c620180207100030c302a156201108130d008810851040231488a11882840161000c30803845880cac40221034281180210a220062291900211508409868044502301488a15880410851040232001c00405802324620120080b0400c4c4030502211a01081008c0700e5022802011820490102415f8006bd000a4602ef000291843b0101d8040ec40000d41006a0403d000028a0024880284402814004120010480020c0020a),
  (0x70c98a4c67094e1a2424283808080808080ff, 0x148c045410c6a1043504228110801d020180e009888006180262868042001860409042048208046001453a110001d040028a291808a8218d42086a08400186040904d008868006000c3004071be001fb000d260800124401814004120010480020c0020a),
  (0x70c98a4c67098e192424283808080808080ff, 0x2026502282810c009062081c4040232001c020482021a1010d20100e18a0304a18400d82000618020380140e00248aa9009d480001b0800d809a8100d40406a00435001000a2801422004120010480020c0020a),
  (0x70c98a4c670a4e162424283808080808080ff, 0x131434021000a2802038d31010098880603801b022444a50260b14141080b0c015174402006e11408a00101c00145148c05802a2a04c1040e0b141400cc1484058006c08060380c4220131119141060e11280a29620103906148504a4602e880400dc21a0019408a00101c001451a0109ae2000018654601000c3030702e880400f412101600a058081c1200b0818860026226002650228281180d00c040064200b0818860026226002650228281180d00c040064011108088a0044500222120032000c3001b020222801110800c30026220180e200b0803604038140621800988980099408a0a046034030000c30800c880070011108100e1ae200a8c02000c300407000514080460402304092020482e8840746000012440180c00083002090008240020a),
  (0x70c98a4c670a8e152424283808080808080ff, 0x102410080e0050380c814004916ac080c8a086450268044001450409041008cfb000ef80076e0034c84001b0400d8080061801222004120010480020c0020a),
  (0x70c98a4c670b0c962424283808080808080ff, 0x7b0107ea002d00c0e682077400148c1151804e884074600000c3002d020028a0024880301802422004120010480020c0020a),
  (0x70c98a4c670b0d152424283808080808080ff, 0x8120948c21d08800845434022005a0800514102410402336e0033f001bb800d2a08000c3001b02001860024880244402814004120010480020c0020a),
  (0x70c98a4c670c4e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98a4c670d0c8e2424283808080808080ff, 0x407000a2802422004120010480020c0020a),
  (0x70c98a54368b0e192424283808080808080ff, 0xc141000a280142200083002090008240020a),
  (0x70c98a54370b0e152424283808080808080ff, 0x2030810182080c12003202030810182080c12003202030810182080c12003202030810182080c12003202ae06177013a4828406102030410182400641e2413d8080501420202c011940a0284040580423100a07003604305100101c00a07001245af001f70006381001e8400f41007b0003806006c1003602182810c1410006180122200083002090008240020a),
  (0x70c98a54562b0e1a2424283808080808080ff, 0x12a8401d0201c14022508080b0040580403147d007bc003be001cf200001450040700030ccf100586010012440181400083002090008240020a),
  (0x70c98a54564b0e192424283808080808080ff, 0x40a08040700281c00491000c3020504200949ba00edc0067e003ec040f7000522102910414880401b0800d80800a280142200083002090008240020a),
  (0x70c98a54568a4e1a2424283808080808080ff, 0x222101110980098641143228800dc42c3101408a00030c040a0a0894404154022280098a020930205900030c011108100d0102821004a6d90066e803be001fb000801450040700030ccf100586010012440181400083002090008240020a),
  (0x70c98a54568a8e192424283808080808080ff, 0x40a08040700281c0049150228000618102821004a592010c8a086401401b0800d80800a280142200083002090008240020a),
  (0x70c98a54568b0d192424283808080808080ff, 0x770104100d1dc0417200c50250928c80080680700e0348601ac200c0388c031660821a06098802804034000c31c80300e01c06b080300e2b1084012380700e0358401807158842720243900600061948828302a258a10002470d01c0b142008d600803848409848061620303100500123880070000c30205042009408144502300100d1628207200c5025081c0380d21806b080300e2300c598208681826200a0100d00030c7200c0380701ac200c038ac4210048e1c80300e01c06b080348601807158842b9c008380701ac200c038ac421390121c80300030ca4414181512c508001238680e058a10046b00401c24204c24030b10181880280091c40038000618102821004a040a2281180080680700e0358401807158842001865220a0c0a88e40487200c58a10002470d01c0b142008d600803848409848061620303100500123880070000c30205042009408144502300100d173801b14104ce40528c813780118381040a08100d1000e004034011d10116840c03800186040a0840128946104a30472210040b09408a07a2802d1c0168a0804650c4044620300180716288008141400381c808948828102c1390030074516282011a48502281e8a00b47005a2823d12020817198202e444003590007450218a21105802098a8114004650e442034060948038e400c7202203a0a008e88c03444a320011909b120433a2006b20086289e890198202e44200348a1a0304d014268181290071c80191d022074143d140044161180a27828258a0801a445880c002321390112001c00c03800186040a0840128946080232801194320144c880c06b080c1c1018070900c2c40600048e008ca1c8840e4404390060803846054410cc150228000618400c4b14400018602050598022e441024030b10050e4044b141008d24281140e450480a6125180807451c88404806129007080384e400c07406251821480380e80c4a3042608a13044474700073820cdc0230444307021838258a08044160605440700e62030008e8894608e442058a10080384600540824c0018601d018e40c0b141008d24281140d89027a240722101a0604900c24204c100709c80180e80c0691403488968e00946080691134070281180012384206810070908130a401c4a3042608a130444337008c1110c1c0860e096282011058181511b120433a2006b20086289e89000d228722823d10101d01894608680c1340c099101998022cc02166080b91080900c24812166008b10050a401cb14100882c12018490242cc0116200a1c8088046426c4810ce8801ac80218a27a24066080b910800d228680c1340509a0604a401c720064740881d050f450011058460289e0a09628200691162030008c84e40444a304620280180700030c08141080253100c004058b140200d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98a5457094e1a2424283808080808080ff, 0x250820012440181400412000418008240020a),
  (0x70c98a5457098e192424283808080808080ff, 0x40a08040700281c00491000c302050420094df000fb01035d001ee00001b0800d80800a280142200083002090008240020a),
  (0x70c98a54570a4e162424283808080808080ff, 0x98c0188600061808141040a08401292b820001860080e02051010282f48407d0204e8e0064510600262d98076c4020e610183810c1c4003608006180101c000c30d102890248400640098a040b21408a00101c000c30401280e610b4440080250205101028200d8100c07004c452b8200028a0098c018861408840030c0802500061802038a04505a2100c00a8307023440a5a2202d10080a0580621101055040b04600540212c502280036080030c0030c180150084b020582a045000186040b200415406211028160036040301c01311001450100e090248183811a2052d1101688040212c00186004c440a0580621101055040b0490248800701801528114001b040028a0080e000618400c495c1008025020510102820222801110b7c003b7001d5c007ac000012440180c00412000418008240020a),
  (0x70c98a54570a8e152424283808080808080ff, 0x2d90006401401b0400d808006180122200083002090008240020a),
  (0x70c98a54570b0c962424283808080808080ff, 0x1ed000e0c1025182000c3002d020028a002488048440180c00412000418008240020a),
  (0x70c98a54570b0d152424283808080808080ff, 0x5aa00000c3001b020049100a050006180122200083002090008240020a),
  (0x70c98a54570c4e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98a54570d0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98a54662b0e192424283808080808080ff, 0xf60001b0800d80800a280142200083002090008240020a),
  (0x70c98a54668a4e192424283808080808080ff, 0x281141000e068042340033100c140860ac4101914101e44003608001860080e0050380092207b00760203b0081d880001b0800d80800a280142200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24735000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x70c98a5467094e192424283808080808080ff, 0x140e08160a811401038268042340111a00188428242144150c08207043001c3002a5a208005039408a06802234003108504842881004a00a07003a040414c04a280109200848408070b440200d82000618020380140e0024881e8200f60001b0800d80800a2801422004120010480020c0020a),
  (0x70c98a54670a4e152424283808080808080ff, 0x20705000e040064100310088a0d00c01004a5022800888540844b440200a072a30440281c00d810c0c52d10406411407a10001450040700281c004916bc0041e8200f60001b0400d808006180122200083002090008240020a),
  (0x70c98a54670b0c952424283808080808080ff, 0x36020028a009088006180122200083002090008240020a),
  (0x70c98a54962b0e162424283808080808080ff, 0x1268430504e0822006c0807061408440202c010160100c5f4081db800ef80074e011e70004f30067880060a040030c0101c0c1440012440180c00412000418008240020a),
  (0x70c98a54964b0e152424283808080808080ff, 0x20380140e00248806c2136411d70046f80076e003ee0004b90425d8032e4000360801b010c140860a2148840a4410522010006180122200412000418008240020a),
  (0x70c98a5496894e1a2424283808080808080ff, 0x10533100c0c880c072285022801c861c8880e44206598006286001c220180e009889288a0946084a3013002328114001d0411446502608c00a8303884a30425114128c04c8884072180c50c0140e00c222a045050218188219408a0600460074080603802622c403001116008299880606440672210391101966008b31001d150628600301c01311310433100c004458020a64003828114001d04200623001310850404458c40606202801cc11408a000e820098880603884288644420390c0140e00c222a043062018281140c008ccb3000c50c10851001c220180e00988860308400c41820a31043060a08c008c60026620182001c031430181c4180152813050f41187b00e3a8041c8a1408a007218722203910819660042144007088060380262201318001862c31001048262086210a2180099880c0c405001053100191880606440672210391101966008b3100c50c1085100301c0131103982008298800c8c403032203391081c8880cb30045988062860842880180e00988804c6000618b0c4050228003a0830504082410802533c4018c240c610458601060a040030c0101c0c1440012440181400412000418008240020a),
  (0x70c98a5496898e192424283808080808080ff, 0x73010060a043050401b0800d80800a280142200083002090008240020a),
  (0x70c98a54968a4e162424283808080808080ff, 0x29304188048a043062018060a08006180502c18015180098401c2a04600c141100190400c4800700390c0e8301c90080131852608310180104824a14100f410e8300641443a0a0526010411600a0583002a200b0980099408a0a046062012310180305040030c200322001c0104821004a006c08060380262208241250a0807a0874180320a21d050293008208b00502c30013281141408c0c406000e05004c4430504800700018610019010482200621801531009001b020222801110bec00274500e482072600060a040030c0101c0c1440012440180c002090020900020c0020a),
  (0x70c98a54968a8e152424283808080808080ff, 0x40700281c004917d8006c9008741043a28019005006c1003602182810c1440006180122200083002090008240020a),
  (0x70c98a54968b0c962424283808080808080ff, 0x80070251903ea003408a00232450228100191408c009051100312001c010482082481c1500c00a912062a0422048288401280e4500730425180865060944504a32052620281180200940824804120a9304004058f680025182392081c98000030c00b40860a04305040028a002488048440180c00412000418008240020a),
  (0x70c98a54968b0d152424283808080808080ff, 0x5023004510830184800700201a08018810482082410802512843032d000168200b40928c21c8840282a158a1012843032430196803002306030802d04016112518439108188060a04605021828118004650b144004120808ca094610e442062018128c2084098e442001194008ca14e840e7020011940c5089408c0b144050228005a083050408241080250080b1628040030c006c0860a04305100049100a050006180122200083002090008240020a),
  (0x70c98a54968c4e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98a5497094e162424283808080808080ff, 0xc21116280c18860402f024a301280170c0a88600540222c00e0c060a08006180131100c070036056884095c1001053004c60006180403861088b14060c430201781251809400b968820302a201116007060305040030c0098880603801b02b442018015008298080700212401090b76003be001d5c007ac00060a040030c0101c0c1440012440180c002090020900020c0020a),
  (0x70c98a5497098e152424283808080808080ff, 0x20380140e00248b76003be001d74007b800006c1003602182810c1440006180122200083002090008240020a),
  (0x70c98a54970b0b152424283808080808080ff, 0x3dc000305021828800cc100660403b0000186002488024440280c00412000418008240020a),
  (0x70c98a54970d0a8e2424283808080808080ff, 0x4070006180222200412000418008240020a),
  (0x70c98a64362b0e1a2424283808080808080ff, 0x501440202c02018bb3003188222cc8256200800619a6008ac4802900600124401814004120010480020c0020a),
  (0x70c98a64364b0e192424283808080808080ff, 0x589045200c522102910414880401b0800d80800a280142200083002090008240020a),
  (0x70c98a64368a4e1a2424283808080808080ff, 0x4258280a2010550088a1880605210c00e0a000c30026220180e45540aab20155500a848254240800a2802038a042201114310181880a0b580254220803a040301c0845100988840d05408a0a0442001453e8102200981004c04061020304ae208a8482000c33ea0037d001d71006a8020012440181400412000418008240020a),
  (0x70c98a64368a8e192424283808080808080ff, 0x80c1251432ab0080e80caac012a9822564400fb00680864a80c354040220b01838454240aa104401d020140e502280203042009801b04000c30040700281c004917b8000a8a09aa00801b0800d80800a2801422004120010480020c0020a),
  (0x70c98a64368b0d192424283808080808080ff, 0x1a4440c03872006140511a021808262644063c141148c1030702c40304ae0841a4440c03872006140511a021808262644063c141060e058806095c10801860006192b82195c10801862d504133901b9c00cee007d50016e8000202c72210358081ac0085200c00d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98a6437094e1a2424283808080808080ff, 0x60629509045500c150c11a841150882d50106002a1a8600006180101c000c30a8219800a84a184081a0840d100030c07a887d02076c01349880d5040526012a1209aa010d5004502213dc0036b010f58005ae002a110401d020180e0098882114400514080c100e03004c44026280222c00741003a0400618c21110098a060239aa0204a1812a8060140b0490941034100740807018026220028a0201c22944514b02103486988235c40149840a0422081a402092800618c211162828128604aa018d500402816004c503011c1838102415060e2126620a4c0203988003a040301c01311001450100e0108a2020a6400381a8209a80a0d40606a8202101a00905400e8100e03040d20108a2013110098a040d04005140101c40038008298400c4fa040c00380a0289000e04a18130013044160a0058a0422081a0820928108a20222c00741000c30020380403800145004c44a46082a184300130211454088400e8100c07004c44026280222c00186040d0400514040386a810354101aa0204a18402816080189f408180070140510082980424802121000c302030420098fe000d26080012440181400412000418008240020a),
  (0x70c98a6437098e192424283808080808080ff, 0x202600a0718808940860620066a80806083830708021a10241880869050142040387f000406c100030c0101c00a07001245ee00001b0800d80800a2801422004120010480020c0020a),
  (0x70c98a64370a4e162424283808080808080ff, 0x7c4207e8103fc001fa800fac000012440180c00412000418008240020a),
  (0x70c98a64370a8e152424283808080808080ff, 0x45500845114050a81109408a000d8100d842001c0080700202a00248808aa0108a2280a15022128114001b0201b080201c0080a8800c80049100a07000a2810182080c1080263dc0014c84001b0400d8080061801222004120010480020c0020a),
  (0x70c98a64370b0c962424283808080808080ff, 0x7b400358081c18205230429006000c3002d020028a002488048440180c00412000418008240020a),
  (0x70c98a64370b0d152424283808080808080ff, 0xa0288046422006240038100190501440232110031008ca00a860023280201c2001c0501446814452a2001ea200d61001b8860428b23205ac008a844152a010108c4040580845129022000a2810182080c1080263dc001ac040a541029006000c3001b020049100a050006180122200083002090008240020a),
  (0x70c98a64370c4e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98a64370d0c8e2424283808080808080ff, 0x407000a2802422004120010480020c0020a),
  (0x70c98a64562a8e1a2424283808080808080ff, 0x225080b0880030c0101c020188100c404054a6c805160101b2080dd00183010c1820012440181400083002090008240020a),
  (0x70c98a64564a4e1a2424283808080808080ff, 0x45908a6cc00c004c5a3000364101ba00b420801c140c1840040700030c0131100c07003a0801d02183010c1820088a148840a4410522010012440181400412000418008240020a),
  (0x70c98a64564a8e192424283808080808080ff, 0x50380c814a4420522082910083060201914002488040703060801b0800d80800a280142200083002090008240020a),
  (0x70c98a64564b0d192424283808080808080ff, 0x2d08214803004058a442052208291008306021830400d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98a64568a8d192424283808080808080ff, 0x201a14803988060022a1502180100d004544e442051a103d808030704cc10103a0301d051c88405200e340509a0604e400c03aa0011508dc029c88407200a340c0807610012386808601d14008a840e01ccc104020989204840030cc40300201a0080a96f001f70005ba0028d008306021830400d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98a645708ce1a2424283808080808080ff, 0x3201440d45009251512411540300d510a24c06a8081800980424c2a182150c0b000d0d4300a242135040954031aa00806a88012188130c140844a248135040954031aa00806a8802118864c405430200e8100c0708830402622f9040ea820006e200d50201c14037400140b090248a6c0103508954031aa010ea401150c0a81305902224a1812a806006e200a058a4c4024092180119b2208d93000c98801aa2001d020180e00988a811084418400186400383201440382800e81035140249454490406a8851260354101aa0202a182300131a840403710c00340109300061802622d5020250c09400b09024880070010510082843061008141049288090c540844a24c0628281540300d90401b88028160120a80d42201c14037083000d0c004c80070010512001c0d4240fa040ea808088308d42082a182150c09a8600306100018608c25289204543044a106010930006199022206c82035180108c5408840243111061320144aa018d50046a8203140c1aa08006a11110610006180d5020502c64028954031aa00801b8802816293100306101824824092329044d400c2006208c251a8411449020018664088b200c449094a4c02035180090c58a0605500c6a80201b2080d422220c20c1242001c1aa04006a1111061120490400c400186035408140b0a0058020a201050b54040e0094a4c406a82001a8440030c06a812a806064c40e0094a4c406a82001a8440030c06a812a806064c40304901810c2801600828804142a2481150c09c0039aa0104a18100740806038026220814108026000a29902225500c6a802293100c008cd93000c988000a2802630a04420c184020505408840028a0201c281089900a2d5010300130a8218d41082a18411061120491000e0d50200350881aa045410c2a184350420140b0c004c5002c11061120490400c40028a0201c008288041420814108026003a040301c01311000c300407149820183010c1820012440181400083002090008240020a),
  (0x70c98a6457098d192424283808080808080ff, 0x4344001860048e0128a0902420091c02514281180900c262060010d1000618400c4fe0008c1840205044a0d0840580281500745140844a0460280341286040123804a280c1240c8038d4208200e1010d1120184c40c00018610031020504200986202201013120184c40c018308040a0920184c40c0481212403098818030610182487b01002050420098fe000f121029508008070f70005ba00295040306021830400d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98a64570a4d162424283808080808080ff, 0x1c0039084a26810670422000618c008ce88417d0014231454a88008cc17062004013010288fa040ff0007ea0036b800f580052a0801d8400ed005a1042d180060c2001b020180e00b41005a043060218304002488030180281400412000418008240020a),
  (0x70c98a64570a8c962424283808080808080ff, 0xc182000c3002d020028a002488048440180c00412000418008240020a),
  (0x70c98a64570a8d152424283808080808080ff, 0x53a0001d0400e80418308006c0860c04306080049100a050006180122200083002090008240020a),
  (0x70c98a64570c4d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70c98a64570c8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98a64662a4e1a2424283808080808080ff, 0x1cc04330180180e035408012440181400412000418008240020a),
  (0x70c98a64662a8e192424283808080808080ff, 0x454404a2100d0600407008062040310101536c011f60007a0403d00201aa040dd0001b0800d80800a280142200083002090008240020a),
  (0x70c98a64662b0d192424283808080808080ff, 0xa54401d840c0071005842068210348000c3080385080a26806002510880188040580202c022508080b008062af400d3e0069104548902ab40275a002ed0000d6021004c742201e8100f40085200c00d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98a64664a4e192424283808080808080ff, 0xa07003a0801d0200e81000c3004070009220222801110bb0101d8040ec40000d84006c0548840a441052201000a280142200412000418008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26640000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x70c98a64668a4d192424283808080808080ff, 0x81a2040131000e0680420201a1a001988060a043001114060038a4602fd000291843b0101d8040ec40000d41006a0403d000028a0024880284402814004120010480020c0020a),
  (0x70c98a646708ce192424283808080808080ff, 0x20a2010508100e003608001860080e0050380092201b0800d80800a280142200083002090008240020a),
  (0x70c98a6467094d192424283808080808080ff, 0x5a904840e0820118200985002c0c007350061b5201d405003488950071a80305002c040230a8288b5209da900b505004013084282680607f0004128a001238f6800991510a86043001c081c12a02c01ac0590828a542000e8a0941a0a46024a1064202c0140a8401c250068040e081ac054a840250684202c0140a803b0810341000c3080384a00d0020a62a02c01ac059082801d14742202950804a0d052301250832101600a054200e12803400061810aa21004c040e08088b0800c81004c6a02801ac04a8038d4018280160082980123801d84081a0806e100a05454058280340024700414c1004c040e0928418d41044a181150c086407032038a54200c007281088012380030c025143e8103fc001e8440291820a8700a00580222c10070840d043001c081c1210a21a008884282fa040aa02c01a445908285234000ec2000618103821800e50211040d054a8805401c6a00c1400b0d004442141340303501403001c2a0c1000c301a4440a0542a0c14202c0140a8401c25006834030000618d42801004c7d0205a8281d088052304150e01a8300a00580222c10070840d043001c081c1210a21a008884282fa040840e09401a0840c25002c0c00714a4505418284058280160140a8840c268060000c3108504d0044e844052a20295008a46085002c081a08600381038268022210a08803840370801d140281501a4454a88001d14528140006194a01452304280160088b0401c2103410c007020704d0044421414202c281089090a2069110340e3e8102d4140fa040840e09401a0840c25002c0c00714a4505418284058280160140a8840c268060000c3108504d00442a0c102815080385080b05006834030000618d4280e844052a20295008a46082a1c028016040d043001c081c134011108504401c201b8400e8a0140a80d222a544000e8a2940a00030ca500a291820a8700a00580222c10070840d043001c081c134011108505080b0a04224242881a4440d0386a180080260de8023001c081c1081a0908510d004442141150608140a8401c28405850211281180a00d068060000c30a83040a054200e14202c281089408c050068000c3148d0094a2868022210a0880385080b0a0422502301401a0840c268060081a08600385418200186028150074506f401200e14202c281089408c050068210309a01800030c103410c0070a8604541820502a10070a10160a00d068060000c3040d043280c5401c52a011400b003a280502a0348884013175081680227b4006db0036f0010091c0c007020704206824214434011108504401c28405850211281180a00d04206134030040d043001c2a0c1000c30140a803a282a0c102815080385080b0a0422502301401a0d00c000186150608140a8401c28405850211281180a00d000186291a0129450d0044421411b5044a83040a054200e14202c281089408c05006834030000618541820502a10070a1016140844a046028034000618a46804a51434011108504401c28405850211281180a00d04206134030040d043001c2a0c1000c30140a803a2837a009b904480385080b0a0422502301401a0840c268060000c3040d043001c2a181150608140a8401c284058280341a01800030c103410ca031500714a8045002c00e8a0140a80d2221004c290860600381038210341210a2108505080b084851000c301a4454a8400502a00e8a002471750816a0a000186040d20d00444214108026350030a42181800e025109a0088840c2b6a00dd4206de00340942a5420502110024700061804a28150511a010854144c00540422a0600389004c081c1210a20201182009852304081a09400b1d08802a0c129184002470800c8081c134011148c04a46085002c742202940a14a88084058424288801880030c06b0152a100128a00a0540212401090ba1100a4602103410c0070128a0103821800e02815020704103840018650211040d05d088052301081a086003810aa2840586d4807a11014a8805230128016188284206821800e040e0806e1003a28e844052a10295100a46025002c310508a82885430484058081a086003810382081c2000c301ac040a05428026128250a86105004c01d840281501a444a8038d4018280161286100414c00186040e0860038206820222c02514094128543082802600ec20140a80d2225401c6a00c1400b094308020a602514040d200030c081c10c007040d04006181004c08026108505d088052301081a0860038103824a18128034060039a80a0840582a00e295008a00d04a181035808a8608401c2d40504202c01ac05d08082a18200e8a08038420682e844029180860038103822a0a250230007450d00c0020a608026128604a00d01800e6a028210160a8038a5402280341286040d6022a18210070908184d00c01004c000c3108504103824214134022040131a80c0d40280c1c11400b0943021800e6a0280006180d6020502a02514128604a00581800e6a028210160a8038a5402280161286040d602200e121030800618943025401c6a00a350141408443002e0ca03060038206826a104340221a009003a28081c1210a09a011020098d40606a014060e094a84001d14280161286043001cd4050000c301ac040a05404a28250c09400b03001c5401c03580a95008401c20502a2a02c148431a80305002c250c0864071a80a08405803580ba1101d08085230110070840d043001c081c10105336a103b5201680242a00e1484309430206b016a0283a1010a4602200e10c007281180840c268060000c3281180840c268060081a42950814084404a28350821a0110012380030c10031148c04206825002c74220108504943025002c0c007350140400c40018603580a95080094500502a01092008485fc001f6800b4003281180d00c0d403074202295008a46026a104100708120c4012384206134021000618400c4800700c80e281180206821800e081a41a018020098a54200018600848408070a541000d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98a64670a4c962424283808080808080ff, 0xe4100028a0024880301802422004120010480020c0020a),
  (0x70c98a64670a4d152424283808080808080ff, 0x88b04d03045210c340211a001802d0401681291843a1101a8028a04c10358401ac054a804d4050340c1148430d00846800600b41005a04a4610e8440081a0860038103821034808026295100503440720a0310c148c21d08801800e140d1040d20200980403850211040d20200986818234003350051a804852308280163a11000370408cc101096281180103821800e6b40081ca04108a8fc040035808a06880e41406218502112001c1408440028a4bd0075e0034a840d405052a2030015004154c0034340c11a0088a46105002c74220088b0420098fc040742201a0604d034008cc1040e0860038a4602523086002a0082a98006868006035808188454a8040212c00b40a810892f401d780080b411a0608d000cd40140c1c0b500900d602281a20394081c8280c430040380014525e803af0010212c00dc0a9508140844a04c14202c0064394a8801838174201023305800a8020aa6001a1a0608d004452301081a0adc083f8080e8440340c09a068011982081c10c007148c04a4610c0054010553000d0d000cd7800cbd0041ac040c4220212c00b412950800a05401681011140088841008cb7800d2a08000c3001b02001860024880244402814004120010480020c0020a),
  (0x70c98a64670a8c952424283808080808080ff, 0x36020028a009088006180122200083002090008240020a),
  (0x70c98a64670c4c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70c98a6496298e1a2424283808080808080ff, 0x9542044a100740806038026220131431011000a280203802026010130100c40cb02183010c1840012440181400083002090008240020a),
  (0x70c98a64962a8e162424283808080808080ff, 0x49a1006c080706008942001860080e0100c4080620202a67c0077c003e7000183010c1840012440180c00083002090008240020a),
  (0x70c98a64962b0d162424283808080808080ff, 0x167010f3800326c03830400051406311190070b52055a9005a3000c182005a040301c5200c006c10036043060218308002488050280180c00412000418008240020a),
  (0x70c98a6496494e1a2424283808080808080ff, 0x4214452220020904104821004c73a0066c82001d020180e00988804c50005140101c000c336c400b42085a3000c180860c2148840a4410522010012440181400412000418008240020a),
  (0x70c98a6496498e192424283808080808080ff, 0x1cc04001b015221029104148804183010c184000a280142200083002090008240020a),
  (0x70c98a64964a4e162424283808080808080ff, 0x5451060026011140060380262201314006c1000a2802038001866d880168c01c9040e4c000c180860c2148840a4410522010012440180c00412000418008240020a),
  (0x70c98a64964a8e152424283808080808080ff, 0x50380c8141830100d0c001244020381830800d82006c0548840a4410522010006180122200083002090008240020a),
  (0x70c98a64964b0c962424283808080808080ff, 0x1192148090a40180202c5221029104148804183010c182000c3002d020028a002488048440180c00412000418008240020a),
  (0x70c98a64964b0d152424283808080808080ff, 0x6c0860c04306100049100a050006180122200083002090008240020a),
  (0x70c98a64964c4e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98a649688ce1a2424283808080808080ff, 0x80686004601218a811080445482451310430a8a0854502a045000741060c11000e0a241150228191019c88042a228046608104c4802c262086502282001c0054624a381210e0b91101c8840d5040722200104c5880c05500c3c0e0066e00c008ca044201115209144c410ce44202a806354100545042a281502282001c0324300222a30023281141000e0421c445508a2aa0433700193100c0a20608300cb02041316a810354101c8880c40600281c003a040301c013110080e1005844418418144200322001c0400c4d91404a988274c000a0700101c2a806391101c8840d93000074080603940884013110014502090402628080ca62030000a280203820062400382811414086062086300130088a9408a000e8200145088309000e0040340c182020904200980018662018006e054107062181281920088a801d040028a00988b5408144902a24110c1820a8a054086060026280163100c00030c0403401051008285aa008183010c1840012440181400083002090008240020a),
  (0x70c98a6496898d192424283808080808080ff, 0x398080306021830800d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98a64968a4d162424283808080808080ff, 0x2d18029304004442e482072600060c1002d020180e006c10036043060218308002488030180281400412000418008240020a),
  (0x70c98a64968a8c962424283808080808080ff, 0x7b400392081c9800183010c182000c3002d020028a002488048440180c00412000418008240020a),
  (0x70c98a64968a8d152424283808080808080ff, 0x6c0860c04306100049100a050006180122200083002090008240020a),
  (0x70c98a64968c4d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70c98a64968c8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98a649708ce162424283808080808080ff, 0x201c0090c401b0201c0a0098888830940860a04600c0a21001900030c0101c100312001c01048260026006c080603802622a04500098a008499104620423104065088308802c29d3004e904374800aa018d500450221060c10104821004c7701079a083cd8012a281006c080603802622040387e0207f2003fc0010028a6a8100140b0a005800d8100c07004c44005140403801051008285eb000183010c1840012440180c00412000418008240020a),
  (0x70c98a6497094d162424283808080808080ff, 0xfe000df4006d7001eb000a54102d180060c1002d020180e006c10036043060218308002488030180281400412000418008240020a),
  (0x70c98a6497098c962424283808080808080ff, 0xf68005160138a081c58001830400b40860c04306100028a002488048440180c00412000418008240020a),
  (0x70c98a6497098d152424283808080808080ff, 0xc184000c3001b020049100a050006180122200083002090008240020a),
  (0x70c98a64970a8b152424283808080808080ff, 0x1ee000a64200320c019028306021830800cc100660403b0000186002488024440280c00412000418008240020a),
  (0x70c98a64970c4b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x70c98a64970c8a8e2424283808080808080ff, 0x4070006180222200412000418008240020a),
  (0x70c98a64a6294e1a2424283808080808080ff, 0x1085114086001318081a08082980806220062502281e011033030c6120630808184440030c0101c03088804c6020682020a6200320084900030c0101c52208a912045005499a108225101844402630001860080e2101440e4500222c210a2040d04800c802124020188b32092b4210028a546201484318c042200e104160807608220a840064046280a00a9408a02802a0462828114010582082c808026004c50206820028a0080e020b20200985210c63010804c500030c10341001450040700414c0658103088820b20200985210c630108184440262800186081a0800a280203802121010920b3208089442802a0308a023141408a0a046004160800c30105908007020032040d04005140101c62088908504c004c8007001053018445408a00101c00145040d040030c2cc82010920100c5080a20804a0cc05003a040301c07301546010012440181400083002090008240020a),
  (0x70c98a64a6298e192424283808080808080ff, 0x12884c404401914002488040700404c0202602018bec000f408001b0800d80800a280142200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26610000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x70c98a64a62a4e162424283808080808080ff, 0x1f1080f8840035c0b66101f10800621101055000a28044501800e10070840d04105820730403340b83100108b02a0a229092004c60041540621101114012690089444415130013000618020382802a400380082a80c422082c104164000a280203807304033050a8a0848982e0c4000f41382180108b02a0a2290a0948c10a42486002603108a81180020388007000145000c3008944013180080e0082a940844a046029092019a04c004c082c102251004c6004154082c150211281180a4248600260098a3930054890284051688120670080c4222a2810c0071400b02068200186011140100c5408a01004c040253e600001b020180e039808012440180c004120010480020c0020a),
  (0x70c98a64a62a8e152424283808080808080ff, 0x492115011006860009220101c010150080a808062fb000552011e81005401401b0400d808006180122200083002090008240020a),
  (0x70c98a64a62b0c962424283808080808080ff, 0xfa80070608148c10f40800730129006000c3002d020028a002488048440180c004120010480020c0020a),
  (0x70c98a64a62b0d152424283808080808080ff, 0x601a254a081a8088040580403162640bec000f400406b0162480b12045528047a04029006000c3001b020049100a050006180122200083002090008240020a),
  (0x70c98a64a6494e192424283808080808080ff, 0x50380424200491100312001c0212a2780440c007335041da8000140e00740b4c41127600d3900000c300503800922800703c0220600399a820ed4006988234e4012760000e81000c30012440281c0212101092148c10036080101c522102910414880401b0800d80800a280142200412000418008240020a),
  (0x70c98a64a64a4e152424283808080808080ff, 0x545102802a3001300360400514004911620529110020098400647d0204a8a205005460026006c0800a2800922022280111094e410a760001b0800a07008884009220101c6f8007ec003b7001d3900522102910414880401b0400d808006180122200412000418008240020a),
  (0x70c98a64a64b0c952424283808080808080ff, 0x1b0152210291041488040028a009088006180122200083002090008240020a),
  (0x70c98a64a688ce192424283808080808080ff, 0x40d1004454220c250228281141000e0a045040038040d100281ca0450011152001c01009455304620182ab005b28104802e310c0aa1029c8044959100c1c2065060328140532402c980050380cb02a248151208b540800a05860026620180088a804144020a1010512810c00281c00e8100d82000618020380140e00248b540105450401b0800d80800a280142200083002090008240020a),
  (0x70c98a64a6894d192424283808080808080ff, 0x424802121000c3018450c4144421445023010851020098620a20308a002471000e00804a29184391080c414408cc1081a0860038500546004631050bdc0028428808cc130023020b043001c5230132203318085ee001620a204660840d043001c2802a30023108510c41c0200e10416128114152880620a204d60080384206821800e6203001845010582800700416104013011982082c104a2810851020098800703c0211e0088500541800e49580b4ac012d600a941035141318410c410c620a20308a001618042420403429182300545c8840181c10c0e1110150c414408cc101116108504a0058c4024041608600380d450c01512202a0088b084282600265026082330588048082c10c80e064070206821800e210a2008298c004cc402403088808298842824214401116000c300030c06114300133100900c222020a6081a0908510842820222c00186000618320381800e046608801880d450c01512202a0088b08428260026502608082980a05c061111003102330588048082c1010920084845054420062502282a5100c4144082c108026281140645441800e29086310444c004c01d1401116019609528405002c100709e0121a00b01901c04d60040d043001c082c103580840130a80385401c28016188604500541901c03580819418800c80222c03514391080a4602103410c00702330413980a0450210a0b50060c43022802a0c80e01ac05c8840523010c00702330413980a04506802c01ac04135801034101116019608a0058c60216a00c188604500541901c72210391040a46021800e041608401314098240064081a081ac20c4182620a1310c0950070500541901c03283391080a46021800e04660827301408a0d0058290861400b0c41c0a04c1100708a00a8320380650672210391040a460209ac0081a0860038105821004c0018615a411ad200620a23105131014153900c40140308a3401618c2025401c2908618838004458065063220a148c04c004c01d14502608640715284009ac01401506003810582c40602003204254420098082c114151391081c8820c4050310511400b00a05c06b0154e403100900c22802124010909400b0c004c1800e0c007020b042068206b01032c0824160200985401c54e4001ac04118a209450081a08600380414cfd000600a8b10140c4144600260308890850484288020a60111601845152820f610094015148921c8820a9410502280a0985409425401c6802c019610134905006814015008298206901004c041608600382068296b00600a8b10140c4144061140018635a4018c240c6104000c302012988060a940200d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70c98a64a68a4c962424283808080808080ff, 0x1114008885000e02a2c07d4004088a00444280070040250a8a0949820c40607c4203f2000a4608e482072600000c3002d020028a0024880301802422004120010480020c0020a),
  (0x70c98a64a68a4d152424283808080808080ff, 0x1aa030c00b8c03422a0a20105530a844ad6000502e3220a060038a46025230800b41005a040884cab4806240898009956500c4024502509484843001c2a28130013005a0802c22523087221031009004442022286bc0040888409248022210201a2de002ad208d690054a01000c3001b02001860024880244402814004120010480020c0020a),
  (0x70c98a64a68a8c952424283808080808080ff, 0x36020028a009088006180122200083002090008240020a),
  (0x70c98a64a68c4c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98a64a708ce152424283808080808080ff, 0x502282810c054114220c140038042944084620502c0882a0a00a80424ca0450081a086003810582082c811060a001c01009418388562080084994086062182628141800998a060d502002816008288041420140e006c0806c20005140101c00a07001245fa00001b0400d808006180122200083002090008240020a),
  (0x70c98a64a7094c962424283808080808080ff, 0x1f9000e0c1029182000c3002d020028a009088012440180c00083002090008240020a),
  (0x70c98a64a7094d152424283808080808080ff, 0x56a00000c3001b020049100a050006180122200083002090008240020a),
  (0x70c98a64a7098c952424283808080808080ff, 0x36020028a009088006180122200083002090008240020a),
  (0x70c98a64a70a4b152424283808080808080ff, 0xfd00000cc100660403b0000186002488024440280c004120010480020c0020a),
  (0x70c98a64a70c4a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a),
  (0x70c98a8c370b0e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98a8c570a8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98a8c570b0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c98a8c670a4e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c98a8c670b0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98a8c964b0e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98a8c968a8e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98a8c968b0d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x70c98a8c97098e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98a8c970b0b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x70c98a8ca62b0e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98a8ca68a4e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c98a8ca68b0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98a8ca7094e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c98a8ca70b0a8e2424283808080808080ff, 0x4070006180222200083002090008240020a),
  (0x70c98a8cc62b0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c98a8cc64a4e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70c98a8cc64b0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98a8cc68a4d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70c98a8cc68a8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98a8cc708ce0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98a8cc7094d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c98a8cc7098c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98a8cc70a4b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x70c98a8cc70a8a8e2424283808080808080ff, 0x4070006180222200083002090008240020a),
  (0x70c98a94570a4e0e2424283808080808080ff, 0x101c004120010480020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x70c98a94570b0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98a94968a4e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c98a94968b0c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70c98a9497094e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c98a94970b0a8e2424283808080808080ff, 0x4070006180222200412000418008240020a),
  (0x70c98a94c68a4c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70c98a94c7094c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70c98a94c70a4a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a),
  (0x70c98aa4370a4e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70c98aa4370b0c8e2424283808080808080ff, 0x407000a2802422004120010480020c0020a),
  (0x70c98aa4570a4d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c98aa4570a8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98aa4670a4c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98aa4968a4d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70c98aa4968a8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98aa49708ce0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98aa497094d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70c98aa497098c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70c98aa4970a4b0e2424283808080808080ff, 0x4070012440280c00412000418008240020a),
  (0x70c98aa4970a8a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a),
  (0x70c98aa4a7094c8e2424283808080808080ff, 0x407000a2802422004120010480020c0020a),
  (0x70c98aa4a70a4a8e2424283808080808080ff, 0x4070006180222200412000418008240020a),
  (0x70c98aa4c708cc8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70c98ac437094e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70c98ac4370b0a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a),
  (0x70c98ac457094d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70c98ac457098c8e2424283808080808080ff, 0x407000a2802422002090020900020c0020a),
  (0x70c98ac4570a4b0e2424283808080808080ff, 0x4070012440280c00083002090008240020a),
  (0x70c98ac4570a8a8e2424283808080808080ff, 0x4070006180222200083002090008240020a),
  (0x70c98ac4670a4a8e2424283808080808080ff, 0x4070006180222200083002090008240020a)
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
private theorem checkK_3 : checkK 3 = true := by decide +kernel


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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA3 hbr
  have hkA : checkK A.card = true := by rw [hbr.1]; exact checkK_3
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have h112 : ofMask 112 = ({4,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => hbr.2.1 (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hf1 : (filterPool poolA A).elem 98 = true := (elem_filterPool_A 98 (by decide)).mpr (h98.symm ▸ hbr.2.2.1)
  have hf4 : (filterPool poolA A).elem 112 = true := (elem_filterPool_A 112 (by decide)).mpr (h112.symm ▸ hbr.2.2.2)
  have hfilt : (!((filterPool poolA A).elem 97) && (filterPool poolA A).elem 98 && (filterPool poolA A).elem 112) = true := by rw [hf0, hf1, hf4]; rfl
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hkA hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 :=
  R38Unit21Proof.solve_all
