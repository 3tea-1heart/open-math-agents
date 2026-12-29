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
  (0x70d1922c364b0e1a2424283808080808080ff, 0xc0c08012440181400412000418008240020a),
  (0x70d1922c368a8e1a2424283808080808080ff, 0xc0c08012440181400083002090008240020a),
  (0x70d1922c37098e1a2424283808080808080ff, 0xc0c08012440181400083002090008240020a),
  (0x70d1922c370a8e162424283808080808080ff, 0xc0c08012440180c00412000418008240020a),
  (0x70d1922c370b0d162424283808080808080ff, 0x18181002488050280180c00412000418008240020a),
  (0x70d1922c370c8e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70d1922c370d0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70d19234362b0e1a2424283808080808080ff, 0x2550803a040380c620280098a00407004058044a102018804c44005148c48169c043ce001c6040181810c0c10012440181400083002090008240020a),
  (0x70d19234364b0e192424283808080808080ff, 0xf7000718100606043030401b0800d80800a280142200412000418008240020a),
  (0x70d19234368a4e1a2424283808080808080ff, 0x1004604228a2b20515502b41844e2c02e1601c2090e5040211242001c02008c080c204060a510c0747002a3815201806061001d040030c0080e000a286004c8843160425128a049450462304039820104c410494344065a210384121800b00028a001860229440594242248042288100d1af001884a16cc206900903030802ca16001c02114402038020aa0c0a2000c300884c75006022d0908920ab014e71004ae01040119ca080013140014500407000618300264003804011810184080c10098a290180108a240068001450040700061808a511c0d0128a08c424802ca104125000a280884c0131804228804070c00586220c21124194031ca0084a281728082901406004c181840098a000a28020380030c0221308058402630084510080e1800b0c44181818430026194031ca0084a281111a0b9404128844a4050180130401182008c080c204060b5e0020e620b44205201825704001d020180e009888c0099480601818400741000c30080680028a00988a9009004450022216ae003d6001ca040181810c0c100124401814004120010480020c0020a),
  (0x70d19234368a8e192424283808080808080ff, 0xf7000728100606043030401b0800d80800a280142200083002090008240020a),
  (0x70d19234368b0d192424283808080808080ff, 0x398080303021818200d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70d1923437094e1a2424283808080808080ff, 0x23884a50140098a0120a9880500845108c2501cc41ca0803a140010530229440984407310728200e85000414c40068042289202a988050800700406096a20b000e04006844250b94020c0098a203102118860d214a0a01a0a200dc42800d00414c04c22400381202a80e6205a08a0098a02294474280080c108023003a040301c0131100145022944108a2080c1620141001a0080700131855208a80545ca008ee020810530130c1880c0c40482ac053e9003f50015208e04528821144101821004600740806038026220028a77010594031f4081fa0208080e1800b06004c0222c01053003a08006180101c0201c000a2802622c402801092008485f6001e5020728080e841074300181810c0c100124401814004120010480020c0020a),
  (0x70d1923437098e192424283808080808080ff, 0x845104060980130e40186500c00d82003a04020380049100a07269601f4081fa020fd0807ec003ee000e502072808394020742083a180190030606043030401b0800d80800a280142200083002090008240020a),
  (0x70d19234370a4e162424283808080808080ff, 0x31904181810c0c10012440180c004120010480020c0020a),
  (0x70d19234370a8e152424283808080808080ff, 0xc0c10006180122200083002090008240020a),
  (0x70d19234370b0c962424283808080808080ff, 0x319040030c00b40860604303040028a002488048440180c00412000418008240020a),
  (0x70d19234370b0d152424283808080808080ff, 0x303040049100a050006180122200083002090008240020a),
  (0x70d19234370c4e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70d19234370d0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70d19234562a8e1a2424283808080808080ff, 0x806204031010153ec003af001d3c0069c043ce0000d90406a8803740060604005140101c0c0c20012440181400083002090008240020a),
  (0x70d19234564a4e1a2424283808080808080ff, 0x558089a8411d6020eb0010cf402a00c40d11406a8802415060e216880430026759003e4013688206002c0c0c1000c300262201c1400c07003a040445002221022113f4003f6001d5c007ac00060604005140101c0c0c20012440181400412000418008240020a),
  (0x70d19234564a8e192424283808080808080ff, 0xf700003641006c2003602181810c0c2000a280142200412000418008240020a),
  (0x70d19234564b0d192424283808080808080ff, 0x110c00884480a610281500247030184800705a2080d101968808b4440350821009840465062028001861001a06880c0502a5a2202d100854602b441035082100984012380232831014000c30800d004422022183f8003ec040280613103002050409542344065a2010a8c10d4600a8051011d12c1110208a802321011940a0485088a03440615180ad1041688086a104201308411500a0540091c14030988181000e00232842228000c30800d062028400380110c008844f60200c0c10205042008c0202c6bc007dc000303021818400d41006a0403d000049100a05000a280142200412000418008240020a),
  (0x70d19234568a8d192424283808080808080ff, 0x390031a0c106880ca442234124108128d048202ca1020988c018948060800700201a008a8806844800700201a008a8806844181820c0613f0103fc001281210201a0a018430184800700201a008a88006180814114090820931000e00030c0201a2001c008068022a254028a5d009f8081fe0008c0c10205042008c280610c0612001c01028280070040a0840119ec041fe000d20180100d004054d7800eba003dc000303021818400d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70d192345708ce1a2424283808080808080ff, 0x4c5000618c2ac02d1601940308458206c8203508908b2001d0201c1441260820504084621045400740806038026220131400dc4213141880500482a026180a04903030480070040a0840119b5101a0034280171800b0d060201b885001a0c0099880501818200186004c4404144020a17d800794081ca0203a1041d0c0060604005140101c0c0c20012440181400412000418008240020a),
  (0x70d1923457098d192424283808080808080ff, 0x1d0820c8018303021818400d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70d19234570a4d162424283808080808080ff, 0x380253051098a820c5440251809a8030d40906a20854088ae260171208c144225180928830546084224840231310121b2181b8904140921288318c0420728103905201188502420028a180312c30810a8a02a30463010b1508182884c5440251809288300e5020720a001450a8c046004c42248140921083880c4300543063010b15081828a0c144262a20128c04944180728103905000a285460230026211240a0491608c0c602140231310181618400728103905000a2854602281211803101886188060022216201406245031b000168100c070431083018400d82006c08603083030418914620302001c0800d0189140c6410a0185880c080070140922832858a880c542062a08128c2050242804e1631042c30083122818c8214030b10181000e0281241508606245031904c4060400380a0490542182a3010c1640084b12b8206a104350820084b00415428124400381c012940068c06c1251809540392b8206a1046ae0031d8018a82018c820c1c401ca200c430058264af0075c8038c41095c02031088a8c046004c0212c031088140a850248c4028200340088a00444242248034932c3101418602a301150861089200c430040380c1c43188218a804c544002a180a0491000e02a3011801300d288c0058300262112090892004258020aa031088150c050248c4060028153100a004450022210c48a31504094610189140310c015089880c080070200340624500c4300542214030b10181000e028124034932830c18c410c5402400380624518a8202a30115086128c20502480790602a1101a49941860c620862a010a8c0454218800700c48a128c20502480790602a1101a49941860c540262a200a8c0454218054300c48a128c2050248804e14202c1109600c430182c8010960a8c046004c0212c03108b101400a05428124620141001a00445002221211240231443030410c42006c080603802d0401681001860205040d24c069a2586202830c0546022a10c63b0001886030710c620862a013151000a8601891462a08128c2084490c54106200c128c2031228422480862830da018c410c54020c48a31504094610422480201c21514008070034a20c1c430da0008070183886310431500831228c541025184065b010a8a0b0806151809801318c042a005442128a15141880a0c404802c13108920118a20761003b400084b050248c541002a11310141880304a30858403280151084a26002c251809a8c009461044058028153100a004154034a2010550441700ed0020064010960188452b820281240c48a108920218a080070151808c00985460207680180130084b00c42228124620283101800a054c4028011140088840301c0168200b40800c3001b0418182040a08401183030218184002488030180281400412000418008240020a),
  (0x70d19234570a8c962424283808080808080ff, 0x22a2010152830c021884850515001a1a0c118c840c403002818a001c0045443200e14090908129880c080070506182c31016182068304632103100c00a062022a2140909c81210a0a2a0034341823190800a062022a214092310181880a0c40480c0c10603080c8300640a390033900914184468241341822830c16184045248620180140c5000e006430011510a0484e4018022a202910b100c1880304204a210253101818806080070140920a04840c860064226321006360001a225200e720121149218c8402812440038108129880600503103218108129880c0c4030028188190c1000e02812414090808a880c814189140862106030801b0408141428289a0c118c8400503101151310181880a0c40480320c01902801b0418182040a0840118080700030c00b40860604303080028a002488048440180c00412000418008240020a),
  (0x70d19234570a8d152424283808080808080ff, 0x1c860951202a8811544089c8028e400ce402434086108188804c2022a10c1c42a2410600c4a881400dc401ca2000514804e140231064960b4610804e10c1c42a20446004c04b2129007108188804c28046201150808a8850248192582d184060e2031828a881118013064960b461018388544088c009802c2204b2142a280a0491880c00202a620180221441028285450044288080a9880c0c4050040a08401198e040c700863a00000c3001b02181810c0c101d0400e8040049100a050006180122200083002090008240020a),
  (0x70d19234570c4d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70d19234570c8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70d1924c56498e1a2424283808080808080ff, 0xc1808012440181400412000418008240020a),
  (0x70d1924c564b0d162424283808080808080ff, 0x18301002488030180281400412000418008240020a),
  (0x70d1924c568a8d162424283808080808080ff, 0x183010024880301802814004120010480020c0020a),
  (0x70d1924c568c8d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70d1924c66298e1a2424283808080808080ff, 0x95425022800740807050089420028a0080e0080980404c040317b8007f400397800eb8001500300124401814004120010480020c0020a),
  (0x70d1924c662a8e162424283808080808080ff, 0x1ee001abc0075c000012440180c004120010480020c0020a),
  (0x70d1924c662b0d162424283808080808080ff, 0x44a1022508080b004058040316b9007dc003be001f60200024880301802814004120010480020c0020a),
  (0x70d1924c66494e1a2424283808080808080ff, 0x3ec0031b820cdc0076c000012440181400083002090008240020a),
  (0x70d1924c66498e192424283808080808080ff, 0x1de0008e402570102b90005400c01b0800d80800a280142200083002090008240020a),
  (0x70d1924c664a4e162424283808080808080ff, 0x291040012440180c00083002090008240020a),
  (0x70d1924c664a8e152424283808080808080ff, 0x1de00001b0400d8080061801222004120010480020c0020a),
  (0x70d1924c664b0c962424283808080808080ff, 0x1198208cc1001192140884c40480202c0221823304119804ac8047f0004c8c0474608ee0200c1c0bba000e44107230056600000c3002d020028a002488048440180c00412000418008240020a),
  (0x70d1924c664b0d152424283808080808080ff, 0x8120808ca0c405050228400380080b008860ee0200422a21114002d040028a08120820119b70019f800f7800000c3001b020049100a050006180122200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 23160000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x70d1924c664c4e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70d1924c6688ce1a2424283808080808080ff, 0x1038850228007412001c0020380028a08120820119f40818dc100201a0a821854304a403047288060e04a45022c406011151408a00884c0651100dc0b000e0c00582a181150430a009801d040028a00186004c4548060a4024000c30100d004144020a16f40076e0039b800ed8007281000124401814004120010480020c0020a),
  (0x70d1924c66898d192424283808080808080ff, 0x290445c8050d0a01684089c0c04e041801d14100b09408a00c80c081c1040e11001a1009c2a411172014342805a10227030100e8a019018e041850228100b082070548222065a068500b40144e060201d14381060c0c85008c420161010d0819088800d00018618190a01188402c2021a1010d1019088a04505022108428a90140006181024103211000c300c80ca4050084288409041008ccf400778002b80415c040ae4005200a008099480602a00600d41006a0403d000028a0024880284402814004120010480020c0020a),
  (0x70d1924c668a4d162424283808080808080ff, 0x5220800a050012440180c00083002090008240020a),
  (0x70d1924c668a8c962424283808080808080ff, 0x1198208cc10026181408a0080680018601015290485a203001b81006c0b44044745047a280164032900c119820ee0203d104060e05dd000ac80456600000c3002d020028a0024880301802422004120010480020c0020a),
  (0x70d1924c668a8d152424283808080808080ff, 0x20482022a201a112900c004054800700201a02115002d040028a08120820119dc040cf40077800000c3001b02001860024880244402814004120010480020c0020a),
  (0x70d1924c668c4d0e2424283808080808080ff, 0x40700124402814004120010480020c0020a),
  (0x70d1924c668c8c8e2424283808080808080ff, 0x407000a2802422004120010480020c0020a),
  (0x70d1924c6708ce162424283808080808080ff, 0x8070013140080e006e10118840030c081208409041008c0028a29140b100c124d02d6280010930198c0a0450280267a900060e0454302a003430016148a040cc2252288006c10006180061801311620183100a0005140403801051008285fc001fb000f28100012440180c004120010480020c0020a),
  (0x70d1924c67094d162424283808080808080ff, 0xaad0062a082a3008a46026002c110308088b033700a8460200342a31006460819d80402708188703041c2a184150e00453055182072208040e09001a0044588ad800201c000a29a8402c144262a080a0098c0058b61017b0800231080905c052a80c047060e0410aa22a184021188082998806080070001450100e0228a2114c1140130088b18a840c542002a509c803054380114c1040e08a86115182032304140312011880a86040068300162174436c202f6100046210140a80c438c5410150c20a870151820a8460402313101801038204038200340088b18a84052301291062ab40064608114c1046212151418a840054a12918094883054380114c1040e08a861151820a8460191822011880a86008c4202a11310180800d002121010922aa41004242c402800b4080603801b0400d810018604090551840523012910628015044288c4060620280140a85004ca0151546202a3040e4410aa980456c03100a18a840052a1042a88a8610a46025220c016512a300951820a8c20546200c8c1044288c4060620280140a9880500212101092008484080700180e006c10036040061801682001450409041008cf60200024880301802814004120010480020c0020a),
  (0x70d1924c67098c962424283808080808080ff, 0x5520815003000c3002d020028a0024880301802422004120010480020c0020a),
  (0x70d1924c67098d152424283808080808080ff, 0x204828bc80c5e4062f203553001838145641006e09410a2d42085002a02115002d040028a08120820118204822a04415003000c3001b02001860024880244402814004120010480020c0020a),
  (0x70d1924c670a8b152424283808080808080ff, 0x8a880051400a1c02592008a880051400a1c02592350805a80828445828110948a08084624204a01150840328a0442c40300201c0080a9ce040022a201015000a2812884022a200145350044a00c2c005821025350045848c07030128030b0016084094a08515480a2a11405620d0b38285dc0466e00307024a026448132a405128430c044a402312d2044a45044204a2a10c0d24840051434b0114031012c8401438094422811080287004542022a228030b50044d4014a9410140132d24058c84009442620283e840375201bb100d4cc02a6411088b00202a400383f8002045440202a6203031014000514081c20320c019028006181024101151080190006180640a62030008a89000e08007001015000a28204820804600cc100660403b0000186002488024440280c004120010480020c0020a),
  (0x70d1924c670c4b0e2424283808080808080ff, 0x4070012440280c004120010480020c0020a),
  (0x70d1924c670c8a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a),
  (0x70d1925466294e1a2424283808080808080ff, 0x6700801d020180e0398080124401814004120010480020c0020a),
  (0x70d1925466298e192424283808080808080ff, 0x7d8001e81005400c01b0800d80800a280142200083002090008240020a),
  (0x70d19254662b0c962424283808080808080ff, 0x46480522131012011284089420202c010160100c5f5000073013d020000c3002d020028a009088012440180c00083002090008240020a),
  (0x70d1925466494e192424283808080808080ff, 0x1fa00001b0800d80800a2801422004120010480020c0020a),
  (0x70d19254664b0c952424283808080808080ff, 0x36020028a009088006180122200083002090008240020a),
  (0x70d192546688ce192424283808080808080ff, 0x1004a150e0290091000e00140e0822c043304205821800e140130088a948048081c1040e22001c01008c0140e0121880503801d02fb0009d1410a86114806001b04000c30040700281c004917e800008285ca04001b0800d80800a2801422004120010480020c0020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x70d1925466894d192424283808080808080ff, 0x81612901802288408046001861888a0c44425002a011160a8309188a0114420018602011821982102c10c007020704541442a1820308a0b1018c46026222831130046b000884c1800e2801500247020582102c25203008019000618081c1140130184514804802124010908a8308c460862228311108a0188a00540611452030020708228848007004023043304205821800e040e0843304108a8080460816086501800618021210201a0a8611188a0a6140300160a0098442820222c52012008491480c0a405003582020708228840804608660840b043001c081c1086608211501008c102c10ca03000c3148060064a2032511888914c04210c5101116290090a0054622213c02406003810aa20030c0422a01ca880c944d142068811231050c444260348201309801305880c044260c007021150012380030c200340c8a88220b022144200340801900c94411a48110a2040b046454410c510c007020704645449d410150510a86080c22810c5128015302145c80500658168a20000c30108a8064a2311141800b054302221441003202070454304280260308a29009004248021210c1a2046920c4450064a268a01065019810a26004c150c08207043001cc0851311809400a80c9449142268a102450c0c44426004c08160844160218a2322a20ca030b10180061810cc10816086003810382ae180530822b00185414406114150c1088510f00142c4060048e000c30a00547800660428b3405021982102c10c007020705800b0c085131180988a88645449d410150510a86080c22880070010908100d054308064a208d241888914c0420222c02213043145480481105828015188884f00901800e042a88885100c94411a48110a2040b04c4448a602101116011098218a2a40240882c1400a8c444278048110a20433043001c081c1150510a86083001c102c1040e081928844288064a2040e086003844288044264ae08667202220b0064a2042a8b0290430688072a268a01065019810a278044110a2044160103821800e08628b02144a0054a401403251021545814821834403951345009a2820194063c022044160103821800e08660840b043001c081c1040e230016148028c0851280150885100414c10cc1081608451403001c081c16002c208544c005828026011160184444428222144010532900900030c0611408660840b043001c081c120034280545800b05002a08628843305480282214177010588c045004ca015153082298404a005410c5108d24300160c0098221440816084730020582081c16002c08851148048a4014604289400a9a20a06230153082280544218a2c005830026043304a0054221440281701ac0403a2810cc108160820705800b02214452012290051810a24a2a21508304330444288102c1040e09001a1810a2a61046002c1400a8218a262301500a8980130a0542a61046002c1400a80a05c6230114013280544c0098502a168a2029841023490c005828015044160c4602a015130026140a854c208c0058280150140b803a28c085153082300160a005410c51076c0419605810a2a61046002c1400a8218a262301500a8980130a0542a61046002c1400a80a05c6230114013280544c0098502a168a2029841023490c005828015044160c4602a015130026140a854c208c0058280150140b9810a2c0058280150431451cb00a61044ea010074500cb021dc80910a21001a0c0682a6104500a8a98404234905002a02213300160c0098102c1311809400a85004ca015153082298405800b06004c08660980d054c208a015153080846920a0054044266002c1801302058262301280150a0099402a2a610453080b00160c009810cc100e8a04330420582c005852012290051810a24a2a208660840b04800d0102c1110a20207040ca0c4006860428b00160a005410c51110a21001a021982c08516002c1400a8218a222144200341001a1810a2c005828015043144800d010cc1081608885101038206506032510a82894c2082a10668a10231088c44426004c56210040b04220b010c510d151088510f00c00442620034302145800b05002a08628888510800d010cc1032510a82894c2082a10668a10188884c0098ac42008160844160218a21a2a2110a21e01800884c4006860428b00160a005410c51110a21001a021982064a2150512984105420cd14203111098013158840102c10882c04314434544221443c0300110993b8019d4020048e3021454c208c005828015043144c4602a015130026140a854c208c0058280150140b8c460228026500a8980130a0542d144053082046921800b05002a0882c188c05402a26004c28150a98411800b05002a02817007451810a2a61046002c1400a8218a20ed80832c0b02144a0542a61046002c1400a80414cc085153082300160a005410c5131180a80544c0098502a153082300160a00540502e311808a0099402a26004c28150b451014c20811a486002c1400a8220b062301500a8980130a0542a61046002c1400a80a05cc08516002c1400a8218a28e5805308227500803a280658160428940a854c208c0058280150082983b90160341530822805454c20211a4828015011099800b06004c08160988c04a005428026500a8a984114c202c005830026043304c0682a6104500a8a98404234905002a02213300160c0098102c1311809400a85004ca015153082298405800b06004c0866080745021982102c16002c29009148028c08512515104330420582081c46002c290051810a2502a1280150082981038210cc1040e2040b04103824006860428940a84541446222816203298411580445002a140130885043454410c51110a21e018181482623016002c1400a8800d08c422500a884314548028221411401330214484682c005828015043144800d0064a20d151043144442887806060520988c05800b05002a20034231089402a210c515200a0885045004cc0a412815081a8a14c20810c516002c1400a8442880502e2003401ac21810a2c005828015043144800d0064a20d151043144442887806060520988c05800b05002a20034231089402a210c515200a0885045004cc0851211a0b00160a005410c51200340192881d70106b010d1511e01800d60210c51110a20469203454410c51110a21e018181482623016002c1400a8800d08c422500a8843145480282214114013302980c8038d04603118404314444690ac420500a89001a00414c6004c570c0128a8981490c0a4153082275009810a2423416002c1400a8218a24006803251068a88218a2221443c030302904c4602c0058280151001a118844a015108628a9005044282280263200e341180c461010c51111a42b1081402a240068010531801315c3004a2a2605243029054c2089d40260520940a840d450a610408628b00160a005422144028171001a00d610c08516002c1400a8218a2400680325101ac043454478060035808431444428811a480ee405001a1810a2c005828015043144800d010cc1032510a8289a2840a610446211188884c0098ac42008160844160218a21a2a23c0300110982058222144032510a8289a2840a610446211188884c0098ac42008160844160218a21a2a2110a21e01800414c4006860428b00160a005410c51200340433040c9442a0a268a102984111884462221300262b1080205821105808628868a88f00c004426081608885100c9442a0a268a102984111884462221300262b1080205821105808628868a88442887806001053277002103820091c000c31001a0400c810c51300160110980414c90aa102213002470a0054c085168d4034682118828194060308a000c30108a80222c47240a3860444288081c1562102b1040c4448c005801116000c300884c10c5130016040b04a0054e6801520888885045004c11a48035808082980c22240068028172900900424802121520180a86054c0420091c520a0811098c4448c005830026088510400c8102c10882c0431445880c0442653010888504f00140091c001861400a99a8207800660428b3405021982102c10c007020705800b0a402460428988c04c4544322a24ea080a82885430406114311511e002800618c0a410c1a0843144220b05002a604289888a0c00582a181110a2080190103822a18214013018451480480212401090847300205821800e0422a020705800b0c003860428b44140f210511cc008160860038108a8081c16002c3000e1810a2d10503c84179a080f3101502a10ca03000c30234901105868a20000c305880c11a483002604416020582502a10422a345101a20906004c08e60045140239805002a08160820704228a011a4803580847300228a0102c1040e0ab86014c208ac00608d2430016020582d144068a10345040c46085002a001860b1018f008811cc028015040b043001c081c108a28047300205821800e0422a020705800b0c003860428b44140f21056004c08d24180130220b011ac068a201888a0c009811cc008a28047300a0054102c10c007020704228a011a4803582047300a00541145008160860038103822d4829620304730000618084546001c040b043001c081c16002c302145a20a07908288d24044161a28800030c16203046920c00981105808160940a84108a8d144068824180130239801145008e601400a820582081c108a280469200d60211a486002c040b05a2880d142068a08188c10a00540030c162031e0110012382f006f3c007bc003de0013a282768203f40005880c0091c001861400a8c4442a61013c02429841122844d142048a18040b04220b010c5160428a45089a28405103830026180d054c20811a486001c1400a8205820030c19151060038543022a0a20308a0a8608442882c40653010888504f00140091c001861400a8f000cc08516680a043304205821800e040e0b00161810a262301311510c8a893a8202a0a2150c1018451000e0021210201a0a8611480a01004a00d41006a0403d000028a0024880284402814004120010480020c0020a),
  (0x70d19254668a4c962424283808080808080ff, 0x2070519880041311401310892010382001860201a2001c020094ac840400380201182058242241046212001c010388780480c1c0b410c1864025228131180988c11800705220a038888104c45004c001860201a02070559080c0038280151089201038280070080253410c1864026002c140130100d186042522813118081c445800705002a006c10630282058242241046212001c010388780480c1c0b410c1864026002c140130100d1860425228131180b000e0a4414071110c1c101c4842058242241046212001c010388780480c1c0b410c1864026002c140130100d1860425228131180b000e0a44140711102098806e083001c081c1466200104c45004c42248040e08006180806880070080252b2101000e00804640038233101800706002c020988a0098208b0422480201a2001c0200940018608160ab210084490102c1400380201183001c081c1466200a0098208b042248040e0800618080688007008025233100c005828026040e090890411884800700201a30c084c4602c00382910501c44401b04081c1046212001c0800d00403400dc22b210084490081c14003802011820584a4060040e0820708118848007020034233101800706002c1401304116084490102c1046212001c00030c040342103082310801b0480070200340100d00030cc710161900b0c084a4502c00382910500c0c5590804224808160a001c01008c1800e038908068380e60201b81466080b201809860a403000dc0a330405900c28026006c08130c148060001860201a0088a004442ac80456600000c3002d020028a002488048440180c00412000418008240020a),
  (0x70d19254668a4d152424283808080808080ff, 0x1884900321c01b880c1a4023145a2044d142008328821150069440905c49940ab1040c0098102c10c00728214402c2204426520280a0098a4414c02512112404012811982d141000dc09800b0103821800e08a281400a820582422482112082417158804ac44056208060e20118a2d144001a51005844108a8183480c185180130205821800e211241400a9b2421db200e4d08682145480a0280266012882011804258044262801504514022884016812e803398481844a006b0821124188491ba800fd0006e801292044f000cc025152030023304103821800e08160880191a6410d328052012188c21a08a0500622112081a431008c41004a00c87006e2022d800168200b0881109949022ac42004660a901405004c081c10c007040b05a08c00190e68a200207043001c102c1081641801315884042248520280a00999a820dd40068a10345041a2804936803109201ac0526d000690c60128805a0802c22183480882c00d289588806004c081608600385004c42248520302901400884c080466990434ca0148048022210111400888409248022210201a000c3001b020049100a050006180122200083002090008240020a),
  (0x70d19254668a8c952424283808080808080ff, 0x36020028a009088006180122200083002090008240020a),
  (0x70d19254668c4c8e2424283808080808080ff, 0x407000a280242200083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26925000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x70d1926436298e1a2424283808080808080ff, 0x954200e8100e0a011284005140101c01013008098080628ec80e760077a0039f001f38007882000124401814004120010480020c0020a),
  (0x70d19264362b0d162424283808080808080ff, 0x44a1022508080b00405804031390201c8080e401072004002488050280180c00412000418008240020a),
  (0x70d1926436494e1a2424283808080808080ff, 0x502e46240b84090e42081034101116003a040301c013110098c0120a80414c0212438022000618020384c88a266413840c1e204080070022183b8083088a0084512003439c0820a05cf102001053211141dc0418007002415211140e00c00101c400381001a00424202124042288084840886004422007408060380262200186080263e81034b8200028a70818313040e42803230400c07004c4402628020a638006000618442882214103954168a21e62001808e598883840a0e4410a20310105323120540068013140080e1c0110442880502e70818006038026228c4815001a008298206880101c380220885100a05ce103000ec1006e040301c18d42081a0806e2003f0004aa86241400760801d020180e00988948c04206828c481708182800d00445808146380220885100203800186024150205180030c0482a0074080705002038e1030380220885100424202124788102001c008860ee020c222802114400514700480802602030810182e7020f38105c8820e0050ee020fd0207e8103f408172300191821c88200905470028022112001c1e20108445004228800a281018270048380060a8605fc001fb000f88200012440181400412000418008240020a),
  (0x70d1926436498e192424283808080808080ff, 0xa8680402c2021a4380301001a1ce040f7000150c20a8604e00900018608026020305e208001b0800d80800a280142200083002090008240020a),
  (0x70d19264364b0c962424283808080808080ff, 0xa4c1019182000c3002d0272040390101c8020e40080028a002488048440180c00412000418008240020a),
  (0x70d19264364c4e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70d192643688ce1a2424283808080808080ff, 0x7a8000012440181400083002090008240020a),
  (0x70d1926436898d192424283808080808080ff, 0x80c1010d2290091480600030c0201a008098800d00018604060840131ae8002a18153210020304e0090df000edc007dc001e8080f402000d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70d19264368a4d162424283808080808080ff, 0x8046240038201189000e0a0c42251408c8c10a4418422416cc20466d0004154a402452601011685e80204a0a17a0040c8c11008c4420613800608058541884045a15201220118949804a0c42022d0a93008e44807000c21120a2118548048034a1390a00c8c1004154800704ce01440d042068889c8283188811684041541034152012040d11008c404c2200b4080603801b0400d8152012005a040061880462026110082a802d020180e400380801902068200d82006c0800c31480480222801110b6c803f60010845100145305141800b04a281291060c8c1002d020180e006c0808885480480168200b40800c31f4081a4c103802428310820682045a150611293008945025220c1918236c10202d020180e006c0800c3148048a0c42081a081168541844a402440231293009e80204a281291060c8c11b60810168100c070036054804801681001862212892b82080070026d0300161e80204a28129180948830646087004821124040d05008c404c3002611005a040301c00d810018629009004450022210014536c803f600108451000c304013020098080c204060b7c003e8080f40200024880301802814004120010480020c0020a),
  (0x70d19264368a8c962424283808080808080ff, 0x80c125141300161179010202a024d236c80348048022a2010152001c0108a270048000c3020304200989bc00ddc0067e003ed000f40407a010000c3002d020028a002488048440180c00412000418008240020a),
  (0x70d19264368a8d152424283808080808080ff, 0x4023110098406844800700115429009148028db200ef80075c020945104a2813802202114400514080c104060840131ee000f40407a010000c3001b020049100a050006180122200083002090008240020a),
  (0x70d19264368c4d0e2424283808080808080ff, 0x40700124402814004120010480020c0020a),
  (0x70d19264368c8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70d19264562a8d162424283808080808080ff, 0x3b40060c2001b020180e00b41005a043060218304002488050280180c00412000418008240020a),
  (0x70d192645648ce1a2424283808080808080ff, 0x32410012440181400412000418008240020a),
  (0x70d1926456498d192424283808080808080ff, 0x2001c004344001860048e011088804c28007008a232980c0e00502a1840281c020318012380018602218012a8581442a64105001a1e8809810629003c512031e09004408ca00346cd0076e00381442c5402628052804c54c820a00343d0410024705420c2a18128194020318502427002808a2330288540262f003015060940ca060058182c25001a0203185024222046532081e0900804c20091c40038156822095420503802218008098e0088c0a21540888006180404c182c2025508140e05024240261380142a93018b410aa44160520a891114c84022046380222991014c820782400048e2111403061008141200341001a14c8808445053210299040f04800814108026019018306021830400d41006a0403d000028a002488028440281400412000418008240020a),
  (0x70d19264564a4d162424283808080808080ff, 0x502a1409201108804450022211003230da002308cc540262a08023145088a008cc103a4101da00e00881004c040a21e8100742083a3003d080060c2001b020180e00b41005a0430602183040024880301802814004120010480020c0020a),
  (0x70d19264564a8c962424283808080808080ff, 0xb40860c04306080028a002488030180242200412000418008240020a),
  (0x70d19264564a8d152424283808080808080ff, 0xe80400186002488024440281400412000418008240020a),
  (0x70d19264564c4d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70d192645708cd162424283808080808080ff, 0x1000e00814138022000619400682a1817a0040a049008462c500a456108150c011982c402840038020505500a2a0c30620140a0485000e0422c8150c09c01201198278240040a084013008070f404062018008285e80400761003b40060c2001b020180e00b41005a043060218304002488030180281400412000418008240020a),
  (0x70d192646628ce1a2424283808080808080ff, 0x32408012440181400083002090008240020a),
  (0x70d1926466298d192424283808080808080ff, 0x86880061800186040e09280a9890227a02002951210145400a8084540402304013004344001865422831088410384052a2100b09c0180108a84a02a00e8a312045080a2aa4043d0041c0504206821800e040e0802470800d004a21022508080980404c040317d8001e8100f40082a00600d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70d19264662a4d162424283808080808080ff, 0x212c010550088a020690081c1211241001a0118a070044380123188055180419c10000c30660505004c323011908601128804258020aa0111401128420682323011401321014404154044a238030023141000e000186046211001a02068220064190860084b004450040310cc0301da000c42201682001860036040301c07281002488050280180c00412000418008240020a),
  (0x70d19264662a8c962424283808080808080ff, 0x11510100c4080620202a000c331d2018a402c50115d4023ea000f40807a00403940800c3002d020028a009088012440180c00083002090008240020a),
  (0x70d19264662a8d152424283808080808080ff, 0x225080d088040540202a02018bec000f40800748203b40000c3001b020049100a050006180122200083002090008240020a),
  (0x70d192646648ce192424283808080808080ff, 0x3241000a280142200083002090008240020a),
  (0x70d1926466494d192424283808080808080ff, 0x28054581442c540200e8a1488840a054081c2084a8948c049a01c2e580200340425445880cac40402550807450a46025220c028151c0181000e040068011161001a044282f0050001862029849005c0091c400382ca0456520219b08162032b1010a461040261110308140a8e00c00030c20034040d040cb02c5022628182800d00a5442802601116000c302068222141200340140a80424802121200342b1101fc0012a184562080c8c043001c2a18136805012a8432b8019b04510a830288403708081c2084a88a87014006880070140130b10195880452301010908140a8e00507000c110a0842544a46025220c110a08b10195880804aa100e8a0140a8e00c080070010908088b1e00a0ac41019182211140206821800e040e0a029849005c0091c400382ca0456520219b08150c2148c206460240261110308140a8e00c0103410c0070a8605588202c406562022b11003001c10341040e09c8900e44100091c081a09c00a15888084442422280140a8804c27000c391201c88200123810341380141c00315888084442422280140a80424802121001861c0120a4608a0034011161c00900061870044390808425442068284450110a0ab10118a014402615002a2b82806522219b0815051019608a46100091c110308140a9088a070060001861001a0212a2800707f000611140e00c080070001861001a0400c810951390209c84049005cc5022140130140a80424802121780280a861158820323010c0070a86040445870024001861c0110e001872101780280a841864602221417c8200640700030c10951081a086003810382ac40462805100985400a8ae0a019488866c21e00a02a0a215050819608646023210c291840194500cb04ac022391801c88205880c04aa110032100984e0018220610ca030650500123870060000c3000c301ab0580a61032c10b10195880852308191809c0110440c27000c2013083560a0ca2806582560110b1018a460240261380060881843621904aa156202314028804c2a0054570500ca445e00a006582291840c843064602220611401306ce03014c206582162032b1010a46103230138022088184e00184026106ac14194500cb04ac02216203148c04804c27000c1103086c43209542ac40462805100985400a8ae0a019488bc01400cb0452308190860c8c04440c22802602550948c04804c270044100320754123ab0119b080ca0a002470e00c000186001860425443001c081c140038008485000e000186010908140a9088a0700480402302070854302183820328a2b10405880cac4040281c2b1100a46101800e110309c0030804c20091c38030000c30800d0081c2400382001c0800d008046000c30110c0042420442200d41006a0403d000028a0024880284402814004120010480020c0020a),
  (0x70d19264664a4c962424283808080808080ff, 0x88600442201114008884e44107230056600000c3002d020028a002488048440180c00412000418008240020a),
  (0x70d19264664a4d152424283808080808080ff, 0xc541062a08148c20a42500212c00b41005a0404450c541062a08148c20a42500212c00b41005a04044500442202218000c3001b020049100a050006180122200083002090008240020a),
  (0x70d19264664a8c952424283808080808080ff, 0x36020028a009088006180122200083002090008240020a),
  (0x70d19264664c4c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70d192646688cd192424283808080808080ff, 0x1001a05438002431140132900900445410341001860100d1000e02a0c2080260a8700044541034140038020118080682a08601051060038543022a182010512900c19e801df000e7c007f4001e8080f402000d41006a0403d000049100a05000a280142200083002090008240020a),
  (0x70d192646708cc962424283808080808080ff, 0x105100828408070f40407a010000c3002d020028a009088012440180c00083002090008240020a),
  (0x70d192646708cd152424283808080808080ff, 0x4038040e1040d05000e02006402496006e2011982081c1150c11c0c205004c7000c5001a2093040e5108245101093040d043001c2a182381840a0098e0018a003441260a091440331408cc10422a0084981038282451250c50a8608e061028026380062820c40424c0198a150c11c0c040846228026380062820c40331410a510c1c4008498206821800e04660805845f2080074820281502011988050800700201c209305e80087000c21160a820c504982c40280201c0a84845430260321381842800d0f008408cc1021188600380424c8007041260bd0010845820212602a110090c4206907004841260a800d0e0018422c10109320930454302c402815090a800d0e0018422c104660808498103821800e081a0be41005430470308140131c0120e0018a003441260a091440424c0502a62014015088080700748240038020708200980028a620180a86080371008cc1381840a0098e00907000c5001a2093040e51082451010932001c020682824c15001a1c0120200980492c08d6081d208037020212600b408140a82068280070040233100c1880500028a0201c00828804142f40407a010000c3001b020049100a050006180122200083002090008240020a),
  (0x70d1928c364b0e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70d1928c368a8e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70d1928c368b0d0e2424283808080808080ff, 0x40700124402814004120010480020c0020a),
  (0x70d1928c564a8e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70d1928c564b0d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70d1928c568a8d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70d1928c57098d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70d1928c570a8b0e2424283808080808080ff, 0x4070012440280c00083002090008240020a),
  (0x70d1928c662a8e0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70d1928c662b0d0e2424283808080808080ff, 0x4070012440281400083002090008240020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25380000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x70d1928c664a4e0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70d1928c664b0c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70d1928c668a4d0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70d1928c668a8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70d1928c6708ce0e2424283808080808080ff, 0x101c00083002090008240020a),
  (0x70d1928c67094d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70d1928c67098c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70d1928c670a4b0e2424283808080808080ff, 0x4070012440280c00083002090008240020a),
  (0x70d1928c670a8a8e2424283808080808080ff, 0x4070006180222200083002090008240020a),
  (0x70d1928cc648ce0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70d1928cc6494d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70d1928cc6498c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70d1928cc688cd0e2424283808080808080ff, 0x4070012440281400083002090008240020a),
  (0x70d19294368a4e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70d19294368b0c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70d19294564a4e0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70d19294564b0c8e2424283808080808080ff, 0x407000a2802422002090020900020c0020a),
  (0x70d19294568a4d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70d19294568a8c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70d192945708ce0e2424283808080808080ff, 0x101c004120010480020c0020a),
  (0x70d1929457094d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x70d1929457098c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70d19294570a4b0e2424283808080808080ff, 0x4070012440280c002090020900020c0020a),
  (0x70d19294570a8a8e2424283808080808080ff, 0x4070006180222200412000418008240020a),
  (0x70d19294668a4c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70d1929467094c8e2424283808080808080ff, 0x407000a280242200412000418008240020a),
  (0x70d19294670a4a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a),
  (0x70d19294c688cc8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70d192a4368a4d0e2424283808080808080ff, 0x40700124402814002090020900020c0020a),
  (0x70d192a4368a8c8e2424283808080808080ff, 0x407000a2802422004120010480020c0020a),
  (0x70d192a43708ce0e2424283808080808080ff, 0x101c00412000418008240020a),
  (0x70d192a437094d0e2424283808080808080ff, 0x4070012440281400412000418008240020a),
  (0x70d192a437098c8e2424283808080808080ff, 0x407000a280242200083002090008240020a),
  (0x70d192a4370a4b0e2424283808080808080ff, 0x4070012440280c002090020900020c0020a),
  (0x70d192a4370a8a8e2424283808080808080ff, 0x40700061802222004120010480020c0020a)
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
    if !(!(pA.elem 97) && !(pA.elem 98)) then true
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
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (!(pA.elem 97) && !(pA.elem 98)) = true)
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
    (hfilt : (!((filterPool poolA A).elem 97) && !((filterPool poolA A).elem 98)) = true)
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA3 hbr
  have hkA : checkK A.card = true := by rw [hbr.1]; exact checkK_3
  have h97 : ofMask 97 = ({0,5,6} : Finset (Fin 7)) := by decide +kernel
  have h98 : ofMask 98 = ({1,5,6} : Finset (Fin 7)) := by decide +kernel
  have hf0 : (filterPool poolA A).elem 97 = false := Bool.eq_false_iff.mpr fun h => hbr.2.1 (h97 ▸ (elem_filterPool_A 97 (by decide)).mp h)
  have hf1 : (filterPool poolA A).elem 98 = false := Bool.eq_false_iff.mpr fun h => hbr.2.2 (h98 ▸ (elem_filterPool_A 98 (by decide)).mp h)
  have hfilt : (!((filterPool poolA A).elem 97) && !((filterPool poolA A).elem 98)) = true := by rw [hf0, hf1]; rfl
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hkA hfilt rfl

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H4 :=
  R38Unit21Proof.solve_all
