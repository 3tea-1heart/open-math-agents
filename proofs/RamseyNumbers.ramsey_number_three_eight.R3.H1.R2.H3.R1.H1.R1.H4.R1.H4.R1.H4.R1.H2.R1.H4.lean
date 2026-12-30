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

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2a4e0ef5e4dea55134f867c23a80ccf0a06633a3/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.lean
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

-- 配置を表す63ビットと置換番号の4ビットを1項目に詰める。
-- 各葉の高々32項目を二分探索し、代表の照合と矛盾木の検査はLeanで行う。
private inductive PermTree where
  | leaf (data size : Nat)
  | branch (key : Nat) (left right : PermTree)

private def findInLeaf (key data : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let entry := (data >>> (67 * mid)) &&& 0x7ffffffffffffffff
      let pivot := entry >>> 4
      if key == pivot then entry &&& 15
      else if key < pivot then findInLeaf key data fuel lo mid
      else findInLeaf key data fuel (mid + 1) hi
    else 0

private def PermTree.find (key : Nat) : PermTree → Nat
  | .leaf data size => findInLeaf key data 6 0 size
  | .branch pivot left right =>
    if key < pivot then left.find key else right.find key

private def permHints : PermTree :=
  .branch 0x549519a315238ce2
    (.branch 0x4ca519c3152383f0
      (.branch 0x4c8d25c266258ce2
        (.branch 0x4a8d456324a38cf0
          (.branch 0x4a8b0da325470ce4
            (.branch 0x46a30dc2c4c70ce2
              (.branch 0x46930dc3458683f0
                (.branch 0x46930d6324c70cf0
                  (.leaf 0x8d161b868c8719d071a2c370d161a3388234586e1a2a386712468b0dc345468ce488d161b868a8b19d0f1a2c370d150e33c2e34586e1a26346743c68b0dc325470ce488d161b86498e19d071a2c370b191c3388234586e1632346726468b0dc2c6458ce838d161b858c8719e1f1a2c370b151633c2e34586e1626346787c68b0dc2a4c70cf0b8d161b464a8e19d071a2c368b191a33a1e34586d162a346787c68b0d6325470cf0b 20)
                  (.leaf 0x46930dc345858ce208d261b868a8e07e171a4c370d15163392234986e1a2638671046930dc344c68ce488d261b86898b19d051a4c370d130e33c2a34986e192638672446930dc2c64703f0f8d261b858c8b19c911a4c370b131633c2a34986d192a38672446930da324c70ce828d261b458c8e19c411a4c368b191a3392234986d16322c6743c6930da2c6438cf0f8d261b458a8b19e1f1a4c368b131a33c2a34986d152638678546930d6324c70cf0a 21))
                (.branch 0x469315c325458ce4
                  (.leaf 0x8d262b86498e19c411a4c570c931a339223498ae19262c6743469315c324c38cf0e8d262b858c8d07e1f1a4c570b1916338823498ae15262c6787469315a325470ce208d262b464a8d19c911a4c568c951633a0e3498ad192a1c6785c69315a324c68ce868d262b458c8d19c411a4c568a931a33c3a3498ac95263867874693156325458cf0b8d262ac6498d19e1d1a4c370d191c0fa0e34986e1a321c672446930dc3458683f0f 20)
                  (.leaf 0x46a30dc2c4c68ce4c8d461b85898b19d051a8c370b130e33c2a35186e152638672646a30da2c6438ce878d461b458a8e19c491a8c368b151a3393235186d162a2c6743c6a30da2c5438cf0f8d461b45898d19d051a8c368a931c33a0a35186b192a38672646a30d6324c70ce828d461ac5498e19e151a4c570d191a0fa1e3498ae1a321c6710469315c3454683f0b8d262b868a8b19c411a4c570d131a338823498ae192a381f85c69315c325458ce48 21)))
              (.branch 0x46a32592a4c70ce4
                (.branch 0x46a315c2a4c38cf0
                  (.leaf 0x8d462b464a8719d071a8c568b151a338923518ad152634674346a31592a4c70ce868d462ac64a8e19c491a8c558c951a339323518ab192a2c6741c6a3156325438cf0b8d462ac6498d19d0d1a8c558a931a33c3a35186e1a2c341f43c6a30dc345838ce248d461b868a8e07d0f1a8c370d150e3393235186e1a261c674146a30dc2c64703e838d461b858c8719c991a8c370b151c0fc2e35186e162a2c672646a30dc2c4c70ce24 20)
                  (.leaf 0x46a32563254703f0b8d464ac64a8b19c911a8c958c931c3388235192b192634672646a3256324c58ce828d464ac6498719e1d1a8c958a931633c2a3518ae1a2a341f43c6a315c345438ce248d462b864a8e07d071a8c570c950e339323518ae19261c674346a315c2c64683e838d462b858c8719c491a8c570b151a0fc3e3518ae162a2c671246a315c2c4c68ce248d462b85498e19c491a8c570a931a339323518ae15262c674346a315c2a4c38cf0e 21))
                (.branch 0x46a325c2c64703e2
                  (.leaf 0x46a325c2c64683e4c8d464b858c8b07d071a8c970b190e0fc3e35192e162a2c1f85c6a325c2c4c683f0e8d464b85898b19c411a8c970a931c0fc2a35192e15262c672446a325a3254703e838d464b464a8719c991a8c968c930e33a0a35192d1632341f43c6a325a2c6438ce248d464b458a8d07e1f1a8c968b15163388235192d162634671046a325a2a4c70ce248d464b45498d19c911a8c968a931633a1a35192d15261c678546a32592a4c70ce48 21)
                  (.leaf 0x4a8b0da324c70ce8295161b458c8e19c412a2c368b191a3392254586d16322c67414a8b0da2c6438cf0a95161b458a8b19e152a2c368b131a33c2a54586d15263867854a8b0d6324c70cf0a8d464b868c8707d071a8c970d161a0f88235192e1a2a381f1246a325c3454683e488d464b868a8b07d0f1a8c970d150e0fc2e35192e1a26341f4346a325c344c38ce248d464b864a8e07c911a8c970c931c0fa0a35192e19261c672646a325c2c64703e20 21))))
            (.branch 0x4a8d15c266268ce4
              (.branch 0x4a8d0dc344a70ce2
                (.branch 0x4a8d0da2a4a70cf0
                  (.leaf 0x951a1b44cc4e19d052a343689949c33c3e54686b19313867244a8d0d6324a70cf0f951a1ac4cc4e19e1f2a2c370d191c0fa0a54586e1a321c67244a8b0dc3458683f0f95161b868b0b19c412a2c370d151c0fc2a54586e1a2a2c67244a8b0dc344c70ce2095161b86898d19c912a2c370d131633a0a54586e1a261c67854a8b0dc324c70ce4895161b858c8e07e152a2c370b19163392254586e16262c67854a8b0da325470ce48 20)
                  (.leaf 0x4a8d0dc344a68ce48951a1b86894b19d0f2a34370d128e33c3e54686e1a233867244a8d0dc324a70ce48951a1b858c4e07e1f2a34370b18963392254686e16252c6787ca8d0dc266270ce48951a1b84c94e19e1f2a34368c949c3392254686d1925386743ca8d0da2c6270ce20951a1b458c4d19c912a34368b189633a1e54686d16311c6787ca8d0da2c5258cf0f951a1b45894d19e1f2a34368b119c33c3e54686d15313867244a8d0da2a4a70cf0b 21))
                (.branch 0x4a8d15a2a4670cf0
                  (.leaf 0x4a8d15a266268ce87951a2b44ca4d19e1f2a34564a989c339225468ac9525386785ca8d159266270ce83951a2b24ca4e19e172a34558c989c338825468ab19313467244a8d156326258ce83951a2ac64c4719e1f2a34558c949633c3e5468ab1925346787ca8d156324670cf0f951a2ac54c4b19e172a345589989a33c3e5468aa9331386785ca8d0dc3462703e87951a1b868c4719c912a34370d149c0fc3e54686e1a292c67244a8d0dc344a70ce20 21)
                  (.leaf 0x4a8d15c266258ce83951a2b84cc4719e172a345709949633c2e5468ae1325346787ca8d15c264670cf0b951a2b464c4719d072a34568c949c338825468ad19293467244a8d15a325258ce83951a2b464a4719e172a34568c929a33a1e5468ad1923386741ca8d15a2c6268ce20951a2b4588cd19e1f2a34568a989c338825468ad15313467244a8d15a2a6258ce87951a2b454c4719e172a34568a949633c2e5468ad1525346785ca8d15a2a4670cf0b 21)))
              (.branch 0x4a8d25a2a62703f0
                (.branch 0x4a8d15c344670ce2
                  (.leaf 0x951a2b8688cd19c912a34570d119633a1e5468ae1a231c6787ca8d15c3262703e83951a2b864c4719c912a34570c949c0fc2e5468ae19292c67244a8d15c324a70ce20951a2b86494d19c912a34570c929633a0e5468ae19251c6785ca8d15c324670ce48951a2b858c4d07e1f2a34570b1896338825468ae16232c6787ca8d15c2a62703f0b951a2b854c4b19c912a34570a929633c2e5468ae13313867104a8d15c266268ce48 20)
                  (.leaf 0x4a8d25a2a6258ce48951a4b45494b19e172a349689989c3388254692d1331346726ca8d25a266258ce82951a4b44cc4719e1f2a349689949633c3e54692d1325346787ca8d25a264670cf0a951a4b24cc4e19c912a349649929c33c2a54692b1931381f87ca8d256326258ce48951a4ac6494b19e1f2a349589989633c3e5468ae1a31341f43ca8d15c346238ce20951a2b868a4d07e1f2a34570d1496338825468ae1a253467104a8d15c344670ce20 21))
                (.branch 0x4a8d25c3446703f0
                  (.leaf 0x4a8d25c344658ce48951a4b864c4e07c912a34970c929c0fc2e54692e19252c67244a8d25c2c62583f0f951a4b84cc4e07e172a34970998963392254692e13252c6787ca8d25a3262703e83951a4b464c4719c912a34968c949c0fc2e54692d19292c67244a8d25a324a70ce20951a4b46494d19c912a34968c929633a1e54692d19251c6787ca8d25a324670ce48951a4b458c4d07e1f2a34968b18963388254692d16232c6787ca8d25a2a62703f0b 21)
                  (.leaf 0x4a8d456324670ce48951a8ac54c4e07e172a35158a989633922546a2b15252c6787ca8d456266270ce20951a8ac4cc4d19c932a351589989633a0a546a2b13311c67854a8d456265258cf0a951a8ac4c94d19e152a351589919c33c2a546a2a93313867244a8d455264a70cf0a951a4b868c4e07c412a34970d189a0f92254692e1a312c1f43ca8d25c3462383f0f951a4b868a4b07e1f2a34970d129a0fc3e54692e1a252c67104a8d25c3446703f0f 21)))))
          (.branch 0x4aa325a2c4c683f0
            (.branch 0x4a9315a2c6458ce2
              (.branch 0x4a8d45c264a58ce8
                (.branch 0x4a8d45a2a4a58ce8
                  (.leaf 0x951a8b45494719e172a35168a919c33922546a2d13311c67414a8d45a265270ce20951a8b44ca4d19c9b2a351689949633a0a546a2d13291c6787ca8d45a264a68ce82951a8b44c8ce19d052a35164a929c33922546a2c93293867244a8d459264a70ce82951a8ac64c4e07d072a35158c988e33922546a2b1929381f87ca8d456325258ce48951a8ac6494e19c412a35158c929a33922546a2b19252c6741ca8d456324a38cf0f 20)
                  (.leaf 0x4a8d45c264a38cf0f951a8b84c8ce19c912a35168c949c0fa0e546a2d19291c67244a8d45a324a38ce87951a8b458c4d07d0f2a35168b188e33882546a2d1629341f87ca8d45a2c5258ce20951a8b45894d19c412a35168b119c33882546a2d16233467244a8d45a2c4658ce87951a8b4588c719e1f2a35168a989c0fa1e546a2d15311c67244a8d45a2a52703f0b951a8b454a4b19c912a35168a929c33882546a2d15253467244a8d45a2a4a58ce87 21))
                (.branch 0x4a8d45c324a703e8
                  (.leaf 0x951a8b86494719c912a35170b189c0f882546a2e1631341f244a8d45c2c62583e87951a8b858c4707e1f2a35170b14960fc3e546a2e1625341f87ca8d45c2c4a58ce20951a8b8588ce07e1f2a35170b119633922546a2e1531381f244a8d45c2a4a703f0b951a8b85494b19c912a351709989c0fa0e546a2e13311c67244a8d45c2652703f0b951a8b84ca4b19c912a351709929c33882546a2e13253467244a8d45c264a58ce87 20)
                  (.leaf 0x4a9315a2a4c58cf0a95262ac6498b19e152a4c370d191c0f92254986e1a2c2c1f854a930dc344c703f0a95261b86898b19c912a4c368c931c3392254986d1632381f854a930da2c6458ce4895261b45898b19e152a35170d188e0fa1e546a2e1a29381f104a8d45c3452683e48951a8b868a4b07d0f2a35170d148e0fc3e546a2e1a25341f43ca8d45c344a38ce20951a8b8688ce07d0f2a35170d118e33922546a2e1929381f244a8d45c324a703e83 21)))
              (.branch 0x4aa3156324c68ce4
                (.branch 0x4aa30da2c4c38cf0
                  (.leaf 0x95461b45498e19c912a8c358c931c339225498ae1a32381f104a9315c3464683e4895262b868c8b07d052a4c570d190e0fc2a5498ae1a2a2c1f854a9315c344c683f0a95262b86898b19c412a4c570c931c0fc2a5498ae19262c67244a9315c2c64583f0a95262b464a8e07e152a4c568c9516339225498ad19263867104a9315a324c68ce4895262b46498b19d052a4c568c930e33c2a5498ad1632341f854a9315a2c6458ce20 20)
                  (.leaf 0x4aa3156324c58ce8295462ac6498719e152a8c558a931633c2a55186e1a2c381f104aa30dc3458683e4895461b868b0b07d052a8c370d160e0fc2a55186e1a2a381f244aa30dc344c703e8295461b86898719c912a8c370b191c0f92255186e1626381f854aa30dc2c4c58ce4895461b458c8e07d052a8c368b190e3392255186d162a381f854aa30da2c5458ce4895461b45898e19c412a8c368b131a3392255186d16262c67414aa30da2c4c38cf0a 21))
                (.branch 0x4aa315c2c54583f0
                  (.leaf 0x4aa315c2c4c683f0a95462b85898b19c412a8c570a931c0fc2a5518ae15262c67244aa315a3254703e8295462b464a8719c912a8c568c930e33a0a5518ad1632341f414aa315a2c6438ce2095462b458a8d07e152a8c568b1516338825518ad16263467104aa315a2a4c70ce2095462b45498d19c912a8c568a931633a0a5518ad15261c67854aa31592a4c70ce4895462ac64a8e07e152a8c558c9516339225518ab19263867104aa3156324c68ce48 21)
                  (.leaf 0x4aa325a2c4c58ce2095464b45498e07e152a8c968a93163392255192b1926381f854aa3256324c58ce4895462b868c8707d052a8c570d161a0f8825518ae1a2a381f104aa315c3454683e4895462b868a8b07d052a8c570d150e0fc2a5518ae1a26341f414aa315c344c38ce2095462b864a8e07c912a8c570c931c0fa0a5518ae19261c67244aa315c2c64703e2095462b858c8d07c912a8c570b19160fa0a5518ae16321c1f854aa315c2c54583f0a 21))))
            (.branch 0x4c8d0dc2a6258ce4
              (.branch 0x4c8b0dc346438ce2
                (.branch 0x4c8b0d6325458cf0
                  (.leaf 0x99161ac6498d19e1d2a8c970d190e0f92255192e1a2c2c1f104aa325c3454583e4895464b86898e07c412a8c970d131a0f92255192e1a262c1f414aa325c344c383f0a95464b86498e07c912a8c970b19160f92255192e16262c1f854aa325a3254703e4895464b46498e07d052a8c968c930e3393655192d1632381f104aa325a2c64683e4895464b458c8b07d052a8c968b190e0fc2a55192d162a2c1f854aa325a2c4c683f0a 20)
                  (.leaf 0x4c8b0dc3454683f0e99161b868a8b19c41322c370d131a3388264586e192a381f85cc8b0dc325458ce4899161b86498e19c41322c370c931a3392264586e19262c67434c8b0dc324c38cf0e99161b858c8d07e1d322c370b19163388264586e15262c67874c8b0da325470ce2099161b464a8d19c91322c368c951633a1a64586d192a1c67874c8b0da324c68ce8699161b458c8d19c41322c368a931a33c3a64586c95263867874c8b0d6325458cf0e 21))
                (.branch 0x4c8d0da2a6238cf0
                  (.leaf 0x4c8d0da2a5258cf0b991a1b45494d19e173234368a919c33c2e64686d1331346743cc8d0da265268cf0f991a1b254c4e19c913234364a929c33c2e64686c9331386741cc8d0d9265270cf0b991a1ac64c4e19c413234358c989a3392264686b19312c6741cc8d0d6326238cf0f991a1ac64a4b19e1f3234358c929a33c3e64686b1923386787cc8d0d62a6258cf0f991a1ac4cc4d19e1f32343549989c33c2e64586e1a32341f434c8b0dc346438ce20 21)
                  (.leaf 0x4c8d0dc2a4a58cf0b991a1b84cc4e19c4132343709989a3392264686e13312c6743cc8d0dc266238cf0f991a1b84ca4b19e1f32343709929a33c3e64686e1323386785cc8d0da326238ce87991a1b464a4e19c413234368c949a3392264686d19292c6743cc8d0da325238cf0f991a1b46494d19d0f3234368c919c33a0e64686d16313467104c8d0da2c4668cf0f991a1b454c4e19c413234368a989a3392264686d15312c6743cc8d0da2a6238cf0b 21)))
              (.branch 0x4c8d15c2a4658cf0
                (.branch 0x4c8d0dc3452683f0
                  (.leaf 0x991a1b868a4b19c413234370d129a3388264686e1a233867104c8d0dc344668ce48991a1b8688cb19d0f3234370d118e33c3e64686e1931381f41cc8d0dc326238ce48991a1b864a4e07e173234370c94963392264686e19253867104c8d0dc324a68ce48991a1b86494b19d073234370c928e33c2e64686e19233867244c8d0dc2c62683f0f991a1b858c4b19c413234370b119633c3e64686e1531381f85cc8d0dc2a6258ce48 20)
                  (.leaf 0x4c8d15c266268ce20991a2b84c8cd19e173234568c949a338826468ad1923346741cc8d15a2a6268ce20991a2b4548cd19e173234564a989c338826468ac95313467244c8d1592a6258ce83991a2b254c4719e173234564a949633c2e6468ac9525346785cc8d1592a4670cf0b991a2b24cc4d19d0d32345649949a33c2e6468ab19313467104c8d156324668cf0f991a2aa4cc4d19e173234370d189a0fa1e64686e1a311c67104c8d0dc3452683f0f 21))
                (.branch 0x4c8d259266258ce8
                  (.leaf 0x4c8d259266238cf0b991a4b24ca4b19e1732349649929a33c3a64692c9323386785cc8d2563262683f0f991a4ac64c4b19c413234958c919633c3e64692a93312c6785cc8d15c344668ce20991a2b864c4d07d073234570c988e338826468ae1929341f85cc8d15c325258ce20991a2b86494d19c413234570c919c338826468ae19233467244c8d15c324658ce83991a2b8648c719e173234570a989a0fc2e6468ae15312c67104c8d15c2a4658cf0b 21)
                  (.leaf 0x4c8d25c264658cf0b991a4b464c4d07d0f3234968c988e3388264692d1929341f87cc8d25a325258ce20991a4b46494d19c413234968c919c3388264692d19233467244c8d25a324658ce83991a4b4648c719e173234968a989a0fc2e64692d15312c67104c8d25a2a4658cf0b991a4b44cc4d19c4132349689919a33c3a64692c9531381f85cc8d2592a6258ce48991a4b25494b19e1732349649989c3389664692c93313467244c8d259266258ce86 21))))))
        (.branch 0x4c9545c2662583e8
          (.branch 0x4c950dc344a58ce2
            (.branch 0x4c8d45c2a62583e8
              (.branch 0x4c8d459265270ce2
                (.branch 0x4c8d455266268ce4
                  (.leaf 0x991a8aa4cc4b19d0732351549988e33c2e646a2a93292c67874c8d455264a68cf0e991a8aa4c8ce19e1d3234970d189a0f88264692e1a23341f87cc8d25c344658ce20991a4b864c4e07c413234970c989a0f92264692e19312c1f41cc8d25c3262383f0b991a4b864a4b07e173234970c929a0fc2e64692e19252c67104c8d25c3246703f0b991a4b8648cb19c913234970a98960fc2e64692e1331341f87cc8d25c266258ce20 20)
                  (.leaf 0x4c8d459265268ce48991a8b24ca4b19d0d32351649948e33c2e646a2c93253467434c8d459264670ce86991a8ac64c4d07d073235158c988e33882646a2b1929341f87cc8d456325258ce20991a8ac6494d19c413235158c919c33882646a2b19233467244c8d456324658ce83991a8ac648c719e1f3235158a989a0fc3e646a2b15312c67104c8d4562a4658cf0b991a8ac4cc4d19c4132351589919a33c3a646a2a9331386710cc8d455266268ce48 21))
                (.branch 0x4c8d45a2a6238ce2
                  (.leaf 0x991a8b454a4d07e173235168a949633882646a2d15253467104c8d45a2a4670ce20991a8b4548cd19c913235168a919633a1e646a2d15231c6785cc8d45a265268ce20991a8b44c8cd19d0d3235164a989c0fa0e646a2c95311c67244c8d4592a52703f0b991a8b254a4b19c913235164a929c33882646a2c95253467244c8d4592a4a58ce83991a8b25494719e173235164a919c33922646a2c93311c67434c8d459265270ce25 20)
                  (.leaf 0x4c8d45c2a62383f0b991a8b854a4b07e173235170a929a0fc2e646a2e15252c67104c8d45c2a46703f0b991a8b8548cb19c9132351709989a0fa1e646a2e13311c67104c8d45c2652683f0f991a8b84ca4b19c4132351709929a33882646a2e13233867104c8d45c264668ce48991a8b84c8cb19d0732351709918e33c2e646a2d1929341f43cc8d45a325238ce20991a8b4648c719d073235168b119a33882646a2d1531341f43cc8d45a2a6238ce20 21)))
              (.branch 0x4c9315a3254683f0
                (.branch 0x4c930da2c6458ce2
                  (.leaf 0x99261b45498b19e1d324c358c931633c3a646a2e1a29341f104c8d45c3446683e87991a8b8688c719c413235170c988e0fa0e646a2e1929381f104c8d45c3252683e48991a8b864a4b07d073235170c948e0fc2e646a2e1925341f41cc8d45c324a38ce20991a8b8648ce07d073235170c918e33922646a2e1631341f104c8d45c2c46683f0f991a8b8588cb19c413235170a989c0f882646a2e1531341f244c8d45c2a62583e83 20)
                  (.leaf 0x4c9315a325458ce2099262b46498d19c41324c564a931633c3a64986e1a32381f104c930dc3464683e4899261b868c8b07d0d324c370d190e0fc3a64986e1a2a2c1f874c930dc344c683f0e99261b86898b19c41324c370c931c0fc3a64986e19262c67244c930dc2c64583f0e99261b464a8e07e1d324c368c95163392264986d19263867104c930da324c68ce4899261b46498b19d0d324c368c930e33c3a64986d1632341f874c930da2c6458ce20 21))
                (.branch 0x4c950da2c4658cf0
                  (.leaf 0x4c950da2a62703f0b992a1b454c4b19c913254368a929633c2e64a86d1331386712cc950da266268ce4d992a1b44cc4b19d0532543689988e33c2a64a86d13292c67854c950da264a68cf0a992a1b44c8ce19e1532543649989c3393664a86c93253867854c950d63262703f0f992a1ac64c4b19c913254358c929633c3e64a86b13312c67854c9315c3464683e2099262b864a8b07e1d324c570c931a0fc3a6498ae19262c67104c9315a3254683f0e 21)
                  (.leaf 0x4c950dc3446703f0f992a1b8688cb19c913254370c989c0f92264a86e1925381f85cc950dc324a58ce48992a1b858c4b07e1f32543709989c0fc2a64a86e13312c67244c950dc264a58cf0a992a1b464c4e07d053254368c988e3392264a86d1929381f85cc950da325258ce48992a1b46494e19c413254368c929a3393664a86d19252c67414c950da324a38cf0f992a1b4648ce19c913254368b189a0fc3e64a86d16312c67104c950da2c4658cf0f 21))))
            (.branch 0x4c952592662703f0
              (.branch 0x4c9515c324a58ce2
                (.branch 0x4c951592a62703f0
                  (.leaf 0x992a2b254c4b19c913254564a929633c2e64a8ac9331386712cc95159266268ce4d992a2b24cc4b19d0d32545649988e33c3a64a8ac93292c67874c95159264a68cf0e992a2b24c8ce19e1d3254558c989a0fc3e64a8ab19312c67104c95156324658cf0f992a2aa4cc4b19e1d3254370d189c0f88264a86e1a31341f244c950dc3462583e87992a1b868c4707e1f3254370d14960fc3e64a86e1a25341f87cc950dc344a58ce20 20)
                  (.leaf 0x4c9515c3246703f0b992a2b8648cb19c913254570a98960fc2e64a8ae1331341f874c9515c266258ce20992a2b84c8cb19e1d3254568c989a0fa1a64a8ad19311c67104c9515a3252683f0f992a2b464a4b19c413254568c929a3388264a8ad1923386712cc9515a324668ce48992a2b4648cb19d0d3254568c918e33c2e64a8ad1531341f85cc9515a2a6258ce20992a2b4548cb19e1732545689989a3389664a8ad13233467874c951592a62703f0b 21))
                (.branch 0x4c95199314a70ce2
                  (.leaf 0x4c95199314a68ce4d992a3326294b19d073254664c528e33c2e64a8cc98a3386726cc95199294a58cf0b992a3324a8ce19e173254658c519633c3e64a8ca98a52c6785cc95193315258cf0b992a3266294d19e1f325464cc519c33c2e64a8ae1a31341f104c9515c3446683f0f992a2b8688cb19c413254570c989c0f88264a8ae1931341f244c9515c3262583e83992a2b864c4707e173254570c94960fc2e64a8ae1925341f85cc9515c324a58ce20 21)
                  (.leaf 0x4c95259266258ce4d992a4b24c94b19e153254958c98960fc3e64a8ce18a92c1f85cc9519c314a683f0f992a3386294b19c413254670c519c0fc2e64a8ce18a32c67244c9519c254658cf0b992a33462a4d07e1f3254668c54963388264a8cd18a5346712cc9519a314670ce25992a334628cd19c9b3254668c519633a1e64a8cd18a31c6787cc9519a294658cf0f992a3344a8cd19e1f3254664c549c0fc2e64a8cc98a92c67244c95199314a70ce25 21)))
              (.branch 0x4c954592652703f0
                (.branch 0x4c95455266258ce4
                  (.leaf 0x992a8aa4c94b19e153254970d18960f88264a92e1a232c1f87cc9525c3262583e48992a4b86494b07e173254970998960fc2a64a92d1931381f104c9525a3262683e48992a4b464c4b07d053254968c988e0fc2e64a92d19292c1f85cc9525a324a683f0f992a4b46494b19c4b3254968c919c0fc2e64a92d19232c6726cc9525a2a62583f0b992a4b44cc4d07e1d3254968998963389664a92d13232c67874c952592662703f0a 20)
                  (.leaf 0x4c95459265258ce4d992a8b24c94e19c4b32551649929a3393664aa2c93252c67414c95459264a38cf0a992a8b24c8ce19c9b3255158c989c0f88264aa2b1931341f244c954563262583e82992a8ac64c4707e1f3255158c94960fc3e64aa2b1925341f87cc95456324a58ce20992a8ac648ce07e1f3255158c91963392264aa2b15312c1f854c954562662683f0e992a8ac4cc4b19c4332551589919633c3a64aa2a9331381f854c95455266258ce49 21))
                (.branch 0x4c9545a2a62583e8
                  (.leaf 0x4c9545a2a62383f0b992a8b454a4b07e173255168a929a0fc2e64aa2d15252c67104c9545a2a46703f0b992a8b4548cb19c9132551689989a0fa1a64aa2d13311c6712cc9545a2652683f0e992a8b44ca4b19c4b32551689929a3389664aa2d1323386712cc9545a264668ce4d992a8b44c8cb19d0d32551689918e33c3a64aa2c9531381f244c954592a4a703f0b992a8b25494b19c9132551649989c0fa0a64aa2c93311c6726cc954592652703f0a 21)
                  (.leaf 0x4c9545c2662383f0a992a8b84ca4b07e1532551709929a0fc3a64aa2e13252c67104c9545c2646703f0a992a8b84c8cb19c913255168c988e0fa0a64aa2d1929381f104c9545a3252683e48992a8b464a4b07d053255168c948e0fc2e64aa2d1925341f434c9545a324a38ce25992a8b4648ce07d053255168c918e3393664aa2d1631341f104c9545a2c46683f0f992a8b4588cb19c413255168a989c0f88264aa2d1531341f244c9545a2a62583e86 21)))))
          (.branch 0x4ca50dc2662703e8
            (.branch 0x4ca3256324c683f0
              (.branch 0x4ca30dc2a4c58ce4
                (.branch 0x4c9545c3462383e2
                  (.leaf 0x992a8b868a4b07c413255170d129a0f88264aa2e1a23381f104c9545c3446683e48992a8b8688cb07d0f3255170d118e0fc3e64aa2e19311c1f244c9545c3252583e48992a8b86494e07c413255170c929a0f92264aa2e19252c1f41cc9545c324a383f0b992a8b8648ce07c913255170b18960f88264aa2e16232c1f87cc9545c2a62583e48992a8b85494b07e1732551709989c0f88264aa2e1331341f244c9545c2662583e82 20)
                  (.leaf 0x4ca30da3254703e8699461b464a8719c91328c368c930e33a1a65186d1632341f434ca30da2c6438ce2099461b458a8d07e1d328c368b15163388265186d16263467104ca30da2a4c70ce2099461b45498d19c91328c368a931633a1a65186d15261c67874ca30d92a4c70ce4899461ac64a8e07e1d328c358c95163392265186b19263867104ca30d6324c68ce4899461ac6498b19d0d328c358c930e33c3a65186b15262c67874c9545c3462383e20 21))
                (.branch 0x4ca3156324c68ce2
                  (.leaf 0x99461b868c8707d0d328c370d161a0f88265186e1a2a381f104ca30dc3454683e4899461b868a8b07d0d328c370d150e0fc3a65186e1a26341f434ca30dc344c38ce2099461b864a8e07c91328c370c931c0fa1a65186e19261c67244ca30dc2c64703e2099461b858c8d07c91328c370b19160fa1a65186e16321c1f874ca30dc2c54583f0e99461b85898d07e1d328c370b13163388265186e1526381f874ca30dc2a4c58ce48 20)
                  (.leaf 0x4ca3256324c58ce2099462b868a8d07c41328c570c951c0f8826518ae192a341f244ca315c3254583e8699462b864a8707e1d328c570c931a0fa1a6518ae19261c67104ca315c2c64683e2099462b85498d07e1d328c570a9316338826518ad192a341f434ca315a325438ce2099462b45498d19c41328c564a931c338826518ac95263467244ca31592a4c58ce8699462b25498719e1d328c558c951a0fc3a6518ab192a2c67104ca3156324c68ce20 21)))
              (.branch 0x4ca50d63252703f0
                (.branch 0x4ca325c344c683e2
                  (.leaf 0x99464b864a8b07c91328c970c931c0f88265192e1926341f244ca325c324c583e8699464b86498707e1d328c970b19160f88265192e15262c1f874ca325a3254703e2099464b464a8d07c91328c968c95160fa1a65192d192a1c1f874ca325a324c683e8699464b46498719c4b328c968b191a0f88265192d1526341f874ca325a2a4c58ce2099464b25498e07e1d328c964a93163392265192b192a2c1f874ca3256324c683f0e 20)
                  (.leaf 0x4ca50d6325258ce4c994a1ac6494e19c413294358c929a3393665286b19252c67414ca50d6324a38cf0f994a1ac648ce19c993294358a989c0fc3a65286b15312c6724cca50d62a4a58cf0e994a1ac4cc4e19c4332943589989a3392665286b13312c67414ca50d6266238cf0e994a1ac4ca4b19e1d32943589929a33c3a65286b13233867874ca50d5266270ce49994a1aa4c94e19e1d328c970d190e0f88265192e1a2a2c1f104ca325c344c683e20 21))
                (.branch 0x4ca50da2a62703e8
                  (.leaf 0x4ca50da2a6238ce4c994a1b454a4e07e173294368a94963393265286d15253867104ca50da2a4a68ce49994a1b45494b19d053294368a928e33c2e65286d1523386724cca50da266238ce82994a1b44ca4e19c4b32943689949a3393665286d13292c67414ca50da265238cf0e994a1b44c94d19d0532943689919c33a0a65286c95253867264ca50d9265270ce4d994a1b24c94e19d053294358c989c0fa0e65286b19311c67264ca50d63252703f0f 21)
                  (.leaf 0x4ca50dc266238ce4c994a1b84ca4e07e1d3294370994963393265286e13253867104ca50dc264a68ce4c994a1b84c94b19d0532943709928e33c3a65286e13233867264ca50da3252703e82994a1b464a4719c9b3294368c928e33a0a65286d1631341f43cca50da2c6238ce20994a1b458a4d07e1f3294368b14963388265286d16253467104ca50da2c4670ce20994a1b4588cd19c9b3294368b119633a1e65286d16231c6787cca50da2a62703e87 21))))
            (.branch 0x4ca515c2652683f0
              (.branch 0x4ca5156324a68ce2
                (.branch 0x4ca50dc3452383f0
                  (.leaf 0x994a1b86894d07d0f3294370d128e3388265286e1a23381f43cca50dc344638ce4c994a1b864a4e07c993294370c929c0fa0e65286e19251c67264ca50dc2c62703e20994a1b858c4d07c993294370b18960fa1e65286e16311c1f87cca50dc2c52583f0f994a1b85894d07e1f3294370b12963388265286e1623381f87cca50dc2c4658ce4c994a1b854c4e07c993294370a929c0fc2e65286e15252c67264ca50dc2662703e82 20)
                  (.leaf 0x4ca5156324670ce21994a2ac648cd19c993294558c919633a0e6528ab19231c67874ca51562a62683f0e994a2ac54c4b19c433294558a919633c3a6528ab1331346710cca5156264668cf0e994a2aa4cc4e19c4332945549989a339266528aa93312c67414ca5155266238cf0e994a2aa4ca4b19e1d32945549929a33c3a6528aa93233867874ca50dc3462383e87994a1b868a4e07c413294370d149a0f93265286e1a292c1f43cca50dc3452383f0f 21))
                (.branch 0x4ca515a264668ce8
                  (.leaf 0x4ca51592a62703e83994a2b254c4719c993294564a949c0fc2e6528ac95292c67264ca51592a4a70ce21994a2b25494d19c993294564a929633a0e6528ac95251c6785cca51592a4670ce4c994a2b24cc4719d0532945649949c338966528ac9329346726cca5159265258ce82994a2b24ca4719e1d32945649929a33a0a6528ac93233867414ca51563262683e83994a2ac64c4719c413294558c949a0fc3e6528ab19292c67104ca5156324a68ce20 21)
                  (.leaf 0x4ca515c265258ce20994a2b84c94d19c4132945709919c338826528ae13233467264ca515c264658ce82994a2b84c8c719e1d3294568c949a0fa0a6528ad19291c6712cca515a324638ce82994a2b4588cd19c413294568a989a0fa1e6528ad15311c67104ca515a2a52683f0b994a2b454a4b19c413294568a929a338826528ad1523386712cca515a2a4668ce4c994a2b4548cb19d053294568a918e33c2e6528ad1329346712cca515a264668ce82 21)))
              (.branch 0x4ca5195314a70ce2
                (.branch 0x4ca515c3252583e8
                  (.leaf 0x994a2b864a4707e173294570c929a0fa0e6528ae19251c67104ca515c3246703e83994a2b8648c719c993294570b189a0f8826528ae1623341f87cca515c2c4658ce20994a2b854c4e07c413294570a989a0f9326528ae15312c1f41cca515c2a62383f0b994a2b854a4b07e173294570a929a0fc2e6528ae15252c67104ca515c2a46703f0b994a2b8548cb19c9932945709989a0fa0a6528ae13311c67104ca515c2652683f0e 20)
                  (.leaf 0x4ca5195314a68ce49994a32a6294b19d073294654c528e33c2e6528ca98a3386724cca5195294a58cf0b994a32a4a8ce19e17329464cc549c338866528c998a9346726cca5193315258ce83994a32662a4719e1f329464cc529a33a1e6528c998a3386741cca5193294a68cf0f994a326528ce19e173294570d149a0f8826528ae1a23341f43cca515c344638ce20994a2b864c4707d073294570c949c0f8826528ae1929341f264ca515c3252583e83 21))
                (.branch 0x4ca519a254668ce8
                  (.leaf 0x4ca51993152703e83994a33262a4719c9b3294664c528e33a0e6528cc94a5386712cca5199294a68ce4d994a3325294b19d073294664a528e33c2e6528cc94a3386726cca5199254670ce83994a32c62a4d07e1f3294658c5496338866528cb18a5346710cca5196314670ce21994a32c628cd19c933294658c519633a1e6528cb18a31c6787cca5196294658cf0f994a32c4a8cd19e1f3294654c549c0fc2e6528ca98a92c6724cca5195314a70ce21 21)
                  (.leaf 0x4ca519c314a683e87994a3386294719c413294670c519c0fa0e6528ce18a31c67264ca519c294a683f0f994a3385294b19c413294670a519c0fc2e6528ce14a32c67264ca519c254670ce20994a3384a8cd19c9932946709519633a0e6528ce12a31c6787cca519a3152683e87994a33462a4719c4b3294668c518e33a1e6528cd14a5346712cca519a294670ce25994a334528cd19c9b3294668a519633a1e6528cd14a31c6787cca519a254668ce87 21)))))))
      (.branch 0x529519c314a38ce4
        (.branch 0x528d15c2c52683f0
          (.branch 0x4ca54563246703e8
            (.branch 0x4ca525c3446383f0
              (.branch 0x4ca525a2a4658ce4
                (.branch 0x4ca5259264670ce4
                  (.leaf 0x994a4ac64c4e07c413294958c989a0f93665292b19312c1f414ca52563262383f0f994a4ac64a4b07e1d3294958c929a0fc3a65292b19252c6710cca52563246703f0e994a4ac648cb19c9b3294958a98960fc3a65292b1331341f874ca5256266258ce21994a4ac4c8cb19e1d32949549989c0fc3a65292a93312c6724cca5255264a58cf0e994a33862a4e07c413294670c549a0f9326528ce18a92c1f41cca519c3152383f0f 20)
                  (.leaf 0x4ca525a2662683e82994a4b44cc4719c4b32949689949a0fc3a65292d13292c6712cca525a264a68ce25994a4b44c8ce19c4b32949689919a3393665292d13232c67414ca525a264638cf0e994a4b254c4e07c993294964a929c0fc2e65292c95252c67264ca52592662703e82994a4b24cc4719c9b32949649949c0fc3a65292c93292c6726cca5259264a70ce25994a4b24c94d19c9b32949649929633a0a65292c93251c67874ca5259264670ce4d 21))
                (.branch 0x4ca525a3262383e8
                  (.leaf 0x994a4b464a4e07c4b3294968c949a0f93665292d19292c1f414ca525a3252383f0f994a4b46494d07d053294968c928e3389665292d1923381f414ca525a324638ce4d994a4b458c4d07c413294968b119a0fc3e65292d16232c67104ca525a2a62703e20994a4b454c4d07c933294968a98960fa0a65292d15311c1f85cca525a2a52583f0b994a4b45494d07e1d3294968a92963389665292d1523381f874ca525a2a4658ce49 20)
                  (.leaf 0x4ca525c3262383e4c994a4b864a4b07c993294970c929c0f88265292e1925341f264ca525c324a583e83994a4b86494707e173294970c919c0f93265292e16312c1f104ca525c2c46583f0f994a4b854c4b07c993294970a92960fc2e65292e1331381f104ca525c2662683e4c994a4b84cc4b07d0532949709988e0fc3a65292e13292c1f874ca525c264a683f0e994a4b84c94b19c4132949709919c0fc3a65292e13232c67264ca525a3262383e82 21)))
              (.branch 0x4ca529a314a683e8
                (.branch 0x4ca52963146703f0
                  (.leaf 0x994a52c628cb19c933294a589519633c3e65294a98a5381f85cca5295314a58ce49994a52662a4e07e153294a4cc54963392665294998a5386712cca5293314a68ce4d994a5266294b19d053294a4cc528e33c2a65294998a3386726cca5293294a58cf0a994a5264a8ce19e153294970d188e0f88265292e1a292c1f104ca525c344a683e20994a4b8688ce07c413294970d119a0f93265292e1a232c1f43cca525c3446383f0f 20)
                  (.leaf 0x4ca529a314a38ce25994a534628ce07d0f3294a68c518e3393665294d14a5341f87cca529a294a58ce25994a534528ce07e1f3294a68a51963393665294d12a3386712cca529a254668ce4d994a5344a8cb19d0f3294a689518e33c3e65294c98a9381f26cca5299314a703e83994a5326294719c9b3294a64a529c0fc2e65294c94a52c6726cca5299254670ce4d994a52c62a4b07e1f3294a58c529a0fc3e65294b18a52c6710cca52963146703f0f 21))
                (.branch 0x4ca5455266238ce4
                  (.leaf 0x4ca54552652703f0e994a8aa4ca4b19c9332951549929c33886652a2a9325346724cca5455264a58ce82994a8aa4c94719e1d32951549919c3392665294e18a92c1f244ca529c314a703e20994a5386294d07c913294a70c52960fa1e65294e18a51c1f87cca529c3146703e48994a5385294b07e1f3294a709519c0fc2e65294e12a32c67244ca529a3152703e25994a53462a4d07c9b3294a68c54960fa1e65294d18a91c1f87cca529a314a683e87 21)
                  (.leaf 0x4ca5456324638ce4d994a8ac54c4e07c433295158a989a0f926652a2b15312c1f41cca54562a62383f0e994a8ac54a4b07e1d3295158a929a0fc3a652a2b15252c6710cca54562a46703f0e994a8ac548cb19c9332951589989a0fa0a652a2b13311c6710cca54562652683f0e994a8ac4ca4b19c4332951589929a33886652a2b1323386710cca5456264668ce49994a8ac4c8cb19d0532951589918e33c3a652a2a9331381f414ca5455266238ce49 21))))
            (.branch 0x528d0d62a4a70cf0
              (.branch 0x4ca545c2a4a583e8
                (.branch 0x4ca545a2a4a683e8
                  (.leaf 0x994a8b45494719c4b3295168a919c0fa0a652a2d15231c6724cca545a2652683e82994a8b44ca4719c4b32951689918e33a0a652a2c9529381f264ca54592a4a703e83994a8b25494719c9932951649949c0fa0a652a2c93291c6726cca5459264a38ce82994a8ac64c4707d053295158c949c0f886652a2b1929341f264ca54563252583e83994a8ac64a4707e1d3295158c929a0fa0a652a2b19251c6710cca54563246703e82 20)
                  (.leaf 0x4ca545c2a4a383f0b994a8b8548ce07c9932951709988e0fa0a652a2e1329381f104ca545c2652683e4c994a8b84ca4b07d0532951709948e0fc3a652a2e1325341f414ca545c264a38ce20994a8b84c8ce07d0532951709918e33932652a2d19291c1f414ca545a2c52683e20994a8b4588cd07d0f3295168b118e33882652a2d15311c1f414ca545a2a52703e20994a8b454a4d07c933295168a94960fa1e652a2d15291c1f874ca545a2a4a683e82 21))
                (.branch 0x528b0da2c5438cf0
                  (.leaf 0x528b0da2c4c68ce82a5161b45498e19d054a2c358c951c3393294586b1926386741528b0d62a4c70cf0a994a8b868a4707c413295170d118e0fa1e652a2e19291c1f264ca545c324a383e83994a8b858c4707c413295170b14960f882652a2e1625341f104ca545c2c46703e20994a8b8588cd07c993295170b11960fa1e652a2e16231c1f87cca545c2a62383e4c994a8b854a4b07c993295170a929c0f882652a2e1525341f264ca545c2a4a583e83 21)
                  (.leaf 0x528d0d6266270ce87a51a1ac4ca4e19e154a2c370d161a0fa1e94586e1a2c1c6712528b0dc3454703e82a5161b868a8719c994a2c370d130e33a0a94586e1632381f41528b0dc2c6438ce4ca5161b858a8e07e154a2c370b15163393294586e1626386712528b0dc2c4c68ce4ca5161b85898b19d054a2c370b130e33c2a94586e1526386726528b0da2c6438ce82a5161b458a8e19c494a2c368b151a3393294586d162a2c6741528b0da2c5438cf0a 21)))
              (.branch 0x528d156324a68ce8
                (.branch 0x528d0dc2c4a68ce4
                  (.leaf 0xa51a1b85894b19d0f4a34370b128e33c3e94686e1623386726528d0dc2a4a70ce4ca51a1b84ca4e19c994a343709929c33a1e94686d16311c6743d28d0da2c5270ce24a51a1b458a4d19c994a34368b149633a1e94686d16291c6787d28d0da2c4a68ce87a51a1b4588ce19d0f4a34368a949c3393294686d1525386743d28d0da265270ce87a51a1ac64a4e19c994a34358c929c33a0e94686b1531386726528d0d62a4a70cf0f 20)
                  (.leaf 0x528d156324670ce83a51a2ac54c4e19c494a34558a989a339329468ab15312c6741d28d1562a6238cf0ba51a2ac54a4b19e174a34558a929a33c3e9468ab1523386785d28d156266268ce87a51a2ac4ca4d19e1f4a345549989c33a0e9468aa9329386785d28d0dc3452703e87a51a1b868a4719c994a34370d128e33a1e94686e1631381f43d28d0dc2c6238ce4ca51a1b858a4e07e1f4a34370b14963393294686e1625386712528d0dc2c4a68ce4c 21))
                (.branch 0x528d15c264a68ce8
                  (.leaf 0x528d15c264670ce83a51a2b464a4719d074a34568b149a338929468ad1623346743d28d15a2a6238ce87a51a2b454a4e19c494a34568a949a339329468ad15292c6743d28d15a2a5238cf0ba51a2b45494d19d0f4a34568a919c33a1e9468ad1329346743d28d1592a5270ce4ca51a2b25494e19d074a345649949c33a0e9468ab19311c6741d28d156325270ce24a51a2ac64a4d19c994a34558c949633a0e9468ab19291c6787d28d156324a68ce83 21)
                  (.leaf 0x528d15c2c5258ce24a51a2b85894d19c494a34570b119c338929468ae1623346726528d15c2c4658ce87a51a2b8588c719e1f4a34570a989c0fa0e9468ae15311c6726528d15c2a52703f0ba51a2b854a4b19c994a34570a929c338929468ae1525346726528d15c2a4a58ce83a51a2b85494719e174a34570a919c339329468ae13311c6741d28d15c265270ce24a51a2b84ca4d19c994a345709949633a0e9468ae13291c6785d28d15c264a68ce87 21)))))
          (.branch 0x52931592a4c70ce4
            (.branch 0x528d25c324a38ce4
              (.branch 0x528d25a2a4a38cf0
                (.branch 0x528d2562a62703f0
                  (.leaf 0xa51a4ac54c4b19c994a34958a929633c3e94692b1331386712528d256266268ce49a51a4ac4cc4b19d0f4a349589988e33c2a94692b13292c6785528d256264a68cf0aa51a4ac4c8ce19e154a349549989c3392694692a9325386785528d15c3452683e87a51a2b868a4719c494a34570d118e33a1e9468ae1929381f41d28d15c325238ce4ca51a2b86494719d074a34570b189a0fa1e9468ae16311c6712528d15c2c52683f0f 20)
                  (.leaf 0x528d25a2a4670ce4ca51a4b44cc4719d054a349689949c3389294692d1329346726d28d25a265258ce82a51a4b44ca4719e154a349689929a33a0a94692d1323386741528d2592a4a70ce4ca51a4b24ca4e19c994a349649929c33a0a94692b1931381f41d28d256326238ce4ca51a4ac64a4e07e1f4a34958c94963393294692b1925386712528d256324a68ce4ca51a4ac6494b19d074a34958c928e33c3e94692b1923386726528d2562a62703f0b 21))
                (.branch 0x528d25c264670ce4
                  (.leaf 0xa51a4b464a4e07d074a34968c948e3393294692d19251c6743d28d25a2c62683e87a51a4b458c4719c494a34968b149a0fc3e94692d16292c6712528d25a2c4a68ce24a51a4b4588ce19c494a34968b119a3393294692d16232c6743d28d25a2c4638cf0fa51a4b454c4e07d0f4a34968a988e3393294692d1529381f85d28d25a2a5258ce4ca51a4b45494e19c494a34968a929a3393294692d15252c6743d28d25a2a4a38cf0b 20)
                  (.leaf 0x528d25c2c62703e24a51a4b858c4d07c994a34970b18960fa1e94692e16311c1f87d28d25c2c52583f0fa51a4b85894d07e1f4a34970b12963389294692e1623381f87d28d25c2c4658ce4ca51a4b854c4e07c994a34970a929c0fc2e94692e15252c6726528d25c2662703e83a51a4b84cc4719c994a349709949c0fc2e94692e13292c6726528d25c264a70ce24a51a4b84c94d19c994a349709929633a1e94692e13251c6787d28d25c264670ce4c 21)))
              (.branch 0x528d45c265238ce4
                (.branch 0x528d456266238ce8
                  (.leaf 0xa51a8ac4ca4e19c494a351589949a33926946a2b13292c6743d28d456265238cf0aa51a8ac4c94d19d0f4a351589919c33a0a946a2a9329386724d28d455264a70ce82a51a4b868c4707d0f4a34970d149c0f89294692e1a29341f26528d25c3452583e87a51a4b868a4707e1f4a34970d129a0fa1e94692e1a251c6712528d25c3446703e87a51a4b8688c719c994a34970c949c0f93294692e1925381f41d28d25c324a38ce4c 20)
                  (.leaf 0x528d45c264a38ce87a51a8b458a4d07d0f4a35168b148e33892946a2d16231c6743d28d45a2a52703e87a51a8b454a4719c994a35168a928e33a1e946a2d13291c6743d28d4563252703e83a51a8ac64a4719c994a35158c928e33a0e946a2b1531381f41d28d4562a6238ce4ca51a8ac54a4e07e174a35158a949633932946a2b1525386712528d4562a4a68ce4ca51a8ac5494b19d0f4a35158a928e33c3e946a2b1523386726528d456266238ce87 21))
                (.branch 0x52930da2c5458ce4
                  (.leaf 0x52930da2c4c70ce24a5261b45898d19c994a4c368b131633a0a94986d16261c678552930da2a4c70ce4ca5261ac6498e19c994a35170d148e0fa1e946a2e16311c1f43d28d45c2c52703e24a51a8b858a4d07c994a35170b14960fa1e946a2e16291c1f87d28d45c2c4a683e87a51a8b85894719c494a35170b119c0fa1e946a2e16231c6726528d45c2a52703e4ca51a8b85494e07d074a35170a928e33932946a2e1329381f41d28d45c265238ce4c 21)
                  (.leaf 0x52931563254703f0aa5262ac64a8b19c994a4c558c931c338929498ab19263467265293156324c58ce82a5262ac6498719e154a4c558a931633c2a94986e1a2c381f1252930dc3458683e4ca5261b868b0b07d054a4c370d160e0fc2a94986e1a2a381f2652930dc344c703e82a5261b86898719c994a4c370b191c0f93294986e1626381f8552930dc2c4c58ce4ca5261b458c8e07d054a4c368b190e3393294986d162a381f8552930da2c5458ce4c 21))))
            (.branch 0x529515a265268ce4
              (.branch 0x52950da2c4a58ce8
                (.branch 0x529315c2c64683e4
                  (.leaf 0xa5262b858c8b07d054a4c570b190e0fc2a9498ae162a2c1f85529315c2c4c683f0aa5262b85898b19c494a4c570a931c0fc2a9498ae15262c6726529315a3254703e82a5262b464a8719c994a4c568c930e33a0a9498ad1632341f41529315a2c6438ce24a5262b458a8d07e154a4c568b1516338929498ad1626346712529315a2a4c70ce24a5262b45498d19c994a4c568a931633a0a9498ad15261c678552931592a4c70ce4c 20)
                  (.leaf 0x52950da2c4a38cf0aa52a1b4588ce19c934a54368a929c3392694a86d1329386726d2950da264a70ce82a52a1ac6494e19c9b4a543589989c3392694a86b1325386785529315c3464383e82a5262b868b0d07c494a4c570d151c0f8929498ae1a2a341f26529315c3454583e82a5262b868a8707e154a4c570d131a0fa0a9498ae1a261c6712529315c3254703e4ca5262b86498e07d054a4c570c930e339329498ae1632381f12529315c2c64683e4c 21))
                (.branch 0x5295156266268ce4
                  (.leaf 0x5295156266258ce82a52a2ac4cc4719e154a545589949633c2a94a8ab13253467855295156264670cf0aa52a2aa4cc4e19c934a545549929c33c2a94a86e1a29381f2652950dc344a703e87a52a1b86894719c994a54370b189c0f92294a86e1625381f87d2950dc2c4a58ce48a52a1b84c94e19c914a54368b189c0fa1e94a86d16311c6726d2950da2c52703f0fa52a1b458a4b19c934a54368b129c3388294a86d1625346724d2950da2c4a58ce82 21)
                  (.leaf 0x529515a265258ce82a52a2b44ca4719e154a545689929a33a0a94a8ad132338674152951592a4a70ce48a52a2b24ca4e19c9b4a545649929c33a0a94a8ab1931381f415295156326238ce4da52a2ac64a4e07e154a54558c94963393694a8ab19253867105295156324a68ce4da52a2ac6494b19d054a54558c928e33c2a94a8ab1923386726d2951562a62703f0aa52a2ac54c4b19c934a54558a929633c2a94a8ab1331386710d295156266268ce49 21)))
              (.branch 0x529515c2c62383f0
                (.branch 0x529515a2c62683e8
                  (.leaf 0xa52a2b458c4719c494a54568b149a0fc3e94a8ad16292c6710529515a2c4a68ce20a52a2b4588ce19c414a54568b119a3392694a8ad16232c6741529515a2c4638cf0aa52a2b454c4e07d054a54568a988e3392694a8ad1529381f85529515a2a5258ce49a52a2b45494e19c494a54568a929a3392694a8ad15252c6741529515a2a4a38cf0aa52a2b4548ce19c934a545689988e33a0a94a8ad1329386712d29515a265268ce4d 20)
                  (.leaf 0x529515c2c52583f0fa52a2b85894d07e1f4a54570b12963388294a8ae1623381f87d29515c2c4658ce48a52a2b854c4e07c914a54570a929c0fc2e94a8ae15252c6724529515c2662703e82a52a2b84cc4719c994a545709949c0fc2a94a8ae13292c6724529515c264a70ce20a52a2b84c94d19c914a545709929633a0a94a8ae13251c6785529515c264670ce48a52a2b464a4e07d054a54568c948e3393694a8ad19251c6741529515a2c62683e87 21))
                (.branch 0x5295196294a58cf0
                  (.leaf 0x5295196254670cf0fa52a32a6294e19c934a5464cc549c3392694a8c998a5386743d295193294a70cf0fa52a2b868c4707d0f4a54570d149c0f89294a8ae1a29341f26529515c3452583e87a52a2b868a4707e1f4a54570d129a0fa1e94a8ae1a251c6712529515c3446703e87a52a2b8688c719c994a54570c949c0f93294a8ae1925381f41d29515c324a38ce4ca52a2b858c4e07c414a54570b189a0f92294a8ae16312c1f43d29515c2c62383f0f 21)
                  (.leaf 0x529519c294a703f0fa52a3385294b19c914a546709519c3392294a8cd18a9381f43d29519a315238ce4da52a3346294719d0f4a54668a529c3389694a8cd14a5346726d29519a294a58ce87a52a3345294719e1f4a54668a519c3393694a8cd12a3386743d295199294a70ce4da52a32c62a4e07e1f4a54658c54963392694a8cb18a5386710d295196314a68ce49a52a32c6294b19d0f4a54658c528e33c3e94a8cb18a3386724d295196294a58cf0f 21))))))
        (.branch 0x548d25c2c4658ce2
          (.branch 0x548b0dc345438ce2
            (.branch 0x529545c2c46703e4
              (.branch 0x529525c344a383f0
                (.branch 0x529525a2a4a703f0
                  (.leaf 0xa52a4b45494b19c934a549689989c0fa0a94a92d13311c6726d29525a2652703f0aa52a4b44ca4b19c9b4a549689929c3389694a92d1325346726d29525a264a58ce82a52a4b44c94719e154a549689919c3393694a92c9325386726d2952563262703e4da52a4ac6494e07e154a54958c92963393694a92b1331381f855295256266258ce49a52a4ac4c94b19e154a54670c549c0f92294a8ce18a5381f43d29519c314a38ce4c 20)
                  (.leaf 0x529525c3446703e48a52a4b86494e07c914a54970b18960f92294a92e16252c1f87d29525c2662703e48a52a4b84c94e07e154a54970992963392294a92d1929381f26d29525a324a703e82a52a4b46494719c9b4a54968b189c0f88294a92d1631341f26d29525a2c62583e82a52a4b458c4707e1f4a54968b14960fc2a94a92d1625341f85529525a2c4a58ce20a52a4b4588ce07e154a54968b11963392694a92d1531381f24d29525a2a4a703f0a 21))
                (.branch 0x5295456324a703e8
                  (.leaf 0xa52a8ac6494719c9b4a55158a989c0f92694aa2b1525381f8552954562a4a58ce49a52a8ac4cc4e07d054a551589988e3392694aa2b1329381f855295456265258ce49a52a8ac4c94e19c434a551589929a3392694aa2b13252c67415295456264a38cf0aa52a8ac4c8ce19c934a551549929c3392694a92e1a311c1f24529525c3452583e48a52a4b86894e07c414a54970d129a0f92294a92e1a252c1f43d29525c344a383f0f 20)
                  (.leaf 0x529545c2a4a703e4ca52a8b84ca4e07c994a551709929c0fa0a94aa2e13251c6726529545a2c62383e82a52a8b458a4e07c494a55168b149a0f92694aa2d16292c1f43d29545a2c52383f0aa52a8b45894d07d054a55168b128e3389294aa2d1623381f41529545a2c4638ce4da52a8b454a4e07c934a55168a929c0fa0a94aa2d15251c6724d29545a2652703e82a52a8b44ca4719c9b4a551689928e33a0a94aa2b1929381f26d295456324a703e82 21)))
              (.branch 0x52a32563254703e4
                (.branch 0x52a31562a4c70ce2
                  (.leaf 0xa5462ac5498d19c994a8c558a931633a0a9518ab15261c678552a30dc3458383e82a5461b858a8e07c994a8c370b131c0fa0a95186e16261c672652a30da2c54703e82a5461b458a8719c994a8c368b130e33a0a95186b1526386726529545c3452383e4ca52a8b86894707d0f4a55170b188e0f93294aa2e16292c1f26529545c2c4a703e24a52a8b85894d07c994a55170b12960fa1e94aa2e16251c1f87d29545c2c46703e4c 20)
                  (.leaf 0x52a3256324c703e82a5464ac6498719c994a8c958a931c0fc2a95192b15262c6724d2a315c3454383e82a5462b858c8707d054a8c570b151c0f8929518ae162a341f2652a315c2c54583e82a5462b858a8707e154a8c570b131a0fa0a9518ae16261c671252a315c2a4c703e82a5462b85498719c994a8c568b151a0fa0a9518ad162a1c671252a315a2a4c38ce82a5462ac64a8e07d054a8c558c950e339329518ab19261c674152a31562a4c70ce24 21))
                (.branch 0x548b0d6324c68ce8
                  (.leaf 0x548b0d62a4c68cf0ea5464b868b0707c494a8c970d150e0f93295192e1a261c1f4152a325c2c64383e4ca5464b858a8b07c994a8c970b131c0f89295192e1626341f2652a325c2c4c583e82a5464b85898707e154a8c970a931c0f93295192d16321c1f4152a325a2c54703e24a5464b458a8d07c994a8c968b15160fa0a95192d162a1c1f8552a325a2c4c683e82a5464b45898719c494a8c968a931c0fa0a95192d15261c672652a32563254703e4c 21)
                  (.leaf 0x548b0dc3254703e83a9161b864a8719c99522c370c930e33a1aa4586e1632341f43548b0dc2c6438ce24a9161b858a8d07e1d522c370b151633892a4586e1626346712548b0dc2a4c70ce24a9161b85498d19c99522c370a931633a1aa4586e15261c6787548b0da325438ce86a9161b458a8d19c49522c368a931a33a1aa4586c9526386743548b0d6325470ce24a9161ac64a8d19c99522c358c951633a1aa4586b192a1c6787548b0d6324c68ce86 21))))
            (.branch 0x548d15c2a4638cf0
              (.branch 0x548d0dc2a4670ce4
                (.branch 0x548d0d9265270ce8
                  (.leaf 0xa91a1ac64c4719d075234358c949c33892a4686b1929346726548d0d6325258ce83a91a1ac64a4719e1f5234358c929a33a0ea4686b1923386741d48d0d62a6270ce24a91a1ac54c4d19c995234358a989633a1ea4686b15311c6787d48d0d62a5258cf0fa91a1ac5494d19e1f5234358a919c33c2ea4686b1331346743d48d0d6265268cf0fa91a1aa4cc4e19d0752343549949c33c2ea4586e1a2a341f43548b0dc345438ce24 20)
                  (.leaf 0x548d0dc266238ce87a91a1b84ca4e19c4952343709949a33932a4686e13292c6743d48d0dc265238cf0fa91a1b84c94d19d0f52343709919c33a0ea4686d19291c6743d48d0da2c5268ce24a91a1b4588cd19d0f5234368a988e33a1ea4686d1529386712548d0da2a5268ce4ca91a1b454a4b19d0f5234368a948e33c2ea4686d1525346743d48d0da2a4670ce87a91a1b44ca4d19d0f5234364a949c33932a4686c9525386741d48d0d9265270ce83 21))
                (.branch 0x548d0dc344638ce8
                  (.leaf 0x548d0dc3252703e83a91a1b864a4719c995234370c928e33a0ea4686e1631341f43d48d0dc2c6238ce24a91a1b858a4d07e1f5234370b149633892a4686e1625346712548d0dc2c4670ce24a91a1b8588cd19c995234370b119633a1ea4686e16231c6787d48d0dc2a62703e83a91a1b854c4719c995234370a949c0fc2ea4686e15292c6726548d0dc2a4a70ce24a91a1b85494d19c995234370a929633a0ea4686e15251c6785d48d0dc2a4670ce4c 21)
                  (.leaf 0x548d15c265268ce24a91a2b84c8cd19d075234568a949a33892a468ad1523346743d48d1592a6238ce83a91a2b254a4e19c495234564a949a33932a468ac95292c6741d48d1592a5238cf0ba91a2b25494d19d075234564a919c33a0ea468ac9329346741d48d156325268ce24a91a2ac648cd19d075234558a989a33892a468ab1523346785d48d155266268ce83a91a2aa4ca4d19e1d5234370d149a0fa1ea4686e1a291c6712548d0dc344638ce87 21)))
              (.branch 0x548d2592a4670ce4
                (.branch 0x548d256264668cf0
                  (.leaf 0xa91a4aa4cc4e19c4352349549989a33932a4692a93312c6741d48d255266238cf0ea91a4aa4ca4b19e1d52349549929a33c3aa4692a9323386787548d15c3252683e83a91a2b864a4719c495234570c918e33a0ea468ae1623346712548d15c2a62683e83a91a2b854c4719c495234570a949a0fc2ea468ae15292c6712548d15c2a4a68ce24a91a2b8548ce19c495234570a919a33932a468ae15232c6741d48d15c2a4638cf0b 20)
                  (.leaf 0x548d259266238ce86a91a4b24ca4e19c4b52349649949a33932a4692c93292c6741d48d259265238cf0ba91a4b24c94d19d0d52349649919c33a1aa4692b1931341f41d48d256326238ce24a91a4ac64a4d07e1f5234958c949633892a4692b1925346712548d256324670ce24a91a4ac648cd19c995234958c919633a0ea4692b19231c6787d48d2562a62683f0fa91a4ac54c4b19c495234958a919633c2ea4692b1331346710d48d256264668cf0e 21))
                (.branch 0x548d25a324638ce8
                  (.leaf 0x548d25a2c4668ce24a91a4b454c4d07d0f5234968a988e33892a4692d1529341f85d48d25a2a5258ce24a91a4b45494d19c495234968a919c33892a4692d1523346726548d25a2a4658ce87a91a4b4548c719e1752349689949a33892a4692d1323346743548d2592a62703e83a91a4b254c4719c995234964a949c0fc2ea4692c95292c6726548d2592a4a70ce24a91a4b25494d19c995234964a929633a0ea4692c95251c6785d48d2592a4670ce4c 21)
                  (.leaf 0x548d25c2a62703e24a91a4b854c4d07c995234970a98960fa0ea4692e15311c1f85d48d25c2a52583f0ba91a4b85494d07e175234970a929633892a4692e1523381f85d48d25c2a4658ce4ca91a4b84cc4d07d0f52349709988e33892a4692e1329341f87d48d25c265258ce24a91a4b84c94d19c4952349709919c33892a4692e1323346726548d25c264658ce83a91a4b84c8c719e175234968c949a0fa1ea4692d19291c6712548d25a324638ce83 21)))))
          (.branch 0x54950da2c52683f0
            (.branch 0x54930dc2c4c683f0
              (.branch 0x548d45a2a5238ce2
                (.branch 0x548d455265270ce2
                  (.leaf 0xa91a8aa4ca4d19c9952351549949633a0ea46a2a93291c6787548d455264a68ce86a91a8aa4c8ce19d075234970d149a0f892a4692e1a23341f43d48d25c344638ce24a91a4b864c4707d075234970c949c0f892a4692e1929341f26548d25c3252583e83a91a4b864a4707e175234970c929a0fa0ea4692e19251c6712548d25c3246703e83a91a4b8648c719c995234970b189a0f892a4692e1623341f87d48d25c2c4658ce24 20)
                  (.leaf 0x548d45a2a4638ce87a91a8b254a4e07d075235164a948e33932a46a2c95251c6741d48d459265238ce83a91a8ac64a4d07d075235158c948e33892a46a2b19231c6741d48d4562a62683e87a91a8ac54c4719c495235158a949a0fc3ea46a2b15292c6712548d4562a4a68ce24a91a8ac548ce19c495235158a919a33932a46a2b15232c6741d48d4562a4638cf0ba91a8ac4ca4d19c4352351589919a33a1aa46a2a93311c6741d48d455265270ce21 21))
                (.branch 0x54930d6324c58ce8
                  (.leaf 0xa9261ac6498719e1d524c358a931633c3aa46a2e19291c1f41d48d45c2c52683e24a91a8b8588cd07d0f5235170b118e33892a46a2e15311c1f41d48d45c2a52703e24a91a8b854a4d07c995235170a94960fa0ea46a2e15291c1f85d48d45c2a4a683e83a91a8b85494719c495235170a919c0fa0ea46a2e15231c6726548d45c2652683e87a91a8b84ca4719c4952351709918e33a0ea46a2d1529341f43d48d45a2a5238ce24 20)
                  (.leaf 0x54930dc2c4c58ce24a9261b85498e07e1d524c370a931633932a4986d192a381f4354930da325438ce4ca9261b46498719d0d524c368b191a0fa1aa4986d16321c671254930da2c54683f0ea9261b458a8b19c49524c368b131a33892a4986d152638671254930da2a4c68ce4ca9261b45498b19d0d524c368a930e33c3aa4986c952638672654930d63254703f0ea9261ac64a8b19c99524c358c931c33892a4986b192634672654930d6324c58ce86 21)))
              (.branch 0x54950d6265258cf0
                (.branch 0x54931592a4c38cf0
                  (.leaf 0xa9262ac64a8d07e1d524c558c951633892a498ab192634671254930dc3464383e86a9261b868b0d07c49524c370d151c0f892a4986e1a2a341f2654930dc3454583e86a9261b868a8707e1d524c370d131a0fa1aa4986e1a261c671254930dc3254703e4ca9261b86498e07d0d524c370c930e33932a4986e1632381f1254930dc2c64683e4ca9261b858c8b07d0d524c370b190e0fc3aa4986e162a2c1f8754930dc2c4c683f0e 20)
                  (.leaf 0x54950d6264a68cf0aa92a1ac4c8ce19e1552543549989c33926a4a86a9325386785549315c3454683e24a9262b864a8e07c49524c570c951a0f932a498ae192a2c1f43549315c3254383f0ea9262b86498d07d0d524c570c930e33892a498ae1632341f12549315c2a4c683f0ea9262b85498b19c49524c568c951a0fa1aa498ad192a1c6712549315a2a4c68ce24a9262b25498e19c49524c564a931a33932a498ac95262c674354931592a4c38cf0e 21))
                (.branch 0x54950da264a68ce8
                  (.leaf 0x54950da264670ce86a92a1b25494e19c9152543649949c33936a4a86c932538674354950d63262703e83a92a1ac64c4719c915254358c949c0fc3ea4a86b19292c672454950d6324a70ce24a92a1ac6494d19c9b5254358c929633a0ea4a86b19251c678554950d6324670ce48a92a1ac54c4e07e155254358a989633926a4a86b15252c678554950d6266270ce21a92a1ac4cc4d19c9352543589989633a1aa4a86b13311c678554950d6265258cf0a 21)
                  (.leaf 0x54950da2c5258ce24a92a1b45894d19c495254368b119c33892a4a86d1623346724d4950da2c4658ce87a92a1b4588c719e1f5254368a989c0fa1ea4a86d15311c672454950da2a52703f0ba92a1b454a4b19c915254368a929c33892a4a86d1525346724d4950da2a4a58ce87a92a1b45494719e155254368a919c33922a4a86d13311c674354950da265270ce25a92a1b44ca4d19c9b52543689949633a1aa4a86d13291c678554950da264a68ce86 21))))
            (.branch 0x549515a2a5258ce2
              (.branch 0x5495155265258cf0
                (.branch 0x54950dc2c4a58ce2
                  (.leaf 0xa92a1b8588ce07e1f5254370b119633922a4a86e1531381f2454950dc2a4a703f0ba92a1b85494b19c9152543709989c0fa1aa4a86e13311c672454950dc2652703f0aa92a1b84ca4b19c9152543709929c33892a4a86e132534672454950dc264a58ce86a92a1b84c94719e1552543709919c33922a4a86d1929381f4354950da325238ce4da92a1b46494719d0d5254368b189a0fa1ea4a86d16311c671254950da2c52683f0f 20)
                  (.leaf 0x5495155264a68cf0aa92a2aa4c8ce19e155254370d188e0fa1ea4a86e1a29381f1254950dc3452683e48a92a1b868a4b07d0f5254370d148e0fc3ea4a86e1a25341f43d4950dc344a38ce24a92a1b8688ce07d0f5254370d118e33922a4a86e1929381f2454950dc324a703e83a92a1b86494719c915254370b189c0f892a4a86e1631341f2454950dc2c62583e87a92a1b858c4707e1f5254370b14960fc3ea4a86e1625341f87d4950dc2c4a58ce24 21))
                (.branch 0x5495159265238cf0
                  (.leaf 0x5495159264a68ce86a92a2b24c8ce19d0d5254558c989a0fa0ea4a8ab19311c671254951563252683f0fa92a2ac64a4b19c495254558c929a33886a4a8ab1923386710d495156324668ce48a92a2ac648cb19d075254558c918e33c2aa4a8ab1531341f8554951562a6258ce21a92a2ac548cb19e1552545589989a33886a4a8ab13233467855495155266270ce21a92a2aa4cc4d19c9352545549989633a1aa4a8aa93311c67855495155265258cf0a 21)
                  (.leaf 0x549515a2a4a68ce24a92a2b4548ce19c4b5254568a919a33922a4a8ad15232c6743549515a2a4638cf0ba92a2b44ca4d19c4b52545689919a33a1aa4a8ac9531381f41d4951592a6238ce48a92a2b254a4e07e175254564a949633922a4a8ac9525386712d4951592a4a68ce48a92a2b25494b19d075254564a928e33c2ea4a8ac95233867245495159266238ce86a92a2b24ca4e19c4b52545649949a33936a4a8ac93292c67435495159265238cf0a 21)))
              (.branch 0x5495193294670cf0
                (.branch 0x549515c2a4a683f0
                  (.leaf 0xa92a2b85494b19c495254570a919c0fc2ea4a8ae15232c6724549515c2662683e86a92a2b84cc4719c4952545709949a0fc2aa4a8ae13292c6712549515c264a68ce24a92a2b84c8ce19c4952545709919a33922a4a8ae13232c6743549515c264638cf0aa92a2b464a4d07d0d5254568c948e33896a4a8ad19231c6743549515a2c4668ce24a92a2b454c4d07d0f5254568a988e33892a4a8ad1529341f85d49515a2a5258ce24 20)
                  (.leaf 0x549515c3452683e24a92a2b8688cd07d0f5254570d118e33892a4a8ae19311c1f41d49515c3252703e24a92a2b864a4d07c915254570c94960fa0ea4a8ae19291c1f85d49515c324a683e83a92a2b86494719c495254570c919c0fa0ea4a8ae19231c6724549515c2c62683e24a92a2b8588cd07e1f5254570b119633892a4a8ae1531381f12549515c2a62683e48a92a2b854c4b07d075254570a988e0fc2ea4a8ae15292c1f85d49515c2a4a683f0b 21))
                (.branch 0x5495196314668ce4
                  (.leaf 0x5495196314658ce87a92a32c628c719e1f5254658a519633c3ea4a8cb12a3346787d4951953152703f0ba92a32a62a4b19c935254654c529c33886a4a8ca98a5346724d495195314a58ce83a92a32a6294719e175254654c519c33926a4a8ca94a52c6785d495195254670cf0ba92a32662a4e19c4b525464cc549a33926a4a8c998a92c6743d495193315238cf0ba92a3266294d19d0f525464cc519c33a0ea4a8c994a5346787d495193294670cf0b 21)
                  (.leaf 0x549519a314638ce87a92a3345294d19c4b5254668a519c33896a4a8cd14a3346726d49519a294658ce87a92a334528c719e1f52546689519a33a1ea4a8cc98a9381f41d495199315238ce4da92a3326294719d075254664a529c33896a4a8cc94a5346726d495199294a58ce83a92a3325294719e175254664a519c33936a4a8cc92a3386741d4951963152683f0fa92a32c62a4b19c435254658c529a33886a4a8cb18a3386710d495196314668ce49 21))))))))
    (.branch 0x5895159264a70ce2
      (.branch 0x54a5196294658ce8
        (.branch 0x5499259264658ce8
          (.branch 0x549545c2652383f0
            (.branch 0x549525c2662583e8
              (.branch 0x5495259266238ce4
                (.branch 0x54952552662703f0
                  (.leaf 0xa92a4aa4cc4b19c9352549549929633c2aa4a8ce18a9381f12549519c3152683e48a92a33862a4b07d0f5254670c548e0fc2ea4a8ce18a5341f43d49519c314a38ce24a92a338628ce07d075254670c518e33922a4a8ce14a5341f87d49519c294a58ce24a92a338528ce07e175254670a519633922a4a8ce12a3386712549519c254668ce48a92a3384a8cb19d0f52546709518e33c2ea4a8cd18a9341f43d49519a315238ce25 20)
                  (.leaf 0x54952592652703f0aa92a4b24ca4b19c9b52549649929c33896a4a92c9325346726d495259264a58ce86a92a4b24c94719e1552549649919c33936a4a92b1931381f10d4952563262683e48a92a4ac64c4b07d0d5254958c988e0fc3ea4a92b19292c1f855495256324a683f0aa92a4ac6494b19c435254958c919c0fc2aa4a92b19232c6726d4952562a62583f0aa92a4ac4cc4d07e1552549589989633886a4a92b13232c678554952552662703f0a 21))
                (.branch 0x549525a2a62583e8
                  (.leaf 0xa92a4b454c4707e175254968a94960fc2aa4a92d1525341f85549525a2a4a58ce25a92a4b4548ce07e155254968a919633926a4a92d1331341f43549525a266238ce25a92a4b44ca4d07e1552549689949633896a4a92d1325346712d49525a264670ce25a92a4b44c8cd19c9b52549689919633a1aa4a92d13231c678554952592a62703e48a92a4b25494e07e175254964a929633922a4a92c9331381f435495259266238ce4d 20)
                  (.leaf 0x549525c2662383f0aa92a4b84ca4b07e1552549709929a0fc2aa4a92e13252c6712549525c2646703f0aa92a4b84c8cb19c915254968c988e0fa1aa4a92d1929381f12d49525a3252683e4da92a4b464a4b07d0d5254968c948e0fc2ea4a92d1925341f43549525a324a38ce25a92a4b4648ce07d0d5254968c918e33936a4a92d1631341f12549525a2c46683f0fa92a4b4588cb19c495254968a989c0f896a4a92d1531341f24549525a2a62583e86 21)))
              (.branch 0x54954562a4a58ce2
                (.branch 0x549525c3462383e2
                  (.leaf 0xa92a4b868a4b07c495254970d129a0f892a4a92e1a23381f12549525c3446683e48a92a4b8688cb07d0f5254970d118e0fc3ea4a92e19311c1f24549525c3252583e48a92a4b86494e07c495254970c929a0f922a4a92e19252c1f41d49525c324a383f0ba92a4b8648ce07c915254970b18960f892a4a92e16232c1f87d49525c2a62583e48a92a4b85494b07e1752549709989c0f892a4a92e1331341f24549525c2662583e86 20)
                  (.leaf 0x54954562a46703f0aa92a8ac548cb19c9352551589989a0fa1aa4aa2b13311c6710d4954562652683f0aa92a8ac4ca4b19c4352551589929a33886a4aa2b1323386710d495456264668ce49a92a8ac4c8cb19d0d52551589918e33c2aa4aa2a9331381f435495455266238ce49a92a8aa4ca4e07e1552551549949633926a4aa2a9325386710d495455264a68ce49a92a8aa4c94b19d0d52551549928e33c2aa4aa2a9323386724d49525c3462383e24 21))
                (.branch 0x54954592a52703e4
                  (.leaf 0x54954592a4a703e83a92a8b25494719c9152551649949c0fa1aa4aa2c93291c6726d495459264a38ce86a92a8ac64c4707d075255158c949c0f886a4aa2b1929341f2454954563252583e83a92a8ac64a4707e155255158c929a0fa1aa4aa2b19251c6710d4954563246703e86a92a8ac648c719c9b5255158a989c0f886a4aa2b1531341f24d4954562a62583e87a92a8ac54c4707e155255158a94960fc2aa4aa2b1525341f8554954562a4a58ce21 21)
                  (.leaf 0x549545c264a683e86a92a8b84c94719c4952551709919c0fa1aa4aa2e13231c6724549545a3252383e86a92a8b458a4d07c495255168b119a0fa1ea4aa2d16231c6712549545a2a62383e86a92a8b454a4e07c495255168a949a0f926a4aa2d15292c1f43d49545a2a52383f0aa92a8b45494d07d0d5255168a928e33896a4aa2d1523381f43549545a2a4638ce49a92a8b44ca4d07d0d52551689948e33896a4aa2d13231c674354954592a52703e48 21))))
            (.branch 0x54990dc2662683e8
              (.branch 0x54990d63252683f0
                (.branch 0x549545c3252383e4
                  (.leaf 0xa92a8b86494707d075255170b188e0f892a4aa2e16292c1f12549545c2c4a683e24a92a8b8588ce07c495255170b119a0f922a4aa2e16232c1f43d49545c2c46383f0fa92a8b854c4707c915255170a94960f922a4aa2e1525381f12549545c2a4a683e48a92a8b85494b07d075255170a928e0fc2ea4aa2e1523381f24549545c2662383e86a92a8b84ca4e07c4952551709949a0f922a4aa2e13292c1f43549545c2652383f0a 20)
                  (.leaf 0x54990d6325258ce21a9321ac6494d19c435264358c919c33886a4c86b192334672654990d6324658ce86a9321ac648c719e1d5264358a989a0fc3aa4c86b15312c6710d4990d62a4658cf0ea9321ac4cc4d19c4352643589919a33c3aa4c86a9331386710d4990d5266268ce49a9321aa4cc4b19d0d52643549988e33c3aa4c86a93292c678754990d5264a68cf0ea9321aa4c8ce19e1d5255170d148e0f892a4aa2e1a231c1f43d49545c3252383e48 21))
                (.branch 0x54990da2a4638cf0
                  (.leaf 0x54990da265268ce25a9321b44c8cd19d0d5264364a989c0fa0ea4c86c95311c672654990d92a52703f0ba9321b254a4b19c915264364a929c33886a4c86c952534672454990d92a4a58ce83a9321b25494719e175264364a919c33922a4c86c93311c674354990d9265270ce25a9321b24ca4d19c9b52643649949633a1aa4c86c93291c678754990d9264a68ce86a9321b24c8ce19d0d5264358c989a0fa1aa4c86b19311c6710d4990d63252683f0e 21)
                  (.leaf 0x54990dc266238ce24a9321b84ca4d07e1d52643709949633882a4c86e132534671054990dc264670ce20a9321b84c8cd19c9152643709919633a1aa4c86e13231c678754990da3252683e86a9321b464a4719c4b5264368c918e33a1aa4c86d162334671054990da2a62683e86a9321b454c4719c4b5264368a949a0fc3aa4c86d15292c6712d4990da2a4a68ce25a9321b4548ce19c4b5264368a919a33922a4c86d15232c674354990da2a4638cf0e 21)))
              (.branch 0x549915c2a4658ce2
                (.branch 0x54990dc3252703e2
                  (.leaf 0xa9321b864a4d07c995264370c94960fa0ea4c86e19291c1f85d4990dc324a683e83a9321b86494719c495264370c919c0fa0ea4c86e19231c672654990dc2c62683e20a9321b8588cd07e1f5264370b119633882a4c86e1531381f1054990dc2a62683e48a9321b854c4b07d075264370a988e0fc2ea4c86e15292c1f85d4990dc2a4a683f0ba9321b85494b19c415264370a919c0fc2ea4c86e15232c672454990dc2662683e86 20)
                  (.leaf 0x549915c264668ce20a9322b4548cd19c4b5264564a989a0fa0ea4c8ac95311c6712d4991592a52683f0ba9322b254a4b19c435264564a929a33886a4c8ac9523386710d4991592a4668ce48a9322b2548cb19d075264564a918e33c2ea4c8ac9329346712d499159264668ce86a9322ac648cd19c4352645549989a33886a4c8aa932334678754990dc3452683e24a9321b8688cd07d0f5264370d118e33892a4c86e19311c1f41d4990dc3252703e24 21))
                (.branch 0x5499199294658ce8
                  (.leaf 0x5499199294638cf0ba9323324a8cd19d075264658c519a33886a4c8ca98a9341f85d499195315258ce21a93232a6294d19c435264654c519c33886a4c8ca98a3346724d499195314658ce83a93232a628c719e175264654a519633c2ea4c8ca92a3346785d499193315268ce21a932326628cd19d07526464ca519a33c2ea4c8ae1929341f12549915c3246683e83a9322b8648c719c495264570a989a0f882a4c8ae1523341f85d49915c2a4658ce20 21)
                  (.leaf 0x5499259264638cf0ea9324ac64c4d07c435264958c919a0fc3aa4c92b19232c6710d4992552662683f0ea9324aa4cc4b19c4352649549919633c3aa4c8ce18a9341f10549919c3146683e83a932338628c719c495264670a519a0fc2ea4c8ce14a32c6710549919c254668ce20a932334528cd19c4b5264664c549a0fa0ea4c8cc98a91c6712d499199314638ce83a9323325294d19c4b5264664a519c33896a4c8cc94a3346726d499199294658ce83 21)))))
          (.branch 0x54994993152383e8
            (.branch 0x549929c3146703e2
              (.branch 0x5499293314668ce4
                (.branch 0x549925a2a62683e2
                  (.leaf 0xa9324b4548cd07e1d5264968a919633896a4c92d1323346712d4992592a62703e25a9324b254c4d07c915264964a98960fa1aa4c92c95311c1f85d4992592a52583f0ba9324b25494d07e1d5264964a929633886a4c92c9523381f8754992592a4658ce48a9324b24cc4d07d0d52649649988e33896a4c92c9329341f875499259265258ce25a9324b24c94d19c4b52649649919c33896a4c92c9323346726d499259264658ce86 20)
                  (.leaf 0x5499293314658ce86a932526628c719e1d5264a4ca519633c3aa4c94992a3346787549925c3446683e20a9324b864c4707c415264970c94960f882a4c92e1925341f10549925c3246703e20a9324b8648cd07c915264970c91960fa0ea4c92e19231c1f85d49925c2a62583e20a9324b8548cb07e1752649709989a0f882a4c92e1323341f87549925c264658ce20a9324b464a4d07c4b5264968c919a0fa1aa4c92d19231c6712d49925a2a62683e25 21))
                (.branch 0x5499299294a683f0
                  (.leaf 0xa9325325294b19c4b5264a64a519c0fc2ea4c94c94a32c6726d499299254670ce25a9325324a8cd19c9b5264a649519633a0ea4c94c92a31c6785d4992963146683f0fa93252c628cb19c435264a54c54960fc2ea4c94a98a5341f85d499295314a58ce21a93252a628ce07e175264a54c519633926a4c94a92a32c6785d4992933152683f0ea93252662a4b19c435264a4cc529a33896a4c94998a3386712d499293314668ce4d 20)
                  (.leaf 0x549929c3146683e48a932538628cb07d075264a70c518e0fc2ea4c94e14a32c1f85d49929c2546683f0fa9325384a8cb19c415264a68c549a0f896a4c94d18a3341f43d49929a314638ce25a932534528cd07e1f5264a68a519633896a4c94d12a3346712d4992993152703e25a93253262a4d07c9b5264a64c54960fa0ea4c94c98a91c1f85d499299314a683e83a9325326294719c4b5264a64c519c0fa0ea4c94c98a31c6726d499299294a683f0b 21)))
              (.branch 0x549945c2a4a683e2
                (.branch 0x5499459265238ce2
                  (.leaf 0xa9328b24c8c719d0d5265158c949a0f886a4ca2b1923341f435499456324638ce21a9328ac54c4d07c435265158a919a0fc3aa4ca2b15232c6710d499456264668ce21a9328aa4cc4d07d0d52651549988e33886a4ca2a9329341f875499455265258ce21a9328aa4c94d19c4352651549919c33886a4ca2a9323346724d499455264658ce86a9328aa4c8c719e1d5264a70c54960f882a4c94e18a5341f10549929c3146703e20 20)
                  (.leaf 0x549945c2a46703e24a9328b8548cd07c995265170a91960fa0ea4ca2e15231c1f85d49945c2652683e24a9328b84c8cd07d0d52651709918e33892a4ca2d1529341f12d49945a2a46683e86a9328b4548c719c4b5265164a988e0fa0ea4ca2c9529381f10d4994592a52683e4ca9328b254a4b07d075265164a948e0fc3aa4ca2c9525341f4354994592a4a38ce25a9328b2548ce07d0d5265164a918e33932a4ca2c9329341f435499459265238ce25 21))
                (.branch 0x5499495294a58ce2
                  (.leaf 0x54994952946703f0ba93292a528cb19c9352652549519c33886a4ca4a92a3346724d499495254658ce83a93292a4a8c719e17526524cc549a0fa1aa4ca4998a91c6712d499493314638ce86a9329265294d19c43526524ca519c33886a4ca4994a3346724d499493294658ce86a932926528c719e1d526524c9519a33a1aa4ca2e19291c1f12549945c3246383e83a9328b8588cd07c495265170a988e0f892a4ca2e15292c1f12549945c2a4a683e24 21)
                  (.leaf 0x5499499294a683e83a9329325294719c4b5265264a519c0fa0ea4ca4c94a31c6726d499499254638ce83a93292c62a4d07c435265258c519a0fa1ea4ca4b18a31c6710d4994962946683f0fa93292c528cb19c4352652589519a33886a4ca4a98a9381f10d4994953152683e49a93292a62a4b07d075265254c548e0fc2ea4ca4a98a5341f41d499495314a38ce21a93292a628ce07d075265254c518e33926a4ca4a94a5341f85d499495294a58ce21 21))))
            (.branch 0x54a50d6325238ce4
              (.branch 0x54a32562a4c683f0
                (.branch 0x54a30da2c5438ce2
                  (.leaf 0xa9461b45498719d0d528c358c951c0fa1aa5186b192a1c672654a30d6324c38ce86a9461ac5498e19c49528c358a931a33932a5186b15262c674354a30d62a4c38cf0ea93293862a4707c495265270c518e0fa0ea4ca4e14a5341f12549949c2946703e24a932938528cd07c995265270a51960fa0ea4ca4e14a31c1f85d49949c2546683e87a9329384a8c719c495265268a519a0fa1ea4ca4d14a31c6712d4994993152383e83 20)
                  (.leaf 0x54a32562a4c58ce21a9462b864a8707d0d528c570b151a0f892a518ae1526341f4354a315c2a4c38ce24a9462b25498719d0d528c558c951a0fa1aa518ab192a1c671254a31562a4c68ce24a9461b868a8707d0d528c370b190e0fa1aa5186e162a381f1254a30dc2c54683e4ca9461b858a8b07d0d528c370b150e0fc3aa5186e1626341f4354a30dc2c4c38ce24a9461b85498e07d0d528c370a930e33932a5186d162a341f4354a30da2c5438ce24 21))
                (.branch 0x54a325c3254383e4
                  (.leaf 0x54a325c324c383e86a9464b858c8707c49528c970b15160f892a5192e1626341f1254a325c2a4c703e24a9464b85498d07c99528c970a93160fa1aa5192e15261c1f8754a325a3254383e86a9464b458a8d07c49528c968a931a0fa1aa5192d15261c671254a32592a4c703e86a9464b25498719c99528c958c951c0f892a5192b192a341f2654a32563254583e86a9464ac64a8707e1d528c958c931a0fa1aa5192b19261c671254a32562a4c683f0e 21)
                  (.leaf 0x54a50d6324a38ce83a94a1ac54c4e07d075294358a988e33932a5286b1529381f8554a50d62a5258ce4ca94a1ac5494e19c495294358a929a33926a5286b15252c6743d4a50d62a4a38cf0aa94a1ac548ce19c9352943589988e33a0aa5286b1329386710d4a50d6265268ce49a94a1ac4ca4b19d0552943589948e33c2aa5286b132534674154a50d6264670ce82a94a1aa4ca4e19c9352943549929c33a0aa5192e1a2a1c1f1254a325c3254383e4c 21)))
              (.branch 0x54a51562a6238ce2
                (.branch 0x54a50dc2c52583e8
                  (.leaf 0xa94a1b858a4707e1f5294370b129a0fa1ea5286e16251c671254a50dc2c46703e87a94a1b8588c719c995294370a949c0f932a5286e1525381f41d4a50dc2a4a38ce4ca94a1b84ca4e07d0552943709948e33932a5286e13251c674154a50da2c52683e87a94a1b458a4719c495294368b118e33a1ea5286d1529381f43d4a50da2a5238ce4ca94a1b45494719d0f52943689948e33a0aa5286b1929381f41d4a50d6325238ce4c 20)
                  (.leaf 0x54a51562a52683f0ea94a2ac54a4b19c495294558a929a33886a528ab1523386710d4a51562a4668ce4ca94a2ac548cb19d075294558a918e33c3aa528ab1329346710d4a5156264668ce86a94a2aa4cc4719d0d52945549949c33886a528aa9329346724d4a5155265258ce86a94a2aa4ca4719e1d52945549929a33a1aa528aa932338674354a50dc3452383e87a94a1b858c4707d0f5294370b149c0f892a5286e1629341f2654a50dc2c52583e87 21))
                (.branch 0x54a515c2a52683e4
                  (.leaf 0x54a515c2a52583e83a94a2b854a4707e175294570a929a0fa0ea528ae15251c671254a515c2a46703e83a94a2b8548c719c9952945709949a0fa1aa528ae13291c671254a515c264638ce86a94a2b454a4d07d0f5294568a948e33892a528ad15231c6743d4a51592a52703e83a94a2b254a4719c995294564a928e33a0ea528ac93291c674354a51563252683e83a94a2ac64a4719c495294558c918e33a0ea528ab1531341f43d4a51562a6238ce24 21)
                  (.leaf 0x54a5196294638cf0fa94a32c4a8cd19d0f5294654c549c0fa0ea528ca98a91c672654a5195314a38ce83a94a32a5294e19c435294654a529a33926a528ca94a52c6741d4a5195294a38cf0ba94a32a528ce19c9352946549519c33a0ea528c998a91c6741d4a5193294a68ce87a94a326528ce19d075294570c948e0fa0ea528ae1629341f1254a515c2c46683e87a94a2b8588c719c495294570a988e0fa0ea528ae1529381f1254a515c2a52683e4c 21))))))
        (.branch 0x588d1592a62703e8
          (.branch 0x54a545c2652383e8
            (.branch 0x54a525c2a46703e4
              (.branch 0x54a52562a62703e2
                (.branch 0x54a5255265258ce4
                  (.leaf 0xa94a4aa4c94e19c4352949549929a33926a5292a93252c674154a5255264a38cf0aa94a4aa4c8ce19c935294670c548e0fa0ea528ce14a5341f43d4a519c294a38ce24a94a338528ce07d075294670a518e33932a528ce12a31c6741d4a519a294638ce87a94a3325294719d075294658c549a0fa1ea528cb18a91c671254a5196314638ce87a94a32c5294d19c435294658a519c33886a528cb14a3346724d4a5196294658ce87 20)
                  (.leaf 0x54a52562a62683e49a94a4ac54c4b07d075294958a988e0fc2aa5292b15292c1f8554a52562a4a683f0ea94a4ac5494b19c435294958a919c0fc2aa5292b15232c6724d4a52562662683e86a94a4ac4cc4719c4352949589949a0fc3aa5292b13292c6710d4a5256264a68ce21a94a4ac4c8ce19c4352949589919a33926a5292b13232c674354a5256264638cf0ea94a4aa4cc4e07d0552949549988e33926a5292a9329381f8554a5255265258ce49 21))
                (.branch 0x54a525a2a46703e8
                  (.leaf 0xa94a4b4548c719c9952949689949a0fa1aa5292d13291c6712d4a525a264638ce86a94a4b254a4e07c995294964a929c0fa0ea5292c95251c672654a52592652703e82a94a4b24ca4719c9b52949649928e33a0aa5292b19311c1f41d4a52563252703e24a94a4ac64a4d07c995294958c94960fa0ea5292b19291c1f8754a5256324a683e83a94a4ac6494719c495294958c919c0fa0ea5292b19231c672654a52562a62703e21 20)
                  (.leaf 0x54a525c2662383e82a94a4b84ca4e07c4952949709949a0f932a5292e13292c1f4154a525c2652383f0aa94a4b84c94d07d0d52949709928e33892a5292e1323381f4154a525c264638ce4ca94a4b464a4707d055294968b149a0f892a5292d1623341f43d4a525a2c4638ce24a94a4b454c4707d0f5294968a949c0f892a5292d1529341f2654a525a2a52583e87a94a4b454a4707e155294968a929a0fa1ea5292d15251c671254a525a2a46703e87 21)))
              (.branch 0x54a5296314638ce4
                (.branch 0x54a5293294a38cf0
                  (.leaf 0xa94a526528ce19c935294a4c9519c33a0aa5292e1a291c1f1254a525c3446383e87a94a4b864a4707c995294970c928e0fa0ea5292e16311c1f1254a525c2c52583e24a94a4b85894d07c495294970b119c0f892a5292e1623341f2654a525c2c46583e87a94a4b8588c707e1f5294970a988e0f932a5292e15292c1f2654a525c2a4a703e24a94a4b85494d07c995294970a92960fa0ea5292e15251c1f85d4a525c2a46703e4c 20)
                  (.leaf 0x54a5296294a683f0fa94a52c5294b19c435294a58a519c0fc3ea5294b14a32c6724d4a5296254670ce21a94a52c4a8cd19c935294a589519633a1ea5294b12a31c6787d4a52953152703e49a94a52a6294e07d075294a54c528e33926a5294a94a5381f85d4a5295294a58ce49a94a52a4a8ce19c935294a4cc549c0fa0aa5294998a91c6726d4a5293314a38ce82a94a5265294e19c435294a4ca529a33926a5294994a52c674154a5293294a38cf0a 21))
                (.branch 0x54a529c294a683e4
                  (.leaf 0x54a529c294a583e87a94a5385294707e1f5294a70a519c0f932a5294e12a3381f41d4a529c254638ce4ca94a53462a4707d0f5294a68a529a0fa1ea5294d14a51c6712d4a529a2946703e87a94a534528c719c9b5294a689518e33a1ea5294c94a5381f41d4a5299294a38ce4da94a52c62a4e07c435294a58c549a0f926a5294b18a92c1f43d4a52963152383f0fa94a52c6294d07d0f5294a58c528e33886a5294b18a3381f43d4a5296314638ce49 21)
                  (.leaf 0x54a545a2a52383e87a94a8ac64a4707d075295158a988e0fa0ea52a2b1529381f10d4a54562a52683e49a94a8ac54a4b07d075295158a948e0fc2aa52a2b1525341f43d4a54562a4a38ce21a94a8ac548ce07d075295158a918e33926a52a2b1329341f4354a5456265238ce21a94a8ac4c8c719d0d52951549949c0fa0aa52a2a93291c6724d4a5455264a38ce82a94a53862a4707c995294a70c528e0fa1ea5294e14a5381f1254a529c294a683e4c 21))))
            (.branch 0x588d0da2a6238ce4
              (.branch 0x588b0dc3454683e4
                (.branch 0x588b0da2c6438ce2
                  (.leaf 0xb1161b458a8d07e1d622c368b151633886c4586d1626346710d88b0da2a4c70ce25b1161b45498d19c93622c368a931633a1ac4586d15261c6785588b0d92a4c70ce49b1161ac64a8e07e15622c358c951633926c4586b1926386710d88b0d6324c68ce4db1161ac6498b19d05622c358c930e33c3ac4586b15262c678554a545c2c52383e24a94a8b8588c707d0f5295170a948e0f932a52a2e15251c1f41d4a545c2652383e82 20)
                  (.leaf 0x588b0dc3454583e86b1161b868a8707e15622c370d131a0fa1ac4586e1a261c6712588b0dc3254703e48b1161b86498e07d05622c370c930e33932c4586e1632381f10588b0dc2c64683e4cb1161b858c8b07d05622c370b190e0fc3ac4586e162a2c1f85588b0dc2c4c683f0eb1161b85898b19c41622c370a931c0fc2ac4586e15262c6724588b0da3254703e82b1161b464a8719c9b622c368c930e33a0ac4586d1632341f43588b0da2c6438ce25 21))
                (.branch 0x588d0d6325258ce4
                  (.leaf 0x588d0d6324a70ce21b11a1ac6494d19c9b6234358c929633a0ec4686b19251c6787d88d0d6324670ce4db11a1ac54c4e07e176234358a989633926c4686b15252c6787d88d0d6266270ce21b11a1ac4cc4d19c9362343589989633a0ac4686b13311c6785588d0d6265258cf0ab11a1ac4c94d19e1562343589919c33c2ac4686a9331386724d88d0d5264a70cf0ab1161b868c8707d05622c370d161a0f882c4586e1a2a381f12588b0dc3454683e48 21)
                  (.leaf 0x588d0da2a52703f0bb11a1b454a4b19c936234368a929c33896c4686d1525346724d88d0da2a4a58ce87b11a1b45494719e176234368a919c33926c4686d13311c6741588d0da265270ce25b11a1b44ca4d19c9b62343689949633a0ac4686d13291c6785588d0da264a68ce82b11a1b44c8ce19d056234364a929c33926c4686c9329386726d88d0d9264a70ce82b11a1ac64c4e07d076234358c988e33936c4686b1929381f87d88d0d6325258ce4d 21)))
              (.branch 0x588d0dc344a683e8
                (.branch 0x588d0dc2652703f0
                  (.leaf 0xb11a1b84ca4b19c9162343709929c33882c4686e1325346724d88d0dc264a58ce82b11a1b84c94719e1562343709919c33922c4686d1929381f41d88d0da325238ce4db11a1b46494719d0f6234368b189a0fa1ec4686d16311c6712d88d0da2c52683f0fb11a1b458a4b19c436234368b129a33886c4686d1623386710d88d0da2c4668ce49b11a1b4588cb19d0f6234368b118e33c3ec4686d1531381f43d88d0da2a6238ce49 20)
                  (.leaf 0x588d0dc344a38ce24b11a1b8688ce07d0f6234370d118e33932c4686e1929381f26588d0dc324a703e83b11a1b86494719c996234370b189c0f882c4686e1631341f24588d0dc2c62583e87b11a1b858c4707e1f6234370b14960fc3ec4686e1625341f87d88d0dc2c4a58ce20b11a1b8588ce07e1f6234370b119633922c4686e1531381f24588d0dc2a4a703f0bb11a1b85494b19c9162343709989c0fa0ec4686e13311c6726588d0dc2652703f0b 21))
                (.branch 0x588d156324670ce2
                  (.leaf 0x588d156324668ce4db11a2ac648cb19d076234558c918e33c3ec468ab1531341f87d88d1562a6258ce21b11a2ac548cb19e1762345589989a33886c468ab1323346787588d155266270ce21b11a2aa4cc4d19c9362345549989633a1ac468aa93311c6787588d155265258cf0eb11a2aa4c94d19e1d62345549919c33c3ac4686e1a311c1f43d88d0dc3452703e24b11a1b868a4d07c996234370d14960fa1ec4686e1a291c1f87d88d0dc344a683e87 21)
                  (.leaf 0x588d1592a6238ce4db11a2b254a4e07e176234564a949633926c468ac9525386710d88d1592a4a68ce49b11a2b25494b19d076234564a928e33c2ec468ac9523386724d88d159266238ce86b11a2b24ca4e19c4b62345649949a33936c468ac93292c6743588d159265238cf0eb11a2b24c94d19d0d62345649919c33a1ac468ab1931341f41d88d156326238ce21b11a2ac64a4d07e1f6234558c949633886c468ab1925346710d88d156324670ce21 21)))))
          (.branch 0x588d4563252383f0
            (.branch 0x588d25a265258ce2
              (.branch 0x588d15c3252383f0
                (.branch 0x588d15c264a68ce2
                  (.leaf 0xb11a2b84c8ce19c4362345709919a33922c468ae13232c6741d88d15c264638cf0bb11a2b464a4d07d0f6234568c948e33896c468ad19231c6741d88d15a2c4668ce21b11a2b454c4d07d0f6234568a988e33896c468ad1529341f85d88d15a2a5258ce25b11a2b45494d19c4b6234568a919c33896c468ad1523346724d88d15a2a4658ce87b11a2b4548c719e1762345689949a33896c468ad1323346743588d1592a62703e83 20)
                  (.leaf 0x588d15c324a683e83b11a2b86494719c496234570c919c0fa0ec468ae19231c6726588d15c2c62683e20b11a2b8588cd07e1f6234570b119633882c468ae1531381f10588d15c2a62683e48b11a2b854c4b07d076234570a988e0fc2ec468ae15292c1f85d88d15c2a4a683f0bb11a2b85494b19c416234570a919c0fc2ec468ae15232c6724588d15c2662683e87b11a2b84cc4719c4962345709949a0fc3ec468ae13292c6710588d15c264a68ce20 21))
                (.branch 0x588d2563262383f0
                  (.leaf 0xb11a4ac64a4b07e1f6234958c929a0fc3ec4692b19252c6710d88d2563246703f0fb11a4ac648cb19c9b6234958a98960fc2ec4692b1331341f87588d256266258ce21b11a4ac4c8cb19e1d62349549989c0fc2ac4692a93312c6724d88d255264a58cf0ab11a2b868a4d07c496234570d119a0fa1ec468ae1a231c6712588d15c3262383e83b11a2b864a4e07c496234570c949a0f932c468ae19292c1f41d88d15c3252383f0b 20)
                  (.leaf 0x588d25a264a68ce25b11a4b44c8ce19c4b62349689919a33936c4692d13232c6743588d25a264638cf0eb11a4b254c4e07c9b6234964a929c0fc2ec4692c95252c6724d88d2592662703e82b11a4b24cc4719c9b62349649949c0fc2ac4692c93292c6726d88d259264a70ce25b11a4b24c94d19c9b62349649929633a0ac4692c93251c6785588d259264670ce4db11a4ac64c4e07c436234958c989a0f936c4692b19312c1f41d88d2563262383f0f 21)))
              (.branch 0x588d25c324a683e4
                (.branch 0x588d25a3252383f0
                  (.leaf 0xb11a4b46494d07d0f6234968c928e33896c4692d1923381f41d88d25a324638ce4db11a4b458c4d07c4b6234968b119a0fc3ec4692d16232c6710d88d25a2a62703e25b11a4b454c4d07c936234968a98960fa1ec4692d15311c1f85d88d25a2a52583f0bb11a4b45494d07e176234968a929633896c4692d1523381f85d88d25a2a4658ce49b11a4b44cc4d07d0d62349689988e33896c4692d1329341f87588d25a265258ce25 20)
                  (.leaf 0x588d25c324a583e83b11a4b86494707e176234970c919c0f922c4692e16312c1f10588d25c2c46583f0fb11a4b854c4b07c916234970a92960fc2ec4692e1331381f10588d25c2662683e48b11a4b84cc4b07d0562349709988e0fc2ec4692e13292c1f85588d25c264a683f0eb11a4b84c94b19c4362349709919c0fc2ac4692e13232c6724d88d25a3262383e83b11a4b464a4e07c4b6234968c949a0f936c4692d19292c1f41d88d25a3252383f0b 21))
                (.branch 0x588d456264658ce8
                  (.leaf 0x588d456264638cf0eb11a8aa4cc4e07d0562351549988e33926c46a2a9329381f85588d455265258ce49b11a8aa4c94e19c4362351549929a33926c46a2a93252c6741588d455264a38cf0ab11a8aa4c8ce19c936234970d188e0f882c4692e1a292c1f10588d25c344a683e20b11a4b8688ce07c416234970d119a0f922c4692e1a232c1f43d88d25c3446383f0fb11a4b864c4707c916234970c94960f922c4692e1925381f10588d25c324a683e48 21)
                  (.leaf 0x588d456324a683e83b11a8ac6494719c436235158c919c0fa0ec46a2b19231c6726d88d4562a62703e21b11a8ac54c4d07c936235158a98960fa0ec46a2b15311c1f85d88d4562a52583f0bb11a8ac5494d07e1f6235158a929633886c46a2b1523381f85d88d4562a4658ce49b11a8ac4cc4d07d0d62351589988e33886c46a2b1329341f87588d456265258ce21b11a8ac4c94d19c4362351589919c33886c46a2b1323346724d88d456264658ce86 21))))
            (.branch 0x589315a2a4c58ce2
              (.branch 0x588d45c2a52583e4
                (.branch 0x588d45a2a52683e4
                  (.leaf 0xb11a8b454a4b07d0f6235168a948e0fc2ec46a2d1525341f43d88d45a2a4a38ce25b11a8b4548ce07d0f6235168a918e33926c46a2d1329341f43588d45a265238ce25b11a8b44c8c719d0d6235164a949c0f926c46a2c9525381f41d88d4592a4a38ce4db11a8b24ca4e07d0562351649948e33936c46a2c93251c6741588d4563262383e83b11a8ac64a4e07c436235158c949a0f936c46a2b19292c1f41d88d4563252383f0f 20)
                  (.leaf 0x588d45c2a4a703e24b11a8b85494d07c996235170a92960fa0ec46a2e15251c1f85d88d45c2a46703e4cb11a8b84cc4707d0562351709949c0f886c46a2e1329341f24d88d45c2652583e83b11a8b84ca4707e1562351709929a0fa1ac46a2e13251c6712d88d45c2646703e82b11a8b84c8c719c9b6235168c948e0fa0ec46a2d1629341f10d88d45a2c46683e87b11a8b4588c719c4b6235168a988e0fa1ec46a2d1529381f12d88d45a2a52683e49 21))
                (.branch 0x58930da2c64583e8
                  (.leaf 0x58930da2c64383f0ab1261b458a8b07e15624c368b131a0fc2ac4986d16262c6710d8930da2a4c703f0ab1261b45498b19c93624c358c931c0fc2ac4986b19262c6726d88d45c3452383e24b11a8b8688c707d0f6235170c948e0f932c46a2e19251c1f41d88d45c2c62383e24b11a8b858a4b07c496235170b129a0f892c46a2e1623381f12588d45c2c46683e4cb11a8b8588cb07d0f6235170b118e0fc3ec46a2e15311c1f26588d45c2a52583e4c 21)
                  (.leaf 0x58931592a4c703f0eb1262b25498b19c93624c558c95160fc3ac498ab1926341f875893156324c58ce21b1261b868c8707c91624c370d16160f882c4986e1a2a2c1f2458930dc344c703e20b1261b86898d07c91624c370d13160fa0ac4986e1a261c1f8558930dc324c703e48b1261b858c8b07c91624c370b13160fc2ac4986d192a381f26d8930da324c703e82b1261b46498719c9b624c368b191c0f896c4986d1632341f26d8930da2c64583e82 21)))
              (.branch 0x58950da2c4a683f0
                (.branch 0x58950d6266258ce4
                  (.leaf 0xb12a1ac4c94b19e15624c570d190e0f882c498ae1a2a2c1f10589315c344c683e20b1262b864a8b07c91624c570c931c0f882c498ae1926341f24589315c324c583e86b1262b86498707e1d624c570b19160f882c498ae15262c1f87589315a3254703e25b1262b464a8d07c9b624c568c95160fa1ac498ad192a1c1f87589315a324c683e86b1262b46498719c4b624c568b191a0f896c498ad1526341f87589315a2a4c58ce25 20)
                  (.leaf 0x58950da2c4a58ce21b12a1b4588ce07e156254368b119633926c4a86d1531381f24d8950da2a4a703f0ab12a1b45494b19c9362543689989c0fa0ac4a86d13311c6726d8950da2652703f0ab12a1b44ca4b19c9b62543689929c33896c4a86d1325346726d8950da264a58ce82b12a1b44c94719e1562543689919c33936c4a86c9325386726d8950d63262703e4db12a1ac6494e07e156254358c929633936c4a86b1331381f8558950d6266258ce49 21))
                (.branch 0x58950dc3462383e4
                  (.leaf 0x58950dc3452583e48b12a1b86894e07c416254370d129a0f936c4a86e1a252c1f4158950dc344a383f0fb12a1b8688ce07c9b6254370c929c0f936c4a86e16312c1f2458950dc2c4a583f0ab12a1b84cc4e07c9b62543709929c0fc2ac4a86e13252c6724d8950da3252703e4db12a1b46494e07d056254368c928e33936c4a86d1631381f12d8950da2c62683e4db12a1b458c4b07d056254368b188e0fc2ac4a86d16292c1f8558950da2c4a683f0a 21)
                  (.leaf 0x5895159264a68ce4db12a2b24c94b19d0562545649928e33c2ac4a8ac9323386726d8951563262703e21b12a2ac64c4d07c9b6254558c98960fa0ac4a8ab19311c1f8558951563252583f0ab12a2ac6494d07e156254558c929633886c4a8ab1923381f855895156324658ce4db12a2ac54c4b07e1562545589989a0fc2ac4a8ab13312c6710d895156264658cf0ab12a2aa4cc4e07e1562545549989633926c4a8aa93252c678558950dc3462383e4d 21)))))))
      (.branch 0x58a50da2c52583e8
        (.branch 0x589915c3246703e2
          (.branch 0x5895459264a38ce4
            (.branch 0x5895199254670ce4
              (.branch 0x589515c264a683f0
                (.branch 0x589515a2a4a683f0
                  (.leaf 0xb12a2b45494b19c4b6254568a919c0fc2ac4a8ad15232c6724d89515a2662683e82b12a2b44cc4719c4b62545689949a0fc2ac4a8ad13292c6712d89515a264a68ce25b12a2b44c8ce19c4b62545689919a33936c4a8ad13232c6741589515a264638cf0ab12a2b254c4e07c9b6254564a929c0fc2ac4a8ac95252c6724d8951592662703e82b12a2b24cc4719c9b62545649949c0fc2ac4a8ac93292c6726d895159264a70ce25 20)
                  (.leaf 0x589515c264a58ce21b12a2b84c8ce07e1562545709919633926c4a8ad19311c1f41589515a3252703e25b12a2b464a4d07c9b6254568c94960fa0ac4a8ad19291c1f85589515a324a683e82b12a2b46494719c4b6254568c919c0fa0ac4a8ad19231c6726d89515a2c62683e25b12a2b4588cd07e156254568b119633886c4a8ad1531381f12d89515a2a62683e49b12a2b454c4b07d056254568a988e0fc2ac4a8ad15292c1f85589515a2a4a683f0a 21))
                (.branch 0x589515c3446703e2
                  (.leaf 0xb12a2b8688cd07c9b6254570d11960fa0ac4a8ae1a231c1f87d89515c3262383e48b12a2b864a4b07c916254570c929c0f882c4a8ae1925341f24589515c324a583e82b12a2b86494707e176254570c919c0f922c4a8ae16312c1f10589515c2c46583f0ab12a2b854c4b07c916254570a92960fc2ac4a8ae1331381f12d89515c2662683e4db12a2b84cc4b07d0562545709988e0fc2ac4a8ae13292c1f85589515c264a683f0a 20)
                  (.leaf 0x58951963152583f0fb12a32c6294d07e1f6254658c529633886c4a8cb18a3381f87d895196314658ce49b12a32c4a8cb19e1f6254654c529c0fc2ec4a8ca98a52c6724d8951933152703f0bb12a32662a4b19c93625464cc529c33896c4a8c998a5346726d895193314a58ce87b12a3266294719e1f625464cc519c33936c4a8c994a52c6787d895193254670cf0ab12a2b868c4707c416254570d14960f882c4a8ae1a25341f10589515c3446703e20 21)))
              (.branch 0x589525a2652583f0
                (.branch 0x589519a3152683e4
                  (.leaf 0xb12a33462a4b07d0f6254668c548e0fc3ec4a8cd18a5341f43d89519a314a38ce25b12a334628ce07d0f6254668c518e33936c4a8cd14a5341f87d89519a294a58ce25b12a334528ce07e1f6254668a519633936c4a8cd12a3386712d89519a254668ce4db12a3344a8cb19d0f62546689518e33c3ec4a8cc98a9381f26d895199314a703e83b12a3326294719c9b6254664a529c0fc2ec4a8cc94a52c6726d895199254670ce4d 20)
                  (.leaf 0x589525a264a683f0ab12a4b44c94b19c4b62549689919c0fc2ac4a92d13232c6726d8952592662703e4db12a4b24c94e07e1562549649929633936c4a92b19312c1f26d895256324a583f0ab12a4ac4cc4b07e156254670c54960f922c4a8ce18a5381f12d89519c314a683e4db12a3386294b07d0f6254670c528e0fc3ec4a8ce18a3381f26d89519c294a583f0fb12a3384a8ce07e1762546709519633926c4a8cd18a9381f12d89519a3152683e4d 21))
                (.branch 0x5895455264a58ce4
                  (.leaf 0x589525c344a583e20b12a4b8688cb07c9b6254970c92960f936c4a92e13312c1f26d89525c264a583f0ab12a4b464c4707c9b6254968c94960f936c4a92d1925381f12d89525a324a683e4db12a4b46494b07d056254968c928e0fc2ac4a92d1923381f26d89525a2c62583e25b12a4b4588cb07e156254968a98960f926c4a92d15252c1f85589525a2662703e25b12a4b44cc4d07c9b6254968998960fa0ac4a92d13311c1f85589525a2652583f0a 21)
                  (.leaf 0x58954563262383e4db12a8ac64a4b07c9b6255158c929c0f886c4aa2b1925341f26d895456324a583e82b12a8ac6494707e156255158c919c0f936c4aa2b15312c1f24d8954562a4a583f0ab12a8ac4cc4e07c4362551589989a0f926c4aa2b13312c1f4158954562662383f0ab12a8ac4ca4b07e1562551589929a0fc2ac4aa2b13252c6710d8954562646703f0ab12a8ac4c8cb19c9362551549989c0f926c4aa2a9325381f855895455264a58ce49 21))))
            (.branch 0x58990da2a52583f0
              (.branch 0x589545c344a383e2
                (.branch 0x589545a2c46383f0
                  (.leaf 0xb12a8b454c4707c936255168a94960f926c4aa2d1525381f12d89545a2a4a683e49b12a8b45494b07d056255168a928e0fc2ac4aa2d1523381f24d89545a2662383e82b12a8b44ca4e07c4b62551689949a0f936c4aa2d13292c1f41589545a2652383f0ab12a8b44c94d07d0562551689928e33896c4aa2d1323381f41589545a264638ce4db12a8b25494e07c9362551649949c0f936c4aa2c9325381f415895459264a38ce4d 20)
                  (.leaf 0x589545c3446383e4db12a8b86494707c9b6255170b12960f886c4aa2e16232c1f24d89545c2a4a583e49b12a8b84cc4707c9b6255170994960f926c4aa2e1325381f10d89545c264a683e49b12a8b84c94b07d0562551709928e0fc2ac4aa2e1323381f24d89545a3252383e4db12a8b46494707d056255168b188e0f896c4aa2d16292c1f10d89545a2c4a683e21b12a8b4588ce07c436255168b119a0f926c4aa2d16232c1f41589545a2c46383f0a 21))
                (.branch 0x58990d9264a70ce2
                  (.leaf 0x58990d9264a68ce4db1321b24c94b19d0d62643649928e33c3ac4c86c9323386726d8990d63262703e21b1321ac64c4d07c9b6264358c98960fa1ac4c86b19311c1f8758990d63252583f0eb1321ac6494d07e1d6264358c929633886c4c86b1923381f8758990d6324658ce4db1321ac54c4b07e1d62643589989a0fc3ac4c86b13312c6710d8990d6264658cf0eb1321aa4cc4e07e1d62643549989633926c4c86a93252c6787589545c344a383e25 21)
                  (.leaf 0x58990da2a4a683f0eb1321b45494b19c4b6264368a919c0fc3ac4c86d15232c6724d8990da2662683e86b1321b44cc4719c4b62643689949a0fc3ac4c86d13292c6712d8990da264a68ce25b1321b44c8ce19c4b62643689919a33936c4c86d13232c674358990da264638cf0eb1321b254c4e07c9b6264364a929c0fc3ac4c86c95252c6724d8990d92662703e86b1321b24cc4719c9b62643649949c0fc3ac4c86c93292c6726d8990d9264a70ce25 21)))
              (.branch 0x58990dc344a683e2
                (.branch 0x58990dc264a683f0
                  (.leaf 0xb1321b84c94b19c4362643709919c0fc3ac4c86e13232c6724d8990da3262383e86b1321b464a4e07c4b6264368c949a0f936c4c86d19292c1f4358990da3252383f0eb1321b46494d07d0d6264368c928e33896c4c86d1923381f4358990da324638ce4db1321b458c4d07c4b6264368b119a0fc3ac4c86d16232c6710d8990da2a62703e25b1321b454c4d07c936264368a98960fa1ac4c86d15311c1f8758990da2a52583f0e 20)
                  (.leaf 0x58990dc3446703e20b1321b8688cd07c916264370d11960fa1ac4c86e1a231c1f87d8990dc3262383e48b1321b864a4b07c916264370c929c0f896c4c86e1925341f2458990dc324a583e86b1321b86494707e176264370c919c0f922c4c86e16312c1f1058990dc2c46583f0eb1321b854c4b07c916264370a92960fc2ec4c86e1331381f12d8990dc2662683e4db1321b84cc4b07d0d62643709988e0fc3ac4c86e13292c1f8758990dc264a683f0e 21))
                (.branch 0x58991592a4a683f0
                  (.leaf 0x58991592a4a58ce21b1322b2548ce07e1d6264564a919633926c4c8ac9331341f435899159266238ce25b1322b24ca4d07e1d62645649949633896c4c8ac9325346712d899159264670ce25b1322b24c8cd19c9b62645649919633a1ac4c8ac93231c678758991563262683e21b1322ac648cd07e1d6264558c919633886c4c8aa9331341f875899155266258ce21b1322aa4c8cb19e1d6264370d188e0f882c4c86e1a292c1f1058990dc344a683e20 21)
                  (.leaf 0x589915c3246683e48b1322b8648cb07d0d6264570c918e0fc2ec4c8ae15312c1f10589915c2a46583f0bb1322b84cc4d07c4b62645709919a0fc3ac4c8ae13232c6710d89915a3252683e25b1322b4648cd07d0d6264568c918e33896c4c8ad1531341f12d89915a2a46683f0eb1322b4548cb19c4b62645689919a33896c4c8ac9531381f12d8991592a62683e4db1322b254c4b07d0d6264564a988e0fc3ac4c8ac95292c1f8758991592a4a683f0e 21)))))
          (.branch 0x589945c2646683e4
            (.branch 0x589925c324a583e2
              (.branch 0x589919a314638ce2
                (.branch 0x5899196314658ce2
                  (.leaf 0xb13232a62a4b07e176264654c529a0fc2ec4c8ca98a52c6710d8991953146703f0bb13232a628cb19c9362646549519633c2ec4c8c998a9341f87d899193315258ce21b1323266294d19c4b626464cc519c33896c4c8c998a3346726d899193314658ce83b132326628c719e17626464ca519633c2ec4c8c992a3346787589915c3446683e25b1322b864c4707c4b6264570c94960f882c4c8ae1925341f12d89915c3246703e25 20)
                  (.leaf 0x589919a2946683f0fb132334528cb19c4b62646689519a33896c4c8cc98a9381f12d8991993152683e4db13233262a4b07d076264664c548e0fc2ec4c8cc98a5341f41d899199314a38ce25b132332628ce07d076264664c518e33936c4c8cc94a5341f85d899199294a58ce25b132332528ce07e176264664a519633936c4c8cc92a3386712d899199254668ce4db1323324a8cb19d0762646649518e33c2ec4c8cb18a3341f87d899196314658ce21 21))
                (.branch 0x58992592662383f0
                  (.leaf 0xb1324b24ca4b07e1d62649649929a0fc3ac4c92c93252c6712d8992592646703f0eb1324b24c8cb19c9b6264958c98960f886c4c92b19232c1f8758992552662583f0eb13233862a4b07c416264670c529a0f896c4c8ce18a3381f12d89919c3146683e4db132338628cb07d076264670c518e0fc2ec4c8ce14a32c1f85d89919c2546683f0fb1323384a8cb19c436264668c549a0f896c4c8cd18a3341f43d89919a314638ce25 20)
                  (.leaf 0x589925c3246583e48b1324b84cc4b07c4b6264970991960fc3ac4c92d19311c1f12d89925a3252583e25b1324b46494d07c4b6264968c919c0f896c4c92d1923341f26d89925a3246583e86b1324b4648c707e1d6264968a98960f896c4c92d15232c1f87589925a2662683e25b1324b44c8cd07e1d62649689919633896c4c92c95312c1f26d8992592a4a583f0eb1324b24cc4e07c4b62649649989a0f936c4c92c93312c1f4358992592662383f0e 21)))
              (.branch 0x58994562646683f0
                (.branch 0x589929a2546683f0
                  (.leaf 0xb1325344a8cb19c4b6264a64c54960f936c4c94c98a5381f12d899299314a683e4db1325326294b07d076264a64c528e0fc2ec4c94c98a3381f26d899299294a583f0bb1325324a8ce07e176264a649519633936c4c94b18a32c1f87d899295314a583f0bb13252662a4b07e156264a4cc529a0fc3ac4c94998a52c6712d8992933146703f0ab132526628cb19c9b6264a4c9519633c2ac4c92e1a232c1f12d89925c324a583e25 20)
                  (.leaf 0x5899456264658ce21b1328aa4cc4e07c4362651549989a0f926c4ca2a93312c1f4358994552662383f0eb1328aa4ca4b07e1d62651549929a0fc3ac4ca2a93252c6710d8994552646703f0eb1328aa4c8cb19c936264a70c52960f896c4c94e18a32c1f26d89929c2546583f0bb13253462a4b07c4b6264a68c529a0f896c4c94d18a3381f12d89929a3146683e4db132534628cb07d0f6264a68c518e0fc3ec4c94d14a32c1f87d89929a2546683f0f 21))
                (.branch 0x58994592a4a383f0
                  (.leaf 0x58994592a46703e49b1328b24cc4707d0d62651649949c0f896c4ca2c9329341f26d8994592652583e86b1328b24ca4707e1d62651649929a0fa1ac4ca2c93251c6712d8994592646703e86b1328b24c8c719c9b6265158c988e0f886c4ca2b19292c1f10d899456324a683e21b1328ac648ce07c436265158c919a0f936c4ca2b19232c1f4358994563246383f0eb1328ac54c4b07c436265158a91960fc3ac4ca2b1331341f10d8994562646683f0e 21)
                  (.leaf 0x589945c2646583e86b1328b84c8c707e1d6265168c948e0f896c4ca2d19231c1f43589945a2c46683e21b1328b454c4707c4b6265168a94960f896c4ca2d1525341f12d89945a2a46703e25b1328b4548cd07c936265168a91960fa1ac4ca2d15231c1f87589945a2652683e25b1328b44c8cd07d0d62651689918e33896c4ca2c95311c1f26d8994592a52583e49b1328b25494e07c436265164a929a0f926c4ca2c95252c1f4358994592a4a383f0e 21))))
            (.branch 0x58a30da2c54703e2
              (.branch 0x58994963146683e4
                (.branch 0x58994933146703e8
                  (.leaf 0xb132926628c719c9b626524ca529a0fc3ac4ca4994a52c6710d8994932946703f0eb132926528cb19c93626524c9519c33886c4ca4992a3346726d899493254658ce82b1329264a8c719e1d6265170d118e0f896c4ca2e19251c1f12d89945c3246383e4db1328b8588cb07c436265170a92960f886c4ca2e15232c1f24d89945c2662383e25b1328b84ca4b07c4362651709929a0f886c4ca2e1323381f10d89945c2646683e49 20)
                  (.leaf 0x58994963146583e87b13292c628c707e1f6265258a51960fc3ec4ca4b12a3341f87d899496254658ce21b13292a62a4b07c936265254c529c0f886c4ca4a98a5341f24d899495314a583e83b13292a6294707e176265254c519c0f926c4ca4a94a52c1f85d8994952546703f0bb13292a4a8cb19c93626524cc549c0f886c4ca4998a9341f26d8994933152583e82b13292662a4707e1d626524cc529a0fa0ac4ca4998a51c6712d8994933146703e82 21))
                (.branch 0x589949a3152383e2
                  (.leaf 0x589949a3146383e87b1329345294d07c4b6265268a519c0f896c4ca4d14a3341f26d89949a2946583e87b132934528c707e1f62652689519a0fa1ec4ca4d12a31c6712d8994993152383e4db1329326294707d076265264a529c0f896c4ca4c94a5341f26d899499294a583e83b1329325294707e176265264a519c0f936c4ca4c92a3381f41d899499254638ce4db13292c62a4b07c436265258c529a0f886c4ca4b18a3381f10d8994963146683e49 21)
                  (.leaf 0x58a30da2c54683e49b1461b458a8b07d05628c368b150e0fc2ac5186d1626341f4158a30da2c4c38ce25b1461b45498e07d05628c368a930e33926c5186b192a381f24d8a30d6324c703e82b1461ac6498719c9b628c358a931c0fc2ac5186b15262c6724d89949c314a383e25b132938628c707c9b6265270a52960f886c4ca4e14a32c1f24d89949c2546703e21b1329384a8cd07c9b6265270951960fa0ec4ca4e12a31c1f87d89949a3152383e25 21)))
              (.branch 0x58a32563254583e4
                (.branch 0x58a31592a4c38ce4
                  (.leaf 0xb1462ac64a8e07c43628c558c951a0f926c518ab192a2c1f4358a31563254383f0eb1462ac6498d07d0d628c558c930e33886c518ab1526341f8758a31562a4c58ce21b1461b868b0707c49628c370d150e0f932c5186e1a261c1f4158a30dc2c64383e4cb1461b858a8b07c99628c370b131c0f892c5186e1626341f2658a30dc2c4c583e82b1461b85898707e15628c370a931c0f932c5186d16321c1f4158a30da2c54703e21 20)
                  (.leaf 0x58a3256324c703e21b1464ac6498d07c9b628c958c93160fa0ac5192b19261c1f8758a32562a4c583f0ab1462b868a8707c49628c570c950e0f932c518ae19261c1f4358a315c2c64383e24b1462b858a8b07c49628c570b131a0f892c518ae1526381f1258a315c2a4c683e4cb1462b85498b07d0d628c570a930e0fc3ac518ad192a1c1f4358a315a2c54683e21b1462b45498d07d0d628c568a930e33896c518ac9526381f4358a31592a4c38ce4d 21))
                (.branch 0x58a50d6265258ce4
                  (.leaf 0x58a50d6264a70ce21b14a1ac4c94d19c9362943589929633a0ac5286b13251c678558a50d6264670ce49b14a1aa4c94e19c93628c970d130e0f896c5192e19261c1f26d8a325c2c4c583e21b1464b85498b07c93628c968c950e0f936c5192d19261c1f4158a325a2c64383e25b1464b458a8b07c43628c968b131a0f886c5192d1526381f12d8a325a2a4c683e49b1464b45498b07d0d628c968a930e0fc2ac5192c9526381f24d8a32563254583e49 21)
                  (.leaf 0x58a50da2c52383f0ab14a1b45894d07d056294368b128e33896c5286d1623381f4158a50da2c4638ce4db14a1b454a4e07c936294368a929c0fa0ac5286d15251c6724d8a50da2652703e82b14a1b44ca4719c9b62943689928e33a0ac5286b1929381f26d8a50d6324a703e82b14a1ac6494719c9b6294358a989c0f926c5286b1525381f8558a50d62a4a58ce49b14a1ac4cc4e07d0562943589988e33926c5286b1329381f8558a50d6265258ce49 21))))))
        (.branch 0x58a90dc264638ce4
          (.branch 0x58a5256324a383f0
            (.branch 0x58a515c2652703e2
              (.branch 0x58a51562a62583e8
                (.branch 0x58a5155264a68ce4
                  (.leaf 0xb14a2aa4c94b19d0562945549928e33c2ac528aa9323386724d8a50dc3452383e4cb14a1b86894707d056294370b188e0f932c5286e16292c1f24d8a50dc2c4a703e24b14a1b85894d07c936294370b12960fa1ec5286e16251c1f8558a50dc2c46703e49b14a1b85494e07c9362943709949c0f926c5286e1325381f4158a50dc264a38ce4db14a1b458c4707d056294368b149c0f886c5286d1629341f24d8a50da2c52583e82 20)
                  (.leaf 0x58a51562a62383f0ab14a2ac54a4b07e156294558a929a0fc2ac528ab15252c6710d8a51562a46703f0ab14a2ac548cb19c9362945589989a0fa0ac528ab13311c6710d8a51562652683f0ab14a2ac4ca4b19c4362945589929a33886c528ab1323386710d8a5156264668ce49b14a2ac4c8cb19d0562945589918e33c2ac528aa9331381f4158a5155266238ce49b14a2aa4ca4e07e1562945549949633926c528aa9325386710d8a5155264a68ce49 21))
                (.branch 0x58a515a2652683e8
                  (.leaf 0xb14a2b44ca4719c4b62945689918e33a0ac528ac9529381f24d8a51592a4a703e82b14a2b25494719c9b62945649949c0fa0ac528ac93291c6726d8a5159264a38ce82b14a2ac64c4707d056294558c949c0f886c528ab1929341f26d8a51563252583e82b14a2ac64a4707e156294558c929a0fa0ac528ab19251c6710d8a51563246703e82b14a2ac648c719c9b6294558a989c0f886c528ab1531341f24d8a51562a62583e82 20)
                  (.leaf 0x58a515c2652683e49b14a2b84ca4b07d0562945709948e0fc2ac528ae1325341f4158a515c264a38ce25b14a2b84c8ce07d0562945709918e33936c528ad19291c1f4158a515a2c52683e21b14a2b4588cd07d056294568b118e33896c528ad15311c1f4158a515a2a52703e25b14a2b454a4d07c936294568a94960fa0ac528ad15291c1f8558a515a2a4a683e82b14a2b45494719c4b6294568a919c0fa0ac528ad15231c6724d8a515a2652683e82 21)))
              (.branch 0x58a5196294a58ce2
                (.branch 0x58a5193254670ce8
                  (.leaf 0xb14a2b868a4707c496294570d118e0fa0ac528ae19291c1f2658a515c324a383e82b14a2b858c4707c496294570b14960f892c528ae1625341f1258a515c2c46703e24b14a2b8588cd07c936294570b11960fa1ec528ae16231c1f8558a515c2a62383e4cb14a2b854a4b07c996294570a929c0f886c528ae1525341f24d8a515c2a4a583e83b14a2b85494707e156294570a919c0f932c528ae13311c1f4158a515c2652703e21 20)
                  (.leaf 0x58a51962946703f0fb14a32c528cb19c9362946589519c33886c528cb12a3346724d8a5196254658ce87b14a32c4a8c719e1f6294654c549c0f926c528ca98a5381f41d8a5195314a38ce49b14a32a5294e07e176294654a529633926c528ca92a3386724d8a51933152703e83b14a32662a4719c9b629464cc528e33a1ec528c994a5386710d8a5193294a68ce49b14a3265294b19d0f629464ca528e33c3ec528c994a3386724d8a5193254670ce82 21))
                (.branch 0x58a519c294a383f0
                  (.leaf 0x58a519c2946703e49b14a3384a8ce07d0762946709518e33936c528cd18a91c1f43d8a519a294a683e87b14a3345294719c4b6294668a519c0fa1ec528cd14a31c6726d8a519a254638ce87b14a3325294e07d076294664a528e33936c528cb18a9381f10d8a51963152683e49b14a32c62a4b07d0f6294658c548e0fc3ec528cb18a5341f43d8a5196314a38ce21b14a32c628ce07d0f6294658c518e33926c528cb14a5341f87d8a5196294a58ce21 21)
                  (.leaf 0x58a52563246703e4db14a4ac54c4b07c936294958a92960fc2ac5292b1331381f10d8a52562662683e49b14a4ac4cc4b07d0562949589988e0fc2ac5292b13292c1f8558a5256264a683f0ab14a4ac4c94b19c4362949589919c0fc2ac5292b13232c6724d8a52552662703e49b14a4aa4c94e07e1562949549929633926c528ce18a91c1f2658a519c314a383e87b14a3385294e07c436294670a529a0f926c528ce14a52c1f43d8a519c294a383f0f 21))))
            (.branch 0x58a5456264a683e8
              (.branch 0x58a525c2662383e4
                (.branch 0x58a525a2a4a383f0
                  (.leaf 0xb14a4b4548ce07c9362949689988e0fa0ac5292d1329381f12d8a525a2652683e4db14a4b44ca4b07d0562949689948e0fc2ac5292d1325341f4158a525a264a38ce25b14a4b44c8ce07d0562949689918e33936c5292c9525381f26d8a52592652703e4db14a4b24c94e07d0562949649928e33936c5292b19311c1f26d8a52563252583e4db14a4ac6494e07c436294958c929a0f936c5292b19252c1f4158a5256324a383f0a 20)
                  (.leaf 0x58a525c2652583e49b14a4b84c94e07c4b62949709929a0f936c5292e13252c1f4158a525c264a383f0ab14a4b84c8ce07c9b6294968c948e0f936c5292d19251c1f4158a525a2c62383e25b14a4b458a4b07c436294968b129a0f896c5292d1623381f12d8a525a2c46683e4db14a4b4588cb07d056294968b118e0fc2ac5292d15311c1f24d8a525a2a52583e49b14a4b45494e07c4b6294968a929a0f926c5292d15252c1f4158a525a2a4a383f0a 21))
                (.branch 0x58a5296314a703e2
                  (.leaf 0x58a5296314a683e49b14a52c6294b07d0f6294a58c528e0fc3ec5294b18a3381f24d8a5296294a583f0fb14a52c4a8ce07e156294a589519633926c5294a98a5381f24d8a52933152703e49b14a5266294e07d056294a4cc528e33936c5294994a5381f8558a5293294a58ce49b14a5264a8ce19c936294970d128e0f896c5292e1a231c1f26d8a525c324a383e4db14a4b85894b07c436294970b11960f926c5292e15252c1f24d8a525c2662383e4d 21)
                  (.leaf 0x58a5456264a38ce21b14a8ac4c8ce07d0562951589918e33926c52a2a9329381f24d8a5455264a703e82b14a8aa4c94719c936294a70c528e0f936c5294e14a52c1f24d8a529c2546703e49b14a53462a4707c9b6294a68c528e0fa1ec5294d14a5381f12d8a529a294a683e4db14a5345294b07d0f6294a68a528e0fc3ec5294d14a3381f26d8a529a2546703e82b14a5344a8c719c9b6294a64a529c0f936c5294b18a92c1f24d8a5296314a703e21 21)))
              (.branch 0x58a90d6266238ce2
                (.branch 0x58a545c264a383e8
                  (.leaf 0xb14a8b458a4707c436295168b118e0fa0ac52a2d15291c1f24d8a545a2a4a383e82b14a8b44ca4707d056295158c948e0f936c52a2b19251c1f4158a54562a62383e49b14a8ac54a4b07c936295158a929c0f886c52a2b1525341f24d8a54562a4a583e82b14a8ac5494707e156295158a919c0f926c52a2b13311c1f4158a54562652703e21b14a8ac4ca4d07c936295158994960fa0ac52a2b13291c1f8558a5456264a683e82 20)
                  (.leaf 0x58a90d62652683f0eb1521ac4ca4b19c4362a43589929a33886c5486b1323386710d8a90d6264668ce49b1521ac4c8cb19d0d62a43589918e33c3ac5486a9331381f4358a90d5266238ce49b1521aa4ca4e07e1d62a43549949633926c5486a9325386710d8a90d5264a68ce49b1521aa4c94b19d0d62a43549928e33c3ac5486a9323386724d8a545c2c4a383e24b14a8b8588c707c936295170a928e0f926c52a2e13291c1f24d8a545c264a383e82 21))
                (.branch 0x58a90d9265238ce4
                  (.leaf 0x58a90d9264a38ce86b1521ac64c4707d0d62a4358c949c0f886c5486b1929341f26d8a90d63252583e86b1521ac64a4707e1d62a4358c929a0fa1ac5486b19251c6710d8a90d63246703e86b1521ac648c719c9b62a4358a989c0f886c5486b1531341f24d8a90d62a62583e86b1521ac54c4707e1d62a4358a94960fc3ac5486b1525341f8758a90d62a4a58ce21b1521ac548ce07e1d62a4358a919633926c5486b1331341f4358a90d6266238ce21 21)
                  (.leaf 0x58a90da3252383e86b1521b458a4d07c4362a4368b119a0fa1ac5486d16231c6712d8a90da2a62383e86b1521b454a4e07c4b62a4368a949a0f926c5486d15292c1f4358a90da2a52383f0eb1521b45494d07d0d62a4368a928e33896c5486d1523381f4358a90da2a4638ce49b1521b44ca4d07d0d62a43689948e33896c5486d13231c674358a90d92a52703e49b1521b25494e07d0d62a4364a928e33936c5486c9329381f4358a90d9265238ce4d 21)))))
          (.branch 0x58a925a2a62383e2
            (.branch 0x58a9195254668ce4
              (.branch 0x58a91563246683e8
                (.branch 0x58a90dc2c4a683e2
                  (.leaf 0xb1521b8588ce07c4362a4370b119a0f926c5486e16232c1f43d8a90dc2c46383f0eb1521b854c4707c9962a4370a94960f932c5486e1525381f10d8a90dc2a4a683e4cb1521b85494b07d0762a4370a928e0fc3ac5486e1523381f2658a90dc2662383e86b1521b84ca4e07c4362a43709949a0f926c5486e13292c1f4358a90dc2652383f0eb1521b84c94d07d0d62a43709928e33896c5486e1323381f4358a90dc264638ce4d 20)
                  (.leaf 0x58a9156324638ce21b1522ac54c4d07c4362a4558a919a0fc3ac548ab15232c6710d8a9156264668ce21b1522aa4cc4d07d0d62a45549988e33886c548aa9329341f8758a9155265258ce21b1522aa4c94d19c4362a45549919c33886c548aa9323346724d8a9155264658ce86b1522aa4c8c719e1d62a4370d148e0f892c5486e1a231c1f4358a90dc3252383e4cb1521b86494707d0762a4370b188e0f892c5486e16292c1f1258a90dc2c4a683e24 21))
                (.branch 0x58a915c2a46383f0
                  (.leaf 0xb1522b84ca4d07c4362a45709919a0fa1ac548ae13231c6712d8a915a2a52683e25b1522b4548cd07d0d62a4568a918e33896c548ac95311c1f4358a91592a52703e21b1522b254a4d07c9362a4564a94960fa1ac548ac95291c1f8758a91592a4a683e86b1522b25494719c4b62a4564a919c0fa1ac548ac95231c6726d8a91592652683e86b1522b24ca4719c4b62a45649918e33a1ac548ab1929341f10d8a91563246683e86 20)
                  (.leaf 0x58a9195254658ce83b15232a4a8c719e1762a464cc549a0fa1ec548c998a91c6712d8a9193314638ce83b1523265294d19c4362a464ca519c33886c548c994a3346724d8a9193294658ce83b152326528c719e1762a464c9519a33a1ac548ae19291c1f1258a915c3246383e83b1522b8588cd07c4362a4570a988e0f892c548ae15292c1f10d8a915c2a4a683e21b1522b8548ce07c4362a4570a919a0f932c548ae15232c1f41d8a915c2a46383f0e 21)))
              (.branch 0x58a92552652583f0
                (.branch 0x58a9199254638ce8
                  (.leaf 0xb15232c62a4d07c4362a4658c519a0fa1ec548cb18a31c6710d8a91962946683f0fb15232c528cb19c4362a46589519a33886c548ca98a9381f10d8a91953152683e49b15232a62a4b07d0762a4654c548e0fc2ec548ca98a5341f41d8a9195314a38ce21b15232a628ce07d0762a4654c518e33926c548ca94a5341f85d8a9195294a58ce21b15232a528ce07e1762a4654a519633926c548ca92a3386710d8a9195254668ce49 20)
                  (.leaf 0x58a9255264a683f0eb1524aa4c94b19c4362a49549919c0fc3ac5492a93232c6724d8a919c3152383e24b152338628c707d0762a4670a529a0f886c548ce14a3381f10d8a919c2946683e49b152338528cb07d0762a4670a518e0fc2ec548ce12a3341f43d8a919c254638ce25b152334528cd07d0f62a4668a518e33896c548cc98a91c1f41d8a9199294a683e83b1523325294719c4b62a4664a519c0fa0ec548cc94a31c6726d8a9199254638ce83 21))
                (.branch 0x58a92592652383f0
                  (.leaf 0x58a9259264a683e86b1524b24c94719c4b62a49649919c0fa1ac5492c93231c6726d8a92563262383e21b1524ac64a4b07c4362a4958c929a0f886c5492b1923381f10d8a92563246683e4db1524ac648cb07d0d62a4958c918e0fc3ac5492b15312c1f10d8a92562a46583f0eb1524ac4cc4d07c4362a49589919a0fc3ac5492b13232c6710d8a92552662703e21b1524aa4cc4d07c9362a4954998960fa1ac5492a93311c1f8758a92552652583f0e 21)
                  (.leaf 0x58a925a2a52583e25b1524b45494d07c4b62a4968a919c0f896c5492d1523341f24d8a925a2a46583e86b1524b4548c707e1d62a49689949a0f896c5492d1323341f4358a925a264638ce25b1524b254c4707c9b62a4964a94960f926c5492c9525381f12d8a92592a4a683e4db1524b25494b07d0d62a4964a928e0fc3ac5492c9523381f26d8a92592662383e86b1524b24ca4e07c4b62a49649949a0f936c5492c93292c1f4358a92592652383f0e 21))))
            (.branch 0x58a9315254658ce2
              (.branch 0x58a92953152583e4
                (.branch 0x58a9293254670ce2
                  (.leaf 0xb1525264a8cd19c9362a4a4c9519633a1ac5494992a31c678558a925c3446383e25b1524b86494707c4b62a4970c918e0f936c5492e16232c1f10d8a925c2a4a583e21b1524b8548cb07c9362a49709988e0f896c5492e13292c1f10d8a925c264a683e25b1524b84c8ce07c4b62a49709919a0f936c5492e13232c1f4358a925c2646383f0eb1524b464a4707c4b62a4968c918e0fa1ac5492d1623341f12d8a925a2a62383e25 20)
                  (.leaf 0x58a9295314a703e21b15252a6294d07c9362a4a54c52960fa0ec5494a98a51c1f85d8a92953146703e49b15252a5294b07e1762a4a549519c0fc2ec5494a92a32c6724d8a92933152703e25b15252662a4d07c9362a4a4cc54960fa1ac5494998a91c1f8558a9293314a683e86b1525266294719c4b62a4a4cc519c0fa1ac5494998a31c6726d8a9293294a683f0ab1525265294b19c4362a4a4ca519c0fc2ac5494994a32c6724d8a9293254670ce25 21))
                (.branch 0x58a929a2946383f0
                  (.leaf 0x58a929a2546683e87b1525344a8c719c4b62a4a64c548e0f936c5494c98a51c1f41d8a9299294a703e25b1525325294d07c9b62a4a64a52960fa0ec5494c94a51c1f85d8a92992946703e4db1525324a8ce07d0762a4a649518e33936c5494b18a92c1f10d8a9296314a683e21b15252c628ce07c4362a4a58c519a0f926c5494b18a32c1f43d8a92963146383f0fb15252c528cb07e1f62a4a589519a0fc3ec5494b12a32c6710d8a92953152583e49 21)
                  (.leaf 0x58a93133152683e21b152626628cd07d0d62a4c4cc518e33896c5498994a3341f8758a9313294658ce21b1526264a8cd19c4362a4a70c528e0f896c5494e18a31c1f26d8a929c294a583e21b152538528cb07c9362a4a709519c0f896c5494e12a3341f24d8a929c2546583e87b1525384a8c707e1762a4a68c548e0f896c5494d18a31c1f43d8a929a294a683e25b152534528ce07c4b62a4a68a519a0f936c5494d14a32c1f43d8a929a2946383f0f 21)))
              (.branch 0x58a94562a62383e2
                (.branch 0x58a931c2546683e2
                  (.leaf 0xb152634528cd07c4b62a4c64c548e0f896c5498c98a31c1f41d8a9319294a683e25b152632528ce07c4b62a4c64a519a0f936c5498c94a32c1f41d8a93192946383f0bb1526324a8cd07d0d62a4c649518e33896c5498b18a3341f10d8a93153152583e21b15262a6294d07c4362a4c54c519c0f886c5498a98a3341f24d8a93153146583e83b15262a628c707e1762a4c54a51960fc2ec5498a92a3341f8758a9315254658ce21 20)
                  (.leaf 0x58a94562a52583e21b1528ac5494d07c4362a5158a919c0f886c54a2b1523341f24d8a94562a46583e86b1528ac548c707e1d62a51589949a0f886c54a2b1323341f4358a9456264638ce21b1528aa4cc4707d0d62a51549949c0f886c54a2a9329341f24d8a94552652583e86b1528aa4ca4707e1d62a51549929a0fa1ac54a2a93251c6710d8a94552646703e86b1528aa4c8c719c9362a4c70c518e0f896c5498e14a32c1f10d8a931c2546683e21 21))
                (.branch 0x58a94952946703e4
                  (.leaf 0x58a94952546703e83b15292a4a8c719c9362a524cc548e0fa0ac54a4994a5341f4358a9493294a38ce21b152926528ce07d0562a524ca518e33926c54a4992a31c674158a945c2c46383e21b1528b85494707c4362a5170a918e0f932c54a2e13291c1f10d8a945c2646383e86b1528b454a4707c4b62a5168a918e0fa1ac54a2c95291c1f24d8a94592a4a383e86b1528b24ca4707d0d62a5158c948e0f886c54a2b19231c1f4358a94562a62383e21 21)
                  (.leaf 0x58a949c294a383e21b152938528c707c9362a52709518e0fa0ec54a4d14a31c1f43d8a9499294a383e83b15292c62a4707c4362a5258c518e0fa1ec54a4b14a5341f10d8a94962946703e21b15292c528cd07c9362a5258a51960fa1ec54a4b14a31c1f87d8a94962546683e87b15292c4a8c719c4362a5254c548e0f926c54a4a98a51c1f41d8a9495294a703e21b15292a5294d07c9362a5254a52960fa0ec54a4a94a51c1f85d8a94952946703e49 21))))))))

private def canonPack (ts : List Nat) : Nat × Nat :=
  let k := (permHints.find (pack21 ts)) % 16
  (k, pack21 (base12 ++ permMasks k ts))

private lemma canonPack_spec (ts : List Nat) :
    ∃ k < 16, (canonPack ts).1 = k ∧ (canonPack ts).2 = pack21 (base12 ++ permMasks k ts) :=
  ⟨(permHints.find (pack21 ts)) % 16, Nat.mod_lt _ (by decide), rfl, rfl⟩

-- 対称性でまとめた346代表について、独立集合の条件に反する探索木を検査する。
private def b0 : List (Nat × Nat) := [
  (0x628d161b864b0e19301a0a1808080808080ff, 0x17810),
  (0x628d161b868b0d19301a0a1808080808080ff, 0xe0280),
  (0x62931a1b464b0e19301a0a1808080808080ff, 0x1000c430203572106b8a031c9418046a18101ab90835c5018e4a080608803025584040b40807b00001060001420014105a0200081920302),
  (0x62931a1b86898e19301a0a1808080808080ff, 0x164404),
  (0x62931a1b868b0c96301a0a1808080808080ff, 0x100700140900a0883908000142),
  (0x62931a2b464a8e19301a0a1808080808080ff, 0xa060050506040aae420472506b8a0300306101441812224060c60284b0160572100c08142020a0c2240690a0050300c850a424248142ab8813400c8ae420181028050301006880062000f01464041e84080183560180c0814028181014410121240a15400c8ac030181028200d1000c4001e028c809004241286000c090060883d800008300fc10000508005040040c),
  (0x62931a2b464b0d19301a0a1808080808080ff, 0x15e401),
  (0x62931a2b86498e19301a0a1808080808080ff, 0x14c404),
  (0x62931a2b864b0c96301a0a1808080808080ff, 0x149404),
  (0x62931a2b86898d19301a0a1808080808080ff, 0x144404),
  (0x62931a2b868a8c96301a0a1808080808080ff, 0x62180210a0188600140900a0880106000142),
  (0x62931a2b868c8c8e301a0a1808080808080ff, 0x42140210c01c8600140900a0880028400830),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x6295161b464b0e19301a0a1808080808080ff, 0x20018820206201054023504040c4020a00c1100604a4060400282000a10020c02d0100040c),
  (0x6295161b86898e19301a0a1808080808080ff, 0x1b820),
  (0x6295161b868b0c96301a0a1808080808080ff, 0x2822014090721000028400830),
  (0x62951a1b462b0e19301a0a1808080808080ff, 0x1b820),
  (0x62951a1b86894e19301a0a1808080808080ff, 0x1b820),
  (0x62951a2b262b0e19301a0a1808080808080ff, 0x572105c0521d0a05aa460500323881806040ae2240460d0103428098600eca08345210342804058800622994441e2105a0a96020a460700809102f00b0181506e284035208089440d0a00a0a005030028280140c0808294a22681a24101050104680505009860040b0040190030242d30200c1127e005cc8120f820e22027d10052f022008300020603e0400028400282),
  (0x62951a2b462a8e19301a0a1808080808080ff, 0x1c4404),
  (0x62951a2b462b0d19301a0a1808080808080ff, 0x23d0831a86100c0900608a0060de42810a42440031005049c44040fc10076400010613c141bb2008010300028400282),
  (0x62951a2b464a4e19301a0a1808080808080ff, 0x580e018082958480020897218163868281a14e4302c70d040352158440ac0601810290342801a90e450282219280191580c03020500a060050500281830205380a406a6043d10300c1100604840510404884004a23e04400819584040bc080005080050400830),
  (0x62951a2b86298e19301a0a1808080808080ff, 0x1c4404),
  (0x62951a2b862b0c96301a0a1808080808080ff, 0x1e5401),
  (0x62951a2b86494e19301a0a1808080808080ff, 0x24302),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x62951a2b8688ce19301a0a1808080808080ff, 0x1b820),
  (0x62951a2b86894d19301a0a1808080808080ff, 0x24302),
  (0x62951a2b868a4c96301a0a1808080808080ff, 0x16810),
  (0x62951a2b868c4c8e301a0a1808080808080ff, 0xc1404),
  (0x6295262b46498e19301a0a1808080808080ff, 0x248815040c8c442208181b8058081a244044a05906101148a1226e016008181a00189741410e210470302081912440aa85609c4c0c2c83020606ba0a09d9024380c01c4200443249102a0819188844103135d0507805801e420aa460a9902c200d100306001e0070183805808ba05103135d0507805801e4200943002219113448c1a0460142106a008344041a1020d01100a40804240281820d011048480503020288101050790203880800282000a10711000081800830),
  (0x6295262b464b0c96301a0a1808080808080ff, 0x63c08f02b018040cc0284ba28090a8823928389a0521508000f0200689002c40a424052120404141d84084592990428854401484801409080828200d008064014114d50243b8001d408c6a0287e080328081942000418000508005040040c),
  (0x6295262b86898c96301a0a1808080808080ff, 0xd408),
  (0x6295262b868c8e07301a0a1808080808080ff, 0x1e820),
  (0x6295263346298e19301a0a1808080808080ff, 0x49302),
  (0x62952633462b0c96301a0a1808080808080ff, 0x4a302),
  (0x6295263346494e19301a0a1808080808080ff, 0x12c4458e1a04f18041a60f380c0ba0608065400684c7604900ca80401a0100c80301a04ca20401a0350c0412222b04c811418803a0412222a06c811418803a00886409c8802645140828019509c06002645080521743018c4b0c910183e840a041438154904888132893c440a8470904888824444029020909400c18132487640945c12a882a144850a0098044326003410244d88824f21400d82a46c13204506e01c004e4420060c099242014830605008214099140208500a0a0050303f4013310583905c4860d24406921c04f05042e192089540947000c06a48511c01143b044b0e44408a0dc038070144106a001222ccb811056280221507614202c1412305106a007e802003c00442a4627064860924106921c0006542701800410a9805462145780700e028865c08810c28050500281820109281050831200992408034026510200d008864044aa0401a0060340410a044aa00a0a008214100680140c04a180030240182210244006540132284021222989900a41001291c34002283010b2040910003c0182540c12a2a1382c181409428000f00ce4063640b0d6100715007e8020992484468020498060340992400ca81d8125830281285001a130fd006311a2081260b80500c06813248019509c220400c18032a0099140141400a0600304404506801c220025083121384800a82c100a401024c1700a0180d00c068030441704804c9200a060200d004148800624e10127c8023e409002060020c00050400142),
  (0x6295263386894c96301a0a1808080808080ff, 0x42140210c0028120843000a0880106000142),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x62952633868c4e07301a0a1808080808080ff, 0x1e820),
  (0x6299161b464a8e19301a0a1808080808080ff, 0x100a20804142028496282c72506111a01f1038206820a24003044018124bc08d80c083d8016038000206000a080028400830),
  (0x6299161b464b0d19301a0a1808080808080ff, 0x10183080a1080415d4409b01810010324070000282),
  (0x6299161b86498e19301a0a1808080808080ff, 0x62180210a01886000c090060880028400830),
  (0x6299161b864b0c96301a0a1808080808080ff, 0x80818405084020a00206715026c060400282),
  (0x6299161b86898d19301a0a1808080808080ff, 0x580e024060820284201050010339881320302),
  (0x6299161b868a8c96301a0a1808080808080ff, 0x9f801),
  (0x6299161b868c8c8e301a0a1808080808080ff, 0x80818405084020a002067250264060400282),
  (0x62991a1b262b0e19301a0a1808080808080ff, 0x11c54104170381843c1123c44100202c5c3017c15035c84130203180a204040d705049c08247150638a83c44106320c7122441c21482890e2208010562b9082604068006278224500131e0891e2208311062b9082604063014408081ac0a08404882024201056238a82a0416e246098101b889000411a0202c040190050500282841c48038428c0511398208dc10834428050500411a1010307842d05120111160688501046805050100641e881c40380102c0091228e4a080a0a2011c8202063014420a2400e225398218fc00834428050500411a8e4a08f440e201c00816000c0900608a407000f81007c104e050000818008300014100050a50605c4408),
  (0x62991a1b462a8e19301a0a1808080808080ff, 0x1b820),
  (0x62991a1b462b0d19301a0a1808080808080ff, 0x1d6401),
  (0x62991a1b464a4e19301a0a1808080808080ff, 0x340aa600188088645020b02d48c0b0a1584205020b0221505a606a5213ac220742306b9083580c020244181210c080d95281ac20403942ab118060406038851012110013002828f81408808182e204828900b88120a2400a2241710241448006088030240040c901c05610102f02017820004180005080050524302),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x62991a1b86298e19301a0a1808080808080ff, 0x164404),
  (0x62991a1b862b0c96301a0a1808080808080ff, 0x1a820),
  (0x62991a1b86494e19301a0a1808080808080ff, 0x42140210c01886000c090060880106000142),
  (0x62991a1b8688ce19301a0a1808080808080ff, 0x24302),
  (0x62991a1b86894d19301a0a1808080808080ff, 0x62180210a0028244dc10f890160018964404b2140000a080028400830),
  (0x62991a1b868a4c96301a0a1808080808080ff, 0x16810),
  (0x62991a1b868c4c8e301a0a1808080808080ff, 0xc1408),
  (0x62991a2b262a8e19301a0a1808080808080ff, 0x503002828c226018102b881800411654981611300c0815c40c00e8812a4c0e0060d100e00e8810204893f0021581447c0887601040415181c00228d181222201498c8c1049914623810e8321f40800d5010121221148800980a40a23e04788810198241018500a06005050148444dc10aa4c0e0060c2020a0ec020521138881002828880700744080302401822e22020764003f0400040c0e8a0000a080028400830),
  (0x62991a2b262b0d19301a0a1808080808080ff, 0x1b820),
  (0x62991a2b462a8d19301a0a1808080808080ff, 0x1d6401),
  (0x62991a2b464a4d19301a0a1808080808080ff, 0x2b2101192892981c725046a607f0281ac46098102ab0900a02909e0a0c7a1060060c1494808c94400c184051125303101050f440d4052035302020890f440d405203530200c097c1027e48020f82007c0800a0512f02358404002060005080050400830),
  (0x62991a2b86298d19301a0a1808080808080ff, 0x144404),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x62991a2b862a8c96301a0a1808080808080ff, 0x1a820),
  (0x62991a2b8648ce19301a0a1808080808080ff, 0x42140310c01085000c110060480028400830),
  (0x62991a2b86494d19301a0a1808080808080ff, 0x24302),
  (0x62991a2b864a4c96301a0a1808080808080ff, 0x149404),
  (0x62991a2b864c4c8e301a0a1808080808080ff, 0xe1408),
  (0x62991a2b8688cd19301a0a1808080808080ff, 0x4644033240028144dc08d39016086082020af4204c90c08010600040c),
  (0x6299261b46498e19301a0a1808080808080ff, 0xc3810),
  (0x6299261b464b0c96301a0a1808080808080ff, 0x29828ac02889018202219200188161484ba04c715052f0131c9418fc00d22154202d080098270899a8c0d80510202060b0854725052f0131f8012110942038005024028220ca020770003b04120380caa04c80c08328101942000206000a080028400830),
  (0x6299261b86898c96301a0a1808080808080ff, 0xd408),
  (0x6299261b868c8e07301a0a1808080808080ff, 0x1e820),
  (0x6299262b46498d19301a0a1808080808080ff, 0xe0280),
  (0x6299262b464a8c96301a0a1808080808080ff, 0xe0280),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x6299262b86498c96301a0a1808080808080ff, 0xd404),
  (0x6299262b868c8d07301a0a1808080808080ff, 0x1e820),
  (0x62992633262b0c96301a0a1808080808080ff, 0x4a302),
  (0x6299263346298d19301a0a1808080808080ff, 0x1b6401),
  (0x62992633462a8c96301a0a1808080808080ff, 0x1b5401),
  (0x629926334648ce19301a0a1808080808080ff, 0xc3810),
  (0x6299263346494d19301a0a1808080808080ff, 0x8a2c3a8c19220342a300150a0003c020109006048826454015405430106808308500a054229838662a4150a081a882288b9062400078004506a00aa010c2808290c02889220370a24403045e20912090900a05100131f2081d9240f88215294920450610244000f02a86824122220d086c0a8785183003a4001e0471507c4902412229521228106368c02108582090964a28521150908c87010370a30400781d28810a88924232101150108582091110084b85123e28818018300a0900304440aa060144000f000b0b0030160842c4e0181408300450610244000f00150c00812685450400c188042401812001e0400e1100130028240803401052200189e2281da204cf9007c85013a405001410005080081800830),
  (0x62992633464a4c96301a0a1808080808080ff, 0x46302),
  (0x62992633464c4c8e301a0a1808080808080ff, 0x46302),
  (0x6299263386298c96301a0a1808080808080ff, 0x4a302),
  (0x6299263386494c96301a0a1808080808080ff, 0x129404),
  (0x62992633864c4e07301a0a1808080808080ff, 0x20484102444013200280c0140aa2981800a08002840040c),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x629926338688cc96301a0a1808080808080ff, 0x42140310c0188600140900a0880028400830),
  (0x62992633868c4d07301a0a1808080808080ff, 0x1ab401),
  (0x62992a1b462b0c96301a0a1808080808080ff, 0x8a2dc58800140978520788820014284004c466184050241106800a120551205604e100680202c4003118f0229f801f0a02e55022406041e140002060020c2407001e900000a1000a0bca8021f820),
  (0x62992a1b46494e19301a0a1808080808080ff, 0x42c8a442218005984830e0288b4282c914114c81612850da204c80d0200990a520ba4c82fa1204d220c61016a44600264500e224042c8414505221132158390ac10403230a051874221842400d504625163098010068a44601264541324801aa06160806b081c0d0168505b44823012210843484258f0242a10960132291c3410c2140610905284f488c034a12871500132480195000ca80065801324810068901a0010b220018861814701445a141430850099140b81401c448272201710209c90479104060541c4480c214184058c204c0895400ca84a2515c0510100680d21407112013228019500803452211105120800984ba04c79104032a0128600180d026490050308009801414480c1005030028280208504e44005050800988846c8104282e2048289000c110060480081924302001410005080106120380),
  (0x62992a1b86894c96301a0a1808080808080ff, 0x42140310c0188600140900a0880106000142),
  (0x62992a1b868c4e07301a0a1808080808080ff, 0x1e820),
  (0x62992a2b262b0c96301a0a1808080808080ff, 0x1e5401),
  (0x62992a2b462a8c96301a0a1808080808080ff, 0x121521b08a800988006225e024200d14404405430651506114ca18148a45125068963b0829780959814d1111008a34100680543002058010244c041859a04cec0878882108a650c0a4526095808300142484d12c7610639282978099d8108050a1831103b023080345108192f0132a3031014408082a00188800980202a242340050443b023014096c50253f003c44040fc106d50058f022d7801002060020c00028400282),
  (0x62992a2b46494d19301a0a1808080808080ff, 0x24302),
  (0x62992a2b464a4c96301a0a1808080808080ff, 0xfc10ed500566112003c08e2a086510022890003c00208920026290149482a559844b01060200d1000c471940f918076a803e148161c44d2501fc2903b54010ca20018488082a108226084340401a005044202881010506502166813e42800ca026c5027cc40219420004180010300028400282),
  (0x62992a2b464c4c8e301a0a1808080808080ff, 0xb218927112f80e029842aa015833111c707061850806112a0068400312001880c0260c212430892186094a3050b4144725060018900306861820505200c645483250a0a4430890200d10c340a25128661229844a14148a2152a002600c2254c4250a0a402019080128908e00842c28502a390c2184600403201848a92848184240c21428056200188402167034051085d00131642070a0a4400c18405102020aa05528610a291108108588006206109080129483150a0a413888d970230c3400803470034030850800984046c08082901130a140a60848010488050440281260a026c502400818c141000418000a0800284e1408),
  (0x62992a2b86298c96301a0a1808080808080ff, 0x1e5401),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x62992a2b86494c96301a0a1808080808080ff, 0x24302),
  (0x62992a2b864c4e07301a0a1808080808080ff, 0x3e0902212064004c16a04d201d1080e00423438480ab104014822ac402184849c052040216e02603012104240d004c48026408481ab088a212062010b40031031049f04810a411042140210c1f0281f8240d62010210a010860802640848198282949505d0270f81307409c2e120251015784c0144055e04c1020b0562082b1020495150a4816c0387c260334161e02605620829282ac04146160828d061c24213c141ac40210c45c46236828a0801c20481a3c26000416051a0c92d054240d040216204524f0505168330d3040688309c42d0514100384020b010085831048e1202f02603012120099021206802623012429104808864802647c0a07e09022120620552102a9100130188240140c00a0a2009902020a8026400501802814e14080020678d005c2c0121302709400020c00050400142),
  (0x62992a2b8688cc96301a0a1808080808080ff, 0x42140310c0028220842800a0480106000142),
  (0x62992a2b868c4d07301a0a1808080808080ff, 0x62d084290c12d14154c05c7a086a4089c04c02010b20026141131520140c40c26222100131520240c4142822a00502802824109030421400504840216e026040031031051520140c40c0620a13111152024f098086206131111520244045400a0500504818850a90120201a278283a84c1109034013118092008464801a2501312ca40b56024060850211a2782831e0618427001058008245c3405d5a0088082802815a94099298172d005c2c000083070a040010300028400282),
  (0x62992a33462a4c96301a0a1808080808080ff, 0xe302),
  (0x62992a3386294c96301a0a1808080808080ff, 0x1a820),
  (0x62992a4b464c4e07301a0a1808080808080ff, 0x2045200a0629282be1221e026024238145024a28a0c8b80c61302c10aa18448a4a0a98255432a100885480264305821405100282849a0c89288985820e341071c08b012423d082668130a0a47013029284a9342960b04782a0692c0b017080ca84432295809114942506552b0582091149004c80c22405052005030028280248907d08035840a1016e0260022152911806101650144782a0430889184c00442a40132291048028188026400a0a18091015026a44424613001804c141488e4a0b0121380980488a4802645a405600990a02880140c06112200988c04900fc10861180308c0043226024808084a009900140600a05494c0c00284002828e8a0b84a00010600040c),
  (0x62992a4b868c4b07301a0a1808080808080ff, 0x48480242801c8b8d22800e20d185c145a0cf49043a49001c86008428052089c28200412205a8446170516833d24810a41147a08408244024240121410e09d128b398450012126613002904410850e9240a2d06730980148228f410809090100d1c04c00522440031180921c34057094000502b1681325303004180010300050400142),
  (0x62a3263325898e19301a0a1808080808080ff, 0xc1302),
  (0x62a3263345898d19301a0a1808080808080ff, 0x13e401),
  (0x62a32633458a8c96301a0a1808080808080ff, 0x13d401),
  (0x62a3263385898c96301a0a1808080808080ff, 0xc2302),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x62a32633864b0e07301a0a1808080808080ff, 0x16810),
  (0x62a32633868b0d07301a0a1808080808080ff, 0x12f401),
  (0x62a32a1b45898e19301a0a1808080808080ff, 0x1e408),
  (0x62a32a1b868b0e07301a0a1808080808080ff, 0x16810),
  (0x62a32a2b25898e19301a0a1808080808080ff, 0x306a01a3408c0a8440d01006048030442020a0140c079020b70220040c6dc00d710140106000282),
  (0x62a32a2b45498e19301a0a1808080808080ff, 0x14c404),
  (0x62a32a2b45898d19301a0a1808080808080ff, 0x302401822801a2000f02001881884861d0006212003044c320210144080829870401e40800418000a08002840040c),
  (0x62a32a2b458a8c96301a0a1808080808080ff, 0x1e0400d1200189442140402c07610000781003068006202016298820014284111100a0490540418848a6220510818405102020a27c088750203b80139409000a1000a080081800830),
  (0x62a32a2b464b0c8e301a0a1808080808080ff, 0xc230000f0200689000c40202c05212040414003c0801a2400b104041404058014090050603a8104f81100418000a08002840040c),
  (0x62a32a2b85898c96301a0a1808080808080ff, 0x16d401),
  (0x62a32a2b864b0e07301a0a1808080808080ff, 0x16810),
  (0x62a32a2b86898c8e301a0a1808080808080ff, 0x145404),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x62a32a2b868a8e07301a0a1808080808080ff, 0x1a820),
  (0x62a32a2b868b0d07301a0a1808080808080ff, 0x3a052364491cd012c113408042dc3405d0981ea4c0439021d300510a440020c28898021206d688087202040510014060020640031005049474050f4100721000050400142),
  (0x62a32a3315898e19301a0a1808080808080ff, 0x91302),
  (0x62a32a3325894e19301a0a1808080808080ff, 0x20018990106e8482c62584b680610864c80832062812e046204884a891d423018240d0030640150046491a320810864001e0600c1ba120a970230180d12e244232488022240c507c0214082140301a49c12ad8184c0828402160402c100858210c8812124015000604803044028181f20496e045a7043f0405be200de900001060001420014136e006f08080040c),
  (0x62a32a3345298e19301a0a1808080808080ff, 0x89302),
  (0x62a32a3345494e19301a0a1808080808080ff, 0x168404),
  (0x62a32a334588ce19301a0a1808080808080ff, 0x1e42050d1c48411900820d000c4016127b0804974236c600a047012c84d00540832220d420502380964261a8404015000604803045043400014106a0200081800142821810020c2d88081b820),
  (0x62a32a3345894d19301a0a1808080808080ff, 0x188286180300c0580604c951079d0600f50243b0100410af5040862120030240341621448124e44282c1043440208506b08031091246040ec0400608bc85028022240d4000c09885120818a00c41400a05005048204880c42400a090200d0188480140a020162001881d14061c0830e0827c8036a404002060020c00028400282),
  (0x62a32a33458a4c96301a0a1808080808080ff, 0x86302),
  (0x62a32a33462b0c8e301a0a1808080808080ff, 0x8a302),
  (0x62a32a3384c94e19301a0a1808080808080ff, 0x168404),
  (0x62a32a3385894c96301a0a1808080808080ff, 0x42180210a0108600140900a0880106000142),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x62a32a33862b0e07301a0a1808080808080ff, 0x88302),
  (0x62a32a3386894c8e301a0a1808080808080ff, 0x61404),
  (0x62a32a33868a4e07301a0a1808080808080ff, 0x1a820),
  (0x62a32a4b45898c96301a0a1808080808080ff, 0xa2302),
  (0x62a32a4b464b0e07301a0a1808080808080ff, 0xc23020088a00988040582004a51124040425004c800a0300502b426074d40500141000508010600040c),
  (0x62a32a4b86898e07301a0a1808080808080ff, 0x1a820),
  (0x62a32a4b868b0b07301a0a1808080808080ff, 0x80a40404248022200a0543d0274260602424a3a028720800106000282),
  (0x62a3321b25898e19301a0a1808080808080ff, 0x4e419502544d0510100b040098a602805109298880860e90f202131220c0d2014424a62084d04541c83014424c80b0131220cc80e482c80d40a040498c0c2414424a620802a140b702208058d80a0011120200c924504101836c04118c4921e8400f2026c6013851820302af0540e70504c0c242060a0a212531043851820302ae146080c06bc2602e1303c80b032902c0682d10894cc4608cd01f32282938250b4120d901e201c00302a0d40a71230408a153450462164f12306c0d23e0a8110305181848288494c4100542816e044100b1202c00222408081a001882021610142051092c26220302a498919818484262e202840a212782a0440c15c0ac1e246098184bc8502818a0214486d05043c820044486520580d05a21129988c119a03e661052704a168241b203c40380060541e404b0388f1230408a14c42c9e2460981a402024de0a8110305181848288493441505428480d0008890202060842a16e0440505002818c8c12880818210a99016001414384c0d824144021a4015020088a211a00805888062784c0526247108d001815100260851200182200c0930e081870200040ca6204680c08002840028200418680e03606001e408),
  (0x62a3321b45498e19301a0a1808080808080ff, 0xe130349c9080b05008889d08c168344f4320408890d02c80402a742a043c8082511740c505712001022c42890101034b14114484fc02c9080341002612061508094ac4608b901c3c80893123214487423054004c1286090160572102b888020206ae0a0c00312111c06b0139016004a18086424802a000c09006089b70025e4092dc08df1005870416c4040020630e04240700008300014100050abc80120302),
  (0x62a3321b45898d19301a0a1808080808080ff, 0x15e401),
  (0x62a3321b458a8c96301a0a1808080808080ff, 0x15d401),
  (0x62a3321b464b0c8e301a0a1808080808080ff, 0x18814451185ca051200188161482ba04c7150639282578098fc00c754068b1201610a2bc04c72506af002028220140915e0474060545408d01c00770003a811a830000418000a08002840040c),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x62a3321b85898c96301a0a1808080808080ff, 0x62140210c0108600140900a0880106000142),
  (0x62a3321b864b0e07301a0a1808080808080ff, 0x16810),
  (0x62a3321b86898c8e301a0a1808080808080ff, 0x42140210c0108500141100a0480106000142),
  (0x62a3321b868a8e07301a0a1808080808080ff, 0x1a820),
  (0x62a3321b868b0d07301a0a1808080808080ff, 0x14f401),
  (0x62a3322b25498e19301a0a1808080808080ff, 0x12e1452284edb8010602c388220100a80c4142144812a5443320866509270a8c71415278424615912183642294c05201a8500620a17d00524857040c87104438d020310a0028280620a00a060188294c0500620a12e146486041e840800621a5845460446614908c92285c0fc81824289025e089a58454604442890f2060a4e184970a390a850a03441032040510028180c42818c060cc0b2602900620a06218040c0c100640a21238e001c2500c38100f202001031c640080222a622053101003044c382070901000a080028400830),
  (0x62a3322b25898d19301a0a1808080808080ff, 0xf02006882020a2406402652248a0869848920e0411210da092030160943000a0529c8234c050b0560cb250403044e1820103035a18432040c903060f2041a092294c236c6000943005109152604802a0a6028059090110d19211549891f0a2460070990106e014a8060a90242481212708142800aad82813c141a6028051090250c060290101051203200502808058800625b90063c80b4c40870940531102bc800e1202004180010300028400282),
  (0x62a3322b258a8c96301a0a1808080808080ff, 0x5a5024100b06b40927428d301409f0221d8400ee00531101c440400142),
  (0x62a3322b45498d19301a0a1808080808080ff, 0x15e401),
  (0x62a3322b464a8c8e301a0a1808080808080ff, 0x174843f04815d081fc1104190a1f0481301487c5004190a0ba02330148208848308c00c8505d081980a4164605f02810ec202e808c190a0602904d411ac0c0805024e228000a0a15e0463a80a00830aea003888080028400282),
  (0x62a3322b85498c96301a0a1808080808080ff, 0x80c8210c0188500141134e08400284e2202),
  (0x62a3322b86498c8e301a0a1808080808080ff, 0x62180210a0188600140900a0880106000142),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok12 : ∀ p ∈ b12.map Prod.fst, Impossible p :=
  of_valid b12 (by decide +kernel)

private def b13 : List (Nat × Nat) := [
  (0x62a3322b864a8e07301a0a1808080808080ff, 0xd42eba02321509481b027098385305a224201116074853606c03101522a09c108d040098f8140848160080a9b81415d410ee440574053004c4109031ad02752602989a1100e4014c5e8942be0a81cc45081685e3818188a85042341850600e42e12068909a055a042381811d141a2d0890685fc058389825a2d08c84d02101c0212068406201446a8898100384442d2c10d40108d18828430a0c5148500704c12058909a04203804240d004c480264180a4288828044548026a08481a888a06029040509401320424141c8048026408482805051004c800a03005028108d0028288027408482a009d00140600a056a4c00c0521080e04015020088bc2603e12819098107210000504001420e410072040010600040c),
  (0x62a3322b864b0d07301a0a1808080808080ff, 0x1a820),
  (0x62a3322b868a8d07301a0a1808080808080ff, 0x14f401),
  (0x62a3323315898d19301a0a1808080808080ff, 0x16e401),
  (0x62a33233158a8c96301a0a1808080808080ff, 0x16d401),
  (0x62a3323325494e19301a0a1808080808080ff, 0x3024018220cca006641003044018120cca00664100505002818020a44003127880be4281001410005080081800830),
  (0x62a332332588ce19301a0a1808080808080ff, 0xc63000b09005051246040402c06318248c081006421d0820c889864040a8506190102a14003024018229e202b0e043282800083000206410d018704000142),
  (0x62a3323325894d19301a0a1808080808080ff, 0x2a8b800f00250c0030164015020e28003024c0a8840d08010428082908530702a93800f00250c003026401110060890054005527001e004a1800684c8022200c1112e24503140028142004c7a8204d09100d8480228308122000780028140180b04a18003024003c0605442068410344081a028e4a0f8a2076480b9486106889006048110d0018229e280c7150408a0c20488001e007148d071401d5023620578a2040078020484a5448806088182a08122209430400c180502808058020a4400313c4503e4281b7200de9000008193a404b42040020c00028400282),
  (0x62a33233258a4c96301a0a1808080808080ff, 0x86302),
  (0x62a33233262b0c8e301a0a1808080808080ff, 0x8a302),
  (0x62a3323345298d19301a0a1808080808080ff, 0x176401),
  (0x62a332334548ce19301a0a1808080808080ff, 0x3120c5a030080130100688006274230586404128608e2a0d6310248c09589410218302015248c09484500402a00604a7880a5b81161c083c9025b70027a409b42020020c20868000282000a1001032f480104302),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok13 : ∀ p ∈ b13.map Prod.fst, Impossible p :=
  of_valid b13 (by decide +kernel)

private def b14 : List (Nat × Nat) := [
  (0x62a3323345494d19301a0a1808080808080ff, 0x17a401),
  (0x62a33233454a4c96301a0a1808080808080ff, 0x179401),
  (0x62a332334588cd19301a0a1808080808080ff, 0x13e401),
  (0x62a33233462a8c8e301a0a1808080808080ff, 0x175401),
  (0x62a33233464a4c8e301a0a1808080808080ff, 0x86302),
  (0x62a3323384c8ce19301a0a1808080808080ff, 0x12c404),
  (0x62a3323384c94d19301a0a1808080808080ff, 0x128404),
  (0x62a3323385298c96301a0a1808080808080ff, 0x8a302),
  (0x62a3323385494c96301a0a1808080808080ff, 0x16d401),
  (0x62a332338588cc96301a0a1808080808080ff, 0x42180210a0028220842800a0480106000142),
  (0x62a3323386298c8e301a0a1808080808080ff, 0x8a302),
  (0x62a33233862a8e07301a0a1808080808080ff, 0x88302),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok14 : ∀ p ∈ b14.map Prod.fst, Impossible p :=
  of_valid b14 (by decide +kernel)

private def b15 : List (Nat × Nat) := [
  (0x62a33233862b0d07301a0a1808080808080ff, 0x167401),
  (0x62a3323386494c8e301a0a1808080808080ff, 0x61408),
  (0x62a33233864a4e07301a0a1808080808080ff, 0x8121040911000c400a030010300050400142),
  (0x62a332338688cc8e301a0a1808080808080ff, 0x61408),
  (0x62a33233868a4d07301a0a1808080808080ff, 0x16b401),
  (0x62a3324b25898c96301a0a1808080808080ff, 0xa2302),
  (0x62a3324b45498c96301a0a1808080808080ff, 0x15d401),
  (0x62a3324b464a8e07301a0a1808080808080ff, 0x1404d010109200a8288980e28022004c080849004441006800a0534d025c5020574090f410674404010601ec00d0981c7d0040050400142),
  (0x62a3324b464b0d07301a0a1808080808080ff, 0x11f401),
  (0x62a3324b86498e07301a0a1808080808080ff, 0x111200888801406022240050280081800142),
  (0x62a3324b864b0b07301a0a1808080808080ff, 0x80848405208022200a0551d027426060242487a0287a0800106000282),
  (0x62a3324b86898d07301a0a1808080808080ff, 0x14f401),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok15 : ∀ p ∈ b15.map Prod.fst, Impossible p :=
  of_valid b15 (by decide +kernel)

private def b16 : List (Nat × Nat) := [
  (0x62a3324b868a8b07301a0a1808080808080ff, 0x14f401),
  (0x62a3324b868c8707301a0a1808080808080ff, 0x405202021206230200888010600140ad0981d2d0240028400282),
  (0x62a3325325894c96301a0a1808080808080ff, 0x938618ea20da5205c710048098900620201609e813970213420c5a10432024801428b4208208c4b8a406080580cc24640418082900410aca830820160200c84f029cb8109818480285060418b4208288849005400282235c08ec5015670433d4015dc00ce50169a81200830bca000010300028400282),
  (0x62a33253262b0e07301a0a1808080808080ff, 0x88302),
  (0x62a3325345494c96301a0a1808080808080ff, 0x15d401),
  (0x62a332534588cc96301a0a1808080808080ff, 0xc4281818480284818860acc2029c80c2a815e0a812dc04f8e006d3803e18810c42825c08c05044028124bc10db5005a70433d40135c08d65023086050434096a028020c00050400142),
  (0x62a33253462a8e07301a0a1808080808080ff, 0x88302),
  (0x62a33253462b0d07301a0a1808080808080ff, 0x157401),
  (0x62a33253464a4e07301a0a1808080808080ff, 0x19d101),
  (0x62a3325384c94c96301a0a1808080808080ff, 0xf3801),
  (0x62a3325386298e07301a0a1808080808080ff, 0x88302),
  (0x62a33253862b0b07301a0a1808080808080ff, 0x167401),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok16 : ∀ p ∈ b16.map Prod.fst, Impossible p :=
  of_valid b16 (by decide +kernel)

private def b17 : List (Nat × Nat) := [
  (0x62a3325386494e07301a0a1808080808080ff, 0xdc480c013200829002828302440050180078180384302446a44140829001406800622ea084210a0f2811ce0a08010300028400282),
  (0x62a332538688ce07301a0a1808080808080ff, 0x1a820),
  (0x62a3325386894d07301a0a1808080808080ff, 0x9a8339c121b1a08981241e5023e34016d410f14c0401061dc081e7800fc8207c25039d10100a055350270a60400282),
  (0x62a33253868a4b07301a0a1808080808080ff, 0x1e5201),
  (0x62a33253868c4707301a0a1808080808080ff, 0x84302),
  (0x62a52a1b45894e19301a0a1808080808080ff, 0x18302990460c8c12c711249c832c18240a0b00401a183049484c08e2a0d210523889296429060a8302050200d008058604422580ac182a0c089000c11020160030241a8100041806e08240701243020d0240105203a2801f008000a1000a08008181a808),
  (0x62a52a2b25894e19301a0a1808080808080ff, 0x24302),
  (0x62a52a2b4588ce19301a0a1808080808080ff, 0x181200c11306a018340820288800627910167828200830000a106a020005040040c),
  (0x62a52a2b45894d19301a0a1808080808080ff, 0x24302),
  (0x62a52a2b458a4c96301a0a1808080808080ff, 0x30a81185500003c0801a2062122006881212a0803420089964246c0890020a800a0883c204028129f080ce502440511000c4f0a02cf050400819e94010f408000a080106000142),
  (0x62a52a2b84c94e19301a0a1808080808080ff, 0x24302),
  (0x62a52a2b85894c96301a0a1808080808080ff, 0x24302),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok17 : ∀ p ∈ b17.map Prod.fst, Impossible p :=
  of_valid b17 (by decide +kernel)

private def b18 : List (Nat × Nat) := [
  (0x62a52a2b862b0e07301a0a1808080808080ff, 0x16810),
  (0x62a52a4b45894c96301a0a1808080808080ff, 0x1f804c751043e813c38059c4a0810429c500948444a426038880b209801f4080c424288819c5008363031014806214005044028129c4a098a0503109002822c00700401a2512a2e28040c42400a088200d008058020a440031322808e2a008ea04b8a0403c280e2280002060020c00050400142),
  (0x62a52a4b462b0e07301a0a1808080808080ff, 0x4dc1099644682e0b455050ba84b0b01185900e0a804dc1099e04439280c0884b01c04533055504661016a226005a1000a22cc088433c08e4130320889904c00202c2012a0088a90034430905011150c002d444440803410025181028c0824c82222012a0200d1904246044219e04732441904a00419110126288829000c4a220a101250080b1400d0a224808084a009900140600a0547450652607e12810014100050a5a602168200b4080010300106016808),
  (0x62a52a4b86894e07301a0a1808080808080ff, 0x1a820),
  (0x62a5321b25894e19301a0a1808080808080ff, 0x130a223128a042c808ca2010ba3201081191407814280a81011493c5019016047150448e05345046124402e44143140b1825f0144a0029005031900240141430a21100148042c800caa010b23601081191407814040190150c09342900ca804215008590800a4501504f140668a0b203408e2a0891c0885140c24882144802e4400505040098d8082480c1005030028280208502e44005050480988446c8104281e2044289000c110060480081924302001410005080106120380),
  (0x62a5321b45494e19301a0a1808080808080ff, 0xdb801),
  (0x62a5321b4588ce19301a0a1808080808080ff, 0x24302),
  (0x62a5321b45894d19301a0a1808080808080ff, 0x32905c90512b50825b8090ec04062120182a01402a2004c006048b70221d1409018201042ab8813203020041800a091a7043e2405901c0000a08002840040c),
  (0x62a5321b458a4c96301a0a1808080808080ff, 0x2c30593084940540295070c430572206a950359c0110103746206001895c841c8470a8501805025910a04005200a088bf0020142469c10f8501400819914040f4085650224860400142001410020c03d20120380),
  (0x62a5321b462b0c8e301a0a1808080808080ff, 0x2844b1302b29115d4a0295e0245620e2a5072ba04c7150482910014142004c03c41fa3100028120f081110320200d0800a41508b900261001481006804091400310af023f1401f0a02ea0a03506000040c0f480480e00010601e140aaa044a0c080028400282),
  (0x62a5321b84c94e19301a0a1808080808080ff, 0x42140210c01085000c110060480028400830),
  (0x62a5321b85894c96301a0a1808080808080ff, 0x42180310a0108600140900a0880106000142),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok18 : ∀ p ∈ b18.map Prod.fst, Impossible p :=
  of_valid b18 (by decide +kernel)

private def b19 : List (Nat × Nat) := [
  (0x62a5321b862b0e07301a0a1808080808080ff, 0x16810),
  (0x62a5321b86894c8e301a0a1808080808080ff, 0xdb801),
  (0x62a5321b868a4e07301a0a1808080808080ff, 0x1a820),
  (0x62a5322b25894d19301a0a1808080808080ff, 0x24302),
  (0x62a5322b258a4c96301a0a1808080808080ff, 0x191404),
  (0x62a5322b262b0c8e301a0a1808080808080ff, 0x22aa0a440c8801a218502a38a820e14807424010163115811c541070a403a120080b1882c08e620a012a0ce81347811cc610c725060060c0a31205191020580146251c5418e4a0e470132242a15c0861d082012a08f033e320102a24000f03c0d02614886061219c424038491c541f0b00f8c8067c2023e1090ac280b16260a1a06140a220640b142e3928391c04064a44705443004c0e10af1900912340c28143e1035d011856140146240c9480ac0a4d5014c8311e140508032028c48102c008122100e4000f0322c0b183400c215556040c2814158509e28082a18238a820e148074240385201d09100354070a403a120007811cc411f081ae808d50857912158c1a0056140308543842b88468472144146251c541cc610828c48102c00a86004091472504ce81347811801837850143020c66888c840a2088582e2251111700e140233a58742005448001e02a8c0c1c291882c08e2a08385201d091882c08e620c72504ce8134781180183460703d09020a122040b002844bc0d02804a8f0a40980a408013093a050990be403012642a47819c9902c60d03208481046802a2402a1801929093825f0940838523c64021842ac804208072040c0c05448001e00325202b029b1405220e478501440390800a48e2a0c73104c40551c541074240070a01c2151c541074240070a01c214440c822068473104c28154585005430472504ce81347811801830f840d74046d08d18aa03a002920060dc08d1551118b8c0c58856440d030a05306242546060e10a80183602341508551c1510508964d014ce813904240908b64028330501902848c181660810208d00a860040b002048b0162a0e148074240070a1318c2c3a1002a24620b010442c0a122040b002844bc0d02804a83014801016200188e320533884843190038491c54102a24038520ce813c1605e0d02b050910044c6418816285e470165460791c0530a05306090c4054440c8320c40b842e8f0220c948c821208072000781916058c1a00610aaa90a26140a0ac284f1404150c11c541801aa038522006a80e848070a403a120007811cc418e4a099d0268f02300306064a424e097c25020e148f19008610ab20108201c810303015120007800c9480ac0a6c501488391e1405100e420029238a831cc418e2a0c731041c2900e84833a04c725068f02300306800620f840d74046d08d18aa03a002920060d808d0c80222a888c5c6042c42b2206818502870856158508e0a8828c4819290158140823449501e8a0a190424220647850144039010064e4450d150103020d1c861c80126422820060c0c9480bc0aec501488191e1405100e42002900e22fe1421a280a47218720049003068006202a1801422408160050914715061998300344070850385201929082216c840a4003132202eaa303c8c0a83a1232602a0e10acc0a020885b200891c9418e2a0c73104ce813910174d4504003101c291000c44110b2a8c0f301800a322040b0000f0014225e068140254105220c05200141400a0c460c082b8111c541070a403a420146251c54100e140151201c2900c94805189020488102c06740900a0a400c188f0332a30310144080828007a1003542004c4003107c206ba02368468c5501d0014900306e0468e40111544462e30216215910340c28143842b0ac28470544c0520014140202c01216040414081220141100a04aca811e540100418000508005040040c),
  (0x62a5322b45494d19301a0a1808080808080ff, 0x1da401),
  (0x62a5322b454a4c96301a0a1808080808080ff, 0x1d9401),
  (0x62a5322b4588cd19301a0a1808080808080ff, 0x66420050285b811e92021e4426086082020a821815e10267a2020040c),
  (0x62a5322b462a8c8e301a0a1808080808080ff, 0x1d5401),
  (0x62a5322b84c8ce19301a0a1808080808080ff, 0x108500843000604880131000c4960a04b1011d4812d3811002060020c00050400142),
  (0x62a5322b84c94d19301a0a1808080808080ff, 0x24302),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok19 : ∀ p ∈ b19.map Prod.fst, Impossible p :=
  of_valid b19 (by decide +kernel)

private def b20 : List (Nat × Nat) := [
  (0x62a5322b85298c96301a0a1808080808080ff, 0x1e5401),
  (0x62a5322b85494c96301a0a1808080808080ff, 0xdb801),
  (0x62a5322b8588cc96301a0a1808080808080ff, 0x62140210c0188500141100a0480106000142),
  (0x62a5322b86298c8e301a0a1808080808080ff, 0x1e5401),
  (0x62a5322b862a8e07301a0a1808080808080ff, 0xf0260a8488b52441000c42004c7c120728889d44400e0a80604488e833a9204c6902c0132042415004c800a0300502bc25038d405f4900f15015c6812d6810d49800020c2426049e82173a008010300050400142),
  (0x62a5322b862b0d07301a0a1808080808080ff, 0x4091020580caa121c9100498be24855009514741123a0c83c09ca9120804a8cd00a7c1207a49015641138454e2089029051920144025406208aad020400980c43005214200188608a80c4304003100502802824c5a02ea4817c0d038b205109050010338680be92010041800502a4260565408f0940cb4c040050400142),
  (0x62a5322b86494c8e301a0a1808080808080ff, 0x24302),
  (0x62a5322b864a4e07301a0a1808080808080ff, 0x1984850423405058200989004c8cc402062092a098a21206f8240d013402d02598804a026440031031049504c5109037c1206809a01481208428042182809a0041128026419c02ea09a3504c54050b741306809a014812e8260a0285831028168120c4300211a0282c014850a02680104490142c6700b0141400a062009902120a80264005018028146740971a04f94807c68032130200206000a080028400830),
  (0x62a5322b8688cc8e301a0a1808080808080ff, 0x1ad401),
  (0x62a5322b868a4d07301a0a1808080808080ff, 0x1cb401),
  (0x62a5323384a8ce19301a0a1808080808080ff, 0x42180210a001812084300060880028400830),
  (0x62a5323385294c96301a0a1808080808080ff, 0xa1404),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok20 : ∀ p ∈ b20.map Prod.fst, Impossible p :=
  of_valid b20 (by decide +kernel)

private def b21 : List (Nat × Nat) := [
  (0x62a5323386294c8e301a0a1808080808080ff, 0x61408),
  (0x62a53233862a4e07301a0a1808080808080ff, 0x1c140),
  (0x62a5324b262b0e07301a0a1808080808080ff, 0x29307f0902b0a0924a22bc1605cca0211d064c0510428a096888d944405e2062f00796882d92054ce0271c8c10c8854b4446c91231c941960a8a60a80210a8201d0900aa401320ae812602882004c30b010c5025444c01388990a282ca220003c061b02aac814007801910a314094b4444c51201750849a128411a005829e0a818e4a08ac81f10580ab007900ca06442b20909004c82ba04a6a0943020c4049408234620a13105801f00b4091531d02501129900843014401016200188c0ca00b60818a04a889802f10321450000f02ca221183400342819a0545e00f904448026478224502c51444903014410026102454628126160230a05288891e08916140a2058a2888a0040588006201a140c51209b82133c08a01290208c9004c8a220c00a0a0cd02a428904dc10c94450c0511c160554550882888c0511e1205a220a620a80889306001a30905184818089b06001a3090518481830289444c0a224447441602e091550514985980a20208d016c1004170782a04007811c9418c1a019e0445260fe12058aa828411a03220c4049408234641210c0510040580ba0c9012503020c10468c82424013220098802828c8012660880c05101046880062620a803220d900a0040b06400901024404454a220a1002628882861206301050101620018944450a2248080a4040425004c800a0300502a526072d301f4900c74504010600040c9e880f84a040028400282),
  (0x62a5324b4588cc96301a0a1808080808080ff, 0x195601c2b02475104352800450a020836158142a8901e14982182400310b6813e0a81ace0016e027a7003e08914b111880a40310a0028220140925e085a70435d401aca04410c0b2a80a00282000a1410d000081800830),
  (0x62a5324b462a8e07301a0a1808080808080ff, 0xd7401),
  (0x62a5324b462b0d07301a0a1808080808080ff, 0x157401),
  (0x62a5324b84c94c96301a0a1808080808080ff, 0x189404),
  (0x62a5324b86298e07301a0a1808080808080ff, 0x4444022244013200280c0140a94981800a080081800142),
  (0x62a5324b862b0b07301a0a1808080808080ff, 0xcd0128090a0088a8003c096882ea4816e90239a8210a40c180a226822a29307ba088980a2010244024282004c4bc0163c28282484001e04b44175240b004c40222a51124080931000c4a222808084a782832d301f8140f0d017d24033d101f094080502a526074740900418000a080081800142),
  (0x62a5324b86494e07301a0a1808080808080ff, 0x2164786807e1103001c4001e0400e1200990f380102a24010523c3402042c8f84408c264200990f380102a24010520050500281831c09f413042122589905014144013200078176011020a4414d00210c188060c4022042142009900140600a0500a0a8050300544871c01d01340801300140abb00884214040425e12813b408794805e50220040c829810020c00050400142),
  (0x62a5324b8688ce07301a0a1808080808080ff, 0x1a820),
  (0x62a5324b86894d07301a0a1808080808080ff, 0x1cb401),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok21 : ∀ p ∈ b21.map Prod.fst, Impossible p :=
  of_valid b21 (by decide +kernel)

private def b22 : List (Nat × Nat) := [
  (0x62a5324b868a4b07301a0a1808080808080ff, 0x1cb401),
  (0x62a5324b868c4707301a0a1808080808080ff, 0x1cb401),
  (0x62a5325386294e07301a0a1808080808080ff, 0xf8240fc120431204028280140d00a0a00829010850040b060138035045000c400a033ca041c5801e3401869810020c00050400142),
  (0x62a54663454a4e07301a0a1808080808080ff, 0xbb401),
  (0x62a546634588cc8e301a0a1808080808080ff, 0x9dc0095842c0820cc02840c424400313e1103808d00141135808c05024d682179410ed50072a80a3b811e2140410d025281104302004180010300050400142),
  (0x62a54663458a4d07301a0a1808080808080ff, 0x13b401),
  (0x62a5466384c94c8e301a0a1808080808080ff, 0x42180210a0108500141100a0480106000142),
  (0x62a5466385298e07301a0a1808080808080ff, 0x4448022224013200280c0140aa49818010300050400142),
  (0x62a5466385494e07301a0a1808080808080ff, 0xe01c00344480a214041480408b080263419821885069411cf1106509800140680264005018ce0172f401a29813ea0045e812ba81157a00ea5015e50436530100206784a040050400142),
  (0x62a546638588ce07301a0a1808080808080ff, 0x1a810),
  (0x62a5466385894d07301a0a1808080808080ff, 0x3c24236521195a08cd130608d81900e0c900a1d2223e4023900d0060890822600a20c108600c428601313009c040222c1a128244587111018818c90122012918504574281d5a00f90a065e803f2081f0940fcc007c68020510af940080502a5a8134530201412594c05e5043a340500418000508005040040c),
  (0x62a54663858a4b07301a0a1808080808080ff, 0x568332b41190b288505825a82020098400522002904093021618018157c8207e6003e1281201110090934680b653017941080502a8a6072b40900418000a08002840040c),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok22 : ∀ p ∈ b22.map Prod.fst, Impossible p :=
  of_valid b22 (by decide +kernel)

private def b23 : List (Nat × Nat) := [
  (0x62a54663862b0707301a0a1808080808080ff, 0x48302),
  (0x62a54663868a4707301a0a1808080808080ff, 0x1ab401),
  (0x62a9321b4588cd19301a0a1808080808080ff, 0x1da401),
  (0x62a9321b84c8ce19301a0a1808080808080ff, 0x24302),
  (0x62a9321b84c94d19301a0a1808080808080ff, 0x1ea401),
  (0x62a9321b85298c96301a0a1808080808080ff, 0x1e5401),
  (0x62a9321b85494c96301a0a1808080808080ff, 0x16d401),
  (0x62a9321b8588cc96301a0a1808080808080ff, 0xdb801),
  (0x62a9321b862a8e07301a0a1808080808080ff, 0x20c8810244804a4f0340d954000280d000c496882fa4806ca808d2820d4980800a080028520380),
  (0x62a9321b862b0d07301a0a1808080808080ff, 0x1c7401),
  (0x62a9322b84c8cd19301a0a1808080808080ff, 0x3e02241880c0040c8f022c00310188892c404f5200cb05000050400142),
  (0x62a9322b8548cc96301a0a1808080808080ff, 0x62140210c0108600140900a0880028400830),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok23 : ∀ p ∈ b23.map Prod.fst, Impossible p :=
  of_valid b23 (by decide +kernel)

private def b24 : List (Nat × Nat) := [
  (0x62a9322b862a8d07301a0a1808080808080ff, 0x16810),
  (0x62a9323384a8cd19301a0a1808080808080ff, 0x430d0008289043040020602042bd08130c302),
  (0x62a932338528cc96301a0a1808080808080ff, 0xe1408),
  (0x62a93233862a4d07301a0a1808080808080ff, 0x1e3401),
  (0x62a9324b84c8cc96301a0a1808080808080ff, 0x222120842838a8020868000142),
  (0x62a9324b86298d07301a0a1808080808080ff, 0x1c7401),
  (0x62a9324b862a8b07301a0a1808080808080ff, 0x35240a6038822a8ce680940aa2808122012122002a00604c800a82004c2092223c28282484001e04f80175240b2d105802627c0a065a6033c140d4980d1d017d24020140ae1a04ca4c0fc25033d101002060020c00028400282),
  (0x62a9324b8648ce07301a0a1808080808080ff, 0x78680600990e0a800842838280a809a010850101094013200280c0140af0940c10d0208604c280800206000a0800284c2810),
  (0x62a9324b86494d07301a0a1808080808080ff, 0x1e5201),
  (0x62a9324b864a4b07301a0a1808080808080ff, 0x24302),
  (0x62a9324b864c4707301a0a1808080808080ff, 0x4009880062671104292201490280b820244981a2140c106ce030e21282001884009840b144013100602cc2c081010900502a4a607c3409f9400fc8207c2503f3001002060090531680ba5301794088020c00050400142),
  (0x62a9324b8688cd07301a0a1808080808080ff, 0x1cb401),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok24 : ∀ p ∈ b24.map Prod.fst, Impossible p :=
  of_valid b24 (by decide +kernel)

private def b25 : List (Nat × Nat) := [
  (0x62a9325384a8cc96301a0a1808080808080ff, 0xf3801),
  (0x62a932538628ce07301a0a1808080808080ff, 0x7c1205c150a804a48026249129600991308240902c01442900950c2a020c430020583009c01882200a0340132002814e3408f1a00c30c0985040008306940838b003c2c030434000141000509850100040c),
  (0x62a9325386294d07301a0a1808080808080ff, 0x1e3401),
  (0x62a93253862a4b07301a0a1808080808080ff, 0x1e3401),
  (0x62b1161b85898c96301a0a1808080808080ff, 0x10183080a10804154d409b0181480e000081800282),
  (0x62b1161b864b0e07301a0a1808080808080ff, 0x61302),
  (0x62b1161b868b0d07301a0a1808080808080ff, 0x61302),
  (0x62b11a1b84c94e19301a0a1808080808080ff, 0x168404),
  (0x62b11a1b85894c96301a0a1808080808080ff, 0x1e9000f088202242c850120380),
  (0x62b11a1b862b0e07301a0a1808080808080ff, 0x61404),
  (0x62b11a2b84c94d19301a0a1808080808080ff, 0x24302),
  (0x62b11a2b85298c96301a0a1808080808080ff, 0x145404),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok25 : ∀ p ∈ b25.map Prod.fst, Impossible p :=
  of_valid b25 (by decide +kernel)

private def b26 : List (Nat × Nat) := [
  (0x62b11a2b85494c96301a0a1808080808080ff, 0x24302),
  (0x62b11a2b8588cc96301a0a1808080808080ff, 0x16d401),
  (0x62b11a2b862a8e07301a0a1808080808080ff, 0x61408),
  (0x62b11a2b862b0d07301a0a1808080808080ff, 0x61408),
  (0x62b1261b86898e07301a0a1808080808080ff, 0x125404),
  (0x62b1261b868b0b07301a0a1808080808080ff, 0x24240121404248804848024280849104244a42a0832827012120ca09c100d1202c01090508081a001898e440ce220480510080b1f00901090507240a426080c90a60448411341810240083007604072042407000040c0e40467a004028150f409b09810721000050400142),
  (0x62b1262b86498e07301a0a1808080808080ff, 0x11120088880140a92a04484c080081800142),
  (0x62b1262b864b0b07301a0a1808080808080ff, 0x20228101120188600a4284003103104840212201480520603d0410f4050041808082a4e81321302cf4000010300028400282),
  (0x62b1262b86898d07301a0a1808080808080ff, 0x11110088900140ab09814b50240081800142),
  (0x62b1262b868a8b07301a0a1808080808080ff, 0x801a22213672444a1e8100a40a2022831898218860084281a442fa8408a84590222c0520535098221206802626a90860068808068cb00ae609853d02394050ca02810084b304c2402120720c64099600688044580f404009090310519c141c72205705068860804458801a2510d00100d0044588026230088800780148504051165014080520c081287a02801030424152f4010f41000502a5681321302cf4008020c00028400282),
  (0x62b1262b868c8707301a0a1808080808080ff, 0xc7220b02048188c0024180120c009050804241e8201010500502b3d0012b409909810010300028400830),
  (0x62b1263386298e07301a0a1808080808080ff, 0x125404),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok26 : ∀ p ∈ b26.map Prod.fst, Impossible p :=
  of_valid b26 (by decide +kernel)

private def b27 : List (Nat × Nat) := [
  (0x62b12633862b0b07301a0a1808080808080ff, 0x81220409080140aa4981c9d0240081800282),
  (0x62b1263386494e07301a0a1808080808080ff, 0x81220409080140a829814950200081800282),
  (0x62b126338688ce07301a0a1808080808080ff, 0x125404),
  (0x62b1263386894d07301a0a1808080808080ff, 0x81220409080140a829814b50240081800282),
  (0x62b12633868a4b07301a0a1808080808080ff, 0x44302),
  (0x62b12633868c4707301a0a1808080808080ff, 0x81220409080140aa2981cad0240081800282),
  (0x62b12a1b86894e07301a0a1808080808080ff, 0x25302),
  (0x62b12a2b862b0b07301a0a1808080808080ff, 0x167401),
  (0x62b12a2b86494e07301a0a1808080808080ff, 0x25302),
  (0x62b12a2b8688ce07301a0a1808080808080ff, 0x25302),
  (0x62b12a2b86894d07301a0a1808080808080ff, 0x25302),
  (0x62b12a2b868a4b07301a0a1808080808080ff, 0x788a040702c0a448001e0514897a014007907cd050872480110b0003c00c4300421425a282900d0821a21008588b40e0812a2024c062180210a92d141968a0842153a0180900e055414f4028181028188280121266a087c45020381605224000f03a0121d009002089501340ab00fd00900a40903609e34982030260a411302241011402148801c136b11065aa039c06101c13009090100d00381608430042143582832d14105224400312d680363405f2900f90a065a6022020a00a054ad026426040040cb29800005080050400830),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok27 : ∀ p ∈ b27.map Prod.fst, Impossible p :=
  of_valid b27 (by decide +kernel)

private def b28 : List (Nat × Nat) := [
  (0x62b12a2b868c4707301a0a1808080808080ff, 0x549304060340d428b29808505400824500344001e00211a0108d145225b2980d14c141a85014150042340305200078004122e80505c9204350291a4c101c0b74024200688084640d41206e01fa014008068020b04213802904484a22084282403428a44a0c14804234000f03a0120041220a411202241011402148842c13a40343c8502201c8e80500350a0282a0041220a4110421428a44a0c14802091670187a004808468968a04f05060018954215a812a8201a019054402162010b740140100d1000c4e800a0620a3a5020024140120c18d012d68020040c1010500502a56813253020041818d0200028400282),
  (0x62b12a4b86894b07301a0a1808080808080ff, 0xf408),
  (0x62b1321b862b0b07301a0a1808080808080ff, 0xd4810),
  (0x62b1321b8688ce07301a0a1808080808080ff, 0x25302),
  (0x62b1321b86894d07301a0a1808080808080ff, 0x25302),
  (0x62b1321b868a4b07301a0a1808080808080ff, 0x1b20f000c4a6a2087248101121da0818e8a0d8d2073828321504f1240f90a05bd002d8810f2900c80e000484965301b1a02b62080028154b409ed400484c080050400142),
  (0x62b1321b868c4707301a0a1808080808080ff, 0xd291191a82909220108d1224a52004c748241b520358541901a05613044040d000c4ed20005240901140024140120c471184292201490240450010580082452038031a04362042c680ad88200041800502a96813da80190981000a08002840040c),
  (0x62b1322b862a8b07301a0a1808080808080ff, 0xdd01088481b3c00ac0818aa288c20990210c0e0222ab22045154501445217000a2ccb80a80a8a339e0056040c00909004850024240121402048bac802024240121406208ace803474056f400a7a084010602020a00a0558d0273d003213026b4088010300028400282),
  (0x62b1322b864a4b07301a0a1808080808080ff, 0x62180210a007817f1240a02888210a005a17001e001044901141f20810c40a00c0a901121452148698286a0a3a8423d48112004c0852204240df40112024a50134029025f2081fb000953056aa40a40494b1a40a403808b82b2534140511789205c054165601b3a00810540082241c1600c41230285e4a68365441480700505800822414812084300421404240d000c44845003205b3014040098a0268101253e802214812f9040fd80044240d000c4cd012302060048499882001214790a06ca603e52011090500502a4a6056340900418000a08002840040c),
  (0x62b13233862a4b07301a0a1808080808080ff, 0x1c140),
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ok28 : ∀ p ∈ b28.map Prod.fst, Impossible p :=
  of_valid b28 (by decide +kernel)

private def allReps : List Nat :=
  b0.map Prod.fst ++
  b1.map Prod.fst ++
  b2.map Prod.fst ++
  b3.map Prod.fst ++
  b4.map Prod.fst ++
  b5.map Prod.fst ++
  b6.map Prod.fst ++
  b7.map Prod.fst ++
  b8.map Prod.fst ++
  b9.map Prod.fst ++
  b10.map Prod.fst ++
  b11.map Prod.fst ++
  b12.map Prod.fst ++
  b13.map Prod.fst ++
  b14.map Prod.fst ++
  b15.map Prod.fst ++
  b16.map Prod.fst ++
  b17.map Prod.fst ++
  b18.map Prod.fst ++
  b19.map Prod.fst ++
  b20.map Prod.fst ++
  b21.map Prod.fst ++
  b22.map Prod.fst ++
  b23.map Prod.fst ++
  b24.map Prod.fst ++
  b25.map Prod.fst ++
  b26.map Prod.fst ++
  b27.map Prod.fst ++
  b28.map Prod.fst

private theorem impossible_append {xs ys : List Nat}
    (hxs : ∀ p ∈ xs, Impossible p) (hys : ∀ p ∈ ys, Impossible p) :
    ∀ p ∈ xs ++ ys, Impossible p := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hxs p hp
  · exact hys p hp

set_option maxHeartbeats 4000000 in
private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  unfold allReps
  exact (impossible_append
    (impossible_append
      (impossible_append
        (impossible_append
          (impossible_append
            (impossible_append
              (impossible_append
                (impossible_append
                  (impossible_append
                    (impossible_append
                      (impossible_append
                        (impossible_append
                          (impossible_append
                            (impossible_append
                              (impossible_append
                                (impossible_append
                                  (impossible_append
                                    (impossible_append
                                      (impossible_append
                                        (impossible_append
                                          (impossible_append
                                            (impossible_append
                                              (impossible_append
                                                (impossible_append
                                                  (impossible_append
                                                    (impossible_append
                                                      (impossible_append
                                                        (impossible_append
                                                          ok0 ok1) ok2) ok3) ok4) ok5) ok6) ok7) ok8) ok9) ok10) ok11) ok12) ok13) ok14) ok15) ok16) ok17) ok18) ok19) ok20) ok21) ok22) ok23) ok24) ok25) ok26) ok27) ok28)

-- 探索中に代表の検索木を組み立て直さないようにし、一致はLeanで証明する。
private def certTree : SetTree :=
  .node 0x62a3323384c8ce19301a0a1808080808080ff
    (.node 0x62992a1b462b0c96301a0a1808080808080ff
      (.node 0x6299161b868c8c8e301a0a1808080808080ff
        (.node 0x62951a2b86298e19301a0a1808080808080ff
          (.node 0x62931a2b868a8c96301a0a1808080808080ff
            (.node 0x62931a2b464a8e19301a0a1808080808080ff
              (.node 0x62931a1b464b0e19301a0a1808080808080ff
                (.node 0x628d161b868b0d19301a0a1808080808080ff
                  (.node 0x628d161b864b0e19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62931a1b868b0c96301a0a1808080808080ff
                  (.node 0x62931a1b86898e19301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62931a2b864b0c96301a0a1808080808080ff
                (.node 0x62931a2b86498e19301a0a1808080808080ff
                  (.node 0x62931a2b464b0d19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62931a2b86898d19301a0a1808080808080ff .empty .empty)))
            (.node 0x62951a1b86894e19301a0a1808080808080ff
              (.node 0x6295161b86898e19301a0a1808080808080ff
                (.node 0x6295161b464b0e19301a0a1808080808080ff
                  (.node 0x62931a2b868c8c8e301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62951a1b462b0e19301a0a1808080808080ff
                  (.node 0x6295161b868b0c96301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62951a2b462b0d19301a0a1808080808080ff
                (.node 0x62951a2b462a8e19301a0a1808080808080ff
                  (.node 0x62951a2b262b0e19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62951a2b464a4e19301a0a1808080808080ff .empty .empty))))
          (.node 0x6295263346298e19301a0a1808080808080ff
            (.node 0x62951a2b868c4c8e301a0a1808080808080ff
              (.node 0x62951a2b8688ce19301a0a1808080808080ff
                (.node 0x62951a2b86494e19301a0a1808080808080ff
                  (.node 0x62951a2b862b0c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62951a2b868a4c96301a0a1808080808080ff
                  (.node 0x62951a2b86894d19301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x6295262b86898c96301a0a1808080808080ff
                (.node 0x6295262b464b0c96301a0a1808080808080ff
                  (.node 0x6295262b46498e19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x6295262b868c8e07301a0a1808080808080ff .empty .empty)))
            (.node 0x6299161b464b0d19301a0a1808080808080ff
              (.node 0x6295263386894c96301a0a1808080808080ff
                (.node 0x6295263346494e19301a0a1808080808080ff
                  (.node 0x62952633462b0c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x6299161b464a8e19301a0a1808080808080ff
                  (.node 0x62952633868c4e07301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x6299161b86898d19301a0a1808080808080ff
                (.node 0x6299161b864b0c96301a0a1808080808080ff
                  (.node 0x6299161b86498e19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x6299161b868a8c96301a0a1808080808080ff .empty .empty)))))
        (.node 0x62991a2b8688cd19301a0a1808080808080ff
          (.node 0x62991a1b868c4c8e301a0a1808080808080ff
            (.node 0x62991a1b862b0c96301a0a1808080808080ff
              (.node 0x62991a1b462b0d19301a0a1808080808080ff
                (.node 0x62991a1b462a8e19301a0a1808080808080ff
                  (.node 0x62991a1b262b0e19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62991a1b86298e19301a0a1808080808080ff
                  (.node 0x62991a1b464a4e19301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62991a1b86894d19301a0a1808080808080ff
                (.node 0x62991a1b8688ce19301a0a1808080808080ff
                  (.node 0x62991a1b86494e19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62991a1b868a4c96301a0a1808080808080ff .empty .empty)))
            (.node 0x62991a2b862a8c96301a0a1808080808080ff
              (.node 0x62991a2b462a8d19301a0a1808080808080ff
                (.node 0x62991a2b262b0d19301a0a1808080808080ff
                  (.node 0x62991a2b262a8e19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62991a2b86298d19301a0a1808080808080ff
                  (.node 0x62991a2b464a4d19301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62991a2b864a4c96301a0a1808080808080ff
                (.node 0x62991a2b86494d19301a0a1808080808080ff
                  (.node 0x62991a2b8648ce19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62991a2b864c4c8e301a0a1808080808080ff .empty .empty))))
          (.node 0x62992633462a8c96301a0a1808080808080ff
            (.node 0x6299262b464a8c96301a0a1808080808080ff
              (.node 0x6299261b86898c96301a0a1808080808080ff
                (.node 0x6299261b464b0c96301a0a1808080808080ff
                  (.node 0x6299261b46498e19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x6299262b46498d19301a0a1808080808080ff
                  (.node 0x6299261b868c8e07301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62992633262b0c96301a0a1808080808080ff
                (.node 0x6299262b868c8d07301a0a1808080808080ff
                  (.node 0x6299262b86498c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x6299263346298d19301a0a1808080808080ff .empty .empty)))
            (.node 0x6299263386298c96301a0a1808080808080ff
              (.node 0x62992633464a4c96301a0a1808080808080ff
                (.node 0x6299263346494d19301a0a1808080808080ff
                  (.node 0x629926334648ce19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62992633464c4c8e301a0a1808080808080ff .empty .empty))
              (.node 0x629926338688cc96301a0a1808080808080ff
                (.node 0x62992633864c4e07301a0a1808080808080ff
                  (.node 0x6299263386494c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62992633868c4d07301a0a1808080808080ff .empty .empty))))))
      (.node 0x62a32a3384c94e19301a0a1808080808080ff
        (.node 0x62a32633864b0e07301a0a1808080808080ff
          (.node 0x62992a2b864c4e07301a0a1808080808080ff
            (.node 0x62992a2b46494d19301a0a1808080808080ff
              (.node 0x62992a1b868c4e07301a0a1808080808080ff
                (.node 0x62992a1b86894c96301a0a1808080808080ff
                  (.node 0x62992a1b46494e19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62992a2b462a8c96301a0a1808080808080ff
                  (.node 0x62992a2b262b0c96301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62992a2b86298c96301a0a1808080808080ff
                (.node 0x62992a2b464c4c8e301a0a1808080808080ff
                  (.node 0x62992a2b464a4c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62992a2b86494c96301a0a1808080808080ff .empty .empty)))
            (.node 0x62992a4b868c4b07301a0a1808080808080ff
              (.node 0x62992a33462a4c96301a0a1808080808080ff
                (.node 0x62992a2b868c4d07301a0a1808080808080ff
                  (.node 0x62992a2b8688cc96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62992a4b464c4e07301a0a1808080808080ff
                  (.node 0x62992a3386294c96301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a32633458a8c96301a0a1808080808080ff
                (.node 0x62a3263345898d19301a0a1808080808080ff
                  (.node 0x62a3263325898e19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a3263385898c96301a0a1808080808080ff .empty .empty))))
          (.node 0x62a32a2b86898c8e301a0a1808080808080ff
            (.node 0x62a32a2b45898d19301a0a1808080808080ff
              (.node 0x62a32a1b868b0e07301a0a1808080808080ff
                (.node 0x62a32a1b45898e19301a0a1808080808080ff
                  (.node 0x62a32633868b0d07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a32a2b45498e19301a0a1808080808080ff
                  (.node 0x62a32a2b25898e19301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a32a2b85898c96301a0a1808080808080ff
                (.node 0x62a32a2b464b0c8e301a0a1808080808080ff
                  (.node 0x62a32a2b458a8c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a32a2b864b0e07301a0a1808080808080ff .empty .empty)))
            (.node 0x62a32a3345494e19301a0a1808080808080ff
              (.node 0x62a32a3315898e19301a0a1808080808080ff
                (.node 0x62a32a2b868b0d07301a0a1808080808080ff
                  (.node 0x62a32a2b868a8e07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a32a3345298e19301a0a1808080808080ff
                  (.node 0x62a32a3325894e19301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a32a33458a4c96301a0a1808080808080ff
                (.node 0x62a32a3345894d19301a0a1808080808080ff
                  (.node 0x62a32a334588ce19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a32a33462b0c8e301a0a1808080808080ff .empty .empty)))))
        (.node 0x62a3322b45498d19301a0a1808080808080ff
          (.node 0x62a3321b45898d19301a0a1808080808080ff
            (.node 0x62a32a4b464b0e07301a0a1808080808080ff
              (.node 0x62a32a3386894c8e301a0a1808080808080ff
                (.node 0x62a32a33862b0e07301a0a1808080808080ff
                  (.node 0x62a32a3385894c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a32a4b45898c96301a0a1808080808080ff
                  (.node 0x62a32a33868a4e07301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a3321b25898e19301a0a1808080808080ff
                (.node 0x62a32a4b868b0b07301a0a1808080808080ff
                  (.node 0x62a32a4b86898e07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a3321b45498e19301a0a1808080808080ff .empty .empty)))
            (.node 0x62a3321b868a8e07301a0a1808080808080ff
              (.node 0x62a3321b85898c96301a0a1808080808080ff
                (.node 0x62a3321b464b0c8e301a0a1808080808080ff
                  (.node 0x62a3321b458a8c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a3321b86898c8e301a0a1808080808080ff
                  (.node 0x62a3321b864b0e07301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a3322b25898d19301a0a1808080808080ff
                (.node 0x62a3322b25498e19301a0a1808080808080ff
                  (.node 0x62a3321b868b0d07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a3322b258a8c96301a0a1808080808080ff .empty .empty))))
          (.node 0x62a3323325894d19301a0a1808080808080ff
            (.node 0x62a3322b868a8d07301a0a1808080808080ff
              (.node 0x62a3322b86498c8e301a0a1808080808080ff
                (.node 0x62a3322b85498c96301a0a1808080808080ff
                  (.node 0x62a3322b464a8c8e301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a3322b864b0d07301a0a1808080808080ff
                  (.node 0x62a3322b864a8e07301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a3323325494e19301a0a1808080808080ff
                (.node 0x62a33233158a8c96301a0a1808080808080ff
                  (.node 0x62a3323315898d19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a332332588ce19301a0a1808080808080ff .empty .empty)))
            (.node 0x62a3323345494d19301a0a1808080808080ff
              (.node 0x62a3323345298d19301a0a1808080808080ff
                (.node 0x62a33233262b0c8e301a0a1808080808080ff
                  (.node 0x62a33233258a4c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a332334548ce19301a0a1808080808080ff .empty .empty))
              (.node 0x62a33233462a8c8e301a0a1808080808080ff
                (.node 0x62a332334588cd19301a0a1808080808080ff
                  (.node 0x62a33233454a4c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a33233464a4c8e301a0a1808080808080ff .empty .empty)))))))
    (.node 0x62a5324b862b0b07301a0a1808080808080ff
      (.node 0x62a52a4b45894c96301a0a1808080808080ff
        (.node 0x62a33253262b0e07301a0a1808080808080ff
          (.node 0x62a33233868a4d07301a0a1808080808080ff
            (.node 0x62a33233862a8e07301a0a1808080808080ff
              (.node 0x62a3323385494c96301a0a1808080808080ff
                (.node 0x62a3323385298c96301a0a1808080808080ff
                  (.node 0x62a3323384c94d19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a3323386298c8e301a0a1808080808080ff
                  (.node 0x62a332338588cc96301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a33233864a4e07301a0a1808080808080ff
                (.node 0x62a3323386494c8e301a0a1808080808080ff
                  (.node 0x62a33233862b0d07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a332338688cc8e301a0a1808080808080ff .empty .empty)))
            (.node 0x62a3324b864b0b07301a0a1808080808080ff
              (.node 0x62a3324b464a8e07301a0a1808080808080ff
                (.node 0x62a3324b45498c96301a0a1808080808080ff
                  (.node 0x62a3324b25898c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a3324b86498e07301a0a1808080808080ff
                  (.node 0x62a3324b464b0d07301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a3324b868c8707301a0a1808080808080ff
                (.node 0x62a3324b868a8b07301a0a1808080808080ff
                  (.node 0x62a3324b86898d07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a3325325894c96301a0a1808080808080ff .empty .empty))))
          (.node 0x62a3325386894d07301a0a1808080808080ff
            (.node 0x62a3325384c94c96301a0a1808080808080ff
              (.node 0x62a33253462a8e07301a0a1808080808080ff
                (.node 0x62a332534588cc96301a0a1808080808080ff
                  (.node 0x62a3325345494c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a33253464a4e07301a0a1808080808080ff
                  (.node 0x62a33253462b0d07301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a3325386494e07301a0a1808080808080ff
                (.node 0x62a33253862b0b07301a0a1808080808080ff
                  (.node 0x62a3325386298e07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a332538688ce07301a0a1808080808080ff .empty .empty)))
            (.node 0x62a52a2b45894d19301a0a1808080808080ff
              (.node 0x62a52a1b45894e19301a0a1808080808080ff
                (.node 0x62a33253868c4707301a0a1808080808080ff
                  (.node 0x62a33253868a4b07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a52a2b4588ce19301a0a1808080808080ff
                  (.node 0x62a52a2b25894e19301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a52a2b85894c96301a0a1808080808080ff
                (.node 0x62a52a2b84c94e19301a0a1808080808080ff
                  (.node 0x62a52a2b458a4c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a52a2b862b0e07301a0a1808080808080ff .empty .empty)))))
        (.node 0x62a5322b84c94d19301a0a1808080808080ff
          (.node 0x62a5321b862b0e07301a0a1808080808080ff
            (.node 0x62a5321b45894d19301a0a1808080808080ff
              (.node 0x62a5321b25894e19301a0a1808080808080ff
                (.node 0x62a52a4b86894e07301a0a1808080808080ff
                  (.node 0x62a52a4b462b0e07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a5321b4588ce19301a0a1808080808080ff
                  (.node 0x62a5321b45494e19301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a5321b84c94e19301a0a1808080808080ff
                (.node 0x62a5321b462b0c8e301a0a1808080808080ff
                  (.node 0x62a5321b458a4c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a5321b85894c96301a0a1808080808080ff .empty .empty)))
            (.node 0x62a5322b45494d19301a0a1808080808080ff
              (.node 0x62a5322b25894d19301a0a1808080808080ff
                (.node 0x62a5321b868a4e07301a0a1808080808080ff
                  (.node 0x62a5321b86894c8e301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a5322b262b0c8e301a0a1808080808080ff
                  (.node 0x62a5322b258a4c96301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a5322b462a8c8e301a0a1808080808080ff
                (.node 0x62a5322b4588cd19301a0a1808080808080ff
                  (.node 0x62a5322b454a4c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a5322b84c8ce19301a0a1808080808080ff .empty .empty))))
          (.node 0x62a5323384a8ce19301a0a1808080808080ff
            (.node 0x62a5322b862b0d07301a0a1808080808080ff
              (.node 0x62a5322b8588cc96301a0a1808080808080ff
                (.node 0x62a5322b85494c96301a0a1808080808080ff
                  (.node 0x62a5322b85298c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a5322b862a8e07301a0a1808080808080ff
                  (.node 0x62a5322b86298c8e301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a5322b8688cc8e301a0a1808080808080ff
                (.node 0x62a5322b864a4e07301a0a1808080808080ff
                  (.node 0x62a5322b86494c8e301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a5322b868a4d07301a0a1808080808080ff .empty .empty)))
            (.node 0x62a5324b4588cc96301a0a1808080808080ff
              (.node 0x62a53233862a4e07301a0a1808080808080ff
                (.node 0x62a5323386294c8e301a0a1808080808080ff
                  (.node 0x62a5323385294c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a5324b262b0e07301a0a1808080808080ff .empty .empty))
              (.node 0x62a5324b84c94c96301a0a1808080808080ff
                (.node 0x62a5324b462b0d07301a0a1808080808080ff
                  (.node 0x62a5324b462a8e07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a5324b86298e07301a0a1808080808080ff .empty .empty))))))
      (.node 0x62a93253862a4b07301a0a1808080808080ff
        (.node 0x62a9321b85494c96301a0a1808080808080ff
          (.node 0x62a5466385298e07301a0a1808080808080ff
            (.node 0x62a5325386294e07301a0a1808080808080ff
              (.node 0x62a5324b86894d07301a0a1808080808080ff
                (.node 0x62a5324b8688ce07301a0a1808080808080ff
                  (.node 0x62a5324b86494e07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a5324b868c4707301a0a1808080808080ff
                  (.node 0x62a5324b868a4b07301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a54663458a4d07301a0a1808080808080ff
                (.node 0x62a546634588cc8e301a0a1808080808080ff
                  (.node 0x62a54663454a4e07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a5466384c94c8e301a0a1808080808080ff .empty .empty)))
            (.node 0x62a54663868a4707301a0a1808080808080ff
              (.node 0x62a5466385894d07301a0a1808080808080ff
                (.node 0x62a546638588ce07301a0a1808080808080ff
                  (.node 0x62a5466385494e07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a54663862b0707301a0a1808080808080ff
                  (.node 0x62a54663858a4b07301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a9321b84c94d19301a0a1808080808080ff
                (.node 0x62a9321b84c8ce19301a0a1808080808080ff
                  (.node 0x62a9321b4588cd19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a9321b85298c96301a0a1808080808080ff .empty .empty))))
          (.node 0x62a9324b86298d07301a0a1808080808080ff
            (.node 0x62a9322b862a8d07301a0a1808080808080ff
              (.node 0x62a9321b862b0d07301a0a1808080808080ff
                (.node 0x62a9321b862a8e07301a0a1808080808080ff
                  (.node 0x62a9321b8588cc96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a9322b8548cc96301a0a1808080808080ff
                  (.node 0x62a9322b84c8cd19301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62a93233862a4d07301a0a1808080808080ff
                (.node 0x62a932338528cc96301a0a1808080808080ff
                  (.node 0x62a9323384a8cd19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a9324b84c8cc96301a0a1808080808080ff .empty .empty)))
            (.node 0x62a9324b864c4707301a0a1808080808080ff
              (.node 0x62a9324b86494d07301a0a1808080808080ff
                (.node 0x62a9324b8648ce07301a0a1808080808080ff
                  (.node 0x62a9324b862a8b07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a9324b864a4b07301a0a1808080808080ff .empty .empty))
              (.node 0x62a932538628ce07301a0a1808080808080ff
                (.node 0x62a9325384a8cc96301a0a1808080808080ff
                  (.node 0x62a9324b8688cd07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62a9325386294d07301a0a1808080808080ff .empty .empty)))))
        (.node 0x62b1263386494e07301a0a1808080808080ff
          (.node 0x62b11a2b862a8e07301a0a1808080808080ff
            (.node 0x62b11a1b862b0e07301a0a1808080808080ff
              (.node 0x62b1161b868b0d07301a0a1808080808080ff
                (.node 0x62b1161b864b0e07301a0a1808080808080ff
                  (.node 0x62b1161b85898c96301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62b11a1b85894c96301a0a1808080808080ff
                  (.node 0x62b11a1b84c94e19301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62b11a2b85494c96301a0a1808080808080ff
                (.node 0x62b11a2b85298c96301a0a1808080808080ff
                  (.node 0x62b11a2b84c94d19301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62b11a2b8588cc96301a0a1808080808080ff .empty .empty)))
            (.node 0x62b1262b86898d07301a0a1808080808080ff
              (.node 0x62b1261b868b0b07301a0a1808080808080ff
                (.node 0x62b1261b86898e07301a0a1808080808080ff
                  (.node 0x62b11a2b862b0d07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62b1262b864b0b07301a0a1808080808080ff
                  (.node 0x62b1262b86498e07301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62b1263386298e07301a0a1808080808080ff
                (.node 0x62b1262b868c8707301a0a1808080808080ff
                  (.node 0x62b1262b868a8b07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62b12633862b0b07301a0a1808080808080ff .empty .empty))))
          (.node 0x62b12a2b868c4707301a0a1808080808080ff
            (.node 0x62b12a2b862b0b07301a0a1808080808080ff
              (.node 0x62b12633868a4b07301a0a1808080808080ff
                (.node 0x62b1263386894d07301a0a1808080808080ff
                  (.node 0x62b126338688ce07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62b12a1b86894e07301a0a1808080808080ff
                  (.node 0x62b12633868c4707301a0a1808080808080ff .empty .empty)
                  (.empty)))
              (.node 0x62b12a2b86894d07301a0a1808080808080ff
                (.node 0x62b12a2b8688ce07301a0a1808080808080ff
                  (.node 0x62b12a2b86494e07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62b12a2b868a4b07301a0a1808080808080ff .empty .empty)))
            (.node 0x62b1321b868a4b07301a0a1808080808080ff
              (.node 0x62b1321b8688ce07301a0a1808080808080ff
                (.node 0x62b1321b862b0b07301a0a1808080808080ff
                  (.node 0x62b12a4b86894b07301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62b1321b86894d07301a0a1808080808080ff .empty .empty))
              (.node 0x62b1322b864a4b07301a0a1808080808080ff
                (.node 0x62b1322b862a8b07301a0a1808080808080ff
                  (.node 0x62b1321b868c4707301a0a1808080808080ff .empty .empty)
                  (.empty))
                (.node 0x62b13233862a4b07301a0a1808080808080ff .empty .empty)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem certTree_eq : certTree = buildTreeAux 20 allReps := by rfl

set_option maxRecDepth 65536 in
private theorem certTree_all : certTree.All Impossible := by
  rw [certTree_eq]
  exact buildTreeAux_all 20 allReps allReps_impossible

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
        if !((decide (pD.countP isIsoEdgeMask ≠ 1) && decide (countBit pD 0 = 1))) then true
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
  let ys := (chooseList poolY kY).zipIdx.filter fun x => x.2 % n == rem
  (chooseList poolA kA).all fun pA =>
    if !(!(pA.elem 97)) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !((decide (pD.countP isIsoEdgeMask ≠ 1) && decide (countBit pD 0 = 1))) then true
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
          ys.all fun x => checkYStep kZ pA pD r0 r1 r2 r3 r4 x.1

private theorem all_of_mod {α : Type} (l : List α) (f : α → Bool) (n : Nat) (hn : 0 < n)
    (h : ∀ r < n, ((l.zipIdx.filter fun x => x.2 % n == r).all fun x => f x.1) = true) :
    l.all f = true := by
  rw [List.all_eq_true]
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hmem : (l[i], i) ∈ l.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩
  have hm : (l[i], i) ∈ l.zipIdx.filter (fun x => x.2 % n == i % n) :=
    List.mem_filter.mpr ⟨hmem, by simp⟩
  exact List.all_eq_true.mp (h (i % n) (Nat.mod_lt i hn)) (l[i], i) hm

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_0 : checkKMod 1 60 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_1 : checkKMod 1 60 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_2 : checkKMod 1 60 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_3 : checkKMod 1 60 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_4 : checkKMod 1 60 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_5 : checkKMod 1 60 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_6 : checkKMod 1 60 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_7 : checkKMod 1 60 7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_8 : checkKMod 1 60 8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_9 : checkKMod 1 60 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_10 : checkKMod 1 60 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_11 : checkKMod 1 60 11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_12 : checkKMod 1 60 12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_13 : checkKMod 1 60 13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_14 : checkKMod 1 60 14 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_15 : checkKMod 1 60 15 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_16 : checkKMod 1 60 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_17 : checkKMod 1 60 17 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_18 : checkKMod 1 60 18 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_19 : checkKMod 1 60 19 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_20 : checkKMod 1 60 20 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_21 : checkKMod 1 60 21 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_22 : checkKMod 1 60 22 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_23 : checkKMod 1 60 23 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_24 : checkKMod 1 60 24 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_25 : checkKMod 1 60 25 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_26 : checkKMod 1 60 26 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_27 : checkKMod 1 60 27 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_28 : checkKMod 1 60 28 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_29 : checkKMod 1 60 29 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_30 : checkKMod 1 60 30 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_31 : checkKMod 1 60 31 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_32 : checkKMod 1 60 32 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_33 : checkKMod 1 60 33 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_34 : checkKMod 1 60 34 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_35 : checkKMod 1 60 35 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_36 : checkKMod 1 60 36 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_37 : checkKMod 1 60 37 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_38 : checkKMod 1 60 38 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_39 : checkKMod 1 60 39 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_40 : checkKMod 1 60 40 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_41 : checkKMod 1 60 41 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_42 : checkKMod 1 60 42 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_43 : checkKMod 1 60 43 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_44 : checkKMod 1 60 44 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_45 : checkKMod 1 60 45 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_46 : checkKMod 1 60 46 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_47 : checkKMod 1 60 47 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_48 : checkKMod 1 60 48 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_49 : checkKMod 1 60 49 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_50 : checkKMod 1 60 50 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_51 : checkKMod 1 60 51 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_52 : checkKMod 1 60 52 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_53 : checkKMod 1 60 53 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_54 : checkKMod 1 60 54 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_55 : checkKMod 1 60 55 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_56 : checkKMod 1 60 56 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_57 : checkKMod 1 60 57 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_58 : checkKMod 1 60 58 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_1_59 : checkKMod 1 60 59 = true := by decide +kernel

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
    · refine all_of_mod _ _ 60 (by omega) fun r hr => ?_
      have hk : checkKMod 1 60 r = true := by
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
        · exact checkK_1_16
        · exact checkK_1_17
        · exact checkK_1_18
        · exact checkK_1_19
        · exact checkK_1_20
        · exact checkK_1_21
        · exact checkK_1_22
        · exact checkK_1_23
        · exact checkK_1_24
        · exact checkK_1_25
        · exact checkK_1_26
        · exact checkK_1_27
        · exact checkK_1_28
        · exact checkK_1_29
        · exact checkK_1_30
        · exact checkK_1_31
        · exact checkK_1_32
        · exact checkK_1_33
        · exact checkK_1_34
        · exact checkK_1_35
        · exact checkK_1_36
        · exact checkK_1_37
        · exact checkK_1_38
        · exact checkK_1_39
        · exact checkK_1_40
        · exact checkK_1_41
        · exact checkK_1_42
        · exact checkK_1_43
        · exact checkK_1_44
        · exact checkK_1_45
        · exact checkK_1_46
        · exact checkK_1_47
        · exact checkK_1_48
        · exact checkK_1_49
        · exact checkK_1_50
        · exact checkK_1_51
        · exact checkK_1_52
        · exact checkK_1_53
        · exact checkK_1_54
        · exact checkK_1_55
        · exact checkK_1_56
        · exact checkK_1_57
        · exact checkK_1_58
        · exact checkK_1_59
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
    (hD : pD.Sublist poolD) (hlD : pD.length = kA + 1) (hfD : ((decide (pD.countP isIsoEdgeMask ≠ 1) && decide (countBit pD 0 = 1))) = true)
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
    (hfiltD : ((decide ((filterPool poolD D).countP isIsoEdgeMask ≠ 1) && decide (countBit (filterPool poolD D) 0 = 1))) = true) : False := by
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have hfiltD : (decide ((filterPool poolD D).countP isIsoEdgeMask ≠ 1) && decide (countBit (filterPool poolD D) 0 = 1)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by rw [countP_isoEdge D hD_pool]; exact hDne, ?_⟩
    change countBit (filterPool poolD D) (0 : Fin 7).val = 1
    rw [hc0]
    have hle := Finset.card_le_card (Finset.filter_subset (fun t : Finset (Fin 7) => (0 : Fin 7) ∈ t) D)
    have hne0 := hbr.2.1
    have hne2 := hbr.2.2
    omega
  exact solve_case hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex (by rw [hA1]; exact checkK_1) hfilt hfiltD

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H4 :=
  R38Unit21Proof.solve_all
