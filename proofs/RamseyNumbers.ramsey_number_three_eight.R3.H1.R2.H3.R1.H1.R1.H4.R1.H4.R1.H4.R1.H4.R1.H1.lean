import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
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

-- Credit: @para1lel (checker and proof for the sibling case)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388375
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

-- 七つのラベルの置換でまとめた各配置に、独立集合の条件と矛盾する木を対応させる。

private def b0 : List (Nat × Nat) := [
  (0x4a8d161b868c9619301a0a1808080808080ff, 0xe0280),
  (0x4a931a1b868c9615301a0a1808080808080ff, 0x1e0280),
  (0x4a931a2b868c9319301a0a1808080808080ff, 0x1e0280),
  (0x4a931a2b868c9515301a0a1808080808080ff, 0x1e0280),
  (0x4a931a2b868c9613301a0a1808080808080ff, 0x1e0280),
  (0x4c95161b868c9319301a0a1808080808080ff, 0x1e0280),
  (0x4c95161b868c9515301a0a1808080808080ff, 0x1e0280),
  (0x4c951a1b464c5619301a0a1808080808080ff, 0x1e0280),
  (0x4c951a1b864c5615301a0a1808080808080ff, 0x1e0280),
  (0x4c951a1b868c5319301a0a1808080808080ff, 0x1d820),
  (0x4c951a1b868c5515301a0a1808080808080ff, 0x1d820),
  (0x4c951a1b868c5613301a0a1808080808080ff, 0x25302),
  (0x4c951a1b868c9299301a0a1808080808080ff, 0x1e0280),
  (0x4c951a1b868c9495301a0a1808080808080ff, 0x1e0280),
  (0x4c951a1b868c988d301a0a1808080808080ff, 0x1e0280),
  (0x4c95261b868c9315301a0a1808080808080ff, 0xe0280),
  (0x4c952633464c5319301a0a1808080808080ff, 0x45302),
  (0x4c952633464c5515301a0a1808080808080ff, 0x1e0280),
  (0x4c952633864c5315301a0a1808080808080ff, 0x1e0280),
  (0x4c952633868c9195301a0a1808080808080ff, 0x1e0280),
  (0x4c952633868c9887301a0a1808080808080ff, 0x1e0280),
  (0x51951a1b868b1319301a0a1808080808080ff, 0x181200c110721000028400830),
  (0x51951a1b868b1515301a0a1808080808080ff, 0x4e60843a210b0827a6c04935424100d1c42899001305604a722421c04800c0d5840924004d200a49c890c04828290300405800a9548029202414602886b408d66084bc283540c90cc1153032602415200260ac094068480ac360405802f058211924004d69025900134802930b406c6050e2148c8009a0142402054001e0015c64100d1391210202c0701220241561024632080201a2024156102400a13101220c0510604842306406a0902b0240181a35222a1702fc018a04058301440040a900129200a480905080a1080908202062f0a0d6228446a26c60c0501094370249ca834c88998c11f90a0698193612080e02440482a4004c15112b40708081514002c85a1363220135824381901d808a4074819060101d00181a09032072020250280205424072406848007801c0c80e4045203a40c830080e800d0d04819201424020540ec0404a0504040c202846320807032039011480e90320c0203a00343501a12090320081503b0101281463208080818809104048450148006068040a9c80e15020b280a42c20490120a10103120393901c2a0416501485840920241420206202441812101b0142521b50148180a22c2049200a4809050201a2005410122200418584a018c8081c8200e8a0076402c24041c8100020607a1000028400282),
  (0x51951a1b868c960d301a0a1808080808080ff, 0x79504398411c8a18ec10a0025018848003c00203203109100129002a00dc80385800350202028430242384a01c28081b14000418000a08002841a840),
  (0x51951a2b464b1519301a0a1808080808080ff, 0x7b0003d0801e440),
  (0x51951a2b864b1319301a0a1808080808080ff, 0x52140210c01886000c090060880106000142),
  (0x51951a2b864b1515301a0a1808080808080ff, 0x121302),
  (0x51951a2b868a9319301a0a1808080808080ff, 0xc6404),
  (0x51951a2b868b1513301a0a1808080808080ff, 0x1c1a49922258945848889621369902848190310502020a101050201a200540131140a40c010468100d002054121890201a000781002a004034000f0096a0a08068001e2380a4048625a4291a4892380a40486250022280150200250c05082020a20242004098010601e810f09408720818c8081c840b0901000508005040040c),
  (0x51951a2b868c950d301a0a1808080808080ff, 0xa542d8280cc12144198a200a501884c0c5220c02c05a013c24066040a709081a502dc2405e121190054410c1808a4c602844dc08831090040a80350a20242318a1480910003c04b1228620a0100d125303f214088484a4a607e42817090878480c020340c4280b1a285a0118d40a1882849d0886d4210d40e18828ca411c72484d2a13a1303001e0181220188500806810144080828038340205402032004868100d00c46080150400889c2810008300b408001031c2c001e8207094005a1000050400142),
  (0x51951a2b868c960b301a0a1808080808080ff, 0x405a5060481214062120081600202c0406480111385800008181a8100d41031d0140028400830),
  (0x51952633464b1319301a0a1808080808080ff, 0x141302),
  (0x51952633464b1515301a0a1808080808080ff, 0x7b0003d0801e440),
  (0x51952633864b1315301a0a1808080808080ff, 0x400a820244501222201481008480050400830),
  (0x51952633868a9315301a0a1808080808080ff, 0xa6404),
  (0x51952633868b1313301a0a1808080808080ff, 0x4021280150400a8080425013228015010084900128010265320207208001060003c00014100050b834001c840),
  (0x51952633868c930d301a0a1808080808080ff, 0x82624402902014840088a00540003c0a050140088a0054040212084280020c00050400142),
  (0x51952633868c9607301a0a1808080808080ff, 0x100c48805210032220148400a8001060003c0a0501000a08002841a840),
  (0x51992a1b464b1319301a0a1808080808080ff, 0x1904a98090920086b20953013124010d6412a4c0521612101118513854500130025062004a3190400078014850630280690800c8301a060080346410af209530121263208180b414284e4d85163028069080200d004058040320401a00c0b0c64100d03002019200541002220442a052140100c9002a00a4280201908112820284244620808183d080c60504b205d66084390c00181263208068180030441a4040d2040020c18c8116120200206000a083c88000142),
  (0x51992a1b464b1515301a0a1808080808080ff, 0x7b0003c8801e840)
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x51992a1b864b1315301a0a1808080808080ff, 0xe1550284a42844188240f02418005802054060580f028319040148480182a012240521400382c48c1710b0538184014848972090a0340ad01c14848014262460b8040a8080b01e0480c412007058210c01085001224020190080b00102a04032080a104040c01c162460b881829c0c200a4244b9048501a0080b01f1082f0a09ad014048901882410103080818100c810860801504008883e282c6408004180010300050400142),
  (0x51992a1b868a9315301a0a1808080808080ff, 0x13019004054632080785800822c148140202a0203a100131200a44010d10225240149200266e40898084a3304b21313900520520500385401c260202a006069004340b42845b048285911d8121e048ea408c6c485004340806800a1330122100434de04030109480290082a8c64103014846c487330200a4246b028102291001b00405400e130105513019014814204523012203c090c4c130202a26032029028408a46020c200260100d10120a6202c31830184190d60514c06405205081148e025990052404c28811488029805a143083218c0a0408a40a40a0781200c0b08e0c80208b05205031050091284006c0040a8122c004054040340201a100434091220cc9060704e402c9200a4900932008690053004054020aa0201a28104ce0218900930201a10043460290204520520518c8101e0480f0b0103290082a8c048863208200a60100d10120a048b0066483426069e141001e060486029028060540302c3190411c1909e0490208b0520503105004054048940201a1001310128880905480099c0d000b50845e04b998043c0c1982c120452319020020541e048cc904a7304633140e068000a13666044290280a424ea408c0284a3624209160204523581448c9081f14044e4482c521a2432d02590a41231902012250408a4058a46048624004c6021260244006068080a80142670340319040c0521d029163208078580282c940a12cc068f4034589c23201263014840482900530040546a608b81a0242c04003c00cc900244893c28381a020c40c262221005300b50804034381a01004340806800e1326d02536092de0410489118084a0261581288c090c48029081148e02189005240482881148091284006c05205033240003c04f0a0809120048880b4286106431814081148800980a40a26c124122911b121ccc08829091ac0a2408a4c090c480099bc0826021200c0d084c6cc0521200a4809050044a900130040540202a200868020540142600c1500912033240003c004891278504290a0108600202a0201a0100d08021a80150400888100d0040544010d400a8100434400941014208081b330400083063202000a08002840040c),
  (0x51992a1b868b1313301a0a1808080808080ff, 0x121302),
  (0x51992a1b868c930d301a0a1808080808080ff, 0x39840d321107210622a240384c400944090c400c8a00540014160f028039081c242081218c454480709a0044480098801504a4c0cc280c202061014234c845a68220e06080150490581c282010850ecc00839013a30220e408f0940800f01c2c000083007220000a08002840040c),
  (0x51992a1b868c9607301a0a1808080808080ff, 0x620a0340901482494981a84848801280c42410142084819a54221e440062302a482dc24208021a2004a031090405080140606230000f025a2426029080111400a81c28081a81070b0006a08000504001420d420384a000081800830),
  (0x51992a33262b1319301a0a1808080808080ff, 0x109302),
  (0x51992a33262b1515301a0a1808080808080ff, 0x109302),
  (0x51992a33464a5319301a0a1808080808080ff, 0x105302),
  (0x51992a33464a9299301a0a1808080808080ff, 0xfa80869500007819182904032110d10210d0c5a110fa80869500007800c860c8c14820190200d00c860801111354143ca80003c080111134494200d00c844221c268882d00130040544846846c40c190a0e009000c110060483ea021e541001e04048898a826184484004c030498200d002148010852f9005c0810b64098f880b810103e280e0480000a1000a08010600040c),
  (0x51992a33464a9495301a0a1808080808080ff, 0x2150010894e4482730433912170208008449c01211b901004183812000050400142),
  (0x51992a33464c550d301a0a1808080808080ff, 0x104302),
  (0x51992a33862a9315301a0a1808080808080ff, 0x109302),
  (0x51992a3386499299301a0a1808080808080ff, 0x62180210a01886000c090060880028400830)
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x51992a33864a5315301a0a1808080808080ff, 0xa4286060884468804312712081189560054181a020c430100251011504421680150606088020540806401222614c080382c02448d085482d41100130e00902004a100252003c00806402089062181ac0a31d8216b408c7c407a90220040ceac0087c501c080800830702043812000050400142),
  (0x51992a33864a9295301a0a1808080808080ff, 0x103302),
  (0x51992a33864b1195301a0a1808080808080ff, 0xb4442c66486d110a1d920b4052b910400305404058020ac02019080128a550905a817a0305d8881210267220800509b330420b40662228400783c1500a512900815502819c082140a140ac9002019303404003c0421a448c81dc888121817722200070580382d6a045372209810524442e6e441800f0100a52332420a16004032042180210a140a06e016895304c388901510a4a1a4a505648442c0a1602c0701791052a832580e00202c0501a03b842d4c102f2209603808042d1982505a03079505a9820580e0428d4c84818dc883001e02004a0620503b240951292010b020190210c1002a0809115a0314dc8821f1023f020a9502c0420d6a4058f8809b9014008185e141702043810103e2826f401004183812000028400282),
  (0x51992a33864b1293301a0a1808080808080ff, 0x40721315440304cc07122c448079502511521481894c12862090d380a0b504f444082d40bc150069505404546681870105409106008134048184438841a14b09c08b851541850a642905a821a7017301c2580c4048836020aab220a1481840454381041c0520e4410d1054c0481901150400940403250680800780d415140454000f00310c103703e0189b01c48d380a69505040322022a00078141a0208430400a82004451b8218d890d6c406b320301222084305068080078040094404544a22a6d300a08064504541a54140078141a020843000409a3624359901a1981824418042900210a70202000509c090000282acc10391020010600040c),
  (0x51992a33864c530d301a0a1808080808080ff, 0x104302),
  (0x51992a33864c5607301a0a1808080808080ff, 0x104302),
  (0x51992a33868c918d301a0a1808080808080ff, 0xb3202ea50241ca800c460001e0599017528120c4608015040088a3c282e16000020600050800504e0480),
  (0x51992a33868c9487301a0a1808080808080ff, 0x2008c00a05005019c090000282),
  (0x51992a4b464a9315301a0a1808080808080ff, 0x80a4040425002a010189319040340c1012220da800020c00050400142),
  (0x51992a4b868c9307301a0a1808080808080ff, 0x204c00a050050181c88000142),
  (0x52951a2b462b1519301a0a1808080808080ff, 0x31824280848c6480c0d40606810042a8c4098634281595058ca2287311b01506022801e607602a004891181028007801484843889820583011400181200c11080a20c0911000a41f880c6e084008181d820632020020c00028400282),
  (0x52951a2b862b1319301a0a1808080808080ff, 0x19820),
  (0x52951a2b862b1515301a0a1808080808080ff, 0x29302),
  (0x52951a2b864b1299301a0a1808080808080ff, 0x22302),
  (0x52951a2b864b1495301a0a1808080808080ff, 0x3201a0802940a40c6601104041580890c040a200250080b161408b094027e004290a01f1400bc080010300028400282),
  (0x52951a2b864c560d301a0a1808080808080ff, 0xb0a400c4602c2901780809c0c26c446b81426040a6020a10122003034604883020530105003034913154004a05e0201828998804cc40204a0a30140d404a000a0b204858100c8178208f410b848080622414822cc402078520042b0802160102c0060a9342a29e1410942807218180829602a080052200c59001280c14430142244c1f31009988040b0a405e02040510604885298188082ac0540a15124098bd80a81c2809404240bc10384808062240416002091384a002f020171400bc800020c1c2c000040ccc41038d0200050400142),
  (0x52952633462b1319301a0a1808080808080ff, 0x49302),
  (0x52952633462b1515301a0a1808080808080ff, 0x1106600205449227080340640a0040a804058200e8000f008052002154328c880509b011418082473088a99043c480a65609e054031b04692447e428126981c8489242540a6410902120048a8082b00122a0a40c100a402d0a040212102444002903b2000040c0c8a02990103b04019102001410005083224000830),
  (0x52952633464b1299301a0a1808080808080ff, 0x1a1608da10a810500c2a0040581030508181940829116232014820025082424412120a4280f85047c8823f401001e007d40486c16401d05020a0685800c2a0a04149c2102810500c2a1326080202c052140243c138420030a828105080424402901f0a08f9104007801f5001fa0088122040909c1a009c2027060400081817140e0940000a080028400830),
  (0x52952633464b1495301a0a1808080808080ff, 0x42302)
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x52952633464c560d301a0a1808080808080ff, 0x15160c2140304180305402058094240401a0182881780800a0b0305102f011808149015428105080424e311150b041cc425c2029384202014832e04476813380a09c210384050824144029000a0b200250062301a4600d61004e06006230014160903404a0a2001481e8600188901058008244135190940c154c0ca70324120a209050081600282d808140102c5c0a24200d0e120820905285810040b00806400a8b4e1080082c0a140602191010c8b01141c0a8020905622053011217028950b020610a00282c4120a0102c000f0146a0aa3114709041cc425c7022573007080a4e1080e0592e10149c050030418200d0003c0060a205e0230182980890900544e1081c20284120a0188c010c880282ce120400a0b100a4040910204840bc80384a0000818171409c2020020c00028400282),
  (0x52952633862b1315301a0a1808080808080ff, 0x88711a912361e01220e800911301048d41910e88152680c290a0003c020148024488ba2061982213b0480705a42449212a020109281051a9122003c06a0a8e0228010244003c00a4280421814c180220c86a428a98300210c1a0c04c0412702a0040911000a4532045760043b2011b8212f880d66084010601d820532020010300050400142),
  (0x52952633864b1295301a0a1808080808080ff, 0x2ac88818540a6643284245220c6a1815c05112140a90054020190c6417202a80202c70204a101c00102a17a80e622003ea000b50220d0558c82731020061500202c000f00102c8040580202c0040a880424040584e0a8b80a2080424040580081506218210149a828520d05702a00310c00102a001e00812208042488c1794222485822c34129d901e0d01270545c05101c85020109010160007800b502010a40812200421467409cc41017c4045e8121f14000418000508005040040c),
  (0x5295263386899299301a0a1808080808080ff, 0x62180210a01085000c110060480028400830),
  (0x52952633868a5315301a0a1808080808080ff, 0x44302),
  (0x52952633868a9295301a0a1808080808080ff, 0x3ca8319c214a44865009037011808a06b40886e08008a2caa2c160103464c840ca242b700f2402b42267010481b808ea440862060310501e5418ce10a5224328049808a06b40886e023290080451655160b0081a326420651215b80792015a4133d48800c40c652011ad0221e5418ce10a5224329041808a06b408e02090162400b028c0442025490030348009400c15400a930110802506e0540358445ac223808a0c041240029002055000a40128302c0a0332400806884d128601632900928448e0501633013418085e14190b02702811c3406240d8420686520814013129c09d2602ca03220044c0102a902120ad824101d0a0418909504278874888bc0a02f0940eb10121344a41a0a0c02c60209381409a4c05ca402400290080a9c0a80001e0690a145c89241a0ad06024858118050801c2a801520101538150020484001e008122003034a08985020c39204fc910341323701446020920064d280c8e054000606833240080680843008122000780108500091506016329009002260202a0421408052040212ea4088020c0162800b1080020602c4080050400142),
  (0x52952633868c530d301a0a1808080808080ff, 0x505b01121808142098538405040c14a160401a8c70224142c08e10142090508182800780402900080d00911106a33204245004c41099381501808248e070900a40290449311920148100c4a0844dc0a80c0412470384290440101a04034478504409111e061d1a029007400622d2a0c004f058a782542c084120a001e06022812622b1e0610c414009110100d1000a40ec804a9020082c01c8600f8a0384a003b0412a404000a1000a08010600040c),
  (0x52952633868c928d301a0a1808080808080ff, 0x43302),
  (0x5299161b464b1519301a0a1808080808080ff, 0x7b0003d0801e440),
  (0x5299161b864b1319301a0a1808080808080ff, 0x52140310c01886000c090060880106000142),
  (0x5299161b864b1515301a0a1808080808080ff, 0x808184050820206201441008280081800282),
  (0x5299161b868a9319301a0a1808080808080ff, 0x19d801),
  (0x5299161b868b1513301a0a1808080808080ff, 0x40288201054848100081800282)
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x52991a1b462b1519301a0a1808080808080ff, 0x878914091535a1003a205d288130105180a214f022a7111110ca5010918c120c64809015029e046405406028815981f88a04050a80511a040b00401a0122445e1412f4208795043d880c441804889318242a0849e24814004c400290040a8271139015002058056604081220a4240bc40e405402b30200c11001033e4802978118dc10b590203b2001d820000a1000a083a28000830),
  (0x52991a1b464b1499301a0a1808080808080ff, 0x2b5030f2a05a3016b0140602880fa8087950020751c0884a0052702282b084158408e8144e8c80eb11400610aa807005c408390c1c08a00189117a10508131000a4064320404a82e2046040606432010160110c8103a8001e00544a020751a189190c0a200263a0c12d4609f0540fc2206d180a6040620244180a2080908088640202c0404a8042a0021122f0a097a1043ca821ec40ac21000c488042a0a64150a414019059a9180a0416e044238105381141584202f420a448af811086020a170a28520a020254604062f42098101902454c0094ac210480a82a11c3584202f420d61100c080c40488e81449012105e206a701390150052180066451122b84062061489808306020a100e220026022254021500108902019029090e30130199100844ba24069122b08034020190881a9008946204a380a42b0841448c5302054a0510290911132308095444c8c042a002112c2c0ce4482c210d1d02294a460540e81808301012a01889402252001483330320242080a102e2042020607468861489808306020a100e2200260202549320a08095010160045a1000a404032444c8c40509008941010300c489081a017102010a8006088030249f801ac2020010302f020008300bc8007c5000028400282),
  (0x52991a1b862b1319301a0a1808080808080ff, 0xc6408),
  (0x52991a1b864b1299301a0a1808080808080ff, 0x52140310c01886000c090060880028400830),
  (0x52991a1b864b1495301a0a1808080808080ff, 0x800986aa04a5e800881a8541c9001e42522402a25060406094092002600285404454001e01b5404ba24359821b091004a048c080d00894001e464e8040c291d12096aa0484a048c080c80098009154002902f20161600001411012100028412850010a80020c04050817140b0a0225e046c25000040c),
  (0x52991a1b864c560d301a0a1808080808080ff, 0xd4c0c020341281814a89c7228126a222d3039428ac622836062338505a00544e141760623400a8709083850402f01080098404544c055504191400a870a0800406984890e12104090c2483410341505a0ba0054490c0a908886040604032052088048b0a141240d09208320062241482203c05616825c280924302a42221850184060c202840bc04080c1818288003c0bc202fc0a046aa06315131aa8187b08527822353032f03085208ad180ac3c09a6450860151041a8c20c440905080a10c080c0310a03c0520834182814031121aa81c730876012ae140463a04db101280850e121070a081b600c9c0d2e029016981c203836b0033c80470a0205e081670233c8210c40a0620902e210178080188c0060a8642ab3c8210c41205c4202c2901780800c150081602f040041220a41101058003054321559e4108620902c290161480ac140060a8040b0178200ac11042140082441086000a0b310aa6d88094842470908380a41c2820014164004c385010c080c4048810103101211c2c0017810000a105e40001060e1408001410010302e280e1280),
  (0x52991a1b868a5319301a0a1808080808080ff, 0x15810),
  (0x52991a1b868a9299301a0a1808080808080ff, 0x19d801),
  (0x52991a1b868a9495301a0a1808080808080ff, 0xe6091a021240029333043e4405f4a00a7a047ca80260484f0940585010010601b820)
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x5299261b464b1319301a0a1808080808080ff, 0xe0560822150200d041a20c8d1081906024850064180202c4203809b2224d9114004c088c28007802060a11893c4922004a0c003c04004c480a80c202c2060ab4c02506052c11081a0600320c0490a0340c0064140d0300181512b41084898901501800589b0a21482820d10022150d26061e3410442a25982723442948c00302a069082c20286101690150020192101881484808034702344090b09640be2c0885214082444402902010900942a5490b2b4050a8a4000f0210188c02880f4200401a3811a2048584b20581016210189088d06014410488b8b0221e8400a42800608880520018120d030019060200d0080640442a40039003045008d400c11100848d2604c028884062080a104040de12800d202001030010601a408b09010691000050400142),
  (0x5299261b464b1515301a0a1808080808080ff, 0x7b0003c8801e840),
  (0x5299261b864b1315301a0a1808080808080ff, 0x4489a4024540a06495a10078140300a82832290150180253e11022930a0c02a0370283e210c0288840622489a4020546130b6ac040181503c0884530a60144180250280d01d122009150201901b847202a04206878480c00780c02883004a0048aa00149202a006e11746084c0129202a09015048088a42450600166014401016002054080644206830680bab003ab40110142009110210a0402900f8a0cad017c2500d581000141000508010600040c),
  (0x5299261b868a9315301a0a1808080808080ff, 0x2001c88009860c090244a0310c0e13038f0a0e78101001b1000a404894485018048909e141b0981e78103c24058b409ea408f84a034c80b9982100418000a08002840040c),
  (0x5299261b868b1313301a0a1808080808080ff, 0x591581905002855610144004c004098c01280a42885070429a840c0a80641480052180250c002ca649105894000f0283440e449100a15468386b3042600940f0220620a0100d0064141320b818153340c0c020a3000b0201a002855000a4601440070980302c8009880052006098100d0024480122248488016a040b422059918201a00c0a9900d50f88101815200148840d0601051802500204c0806800c13009113a90222122220148100848390400040c90902484a0001061612020e420000508005041c810),
  (0x5299262b464a9319301a0a1808080808080ff, 0xe0280),
  (0x5299262b464b1513301a0a1808080808080ff, 0xe0280),
  (0x5299262b864a9315301a0a1808080808080ff, 0xe0280),
  (0x5299262b864b1313301a0a1808080808080ff, 0xe0280),
  (0x5299262b868a9313301a0a1808080808080ff, 0xe0280),
  (0x52992633262b1319301a0a1808080808080ff, 0x49302),
  (0x52992633262b1515301a0a1808080808080ff, 0x29502fc2404e688160c0902545c105c00215408032210323cc10206414001e4065410105c004bc904a83020b83c2409c28150102a00815108190064144004c217064250c0128244004c4848a00078009506041700191426680b128a00ca81020b8011224003c01f0308101628102d182608cd1084a050040a8128600128b4848880422c0122a90914019052001482162852b04c6b017c2408082e060d0178821434289488160683452604e304c01e510041700f81851d823e20858d602879500105c119a219c91004a050040a8a54290320a06a1800422d212220108b0040aa424512042480052280260020550162290b0140588842c152160890b102990400245449b0340d14306808007800910a8cd1084a050040a8082e00943000845802455000a46014431e044042a81f141800524cd01637043e2281f0902800f00200c802116094303060489222e082e00102a040191081900641473088c84893c2408003c80803202541800780082e08cd1086819034288082e00102a04a050250c0021164004c380a23c45033340510b054858801b0501a144e0c03f8821582414c411206c140605138300fe2085601053104494c880c1a02f0b000191418d823e02a152a1488582842c50a64108f410819053c45021a8600108b400290102c0081228005208582842c50c120af1042b0482bc410a1e541041700195418d823e02a152a1488582a42c40a64100320a04a1800422c08160800520048abc450220484102444002910013004058008151008480081800830001410005094c811e1280),
  (0x52992633462a9319301a0a1808080808080ff, 0x1b6401)
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x52992633462b1513301a0a1808080808080ff, 0x85506c2a32042410242400290040a80102604a854802a2601c0a64100ca8107950412a142048410244020b8202540003c020189404890804241c850a5c02052060040a81006885e018721800ca241e54025883881210105c0003c080912008150804244b303040b00401a012245b64008dc10ad90240081933405adc008020c00028400282),
  (0x52992633464a9299301a0a1808080808080ff, 0x1641854045431914670840a041821983c20a90080a840212200e803214082444412124844c4802905c88a18428270a2b06060100c80405408034000f0004a0c2260a1f220f9220400780b3409e2c40881213c8502204880f2a0820499c6407284246180b90cc1f8b00ae6051209911048481024c3e1419c2100f9104190a010068064222423218e026108582388991c44d0113002148084340084283e206908e000c0931c04c03044c7811002067560067880bbc400004182d90263b0421f140e2c08cf90040028400282),
  (0x52992633464a9495301a0a1808080808080ff, 0x42302),
  (0x52992633464b1199301a0a1808080808080ff, 0x20589dc90a2226069c210104888200d0040580442a46d8047c882003c00fa800fd00470712103a85020c4e0280110a8192a90442a5060536051204058001e007d4047c882183a85220c4e0280110a8193295020c4e02805c88a1f5005220c000f80110a81512808034400293e0502418900f2a087d400007801485040b15b9214440c14003c00fa808f9106625423f401088950795007c88338420209110521403ca821f50008c9402215274c01e08910208d07d40083120e4891d8304ce108040c1404454001e007d4043ca80003c00a42811c44c3ea02184600320b028580222541512804032052122111a01f40289b018f9104007801f5011fa009062408052014850201094ec8047c8833a6000442a064aa4110a9c1891a0c0a6c0a24080b1f02810a4280e0e2430750a04189c0500221503255208854a0c0a6c0a24080b1f02810a428104848805208162b724288818287c88263407f09400f910670840412220a428040ea0290a01012a209090201918051014848001e008122040908103a804032010160100c8100680a428000f003ea02184600c6300190588e2260a16080052100848390c00181200c11280260202543e1419da00ce10808312001822080954002900428820484010834f90043e28338404002060005080050400830),
  (0x52992633464b1493301a0a1808080808080ff, 0x42302),
  (0x52992633464c550d301a0a1808080808080ff, 0xa20d078064ac0364c6229000a40a0a4030099441a08009859a08808150020342060651068200261408300101a0102a0401a100130141c80102a03009806a288009800a0b005068200d0100680102a40029270840014163188ac8109006a2814148060130401a0040a80141650b043848210013020488102420081500203410068020912cd0263d042c1280002064e10137480200830609083048080050400142),
  (0x52992633464c560b301a0a1808080808080ff, 0x610a0562332960550b041ac44580510a16080c214280260182880c1061d2848610a01804c0d8145004a0344508f2221ac08080340c9544308503a151094280500a9401280c1440a01503051028055000a40080b281061c7022e31104004c11e4442d21003514494445060536051241206601442002600202c0991406c8105a50052a2b380a09c20400d46201128b34090442a0585209f022488d50a0a413a286d280be120901a85780a24132293840870904300a2283028800988046a430888110a8035120b4110040582505003514800524e108100131000a40403200405808245002a4060a20500a808645000a400a0b104848805208009822d8187a5008e20f14aa10941424a22283029b028920903300a2080520800980080b0812127080800282000a1001033c250200830)
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x52992633862a9315301a0a1808080808080ff, 0x12605fa91031b025d1910cac881408300641410244300a2106c52a0418d115088582a409400641401224006068290c004116040b020cca40822c0641410244524c0c02055000a4201090050aa9140e082e004885524c0c080a86211790b100190523c0c20411620109062180102c00102a800520812110013159821f2140d76007c2503d4811d1a04a99023b3003a6405002060020c00050400142),
  (0x52992633862b1313301a0a1808080808080ff, 0xa6408),
  (0x5299263386499299301a0a1808080808080ff, 0x12c404),
  (0x52992633864a5315301a0a1808080808080ff, 0x44302),
  (0x52992633864b1195301a0a1808080808080ff, 0x40322068a0007801f900404540bd024841a881a28001e002d4098301599821e8c10828582001480182a50b148190582a251100d4d091407c4085e807080c450b148190583b2403e1417ac008764868102c57103d091458c80fa30420a1608005218e80e508900fc038406248582233052571030ec84d0205b42c113b401f81408764268102d212287a048f4600d081a057103b19018bd025805100102a0202c78c804be203d5801201480020c004288148501024207c5025680ad5810f0940800508005040040c),
  (0x52992633864b1293301a0a1808080808080ff, 0x2a82ec60c029883d80e8501151200a85220c04445a31140018168095000409a101c0014269422202d0a056450111160c02a5060500302d280c800a154a11125380b188a0030a800409a101c0c02884004c081220122c001816001e0420380168500142a942420040980304d080e00116402d0a00285420484008134203800c2a119c210e60842225040909180d00c40a006058080b1080c42f0a0b80a2016815000e40489140039016844061500202c024510007800b502840620812101220c022c801a91200262101c00b50210244000f00290a1a08880cc90000f02101c0840c8048b039204c210c1a0c08d044406648250851202a80202c38c80cc6606ae40994064024418042902048801085000f01c051141806809034203801220c021487014450601a0260d200a8001e050680a4280d080e00488340481a424512140a84070024418122880210a010a450680a101c009106001e000842840910080640c430404888409080b40a8406278224741820a049011915c20382101a80b40a2f0a090782c803a0003c070144020192508882322b502480050a80c2a080098048a2008428302a8188144e608c858112c8929640b10242062052101a8533038c06844035033045080c404883008428080b1d481180911100a40210a04021200418000508005040040c),
  (0x52992633864c530d301a0a1808080808080ff, 0x12a404),
  (0x5299263386899199301a0a1808080808080ff, 0x42140210c01886000c090060880106000142),
  (0x52992633868a5313301a0a1808080808080ff, 0x44302),
  (0x52992633868a9195301a0a1808080808080ff, 0x8d89094c44fc810b000a48da1088121100131d48810202a000f00804256320501083200262cc10b1b821d4a04f5204733043ab40197202f7200400819e1281eac008005080106000282),
  (0x52992633868c530b301a0a1808080808080ff, 0x400a93b01435580544615809111a302610850001e000d44844188e120210242010c8a0014801016209097868065418101a2208428000f00805200a4280209101741e0ac0f0cc230a0a800d46004a14988a0001e0506808290454530220148042140082441c9c14461580d42aaa20955805fc040c72184210a01c8220122208831018054e12020209100405a00148204844004c4a90134680bd58019520474604756802e128000418000a08002840040c),
  (0x52992a1b462b1515301a0a1808080808080ff, 0x7892040422c100e8010aa48509240540621144014c19845640541000a4a04500060a92a9131b82162548e4b0858c120843904a44450a052209c0020540823400815100131000a403222000f0002855000a42004a0411a00284c100680102a10025100130e06804204c0040a802455000a410142080818322801d8200ec800644818c820008300c8810010300050400142)
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x52992a1b464b1299301a0a1808080808080ff, 0x14981504c8a136c058b422e0680a4c828731009b20ac0488101835a50140421540884e0d08a068604645606150940a20611823324391a09101835a4417234124c9454b904b012204060d408840c222781a043ca801cc404ba0485c42029091908e162909c80a805e207088e0b09015022802e2041486000c0900608bc25000040c0f8a0800a080028400830),
  (0x52992a1b464b1495301a0a1808080808080ff, 0x1e1610ac05502280222445e1413118130106032a401f5004ae048101608012880098001e0080818080b0080640889410025100130003c0080340808185e206a7013901500520a04040c0102a088940401a0100c802112010a807e4002e2809f801001410010300028400830),
  (0x52992a1b464c560d301a0a1808080808080ff, 0x58e242b0512c0240122a000f0008644800980c21230124080129202a070a08384841c6820c3c11e0640000f0187423202a0301a838d040c02a8171080bc044b0091c2421202a0a0450050e202f010142a871888cb00902e21140824060a206111000780e14042004a05e080082442530b0bc0403051200148003c004032480a801828817808a040a4812a1c2420e14100b88425e025278121ac4049a84800f0018288e14042004a0401a1024300121a2004a30105080129000a47024220482840508202060b8a03858002f2000040c70940000a080028400830),
  (0x52992a1b862b1315301a0a1808080808080ff, 0x42f01b1904189426c60c054981a283a43e20a840c82b0a2f42a07c4503d28800128319045e40541000a40f0a487602002055c0c802f0a0d02280bc08a0d80aeb0204668850341581e0942f04e8582703c102060ad0f00485808007811b8216b408748305c0c05500e090b01000f00126140d80a049850744203b0105e141a045007600831045900e91030521f027c4182e0602a807048580b43c02003c004985074420330501d10806c05178506a114024517e061018005a40541000a4040b007440810244151120cc11074420122145e14153a04a9704480129202a0a04120fc40676043a34098d814a170643b021c0c1063208020580310c014850223898040a93e0120816094c12c870924054027505e0640780b0681140840c8a04425423003a205d604090a03000f018c880024444010d10025002455000a4101420808183b041e34010e8a007640000818008300014100050bc480ac6408),
  (0x52992a1b86899299301a0a1808080808080ff, 0x62180210a01886000c090060880106000142),
  (0x52992a1b868a5315301a0a1808080808080ff, 0x4004c702240290248009800815392a06e408b508c07b04088182a42c04e068001222000f00082240102a020890244a100130202068005266d00733043e24054f880e6e0051e8129f009c5a04e7c00400819e34010f8a00005080050400830),
  (0x52992a1b868c530d301a0a1808080808080ff, 0x2001c86350471a80d0228381900003c01018330486186232c1418a04120201a004888e16000ec800010323c0c3e240508430000508082c1e34010ec10074501c250000830),
  (0x52992a2b262b1515301a0a1808080808080ff, 0x29302),
  (0x52992a2b462b1513301a0a1808080808080ff, 0x11aa400290040a801026001e050e81429030b44894204c50e81429051000a4032222002620014802054001e00401a0042a941a040a414019110040a810068809120085500204c0122608034080a2040414800980108b00845a00148003c0101054048904061410068040b002448a3704200830632080010300028400282),
  (0x52992a2b464a9299301a0a1808080808080ff, 0x22302),
  (0x52992a2b464b1199301a0a1808080808080ff, 0x2929015908a0d020521200078020388a04425022100420c4f0138447058c80cce0260a16033881852182811400181200c11784a047e202008300f8a08010300028400282)
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x52992a2b464b1493301a0a1808080808080ff, 0x610a030889180c8849904203120244901222a090a404a80080b101224080b4000f0042c4418444180d400489a0244810068100e4000f0080128184280c224424c8282429012a00202c0401a000780022d02112a07112030851093042010b200260308501844884990000f0032a40c041440454502052101c1012062004a0244903085004058840700610a0202d0800980c224404818405102020a0dc9080e41a81140402164004c100250007802020a040324048904041410068048910044988012948890a040a404818801282020a4004c024488042a00211200418000508005040040c),
  (0x52992a2b862a9315301a0a1808080808080ff, 0x29302),
  (0x52992a2b862b1313301a0a1808080808080ff, 0x8dc10f88a068780be2481e064031904056607e228172608ca22a4806a9408a0a1e028a03a1c982240354a045050205381121408142010b2002601220cc4c13a806201145aa260a148180208d6030a0382a1c0c1057204b1901237042d6810a99028520a1ad023532050a40c50228031205500e02010b066088501d0a082af0250301210080b018150602423010518982640094a80620620881220d000a45004c04245aa01c140824a0450100858105c0093066b408d4c8142903014912a04505403808042d000a4040b002048800780003c414d81f82a02c3c01532056b028b19043a4183e0c816120a7482148042de228115981782a0080128148180208d2022a3045c22b30294d10f89206a0189408a02010b54d01673043000a4040b006208a5650203506b0e40024c180078141a80a094219700d08190e4c0352605a9b026834082b303f11408acc0fc1502a4c0b2090b78830580828e4c11a0d02789207241c0400940488366818580829012248dc10b53044102c11b06163208042180210a143c05f1240f032015c11204516f12408705418c820ae4096020a03242a81140403544004c02441aa018803506e064009b02fc0583d20c01f0a0ce6086a608a53115290aae68187a048a51344201aa05206148215e20a117085900d5008234091060c4114002916c21241354c06145048500204c14818a98228070a83304408122040b000706aa2488148180843004214000780024440122438180aa418b216022898af48287c4503d208417205f89204080b1502c40c0a848508bc0d02c6410a9a02d0221031044081228005240029140521012242004a404a10048890120695910b19040080b0040582010b35a046a640a148185004c4002908042da00e90202c100858c982780c2872601d06810310c00102680903080a20048902020af1a00f990040106163405732040010300028400282),
  (0x52992a2b86499299301a0a1808080808080ff, 0x22302),
  (0x52992a2b864a5315301a0a1808080808080ff, 0x138858044a984831e068190b01000f02005480102a51a05a002600382d5a0444b80cb58146362431f101d1a01c8508940425a1603ac06005204b46806a340b04a91178145ac0a20b520e060800705ab4088970198d890c7c40408225c0c10020a800705ab408a970198d89081044abc083c0c1008430052141a90320590a4845407c4218183040216040320040a840c0de24055b804d603002b0155e041001e05681129488b588400122401044a8102840094e044801044900130003c090b0100912040415a34092f0a0f8d0043e28000282000a1562080010600040c)
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x52992a2b864c530d301a0a1808080808080ff, 0x7892043f201c0c8025a82f89204c6a0bf2081a5602d6220381900e3500404545620100282c8009800e1334c144148484035400e1314c544148480c1440a0a8042140390c1d02914004c100253a050a402160088d100251201d158804201aa6030a1a3422d13118e610850540a26a240216ca150e50b0480129a40a94004c1002500282dc0c1068e08f40b048042da02e1e0608347044282a01415070a0829d0240223440094480745620101c288c04144807405604900130042e00080d10085829044141502006a690a85c28200e1446020a100d50390c1000a4001e0100d50806a8800980080d100351001300101a00a0b100d502b0501580a2d0a2c0029002834108502f0a0809110007800244830989900c59401300141630a032403a02a224042e02004a005058020344021680052000f00030344031604032009120390c0041600209178d006b1040e3409709403858014240400142001410020c1424100040c),
  (0x52992a2b86899199301a0a1808080808080ff, 0x42140310c01886000c090060880106000142),
  (0x52992a2b868a5313301a0a1808080808080ff, 0x2010b400291c05202d80b04034404890082a0041120e0b04a708656a02c0488001e054c4145e212ae04957204e7810442c4408068001e001044a00149000a450148404890801290120680903080a20404142f103e906099604c03834ae0499788085204808225c0c100c43004214256a02c0488001e054c4145e2139e0411010500912354813ea4011f880d8d017c68021f14100418000508005040040c),
  (0x52992a2b868c530b301a0a1808080808080ff, 0x1e3401),
  (0x52992a3386299299301a0a1808080808080ff, 0x19820),
  (0x52992a33862a5315301a0a1808080808080ff, 0x1c140),
  (0x54a5325384c95199301a0a1808080808080ff, 0x1f1801),
  (0x54a5325385299195301a0a1808080808080ff, 0x783003c1101e0480),
  (0x588d161b864b1319301a0a1808080808080ff, 0xe0280),
  (0x58931a1b864b1315301a0a1808080808080ff, 0xc0d014403403d800003c00fc8078480e201a01f500001e0181808841890089030242009110210a0001420f8a01ad0132b021e1280),
  (0x58931a1b868a9315301a0a1808080808080ff, 0x1808128807004244833240003c03020310832004a0c0b508001e00101500382c01c26881704503408419002506001e00101530102467405302030520504040c2028408e89800f0096c101e4400e608181018841900b508001e0010152201c00641400e0b080a11004258081240148652446905520b5083128206648016a0804054001e00070590052020206202441812100382c01c1a2106411831023a27100e0001e0010150c080c01c1610142080a100c82801c16202441012130302595811401094022830112000830f09400010300028400282),
  (0x58931a1b868b1313301a0a1808080808080ff, 0x3690221e048076041083100204c01c260302a0290a03c088083a81b0a286701c941c0334078807000409880910420c407604072020100d00b50821242000f00841880ec083014403b0208c189640c500c0b790a072b023008a050c094022409c51334055001e02c44486682a602880f2044703032b023a1810cb02882d0923608a1c8080403402d420c04154a0c50128502d4132c0a20a42424e11c2839423244109120ce814c831431050080683010510831016a0405d138e06004244a011418089052981f90a06680aa1c808d0d0008182800780602880521400f48c84188003c00302a402242c812be4281c0150280250c09086040600e134403800204c60288040340781200489002444052140cd054c05101e40848e09c703032b023802a0cb028829090310511b0450403402d420c08154a0c50128502d4132c0a20a428850728424882122419d02990628620a0100d06040a2106202d40909c1734055da0288620a040c15a1a00001e012d0941485006054a6062867088c05100a42821062440342c812be4281c01500290a12382633415301440790223818195811c0150602241401286048401222080a104040d4a0e10503228005ac41c2334073014408081884188420c80ce90853449c68060a0e40ce81000f00c2c04420c430a030791003d8001e4080e40410122300541100e0804500848894012814c1424705800f00100d0b1503302051083100204d802a00f22007b0003c81019c220e40410122301121100d010911200a4100425a12800e41007204342404002820e4200005080081800830)
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x58951a1b862b1315301a0a1808080808080ff, 0x2201a1100e086d01819061808280de0363208750245c0828456190e888060540bc28223c23880704a68865b40329a0323e04c1780e1144500a128807055032402854e242588070750306014246162000e0b514a2701029d4090f214090831203c27d40c0c2d0881784c310c0148500c43043680e201c01d8020cc111818208ec12616023034000911000781540c9c05090040a9c484a4760908430185883c8503d409030301181a0004888003c00c4114022420114105e03880700421803a20402444001e040228012245d00c594d01a7a1073b002616080788501f02c8418860602001e0010c68102440142a4004a442280c0908024440e881080a104040c1d900002063190123b042008300e8a0000a0800284c6408),
  (0x58951a1b86899299301a0a1808080808080ff, 0x4022820112001822c04480060480050400830),
  (0x58951a1b868a5315301a0a1808080808080ff, 0x92981c7070709432a438030b10790a041b01405e0b92981c0682a201c00102a92981c507030943261620fa040a90e000bc161d8080c414494c0f09417180d000815300261486059c8110c40c0244882902427303311c01cc486b304261620fa04088f08e201c061620f2140c9680c4bc06420c802f0589780c0bc163112700a1330105016a1005e0b00a1320025180130a4302ce408876040122441481211e11c603824b40661620fa0408344284f806378032106407c4203b0100912811e1187e024168501e1c1048917c03072b02204312521484403820342405e130a409010543885226b4210f0e08244883b020a0290880704028480bc261886002089056048210a06060830301181a00c0c082020601222000f00e40ca331230ec0408f08f08532093880d412610a641e31325381210621850901224594a100c430010e40c2c400244430a11180a20148481e1c104891052048082248009410103101220b42c2148126004c38909442c446060825e108290a0841906040601224080818809100102a521c0000f03c850300890804500764003b0400040c0f8a00005080050400830),
  (0x58951a1b868c530d301a0a1808080808080ff, 0xe1600001e007640201140024447094038d0103a2801d820),
  (0x58951a2b862a9315301a0a1808080808080ff, 0x29302),
  (0x58951a2b862b1313301a0a1808080808080ff, 0x6c9029b9026b8143592210e48806248000781e160041e09c62840190341b82550309019068080b0800941598120f01d4780601c1a50309000f00562160906421062007068080b0800942106475030047a0683d0501285358300007800244851e01a0f01c841902020a00e0d1083218c180968510c430000f00572069381541e09db022433220003c02306460485303420c04140320c00706840511d409069a02fd020543a0683d05c0d0101b0a201425d02a169902ca4c0fa240ad3405fa040f85802201c019902e2070e0688127806802940a40c108322201c1e1600001e020f4144d8160250601285318300007800244851e01a0f01c8c1902020a0c43002058031044802160202c30581d80829e02a1489838705810042c188220a034200858080b184c138807006240800780a1e03001e20664090042c1481840d0328780d03c0e003c0084890501a0310c00816000813080a20048906040a00e0d46688611424003c005885066090478160405821062062182201c00c81a0cc1209b02c84188010260a40c200250404146140a2024210122003834420c86306030d01c8419181812302057982052d0a218860001e00ae40d0782ac60c03020509b02d0782a420c43020520085b03420202880320c007068809084048880450402241c680be42816320239d00400819e1281632040020c00028400282),
  (0x58951a2b86499299301a0a1808080808080ff, 0x22302),
  (0x58951a2b86899199301a0a1808080808080ff, 0x42140310c01085000c110060480106000142),
  (0x58951a2b868a5313301a0a1808080808080ff, 0x2c83000f03c244096055052140201a05e20683c0721064181028100d00182617881908320c0815a520388070052048100d1a520317881908320c0815100d00a40900449900129e52018ec10b8d014048903f101020a840224080911e1281cac081ad0243e2820040c004183ad0040028400282)
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def allReps : List Nat :=
  b0.map Prod.fst ++ b1.map Prod.fst ++ b2.map Prod.fst ++ b3.map Prod.fst ++
  b4.map Prod.fst ++ b5.map Prod.fst ++ b6.map Prod.fst ++ b7.map Prod.fst ++
  b8.map Prod.fst ++ b9.map Prod.fst ++ b10.map Prod.fst ++ b11.map Prod.fst

private theorem allReps_impossible : ∀ p ∈ allReps, Impossible p := by
  intro p hp
  simp only [allReps, List.mem_append] at hp
  rcases hp with hp | last
  swap; exact ok11 p last
  rcases hp with hp | last
  swap; exact ok10 p last
  rcases hp with hp | last
  swap; exact ok9 p last
  rcases hp with hp | last
  swap; exact ok8 p last
  rcases hp with hp | last
  swap; exact ok7 p last
  rcases hp with hp | last
  swap; exact ok6 p last
  rcases hp with hp | last
  swap; exact ok5 p last
  rcases hp with hp | last
  swap; exact ok4 p last
  rcases hp with hp | last
  swap; exact ok3 p last
  rcases hp with hp | last
  swap; exact ok2 p last
  rcases hp with hp | last
  swap; exact ok1 p last
  exact ok0 p hp

set_option maxRecDepth 65536 in
private def certTree : SetTree := buildTreeAux 20 allReps

set_option maxRecDepth 65536 in
private theorem certTree_all : certTree.All Impossible :=
  buildTreeAux_all 20 allReps allReps_impossible

private def checkTuple (pA pD pY pZ : List Nat) : Bool :=
  certTree.mem (canonPack (pA ++ pD ++ pY ++ pZ)).2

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
    if !(true) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !(decide (countBit pD 0 = 1)) then true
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
    if !(true) then true
    else
      (chooseList poolD kD).all fun pD =>
        if !(decide (countBit pD 0 = 1)) then true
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
private theorem checkK_0_0 : checkKMod 0 24 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_1 : checkKMod 0 24 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_2 : checkKMod 0 24 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_3 : checkKMod 0 24 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_4 : checkKMod 0 24 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_5 : checkKMod 0 24 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_6 : checkKMod 0 24 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_7 : checkKMod 0 24 7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_8 : checkKMod 0 24 8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_9 : checkKMod 0 24 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_10 : checkKMod 0 24 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_11 : checkKMod 0 24 11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_12 : checkKMod 0 24 12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_13 : checkKMod 0 24 13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_14 : checkKMod 0 24 14 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_15 : checkKMod 0 24 15 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_16 : checkKMod 0 24 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_17 : checkKMod 0 24 17 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_18 : checkKMod 0 24 18 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_19 : checkKMod 0 24 19 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_20 : checkKMod 0 24 20 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_21 : checkKMod 0 24 21 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_22 : checkKMod 0 24 22 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem checkK_0_23 : checkKMod 0 24 23 = true := by decide +kernel

private theorem checkK_0 : checkK 0 = true := by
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
    · refine all_of_mod _ _ 24 (by omega) fun r hr => ?_
      have hk : checkKMod 0 24 r = true := by
        interval_cases r
        · exact checkK_0_0
        · exact checkK_0_1
        · exact checkK_0_2
        · exact checkK_0_3
        · exact checkK_0_4
        · exact checkK_0_5
        · exact checkK_0_6
        · exact checkK_0_7
        · exact checkK_0_8
        · exact checkK_0_9
        · exact checkK_0_10
        · exact checkK_0_11
        · exact checkK_0_12
        · exact checkK_0_13
        · exact checkK_0_14
        · exact checkK_0_15
        · exact checkK_0_16
        · exact checkK_0_17
        · exact checkK_0_18
        · exact checkK_0_19
        · exact checkK_0_20
        · exact checkK_0_21
        · exact checkK_0_22
        · exact checkK_0_23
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
    (hA : pA.Sublist poolA) (hlA : pA.length = kA) (hfA : (true) = true)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA + 1) (hfD : (decide (countBit pD 0 = 1)) = true)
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
    (hfilt : (true) = true)
    (hfiltD : (decide (countBit (filterPool poolD D) 0 = 1)) = true) : False := by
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


private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex _ hbr
  have hD_pool : D ⊆ (poolD.map ofMask).toFinset := by
    have hEq : (({0, 1, 2, 3, 4} : Finset (Fin 7)).powersetCard 3).filter (fun t => (({{0, 5}, {0, 6}, {1, 2}, {3, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) = (poolD.map ofMask).toFinset := by decide +kernel
    rw [← hEq]; intro t ht; exact mem_filter.mpr ⟨hD ht, hsubP t (by simp [ht])⟩
  have hc0 := filterPool_countBit (by decide +kernel) (by decide +kernel) hD_pool 0
  have hfiltD : decide (countBit (filterPool poolD D) 0 = 1) = true := by
    simp only [decide_eq_true_eq]; change countBit (filterPool poolD D) (0 : Fin 7).val = 1; rw [hc0]; exact hbr.2
  exact solve_case hA hD hY hZ hDA hYcard hZcard hTcard hdeg hsubP hex (by rw [hbr.1]; exact checkK_0) rfl hfiltD

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 :=
  R38Unit21Proof.solve_all
