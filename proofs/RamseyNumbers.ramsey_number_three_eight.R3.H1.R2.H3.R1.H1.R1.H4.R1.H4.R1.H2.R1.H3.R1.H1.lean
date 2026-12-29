import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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

-- Adapted from @para1lel's proof in PR #386556 (verified at the merged commit).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5338ec131d56dc3dfc118e06da8396c11167e625/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.lean
-- Credit: @lfzax (original checker and construction)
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
private def pMasks : List Nat := [3, 5, 10, 20]
private def base12 : List Nat := [127, 1, 2, 4, 8, 16, 32, 64] ++ pMasks
private def poolA : List Nat := [97, 98, 100, 104, 112]
private def poolD : List Nat := [13, 14, 19, 22, 25, 26, 28]
private def poolY : List Nat := [35, 37, 41, 49, 38, 42, 50, 44, 52, 56]
private def poolZ : List Nat := [67, 69, 73, 81, 70, 74, 82, 76, 84, 88]

private def symFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 2, 1, 4, 3, 5, 6]
  | 2 => ![0, 1, 2, 3, 4, 6, 5]
  | 3 => ![0, 2, 1, 4, 3, 6, 5]
  | _ => id

private def symInvFun : Nat → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 2, 1, 4, 3, 5, 6]
  | 2 => ![0, 1, 2, 3, 4, 6, 5]
  | 3 => ![0, 2, 1, 4, 3, 6, 5]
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

-- ラベルの置換で得られる613通りの代表について、独立集合の大きさとラベルの和集合の大きさを比較する。
-- ラベルの和集合が小さすぎる場合は、独立性を崩し得るすべての辺を分岐先で調べる。
private def b0 : List (Nat × Nat) := [
  (0x61992a4c670d19312828283808080808080ff, 0x10384b08c194103100130f048002d0418144000618a02120020a3410100020c0020a),
  (0x61a32a4c670d192c2828283808080808080ff, 0x4023040125f0181302880008280020c00414),
  (0x61a3324c670d192a2828283808080808080ff, 0x200288401241008c004140008280082800106),
  (0x61a33254370d192c2828283808080808080ff, 0x30504),
  (0x61a33254570d192a2828283808080808080ff, 0x40030800e25b21812810c10026020510204841a446ec840ca043090a802004c200288168200680c034122428081688000828001056508080020c00414),
  (0x61a33254670c98ac2828283808080808080ff, 0x6181038803092608208201181008c400510004180041400828),
  (0x61a33254670d18aa2828283808080808080ff, 0x15128904a18100260201181008c400511c12030404400828001050004180082806a20),
  (0x61a33254670d19292828283808080808080ff, 0x6a5048181331e083b2105ea50081a03346205ed001e29019c10100020c0020a),
  (0x61a33254970d19262828283808080808080ff, 0x3d1001f80020484ea140f708001e8800fc0010242750a07b8400078040382201e103f010230504),
  (0x61a52a4c570d192c2828283808080808080ff, 0x1a8503d8091aa148800618800a49c181fe0204a311a00a22f88408c1c08c0a04102882024808024be0302605103028203602194809312020020a0004180041400828),
  (0x61a52a4c670d18ac2828283808080808080ff, 0x4023040125f0181302880008280082800106),
  (0x61a5324c370d192c2828283808080808080ff, 0x2da02328032034125b40440d04945a09c74108c1410010500d8080010500041b2420800414),
  (0x61a5324c570d192a2828283808080808080ff, 0x40124280b2f8042e48489a181800532496908320c00e098b252145611c4090800618800a41004930321060e0510242d8181a0223181909000c20051102d0808013020092400520201c2500a52806204038012121a941240098100491c0843da002014503814002c141d28238f041e78009c082001050702020020a0008281680800106),
  (0x61a5324c670c98ac2828283808080808080ff, 0x8160800a2460282301091410304012420092080460008280020c00414),
  (0x61a5324c670d18aa2828283808080808080ff, 0x20492102c10802482011800512d19808250c0100e060212282060051431e082e9411035100010500020c0020a),
  (0x61a5324c670d19292828283808080808080ff, 0xcb082e084901906000512aa504c85408a08180020ab09014840480020c00414),
  (0x61a53254370d18ac2828283808080808080ff, 0x30504),
  (0x61a53254570c98ac2828283808080808080ff, 0x2105a61018cf8050981032924a1103420082c018510020b00a03200a26001448100e00ba2002032018510020b0040640501900818b6820a0dc102890c691416d28238e82100186618482a241000828001052b10100020c00414),
  (0x61a53254570d18aa2828283808080808080ff, 0x550a26a851220492102420c1c091d8420a0323020c25a816c243261418b40199528360e48a09430050192810913d04316240456118280c8c0831b21030242400818a2d401e940100a2863c105d282206a08035107b40062c404a94040020a0020a00041400106),
  (0x61a53254570d19292828283808080808080ff, 0x7c0415a809a50a186060c689416422240682400aa2352827540440604c064183528258183123504dc011942862f20220680cd5011b52036ba40200a222a9068320c0040c8aa420b4a08e89414c08198e8212ad04d54820040c8090326860c8055100061851218881213528271c0c35520801032024188090c00484801f06d303269a183140a22a506842288a0c1820490fc040aa828082c9b8e061d109154482012064800a420b26e38187042455520804819280290409081028201032534900006192b10255210689416d28235520805a11181030014454f0410242400414800828aa404a89010004180041400828),
  (0x61a53254670d18a92828283808080808080ff, 0x1b0505b4a08d54825e014069431d8282a810920414490c0c684442802c080131b0505b4a08c0828a4434640098b0059d5482620499221a220459242030801300b060780502802c000618a042408046000c3000a244009808046281090e0110704083824001a880e080800828001050004180082806a08),
  (0x61a53254968c98ac2828283808080808080ff, 0x24260260601809806160010b10041600c24451e110641202e8431d040a4424c609284b0cea24100c82405d08526820c0819a450528109618412a24200030c1828802a82060a080aa200020a0004180041400828),
  (0x61a53254970d18a62828283808080808080ff, 0x2a0484e94058d02100413080530800a474a02140848100e0f8411c7820fe020460a0806a20004140008280020c00414),
  (0x61a53254970d19252828283808080808080ff, 0x5a08),
  (0x61a54654570d162a2828283808080808080ff, 0x200184015441024840030901118c01227a440fc040d09118400a2f80c0d5080801050004140010503a100a140400106),
  (0x61a54654670d16292828283808080808080ff, 0x801449088848406300488801441008cf80c0800418010500020a),
  (0x61a54654970d16262828283808080808080ff, 0x7c0607f0101f8101),
  (0x61a54664968c962a2828283808080808080ff, 0x188248c0184e20821400ca6441032218991084c88206051050032600c271048388208500329910471041188248500329910471048000619322101004c3104938820922218280194c8823882400f820d4842cc88401506132280181482002900061800a22808e24c88400a8480030ce2090400b2388208500329910471048000618800a4d80469400cb88209c4120001860101900288933211800e201509000719c4120801646c0234a0065c4104e2090000c3100148014440552402218001444a088c99a088150935a013a408de2090300489d9042a5505e2081688236664220205800a28089230604243361055504acd0471e083b30811344680288860424840a4001866182366412022098181092ba02180245c4180e20814c8a0264404400a2004140004180041400414),
  (0x61a54664970c96262828283808080808080ff, 0x3f0001e8800f840),
  (0x61a54664970d15262828283808080808080ff, 0x1af001),
  (0x61a54664a68c562a2828283808080808080ff, 0x33410),
  (0x61a54664a68c96292828283808080808080ff, 0xa8981cec804014453b201b8901c0030901119c4102064060028892039b44122cb022c0030b882040e04c090660321801904923202b4901520a081904840a82005110221220018401052020320c0232464200030ce209003b082445114828297104ed0216d2404710339510682a060a22640030c0051103a032aa207551030640600288aa260631433fc0409860cc1d8086107387822da48086011994505955044ac825d904355103180461808cbe03020030ce2090710411208494828206412102a08014440884880061004148080c810484959048150c980341441220018648c84200389d4180400520028890111823e11888a22c30425541394504c20a2488a20110912b2080190948c84000618200984406631048b883000a8181004c008160006188a0cde2081030132d2406220c80190902a120020a4005120824210028baa2016b2010020a0004180041400828),
  (0x61a54664a70c56262828283808080808080ff, 0x80c5b100d506120cc12120848040620082648e8277280344022e20810020a00041400106),
  (0x61a54664a70c96252828283808080808080ff, 0x15d048c0232d24060030ce2090770083f010323208004142710100020c0020a),
  (0x61a54664a70d14a62828283808080808080ff, 0x1f008356c045e800ecc405662031804656840d5b010c0122001862e5017f01032f201fe0008020a00041400106),
  (0x61a54664a70d15252828283808080808080ff, 0x5a08),
  (0x61a54664a70d16232828283808080808080ff, 0x9b4428088c00511488a2382241c1180600d03b2087e03020e820001867044080020c00828ec8807e0204004140e808),
  (0x61a92a4c370d192c2828283808080808080ff, 0x50504),
  (0x61a92a4c570d192a2828283808080808080ff, 0x94a08),
  (0x61a92a4c670c98ac2828283808080808080ff, 0x180608a28181008c202c208024b4640620092300c1141030201185048448406181441011408f821f88408010500020c0020a),
  (0x61a92a4c670d18aa2828283808080808080ff, 0x6a067a800f0c405eb001b088118104840b042049210049040230a081860510001050004180082806a08),
  (0x61a92a4c670d19292828283808080808080ff, 0x149614409242009208046181440a0819611024b4040008280020c00414),
  (0x61a93254370c98ac2828283808080808080ff, 0x30504),
  (0x61a93254370d18aa2828283808080808080ff, 0x31504),
  (0x61a93254370d19292828283808080808080ff, 0x30504),
  (0x61a93254570c98aa2828283808080808080ff, 0xd0a08),
  (0x61a93254670c98a92828283808080808080ff, 0x550518331224e20602a48c114103d1022d20b16844f00498181900c248c00b06040c01851097813822826c504c8460bf01020d5040782263c104188880b012800617c020e6c20a02a4805809031110054840c4609a282f42826041440f440c7030e3a0876820ac88180018603109000a252150234a09c2cc0e423080ba02f4041e08a0ad20260f44034a098311120018400a224840634302101140e809306222100a480061806122024264f01147980ae8093062221a504e00185f0083f0049a42031d01260cc2448406242221011401008c70059831090d2826700882004c242031a11101008c182061c1200e0820704040020a0004180041400828)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok0 : ∀ p ∈ b0.map Prod.fst, Impossible p :=
  of_valid b0 (by decide +kernel)

private def b1 : List (Nat × Nat) := [
  (0x61a93254968c98aa2828283808080808080ff, 0x25308c0c28406122cd900e6880818098d0a0852a82e48c0e2668313303cd101828908180980612200186015092344860c82400a22628900110902d04d0309101d480c08300030c064124b4114154040884818281005110040c4305040550462a80262a0030510055100004180041400828),
  (0x61a93254970c98a62828283808080808080ff, 0x818b5a00b100528d0210041331e08200828001050004180082830504),
  (0x61a93254970d19232828283808080808080ff, 0xb28273118004a91181060c01300030c28109040248c0118cc820182884c440bf0102cc808004140008280082800106),
  (0x61a94654968c962a2828283808080808080ff, 0x46c04c0d8180c80c0540c5344868a24765105280195444880aa4852c1385906942848c8a4b332080641202a062660323041202a12141488068310b21902a12720283e0302c0924cd10856084b3441250032ac10902a062b0607d82032a611c94434a0a4490a18e60828c10480683005424e601202a060a1424c082206412000c3062a2131500e45000010500105000106001053028218144030504),
  (0x61a94654970c96262828283808080808080ff, 0x1af001),
  (0x61a94654970d15262828283808080808080ff, 0x4c86003c82750383aa18188121388501dc200d280693818e642040a0640521800d0300488804860a0031016920090c00104c68501016033f0103c4a009928031282060a08c0a200020a0004180041400828),
  (0x61a94664a68c95292828283808080808080ff, 0x69807520032124ac9046186151303c412454448a822c7c414438708d44c0f1049030c185040c000c30080c8324180442445c50004a8944182470268270caaa3020cc30c702283209256423a228903212000c30401300c824082427a0a01c1500860cdaa8810483108014403412605010221200488801052605107a28022ea01571006450400d44006a09e92010020a0020a00041400106),
  (0x61a94664a70c55262828283808080808080ff, 0x40629192481018802098a9a0934309e84a2420908400a21004c00d032f40220a430fc040b02823f200233410625104ed0068804400828001050010500020c33404),
  (0x61a94664a70c94a62828283808080808080ff, 0x14a04201029004131c14119d005bd008d5c4047682217505cf8008010500020c0020a),
  (0x61a94664a70c95252828283808080808080ff, 0x1b827d41815040c08026000a24400a266c10f84a0420908c0a80001867e0205d340200828072020008280082800106),
  (0x61a94664a70c96232828283808080808080ff, 0xec2091144770087e050341b03dd008aaa043a830200512aa8c01002884052410584404447e0204006195d10155404302883f800345102004140008280082800106),
  (0x61a94664a70d15232828283808080808080ff, 0x3504),
  (0x61a94a64a70c54a62828283808080808080ff, 0x1f9001),
  (0x61a94a64a70c55252828283808080808080ff, 0x1eb004241883a41378042302210209080244487821fe80070a405f808102d011690100082800106),
  (0x61a94a64a70c56232828283808080808080ff, 0x30d41220098cd009aaa0401806545044cd00988026181018c008c4044447c00de0111f808187821aaa02001051fa001a28810008280020c00414),
  (0x61b12634370d192c2828283808080808080ff, 0x82c40030880125c8082201490802331e0820d808181820010500020c0020a),
  (0x61b12634570d192a2828283808080808080ff, 0x603085021208141100248801242008c181840008280020c00414),
  (0x61b12a2c370d192c2828283808080808080ff, 0x30302),
  (0x61b12a34370d18ac2828283808080808080ff, 0x70504),
  (0x61b12a34570c98ac2828283808080808080ff, 0x1caa03f018172a80fc0607e2012cc42052e047c42071f003e5401030910c0c20010500020a),
  (0x61b12a34570d18aa2828283808080808080ff, 0xc9410),
  (0x61b12a34570d19292828283808080808080ff, 0x162185889090c0610148880206465202365044e0a09501a365210189614809206040c40058040a0be030201744ec840829113101440a4446521000819222424800b200511012122001846070418182101240205042008ce5a0063c1059682000414181840020a00020c0020a),
  (0x61b12a4c570d19262828283808080808080ff, 0x85881906153105921290c08480061802064010b10201c22b4138e821a9882a560671c0460d818c74108320c2400a40104c00826008190190600704403c0201e100c0a21113023028201e081948200082803c040010500020c0020a),
  (0x61b12a4c670d18a62828283808080808080ff, 0x40c402a4202c06018908040c40104c035100004180041400828),
  (0x61b12a4c670d19252828283808080808080ff, 0x5a08),
  (0x61b1322c370d192a2828283808080808080ff, 0x30302),
  (0x61b13234370c98ac2828283808080808080ff, 0xe4109a970101b8094121272e007250471f002c9810181820010500020d16102),
  (0x61b13234370d18aa2828283808080808080ff, 0x556100949062c0181c0140a4b9a022f1405c91418250c2ca413e5009810517c0a05e280a402921004663c107ea003f1401f884081a8200d44030304004140010500020c0020a),
  (0x61b13234370d19292828283808080808080ff, 0x1811200a44405212534904040c800a2200829012120148880a424a6920008190014440484880061302241c180964a0989a8118103080525f02811004673c0059904000828001050004180082830304),
  (0x61b13234570c98aa2828283808080808080ff, 0x301842810c62804b140440a052030922002c020504980b303092628209ca8085009218182040a08401180f06006a106280480c2492504dc5011008188606040d440c7820018488606100d404004140008280020c00414),
  (0x61b1324c370d19262828283808080808080ff, 0x5168271d043ec010664083b20440e0880780403c200c14100082800828),
  (0x61b1324c670c98a62828283808080808080ff, 0x81880c284061220051100a9080b01802062008260020a00041400106),
  (0x61b1324c670d19232828283808080808080ff, 0x144840b0460282301091410304012420092080460010500041400106),
  (0x61b13254370d19252828283808080808080ff, 0x111302),
  (0x61b13254570d19232828283808080808080ff, 0x111302),
  (0x61b1464c670c96262828283808080808080ff, 0x3f0001e8800f840),
  (0x61b1464c670d15262828283808080808080ff, 0x100288401241008c004140010500020c0020a),
  (0x61b14654370d16262828283808080808080ff, 0x30504),
  (0x61b14654570c96262828283808080808080ff, 0x3d1001f0800fc00),
  (0x61b14654570d15262828283808080808080ff, 0xaa410),
  (0x61b14654670c56262828283808080808080ff, 0x8034404162800610041302011911308a20110020a00041400106),
  (0x61b14654670c96252828283808080808080ff, 0x89d0483b0836411311308182062b108020118400a2fa080ed900440921f4081572088004180041400828),
  (0x61b14654670d14a62828283808080808080ff, 0xdc120412511304a2141002888815040580c1024804023020118400a20020a000418010500020a),
  (0x61b14654670d15252828283808080808080ff, 0x5a08),
  (0x61b14654670d16232828283808080808080ff, 0x8014400b2400591000c30a170001544e01c18045132c503b20c18b920902a0801445000c2102481002882011971301aa980444c081d0400e840004140008280020c00414),
  (0x61b14664370c96262828283808080808080ff, 0x3d1001f8000f840),
  (0x61b14664370d15262828283808080808080ff, 0x1ae0115640862814f90084a0818e40090290c224a09c8022078222b2040068180104c0122201603222605af001024304bc105d9041ec8010020a000418010500020a)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20520000 in
private theorem ok1 : ∀ p ∈ b1.map Prod.fst, Impossible p :=
  of_valid b1 (by decide +kernel)

private def b2 : List (Nat × Nat) := [
  (0x61b14664570c95262828283808080808080ff, 0xa0818ea0418c0860401300e41008144100289e11000580c28501000418010500020a),
  (0x61b14664670c94a62828283808080808080ff, 0x100288801441008c02032008148040a40104c004140010500020c0020a),
  (0x61b14664670c95252828283808080808080ff, 0x10028b2c01bc80901004c10028b901041008c38d04d5c4041c8200e4040020a0020a00020c0020a),
  (0x61b14664670c96232828283808080808080ff, 0x8014404064089640144922268000a220203201213200184400a208046544c0801050aa8100020a00041a8a2040020a),
  (0x61b14664670d15232828283808080808080ff, 0x3504),
  (0x61b14a54370d16252828283808080808080ff, 0x111302),
  (0x61b14a54570c96252828283808080808080ff, 0x111302),
  (0x61b14a54570d15252828283808080808080ff, 0x111302),
  (0x61b14a54570d16232828283808080808080ff, 0x111302),
  (0x61b14a64370c96252828283808080808080ff, 0x111302),
  (0x61b14a64370d15252828283808080808080ff, 0x1ee001),
  (0x61b15254370d15252828283808080808080ff, 0x111302),
  (0x62992a4c570d19312828283808080808080ff, 0x3402318081951185202420c084ae23028009860046080248050980582203026024148062490f061018910240c8c0a21e841102d042c0a01604054a4040020a0004180041400828),
  (0x62a32a4c570d192c2828283808080808080ff, 0x6828036043602465188da084650d4140d048605043028118124040125f018130288036080010500041406c202428080020c0020a),
  (0x62a32a4c670d18ac2828283808080808080ff, 0x402304012460510f80c08010500041400106),
  (0x62a3324c370d192c2828283808080808080ff, 0x6828036043606071024c48091000c3001444a0a120103201a09001444e0a10034120360431d042a0032b4a088c14101b08192104004140010500041400106),
  (0x62a3324c570d192a2828283808080808080ff, 0xe012070210d9081e5a010e042054a0d5001901a0925e082a80a2202467a1204da4234148436a08fd0807e81020680c54031012120168216941190a821c0a01a1410f0a00485011c08201680800414004140008280020c70202),
  (0x62a3324c670c98ac2828283808080808080ff, 0x200288401241008c004140010500041400106),
  (0x62a3324c670d18aa2828283808080808080ff, 0x1008c100497c0a06d282260212a8a020008280082800106),
  (0x62a3324c670d19292828283808080808080ff, 0x4023040125f0281b4a08980848a0818d4a09f4a008008280020c00414),
  (0x62a33254370d18ac2828283808080808080ff, 0x30504),
  (0x62a33254570c98ac2828283808080808080ff, 0x1d202669c1002e060121300c24400512030a223e0860e09a06124030916185000c248061440082c618410020b00a0320242661840a1f08202062b6a005850400082890a02962020004180041400828),
  (0x62a33254570d18aa2828283808080808080ff, 0x121504),
  (0x62a33254570d19292828283808080808080ff, 0x144802a840d24287a20ba224521501000c4f8840c8541240888010520242463c10756802d0a08485014a90100082800106),
  (0x62a33254670d18a92828283808080808080ff, 0x80130e109308046040231001452150418206352827d280200828382020010500020c0020a),
  (0x62a33254968c98ac2828283808080808080ff, 0x29881a0ba02182811810639801be440549d01585011a14040c80c04c0c5268240c24586120a4d04e3a084130300b21248d09e18410074240c824b0a021408480061971410055040c14401544030504004140008280082800106),
  (0x62a33254970d18a62828283808080808080ff, 0x34a80c0b01807304064185168272460778411182820c14400d44050212b0a020010500020c0020a),
  (0x62a33254970d19252828283808080808080ff, 0x5a08),
  (0x62a52a4c570d18ac2828283808080808080ff, 0x1e85010018603e803908080d808),
  (0x62a5324c370d18ac2828283808080808080ff, 0x2002904012430502f82408280c81b0100020a0041400041b2420800414),
  (0x62a5324c570c98ac2828283808080808080ff, 0x169411c20120280cb0c2098c4040020a0004180041400828),
  (0x62a5324c570d18aa2828283808080808080ff, 0x1e9401),
  (0x62a5324c570d19292828283808080808080ff, 0x4003129e0820b41205a28400310020a4aa033030260320c3a011a700900242410026200189000c4008290802484012582084b4a08e29010e041000828001050010500020c70202),
  (0x62a5324c670d18a92828283808080808080ff, 0xc24246028228206080248401241008cf82408010500041400106),
  (0x62a53254570d18a92828283808080808080ff, 0x144a22aa4138212400186040a090014806a2090a8202c08816025a8404004140008280020c00414),
  (0x62a53254970d18a52828283808080808080ff, 0x1f8401),
  (0x62a5464c570d162a2828283808080808080ff, 0x9090c4844630048820510d088430119200291802449088c20051485413e030230212001866a54001d01000828001051428080082800106),
  (0x62a5464c670d16292828283808080808080ff, 0x100288401241008c0020a000418010500020a),
  (0x62a54654570d16292828283808080808080ff, 0x300490921240f24004831040a0880144015421024830049092124400a2800627c06075080921504008290010501d08050a020008303a020010500020a),
  (0x62a54654970d16252828283808080808080ff, 0x7a08),
  (0x62a54664370d16292828283808080808080ff, 0x544c0c06431330894809208c26266112d0120200512002901206580064c20260241881d021ec80195a08bb20865e08311504680c003a080008280e808000833404080041400828),
  (0x62a54664570c562a2828283808080808080ff, 0xf3080a4202f04000a248088c60091750602a860670a10fc400e5441760912cd02291a040250c040131c41041804c0300c8a1440102884044671040be1102400a23850448d04001051894042a5010008280020c00414),
  (0x62a54664570c96292828283808080808080ff, 0x12b411c20120240c80041433208004146310100020c00414),
  (0x62a54664570d15292828283808080808080ff, 0x18614506418600191558220314201222024188020a40486097820bb208406a212b411f6400942808010500020ac52020004180082803504),
  (0x62a54664670c56292828283808080808080ff, 0x1453030190c034088150309080ce2081100288064253240410149000c3040130400a20804600144a648112b4110020a0004180041400828),
  (0x62a54664968c562a2828283808080808080ff, 0x1171038b8118c9863028480030ce20907100880683015133600c204024ad0513c4104280190c0a22d0512800a40018631048bd0112400a206411550c0e5541216293600c2058a4d80149c410491a020c084800619c41203550448d02366803d5101065104cd0432aa020ea080020a0020a00020c0020a),
  (0x62a54664968c96292828283808080808080ff, 0x3001980105287920e1021020124401a218144300488a0065c4120001860020a00041400106e20824cd0400082833210)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24840000 in
private theorem ok2 : ∀ p ∈ b2.map Prod.fst, Impossible p :=
  of_valid b2 (by decide +kernel)

private def b3 : List (Nat × Nat) := [
  (0x62a54664970c56262828283808080808080ff, 0xaa1818c0863b804004062009a4000c3246090020580203100413000a2523408f80c0ce9047f0103dc101004140008280082800106),
  (0x62a54664970c96252828283808080808080ff, 0x13a411c20121400cb8820800414000830cc8200041400828),
  (0x62a54664970d14a62828283808080808080ff, 0x200188400a21004c0041300209802052004140008280082800106),
  (0x62a54664970d15252828283808080808080ff, 0x1ba401),
  (0x62a54664970d16232828283808080808080ff, 0x5a2139104620029060510500329d208f34085d9043f900188a8203a080604240030cfc040e654001d010008280010500041800829c1104),
  (0x62a54664a68c56292828283808080808080ff, 0x102a098070588064e20905c4a0520848104902005140031222a080041406501000418080c400828001050221801e4800ca20),
  (0x62a54664a70c56252828283808080808080ff, 0x6e9005882440030c07d0003c1081f08198404004140008280020c05a02),
  (0x62a54664a70d14a52828283808080808080ff, 0x16f001),
  (0x62a92a4c370d18ac2828283808080808080ff, 0x50504),
  (0x62a92a4c570c98ac2828283808080808080ff, 0x90a08),
  (0x62a92a4c570d18aa2828283808080808080ff, 0x141504),
  (0x62a92a4c570d19292828283808080808080ff, 0x94a08),
  (0x62a92a4c670d18a92828283808080808080ff, 0x161500),
  (0x62a9324c370c98ac2828283808080808080ff, 0xa0520082c3260431d04369411c78208280ca2c208c9808004140008280020c00414),
  (0x62a9324c370d18aa2828283808080808080ff, 0x111504),
  (0x62a9324c370d19292828283808080808080ff, 0x131500),
  (0x62a9324c570c98aa2828283808080808080ff, 0xd0a08),
  (0x62a9324c670c98a92828283808080808080ff, 0x90a81141030c242523303ca00665021181030808a0100490802482011969411004140010500020c0020a),
  (0x62a93254370d18a92828283808080808080ff, 0x30504),
  (0x62a93254570c98a92828283808080808080ff, 0xd0a08),
  (0x62a93254968c98a92828283808080808080ff, 0x131500),
  (0x62a93254970c98a52828283808080808080ff, 0x1133032810938203060a05f8401cd801de1044008298f8019620200e8080020c0020a),
  (0x62a93254970d18a32828283808080808080ff, 0x121504),
  (0x62a9464c370d162a2828283808080808080ff, 0x111504),
  (0x62a9464c570c962a2828283808080808080ff, 0x90a08),
  (0x62a9464c670c562a2828283808080808080ff, 0x3b2084150906c022d9104b3208f99043b2209f600182a12121018b2a09020317b008642a092f041625100004180041400828),
  (0x62a9464c670c96292828283808080808080ff, 0x100288401241008c0020a0004180041400828),
  (0x62a9464c670d15292828283808080808080ff, 0x123500),
  (0x62a94654370d16292828283808080808080ff, 0x30504),
  (0x62a94654570c562a2828283808080808080ff, 0x121504),
  (0x62a94654570c96292828283808080808080ff, 0x12f401),
  (0x62a94654570d15292828283808080808080ff, 0x122504),
  (0x62a94654670c56292828283808080808080ff, 0x485064854100f404c4a02c9504d14c0e56822032120020a4c90100020c0020a),
  (0x62a94654968c562a2828283808080808080ff, 0x121504),
  (0x62a94654968c96292828283808080808080ff, 0x131500),
  (0x62a94654970c56262828283808080808080ff, 0x203100d1221e8838f041d5a0021e8240041400828),
  (0x62a94654970c96252828283808080808080ff, 0x924302880188c0cd82187a20eb90071e08200828),
  (0x62a94654970d14a62828283808080808080ff, 0x132500),
  (0x62a94654970d15252828283808080808080ff, 0x122504),
  (0x62a94654970d16232828283808080808080ff, 0x13b401),
  (0x62a94664370c562a2828283808080808080ff, 0x111504),
  (0x62a94664370c96292828283808080808080ff, 0x324800829010190044b14d0610190c0240ca56822c0a2087a20d554022aa0aaa808004140010500041400106),
  (0x62a94664370d15292828283808080808080ff, 0x112504),
  (0x62a94664570c95292828283808080808080ff, 0xb0a08),
  (0x62a94664670c55292828283808080808080ff, 0xd8504f32085c24260030c5040c100288c3506c08a00804624203256822c4a206850400d4126480800414000830008280105003510),
  (0x62a94664968c95292828283808080808080ff, 0x113500),
  (0x62a94664970c55262828283808080808080ff, 0x9d208f70807f0102f02801810948d0100020c00414)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok3 : ∀ p ∈ b3.map Prod.fst, Impossible p :=
  of_valid b3 (by decide +kernel)

private def b4 : List (Nat × Nat) := [
  (0x62a94664970c94a62828283808080808080ff, 0x2048c191090e984400618a9a097814043d407f01037a401605040008280020c00414),
  (0x62a94664970c95252828283808080808080ff, 0x1f9001),
  (0x62a94664970c96232828283808080808080ff, 0x4da03820526e880602b08808881d308800c30b2606400a2605103c0a03f010200414554040004180041400828),
  (0x62a94664970d15232828283808080808080ff, 0x3504),
  (0x62a94664a70c54a62828283808080808080ff, 0x13b401),
  (0x62a94664a70c55252828283808080808080ff, 0x112504),
  (0x62a94664a70c56232828283808080808080ff, 0x111504),
  (0x62a94664a70c94a52828283808080808080ff, 0x66c1083118002490c0a2087a20d594029e082c1a08),
  (0x62a94664a70d14a32828283808080808080ff, 0x111504),
  (0x62a94a4c370d16292828283808080808080ff, 0x131500),
  (0x62a94a4c570c562a2828283808080808080ff, 0x90a08),
  (0x62a94a4c570c96292828283808080808080ff, 0x90a08),
  (0x62a94a4c570d15292828283808080808080ff, 0x94a08),
  (0x62a94a4c670c56292828283808080808080ff, 0xa162001882009210049040232e0a0b2f041684400008280082800106),
  (0x62a94a54570c56292828283808080808080ff, 0x90a08),
  (0x62a94a54970c56252828283808080808080ff, 0x19f001),
  (0x62a94a54970d14a52828283808080808080ff, 0x5a08),
  (0x62a94a64370c56292828283808080808080ff, 0x2a82080d0120020a000419550100020a),
  (0x62a94a64570c55292828283808080808080ff, 0xb0a08),
  (0x62a94a64970c54a62828283808080808080ff, 0x54d048c0a0ad28080104c070217e02040041400106),
  (0x62a94a64970c55252828283808080808080ff, 0x17a401),
  (0x62a94a64970c56232828283808080808080ff, 0x8014820098fc0408300c955011451040020a0020a00041400106),
  (0x62a94a64970c94a52828283808080808080ff, 0x66280201ca00188400a446c11bb202080344105820660c000c31534102048c200520310c343412a081800299081233425120030cd0146ee48041c8242009800289000c30801482048ca621000288820124b120d888d18310c0801482b819890c171003151030808a0200d104024800618a9a08404447e1006881093a4119da00fe02069880833202004140008280082800106),
  (0x62a94a64970d14a32828283808080808080ff, 0x113500),
  (0x62a94a64a70c54a52828283808080808080ff, 0x2090850424d9044e3c00c80148c08248928203808bf010205a02ac2020004180041400828),
  (0x62a94a8c570b15292828283808080808080ff, 0x90a08),
  (0x62a94a8c970b14a62828283808080808080ff, 0xc4840621202a06008148040a40104c87a208008280020c00414),
  (0x62a94a8c970b15252828283808080808080ff, 0x82c10ae10e5708280888812424cc40c0c819bd001b82c0c003100488860184ad28047c107f0102a1a08892825290100020c0020a),
  (0x62a94a8ca70b14a52828283808080808080ff, 0x2226001448c0245400648f2088281880e480a0a200501901c822b080800414039010020a00020c0020a),
  (0x62a94a8cc70a94a52828283808080808080ff, 0x100d1300233760020650430091000c33f0102b9a00a62020004180041400828),
  (0x62a94a8cc70b14a32828283808080808080ff, 0x40431020130062488b3040280c941441e90217c410c7d005390211e411fc40080d443f010201142010292720221e8820041401a810004180041400828),
  (0x62b1262c370d192c2828283808080808080ff, 0x30302),
  (0x62b12634370d18ac2828283808080808080ff, 0xed0408c0430203042008c2004972d007e09025050206c040010500020c0020a),
  (0x62b12634570c98ac2828283808080808080ff, 0x5c0e04a0424301842004910024840119c94110020a000418606100020a),
  (0x62b12634570d18aa2828283808080808080ff, 0xa042430184181c0100248801242008c181840008280020c00414),
  (0x62b12634570d19292828283808080808080ff, 0x400710801244009210046689414020a440092800627c0604062c52e045930060320c31e042ae820f4a00eba00714808c9012c78208c0c0b9282000414181840020a00020c0020a),
  (0x62b12a2c370d18ac2828283808080808080ff, 0x30302),
  (0x62b12a34570d18a92828283808080808080ff, 0x8634601658800e272021060308880b0e4050181033909000f240081412d2827e0302d109330206521090c0e0840490e42020c083100160102821004601a88282a099f001c7820f250440d41000414000830008286061000828),
  (0x62b12a4c570d18a62828283808080808080ff, 0x8ad04e3a0875c0820624200c2600818b5c04396023cb4108c08481906006a020103100a908090c00104c02c06181413d082006a20004140008280082800106),
  (0x62b12a4c570d19252828283808080808080ff, 0x5a08),
  (0x62b12a4c670d18a52828283808080808080ff, 0x5a08),
  (0x62b1322c370c98ac2828283808080808080ff, 0x30302),
  (0x62b1322c370d18aa2828283808080808080ff, 0x30302),
  (0x62b1322c370d19292828283808080808080ff, 0x30302),
  (0x62b13234370d18a92828283808080808080ff, 0xc9051c80133241472004c008292482ccc0830cc8081818404060924867f040518144100260c081841292100467650071e083f048188a820c0c080d41030304004140010500041400106),
  (0x62b13234570c98a92828283808080808080ff, 0x19283393103058306310821c09a0303287824e31082588180c444c620263a08581031931039002602c10b1e8018f041e4a088c0c080c244303080020a000418010500020a),
  (0x62b1324c370d18a62828283808080808080ff, 0x1c0a08c042555405034110160328b4138e821664087a10440d44030510080c208024be0902305020020a0004180041400828)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 74100000 in
private theorem ok4 : ∀ p ∈ b4.map Prod.fst, Impossible p :=
  of_valid b4 (by decide +kernel)

private def b5 : List (Nat × Nat) := [
  (0x62b1324c370d19252828283808080808080ff, 0x5a08),
  (0x62b1324c570c98a62828283808080808080ff, 0x81880c284061220051100a9080b01802062008260004180041400828),
  (0x62b1324c570d19232828283808080808080ff, 0x6040c2c2088a043000a22034123320431d0418e821ea404f10234e0121d400d6640875202581030a003290a827a1044e0410702020020a0004180041400828),
  (0x62b1324c670c98a52828283808080808080ff, 0xc05046021228206080248401241008cf82408008280020c00414),
  (0x62b1324c670d18a32828283808080808080ff, 0x401241008c88982180848a0819e8411f82408008280020c00414),
  (0x62b13254370d18a52828283808080808080ff, 0x30504),
  (0x62b13254570c98a52828283808080808080ff, 0x1ac400),
  (0x62b13254570d18a32828283808080808080ff, 0x121504),
  (0x62b1462c370d162a2828283808080808080ff, 0x30302),
  (0x62b14634370d16292828283808080808080ff, 0x100288a270650122181441002884011911504181820004180041400828),
  (0x62b14634570c562a2828283808080808080ff, 0x1b28098f021b72080614180e2425950481018b1e0838940491a021528099804400106001050020a35680030302),
  (0x62b14634570c96292828283808080808080ff, 0x18f401),
  (0x62b14634570d15292828283808080808080ff, 0x80344b480dc520274420c4011803504ee800fd0207e900250a02000830008286061000828),
  (0x62b1464c370d16262828283808080808080ff, 0x1c0a00e81003d44a0a26206980034180403800d060100e080898c8246c4051020b09000c4200510028880a0c90f4415560883a04002098aa81202c066a90441d080305040741000d03060a0400414074040020a00041400106),
  (0x62b1464c570c96262828283808080808080ff, 0x43d1041f0800fc00),
  (0x62b1464c570d15262828283808080808080ff, 0x8ad04e290405c427e84802854048940840b040340cf700094282244b0074303d7200fd020644a080580c001051428080020c00414),
  (0x62b1464c670c56262828283808080808080ff, 0x100288445241008c89a02000c32882451100c004140008280020c00414),
  (0x62b1464c670c96252828283808080808080ff, 0x100288401241008c0020a0004180041400828),
  (0x62b1464c670d14a62828283808080808080ff, 0x88248201181048c2005148940800829ce021888060004180041400828),
  (0x62b1464c670d15252828283808080808080ff, 0x5a08),
  (0x62b1464c670d16232828283808080808080ff, 0x100288401241008c0020a0020a00041400106),
  (0x62b14654370d16252828283808080808080ff, 0x30504),
  (0x62b14654570c56262828283808080808080ff, 0x101899806002058020310041302f41250a080020a0020a00020c0020a),
  (0x62b14654570c96252828283808080808080ff, 0x1ae401),
  (0x62b14654570d14a62828283808080808080ff, 0x55218c850339c043d60038084600dc0820510400a2d5a00881213e410322504d5208142823d48020580c28501000418010500020a),
  (0x62b14654570d15252828283808080808080ff, 0x122504),
  (0x62b14654570d16232828283808080808080ff, 0x121504),
  (0x62b14654670c56252828283808080808080ff, 0xa818998442810c246192a04300102c6c9204201181088c200516a90400a44401248020310020a0004140f04207c200168080020d32404),
  (0x62b14654670d14a52828283808080808080ff, 0x5a08),
  (0x62b14654970d13252828283808080808080ff, 0x7a08),
  (0x62b14664370c56262828283808080808080ff, 0x39d0030780daa082455414180652b80991a0473208754822aa8100020a0004180041400828),
  (0x62b14664370c96252828283808080808080ff, 0x102c0391430d8080807087c20e1a033d5002c0032e6410ea9042a8208aa81000414000418008280020a),
  (0x62b14664370d14a62828283808080808080ff, 0x1ee001),
  (0x62b14664370d15252828283808080808080ff, 0x112504),
  (0x62b14664370d16232828283808080808080ff, 0x111504),
  (0x62b14664570c94a62828283808080808080ff, 0x33a09674108020a3e4102f0880),
  (0x62b14664570c95252828283808080808080ff, 0x18e400),
  (0x62b14664570c96232828283808080808080ff, 0x365012c0032e6410ea904555021451040020a0004180041400828),
  (0x62b14664570d15232828283808080808080ff, 0x3504),
  (0x62b14664670c94a52828283808080808080ff, 0x803446a09305019080260801441008c001861ac808040a40c4441820653c1079c80271a09004140008280082800106),
  (0x62b14664670d14a32828283808080808080ff, 0x1ee001),
  (0x62b14664970c93252828283808080808080ff, 0xd14068c084a47413cc8210609961903354810005125040c6390105f01379003ac881d1048a04118d0082dc208fe020406604033080020a000418010500020a),
  (0x62b14664970d13232828283808080808080ff, 0xfc040962c0e0230859a03784407b0014a1424f0a00034067f000622a080020a1810900cc100020c00414),
  (0x62b14664a70d12a32828283808080808080ff, 0x3302),
  (0x62b14a2c370d16292828283808080808080ff, 0x30302),
  (0x62b14a4c370d16252828283808080808080ff, 0x7a08),
  (0x62b14a4c570c96252828283808080808080ff, 0x1cc400)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26250000 in
private theorem ok5 : ∀ p ∈ b5.map Prod.fst, Impossible p :=
  of_valid b5 (by decide +kernel)

private def b6 : List (Nat × Nat) := [
  (0x62b14a4c570d14a62828283808080808080ff, 0xe31111441910901098b9084055a08a00320320c0090c002052010290041328a0191720906418001c62222883021240058040a2040125000c40102900814802099c84200051101603354823ea4000020a000418010500020a),
  (0x62b14a4c570d15252828283808080808080ff, 0x1ea401),
  (0x62b14a4c570d16232828283808080808080ff, 0x19981942489808499600d0740865a0252d4131110cb8881840a2041524400a4005111424312d4139600d8b806dc440e5e08202252008a26a9047d48037150190a827a5000604240030cb4a8003a0200082800106001050020a01d0400e840),
  (0x62b14a4c670d14a52828283808080808080ff, 0x5a08),
  (0x62b14a54570d14a52828283808080808080ff, 0x5a08),
  (0x62b14a64370d14a52828283808080808080ff, 0x5a08),
  (0x62b14a64570d14a32828283808080808080ff, 0x53409480148800b0a4a82d054369a01b5500c1024c3f20058092003510564086a9047d9001e84800b981fd0207d88000082801a810008280082800106),
  (0x62b14a64970d12a32828283808080808080ff, 0x1f8401),
  (0x62b1522c370d15292828283808080808080ff, 0x30302),
  (0x62b1524c370d14a62828283808080808080ff, 0xcc820),
  (0x62b1524c370d15252828283808080808080ff, 0x112504),
  (0x62b1524c370d16232828283808080808080ff, 0x111504),
  (0x62b1524c570d15232828283808080808080ff, 0x3504),
  (0x68952634570d19312828283808080808080ff, 0x20049080231e0300c0510181840008280020c00414),
  (0x68992634370d19312828283808080808080ff, 0x7c1205e0c00f0280),
  (0x68992a2c370d19312828283808080808080ff, 0x30302),
  (0x68a32634370d192c2828283808080808080ff, 0x40051100a484011800828001050004180082830304),
  (0x68a32634570d192a2828283808080808080ff, 0x400d11002484011830308004140008280020c00414),
  (0x68a32a2c370d192c2828283808080808080ff, 0x30302),
  (0x68a32a34370d18ac2828283808080808080ff, 0x70504),
  (0x68a32a34570c98ac2828283808080808080ff, 0x821a240051080230674120612402032008588020b00a032b0a085b50046060430308004140008280020c00414),
  (0x68a32a34570d18aa2828283808080808080ff, 0x149410),
  (0x68a32a34570d19292828283808080808080ff, 0x2c580b8901205222005509616014b440008290121231e082b4a08e5a002428080020c00414),
  (0x68a32a4c570d19262828283808080808080ff, 0xf01833028110e61419061d288129c828c0848c082490a8040051181603e0302908a00641814e414a311a227231804c2508881906003b04181090c1c082151060502202420802480f0414a4100041400e0300041407804485010010500020c60510),
  (0x68a32a4c668c98ac2828283808080808080ff, 0x41051080248201180aa08004140008280020c00414),
  (0x68a32a4c670d18a62828283808080808080ff, 0x90b04d700800ec10190300030cd310168a80f1d0400580c035101c1410c0a21aa002a8a020010500020c0020a),
  (0x68a32a4c670d19252828283808080808080ff, 0x5a08),
  (0x68a3322c370d192a2828283808080808080ff, 0x30302),
  (0x68a33234370c98ac2828283808080808080ff, 0x40051202a08cb019410902014908023060608004144b0810004180041400828),
  (0x68a33234370d18aa2828283808080808080ff, 0x20828ae280a40292f81408802300d410303040020a0020a00041400106),
  (0x68a33234370d19292828283808080808080ff, 0xc0818c92130522272504526a066040c2014908023040198800a20051100414809091cf00172504e3c10460604303040020a0004180041400828),
  (0x68a33234570c98aa2828283808080808080ff, 0xc2480a0322004c08023049118800a2030910c0c20008280082806a020008280020c90a02),
  (0x68a3324c370d19262828283808080808080ff, 0x320c0040c920052a0a0c008190100e16c051a0a064801480209802064008260320c00e088078041828201e1000f04000414000830c1408010500020a),
  (0x68a3324c668c98aa2828283808080808080ff, 0x41051080248201180aa08000830008280082800828),
  (0x68a3324c670c98a62828283808080808080ff, 0x200288401241008c004140008280020c00414),
  (0x68a3324c670d19232828283808080808080ff, 0x400d13a024c201180a4444998220068820519f0091882267a004c148a00030c301091410316260ae0a0248582180848a081893505f42089808496260b684512820624d4140228804848cf800ac4c0f1e082d4a090020a000418010500020a),
  (0x68a33254368c98ac2828283808080808080ff, 0x30504),
  (0x68a33254370d18a62828283808080808080ff, 0x30504),
  (0x68a33254370d19252828283808080808080ff, 0x30504),
  (0x68a33254568c98aa2828283808080808080ff, 0x161410),
  (0x68a33254570c98a62828283808080808080ff, 0x40c406142010310041300c2440580c495010020a00041400106),
  (0x68a33254570d19232828283808080808080ff, 0x85a2282909000618e892186064332882801912a42005230000c3001648204840814442d10c0d0194c050784c06ac200072180c83003406100260028a5d488000289081211001450f441008a14ad100090918f041d5a0024282254820008280020a0008280020c90a02),
  (0x68a33254668c98a92828283808080808080ff, 0x7084980c0c8801301008c0804620028968a0be1411182063628241541000414382020004180041400828),
  (0x68a33254670c98a52828283808080808080ff, 0xf0049900260201181088c400512d1417d08227040868d049c10131f00200828001050010500020c03a02),
  (0x68a33254670d18a32828283808080808080ff, 0x1442660030c20149100260201181008c400512c5417d08223040c035043528240d440008280020a1c10100020c0020a),
  (0x68a33254968c98a62828283808080808080ff, 0x18e02306c0263a087246076140428109000c300c2440d8080020a0004180041400828),
  (0x68a5262c370d192c2828283808080808080ff, 0x30302),
  (0x68a52634370d18ac2828283808080808080ff, 0x2002904011840092f82409414080d440303040020a0004180041400828)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25575000 in
private theorem ok6 : ∀ p ∈ b6.map Prod.fst, Impossible p :=
  of_valid b6 (by decide +kernel)

private def b7 : List (Nat × Nat) := [
  (0x68a52634570c98ac2828283808080808080ff, 0x2070450212180c2100248801242008c181840010500020c0020a),
  (0x68a52634570d18aa2828283808080808080ff, 0x1b480929581a82031003444009210046385417c2a02303080020a0004180041400828),
  (0x68a52634570d19292828283808080808080ff, 0x2070451212180c2100248801242008c181840008280020c00414),
  (0x68a52a2c370d18ac2828283808080808080ff, 0x30302),
  (0x68a52a34570d18a92828283808080808080ff, 0xd202682c10b90809b4809f80c081a80941018801a2505826d280622425c80a0079200a31340d0452c4490103154c40e82825c84049022650504848c9ac04240845132019002c9941412e420256504622131f0501c7820b01091a4246801a2520264003400d044048480582127a08790808c0424e4210181030c0e084049018182040a084011806a080351072104060604303080020a0004180041400828),
  (0x68a52a4c568c98ac2828283808080808080ff, 0x1bb001dd001cec00e654078e8210640601848a744060c8248dd00800c30c0a080aa20e22020020a00041400106),
  (0x68a52a4c570d18a62828283808080808080ff, 0x1a0880c48402062008260160300d48097a00c78208020a00041400106),
  (0x68a52a4c570d19252828283808080808080ff, 0x5a08),
  (0x68a52a4c670d18a52828283808080808080ff, 0x5a08),
  (0x68a5322c370c98ac2828283808080808080ff, 0x30302),
  (0x68a5322c370d18aa2828283808080808080ff, 0x30302),
  (0x68a5322c370d19292828283808080808080ff, 0x30302),
  (0x68a53234370d18a92828283808080808080ff, 0x201491810310014892433764040c0a20168244009830206100a4840119f0481035040c0c080d440303040020a0004180041400828),
  (0x68a53234570c98a92828283808080808080ff, 0xa09090c0c12a2025ec400c620229013100344e404d400d110026000a246040c280490c0c10205042008c058210c0c080c24430308004140008280020c00414),
  (0x68a5324c368c98ac2828283808080808080ff, 0x611092c24201028c4b090180848a0c181028c4b090000c31001480aa20080c208024be090230502004140008280082800106),
  (0x68a5324c370d18a62828283808080808080ff, 0x16861193141a2f40664607ae02147c10ebc0040d441ec081182827270000b01810182100497c12040d405cd400182810008280020c00414),
  (0x68a5324c370d19252828283808080808080ff, 0x5a08),
  (0x68a5324c568c98aa2828283808080808080ff, 0x10049281488144840c04c0309101851244064800a410059200292800b1a60220602602a808110900206200a287850471e08270280055101c0808e041000828001056150100020c00414),
  (0x68a5324c570c98a62828283808080808080ff, 0x229801348088c6200290100e08f821f4208e3c104e0500702100018601848b9a80270202004140008280020c00414),
  (0x68a5324c570d19232828283808080808080ff, 0x782c0a816810d14007248484d023a08fa110b0f0430602c30223019060607106064240d13400a254c030684c28320c100148702108006800c4899d042068482004c0802490014808070008a1530140401240c830030260201c10014800a220340663c107d08238f401381406ad000e04100082800105001050e040400106),
  (0x68a5324c668c98a92828283808080808080ff, 0xc24246028228206080248401241008cf82408010500020c0020a),
  (0x68a5324c670c98a52828283808080808080ff, 0xc05046021228206080248401241008cf82408008280020c00414),
  (0x68a5324c670d18a32828283808080808080ff, 0x146606d4a09301091410335680006a08f42088008280082800106),
  (0x68a53254370d18a52828283808080808080ff, 0x30504),
  (0x68a53254568c98a92828283808080808080ff, 0x12130144840484c0103102a80ab14138e8210640601848b1d04358a080641246c808006180aa20d22020004180041400828),
  (0x68a53254570c98a52828283808080808080ff, 0x1ac400),
  (0x68a53254570d18a32828283808080808080ff, 0x205101028240052040a22001a0800a40092600c48820511000d04005200451002cb033123008a100818966206a0424480d2201690409204009800289181060a043008070c782081a8835082006a08004140008280020c00414),
  (0x68a53254968c98a52828283808080808080ff, 0x9a08),
  (0x68a5462c370d162a2828283808080808080ff, 0x30302),
  (0x68a54634370d16292828283808080808080ff, 0xd3006d240481d0100e810504063404080041403212000830c0c11a020800414),
  (0x68a54634570c562a2828283808080808080ff, 0x1c2c0141110c0122780c00c0c200041400828),
  (0x68a54634570c96292828283808080808080ff, 0x1c2c01e1100f0180),
  (0x68a54634570d15292828283808080808080ff, 0x3c2201e1200f0180),
  (0x68a5464c370d16262828283808080808080ff, 0xf0180680503404832281a30502680810020a2d00240f808680820008280020c00414),
  (0x68a5464c568c962a2828283808080808080ff, 0xb80c1a1741501118c01220018648d8440a849854200413153410c068300ec0866610a152123c093490330782402a060028a1dc081ee400d240cc06098040641906402a0c0c00640aa18878288c0848604241018c001863004890111820092a221982a060401248088c4cc06f110881f011214124c84682a0c0401248088c60091000c32644040340ce6810a45234028880f06060091000c32644040340cc2a10032090b144010288981214c8302400a43288d3011920029020318d08841810948884800618c01220814420223080144c51250018652414e6441121052028320320939a0424417307c040045480061932208a0039580148068314d0610203200d060028880145005424142808a141000414c2a020004180041400828),
  (0x68a5464c570c96262828283808080808080ff, 0x43d1041f8000f840),
  (0x68a5464c570d15262828283808080808080ff, 0x53c1069c0a3ea40164690a424332301b68412600920320c000a2430212078247a90052b412e050201a0603c180068180807002424152820048a00f050c520863c1000b01800414004140008280020c50a02),
  (0x68a5464c668c562a2828283808080808080ff, 0x22051080248201180ca08004140008280020c00414),
  (0x68a5464c668c96292828283808080808080ff, 0x100288401241008c004140010500020c0020a),
  (0x68a5464c670c56262828283808080808080ff, 0x100288401241008c004140008280020c00414),
  (0x68a5464c670c96252828283808080808080ff, 0x100288401241008c004140010500020c0020a),
  (0x68a5464c670d14a62828283808080808080ff, 0xe6410e45414a1610e0502600914450300105095808001054880480020c00414),
  (0x68a5464c670d15252828283808080808080ff, 0x5a08),
  (0x68a5464c670d16232828283808080808080ff, 0x4023040125f108195a088008280020c00414),
  (0x68a54654370d16252828283808080808080ff, 0x30504),
  (0x68a54654568c562a2828283808080808080ff, 0x123410),
  (0x68a54654568c96292828283808080808080ff, 0x32420d506c7c106264201aa0d0190916288020510f88812c981c8504800a2420484200510320923e083590130602602a060020a4032420792282a060190c003218a0831010190020a40884893a089428234880850a02004140008280020c00414)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25320000 in
private theorem ok7 : ∀ p ∈ b7.map Prod.fst, Impossible p :=
  of_valid b7 (by decide +kernel)

private def b8 : List (Nat × Nat) := [
  (0x68a54654570c56262828283808080808080ff, 0x406201a24381412980a002058020310041302f41250a080020a0020a00020c0020a),
  (0x68a54654570c96252828283808080808080ff, 0x1ac400),
  (0x68a54654570d14a62828283808080808080ff, 0x66031e560269c0840c818024300041300309802052d42081428200b01850a020020a0004180041400828),
  (0x68a54654570d15252828283808080808080ff, 0x5a08),
  (0x68a54654570d16232828283808080808080ff, 0xb244044605e82604131cd021081440201c800a24c01224044610028be22022049095a08fc4207508200e820008a103a1001d01000414285010004180041400828),
  (0x68a54654668c56292828283808080808080ff, 0x32929920240424a021a040a8208046040230801440c860020310328801e4800fa000020a0020a00020c0020a),
  (0x68a54654670c56252828283808080808080ff, 0x35082003218008a6004908006180406207c203004892101805a020020a0020a00020c0020a),
  (0x68a54654670d14a52828283808080808080ff, 0x5a08),
  (0x68a54654968c56262828283808080808080ff, 0x1100d040052004130020980406218282040249e030030510004140008280082800106),
  (0x68a54654968c96252828283808080808080ff, 0xba08),
  (0x68a54654970d13252828283808080808080ff, 0x7a08),
  (0x68a54664368c562a2828283808080808080ff, 0x123410),
  (0x68a54664368c96292828283808080808080ff, 0x3f01029088c05418040a30a2627e08918e8a0a5051199243f8081404460028c8c15200030c6649095444c180980a830044240c1a210ca4a0321203c92da42401d04840a820814600288815090010521004c040a302051851313fc040a0223015060449338786080913202184cc92083a22c0430a229088088c15d04f32086820652208801909040a30064240244c0082900144a44120d0120a8889a41337609120051201921488240401301028c6a090000c33f0103e803102032009330a2686aaa094a0a2488300e2607f0481b880988923000a25220909104400c848a82441028c0018620933400a252209001909154c0d081880105220051340601a0204008286a0820010500020c0020a),
  (0x68a54664370c56262828283808080808080ff, 0x80c4541226805015050962a0b2205002031004131a030000828680820010500020c0020a),
  (0x68a54664370c96252828283808080808080ff, 0x621300188600484c80068621300188600484c074300201c3d0122cc9211004c0105932089a0c43002426012192001a1e80911004c5202481d0488088c1004c02a0c1816418c440c6210488220150608088c005110049205741230688c62406300c3180c0012420622263108290065220884044602a0c0100e0005129104835048040530800a40403848c822101c01028c280913324840061804064919046301800249001242005111404cb2091a005129100c5200ca44120800a49104402a8480061800a22ca282631012550208088c20051340601a8208d01020020a0004180041400828),
  (0x68a54664370d14a62828283808080808080ff, 0x66490816c2322a0a00512b700864503772803a5809a50092b6021a0204d01040020a0004180041400828),
  (0x68a54664370d15252828283808080808080ff, 0x5a08),
  (0x68a54664370d16232828283808080808080ff, 0xd00a0d8244900288901652208800289004510100e122018e6810fb4005d90432e0400741034041000828001060041403a021a02040020a),
  (0x68a54664564c562a2828283808080808080ff, 0x123410),
  (0x68a54664568c95292828283808080808080ff, 0x5040c9a030850b200059254460c207048088c600d010068840131f880101a821e680406a20c0122001865e4800a140586404004140008280020c00414),
  (0x68a54664570c55262828283808080808080ff, 0x1ab401),
  (0x68a54664570c94a62828283808080808080ff, 0x185c05a50210370100b08802052010290041321e88250a08285010008280082800106),
  (0x68a54664570c95252828283808080808080ff, 0x18e400),
  (0x68a54664570c96232828283808080808080ff, 0x631042448314d0430360603b01000a24005120560652014a44830040640403854424e5406191489076100014ca001a18148d0761054430c1d0c060a3091048400340024980360c00186202233e2102022520203204063000618c512028111040a2101118400a2600913144080909801142c7a00f341029e0830f441e6a00942820a1404c51040020a000418010500020a),
  (0x68a54664570d15232828283808080808080ff, 0x3504),
  (0x68a54664664c56292828283808080808080ff, 0x202920804604023080145324049190800c84800618cc120004140008280020c00414),
  (0x68a54664668c55292828283808080808080ff, 0x440a2182447c1204f1413f8081dd200032820010500020a),
  (0x68a54664670c54a62828283808080808080ff, 0x10188040a40104c0020a0004180041400828),
  (0x68a54664670c55252828283808080808080ff, 0x11028980304400a208046016821802449080c004140008280b40400106),
  (0x68a54664670c56232828283808080808080ff, 0x8014440a8220051040230014449080c628810020a00041400106),
  (0x68a54664670c94a52828283808080808080ff, 0x100288d41260a032062120c1220608196a4111004c1002882011871a09004140008280020c00414),
  (0x68a54664670d14a32828283808080808080ff, 0x801443048820051655016441241008cfa04080d4106081803502004140008280020c00414),
  (0x68a54664968c55262828283808080808080ff, 0x184840980c00826022920020980406206510000418010500020a),
  (0x68a54664968c94a62828283808080808080ff, 0x20b1000c3001444040649440c034110040a402052008260361001b011120120020a0004180041400828),
  (0x68a54664968c95252828283808080808080ff, 0x9a08),
  (0x68a54664968c96232828283808080808080ff, 0x3e210268a30e6810cc82201506049233628c03006098a204c012240446544c0f0aa09cd021628c0000c318a204c01224044604024be012260a30080492022318a2043021274510bb2087e210260a30910280c0630604240030c6289000450802498302121024644030800a25100528886231448015090011440443003209001444302881004c1400c90a308c012262881202230014449248d600914c804840919115021910c7200cc19018c51024044600288800618800a4e6810a00293e0122a49856288128223001444800a4005914aa022200a4088609102854014a800e532088011290045130aa083021299108000c326492332012d8244fc0244604242048c002894c80606051020098400521400c880144c5104004140008280020c00414),
  (0x68a54664970c93252828283808080808080ff, 0xc4144040380201c004098c4124bc8087e40077082203308004140008280020c00414),
  (0x68a54664970d13232828283808080808080ff, 0x1580129310ccb0060180e12c050034065e08440144558012600c2164c0f1680b8f041dc208fe02079a042ec821d74006e50079e002008280010500cc100020c00414),
  (0x68a54664a68c54a62828283808080808080ff, 0x10188040a40104c0020a0020a00041400106),
  (0x68a54664a68c55252828283808080808080ff, 0x9a08),
  (0x68a54664a68c56232828283808080808080ff, 0x132410),
  (0x68a54664a68c94a52828283808080808080ff, 0x9a08),
  (0x68a54664a70c53252828283808080808080ff, 0x1ba401),
  (0x68a54664a70d12a32828283808080808080ff, 0x3302),
  (0x68a9262c370d192a2828283808080808080ff, 0x30302),
  (0x68a92634370c98ac2828283808080808080ff, 0x1851396020d230365d0083109001444a080cc78209c1c00e0a08303040020a0004180041400828),
  (0x68a92634370d18aa2828283808080808080ff, 0xe9041c85033e090351480da140e58287b41020c81818184202280203044009220149080232a282006a0838380141408010500020a035100004180082830304)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 26175000 in
private theorem ok8 : ∀ p ∈ b8.map Prod.fst, Impossible p :=
  of_valid b8 (by decide +kernel)

private def b9 : List (Nat × Nat) := [
  (0x68a92634370d19292828283808080808080ff, 0x9b0228320c009090c023250406002888040c92044c008291414114d04151410181810c0c128202400414004140004180041450502),
  (0x68a92634570c98aa2828283808080808080ff, 0xb0a08),
  (0x68a92a2c370c98ac2828283808080808080ff, 0x30302),
  (0x68a92a2c370d18aa2828283808080808080ff, 0x30302),
  (0x68a92a2c370d19292828283808080808080ff, 0x30302),
  (0x68a92a34370d18a92828283808080808080ff, 0x70504),
  (0x68a92a34570c98a92828283808080808080ff, 0xb0a08),
  (0x68a92a4c368c98ac2828283808080808080ff, 0x50504),
  (0x68a92a4c370d18a62828283808080808080ff, 0x50504),
  (0x68a92a4c370d19252828283808080808080ff, 0x50504),
  (0x68a92a4c568c98aa2828283808080808080ff, 0x98a08),
  (0x68a92a4c570c98a62828283808080808080ff, 0x90a08),
  (0x68a92a4c570d19232828283808080808080ff, 0x94a08),
  (0x68a92a4c668c98a92828283808080808080ff, 0x161410),
  (0x68a92a4c670c98a52828283808080808080ff, 0x3d08220c444c7820eac00f1f0029080c01d010010500020c0020a),
  (0x68a92a4c670d18a32828283808080808080ff, 0x11ac1941030c03041008c0804608024ac282060510035040008280020c00414),
  (0x68a9322c370c98aa2828283808080808080ff, 0x30302),
  (0x68a93234370c98a92828283808080808080ff, 0x18f04106a8203c50181431c8090a4a28831110024a4040643020603109001444a080c5058420228020304802b250406002888188486040c201490802300c24806064005112921201e2040b01206a8263c1041e280c0a18e4048018490160240154405d010311100c248071440590902684818848040640051128203141610808a0080c120228101110e080ccb0118c0c22e880b11502b00267c0a04c0818402921004602c10860604303040020a0004180041400828),
  (0x68a9324c368c98aa2828283808080808080ff, 0x185080c2440c04c06026018488006180c82405121028908190480144404424005110040c40aa20182810020a00041400106),
  (0x68a9324c370c98a62828283808080808080ff, 0x2062b4228e5501682819200520082663c10460a0800414000830020a00041430502),
  (0x68a9324c370d19232828283808080808080ff, 0xb50414989cc420880918602120018671022398101694110da828e4c0ff01025050c30189000c30062480c830b4a0880c490896320030c0641820228398100c0888080c2016c0860b01c4088b8a40302220062480030c3010910123040124cc82098a807320000082800106664040c14080041400828),
  (0x68a9324c670c98a32828283808080808080ff, 0x144840b0460282301091410304012420092080460010500020c0020a),
  (0x68a93254368c98a92828283808080808080ff, 0x30504),
  (0x68a93254370c98a52828283808080808080ff, 0x30504),
  (0x68a93254370d18a32828283808080808080ff, 0x31504),
  (0x68a93254570c98a32828283808080808080ff, 0xd0a08),
  (0x68a93254968c98a32828283808080808080ff, 0xb24206424012130040c40a8220103900a908110c00c04c05501032030080c80030c0103900c4881544030510038a04c504001050071020010501c4100020c00414),
  (0x68a9462c370c962a2828283808080808080ff, 0x30302),
  (0x68a94634370c562a2828283808080808080ff, 0x10028840118f0280181820004180041400828),
  (0x68a94634370c96292828283808080808080ff, 0x553035350480082be8102f0280),
  (0x68a94634370d15292828283808080808080ff, 0x20051080230010500020a000833c0a018144030304),
  (0x68a94634570c95292828283808080808080ff, 0xb0a08),
  (0x68a9464c368c962a2828283808080808080ff, 0x18648c8b24a0030cc50441364841f04131480300190c1a20a02443078078141b02809a05086003202a1220222399043f0281d82509404882051805424a68308170929a0c20145000a227c1207e05020f840182c04c52018104480888200511c4c0c090c82b24902a12005110080c92b051555049124cf2881b8a80800186182849814040c8243001900d06262a00c0a0818a824c504191440008280020a00041860a040020a),
  (0x68a9464c370c96262828283808080808080ff, 0x63c1061e8838f400),
  (0x68a9464c370d15262828283808080808080ff, 0x90c0ec820050325b81049c0c72e051008266168272281a50122a7030816920090c00104c6041101603264a003050460510312820010500340c182810008280082800106),
  (0x68a9464c570c95262828283808080808080ff, 0x90a08),
  (0x68a9464c668c95292828283808080808080ff, 0x123410),
  (0x68a9464c670c55262828283808080808080ff, 0x1004904023020118400a20020a0004180041400828),
  (0x68a9464c670c94a62828283808080808080ff, 0x10290041321e8831140c910090010500020c0020a),
  (0x68a9464c670c95252828283808080808080ff, 0x4023080145f108166c108020a00020c0020a),
  (0x68a9464c670c96232828283808080808080ff, 0x100288401241008c0020a0004180041400828),
  (0x68a9464c670d15232828283808080808080ff, 0x3504),
  (0x68a94654368c562a2828283808080808080ff, 0x31504),
  (0x68a94654368c96292828283808080808080ff, 0x30504),
  (0x68a94654370c56262828283808080808080ff, 0x30504),
  (0x68a94654370c96252828283808080808080ff, 0x30504),
  (0x68a94654370d14a62828283808080808080ff, 0x30504)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25770000 in
private theorem ok9 : ∀ p ∈ b9.map Prod.fst, Impossible p :=
  of_valid b9 (by decide +kernel)

private def b10 : List (Nat × Nat) := [
  (0x68a94654370d15252828283808080808080ff, 0x32504),
  (0x68a94654370d16232828283808080808080ff, 0x31504),
  (0x68a94654568c95292828283808080808080ff, 0x98a08),
  (0x68a94654570c55262828283808080808080ff, 0x90a08),
  (0x68a94654570c94a62828283808080808080ff, 0x12f401),
  (0x68a94654570c95252828283808080808080ff, 0x91a08),
  (0x68a94654570c96232828283808080808080ff, 0x12f401),
  (0x68a94654570d15232828283808080808080ff, 0x3504),
  (0x68a94654668c55292828283808080808080ff, 0x123410),
  (0x68a94654670c54a62828283808080808080ff, 0x8148020994e040001050010500020cd0a08),
  (0x68a94654670c55252828283808080808080ff, 0x12a410),
  (0x68a94654670c56232828283808080808080ff, 0x80144c028248406202a20801441008c004140008280020cc0a20),
  (0x68a94654670c94a52828283808080808080ff, 0x87a20831180024914f041b720030282181440cd821),
  (0x68a94654670d14a32828283808080808080ff, 0x1ea011010293020888014440a82204510402312101803504024243028829e082d4a090020a0020a00041400106),
  (0x68a94654968c94a62828283808080808080ff, 0x132410),
  (0x68a94654968c95252828283808080808080ff, 0x9a08),
  (0x68a94654968c96232828283808080808080ff, 0x45100228402058008a2142848190481b24928019008960044a527405880290101900061830510605103028226682030504004140008280020c00414),
  (0x68a94654970c93252828283808080808080ff, 0x9240311821e8838f041d7200b3608401050c0a20),
  (0x68a94654970d13232828283808080808080ff, 0x9e0c386219035840121829a0c208070008a107094c0d018048482c921cad016200a40204c182887e0047f200331410605040c14118944000828019820010500041400106),
  (0x68a94664368c95292828283808080808080ff, 0xc50806a04d03024b0a2d340c4066916921103218250530080c8e8a10001862a2060862c722418a683081019011090024448f820840e10401300030ccb022942c0b99043f028149066c0034040130101842005100d40804888c0a0204424004149814411341001a8844d401d141003504004140008280082800106),
  (0x68a94664370c55262828283808080808080ff, 0x9140048880104c020316c52058140400512080c220222080144400a21004c0290c0080c41018480068040612001a004a4240444100288080c40104c0028900d03256820c0a200020a000418010500020a),
  (0x68a94664370c94a62828283808080808080ff, 0x14048b624134e06002032008148040a40104c0ba82c5d40581440e0a08004140008280020c00414),
  (0x68a94664370c95252828283808080808080ff, 0x154c0f981421028c20051734087e2102c0a20f890094048800618e9a00072020004180041400828),
  (0x68a94664370c96232828283808080808080ff, 0x202989006421a134100e12a030054184880619d04322088a40197c0a06001a151303c2246f70084a02449448d0028921033002284c0a02080c220222080144c0a202a8811544115501000828001056a80400020c00414),
  (0x68a94664370d15232828283808080808080ff, 0x3504),
  (0x68a94664570c95232828283808080808080ff, 0x3504),
  (0x68a94664670c55232828283808080808080ff, 0x3504),
  (0x68a94664670c94a32828283808080808080ff, 0x53d0069e0800f440),
  (0x68a94664968c95232828283808080808080ff, 0x3504),
  (0x68a94664970c93232828283808080808080ff, 0xf00881810c56004ab00452208c019810c084bf0401f808020051302881e050003304004140008280020c00414),
  (0x68a94664a68c94a32828283808080808080ff, 0xd44260c82430509004930608303040c280996a0220209081048420051000c30080c81058444064202a210899a400a20602615c409914040205225981c5d10406a800884887a2095d4029e082c8a0889a0845d40181440004140008300d4080041400828),
  (0x68a94664a70c53232828283808080808080ff, 0x80c40324802891004508080c40204c01982000418010500020a),
  (0x68a94664a70c92a32828283808080808080ff, 0x3302),
  (0x68a94a2c370c562a2828283808080808080ff, 0x30302),
  (0x68a94a2c370c96292828283808080808080ff, 0x30302),
  (0x68a94a2c370d15292828283808080808080ff, 0x30302),
  (0x68a94a34370c56292828283808080808080ff, 0x60218500a226c82c45300d1a0be80905350483c121990620a818800680101881509070904704020802304011810182280510c0432440990109203d0440424b801672b0490601900c861a01663030826492fa02405c09ac48330540c400340014440a8480681138201040118220cc080c1034109c110030302704103820200105003212001050004180082830304),
  (0x68a94a34570c55292828283808080808080ff, 0xb0a08),
  (0x68a94a4c368c96292828283808080808080ff, 0xcc820),
  (0x68a94a4c370c56262828283808080808080ff, 0x2031010189810480104cc7820bb20859b043af001182820004180041400828),
  (0x68a94a4c370c96252828283808080808080ff, 0x2a14189048080702a382c54314606241018474058c8c84354423f0281062307a00c698881aa4110403801019362406a0232d40190201c0080c80244cd580103111354822ccc21ea202eac00a540640c4440761000913362407e8031a62202808cb5482208070604120028895406608070020b200288802490c0922aa282800c3156407ab003062225311000489801242c7c008c14131e0820041418281000418010500020a),
  (0x68a94a4c370d14a62828283808080808080ff, 0x53411718030cc823e8a02f35002a288bcd041010290081480209932410e6c00c880480082800106004140c140800414c5808),
  (0x68a94a4c370d15252828283808080808080ff, 0x5a08),
  (0x68a94a4c370d16232828283808080808080ff, 0x88622c2c0f54823f1081988415c5200203090f441e6011c0826004898aa812800684c5203e09028088810049345417548232b44104039302090022892b411b5a00e3810060a0971501c740000105062a040e80800083000828010500e840),
  (0x68a94a4c568c95292828283808080808080ff, 0x98a08),
  (0x68a94a4c570c55262828283808080808080ff, 0x90a08),
  (0x68a94a4c570c94a62828283808080808080ff, 0x90a08)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok10 : ∀ p ∈ b10.map Prod.fst, Impossible p :=
  of_valid b10 (by decide +kernel)

private def b11 : List (Nat × Nat) := [
  (0x68a94a4c570c95252828283808080808080ff, 0x91a08),
  (0x68a94a4c570c96232828283808080808080ff, 0x90a08),
  (0x68a94a4c570d15232828283808080808080ff, 0x16b401),
  (0x68a94a4c670c54a62828283808080808080ff, 0xf60109814899b043ed001a8a82c450324402400414000833460200041400828),
  (0x68a94a4c670c55252828283808080808080ff, 0x19814788818f20418168202011820092684403420212101805a020020a0020a00041400106),
  (0x68a94a4c670c56232828283808080808080ff, 0x540c5b4200201181008c100493422035c0212b411d78008010500020c0020a),
  (0x68a94a4c670c94a52828283808080808080ff, 0x144aa980800a2200186732084014440030c200d11002904012420092080465514164402400414000833420200041400828),
  (0x68a94a4c670d14a32828283808080808080ff, 0x2aa10a0c83020052040230209182009291a0834220006a0400828910090008280082800106),
  (0x68a94a54370c56252828283808080808080ff, 0x30504),
  (0x68a94a54370d14a52828283808080808080ff, 0x30504),
  (0x68a94a54570c54a62828283808080808080ff, 0x90a08),
  (0x68a94a54570c55252828283808080808080ff, 0x91a08),
  (0x68a94a54570c56232828283808080808080ff, 0x90a08),
  (0x68a94a54570c94a52828283808080808080ff, 0x91a08),
  (0x68a94a54570d14a32828283808080808080ff, 0x94a08),
  (0x68a94a54670c54a52828283808080808080ff, 0xe44436212881240080c5000d207c2040824820119e4083f2011da1011d80474d841019090169001e08568404912091c3010e0b0a1008c1024800c848060b1cd801072115a1010e0b0a20490386024890480b48002052002890c10300b410d0880484060168080105168410684040008280020c00414),
  (0x68a94a54970c53252828283808080808080ff, 0x82c40204c60412589417b8042ce821ef000e3c107e0303f8081b528080cc200f601ce80102d010004180041400828),
  (0x68a94a54970d12a32828283808080808080ff, 0x179401),
  (0x68a94a64370c54a62828283808080808080ff, 0x10188040a40104c0020a0004180041400828),
  (0x68a94a64370c55252828283808080808080ff, 0x1a850a00f300b8a28300c8558331704368142003cc0a014405a209120c0290c002490024440038c003cc00249004062012220201c181048a081800921009111990c3d40c104038001c6163412540a20018630209141030c08a04044400144820308e8c2190319aa603581048842a2a52022a6823981424c4a3d440455120e4483000712082490c18601486005a20800680045300b440c0824ea041c3e107a8182a08181830c400342049200071202031009110081c40124858d04a0228000618541822a051080263285074a404001862a6825634129521300d2443c145d30120c0321004c6a02409581b17103e8064950513620270f05174c04ad480cc1818005120018665480e948080c0325040c04060b285074a40454d0428286350120808a0001860406090111095303604065a90400b4100082802d010008280020c00414),
  (0x68a94a64370c56232828283808080808080ff, 0xb520883014a9e0820e812604066a8040aa2080041400083154409550100020a),
  (0x68a94a64370c94a52828283808080808080ff, 0x8106148c1224019068c30a42185a3040401300114cea050c3c1242a19912112878249002902e09a200988d8219534140b2190f0439560880144804a8400512b4608408308140640c444080c15a30462e086501223060c001448022980590c080c130228141110540a2280912543114143060c182a0512543154143060c184045020222000a241018474510ea0301534100030c06222001c6181640c48a0002890045302030420098024265310422e28220098008a6003cc0a9a0a101820079800453020304808a040444103cc54111000718003890406108818800718002890045302030420098024260310c2988414c440005112c08ccc1818c080c2809144904b51010b023360406150489c1840041621830900951000a6532418020b148c120188c132418838268ccc0a660193a4118b82280288a4641117105d8841b828492a11bb10892809141b03762106a0a12600466143171a0c2a08301170681648b62106a0a12620465204c81ca090c0e00b862c494422e20723088003896d4204881881704d892884e90460e09b8d061504180c1832748223260d70418300230912660584c878248802600061860c0c50418312030a02441704d0368645c10c00a24171458b82285e416a890b704918b822da304604185170838a851f502151b0c2950c45050c120cce101c132418198268c1430a014460c0c54d10800c301c8894c4400038c080263e014260c0c2809105c1362e087020c28b822c5c20fa81428d861ca860e54215414302009802c26016430a9a0a0051202ca200288899a0b080b08b8229534160e09b080b00622201613040131f009146c30839412101611704558d04940289c1018802a210149000c30203041018499841802889411113249009262634187d0061124841024630228298820cd821a621005d4165483317103001864cc8095301aa0a180660613121040931080e0f8140800c322e2072a419024266381842ea0b8d061f4208302032d4822a9a08a6018732086980c00c444a6210531010140640406401909000c300144468c18c6860b00231c1432c080c00519000c3141430c48a04044411031298821f10810028904061100564a9a08f404828286181018440e002c8600288800618808a0080c1080260080c8032120092100492362413b1209c8826e341851b0c233608681067a00c460c1948430b5208ac68240642450122001860201c0080c9850c5b4019a8303181049d4083b4608531043e21020c44400289614384198c0950c42805145c20c14064c4824ea042a8206066607a80c066051aa6824006182009887a20d3104018888005128006801651040130005120018603114006424a9a09e6050750215414300c4442005200144866607a80c066051aa682418888005128006801651101140032120018628222141110101820b98181213001444541248405848c12254922a98486045043c144064240114c1004c059c0c20925f0481978208c1a08401300114c01909400340064240114c1004c4003402030810182002895311000249002052004140008280020c00414),
  (0x68a94a64370d14a32828283808080808080ff, 0x2d88260618490b024206444c3034c111b209102966a48c4e26880840c8504482820622688050124d602001218354823ae010535047a104541424a0a18d602008ac4d801181028cf80429404902030880a88604502822208014800a22535043020936041b22290f80428c0c4b5808000a222889263418581048a0818024300280c80622401144485816189241406408070d9108ad280d21605ac010a6830eb8009d90060a032604120cac0c66607ac0400051100d502268800484887a2080814806a0913500f6400bb208406a04ac808004140008280020c00414),
  (0x68a94a64570c55232828283808080808080ff, 0x3504),
  (0x68a94a64570c94a32828283808080808080ff, 0xb0a08),
  (0x68a94a64670c54a32828283808080808080ff, 0x95224ea01229a04b4d03002891425134080c55150571049b802cb50031a80908104928206140160400a486826b320c406a200114404038441130040a4f009002d816a20235003008070d9048838182208980e042a8a82ea0242441241008cd5208a8a0cc801481008c68042342011a1040035040020a0c1031a1010035020041400041800414d0880),
  (0x68a94a64970c53232828283808080808080ff, 0x688a248014830290dc108b02090084c4032480e911c3c9059d4036a405fc040d3c107b8042ce821ada00faa0000105030212019820010500041400106),
  (0x68a94a64970c92a32828283808080808080ff, 0x3302),
  (0x68a94a64a70c52a32828283808080808080ff, 0x3302),
  (0x68a94a8c370b14a62828283808080808080ff, 0xc4840621201029015030040a40104c87a208010500020c0020a),
  (0x68a94a8c370b15252828283808080808080ff, 0x2c0a0941044a029260406300231e0500c08885041130023101110200a250510529040e02080041438081000418010500020a),
  (0x68a94a8c570a94a62828283808080808080ff, 0x90a08),
  (0x68a94a8c570b15232828283808080808080ff, 0x3504),
  (0x68a94a8c670a94a52828283808080808080ff, 0x4023040144e9821f884080c849e140000414a62080020a00020c0020a),
  (0x68a94a8c670b14a32828283808080808080ff, 0x40e204014460182200522828800061860122684040020a00041400106),
  (0x68a94a8c970a93252828283808080808080ff, 0xa08225014104024980118c08882144628280980118200a201981282880c024403308004140010500020c0020a),
  (0x68a94a8c970b13232828283808080808080ff, 0x50f017090319c0120760428280800a240114201026630143388231d411fc800c3d1040c81979400505040010500020c0020a),
  (0x68a94a8ca70a53252828283808080808080ff, 0xa42403144019a0010148080a40204c019840008280020c00414),
  (0x68a94a8ca70b12a32828283808080808080ff, 0x3302),
  (0x68a94a8cc70a53232828283808080808080ff, 0xac0c968212828200409804052ed40043d10541405da40002a810010500041400106),
  (0x68a94a8cc70a92a32828283808080808080ff, 0x3302),
  (0x68b11a2c370c98ac2828283808080808080ff, 0x30302),
  (0x68b11a2c370d18aa2828283808080808080ff, 0x30302),
  (0x68b11a2c370d19292828283808080808080ff, 0x30302),
  (0x68b1262c370d19262828283808080808080ff, 0x30302),
  (0x68b12634370d18a62828283808080808080ff, 0x2a45072140ce9050181463e41023150c080c108023080125f0481383800020a00d441ca0100020a1414080041400106),
  (0x68b12634370d19252828283808080808080ff, 0x5a08)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem ok11 : ∀ p ∈ b11.map Prod.fst, Impossible p :=
  of_valid b11 (by decide +kernel)

private def b12 : List (Nat × Nat) := [
  (0x68b12634570c98a62828283808080808080ff, 0x14084b188212520d1890600288b100600612402c0601848b9402000414001050004186061000828),
  (0x68b12634570d19232828283808080808080ff, 0x2070450212180c2100248801242008c0020a000418606100020a),
  (0x68b12a2c370d18a62828283808080808080ff, 0x30302),
  (0x68b12a2c370d19252828283808080808080ff, 0x31302),
  (0x68b12a34370d18a52828283808080808080ff, 0x70504),
  (0x68b12a34570c98a52828283808080808080ff, 0x1c8410),
  (0x68b12a34570d18a32828283808080808080ff, 0x1c8410),
  (0x68b1322c370c98a62828283808080808080ff, 0x30302),
  (0x68b1322c370d19232828283808080808080ff, 0x31302),
  (0x68b13234370c98a52828283808080808080ff, 0x400340080c8800b005019001c60041c40124834d04801c631012124c0dc50090330311d14224d0ddb040981061c181000512cb050058288805243050c080c1181030064640c42434c068290c8801306040c20149080233e090203a08c62080020a00041403a02000830c0c100082830302),
  (0x68b13234370d18a32828283808080808080ff, 0x92c3388030c50505c58000624470700c9051d00160ca493920a3a6024004510040c46041801891140c4be8102cc808e6040100a48606106040c080c1302240d90180a0322004c18103080525c8090100463320800d411f04811818101a88060608008280010500041b9802000414),
  (0x68b13234570c98a32828283808080808080ff, 0xc0610a04303120c180c2181210188486040c280490c4833901205021840058040a09001600c424302061402486060810282c40480802300e24030308004140008280020c00414),
  (0x68b1462c370c96262828283808080808080ff, 0x30302),
  (0x68b1462c370d15262828283808080808080ff, 0x30302),
  (0x68b14634370c56262828283808080808080ff, 0x8014454122181440c0e00801442008c181820004180041400828),
  (0x68b14634370c96252828283808080808080ff, 0x1002886051050122200510802306070075301fa0408020a00020c0020a),
  (0x68b14634370d14a62828283808080808080ff, 0x8014430288280910c0e00801442008c004140c0c100020c0020a),
  (0x68b14634370d15252828283808080808080ff, 0x5a08),
  (0x68b14634370d16232828283808080808080ff, 0x801445012218144040e08801442008c004140008280020c30304),
  (0x68b14634570c55262828283808080808080ff, 0x18a410),
  (0x68b14634570c94a62828283808080808080ff, 0x82c40205200826001050606100082802c060008280020c50a02),
  (0x68b14634570c95252828283808080808080ff, 0x18a410),
  (0x68b14634570c96232828283808080808080ff, 0x401a2c40480802301aa080a8480142c00451000a240114287a209c2c006061050a02004140008280020c00414),
  (0x68b14634570d15232828283808080808080ff, 0x3504),
  (0x68b1464c670c93252828283808080808080ff, 0x200d10802482011800414000830008280105003308),
  (0x68b1464c670d13232828283808080808080ff, 0x20051080a4820118033040020a0004180041400828),
  (0x68b14654370d13252828283808080808080ff, 0x30504),
  (0x68b14654570c93252828283808080808080ff, 0x1a8410),
  (0x68b14654570d13232828283808080808080ff, 0x1a8410),
  (0x68b14654670d12a32828283808080808080ff, 0x3302),
  (0x68b14664370c93252828283808080808080ff, 0x311822c81b16505d440801a030082c55510399824b828800d01800a2204c2902216141030068241990c840a3020308401a21004c0201c00641988050009210081300082800106280910008280661000828),
  (0x68b14664370d13232828283808080808080ff, 0x90725060c6b01005562248b13d6040102a08203086ea010358400c430022850f04588a220121804d4920486001026142c09d904113505004146a20400d019ac010001050004180660800414),
  (0x68b14664570c93232828283808080808080ff, 0x351021d40835040c0c08602050420098c620801a030801440082800105000419e110050a02),
  (0x68b14664670c92a32828283808080808080ff, 0x3302),
  (0x68b14a2c370c96252828283808080808080ff, 0x31302),
  (0x68b14a2c370d14a62828283808080808080ff, 0x30302),
  (0x68b14a2c370d15252828283808080808080ff, 0x31302),
  (0x68b14a2c370d16232828283808080808080ff, 0x31302),
  (0x68b14a34370d14a52828283808080808080ff, 0x5a08),
  (0x68b14a34570c94a52828283808080808080ff, 0x1cc400),
  (0x68b14a34570d14a32828283808080808080ff, 0x2c2a0b750097a40498203080344cc8233040603a80b908096d00508141628242ca80b02092100467d0207ea003f4801181810c0c2006a08008280020a0004180041403502),
  (0x68b14a4c370d13252828283808080808080ff, 0x7a08),
  (0x68b14a4c570d13232828283808080808080ff, 0x8144080a488014800a2229486012180022840807016129f21012ae00b2005270282004d080409988050a7820fa104460424033040020a0020a00041400106),
  (0x68b14a4c670d12a32828283808080808080ff, 0x3302),
  (0x68b14a54570d12a32828283808080808080ff, 0x3302),
  (0x68b14a64370d12a32828283808080808080ff, 0x3302),
  (0x68b1522c370d15232828283808080808080ff, 0x31302),
  (0x68b15234370d14a32828283808080808080ff, 0xcc820)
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

private def checkCase (kA : Nat) (pA : List Nat) : Bool :=
  let kD := kA - 1
  let kY := 5 - kA
  let kZ := 5 - kA
  (chooseList poolD kD).all fun pD =>
    let a0 := countBit pA 0 + countBit pD 0
    let a1 := countBit pA 1 + countBit pD 1
    let a2 := countBit pA 2 + countBit pD 2
    let a3 := countBit pA 3 + countBit pD 3
    let a4 := countBit pA 4 + countBit pD 4
    if !(a0 ≤ 3 && a1 ≤ 3 && a2 ≤ 3 && a3 ≤ 4 && a4 ≤ 4) then true
    else
      let r0 := 3 - a0
      let r1 := 3 - a1
      let r2 := 3 - a2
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

private def checkK (kA : Nat) : Bool :=
  (chooseList poolA kA).all (checkCase kA)

-- Aに含まれる唯一の三つ組ごとに、列挙の網羅性を証明する。
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
private theorem checkCase97 : checkCase 1 [97] = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
private theorem checkCase98 : checkCase 1 [98] = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
private theorem checkCase100 : checkCase 1 [100] = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
private theorem checkCase104 : checkCase 1 [104] = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
private theorem checkCase112 : checkCase 1 [112] = true := by decide +kernel

private theorem checkK_1 : checkK 1 = true := by
  change ([[97], [98], [100], [104], [112]] : List (List Nat)).all (checkCase 1) = true
  simp only [List.all_cons, List.all_nil, checkCase97, checkCase98, checkCase100,
    checkCase104, checkCase112] <;> rfl

set_option maxRecDepth 65536 in
private theorem checkK_sound {kA : Nat} (hok : checkK kA = true)
    {pA pD pY pZ : List Nat}
    (hA : pA.Sublist poolA) (hlA : pA.length = kA)
    (hD : pD.Sublist poolD) (hlD : pD.length = kA - 1)
    (hY : pY.Sublist poolY) (hlY : pY.length = 5 - kA)
    (hZ : pZ.Sublist poolZ) (hlZ : pZ.length = 5 - kA)
    (hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 3)
    (hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 3)
    (hd2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = 3)
    (hd3 : countBit pA 3 + countBit pD 3 + countBit pY 3 + countBit pZ 3 = 4)
    (hd4 : countBit pA 4 + countBit pD 4 + countBit pY 4 + countBit pZ 4 = 4) :
    Impossible (canonPack (pA ++ pD ++ pY ++ pZ)).2 := by
  unfold checkK at hok
  have h1 := List.all_eq_true.mp hok pA (mem_chooseList hA hlA)
  unfold checkCase at h1
  dsimp only at h1
  have h2 := List.all_eq_true.mp h1 pD (mem_chooseList hD hlD)
  have hle1 : (countBit pA 0 + countBit pD 0 ≤ 3 &&
               countBit pA 1 + countBit pD 1 ≤ 3 &&
               countBit pA 2 + countBit pD 2 ≤ 3 &&
               countBit pA 3 + countBit pD 3 ≤ 4 &&
               countBit pA 4 + countBit pD 4 ≤ 4) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle1, Bool.not_true, Bool.false_eq_true, ite_false] at h2
  have h3 := List.all_eq_true.mp h2 pY (mem_chooseList hY hlY)
  have hle2 : (countBit pY 0 ≤ 3 - (countBit pA 0 + countBit pD 0) &&
               countBit pY 1 ≤ 3 - (countBit pA 1 + countBit pD 1) &&
               countBit pY 2 ≤ 3 - (countBit pA 2 + countBit pD 2) &&
               countBit pY 3 ≤ 4 - (countBit pA 3 + countBit pD 3) &&
               countBit pY 4 ≤ 4 - (countBit pA 4 + countBit pD 4)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hle2, Bool.not_true, Bool.false_eq_true, ite_false] at h3
  have hz_mem : pZ ∈ genSubsets poolZ (5 - kA)
      (3 - (countBit pA 0 + countBit pD 0) - countBit pY 0)
      (3 - (countBit pA 1 + countBit pD 1) - countBit pY 1)
      (3 - (countBit pA 2 + countBit pD 2) - countBit pY 2)
      (4 - (countBit pA 3 + countBit pD 3) - countBit pY 3)
      (4 - (countBit pA 4 + countBit pD 4) - countBit pY 4) :=
    mem_genSubsets hZ hlZ (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 := List.all_eq_true.mp h3 pZ hz_mem
  unfold checkTuple at h4
  exact SetTree.mem_all certTree_all h4

private lemma base12_in_target (k : Nat) (hk : k < 4) (T : Finset (Finset (Fin 7))) :
    ∀ m ∈ base12, ofMask m ∈
      (insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {1, 3}, {2, 4}} ∪ T)).image (fun r => r.map (symPerm k).toEmbedding) := by
  have hp_mem : ∀ x ∈ pMasks, ofMask x ∈ ({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))) := by decide +kernel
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
    (hdeg : ∀ a : Fin 7, (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => a ∈ p)).card +
      ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card = 5)
    (hsubP : ∀ t ∈ A ∪ D ∪ Y ∪ Z, (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1)
    (hex : ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        {{0, 1}, {0, 2}, {1, 3}, {2, 4}} ∪ (A ∪ D ∪ Y ∪ Z)), ∃ i, L i = r))
    (hkA : checkK A.card = true) : False := by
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
        (fun t => (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => p ⊆ t)).card ≤ 1) =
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
  have hPdeg0 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (0 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg1 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (1 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg2 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (2 : Fin 7) ∈ p)).card = 2 := by decide +kernel
  have hPdeg3 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (3 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hPdeg4 : (({{0, 1}, {0, 2}, {1, 3}, {2, 4}} : Finset (Finset (Fin 7))).filter (fun p => (4 : Fin 7) ∈ p)).card = 1 := by decide +kernel
  have hd0 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = 3 := by
    have h1 := hdeg 0; rw [hPdeg0] at h1
    have h2 : countBit pA 0 + countBit pD 0 + countBit pY 0 + countBit pZ 0 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (0 : Fin 7) ∈ t)).card := hdeg_split 0
    omega
  have hd1 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = 3 := by
    have h1 := hdeg 1; rw [hPdeg1] at h1
    have h2 : countBit pA 1 + countBit pD 1 + countBit pY 1 + countBit pZ 1 = ((A ∪ D ∪ Y ∪ Z).filter (fun t => (1 : Fin 7) ∈ t)).card := hdeg_split 1
    omega
  have hd2 : countBit pA 2 + countBit pD 2 + countBit pY 2 + countBit pZ 2 = 3 := by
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
  have himp := checkK_sound hkA (filterPool_sublist poolA A) hlA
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

private theorem solve_all : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex hA1
  exact solve_case hA hD hY hZ hAD hYcard hZcard hTcard hdeg hsubP hex (by rw [hA1]; exact checkK_1)

end R38Unit21Proof

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 :=
  R38Unit21Proof.solve_all
