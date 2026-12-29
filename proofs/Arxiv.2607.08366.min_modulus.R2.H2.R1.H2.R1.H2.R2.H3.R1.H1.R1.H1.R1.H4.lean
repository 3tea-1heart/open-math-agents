import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-
Pure-GMP witness-tree proof of
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H3.R1_H1.R1.H1.R1.H4
(|B| = 8, |E(B)| = 4 in ZMod 210).

Two-stage Aff(ZMod 210) canonicalization:
1. Scale first nonzero even to 2d (d in {1,3,5,7,15,21,35}) and map {0, 2d, b}
   to one of 60 canonical triples {0, k1, k2} via the 7x104 witness table.
2. Map {0, k1, k2, c} to one of 964 canonical 4-sets {0, m1, m2, m3} via
   8-bit packed affine witnesses and O(log 964) BST membership check.
3. Refute every 4-element odd extension via 64-entry word-chunked 15-bit
   collision witnesses in pure GMP arithmetic.
-/

open Finset

namespace H3R1H1R1H1R1H4

private abbrev V210 := ZMod 210

private def Coll2 (B : Finset V210) : Prop :=
  ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
    (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

private def sub210 (a b : Nat) : Nat := (a + 210 - b) % 210

private def nonUnit105 (d : Nat) : Bool :=
  (d % 3 == 0) || (d % 5 == 0) || (d % 7 == 0)

private def evalTernaryAux (anc : Nat) : List Nat → Nat → Nat → Nat → Bool → Bool
  | [], _, s1, s2, hasD => hasD && (s1 % 210 == s2 % 210)
  | x :: xs, t, s1, s2, hasD =>
    let d := sub210 x anc
    let dg := t % 3
    let t' := t / 3
    if dg == 1 then evalTernaryAux anc xs t' (s1 + d) s2 true
    else if dg == 2 then evalTernaryAux anc xs t' s1 (s2 + d) true
    else evalTernaryAux anc xs t' s1 s2 hasD

private def checkColl210List (L : List Nat) (w : Nat) : Bool :=
  let m := L.length
  if m == 0 then false
  else
    let ai := w % m
    let t := w / m
    match L[ai]? with
    | none => false
    | some anc => evalTernaryAux anc (L.eraseIdx ai) t 0 0 false

private def eval2 (anc a0 a1 t : Nat) : Bool :=
  let d0 := t % 3; let d1 := (t / 3) % 3
  let s1 := (if d0 == 1 then sub210 a0 anc else 0) + (if d1 == 1 then sub210 a1 anc else 0)
  let s2 := (if d0 == 2 then sub210 a0 anc else 0) + (if d1 == 2 then sub210 a1 anc else 0)
  ((d0 != 0) || (d1 != 0)) && (s1 % 210 == s2 % 210)

private def eval3 (anc a0 a1 a2 t : Nat) : Bool :=
  let d0 := t % 3; let t1 := t / 3
  let d1 := t1 % 3; let d2 := (t1 / 3) % 3
  let s1 := (if d0 == 1 then sub210 a0 anc else 0) + (if d1 == 1 then sub210 a1 anc else 0) +
            (if d2 == 1 then sub210 a2 anc else 0)
  let s2 := (if d0 == 2 then sub210 a0 anc else 0) + (if d1 == 2 then sub210 a1 anc else 0) +
            (if d2 == 2 then sub210 a2 anc else 0)
  ((d0 != 0) || (d1 != 0) || (d2 != 0)) && (s1 % 210 == s2 % 210)

private def eval4 (anc a0 a1 a2 a3 t : Nat) : Bool :=
  let d0 := t % 3; let t1 := t / 3
  let d1 := t1 % 3; let t2 := t1 / 3
  let d2 := t2 % 3; let d3 := (t2 / 3) % 3
  let s1 := (if d0 == 1 then sub210 a0 anc else 0) + (if d1 == 1 then sub210 a1 anc else 0) +
            (if d2 == 1 then sub210 a2 anc else 0) + (if d3 == 1 then sub210 a3 anc else 0)
  let s2 := (if d0 == 2 then sub210 a0 anc else 0) + (if d1 == 2 then sub210 a1 anc else 0) +
            (if d2 == 2 then sub210 a2 anc else 0) + (if d3 == 2 then sub210 a3 anc else 0)
  ((d0 != 0) || (d1 != 0) || (d2 != 0) || (d3 != 0)) && (s1 % 210 == s2 % 210)

private def eval5 (anc a0 a1 a2 a3 a4 t : Nat) : Bool :=
  let d0 := t % 3; let t1 := t / 3
  let d1 := t1 % 3; let t2 := t1 / 3
  let d2 := t2 % 3; let t3 := t2 / 3
  let d3 := t3 % 3; let d4 := (t3 / 3) % 3
  let s1 := (if d0 == 1 then sub210 a0 anc else 0) + (if d1 == 1 then sub210 a1 anc else 0) +
            (if d2 == 1 then sub210 a2 anc else 0) + (if d3 == 1 then sub210 a3 anc else 0) +
            (if d4 == 1 then sub210 a4 anc else 0)
  let s2 := (if d0 == 2 then sub210 a0 anc else 0) + (if d1 == 2 then sub210 a1 anc else 0) +
            (if d2 == 2 then sub210 a2 anc else 0) + (if d3 == 2 then sub210 a3 anc else 0) +
            (if d4 == 2 then sub210 a4 anc else 0)
  ((d0 != 0) || (d1 != 0) || (d2 != 0) || (d3 != 0) || (d4 != 0)) && (s1 % 210 == s2 % 210)

private def eval6 (anc a0 a1 a2 a3 a4 a5 t : Nat) : Bool :=
  let d0 := t % 3; let t1 := t / 3
  let d1 := t1 % 3; let t2 := t1 / 3
  let d2 := t2 % 3; let t3 := t2 / 3
  let d3 := t3 % 3; let t4 := t3 / 3
  let d4 := t4 % 3; let d5 := (t4 / 3) % 3
  let s1 := (if d0 == 1 then sub210 a0 anc else 0) + (if d1 == 1 then sub210 a1 anc else 0) +
            (if d2 == 1 then sub210 a2 anc else 0) + (if d3 == 1 then sub210 a3 anc else 0) +
            (if d4 == 1 then sub210 a4 anc else 0) + (if d5 == 1 then sub210 a5 anc else 0)
  let s2 := (if d0 == 2 then sub210 a0 anc else 0) + (if d1 == 2 then sub210 a1 anc else 0) +
            (if d2 == 2 then sub210 a2 anc else 0) + (if d3 == 2 then sub210 a3 anc else 0) +
            (if d4 == 2 then sub210 a4 anc else 0) + (if d5 == 2 then sub210 a5 anc else 0)
  ((d0 != 0) || (d1 != 0) || (d2 != 0) || (d3 != 0) || (d4 != 0) || (d5 != 0)) && (s1 % 210 == s2 % 210)

private def eval7 (anc a0 a1 a2 a3 a4 a5 a6 t : Nat) : Bool :=
  let d0 := t % 3; let t1 := t / 3
  let d1 := t1 % 3; let t2 := t1 / 3
  let d2 := t2 % 3; let t3 := t2 / 3
  let d3 := t3 % 3; let t4 := t3 / 3
  let d4 := t4 % 3; let t5 := t4 / 3
  let d5 := t5 % 3; let d6 := (t5 / 3) % 3
  let s1 := (if d0 == 1 then sub210 a0 anc else 0) + (if d1 == 1 then sub210 a1 anc else 0) +
            (if d2 == 1 then sub210 a2 anc else 0) + (if d3 == 1 then sub210 a3 anc else 0) +
            (if d4 == 1 then sub210 a4 anc else 0) + (if d5 == 1 then sub210 a5 anc else 0) +
            (if d6 == 1 then sub210 a6 anc else 0)
  let s2 := (if d0 == 2 then sub210 a0 anc else 0) + (if d1 == 2 then sub210 a1 anc else 0) +
            (if d2 == 2 then sub210 a2 anc else 0) + (if d3 == 2 then sub210 a3 anc else 0) +
            (if d4 == 2 then sub210 a4 anc else 0) + (if d5 == 2 then sub210 a5 anc else 0) +
            (if d6 == 2 then sub210 a6 anc else 0)
  ((d0 != 0) || (d1 != 0) || (d2 != 0) || (d3 != 0) || (d4 != 0) || (d5 != 0) || (d6 != 0)) && (s1 % 210 == s2 % 210)

private def checkColl210 (L : List Nat) (w : Nat) : Bool :=
  match L with
  | [a0, a1, a2] =>
    let t := w / 3
    match w % 3 with
    | 0 => eval2 a0 a1 a2 t | 1 => eval2 a1 a0 a2 t | _ => eval2 a2 a0 a1 t
  | [a0, a1, a2, a3] =>
    let t := w / 4
    match w % 4 with
    | 0 => eval3 a0 a1 a2 a3 t | 1 => eval3 a1 a0 a2 a3 t
    | 2 => eval3 a2 a0 a1 a3 t | _ => eval3 a3 a0 a1 a2 t
  | [a0, a1, a2, a3, a4] =>
    let t := w / 5
    match w % 5 with
    | 0 => eval4 a0 a1 a2 a3 a4 t | 1 => eval4 a1 a0 a2 a3 a4 t
    | 2 => eval4 a2 a0 a1 a3 a4 t | 3 => eval4 a3 a0 a1 a2 a4 t | _ => eval4 a4 a0 a1 a2 a3 t
  | [a0, a1, a2, a3, a4, a5] =>
    let t := w / 6
    match w % 6 with
    | 0 => eval5 a0 a1 a2 a3 a4 a5 t | 1 => eval5 a1 a0 a2 a3 a4 a5 t
    | 2 => eval5 a2 a0 a1 a3 a4 a5 t | 3 => eval5 a3 a0 a1 a2 a4 a5 t
    | 4 => eval5 a4 a0 a1 a2 a3 a5 t | _ => eval5 a5 a0 a1 a2 a3 a4 t
  | [a0, a1, a2, a3, a4, a5, a6] =>
    let t := w / 7
    match w % 7 with
    | 0 => eval6 a0 a1 a2 a3 a4 a5 a6 t | 1 => eval6 a1 a0 a2 a3 a4 a5 a6 t
    | 2 => eval6 a2 a0 a1 a3 a4 a5 a6 t | 3 => eval6 a3 a0 a1 a2 a4 a5 a6 t
    | 4 => eval6 a4 a0 a1 a2 a3 a5 a6 t | 5 => eval6 a5 a0 a1 a2 a3 a4 a6 t
    | _ => eval6 a6 a0 a1 a2 a3 a4 a5 t
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let t := w / 8
    match w % 8 with
    | 0 => eval7 a0 a1 a2 a3 a4 a5 a6 a7 t | 1 => eval7 a1 a0 a2 a3 a4 a5 a6 a7 t
    | 2 => eval7 a2 a0 a1 a3 a4 a5 a6 a7 t | 3 => eval7 a3 a0 a1 a2 a4 a5 a6 a7 t
    | 4 => eval7 a4 a0 a1 a2 a3 a5 a6 a7 t | 5 => eval7 a5 a0 a1 a2 a3 a4 a6 a7 t
    | 6 => eval7 a6 a0 a1 a2 a3 a4 a5 a7 t | _ => eval7 a7 a0 a1 a2 a3 a4 a5 a6 t
  | _ => checkColl210List L w

private abbrev WSt := Nat × Nat × List Nat

private def popW (st : WSt) : Nat × WSt :=
  match st with
  | (cur, rem, ws) =>
    if rem == 0 then
      match ws with
      | [] => (0, (0, 0, []))
      | w0 :: rest => (w0 % 32768, (w0 / 32768, 63, rest))
    else
      (cur % 32768, (cur / 32768, rem - 1, ws))

private def filterAlive (B : List Nat) : List Nat → WSt → List Nat → Option (WSt × List Nat)
  | [], st, acc => some (st, acc)
  | y :: ys, st, acc =>
    let p := popW st
    let w := p.1
    let st' := p.2
    if w == 0 then filterAlive B ys st' (y :: acc)
    else if checkColl210 (B ++ [y]) (w - 1) then filterAlive B ys st' acc
    else none

private def checkBranches (f : List Nat → List Nat → WSt → Option WSt) (r : Nat) (B : List Nat) :
    List Nat → WSt → Option WSt
  | [], st => some st
  | a :: rest, st =>
    if rest.length < r then some st
    else
      match f (B ++ [a]) rest st with
      | none => none
      | some st' => checkBranches f r B rest st'

private def checkTree : Nat → List Nat → List Nat → WSt → Option WSt
  | 0, _, _, _ => none
  | r + 1, B, cands, st =>
    if cands.length < r + 1 then some st
    else
      match filterAlive B cands st [] with
      | none => none
      | some (st', alive) =>
        if alive.length < r + 1 then some st'
        else checkBranches (checkTree r) r B alive st'

private def checkRoot (B : List Nat) (rem : Nat) (cands : List Nat) (words : List Nat) : Bool :=
  let p := popW (0, 0, words)
  let w0 := p.1
  let st' := p.2
  if w0 == 0 then
    match checkTree rem B cands st' with
    | none => false
    | some _ => true
  else checkColl210 B (w0 - 1)

private def allOdds : List Nat :=
  (List.range 210).filter (fun x => (x % 2 == 1) && nonUnit105 x)

private lemma sub210_eq_val (a b : V210) : sub210 a.val b.val = (a - b).val := by
  dsimp [sub210]
  have ha := a.val_lt; have hb := b.val_lt
  have hcast : a - b = (((a.val + 210 - b.val : Nat) : V210)) := by
    have hle : b.val ≤ a.val + 210 := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      show ((210 : Nat) : V210) = 0 by decide, add_zero]
  rw [hcast, ZMod.val_natCast]

private lemma evalTernaryAux_step (anc x : Nat) (xs : List Nat) (t s1 s2 : Nat) (hd : Bool) :
    evalTernaryAux anc (x :: xs) t s1 s2 hd =
    evalTernaryAux anc xs (t / 3)
      (s1 + if t % 3 == 1 then sub210 x anc else 0)
      (s2 + if t % 3 == 2 then sub210 x anc else 0)
      (hd || (t % 3 != 0)) := by
  dsimp only [evalTernaryAux]
  have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
  interval_cases (t % 3) <;> simp

private lemma eval2_eq (anc a0 a1 t : Nat) :
    eval2 anc a0 a1 t = evalTernaryAux anc [a0, a1] t 0 0 false := by
  dsimp only [eval2]
  rw [evalTernaryAux_step, evalTernaryAux_step]
  dsimp only [evalTernaryAux]
  simp only [zero_add, Bool.false_or]

private lemma eval3_eq (anc a0 a1 a2 t : Nat) :
    eval3 anc a0 a1 a2 t = evalTernaryAux anc [a0, a1, a2] t 0 0 false := by
  dsimp only [eval3]
  rw [evalTernaryAux_step, evalTernaryAux_step, evalTernaryAux_step]
  dsimp only [evalTernaryAux]
  simp only [zero_add, Bool.false_or]

private lemma eval4_eq (anc a0 a1 a2 a3 t : Nat) :
    eval4 anc a0 a1 a2 a3 t = evalTernaryAux anc [a0, a1, a2, a3] t 0 0 false := by
  dsimp only [eval4]
  rw [evalTernaryAux_step, evalTernaryAux_step, evalTernaryAux_step, evalTernaryAux_step]
  dsimp only [evalTernaryAux]
  simp only [zero_add, Bool.false_or]

private lemma eval5_eq (anc a0 a1 a2 a3 a4 t : Nat) :
    eval5 anc a0 a1 a2 a3 a4 t = evalTernaryAux anc [a0, a1, a2, a3, a4] t 0 0 false := by
  dsimp only [eval5]
  rw [evalTernaryAux_step, evalTernaryAux_step, evalTernaryAux_step,
      evalTernaryAux_step, evalTernaryAux_step]
  dsimp only [evalTernaryAux]
  simp only [zero_add, Bool.false_or]

private lemma eval6_eq (anc a0 a1 a2 a3 a4 a5 t : Nat) :
    eval6 anc a0 a1 a2 a3 a4 a5 t = evalTernaryAux anc [a0, a1, a2, a3, a4, a5] t 0 0 false := by
  dsimp only [eval6]
  rw [evalTernaryAux_step, evalTernaryAux_step, evalTernaryAux_step,
      evalTernaryAux_step, evalTernaryAux_step, evalTernaryAux_step]
  dsimp only [evalTernaryAux]
  simp only [zero_add, Bool.false_or]

private lemma eval7_eq (anc a0 a1 a2 a3 a4 a5 a6 t : Nat) :
    eval7 anc a0 a1 a2 a3 a4 a5 a6 t = evalTernaryAux anc [a0, a1, a2, a3, a4, a5, a6] t 0 0 false := by
  dsimp only [eval7]
  rw [evalTernaryAux_step, evalTernaryAux_step, evalTernaryAux_step,
      evalTernaryAux_step, evalTernaryAux_step, evalTernaryAux_step, evalTernaryAux_step]
  dsimp only [evalTernaryAux]
  simp only [zero_add, Bool.false_or]

private lemma checkColl210_eq (L : List Nat) (w : Nat) :
    checkColl210 L w = checkColl210List L w := by
  rcases L with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · dsimp only [checkColl210, checkColl210List]; have h := Nat.mod_lt w (by decide : 0 < 3); interval_cases w % 3 <;> simp [eval2_eq]
  · dsimp only [checkColl210, checkColl210List]; have h := Nat.mod_lt w (by decide : 0 < 4); interval_cases w % 4 <;> simp [eval3_eq]
  · dsimp only [checkColl210, checkColl210List]; have h := Nat.mod_lt w (by decide : 0 < 5); interval_cases w % 5 <;> simp [eval4_eq]
  · dsimp only [checkColl210, checkColl210List]; have h := Nat.mod_lt w (by decide : 0 < 6); interval_cases w % 6 <;> simp [eval5_eq]
  · dsimp only [checkColl210, checkColl210List]; have h := Nat.mod_lt w (by decide : 0 < 7); interval_cases w % 7 <;> simp [eval6_eq]
  · dsimp only [checkColl210, checkColl210List]; have h := Nat.mod_lt w (by decide : 0 < 8); interval_cases w % 8 <;> simp [eval7_eq]
  · rfl

private def splitTernary : List Nat → Nat → List Nat × List Nat
  | [], _ => ([], [])
  | x :: xs, t =>
    let p := splitTernary xs (t / 3)
    if t % 3 == 1 then (x :: p.1, p.2)
    else if t % 3 == 2 then (p.1, x :: p.2)
    else p

private lemma splitTernary_sub (xs : List Nat) (t : Nat) :
    (∀ x ∈ (splitTernary xs t).1, x ∈ xs) ∧ (∀ x ∈ (splitTernary xs t).2, x ∈ xs) := by
  induction xs generalizing t with
  | nil => simp [splitTernary]
  | cons a xs ih =>
    rcases ih (t / 3) with ⟨h1, h2⟩
    dsimp only [splitTernary]
    split_ifs
    · exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact List.mem_cons_self; exact List.mem_cons_of_mem a (h1 x hx'),
             fun x hx => List.mem_cons_of_mem a (h2 x hx)⟩
    · exact ⟨fun x hx => List.mem_cons_of_mem a (h1 x hx),
             fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact List.mem_cons_self; exact List.mem_cons_of_mem a (h2 x hx')⟩
    · exact ⟨fun x hx => List.mem_cons_of_mem a (h1 x hx), fun x hx => List.mem_cons_of_mem a (h2 x hx)⟩

private lemma splitTernary_nodup_disj (xs : List Nat) (t : Nat) (hnd : xs.Nodup) :
    (splitTernary xs t).1.Nodup ∧ (splitTernary xs t).2.Nodup ∧
    (∀ x, x ∈ (splitTernary xs t).1 → x ∉ (splitTernary xs t).2) := by
  induction xs generalizing t with
  | nil => simp [splitTernary]
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    rcases ih (t / 3) hnd.2 with ⟨hn1, hn2, hdisj⟩
    rcases splitTernary_sub xs (t / 3) with ⟨hs1, hs2⟩
    dsimp only [splitTernary]
    split_ifs
    · refine ⟨List.nodup_cons.mpr ⟨fun h => hnd.1 (hs1 a h), hn1⟩, hn2, ?_⟩
      intro x hx1 hx2
      rcases List.mem_cons.mp hx1 with rfl | hx1'
      · exact hnd.1 (hs2 x hx2)
      · exact hdisj x hx1' hx2
    · refine ⟨hn1, List.nodup_cons.mpr ⟨fun h => hnd.1 (hs2 a h), hn2⟩, ?_⟩
      intro x hx1 hx2
      rcases List.mem_cons.mp hx2 with rfl | hx2'
      · exact hnd.1 (hs1 x hx1)
      · exact hdisj x hx1 hx2'
    · exact ⟨hn1, hn2, hdisj⟩

private lemma evalTernaryAux_sound (anc : Nat) (xs : List Nat) (t s1 s2 : Nat) (hasD : Bool)
    (h : evalTernaryAux anc xs t s1 s2 hasD = true) :
    (hasD = true ∨ (splitTernary xs t).1 ≠ [] ∨ (splitTernary xs t).2 ≠ []) ∧
    (s1 + ((splitTernary xs t).1.map (fun x => sub210 x anc)).sum) % 210 =
    (s2 + ((splitTernary xs t).2.map (fun x => sub210 x anc)).sum) % 210 := by
  induction xs generalizing t s1 s2 hasD with
  | nil =>
    dsimp only [evalTernaryAux, splitTernary] at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨Or.inl h.1, by simpa using h.2⟩
  | cons a xs ih =>
    dsimp only [evalTernaryAux] at h
    dsimp only [splitTernary]
    split_ifs at h ⊢ with h1 h2
    · rcases ih (t / 3) (s1 + sub210 a anc) s2 true h with ⟨_, hsum⟩
      refine ⟨Or.inr (Or.inl (List.cons_ne_nil _ _)), ?_⟩
      simp only [List.map_cons, List.sum_cons]
      have hre : s1 + (sub210 a anc + ((splitTernary xs (t / 3)).1.map (fun x => sub210 x anc)).sum) =
          s1 + sub210 a anc + ((splitTernary xs (t / 3)).1.map (fun x => sub210 x anc)).sum := by omega
      rw [hre]; exact hsum
    · rcases ih (t / 3) s1 (s2 + sub210 a anc) true h with ⟨_, hsum⟩
      refine ⟨Or.inr (Or.inr (List.cons_ne_nil _ _)), ?_⟩
      simp only [List.map_cons, List.sum_cons]
      have hre : s2 + (sub210 a anc + ((splitTernary xs (t / 3)).2.map (fun x => sub210 x anc)).sum) =
          s2 + sub210 a anc + ((splitTernary xs (t / 3)).2.map (fun x => sub210 x anc)).sum := by omega
      rw [hre]; exact hsum
    · exact ih (t / 3) s1 s2 hasD h

private lemma list_sum_cast210 (anc : V210) (L : List Nat) (hlt : ∀ x ∈ L, x < 210) :
    ((L.map (fun x => sub210 x anc.val)).sum : V210) =
    (L.map (fun x : Nat => (x : V210) - anc)).sum := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have ha : a < 210 := hlt a List.mem_cons_self
    have h1 : (sub210 a anc.val : V210) = (a : V210) - anc := by
      have hae : ((a : V210)).val = a := ZMod.val_natCast_of_lt ha
      calc (sub210 a anc.val : V210)
          = (sub210 ((a : V210)).val anc.val : V210) := by rw [hae]
        _ = (((a : V210) - anc).val : V210) := by rw [sub210_eq_val]
        _ = (a : V210) - anc := ZMod.natCast_zmod_val _
    rw [h1, ih (fun x hx => hlt x (List.mem_cons_of_mem a hx))]

private lemma checkColl210_sound (B : Finset V210) (hnc : ¬ Coll2 B)
    (L : List Nat) (w : Nat)
    (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < 210) (hmem : ∀ x ∈ L, (x : V210) ∈ B)
    (hchk : checkColl210 L w = true) : False := by
  classical
  rw [checkColl210_eq] at hchk
  dsimp only [checkColl210List] at hchk
  split_ifs at hchk with hm0
  have hmpos : 0 < L.length := by
    have hne : L.length ≠ 0 := fun h => by simp [h] at hm0
    omega
  let ai := w % L.length
  have hailt : ai < L.length := Nat.mod_lt w hmpos
  rw [List.getElem?_eq_getElem hailt] at hchk
  dsimp only at hchk
  let ancN := L[ai]
  let anc : V210 := (ancN : V210)
  have hancLt : ancN < 210 := hlt ancN (List.getElem_mem hailt)
  have hancVal : anc.val = ancN := ZMod.val_natCast_of_lt hancLt
  have hancB : anc ∈ B := hmem ancN (List.getElem_mem hailt)
  let xs := L.eraseIdx ai
  have hxs_nd : xs.Nodup := hnd.eraseIdx ai
  have hxs_subL : ∀ x ∈ xs, x ∈ L := fun x hx => List.mem_of_mem_eraseIdx hx
  have hanc_not_xs : ancN ∉ xs := by
    intro hmem_xs
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    rcases List.mem_iff_getElem.mp hmem_xs with ⟨j, hj, hjeq⟩
    have hlen_xs : (L.eraseIdx ai).length = L.length - 1 := List.length_eraseIdx_of_lt hailt
    have hj' : j < (L.eraseIdx ai).length := hj
    dsimp only [xs] at hjeq
    rw [List.getElem_eraseIdx] at hjeq
    split_ifs at hjeq with hja
    · have heq := congrArg Fin.val (@hinj ⟨j, by omega⟩ ⟨ai, hailt⟩ hjeq)
      dsimp only at heq; omega
    · have heq := congrArg Fin.val (@hinj ⟨j + 1, by omega⟩ ⟨ai, hailt⟩ hjeq)
      dsimp only at heq; omega
  rcases evalTernaryAux_sound ancN xs (w / L.length) 0 0 false hchk with ⟨hnonempty, hmod⟩
  simp only [Bool.false_eq_true, false_or, zero_add] at hnonempty hmod
  let p := splitTernary xs (w / L.length)
  rcases splitTernary_sub xs (w / L.length) with ⟨hp1_sub, hp2_sub⟩
  rcases splitTernary_nodup_disj xs (w / L.length) hxs_nd with ⟨hp1_nd, hp2_nd, hdisj⟩
  have hcast_inj : ∀ x ∈ L, ∀ y ∈ L, (x : V210) = (y : V210) → x = y := fun x hx y hy hxy => by
    have := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (hlt x hx), ZMod.val_natCast_of_lt (hlt y hy)] at this
  let S : Finset V210 := (p.1.map (fun x : Nat => (x : V210))).toFinset
  let T : Finset V210 := (p.2.map (fun x : Nat => (x : V210))).toFinset
  have hSsub : S ⊆ B.erase anc := by
    intro z hz; rw [List.mem_toFinset, List.mem_map] at hz; rcases hz with ⟨x, hx, rfl⟩
    have hxxs := hp1_sub x hx
    refine Finset.mem_erase.mpr ⟨fun heq => hanc_not_xs ((hcast_inj x (hxs_subL x hxxs) ancN (List.getElem_mem hailt) heq) ▸ hxxs), hmem x (hxs_subL x hxxs)⟩
  have hTsub : T ⊆ B.erase anc := by
    intro z hz; rw [List.mem_toFinset, List.mem_map] at hz; rcases hz with ⟨x, hx, rfl⟩
    have hxxs := hp2_sub x hx
    refine Finset.mem_erase.mpr ⟨fun heq => hanc_not_xs ((hcast_inj x (hxs_subL x hxxs) ancN (List.getElem_mem hailt) heq) ▸ hxxs), hmem x (hxs_subL x hxxs)⟩
  have hSTne : S ≠ T := by
    intro heq
    rcases hnonempty with h1 | h2
    · rcases List.exists_mem_of_ne_nil p.1 h1 with ⟨x, hx⟩
      have hxT : (x : V210) ∈ T := heq ▸ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
      rw [List.mem_toFinset, List.mem_map] at hxT; rcases hxT with ⟨y, hy, hyx⟩
      exact hdisj x hx ((hcast_inj y (hxs_subL y (hp2_sub y hy)) x (hxs_subL x (hp1_sub x hx)) hyx) ▸ hy)
    · rcases List.exists_mem_of_ne_nil p.2 h2 with ⟨x, hx⟩
      have hxS : (x : V210) ∈ S := heq.symm ▸ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
      rw [List.mem_toFinset, List.mem_map] at hxS; rcases hxS with ⟨y, hy, hyx⟩
      exact hdisj y hy ((hcast_inj y (hxs_subL y (hp1_sub y hy)) x (hxs_subL x (hp2_sub x hx)) hyx).symm ▸ hx)
  have hmap_nd1 : (p.1.map (fun x : Nat => (x : V210))).Nodup :=
    List.Nodup.map_on (fun x hx y hy hxy => hcast_inj x (hxs_subL x (hp1_sub x hx)) y (hxs_subL y (hp1_sub y hy)) hxy) hp1_nd
  have hmap_nd2 : (p.2.map (fun x : Nat => (x : V210))).Nodup :=
    List.Nodup.map_on (fun x hx y hy hxy => hcast_inj x (hxs_subL x (hp2_sub x hx)) y (hxs_subL y (hp2_sub y hy)) hxy) hp2_nd
  have hsum_eq : (∑ z ∈ S, (z - anc)) = ∑ z ∈ T, (z - anc) := by
    dsimp only [S, T]
    rw [List.sum_toFinset _ hmap_nd1, List.sum_toFinset _ hmap_nd2, List.map_map, List.map_map]
    change (p.1.map (fun x : Nat => (x : V210) - anc)).sum = (p.2.map (fun x : Nat => (x : V210) - anc)).sum
    rw [← list_sum_cast210 anc p.1 (fun x hx => hlt x (hxs_subL x (hp1_sub x hx))),
        ← list_sum_cast210 anc p.2 (fun x hx => hlt x (hxs_subL x (hp2_sub x hx))), hancVal]
    exact (ZMod.natCast_eq_natCast_iff' _ _ 210).mpr hmod
  exact hnc ⟨anc, hancB, S, hSsub, T, hTsub, hSTne, hsum_eq⟩

private lemma filterAlive_mem (Bset : Finset V210) (hnc : ¬ Coll2 Bset)
    (B : List Nat) (hBnd : B.Nodup) (hBlt : ∀ z ∈ B, z < 210) (hBmem : ∀ z ∈ B, (z : V210) ∈ Bset)
    (cands : List Nat) (st : WSt) (acc : List Nat) (st' : WSt) (alive : List Nat)
    (hres : filterAlive B cands st acc = some (st', alive)) :
    (∀ z ∈ acc, z ∈ alive) ∧
    (∀ y ∈ cands, y ∉ B → y < 210 → (y : V210) ∈ Bset → y ∈ alive) := by
  induction cands generalizing st acc with
  | nil =>
    dsimp only [filterAlive] at hres
    injection hres with hp; cases hp
    exact ⟨fun _ h => h, fun _ h => by simp at h⟩
  | cons y0 ys ih =>
    dsimp only [filterAlive] at hres
    split_ifs at hres with hw0 hchk
    · rcases ih _ (y0 :: acc) hres with ⟨hmono, hmem⟩
      refine ⟨fun z hz => hmono z (List.mem_cons_of_mem _ hz), ?_⟩
      intro y hy ynot ylt yB
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hmono _ List.mem_cons_self
      · exact hmem y hy' ynot ylt yB
    · rcases ih _ acc hres with ⟨hmono, hmem⟩
      refine ⟨hmono, ?_⟩
      intro y hy ynot ylt yB
      rcases List.mem_cons.mp hy with rfl | hy'
      · exfalso
        have hnd : (B ++ [y]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hBnd, List.nodup_singleton y, fun a ha b hb hab => ?_⟩
          rw [List.mem_singleton] at hb; subst hb; subst hab; exact ynot ha
        have hlt : ∀ z ∈ B ++ [y], z < 210 := fun z hz => by
          rcases List.mem_append.mp hz with h1 | h2
          · exact hBlt z h1
          · rw [List.mem_singleton] at h2; subst h2; exact ylt
        have hm : ∀ z ∈ B ++ [y], (z : V210) ∈ Bset := fun z hz => by
          rcases List.mem_append.mp hz with h1 | h2
          · exact hBmem z h1
          · rw [List.mem_singleton] at h2; subst h2; exact yB
        exact checkColl210_sound Bset hnc _ _ hnd hlt hm hchk
      · exact hmem y hy' ynot ylt yB

private lemma list_card_le_of_nodup_sub (X Y : List Nat) (hnd : X.Nodup) (hsub : ∀ x ∈ X, x ∈ Y) :
    X.length ≤ Y.length := by
  classical
  have h1 : X.toFinset.card = X.length := List.toFinset_card_of_nodup hnd
  have h2 : Y.toFinset.card ≤ Y.length := List.toFinset_card_le Y
  have h3 : X.toFinset ⊆ Y.toFinset := fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have h4 := Finset.card_le_card h3
  omega

private lemma checkBranches_sound (Bset : Finset V210) (r : Nat)
    (f : List Nat → List Nat → WSt → Option WSt)
    (hf : ∀ B cands st st', f B cands st = some st' →
      B.Nodup → (∀ z ∈ B, z < 210) → (∀ z ∈ B, (z : V210) ∈ Bset) →
      ∀ X : List Nat, X.Nodup → X.length = r →
      (∀ x ∈ X, x ∈ cands ∧ x ∉ B ∧ x < 210 ∧ (x : V210) ∈ Bset) → False)
    (B : List Nat) (hBnd : B.Nodup) (hBlt : ∀ z ∈ B, z < 210) (hBmem : ∀ z ∈ B, (z : V210) ∈ Bset)
    (alive : List Nat) (st st' : WSt) (hres : checkBranches f r B alive st = some st') :
    ∀ X : List Nat, X.Nodup → X.length = r + 1 →
    (∀ x ∈ X, x ∈ alive ∧ x ∉ B ∧ x < 210 ∧ (x : V210) ∈ Bset) → False := by
  induction alive generalizing st with
  | nil =>
    intro X _ hlen hX
    rcases List.exists_mem_of_length_pos (by omega : 0 < X.length) with ⟨x, hx⟩
    exact absurd (hX x hx).1 (by simp)
  | cons a rest ih =>
    dsimp only [checkBranches] at hres
    split_ifs at hres with hshort
    · intro X hXnd hXlen hX
      have hle := list_card_le_of_nodup_sub X (a :: rest) hXnd (fun x hx => (hX x hx).1)
      simp only [List.length_cons] at hle; omega
    · cases hfa : f (B ++ [a]) rest st with
      | none => rw [hfa] at hres; dsimp only at hres; exact absurd hres (by simp)
      | some stm =>
        rw [hfa] at hres; dsimp only at hres
        intro X hXnd hXlen hX
        by_cases haX : a ∈ X
        · have ha_prop := hX a haX
          have hnd' : (B ++ [a]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hBnd, List.nodup_singleton a, fun u hu v hv huv => ?_⟩
            rw [List.mem_singleton] at hv; subst hv; subst huv; exact ha_prop.2.1 hu
          have hlt' : ∀ z ∈ B ++ [a], z < 210 := fun z hz => by
            rcases List.mem_append.mp hz with h1 | h2
            · exact hBlt z h1
            · rw [List.mem_singleton] at h2; subst h2; exact ha_prop.2.2.1
          have hm' : ∀ z ∈ B ++ [a], (z : V210) ∈ Bset := fun z hz => by
            rcases List.mem_append.mp hz with h1 | h2
            · exact hBmem z h1
            · rw [List.mem_singleton] at h2; subst h2; exact ha_prop.2.2.2
          let X' := X.erase a
          have hX'nd : X'.Nodup := hXnd.erase a
          have hX'len : X'.length = r := by rw [List.length_erase_of_mem haX, hXlen]; omega
          have hX'prop : ∀ x ∈ X', x ∈ rest ∧ x ∉ B ++ [a] ∧ x < 210 ∧ (x : V210) ∈ Bset := by
            intro x hx
            have hxne : x ≠ a := fun heq => by
              subst heq
              have h1 : X.count x ≤ 1 := List.nodup_iff_count_le_one.mp hXnd x
              have h2 : 0 < X'.count x := List.count_pos_iff.mpr hx
              have h3 : X'.count x = X.count x - 1 := List.count_erase_self
              omega
            have hxX : x ∈ X := List.mem_of_mem_erase hx
            have hp := hX x hxX
            have hxrest : x ∈ rest := by
              rcases List.mem_cons.mp hp.1 with rfl | hr
              · exact absurd rfl hxne
              · exact hr
            have hxnotBa : x ∉ B ++ [a] := by
              intro hm; rcases List.mem_append.mp hm with h1 | h2
              · exact hp.2.1 h1
              · rw [List.mem_singleton] at h2; exact hxne h2
            exact ⟨hxrest, hxnotBa, hp.2.2.1, hp.2.2.2⟩
          exact hf (B ++ [a]) rest st stm hfa hnd' hlt' hm' X' hX'nd hX'len hX'prop
        · refine ih stm hres X hXnd hXlen (fun x hx => ?_)
          have hp := hX x hx
          have hxrest : x ∈ rest := by
            rcases List.mem_cons.mp hp.1 with rfl | hr
            · exact absurd hx haX
            · exact hr
          exact ⟨hxrest, hp.2.1, hp.2.2.1, hp.2.2.2⟩

private lemma checkTree_sound (Bset : Finset V210) (hnc : ¬ Coll2 Bset) :
    ∀ rem B cands st st', checkTree rem B cands st = some st' →
      B.Nodup → (∀ z ∈ B, z < 210) → (∀ z ∈ B, (z : V210) ∈ Bset) →
      ∀ X : List Nat, X.Nodup → X.length = rem →
      (∀ x ∈ X, x ∈ cands ∧ x ∉ B ∧ x < 210 ∧ (x : V210) ∈ Bset) → False := by
  intro rem
  induction rem with
  | zero => intro B cands st st' h; dsimp only [checkTree] at h; exact absurd h (by simp)
  | succ r ih =>
    intro B cands st st' hres hBnd hBlt hBmem X hXnd hXlen hX
    dsimp only [checkTree] at hres
    split_ifs at hres with hshort
    · have hle := list_card_le_of_nodup_sub X cands hXnd (fun x hx => (hX x hx).1)
      omega
    · cases hfa : filterAlive B cands st [] with
      | none => rw [hfa] at hres; dsimp only at hres; exact absurd hres (by simp)
      | some p =>
        rw [hfa] at hres; dsimp only at hres
        have hXalive : ∀ x ∈ X, x ∈ p.2 ∧ x ∉ B ∧ x < 210 ∧ (x : V210) ∈ Bset := by
          intro x hx
          have hp := hX x hx
          have ha := (filterAlive_mem Bset hnc B hBnd hBlt hBmem cands st [] p.1 p.2 hfa).2 x hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
          exact ⟨ha, hp.2.1, hp.2.2.1, hp.2.2.2⟩
        split_ifs at hres with hshort2
        · have hle := list_card_le_of_nodup_sub X p.2 hXnd (fun x hx => (hXalive x hx).1)
          omega
        · exact checkBranches_sound Bset r (checkTree r) ih B hBnd hBlt hBmem p.2 p.1 st' hres X hXnd hXlen hXalive

private lemma checkRoot_sound (Bset : Finset V210) (hnc : ¬ Coll2 Bset)
    (B : List Nat) (rem : Nat) (cands : List Nat) (words : List Nat)
    (hchk : checkRoot B rem cands words = true)
    (hBnd : B.Nodup) (hBlt : ∀ z ∈ B, z < 210) (hBmem : ∀ z ∈ B, (z : V210) ∈ Bset)
    (X : List Nat) (hXnd : X.Nodup) (hXlen : X.length = rem)
    (hX : ∀ x ∈ X, x ∈ cands ∧ x ∉ B ∧ x < 210 ∧ (x : V210) ∈ Bset) : False := by
  dsimp only [checkRoot] at hchk
  split_ifs at hchk with hw0
  · cases ht : checkTree rem B cands (popW (0, 0, words)).2 with
    | none => rw [ht] at hchk; dsimp only at hchk; exact absurd hchk (by simp)
    | some st' => exact checkTree_sound Bset hnc rem B cands _ st' ht hBnd hBlt hBmem X hXnd hXlen hX
  · exact checkColl210_sound Bset hnc B _ hBnd hBlt hBmem hchk

private lemma mem_allOdds (x : Nat) (hlt : x < 210) (hodd : x % 2 = 1) (hnu : nonUnit105 x = true) :
    x ∈ allOdds := by
  dsimp only [allOdds]
  rw [List.mem_filter, List.mem_range]
  refine ⟨hlt, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨hodd, hnu⟩

private lemma nonUnit105_of_not_isUnit {x : V210} (hodd : x.val % 2 = 1) (hn : ¬ IsUnit x) :
    nonUnit105 x.val = true := by
  dsimp [nonUnit105]
  by_contra hf
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hf
  apply hn
  have hc2 : Nat.Coprime x.val 2 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)).symm
  have hc3 : Nat.Coprime x.val 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)).symm
  have hc5 : Nat.Coprime x.val 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (by omega)).symm
  have hc7 : Nat.Coprime x.val 7 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr (by omega)).symm
  have h210 : Nat.Coprime x.val 210 := by
    have : Nat.Coprime x.val (2 * (3 * (5 * 7))) := hc2.mul_right (hc3.mul_right (hc5.mul_right hc7))
    simpa using this
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val 210).mpr h210

private lemma nonUnit105_of_gcd105 {x : Nat} (h : x.gcd 105 ≠ 1) : nonUnit105 x = true := by
  dsimp [nonUnit105]
  by_contra hf
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hf
  apply h
  have hc3 : Nat.Coprime x 3 := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)).symm
  have hc5 : Nat.Coprime x 5 := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (by omega)).symm
  have hc7 : Nat.Coprime x 7 := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr (by omega)).symm
  have h105 : Nat.Coprime x 105 := by
    have : Nat.Coprime x (3 * (5 * 7)) := hc3.mul_right (hc5.mul_right hc7)
    simpa using this
  exact h105

private lemma coll2_of_affine (u : V210ˣ) (t : V210) {B : Finset V210}
    (h : Coll2 (B.image (fun x => (u : V210) * (x - t)))) : Coll2 B := by
  classical
  let f : V210 → V210 := fun x => (u : V210) * (x - t)
  let g : V210 → V210 := fun y => ((u⁻¹ : V210ˣ) : V210) * y + t
  have hgf : ∀ x, g (f x) = x := fun x => by dsimp [f, g]; rw [← mul_assoc]; simp
  have hfg : ∀ y, f (g y) = y := fun y => by dsimp [f, g]; simp [← mul_assoc]
  have hginj : Function.Injective g := fun x y hxy => by have := congrArg f hxy; rwa [hfg, hfg] at this
  rcases h with ⟨a', ha', S', hS', T', hT', hne, hsum⟩
  rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
  have hsub : ∀ U' : Finset V210, U' ⊆ (B.image f).erase (f a) → U'.image g ⊆ B.erase a := by
    intro U' hU' x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hyE := hU' hy; rw [Finset.mem_erase] at hyE
    rcases Finset.mem_image.mp hyE.2 with ⟨z, hz, rfl⟩
    rw [hgf]; exact Finset.mem_erase.mpr ⟨fun hza => hyE.1 (by rw [hza]), hz⟩
  have hne' : S'.image g ≠ T'.image g := by
    intro heq; apply hne; ext y; constructor
    · intro hy; have : g y ∈ T'.image g := heq ▸ Finset.mem_image_of_mem g hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hgz⟩; rwa [hginj hgz] at hz
    · intro hy; have : g y ∈ S'.image g := heq.symm ▸ Finset.mem_image_of_mem g hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hgz⟩; rwa [hginj hgz] at hz
  have hsum_eq : ∀ U' : Finset V210,
      (∑ x ∈ U'.image g, (x - a)) = ((u⁻¹ : V210ˣ) : V210) * (∑ y ∈ U', (y - f a)) := by
    intro U'; rw [Finset.sum_image (fun x _ y _ hxy => hginj hxy), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp [f, g]; rw [mul_sub, ← mul_assoc]; simp; ring
  exact ⟨a, ha, S'.image g, hsub S' hS', T'.image g, hsub T' hT', hne', by rw [hsum_eq S', hsum_eq T', hsum]⟩

private lemma unit_scale_even210 (e : V210) (he0 : e ≠ 0) (heven : e.val % 2 = 0) :
    ∃ (u : V210ˣ) (d : ℕ), d ∈ ({1, 3, 5, 7, 15, 21, 35} : Finset ℕ) ∧
      (u : V210) * e = ((2 * d : ℕ) : V210) := by
  obtain ⟨g, hg_dvd, _, ⟨v, rfl⟩, he_eq⟩ := ZMod.eq_unit_mul_divisor e
  have hgv : e.val.gcd 210 = g := by
    have hmul : ((v : V210) * (g : V210)).val.gcd 210 = ((g : V210)).val.gcd 210 := by
      rw [ZMod.val_mul]
      have hmod : ((v : V210).val * (g : V210).val) % 210 ≡ (v : V210).val * (g : V210).val [MOD 210] := by
        simp [Nat.ModEq]
      rw [Nat.ModEq.gcd_eq hmod]
      exact Nat.Coprime.gcd_mul_left_cancel _ (ZMod.val_coe_unit_coprime v)
    rw [he_eq, hmul, ZMod.val_natCast]
    have hmod : g % 210 ≡ g [MOD 210] := by simp [Nat.ModEq]
    rw [Nat.ModEq.gcd_eq hmod, Nat.gcd_eq_left hg_dvd]
  have h2dvd : 2 ∣ g := by
    rw [← hgv]
    exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero heven) (by decide : 2 ∣ 210)
  have hglt : g < 210 := by
    have hle : g ≤ 210 := Nat.le_of_dvd (by decide) hg_dvd
    by_contra hge
    have hgeq : g = 210 := by omega
    apply he0
    rw [he_eq, hgeq, show ((210 : ℕ) : V210) = 0 by decide, mul_zero]
  rcases h2dvd with ⟨d, rfl⟩
  have hd_dvd : d ∣ 105 := by rcases hg_dvd with ⟨k, hk⟩; exact ⟨k, by linarith⟩
  have hd_lt : d < 105 := by omega
  have hd_mem : d ∈ ({1, 3, 5, 7, 15, 21, 35} : Finset ℕ) := by
    have hdiv : d ∈ Nat.divisors 105 := Nat.mem_divisors.mpr ⟨hd_dvd, by decide⟩
    have heq : Nat.divisors 105 = ({1, 3, 5, 7, 15, 21, 35, 105} : Finset ℕ) := by decide
    rw [heq] at hdiv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv ⊢
    omega
  refine ⟨v⁻¹, d, hd_mem, ?_⟩
  rw [he_eq, ← mul_assoc]
  simp


private def pool3 (e1 e2 : Nat) : List Nat :=
  allOdds.filter (fun y => nonUnit105 (sub210 y e1) && nonUnit105 (sub210 y e2))

private def pool4 (e1 e2 e3 : Nat) : List Nat :=
  allOdds.filter (fun y => nonUnit105 (sub210 y e1) && nonUnit105 (sub210 y e2) && nonUnit105 (sub210 y e3))

private def checkRec4 (r : Nat × Nat × Nat × List Nat) : Bool :=
  match r with
  | (e1, e2, e3, words) => checkRoot [0, e1, e2, e3] 4 (pool4 e1 e2 e3) words

private def checkRecList : List (Nat × Nat × Nat × List Nat) → Bool
  | [] => true
  | r :: rs => checkRec4 r && checkRecList rs

private def rChunk_0 : List (Nat × Nat × Nat × List Nat) := [
  (2, 4, 14, [0x22]),
  (2, 4, 30, [0x22]),
  (2, 4, 32, [0x22]),
  (2, 4, 34, [0x22]),
  (2, 4, 42, [0x22]),
  (2, 4, 44, [0x22]),
  (2, 4, 46, [0x22]),
  (2, 4, 60, [0x22]),
  (2, 4, 62, [0x22]),
  (2, 4, 64, [0x22]),
  (2, 4, 70, [0x22]),
  (2, 4, 72, [0x22]),
  (2, 4, 74, [0x22]),
  (2, 4, 84, [0x22]),
  (2, 4, 86, [0x22]),
  (2, 4, 88, [0x22]),
  (2, 4, 90, [0x22]),
  (2, 4, 92, [0x22]),
  (2, 4, 94, [0x22]),
  (2, 4, 100, [0x22]),
  (2, 4, 102, [0x22]),
  (2, 6, 8, [0x59]),
  (2, 6, 12, [0x53]),
  (2, 6, 14, [0xc30000]),
  (2, 6, 16, [0x6b]),
  (2, 6, 18, [0x160400004ae000014840000493000016842be856b0a8e00002c785350ab2155427685350a8e156429005210a4412b89110f970ab216002900000000000002c104ae00000000000000002da000000000000000000008e8000]),
  (2, 6, 20, [0xb12000027f8000000000000000000]),
  (2, 6, 22, [0x14d42a685350a9a14e428584bd0000000029d050b000000000000131000000000000000]),
  (2, 6, 24, [0xb0013fc24980000a42000027f923a1fd6000000004ae0000124c00000000afa163c289856b000000002ce05350a8e1564274857d0a6a15ac2a38556000012b827f8523096e14502ab00000b18000029104ff000000000000000023a00000000000000000000000000]),
  (2, 6, 26, [0xa2e12e829c0000000000000000000]),
  (2, 6, 30, [0x2c105a109b613b400000000b4e160c28584e7093e0000000058f0b38144c28f84e9091200002d0857f0a6a15ac2a384db09e600002c785350a3e15ac2c305140b0012e800004db0a46129427505860b0014802c604c00000000026d8000000000000000000000000000000000000000000000000, 0x2ab04db092600002c604ff09b646f090680000000000027f8493]),
  (2, 6, 32, [0x169c27085a70a6a15dc27085900a5215642b700000a6a15dc000000009c214349180fcf23c649a07e784b10000000000000000b5613840000000000000000c80000000000000000000]),
  (2, 6, 36, [0xa2e14a42a6855f0a1614040001214237247fc7f58f9723aa48dc7e08feb096e14d428f80000000000000004ff09da00007f5920d24443f588dc92f823763fac7cb91e3247248dc7e08feb0a4613242aa80000000000000000000000167c2768000000000000000000000000000000000000000000000000, 0x161827684930b02000026d84ed0b0012b827f84db0926000000005a10afa13b42888000000016702bf851309fe1564000057d0b1614d4000056b09da14502d38591]),
  (2, 6, 38, [0x26200000000000]),
  (2, 6, 42, [0x16842bf858b09fe136c2a3924a202200002c7844a0a6a000000004e90b04160c2ce85170a5215c42a684e70a1a00008ea8feb094a14d428f80000aaa000028a04db09d200007e511f80a4612b42ac85550a2815580000000000014142c78000000000000000000000000000000000000000000000000, 0x27f84e9092612b800004ed09d200002c004db09da124c29000000afa163c29a8511]),
  (2, 6, 44, [0x1674270859b0a2e151c29f04b10a3e15e4270859e000000000000168000000000000000]),
  (2, 6, 48, [0x9d214802ab04ed09d2124c000058f0b3814d428884a20b22167428b8529093e14802c5800009b613b42b5854d0b42112829a800009fe156400005220992147c27505590aaa000028284ed0b04148c25b855909d416182570000000014802ce0000000000000000000000000000000000000005b40000000, 0x514]),
  (2, 6, 50, [0xa5200000000000000000000000000]),
  (2, 6, 52, [0xa6a142c2a685390a9a142c29d04bd0a74000028585a9000000000000000000000000988000]),
  (2, 6, 54, [0x3fac9068000000000002c304e90b42124c275059c09fe14d4288857d089414d427f84db0a8e12b428f85210a8e156427f85560a46129425b85220000155827f857f00000000000016d000000000000000000004740000000]),
  (2, 6, 56, [0xa2e00000000000000000000000000]),
  (2, 6, 58, [0x4bf0a3e15340000131000000000000000]),
  (2, 6, 60, [0x124c00004db0b04168429084ff0b4215f424985560b4213fc26d85350a2200002c1859e0a16145c294849f0b1e162c275053509b613b42b5854d0a44129428f858c0ad6151c26d84f30b0c148c2c604c9094a000025705860a64136c2c580000000000008e8000000000000000000000000000000000, 0x559]),
  (2, 6, 62, [0x2d384e10a6a166c27f8517093e000029a84e10aee151c92d0fcf000014a40000559000016b025880000aee138428080000adc48c08f1900724d03f3c00004b10000000029f04e10b2000000000000000000000000000000000000000000]),
  (2, 6, 66, [0x148029a84ed09d200002ac84d50000145c294850b09ce153400005a01fd646ec8f1923a246e40a891b910e23f00000264851f000000002b584ed000000002c912f823c6405491b8feb0a46000025684c90000160800004ff09da16440000000000000000000000000000000000000000000000000000, 0x2a380000926000027685a10afa13a826d857d0b1e124c2c3057d09b613b429a85110afa15fc27505800a26147c22504b7]),
  (2, 6, 68, [0x9b6151c2af8000000000000000000]),
  (2, 6, 70, [0xab215e42910000000000000000000]),
  (2, 6, 72, [0x9fe144c28f858124983fac2528000089414d427480000000151c80991c91f9446ec7cb91e31fac496c9261000249846fc7eb1222000014d428f8000000000002748000000047247f591e3249848342918000000012b42aa85220000136c2c78000000000000000000000000000000000000000000000000, 0x56b0aaa124c27f84e90afa163c00004ed0b1e167024980000b1e13b427485350a22163c2c58000]),
  (2, 6, 74, [0xa46142c2d18000000000000000000]),
  (2, 6, 76, [0x94a145c2a38000000000000000000]),
  (2, 6, 78, [0x5590926136c275058f0b3813fc274859c0afe124c2d0859c09d213a829a8511096e155827f84db0a26147c29080000a6a12dc290058209fe156400005230a40000025705590aaa16042768000000000000b68000000000000000000000000000000000]),
  (2, 6, 80, [0x9da15c42ac8000000000000000000]),
  (2, 6, 82, [0xa1614e429a8535097a142c2a6853a000012f42858000000000000988000000000000000000]),
  (2, 6, 84, [0x9da00002ce057f09b616842bf858b092615f427f85140aac14d428884a50b0c136c27685130a3e148029904d50a2e14a4280850d094415340000535094a12dc27f84db0a8e00002c191c01f2e148c2910000000012dc2ac84ff0b1e00002ab00000000000008e8000000000000000000000000000000000, 0x13a82a38493]),
  (2, 6, 86, [0x25e84e90a5212c4270851f091214f828b859e0000151c00004b109c215642bc859b000000000000000000000000000000]),
  (2, 6, 90, [0xa42161829a85110986142c28685320a2e14a424f84c9000013b427485130a3e112824491c01f2e148825284ff09b600000000580000016042ab05350992129426d84ed0ad615342aa85a10a4600000000580094a12dc26d84f30b38162c2c30000000000000000000000000000000000000000000000000, 0x56b092615642d0857f0b1613b42be858b09d4124c2c784db]),
  (2, 6, 92, [0x9c2000029a84ff0a7c145c24f84b109c20000000059e097e14a42d600000000156429a84b109c215dc2a385a70b2049a0906900723aa3f3c8f1903a200e48c00000000096213842cd8000000000000000000000000000000000000000000000000]),
  (2, 6, 96, [0x894478c7cb902a241a47e000004c909da000000000000b0040a890680000b24142c2d00000000014082a685860a6a132427684e9000015642be8591246e47fc80a8fdd1fd6478c927901525f0148c000000009921294276857f00000000000000000000000000000000000000000000002da00000000000, 0x5470afa00002ac858f0000124c25b84ed000014d428884ad096e1450289851f]),
  (2, 6, 98, [0x16a82a38000000000000000000]),
  (2, 6, 100, [0x25f851f091214e428685770a9a00000000000000004c40000000]),
  (2, 6, 102, [0xad6163c00005470b38000024984a509d2000029a85110a4412942c605130a3e11288f18f971fac47e09110000095a14d40000000000013a82908535095a13a429100000a8e163c80811e323c640408df05230000000025684c90b1e162c0000000000000000000000000000000000000023a00000000000])
]

private def rChunk_1 : List (Nat × Nat × Nat × List Nat) := [
  (2, 6, 108, [0x54]),
  (2, 6, 110, [0x131000000000000000]),
  (2, 6, 112, [0x50b0a7414e429a84bd00001534000050b097a000029d0000000004740000000000004c40000000]),
  (2, 6, 114, [0xafa151c000058f0ab2000024984ed096e000029a8511000013b400005130a3e112800004ff094a15582c60521095c3fac92600000a6a147c25b80000000163c2a385230aac000027f84db096e1480000052200000000000000000000000000011d000000000000000]),
  (2, 6, 116, [0x2d000000aa0000]),
  (2, 6, 120, [0xab2129400000000a6a144427c84d50000143828b8529093e13fc27484b70000144c28f844a0912000026d84c9094a161828a058c09740000000053509fe136c25284b70b42160c2ce056b0a461618000058c09b613b425284bd0aaa16000000000000000000000000000000000000000000000000000000, 0x1684249858f0ad600002c004b70a8e16002900493]),
  (2, 6, 122, [0x962000029a84b90b60145c24f84e109620000000058c0b5814a42b700000000164029a84e10962169c2cd85770ab248c09268fcf23aa401c8f190821f9e49a0000000009c212c425b8000000000000000000000000000000000000000000000000]),
  (2, 6, 126, [0x23c63f048fc102a000013b425684c90000160800000000000142c28b85290b2414c800005830b22000029a84db09da1324252857d0afe00002a692f8249c3fac8ea901523c63f747f592370a4600002ab000009da163c2648559000000000000000000000000000000000000000000000000000000000000, 0x57d092612dc0000555000012942b58000095c124c2a384c90a40000029a851109b6160025284b70a26147c28a11bb]),
  (2, 6, 128, [0x2ac84bd0a521384258851f0912167828b853e0b42166c00004e1096216402ce8547000000000000000000000000000000]),
  (2, 6, 132, [0xad612b400000000a6a14442a685810986167828b8529093e13b400004c9094a144c28f844a091213fc274844a0a6a00002c0851400001684290053509da13a425684c90b1e16442c580000a4600002c305140b1e167025684cf096e15540000000000000000000000000000000000000000000000000000, 0x95c163c24984a5000015642aa84c9000015540000493]),
  (2, 6, 134, [0x14a42be8000000000000000000]),
  (2, 6, 138, [0x2d0859c0926132425705470ab212b425b85590aaa124c2c60559096e12b829a85110ab2000025684c90a26147c22504db0b04160029a84ae0a4200002be852300000000275059c0afe16082528559000005b40000000000000000000000000000000000000]),
  (2, 6, 140, [0xb1e16a42d78000000000000000000]),
  (2, 6, 142, [0x2c485a9092612e425e85710a9a12fc255854d0abe124c260854d095612f429a85110a9a000025f84b90a26147c22504f90a74112829a84bd0af600002cd8523000016ac28585a90b4614e826784bd000004c40000000000000000000000000000000000000]),
  (2, 6, 144, [0x2be857f092612b425b856b0a8e148825285470ab2124c0000547094a12dc29a85110a8e000029084ad0a26147c22504ed0a44112829a84b7000000002c785230000160427f857f0b16148826484b7000004740000000000000000000000000000000000000]),
  (2, 6, 146, [0x9d2145c2ce0000000000000000000]),
  (2, 6, 150, [0x992129429a85110b02153400004d50a2e14a424f856b0aaa12b800005130a3e112824485590b18112829a84a5096e16842c1859c241a488800004db0a3e16002d0857d094a12f400000000a46160027f84db0b16145000004ba095a12942c60000000000000000000000000000000000000000000000000, 0x2c7858b0926155825280000ad612b8264856b0a8e124c000056b]),
  (2, 6, 152, [0xaee12c429a85470972145c24f80000a6a12c42d3859b000014a425f85900afe15b827080000b4e12c425b80000b5649a08f18fcf2460401c00004e1000000002d804b10ab200000000000000000000000000000000000000000]),
  (2, 6, 156, [0xa8e00002570535099212942be857f241a405427c80000a2e14a4000059e0b2200002c911f820540000276851f000015f42c784c90a2800002cf9015247448dc81511e31fd6483497c10150a46000026d84ed000013a80000000099212f40000000000000000000000000000000000000000000000000000, 0x12dc00004930b0c132400000000a2812b4000056b0926000000004ad099214d4288902a249800002ac8000000012dc28f8580]),
  (2, 6, 158, [0x25b8000000000000000000]),
  (2, 6, 162, [0x155825b8000092612b80000559095a14d42889000205400002a380000000129425b85a10ad615542250535095a13242c7858b09fe14d428f80000b1e167025684b70a2840007cb91f824124040291800009da163c00000000a2800002568555000000000000000000000000000000000000000000000, 0x4a50000124c800102a000012b40000000]),
  (2, 6, 164, [0xab216b42bd0000000000000000000]),
  (2, 6, 168, [0x161825284b70a2813a82a385590a22405480000000ad6000000004a50afa00002ac844a0a6a12b42ce00000a9a143828b85290b0612c4000000009b614d428f84ae0afe148025285810a64148c2c0858f0b38000027505560000133c2ac8000000000000000000000000000b68000000000000000000, 0x13242900493]),
  (2, 6, 170, [0x2b70559097a00002bc84b10b20151c28b859b09861678270851f0b3a12b4258853e000000000000000000000000000000]),
  (2, 6, 172, [0xa9a14d425e8535000014e825e850b0b52000000004bd000000000000000026200000000000]),
  (2, 6, 174, [0x992129400005560ad6151c288850e000015342af84c3093e1558000055509d413242c7848924123f8000005470b0214d42d084b70000000027685350a3e00002c58522097e132425b90312372148c27f859c0afe000000000000b0c155825b80000000000000000000000000008e8000000000000000000, 0x4ad096e124c2900000]),
  (2, 6, 176, [0xa2e14a42588000000000000000000]),
  (2, 6, 180, [0x94a124c000058009921294000058609d415ac25280000a1c15c42a684d5093e161800005590aaa144c2ce04890aac15ac29085350b42129425e80000ab214d428f85a10b16163000004ad094a148c26d857f0b1616302c00000000016182528000000000000000000000005b40000000000000000000000, 0x522]),
  (2, 6, 182, [0x577096214f82a38517093e15dc29a85a7096212dc2ac85290b2012fc26a8000249a401c29a85a7000000002c604b1000049a080391e32460401c2708000000000002cf00000adc12c40000000000000000000000000000000000000]),
  (2, 6, 184, [0x54d0b5a12fc0000000026200000000000]),
  (2, 6, 186, [0x2054000000005560000132429085140a8e156428984b70b0c00002aa85350afa132400000000a9a145c29485910b4012c400005470a6a16842be80000000148426484bd246e40548f192f8202a148c276858b000000000000580000016482648000000000000000000000004740000000000000000000000, 0x13242498000000012b4264910e]),
  (2, 6, 188, [0xa8e168c0000000000000000000000]),
  (2, 6, 192, [0xa6a132400000000ad6151c2d0857d094a148028a05590a6a163c2ce04ad096e478c7cb856b0a6a15f42c780000000000027504ad24b6405492611e31f2e478c8de123a202048349208fcb20963e5c27f858f0000000000000000000163000004ad000000000000000000000000000000000000000000000, 0x4ad09263f2c80000000000000025680000b0413a82c00493000000002c30514]),
  (2, 6, 194, [0x5500000000]),
  (2, 6, 198, [0x4ea096e00002c1000009d444408df80000a44000000004b7000000002c005200ab2144400000000a2815ac2be858f0992163029005470ab216702bf84ea094a48dc7cb85140ab2163c2ce00000000160400004ea02da00000000000000000000000000000000000000000]),
  (2, 6, 200, [0x186000000000000000]),
  (2, 6, 202, [0x69]),
  (2, 6, 206, [0x65]),
  (2, 8, 10, [0x59]),
  (2, 8, 14, [0x63]),
  (2, 8, 18, [0x8598f42000000000000000000000000000000]),
  (2, 8, 20, [0x118828584e1000015f429a850b0afa14a42a685140a16166c2b605590adc000024c85290a2816002d204610a1614008de0fdd0ab214e02d20000000000002c084e1000000000000000000005b400000000000000003e8000]),
  (2, 8, 26, [0x4620a0013b4000059b0a6a14a42cd85290ad815b428005900aee15342c9050b093214a42b685140b00118428004e10a9a15b82c000000000160425d04ed000000000000000000004c400000000000000003e8000]),
  (2, 8, 28, [0x2ce05470aaa151c29100000a420000000011d000000000000000]),
  (2, 8, 30, [0x245050509c2165428b85290ab214a42a6855f0aac136c00000000320055000000000000000003e8000]),
  (2, 8, 32, [0x142c00000000b02141427085a7000016242cd850b09da164028b85290aee156428005910a46144c2b6056d0a16126429485470ab200002b7053809c213b425e80000b2415b82c000000a72142c2be800000000000000016d0000000000000000000000003e8000]),
  (2, 8, 36, [0xa46156424c8000000000000000000]),
  (2, 8, 38, [0x9e6162429c84ed0afa11ec00005900a00145c28905910a5214dc2a3854d09c215fc28985770aca156428004990a5215342b685860b2412e827685011fd63fe42bb80000b24000000005380a1614002cd80000000000000001310000000000000000000000003e8000]),
  (2, 8, 40, [0x14a429084f30000000008e8000032a000003e8000]),
  (2, 8, 42, [0x4f90b0600002c784db0a2e000029180000a9a136c2528559000014c800004db000000000000000000000000000000]),
  (2, 8, 44, [0xa70169c2cd847b0000142c27085170a24169c2bf85350a4614a424c857f0a5214dc2b8856c09da14042d185130000151c2a684e109da12648fc0f890a5215b02ac8000000015b82308501000012c42b680000a7c145000004ba0a0013842c800000000000000000000000000000000000000000003e8000, 0x2d08584]),
  (2, 8, 48, [0xa9a00002880000000000000000000]),
  (2, 8, 50, [0xb0a140027685120afa16a428584e10a5212642d185170a5214dc285850108c400002918513000015b02768501093247388e004bd000015dc2a684ba0b24142c000000023aa46e87e78feb249a13242a3855900000000000000009c213b42c880000000000000000000000000000000000000000003e8000, 0x9da00002c0050b0b4215f42c805a7]),
  (2, 8, 54, [0x3e8000]),
  (2, 8, 56, [0xa00166c2c8857d09c21404289059b0a0013b4294849908c214a429b85000ab215b492d0fd80000144c000050b0a02000024c852908c415b02b6850b0a00000000004b90a9a15b428105140adc13b42be857f0000000000000000000000000000000000000003e8000]),
  (2, 8, 60, [0x2c1859508f613fc26d85230a52145c29484e709b6157c0aa00000000000000000000000064003e8000]),
  (2, 8, 62, [0x16102c8057f09b613b42c085120a0a138429a85290932145c294853709c215342ac85230a26169028005590ada126400005810aee156428004e10adc000025584bd0ab200002c085920afa166c2d18000000000000000000000000000000000000005b403e8000]),
  (2, 8, 66, [0x15342d08000000000000000000]),
  (2, 8, 68, [0x16442d1847b0a02160028b851209da14d42918529093214a428584f909da15b02a685130a04136c270854d0ab2126429c85a40a8e153427084ed0b24169c2bb854d0b040000281050b0b3616400000000000000000000000000000000000000000004c403e8000]),
  (2, 8, 70, [0x4e90a42144829484ff09e615c4289852209d0151c24c85210000151c27405ad000012ac2a385b10a42163c2ce05af000000000000000032a000000000000000047403e8000]),
  (2, 8, 72, [0xb2000002c58000000000000000000])
]

private def rChunk_2 : List (Nat × Nat × Nat × List Nat) := [
  (2, 8, 74, [0x2d3857f0000142c2c080000a2415fc28085350a52126423085290a0014042bb856c097a144c28584ed0ad8153424c852908c400002b604ed0a02169c2be8000096212f42b6850b0a0016402c880000000000000000000000000000000000000000003e8000]),
  (2, 8, 78, [0x97215642c28000000000000000000]),
  (2, 8, 80, [0x2be85a30000140029c80000a24142c28105350a52126425e850b09c2140800005770970144c28005010aee15b024c8529097a000028585010a0415f42cd8538099215dc2ac850009c216442bf80000000000000000000000000000000000000000003e8000]),
  (2, 8, 84, [0xb0615fc29904db0a1a000028b84a50a46136c2748000200048340000000094a153426d8000000000000000000000000000000000]),
  (2, 8, 86, [0x14f82cd84610a2811ec27080000000145c2890500000014d42918529093212e029484ed0b54160000004620962142c27080000a7000002bb84990a5212e000005050a0015642b6859b0b20000025c84b10a8e153427084ed0afe168c2b700000000000000000000000000000000000000000003e8000, 0x584]),
  (2, 8, 90, [0x2ca858b08f6136c28685230a5214a426484e709b6157c00001900000000000001540000000003e8000]),
  (2, 8, 92, [0x5a70b0a15fc2c8000008c2000027685860a28000028904e10a7c15b829a852909321324291850009da000000005020a52135425884bd09c215342ac8591202a47e000000000b00132425e84ed0afa00002c90000000000000b680000000000000000000000000003e8000]),
  (2, 8, 96, [0x3e8000]),
  (2, 8, 98, [0x2c280000944164423085a408f6140400005140a2e144827685920a6a148c294849923803e2425c84e10a02000000000000b0014a4264850b09f213b42b6054d0afe40547e791d5205847fc0000000097212ac285857d0b36000000000000000000009880000000000000000000000000003e8000]),
  (2, 8, 100, [0x982118423d84f30a42148c2948195023a000000000000000000003e8000]),
  (2, 8, 102, [0x23d8000000000000000000]),
  (2, 8, 110, [0x64]),
  (2, 8, 112, [0x29105210a8e000008e8000000004c40000000]),
  (2, 8, 114, [0x8e8000]),
  (2, 8, 116, [0xada118400004bd0000000028904b8000014d429484990a0014a429b80000000118828584b1097a16080000000093214a428004ed097015f42cd856d0a7048907d2856e0b02142c27684bd0a9a000000000000000000000000000000000000000000000000003e8000]),
  (2, 8, 120, [0x4a50a4614a429484b1094a1654000015400000000000019002d0000003e8000]),
  (2, 8, 122, [0x156426080000970000000005120962000029a85290932138426a84bd0adc00002c085000a4612e029d00000000126429485050a0212c42cd85900ab215b42c904c00a0015f42bb84bd0b0014e0000000000000000000000000000000000016d0000000003e8000]),
  (2, 8, 126, [0x2a680000000129400000000a2e136c29184a50a640000000055609b6160c2528000000000000000000000000000000000]),
  (2, 8, 128, [0xa9a14e023d84b10000145c28904c90a6a148c294849909da12e02c30592097414e427084b10a7c145000005a7093214a42b704d5099216402c8854d0ab247fc7d291d51f9e3fac00004e10b08166c25885770000000000000000000000000000000000000000000000262000003e8000]),
  (2, 8, 130, [0x13542308547000000000000000023a065403e8000]),
  (2, 8, 132, [0x97a14d42918000000000000000000]),
  (2, 8, 134, [0xa8e15642b6000008c214e826480000b00000028904b9096e14e029a85290932140428b8529096200002b705a709da148c28984c9097a169c2be84990a5213e428085920b4e12f42bf856c0a9a00002c3050009da164026484b10ada00002c100000000000000000000000000000000000000000003e8000, 0x0]),
  (2, 8, 138, [0x3e8000]),
  (2, 8, 140, [0x25e8461000012e400000000a24000025e85350a5212642308529099212f42d3857d0a02144c25c84b80afa166c24c850b08c400002be84b8097a15dc2b6000009c215f42c884b9099215642b6853a0000000000000000000000000000000000000003e8000]),
  (2, 8, 142, [0xab215540000000000000000000000]),
  (2, 8, 146, [0x559097a14482b684b80a5212642308529097015f42cd85820a2612c42cd8590093214a4231059b096212e000005770b0213b42bf8582097215342ac800000000000000000000000000000016d0000000003e8000]),
  (2, 8, 148, [0x9c215fc2a38000000000000000000]),
  (2, 8, 150, [0x2a6855f08f6132425285230a52145c29484b1094a16540c800000000000000000000000055003e8000]),
  (2, 8, 152, [0x25885470ab2153425604b80a24156426a84b10a52126423085170a5212c42cd85900a04148c28984c90b20164424c858009f215f42d184ba000012f42a6800002da000000000000000000009880000000000003e8000]),
  (2, 8, 154, [0x5210a44151c0000000000004740000000]),
  (2, 8, 156, [0xa46144c2d68000000000000000000]),
  (2, 8, 160, [0x118429484c1023a000000001950000000003e8000]),
  (2, 8, 162, [0xa2e14dc2d68000000000000000000]),
  (2, 8, 164, [0x25c856c0ab215dc26484b80a2415b025c84b10a52126423085290a6e169c25e857f0000144c000057d097012f424c85290b4e166c2bf85820972000000005000b2015fc25d05920a2812c42bb856d0000000000000000000000000000000000000003e8000]),
  (2, 8, 168, [0x95a130c2a680000ab2129428b80000a4600002c184a5200047fc26d858f0000000000004a5000000000000000000000000000000]),
  (2, 8, 170, [0x151c28a04bd0a9a11ec00004b90962145c28905770000132425b84bd093212e829485370b1215f425c04bd0000144c00005840b3612c425c04990a5215f42c800000b4614e823084bd0adc13842c885a3000014e0000053a099212c42ac80000000000000000000000000000000000000000003e8000, 0x53e]),
  (2, 8, 174, [0xab2148c24c8000000000000000000]),
  (2, 8, 176, [0x8c412b025c056c0000151c2ac84c9097a00002b2856d0a6a14a424c856d0a2e14a429b859b096212e000005230a26169c2c804c90962126429485890b36164400000000b0012e025e9015244613b42c2857f000000000000502097213242a680000000000000000000000000000000000000000003e8000, 0x13242c30514]),
  (2, 8, 180, [0x55f0a2e14a429485830b2a1294000000002a806400c300000000000003e8000]),
  (2, 8, 182, [0x12e425b80000a2815c42a684b90adc151c2ac85350932156428b85290b4e1324258856d0a46144c2be84b90992126429485840b2015fc2810461096212e02be85a90b46000000005800b2412e425e8000000000000000000000005b400000000000000003e8000]),
  (2, 8, 188, [0x26104cf098616082b605590a2e16482a6853509aa12642a685290afa161425c84c90ab2169c2cd85a90b0412e424c85290b22168c000000008c21324258816d000000000000000000004c400000000000000003e8000]),
  (2, 8, 190, [0x98215ac2a385290b2013042d80000032a000008e80000000000003e8000]),
  (2, 8, 192, [0x2d000000000000]),
  (2, 8, 196, [0x5470b38148808e8000000000000000000]),
  (2, 8, 198, [0xb5e00000000000000000000000000]),
  (2, 8, 200, [0x69]),
  (2, 8, 204, [0x65]),
  (2, 10, 12, [0x59]),
  (2, 10, 16, [0xca8000]),
  (2, 10, 20, [0x53]),
  (2, 10, 22, [0x154000000000b40000]),
  (2, 10, 30, [0xb02136c24c85a10a6a14a427f858f0a4615342ac84ed0a4615642990556095c136c25b85140b3c148000004ae09da00000000000000005b40000000000000000348000]),
  (2, 10, 32, [0x29c04ba09da12882ca85230a8e129429185650a7c13840000000030c05500000000000000000348000]),
  (2, 10, 38, [0x89215b02a685230b0214e427c8000000004c40000000032a00000348000]),
  (2, 10, 40, [0x148427680000afa14d426d85a70b0a148c2a384e9099e148c2a3858609fe13b424384a50aaa155825704ff0b1e00000000000000004740000000000000000348000]),
  (2, 10, 42, [0x944160c2948000000000000000000]),
  (2, 10, 44, [0x143800005230b0814d427404930980148c2bc044a0b24148c2bc050e0892140029c04ac000014c82d505380a0016400000000000000000000000000000000348000]),
  (2, 10, 50, [0xafa13fc291857f0a4613fc27484b70ad6155427f84e9099215642c3000009b616140000000000005b40000000000000000348000]),
  (2, 10, 56, [0x1618286057e000015f828605230b361124291850c0894168c291844a000014300000000000000000000000000000000348000]),
  (2, 10, 58, [0x26200000000000]),
  (2, 10, 60, [0x4db0a2e148c291850509b615642c0854d0ab2136c2ab04b7091412b828a04ed0afe00000000000023a00000000000000005b40348000])
]

private def rChunk_3 : List (Nat × Nat × Nat × List Nat) := [
  (2, 10, 62, [0x2510595093215b827085170a461294291850009c215940aa0000000000000000000030c00000348000]),
  (2, 10, 68, [0x14e42a685ad000000000ca8000000004c40348000]),
  (2, 10, 70, [0xb4e13b429184bd09b6144c24984cf0a4613b42a38559000014842a384ed09d2168424384a50aaa13fc26d858f0b1600000000000000000000000000023a00000348000]),
  (2, 10, 72, [0x4b709c214a424384b10ab213840000000000000000000000]),
  (2, 10, 74, [0x6c]),
  (2, 10, 80, [0xafa15fc24c84ff09d2145c291858b09da14a42898493096e13fc27984e90ad6151c29184b7000013fc274844a0afa147c26484bd0ab2136c2768585089200000000000000000000000000000000000348000]),
  (2, 10, 82, [0x348000]),
  (2, 10, 84, [0x96214c82948000000000000000000]),
  (2, 10, 90, [0xb1e162c24c84db0aac145c29184ff0a6a14a428984930a46129428284db0ab2168428f84ad095612dc276858f0a280000000016d000000000000000000000000348000]),
  (2, 10, 92, [0x2ac85950932129427085170a4615b8291850009c215940000186000000000000154000000000348000]),
  (2, 10, 94, [0x90e12c42c90000000000000000000]),
  (2, 10, 98, [0x9da13042d7858509f214e42918195026200000000000000000000348000]),
  (2, 10, 100, [0x9e6161422484cf09da161829184b9096e14d428984930b24148c26484ed0a8e1564243851f000012942c7858509d40000000011d000000000000000000000000348000]),
  (2, 10, 102, [0x95a14a42898000000000000000000]),
  (2, 10, 110, [0x54]),
  (2, 10, 112, [0x90e147c2800000000000000000000]),
  (2, 10, 114, [0x143029c0000000000000000000]),
  (2, 10, 116, [0x97c0000291850c0a46000022505230a1812f82bf059e000000000000000000000000348000]),
  (2, 10, 120, [0x94a145c29184c90a52144c24984db0a6415582c085a10a46133c252858f0ad6156428f84e109da12dc2ac8520095c0000000000000000000000000002da00000348000]),
  (2, 10, 122, [0x25285650932156425885170a46128829184c9096216540000154000000000000186000000000348000]),
  (2, 10, 126, [0x32a00000000000]),
  (2, 10, 128, [0x26085ad0b12133c22485a90a9a166c25584bd098211240000000000000000000000026206540348000]),
  (2, 10, 130, [0x9e6132429184e1095a144c249800009da16182d0857d0982148c26485850afe151c243851f0b1e129425b85550a400000000000000000000000011d000000000348000]),
  (2, 10, 132, [0xab214a42498000000000000000000]),
  (2, 10, 134, [0x14e029185380a4600002870523089400002248578000000000000000000000000348000]),
  (2, 10, 136, [0x90e166c2248000000000000000000]),
  (2, 10, 140, [0x97212dc2aa8571095a12dc29184f30000129428984930a0a13a429184b70afa163c00004ff09d215f425b858b0ad6121c28f84db0b0a13242528559089200000000000000000000000000000000000348000]),
  (2, 10, 142, [0x547096214a424384e10b2012c40000000000000000000000]),
  (2, 10, 146, [0x12f829184490a4612f82bf0523089415f825f0000000000000000000000000000348000]),
  (2, 10, 150, [0x94a156424c8559094a145c2918555099212f428984930892148c26784a50b1e161428f84ed0b2215fc25684c9096e00000b68000000000000000000000000000348000]),
  (2, 10, 152, [0x2b705650932128825885170a46156429184c9096216540c3000000000000000000002a800000348000]),
  (2, 10, 156, [0xafc16a40000000000000000000000]),
  (2, 10, 160, [0xb2413242a384c10a8e132429180000ab214d425b849309e6112429184c90b0a15fc24384ff0b1e162c2ab04ad094a000008e8000000000000000000000000000348000]),
  (2, 10, 162, [0x2a806400000000]),
  (2, 10, 164, [0x5780980148c2248523098014e0291844a0a701300000000000000000000016d000000000348000]),
  (2, 10, 168, [0x15342948000000000000000000]),
  (2, 10, 170, [0x15ac25684b70a8e14d425284930aaa148c2be84b70b16148c2be857f095a132425b84db0b0a14802c30514099215640000000000000000000000000000000348000]),
  (2, 10, 172, [0x4c40000000]),
  (2, 10, 178, [0x195000000000000000]),
  (2, 10, 182, [0x56e0aca148c2ac85230b2a12c4000000002a806180b40000000000000348000]),
  (2, 10, 184, [0x90e000029c0000000000000000000]),
  (2, 10, 190, [0xb0c151c2cf05140ab212dc2c905470a46132425284f30a46161422484ea099205b400000000000000008e8000000000000348000]),
  (2, 10, 192, [0xa8e00002250000000000000000000]),
  (2, 10, 194, [0xa7015e029185780a4614382250523089400002870000000000000000000000000000348000]),
  (2, 10, 198, [0x69]),
  (2, 10, 200, [0x61]),
  (2, 10, 202, [0x65]),
  (2, 12, 14, [0x59]),
  (2, 12, 18, [0x13fc0000521089213b47eb0fde0000000000004ff0a2200002d4057d0a46151c26d80000a6a163c289855909fe124c2c785470a2614802c600000a4413fc7eb0fc1241a47e08dc91bb239c3f587f584b70aac148000000000000000000004ff0000000000000000000000000000000000000008e8000, 0x0]),
  (2, 12, 20, [0xb40000]),
  (2, 12, 22, [0x63]),
  (2, 12, 24, [0x53]),
  (2, 12, 26, [0x16802858000000000000000000]),
  (2, 12, 28, [0x3e8000]),
  (2, 12, 30, [0x2d085a809b614448ff91d500000000000057e0b1e148c27f84ed000011242d405350a6c15e02a384db0926160c25b85360ad615e02aa8514000013fc26d8fc11fd648c48e70fc10a2e120425285860aaa000029000000000000026d8000000000000000000000000000000000000000000000000, 0x4ba09fe160029904ae09b613a400005810000143026d80000000160427f850c0afa47fc8ea8000]),
  (2, 12, 32, [0xb5412e827684c00b48138424c80000000168828004e10000168829b05290ad8138425f05360ad815642b6858009c2145c258856d0adc16002d2000009c200000000000000000000000000000001f40000000]),
  (2, 12, 36, [0xa40160025704db00000000000050c09b615f800000000b5015f429b04ed000016842c7859c09fe143000004490afa14d429b056b0af0000024991e31f82163c29b00000ad600002aa84ae0a180000240856b0ab213a82ab000000001630257057d000000000000000000000000000000000000000000000, 0x27f8556]),
  (2, 12, 38, [0x154000000000000000]),
  (2, 12, 40, [0x1f40000000]),
  (2, 12, 42, [0xa02155800004ed0932000026d84490b06163c290057d0afc13842768511000016702c285170a46136c2a385a10a6a14d8294851309fe13b424984a50000144c2a685590000145026d84ed090212dc2ac85920a2800002c004ae0b0213b4000000000000000000000000000000000000002da000003e8000, 0x2990000]),
  (2, 12, 44, [0x14f8287856e000013842c20fc823aa000000000000a1613842c804b10000151c00004e1000000000000000000000000000000])
]

private def rChunk_4 : List (Nat × Nat × Nat × List Nat) := [
  (2, 12, 48, [0x26d85860aac145027f84ed0a4012b8000052009da167000005200afc13fc29b05110b50163c29a853609fe14300000585096e13a828980000ab213fc00004810a26151c25b85860000000027f858f00000000000016d000000000000000000000000000000]),
  (2, 12, 50, [0x186000000000000000]),
  (2, 12, 56, [0x4b70a6a142c0000000000001f40000000]),
  (2, 12, 58, [0x2d485390a9a000009880000000000003e8000]),
  (2, 12, 60, [0xa8e00002a684ed0aaa1618000000009b616842d404c10a4214302d4057d0a4014c825705a80a18136c29b05110b0612dc2c285350a6c136c0000578097215fc252858c0a2615e02a384db0000145c24085130ad612942aa85820000136c2c280000000000008e8000000000000000000000000000000000, 0x4f3]),
  (2, 12, 62, [0xa0a13b42d6800009c2168824c84ae0b4413842808536097c164429b052909c215b025684b10a2614082b604e10b24145c28984b10ab215b42c904e10b2200000000000000000000000000000001f40000000]),
  (2, 12, 66, [0x13fc00005a80afa000026d857d0afc15fc000057d09b6000029b05110afa16702c004ff0a4613a42c6058f095c14d429b051309da15ac24991e31f8212b429b00000a2615ac2bc000009d200002408513099215ac257055509d416842be8000000000000000000000000000000000000000000000000, 0x2a38000]),
  (2, 12, 68, [0x16782888000000000000000000]),
  (2, 12, 70, [0xc8016802a801f40000000]),
  (2, 12, 72, [0xa02169c2d1050c09da15f42bf04991fd63f6027f80000afc163c00000000b4215f800004ed000014d828884b70b0a13fc28604f30a460000000058b099212dc28980000b0413fc27680000902144c00004c90a9a1564291058109b615fc000000002da000000000000000000000000000000000003e8000, 0xaf01564000055f]),
  (2, 12, 78, [0x136c000057e0b1e1430276858f0b38162c2d404ff09da000029b05110b1e000028604db0a4600002908585096e14d427f851309d20000249924024d2000029b04be096e13fc28600000aaa00002408513095a000025b855909fe15f42c78000000000000000000000000000000000000000000000000, 0x2b58000]),
  (2, 12, 80, [0x94a145c2918000000000000000000]),
  (2, 12, 82, [0x9f215b42bf04db0b5a164024c85a80a0014040000536000014d825c00000a00153428b8513097212c42a685ad0b4600000000131000000000000000000001f40000000]),
  (2, 12, 84, [0x151c2aa85590b42163c2ce04db0b5016702c285560afa143028a04e90a6c1444252857f09b6000029180000a40000029b04a5097c143026d85470000120428984ae095a151c25b85a109da162c0000000023a000000000000000065400000000000000003e8000]),
  (2, 12, 90, [0x15e02a684ed0b50161427085590afa112428a0583096e136c00005360a22133c2c284b709da148c2750000097215fc25284db0a26000000004930a6412b829b04a509b614802bc05590b50145c2408513000012942a384db0b1e1614000000000000000000000000000000000016d000000000000000, 0x0]),
  (2, 12, 92, [0xae215642c804f90b44164424c84be09c216482810536095a12c427085290a261600257053609621400270856c0b44145c2898580099212c427085910b2400000000000000000000000000000001f40000000]),
  (2, 12, 96, [0xafe161891111ca095613fc0000000000014d82888591099213fc27685140a460000000059d095a000026d85360a26000027504930b24000029b04c90a260000276856b0b4215f47e0920d0a2e12042898000000015ac252857d0b3800002750000000000000000000000000000000000000000000000000, 0x29000000b0015ac2ac84f30a8e15f42c284ea0a9a13b42bf0000]),
  (2, 12, 100, [0x15f02d48539000014e429d054d000000000000131000001f40000000]),
  (2, 12, 102, [0xb42156424c85470b1e000000004a509da164829b05110afe129428b85230a4213a82c584c90a52144c00005810926163029b04e109da14882c005470ab2120428984b9099213fc27685850afe16080000000000000000000000000000000b6811d0000000003e8000]),
  (2, 12, 110, [0x145c0000000000000000000000]),
  (2, 12, 112, [0x64]),
  (2, 12, 114, [0x2be85470aaa12dc2c2858b095c132425f00000a6c144427f84c9096e148c28a00000892143025285130aac148424980000a6c13fc25f04b70b4215ac2a384810a2600002d084db0a8e15fc2c5852200000000000000000000000000011d000000000000000]),
  (2, 12, 116, [0xa2e00002858000000000000000000]),
  (2, 12, 120, [0x956163c2a385550a4000002a684ed094a000000005360a22141428604ed097c12dc2918586095c000022484db0a6a129428985140000124c00000000a6c143026d84a5097c16a02c785780a2e1204289858c0000136c2be84a50ab215540000000000000000000000000000000000000000000000000000, 0x2d08000000016a02b58583096e15e02c58555]),
  (2, 12, 122, [0xb5016402ac84be0ad815b424c84f90962000000005360980138425885290a261690000053609c2132425885a20ad8145c28985a40b5a1384258856d000000000000000000000000000000000001f40000000]),
  (2, 12, 124, [0x1f40000000]),
  (2, 12, 126, [0xaf000002aa85820000151c00005200000122829b051109b612b425284be0a2e148c000051409fe00002648536097a144c2c304ae0926000029b04db0a2614c82ab04a50afa16702b584810a2600002ab05a70afa13b42b584b7000012b800000000000000000000000000000000000000000000003e8000, 0xafa16142c180000a9a00002c7856b0ab212b824c84a5]),
  (2, 12, 128, [0x98612f42a38590096200002d004e709c212c428b80001f904754000000009c214f82588000000000000000000000000000000000]),
  (2, 12, 132, [0x130c2c880000a9a12942bf80000ab212642c284b70ab2112426080000af0132425b8580097414d8288855909d2148025285170a4612b82c3050c09da14d426485290a26148828a04930902144c000051409c213b42c784c90a8e1564000016d0000000000000000000000000000000000000003e8000, 0x2d0857e]),
  (2, 12, 134, [0xafc166c2a38000000000000000000]),
  (2, 12, 138, [0x2b58000097c12dc29b05110a9a13b42aa84c90b00148c00000000abe136c00005350a6c12dc257058609263f047f5921423fe4754000000009fe13b42898586099212dc00000000a2e120428984ea09fe163c2ce0000094a12dc0000000000000000000000000000000000000000000000000000, 0x5920b4215f82d385a80b1e15fc2678585096e151c0000591099212f80000559]),
  (2, 12, 140, [0xaa0000032001f40000000]),
  (2, 12, 142, [0xb12164000004cf097000002a685a90956153422484c10a1a153425584b80a6c14442a6850d0a72133c291853a0000157c28085350a6c12e025e85ad09261204289850b0b5a164000004b90ae215340000131000000000000000000005b400000000000000003e8000]),
  (2, 12, 144, [0x2be859c0000132425f05780a8e15fc2528547089200000000547094a12f829b05110a8e160829084c90a461488000055909d214d429b04be096e168424984810a2613fc2d0859c0b0a12b42b58547000004740000000000000000000000000000000000000]),
  (2, 12, 146, [0xb3812f40000000000000000000000]),
  (2, 12, 150, [0x15e02a38000000000002bc058c094a14d828885710af0156425684ae096e1600000054d09da155429a8536094a12f82d4049323fe4754000000009b613a428985a80afa12942ab00000a2e120428985a109b6161428a0000099212942aa8000000000000000000000000000000000000000000000000, 0x25e857d0b38160c25b85850b1612e42bf84a50ad615e02ce84ad]),
  (2, 12, 152, [0x95a12c42b600000ad812c429b04f90ada14d825885a20000138428985a20962000028b851309c2164400004b10ada00000000000000000000988000000001f40000000]),
  (2, 12, 154, [0x195023a000003e8000]),
  (2, 12, 156, [0xb1e000000004ad0aac00002b5858b099212dc2bc0555000015ac26480000a6c14442b58581000012b429184b70b42151c27505350a6c144c252857d092613fc29b00000a2615f42bf0000096e1558240851309b615f4275057f095c00002b58000000000000000000000000000000000000000000000000]),
  (2, 12, 162, [0x167425880000b02161800004be096e000027505820000132425c05110000151c2aa8000099e12f82d405780ab214d429b0529000015f8249850c09da000028985a20b1e132425f05140902144c2be84ed0b22000028a04ad09921564000000000000000000000002da000000000000000000003e8000, 0x252857f]),
  (2, 12, 164, [0x18602d000000000000]),
  (2, 12, 166, [0x1f40000000]),
  (2, 12, 170, [0x5a3097a16bc00004b10a8e15b800000000a2e12c427384e10000161000004b1000000000000000000000000000000]),
  (2, 12, 172, [0xa041534258854d0a6c14a425c05360b5a15f825c84b80b5a16402bf85020972153400000000000000009880000000000003e8000]),
  (2, 12, 174, [0x4c9097c00002c305220af0151c257056b0ab200002bf04490a8e14d429b04be0926156429b04ae0b4212b429004be090216842c7859c000000002568547000000000000000000005b408e8000000000000000000]),
  (2, 12, 176, [0xb1612e025e8000000000000000000]),
  (2, 12, 180, [0x23aa000000000000ad615e025285110b2400002ab00000ab2148c26484b70a6412b82bc05350a6c16a02be84a50926153427685360b4216a02c28000000013242529237237249a480011f80a2e120426d859c0b0a0000000000009d400002528000000000000000000000000000000000000000000000000, 0x591099212f825c857f094a160091f11d5000000000000586094a00000000520099214502a3923e]),
  (2, 12, 182, [0x12e425c00000b0012c424c84c00b2415b026484b1095c15b029b05290b4412c427c85360b4416402c885a40962145c27085910b4616902c00592096200000000000000000000000000000001f40000000]),
  (2, 12, 184, [0x2a6853a0a72000000001310000000003e8000]),
  (2, 12, 186, [0x25680000000000027504c90000160000000000ad614d829085140a8e000029184be089215ac2ac85360afa000025b85470a6c16a02be800009d4163000004810afa1614257000000001608275056b000000000000000000004740000000000000000000000]),
  (2, 12, 188, [0x151025f0000000000000000000]),
  (2, 12, 190, [0x1f40000000]),
  (2, 12, 192, [0x96e14382810000096200002c10000099212640000000095a112425584b70b18160000005140a9a132428885800b0c15e02a385170a4615f425285200a2814d42ac85290afc163c26484930af015642be857e0b2215fc0000581095a13240b680000000000000000000000000000000000000000003e8000, 0x2c584c9]),
  (2, 12, 194, [0x2a38000000000000000000]),
  (2, 12, 196, [0x69]),
  (2, 12, 198, [0x61]),
  (2, 12, 200, [0x65]),
  (2, 14, 16, [0x59]),
  (2, 14, 20, [0xb4414d42bb8000000015f42cd850009da00002be856c0a9a14dc2858500000014d429485130ada000028584ed0afa15b029b856e000011840000500097446fc7f592241fae48c08dd925a23c63f3c24685130a70000000000000000160400004e1000000000000000000000000000000000000000000000, 0x4610000126400000000a0013840000000]),
  (2, 14, 22, [0x348000]),
  (2, 14, 24, [0xa82151027f8000000000000000000])
]

private def rChunk_5 : List (Nat × Nat × Nat × List Nat) := [
  (2, 14, 26, [0x63]),
  (2, 14, 28, [0x53]),
  (2, 14, 30, [0x4db24643f0400000000000136c23085830a2e153429910581f82000000005a90a6e136c00004a50b5214dc2bc80000a18136c0000000000000000000000000005a00000000]),
  (2, 14, 32, [0xa2e148c2a384e80a7c00002cd857f0ad814dc28a04e1097e169c29a85290a261564280056e092614049068fcf096215fc29b8592000014e0000058209c200008fc0fcf239c3f747f5848d097015b400000000b480000000050b0a0013b40000000000000000000000000000000000000000001a40000000, 0xb00140024c8000000013842768000000015f829a8512000000002cd850b09c215342308584]),
  (2, 14, 34, [0x348000]),
  (2, 14, 36, [0xb5c124c29c0000000000000000000]),
  (2, 14, 38, [0x23085380932160025d05a70afa0000000050b0a6a13b42d385900a7415dc2a684e123fe3fac25e85350a5215b0000000000001640281054d0ab214e4230800009da47547d2848d0ad80000000056e0a701400000057e000000000000000026200000000000000000000000000]),
  (2, 14, 40, [0x6b]),
  (2, 14, 42, [0x13002d084db0b4e163c29184ed097a14d42b584db0926121c25285550b0013fc26d8000000000000000000000000000348000]),
  (2, 14, 44, [0xb4e140027085120a7013002d1050b0a6c13b42b612681f9e12f42c480000b460000285800009da15f425b85350a5215dc2a684e10b2400002648541097a14dc2c0856d08c2142c2768000091a121c25885590ada14500000580000013842cd8000000000000000000000000000000000000000000000000, 0x285850509da12e829f04e1093215b8245050b09da15f80000000]),
  (2, 14, 48, [0x90e16ac2860000000000000000000]),
  (2, 14, 50, [0x9321450280057d0b3600002d105a40a6a1448000057d0a00138400005771fae3e942be85910000000028004ed000015f829a85290a26142c00004ed0000164425c056c0a9a00002858500000014042468513000014082c904ba0b0213842d10590000000000000000000000000000000000000000000000, 0x230856e]),
  (2, 14, 56, [0xa6c140400004c30a2e13fc274054700003f587f591c01f9e3e942bf0000000015dc0000559000012c429485130a0013b40000493000012e42bb85390ab214002c904c10a0200009068fd8091a12f42ac80000a28000026d85a209da0000000000000000000000000000000000000000002da01a40000000, 0x5920afc164028104e109da14480000582]),
  (2, 14, 58, [0x348000]),
  (2, 14, 60, [0x4db0ab215e42bc800009b6000091911e5000016b400004db0000160c26180000a2e00002a684a50b1e16a400004db000016b02d48541094a14dc00004db0a6400000000000000000000000000000000000000000]),
  (2, 14, 62, [0x9da000000012381f9e161000005170a4600000000547096215fc000050b09c2153400005820b2014d429485130aee00002ac8493000015fc25885370ad8000023084e10a7c00002d3848d0a2612e0000056d0b24142c2d404ed0afc16440000000000000000000000000000000000000000001a40000000, 0x5000b24126400004e10b36160028a057e0a7014d428911bc254800002cd84e1]),
  (2, 14, 64, [0x348000]),
  (2, 14, 66, [0x154000000000000000]),
  (2, 14, 68, [0x28105900b22164827685350a24169c2c005360a7200002c805020a0014dc000054d099214a428584e10a9a000000005800a6e15dc2a684e10000169c2d1048d0ad812f42c1050b0a0015f82cd8000000000000000000000000000000000000004c40000000]),
  (2, 14, 70, [0xa42167000005ad09e614d428900000a4414d828685b10b38000028605370000151c26a852909fe13a02a38000000012fc29b857b0a8e13a0000050d0b5c123425584b70b4013fc286058a0b1e00000000000000000000b68000000000000000000023a01a40000000]),
  (2, 14, 72, [0xc30154000000000348000]),
  (2, 14, 74, [0xb4e16a0280053a0a6a144825e85890a1613b429b0538000013242c284bd0a161408276856c0b48164426a85350a52140000005a40a9a00002d18541099212f4000050b08c213b42d1057d091a121c28984b10970156428005020b3616402bf8000000000000000000000000000000000000000000000000, 0x9da151c2b684e10aca000024c850b0a0a13b42b70000]),
  (2, 14, 78, [0x90e16282ca8000000000000000000]),
  (2, 14, 80, [0x1fb049382be8500000014d800000000b2212e028004e10a6e15dc2b604b90a6a142c28984ed0ad800002b68fd7230048dc8ff91e50000000025c00000a0013b4000057d0afc3fac911902b1fba3f602468513000015b02c0800009c216400000000000000000000000000000000000000000000000000000, 0xa9a000024c85000afa16442bf84bd0000140429a8512]),
  (2, 14, 84, [0x4bd09b614d425c84a509b615ac2438513094a136c2c28000000004740000000000000000348000]),
  (2, 14, 86, [0xae2156427685470b4e12642ac84db0afc164828a057d096e138428105350a2415f825f05920a0214d800005800afe12b4258852909c214e02bb856c0000150425c8537097a15dc23085590b3612342438513099212c425e84e10b4416442d18000000000000b68000000000000000000000000000000000, 0x577]),
  (2, 14, 90, [0xaee000026d85590af216a4252858f09b6000000004610a4412f828b850f0b5616a425c84a509b614dc000054d2000479400005410000129426d80000b0615e40000000000000000000000000000000000000]),
  (2, 14, 94, [0x195000000000348000]),
  (2, 14, 96, [0x19002d000000000000]),
  (2, 14, 98, [0xaee156424c854d0b20140800004b109da164829a85120b20000029c85360a0400002d484a509e6148c00004ea000012e829c85370a001600230854d0000123428984b909921400276857e0b0a0000000000002da04c40000000000000000000000000001a40000000]),
  (2, 14, 100, [0xa1a16a82a3854709da1670291059c0a16000028680000000150425f85370a44151c000011d000000000000000000001a40000000]),
  (2, 14, 102, [0x57c0a4616c80000000000000000348000]),
  (2, 14, 110, [0x8c2153424c857d0b22000000004c9097a000029a85120a0012e000005360a2814087eb90150000140025c056e0a6e000000000000a28140027084b80aee15f42c8848d0a26160428584e1097a16400000000000000000988000000000000000000000000000000000]),
  (2, 14, 112, [0x54]),
  (2, 14, 114, [0x6400000000]),
  (2, 14, 116, [0x15dc2ac800009c212e029a85120ab2140429b05920974000025c84bd0a6e00002c0924f237448347e79230000014d425c0000000000002cd85810b241324280857d0aee15642bf848d0a26140026484b8097a168c000000000000000000000000000000000000002da00000000000]),
  (2, 14, 120, [0xb5a000025285770b5215e426d8559094a000000004610000000028b85320a1e15e42d804db094a14dc00005831f82479400005410000136c25280000a9a16a40000000000000000000000000000000000000]),
  (2, 14, 124, [0x1a40000000]),
  (2, 14, 126, [0x13cc25285350a0a13b425b84ae0980136c25285a10926121c28984db094a15642aa8000000000000000000000000000348000]),
  (2, 14, 128, [0xa8e12c429a85120a9a13e42c0053609741648803923023f040a87de05800000000000005370000169c91d11ce0000000027084b1097a169c2d100000a04150429d04b90b4e12f42c8054d0b461234243851309c215f8258856c000015b42c10000000000000000000000000000000131000000000000000, 0xafa12dc2bb85900958153429c04ed]),
  (2, 14, 130, [0x5470a1a000000004bf0a6e148429085220a1a16702a3800000000000000011d000001a40000000]),
  (2, 14, 132, [0xa4616b40000000000000000348000]),
  (2, 14, 134, [0xad8000000000000a6a14482768547099212f429b00000000142c28284ed099212c425e85a70b44000000005350a52144c25c05a20afa164429c05410a1613b428084c9097012f42d1854d091a121c28985140b44166c00004b10ab212e82c00000000000000000000000000000000000000000000000000, 0x25e85890b4815f825f04ba093213242c284bd0ada14e89228fbc]),
  (2, 14, 140, [0x205615b000004b80000000027384e9099e00002d085a81f9449382800000000012e02d1057d0000142c2768529000015f42bf049300003f747e400000a0014dc2be8461097000002b60000091a144c27085900992000025b80000ab214e80000000000000000000000000000000b68000000001a40000000, 0xb2212e00000577099212f42891015]),
  (2, 14, 142, [0xaa018602d000000348000]),
  (2, 14, 146, [0xb20000024c84b90aee15642b68000000012e029a85120aee156400004bd0b0400002ac85010972132429b857d0afc140029a85290a2612c42bf059b0afe401c8dd048d0a2616882bf00000000132425e8000000005b40000000000000000000000000000000000000]),
  (2, 14, 152, [0x2bf84b1000000002a680000a2448e48f28000000012c4000053809c2000000004b10afc166c2ac85350a52169c25e85900adc000027085370b36145025880000aee123428584ed0b2212e425d04b8097a15b40000000000000000ca8000000000000988000000001a40000000]),
  (2, 14, 154, [0x4f30aaa15f42708535096e124c24384ff095a129425b800000000000000011d000000000348000]),
  (2, 14, 156, [0xab214a42498000000000000000000]),
  (2, 14, 164, [0x2b600000a6a14482b7048a0000132425884bd0b4e13b42a3856d0b48160426484b8097a153427c85350a52144c2be853809701648285850509da16882bf053808c2132425e8000091a121c289859b0a7015fc0000514096215b02ac8000000000000000000000000000000000000000000000000, 0x2648585097a12e42d480000932168c25f84c9097a000080a91ce]),
  (2, 14, 168, [0x12e82b584a50ae2156429184b709e614d42d084a50926121c26d85850b0c13242528000000000000000000000000000348000]),
  (2, 14, 170, [0x970168880a8fa52460401c81591ed20204070815056c0000000000000000afa000025c04ed0a8e14d429485a70afc12c42c000000a001504000057d0b36164425c8000097012f48160fdc091a121c27085900b2214e00000592000012c40000000000000000000000000000000000000000000000000000, 0x164426a84b80afe12b425884990000000028a04b80a9a12e829f0577099212c425e8514095c15b00000536]),
  (2, 14, 172, [0x348000]),
  (2, 14, 174, [0x12f825b8000000000000000000]),
  (2, 14, 176, [0x23080000932000028100000a6a16482bb8559099215f42bb85590b02169c25880000ad814d429485a2000012c429c05590a0215f82c805800972164825c048d0b44169025d0502000013242b704bd000000000000000000000000b68000000000000000000]),
  (2, 14, 180, [0x16a425c84a5000016a800004a524d4400000005b10000000025285320000153428b8583097c477c80000000aee00002bc8537094a000026d85590af214dc2d480000a2012940000000000000000000000000000000000000]),
  (2, 14, 182, [0x29b04b10afc14342a385170a4616102528000238047fc8fc11bc200e3f7c8f31239200e000000000000b44166c00004b1000015dc2ac85290afa16402648000096e00008de901509c200002cd80000afe118400005ab096214e40b68000000000000000000000000000000000000001a40000000, 0x168c26484bd0000000025884b80a7014502a684c90a2448e48038000]),
  (2, 14, 184, [0x348000]),
  (2, 14, 186, [0xaee00002498000000000000000000]),
  (2, 14, 188, [0x8c2000024c80000b24000029a85800a7415342ac84bd097415342d3857d0992000028a05350a5215f800004c9097a15342d385900b2211842810580096248348f1848d0afc16080000000000012e42c9056c000000000000000000000000988000000000000000000]),
  (2, 14, 190, [0xa44151c28685470a4200002a3850d0b3812fc29080000000000008e8000000001a40000000])
]

private def rChunk_6 : List (Nat × Nat × Nat × List Nat) := [
  (2, 14, 194, [0x69]),
  (2, 14, 196, [0x61]),
  (2, 14, 198, [0x65]),
  (2, 16, 18, [0x59]),
  (2, 16, 28, [0x154000000000b40000]),
  (2, 16, 30, [0x63]),
  (2, 16, 36, [0x28b80000adc14a423084620926000000000000000000003e8000]),
  (2, 16, 40, [0xa2e00000000000000000000000000]),
  (2, 16, 42, [0x12c42948493000000000c80154000001f40000000]),
  (2, 16, 44, [0x5170a46151c294856c0ab2124c2a685590a28136c2768000000000000b680000000000003e8000]),
  (2, 16, 46, [0x6b]),
  (2, 16, 50, [0x2d60000000000000000000]),
  (2, 16, 56, [0x94a145c2918000000000000000000]),
  (2, 16, 58, [0x58609da15f826a85290a26153428b84b10a9a15b42c80000000004c40000000000001f40000000]),
  (2, 16, 60, [0x15c42a384c10000065408e80000000000003e8000]),
  (2, 16, 62, [0xa70144c2498000000000000000000]),
  (2, 16, 66, [0x28b84e7000012f428585b00926000000000000000000003e8000]),
  (2, 16, 70, [0x4cf0a46156428b84a509b6163c0000000000000000000000]),
  (2, 16, 72, [0x14142bf0590097c14002708529095a14a428985000a02145c26484b10ab213842c88000000000000000000000001f40000000]),
  (2, 16, 76, [0x6c]),
  (2, 16, 78, [0x5290aee118800000000000000003e8000]),
  (2, 16, 84, [0x1450276854d02a800000000000032001f40000000]),
  (2, 16, 86, [0x52309e6151c25c04e10ab2124c264854d09da16142bf8000000000000000000000005b403e8000]),
  (2, 16, 90, [0x8c414d829485290a2614802d685370a40154c00004610000000000000000000000003e8000]),
  (2, 16, 92, [0xa28144c2498000000000000000000]),
  (2, 16, 100, [0x4d50a6c14a42c304b109da153428b84b9096216402d18000000000000000000026201f40000000]),
  (2, 16, 102, [0xca8000023a01f40000000]),
  (2, 16, 110, [0x26200000000000]),
  (2, 16, 120, [0x8c414d829485290a2611842bb853700001624000048a0000000000000000000000003e8000]),
  (2, 16, 122, [0x144c2498000000000000000000]),
  (2, 16, 126, [0x32005a0000000002a801f40000000]),
  (2, 16, 128, [0x9e6130c2c2053709da1534245000002da000000000000262000003e8000]),
  (2, 16, 132, [0x27405200a5214e029485ad0a1c00000000000000001f40000000]),
  (2, 16, 136, [0xa2e142c25d0000000000000000000]),
  (2, 16, 140, [0x5050a46163c28b84db094a15640000000000000000000000]),
  (2, 16, 142, [0x4d50a9a156427c84c9096214a428b850009c216402588000026200000000000000001f40000000]),
  (2, 16, 144, [0x8e8000032a000003e8000]),
  (2, 16, 152, [0xa16144c2498000000000000000000]),
  (2, 16, 156, [0x12e426485290a2e148c26785850a52144c2bf04b80926138427685910992151c2ac80000000000000000000000000003e8000]),
  (2, 16, 166, [0xa2e160c2528000000000000000000]),
  (2, 16, 168, [0x139c2948493000000000aa0190000001f40000000]),
  (2, 16, 170, [0x5170a46130c29485a20962124c2768590097215c42a6800000000000000016d0000000003e8000]),
  (2, 16, 174, [0x5290980148000000000000000003e8000]),
  (2, 16, 182, [0xa9a16102498000000000000000000]),
  (2, 16, 186, [0x23a065403e8000]),
  (2, 16, 190, [0xa2e00000000000000000000000000]),
  (2, 16, 192, [0x69]),
  (2, 16, 196, [0x65]),
  (2, 18, 20, [0x59]),
  (2, 18, 24, [0x148428604ae0b0213fc28604ed000015f429a857809fe16a029b058f0a8e15fc256858f0a46151c28f855509fe12b89188feb0a8e162c28f80000000000029105a8000000000000000023a00000000000000000000348000]),
  (2, 18, 30, [0xb0611ec00005a80000136c28885170b4215f829a84ff0a4614a424980000b1e16702bf85470a9a136c276859c0a4615fc28f85140a64000028604db1f823e5c8ff91d5238048e47eb0fc1247c12942ac851f0000148000000000000000026d8000000000000000000000000000000000000000000348000, 0x9b6000028600000afa16042800449]),
  (2, 18, 36, [0x53]),
  (2, 18, 42, [0x13fc0000000095c136c2d084e9000015f427f858509da15f829b058509fe143028f84b70a4615ac28f855909fe000029484c30a041680299059e0a0013e42b584be096e1450000000009fe15f82a1000000000000000016d000000000000000000000000348000]),
  (2, 18, 44, [0x151c28a04ed000000000c3000002a800000348000]),
  (2, 18, 48, [0x9fe16842d4058f0b4213fc28604ed0a2215f42ce053509b6148c249858c0a6c0000286056b09da13a425f05230b16147c224850c089413b48f212610a52000026184a20000143828580000b1413242a384be0aaa00002ab05810b4213b42a10000000000000000000000000000000000000000000348000, 0x14302c104ed]),
  (2, 18, 58, [0xca8131000000000348000]),
  (2, 18, 60, [0x9b616a0000051409da15f4290053209f2160c286847b0000163c26d857f0a22145c2ce05360afe136c00000000a3e129429180000a3e151c2a684db000048e48e5133e23783f040000578094a000000005820000136c2ce00000000000008e8000000000000000000000000000348000]),
  (2, 18, 62, [0x53e0b08000000004e10b3a145c000059d09c2000028f84b10000147c28584e10af214a425585590b5800002d70590200e3f3c00004b1000016802bc84e1000015080000000000000000000000000000000000000]),
  (2, 18, 68, [0xab2157c27f8000000000000000000]),
  (2, 18, 70, [0xab213842be8000000000000000000]),
  (2, 18, 72, [0x15f42bf05a10afc13a400004ff0b02161400005110b38143029a80000a46124c25b853609fe0000276856b0a8e40a87eb00000a4612dc27f850c000011280000000099215ac25b855909fe136c2bf0585000000000000000000000000000000000000000348000])
]

private def rChunk_7 : List (Nat × Nat × Nat × List Nat) := [
  (2, 18, 74, [0x348000]),
  (2, 18, 78, [0xb5013a42c780000a181614276858b0a2200002bf84db0000148c24984be09fe143027680000a3e16042648523097c14302b584ed09d216847e08feb0a52135400004c30b020000000058a0a1a148000004c9097c12dc2d0857d09da15582a10000000000000000000000000000000000000000000348000, 0x13b42bf0000]),
  (2, 18, 80, [0xa8e14e82c48000000000000000000]),
  (2, 18, 84, [0x276859c0afe163c27500000a2212dc29a84e90a46124c25705800a3e136c2a385590a5213542c084c309ce13e429905800a3e151c25f05a80afc00002a100000000000008e800000000000000000002da00000348000]),
  (2, 18, 86, [0x151c26184ed000005500000000000006180348000]),
  (2, 18, 88, [0xa9a15502a10000000000000000000]),
  (2, 18, 90, [0xafa167000005140b060000286853208f6136c290857f0000144428b84ff089414d427505230a52124c252853609b6000027480000a3e15ac8000fc10000148c25284db0a40160800005a100000000256851f094a151c2a684db09da16702bf8000000000000000000000000000000000000000000348000, 0x2c7859c]),
  (2, 18, 92, [0x584089214f8270859d0000145c25884e10000144028f90071f9e000025884e10b40000000005290b3c12ac28285590b2016a4000051f0962142c27085790b3a15080000000000000000000000000000000000000]),
  (2, 18, 96, [0x57e089200002c0857f00001444286058b0000148c2498586096e13a4000051f0a4212b4291851f0b0015e02d40559000000002bc04a50ab2163c274858600000000000000000000000000016d000000000348000]),
  (2, 18, 102, [0xab200002c5855f0892128823d84b7000014502888517094a14d42ab05230a52124c8e70f8924123e8492384ff096e000000000000a3e000028a04ff096e13b4279856b0a8e15f8000051f09fe16842d384b70b3816140000000000000000000000000000000000000023a00000348000]),
  (2, 18, 110, [0x9c2151c2ac8000000000000000000]),
  (2, 18, 112, [0x286851f097e147c286854d0a5213242a980000b16000029c854d0a1a14e82a10000000000000000000000004c40000000]),
  (2, 18, 120, [0xa4000002a6859d0892000023d920d2498129400000000000144428b84c909d214d42c305230a52124c26d8536094a000028a05320a3e168480011ff0000148c26d84a509d20000000056b0b3800002ab051f09b615f42c184a5096e15fc0000000000000000000000000000000000000000000000348000, 0x59c0ab215fc2a3857f]),
  (2, 18, 122, [0x4bd0892000025885790000145c27084b1000014f828f8fcf200e000027084b10a20000000005290adc16b826a84ab0ab216c0000051f09c21610258859d0af215080000000000000000000000000000000000000]),
  (2, 18, 126, [0x15e02bf8559096e15642c000000ab212dc00005820a2213b425285350a44148c24984ad0a6c13a42c300000a3e16a029485320a16000027c84b1098616742c300000a3e15f42bf0578097c15642a10000000005b40000000000000000000000000000000348000]),
  (2, 18, 128, [0x13b42798547000006180000000000005500348000]),
  (2, 18, 138, [0xa8e162c2b5858b000000002648000097c148028884ad0b0014d42570523092613b429b04c9097c12dc2d0857d0a18148c27684c90b5012f8225058c0a521400251058a000014342ce84c30a1c000027f85a109da163c26484a5097c15542a10000000000000000000000000000000000000000000348000, 0x4be]),
  (2, 18, 140, [0xb1e12ac2a38000000000000000000]),
  (2, 18, 142, [0xb4615342a684ab000014e82af84cf0a6a12f424984bf0a6c143429c851f0b0800002d6851f0b361434256054d000004c40000000000006540000000000000000348000]),
  (2, 18, 144, [0x12b82c58547094a151c000055509621534224850e08f6151c25284ae0b00144428b8559099214d425b85230a52124c29105360b0012b825f04b80b5015f800005a10b50163c2ce00000a4415e02a38000023a00000000000000000000000000000000000348000]),
  (2, 18, 150, [0x12942bc0000000012dc2a385820000156425280000a2216302aa84c9097c12dc24980000a6c000025285200a3e161826d85230000147c2be84a5096e15fc00005a809b61670274857f0ad612940000000000000000000000032a00000000000000000000348000]),
  (2, 18, 156, [0x556097c12dc2bc00000ab2144429104ae0a6a148c24985590a6c12b4252857d0b1e000029184e90afc161825f05810b02136c2be8585095a13242bc0559000000000000000000000000b68000000000000348000]),
  (2, 18, 162, [0xa2812f825b84c90ad612f82ac856b0992000025b85110a8e12b429a84a50a46124c8de102a000014d800000000b4212dc2ce00000a4600002bf04ad0b0a15fc25b84ff0afa15f82c284ea0a2815582b584b7000000000000000000000000000000000000000348000]),
  (2, 18, 168, [0x132400004be0aac151c26484be095c156429a80000926000029b0555099212f800004ed0a46168428f84c9094a12f829484f90b14143425105320000130c2d0857e09da14802c58000099212f82a10000000000000000000000005b40000000000000000348000]),
  (2, 18, 170, [0xaa0190030c00000348000]),
  (2, 18, 174, [0x5860892129427500000a8e14442bc044a0ab2148c25b85470a6c13a8264858f0b0a000029185a80b38160029005210b5013b42c7857f09d412b400005470000000000000000000000008e8000000000000348000]),
  (2, 18, 176, [0x190000000000000000]),
  (2, 18, 182, [0x50f0a7c12f400000000962145c00000000af2161025880000af2147c000059d096214a42c805a90000167800004ab247e4700270851f0b3a00000000000096215640000000000000000000000000000000000000]),
  (2, 18, 188, [0x26200000000000]),
  (2, 18, 192, [0x61]),
  (2, 18, 194, [0x65]),
  (2, 20, 22, [0x59]),
  (2, 20, 30, [0x5550912136c2c604c00000136c00000000b4214d426d80000b4e16b82c7852309da16842c185350ad6144c26d8493094a12f42b585130aaa163027f84db099212ac2a3851f0a40000000004ff092600000000000000000000000000000000000000000]),
  (2, 20, 32, [0x270849900000000285859b0a2400002d385350a0013842a685a70a6a15dc29485130a28138425e859b0ad815fc2d1856d0b0012e425885770a2615642b68538000013840000fcf237413242bf85370ada000000000000a0012e824c8000000000000000000000000000000000000006400000000, 0x15b825d04ed]),
  (2, 20, 36, [0xc30000]),
  (2, 20, 42, [0xb5a16a026d85410a6c15e026d8523094a000000004db000000000c30000000000000000000]),
  (2, 20, 44, [0x97014d400005290a0015642c904930afa14d82bf856c0a16138400004f90a0214d425c05130a74164828585000b5414e0276851d096214dc2c905140b00160425705a709c2126428884ac0a3e15f0260048a000014e02bd04db092611ec0000000000000000000000000000000000000000000000000000, 0x56d09c2000000005000000126400005a20b3613842768fd71f9e14e000005350000000028091e61fae00002c200000a2e148c2a38000]),
  (2, 20, 48, [0xa46000027f8000000000000000000]),
  (2, 20, 50, [0xafa15fc2948513000013b42498feb23f048e47eb11e30afc00002bb85000ab2000000000000992144c2a685590a00145026d84ed0000147425e85590ada160425d050509c2160824c8511096e157c2aa8000095c13fc26d85a0092611ec0000000000000000000000000000000000000000005b40000000, 0x28a04ed093200002c805360a24160029a84e109da15b02d084ff0a2e148c2500547]),
  (2, 20, 56, [0xa2414082bf05350b4800002bb857e0a6a12e8285856c09da000091191ba1fba47907d2902d1f9e48e093104b10a6c00000000000000013b40000535000015b029c84ba0ada00002b705a7244a46f028e80000a9a000000005140a1616002be8499000000000000000000000000000000000000000000000, 0x140028a05a2097415b82bf0499000015f42708536]),
  (2, 20, 60, [0x9b613cc2aa85550a64136c2c005a10b06160026d858c094a12f429a858c09b6000029a8517094a15ac00004db0b42144429484c90a8e13a827f857d092600000000000023a00000000000000000000000000]),
  (2, 20, 62, [0xa1614e027685121f9e3fac2d3858400001384000000008c412c425b8535000014a4270854d0000166c2a084bd0b46142c2b604ed0000164829a8517096215dc2810000000013842d385a20a3a148c2648537097a140828585000afa13b424c8000000000000000000000000000000000000000000000000, 0x27084890ada15642c304ed0adc15b429f04e10000126428a0589]),
  (2, 20, 68, [0x285859b0932169c2c885360a2412f429a84ed0a0211882cd850b0a52144c000054d0b20140828004e10a9a00002b68535097a15b028584e10000168828a051d0a6e15342ac85000b2413b42b70499000000000000000000000000000000000004c40000000]),
  (2, 20, 70, [0xb1e13fc29485130984151c24991f824443f587e091e30b38000028604e80a8e000000000000a6a12dc2b884ff09d0000027685ae0b40147425585470aca14302d684e109e6148824c8511094a15342ac85000b42136c2768000092611ec0000000000000000000000000000000000000000004740000000, 0x27f858f0932000000005360a2412dc29a84f309d211882be84db0a2e148c250056b]),
  (2, 20, 72, [0x4b10a8e13840000000000000000b40000]),
  (2, 20, 74, [0x9c215b42bf05000b24164024c84bd0b3613b429b05120970140029a85800a7011882c805350a0014a428985010000132429b050b0a040000000054d0b0414d429c04b80aee14002ac80000b2415f428e8000096212e82c0856d0b4e14502cd8499000000000000000000000000000000000000000000000]),
  (2, 20, 76, [0xa5216a02ca8000000000000000000]),
  (2, 20, 80, [0x94a13fc27504f30a46128000011ce2474400091b920d000014d828005380000140400000000a6a132428984bd0b04000027685a10afc147425c8577000012f42d384e10b12164024c8511095a15ac25584b70a20136c2be859c092611ec0000000000000000b68000000000000000000000000000000000, 0x2a685a70b2415642768514093212e02c805390a6c14482be851409da00002c00462]),
  (2, 20, 82, [0xa2214a42528000000000000000000]),
  (2, 20, 90, [0x56b0a9a168426d84f30aaa161425284bd09b614d4000058f0a0a12dc2768523000016142ce84a509b6144c2b584930a6a145c00004a509b616842ac85550a2214a42c104c909fe15f427684e9092600000000000000000000000000000000000000000]),
  (2, 20, 92, [0xa8e169c27685a80ab2164027085840ada164424c850b09b6160428085360a2412c425b84e10a6a140800004620b2214f825884e10a52144c29c05770a6a145c00004b10a0013842a685a70ada14742918582099215dc28005590afa140824c8000000005b40000000000000000000000000000000000000, 0x577]),
  (2, 20, 98, [0x56c0afa160825e859b0b4812642588591000014d8289050b097a14d4000000008c447907d290072070488c000053609c2000000000000aee14d425c850b000012f42d3854d0b20496891b851d000014dc00000000afa13b42c88499000000000000131000000000000000000000000000000]),
  (2, 20, 100, [0x12dc2c784ea09fe12dc29a84ea0992136c28a0523000014d425684ff096e151c2be85110000147c25284ed0b1e124c0000000023a00000000000000000000000000]),
  (2, 20, 102, [0x94a145c2918000000000000000000]),
  (2, 20, 110, [0x932164025c05360a24132427685920a28118827f84a50a2e148c25004ea0afe132425e85130000160424985350a281384276856c0afa151c2ac851d0adc1400270854d097a15942b684990a22155828284db097c12dc2ac8555092611ec0000000000004c4000000000000000000000002da00000000000, 0x2768559]),
  (2, 20, 112, [0x9da12f829b05230a4414302a38529000014002a6847b0000000008e8000000000000000000]),
  (2, 20, 114, [0x1280294851f0a8e14e00000000000000000000000]),
  (2, 20, 116, [0x64]),
  (2, 20, 118, [0xa52153423d8000000000000000000]),
  (2, 20, 120, [0x5a10b0615ac25284bd0b0a155426d84f3094a14d42c30559099e13b425b8523095c155425c84db094a144c2d084930a6a145c2c304db094a15ac2c785850a2214a428a04ff0992151c25b857f092600000000000000000000000000000000000000000]),
  (2, 20, 126, [0x2ac84a50a6c13e400005170940150426d84a50b50160c291800009b612942a68000000000000000000000000000000000])
]

private def rChunk_8 : List (Nat × Nat × Nat × List Nat) := [
  (2, 20, 128, [0x99e145c29184a00000142c29a8529097a169c2d104930ada138425884b80b4416042c205770a6a142c27685a2097012f42b8854d097414742c904e109da12c400005470ab2160024c85110b62136c27c84ac095615342af848a092611ec0000000000000000000000000000000000000026200000000000, 0x59b097a12642c884b10a6c14482a685010000000023104e7]),
  (2, 20, 130, [0x151c27484ae09b61324291851409fe14d425b85ae092614d427f85ae096e15ac2a385110b0c13b425285470ab2124c0000000000000000000000023a00000000000]),
  (2, 20, 132, [0x6400000000]),
  (2, 20, 134, [0xb2012e000004ed0ab212f4289124d237600000000535000011882800535000012e02d100000a1614d826480000b0215f400005350a00144c000059b097000002a6851d0b02169c0000577096200002ac849900000000000000000000000000016d000000000000000]),
  (2, 20, 138, [0xa3a148c0000000000000000000000]),
  (2, 20, 140, [0xa4612802d0855909da13242948513000015f424991bb239c47548e00fa5202a400090691ff0a0014d80000000000015f42bf00000000147400004e10afa166c2c88577095612f400005110b02136c2c1858f000015ac25284b7000011ec000000002da00000000000000000000000000000000000000000, 0x25885910a9a13242bf8559093215b000004b80a6c144827684c90a6a12f42c104620a8e13a42528517]),
  (2, 20, 146, [0xaee151c264856d097a14482b60582000014d425c000008c4140827c8535000014a4289857d0afc15642a084ed0a70132425884bd0a72164429a85170a04144c2d1057e096212e82b600000a3a148c285853709da164026480000a9a12f424c8000000000000000000000000000000000000000000000000, 0xafc12242b7059b097c12f42d1856e095815b00000499]),
  (2, 20, 150, [0x4a5097a16142c2859d094a16302b5854d0b1812942c004ed0b3e156425704b70b5c136c27985350b0012942c304930a6a145c26d85a10b0c12942ab056b0a2214a427f857d09d213242b58547092600000000000000000000000000000000000000000]),
  (2, 20, 152, [0xb22000025880000a0212282a680000a2415dc2a380000962000029c11f8205413840000535000012c425e80000b4813e429b04b90b4412e025e80000a6a145c27085a70000145025885770ad8147429185000afa00002b704c90000153424c8000000000000000000000000000988000000000000000000, 0x12c425b8591]),
  (2, 20, 156, [0x4f300001300285857e0000151c0000000000000000000000]),
  (2, 20, 162, [0xab214a42498000000000000000000]),
  (2, 20, 168, [0x2bb8578094a14842a685170b06156429b05a8094a12e029184db0000000029904a5000000000000000000000000000000]),
  (2, 20, 170, [0x9da15642c085290b20160025b902e202a3fac8de1015000014d800005a20962000025f00000ab213b42be84ba0a7413242c3051409701474270859b0b00164825c84c00aee12c425e851109b6163c245057c095a14502b584ac096e11ec0000000000000000000000000000000b68000000000000000000, 0x2c884b1000000002b60000096214502c104c90000118827485470000133c2500000]),
  (2, 20, 176, [0x12e42d184bd0a0400002b604990b2415dc26485590a2412e82b60535000000002be856c0a6a1408294857e0962000027685590b4e160429c8582096214e080391bf241a478c9118535000015f82cd85020afe0000000000002da00000000000000000000000000000000000000000]),
  (2, 20, 182, [0xa70000028a054d0a6c1448000053e0aee14d426484b1097a15dc2a385350b4e14a42898582096215b02a085360b4415f42cd85910b4812f427085170b4e144c2c805910972000025885920a3a148c2be85370b2215fc00005020992145024c8000000000000000000000000000000000000000000000000, 0xb221224258800009aa000025c0000095a00002588499]),
  (2, 20, 188, [0x69]),
  (2, 20, 190, [0x61]),
  (2, 22, 24, [0x59]),
  (2, 22, 30, [0x28b854d09da14a42af84db092615642ab048a0a0a13840aa000000000000000007d000000000c80000]),
  (2, 22, 32, [0xa70138427685ad0b2015b029485a80a2e148c2a384f30afc14a4289855909c2124c26485590ada15b82c0850509c200000000000000001f40000000000005b40000000]),
  (2, 22, 36, [0x15f4231050b0b14145c2ce84ad097a14a42308000092614a425e85aa0a1616842be800000000000000007d000000000000000]),
  (2, 22, 42, [0x63]),
  (2, 22, 50, [0xa9a156426d8000000000000000000]),
  (2, 22, 62, [0xab215b424c850009c215b82c004a50986145c2918000099212c4294856c08c2124c2890529096212e02ac85840b200000000000002da01f40000000000000000000000]),
  (2, 22, 64, [0x6b]),
  (2, 22, 70, [0x58f0a46156428b854d0b0613e40000000000000000000000]),
  (2, 22, 72, [0x9c213b424c85590b5a15f82c804b10970140027085290b2215fc29485130a0016b428b85230ae2151c261858409d21448294856c0a9a12e02bf050108f600000000000000001f40000000000000000000000]),
  (2, 22, 82, [0xa9a156424c84e109da164828a04b9099214a428004610a2e148c26784a50a8e16142890529099212c42a6859108f600000000000026201f40000000000000000000000]),
  (2, 22, 84, [0x27404c1098412b4294850c08c2144826a84ac0a8e11840000000023a01f40000000000006540000000]),
  (2, 22, 86, [0x958164028a0000000000000000000]),
  (2, 22, 92, [0xa9a15642c884c9096213b429485850b52148c27985470afe168c25c04e10ab2124c28905290ad812c42c8000008c200000000000000001f4000000002da00000000000]),
  (2, 22, 96, [0xa1612f429480000a1612f42be85290b54142c231046100000000000007d000000000000000]),
  (2, 22, 102, [0x16b42a6849909da15f82b680000b22140025c056e0a52164825c852909c212e02bf05120a5212e426485ad0a0215fc0000000000001f40000000000000000000000]),
  (2, 22, 112, [0x97015342bf84b90992140429485a30b2412c4276854d0a2e148c28604cf0b0a000028905290b5a13242c8846108f600000000000000001f40000000026200000000000]),
  (2, 22, 114, [0xa46164429d05290982118423d800000000000000007d032a04740000000]),
  (2, 22, 120, [0x52309c2156429484db0abe11ec0000000032005a0000007d000005500000000]),
  (2, 22, 126, [0x57d0ad6126400004bd0b54000091b8fa5000000002310000097a128828585290a26118400005120a52142c231057d097a11840000000000001f40000000000000000000000]),
  (2, 22, 128, [0x9b615642aa8000000000000000000]),
  (2, 22, 140, [0x5590a46163c28b85830a9a130c0000000000000000000000]),
  (2, 22, 142, [0x96212e024c85900b2215342ac84e109da132425885290a2e148c2d4058409e6151c28905290b4415f8276854d08f600000000131000001f40000000000000000000000]),
  (2, 22, 148, [0x6c]),
  (2, 22, 150, [0x26d85290926148c27085470ab214a426d854d0abe11ec0000000000000000aa007d032000000000000]),
  (2, 22, 162, [0x99212c424c85910afe12e02a684ed0a0212e426485290a8e159428b8523099e16142ac856d0a52144c2bf04b809261448294857e0b2014042b604ac097000000000000000001f40000000000000000000000]),
  (2, 22, 170, [0xa0215c42a68000000000000000000]),
  (2, 22, 180, [0x5170b0612dc2948595094a124c0c8018600000000000007d000000000aa0000]),
  (2, 22, 182, [0x972132424c857f0b4612c425c05010adc15642d105290ae2151c28b85230b08130c2a685590a52144c2c804b1092605b40000000000001f40000000000000000000000]),
  (2, 22, 190, [0x65]),
  (2, 24, 30, [0x163025704db0000000025704ed000014d429b050c0b0a1684000058f0a4613fc28f85350b0a148c2ac85140000136c2a105290a9a14c82cf0500000013e42b584b70ab2155829000000b02136c24c800000000000000000000d200000000000000005b40000000]),
  (2, 24, 38, [0xab200002a18000000000000000000]),
  (2, 24, 42, [0xa2812b4290850c0b0416842c004ff09b616a0256850e0b4e142c2800000093e168400005350b1e000026d84f3000015f82ce044a0a4615fc25f851f094a12f82b585230b16161825d04db000014782918513097c14502aa80000b0216842bf000000000000000000000d200000000000000000000000000, 0x559]),
  (2, 24, 48, [0x53]),
  (2, 24, 66, [0x894161800005550a4415f428604db09da15f8000057d095c14d429b000009da155825b852009fe148c2c5851f0992000025f04b709fe143027685550a84145c29480000000142c2c905a70b1414782918578000012dc2ac85140afa167024c800000000000000000000d200000000000000000000000000, 0x547]),
  (2, 24, 70, [0x6b]),
  (2, 24, 72, [0x4ed089416082ac85a10afa15f89068feb000016a02bf0000000015f82c785350a6c13b400004a5097c13fc28605230000151c8f19238249849a47cb853500000000291850c000000002d0851e0a4615ac2bc04be096e136c2bf044900000000000000000d200000000000000000000000000]),
  (2, 24, 84, [0x15e02a38559000013b4274858609b613a82c3058f0000142c2c9050209f2000024f84a509fe136c29b058b0b00130029a84c9094a148c22484db09e6168428f05230a2613242a38581098215f82c2800000000474000000000d200000000000000000000000000]),
  (2, 24, 92, [0x25885230944145c25c04f30b08148c25885590b2a1264000000002a800000000069000006180000000]),
  (2, 24, 94, [0xa8412f82a38000000000000000000]),
  (2, 24, 110, [0x348000]),
  (2, 24, 114, [0x15f42a385590afc163c2c284ea09d013e42808592093e16142aa85350b18145024504ff0992129429185810982168429a85860a2813b400000000afc151c28f05230a26132426d84f3096e1614224800000000000000000000d20000000011d000000000000000]),
  (2, 24, 116, [0xa26151c24c8000000000000000000]),
  (2, 24, 120, [0x16842c084ae0ad6163c2c285590af012dc2ac8520095c15642bf85350a6c00002c1050c09b613b425285230a2816a02a105170a5214c827c84b10a1a153428f05230a26155826d84c9097c156424c8000000005b4000000000d200000000000000000000000000])
]

private def rChunk_9 : List (Nat × Nat × Nat × List Nat) := [
  (2, 24, 122, [0x27085230adc145c27684c30a8e148c27084a50aca12640000000030c00000000069000005500000000]),
  (2, 24, 126, [0x9d212dc0000580094a12f82c005590b1613542cf050e0986000024f84db0992129429b05220b0c12e87f0123a0afe1554000044a096e0000000051f0a6a13fc26d85230892129425e856b0b381478291851309fe15f42bf04ac0b0a12dc2aa800000000000000000000d200000000000000000000000000, 0x16a02be858f]),
  (2, 24, 128, [0x2a38000093e138425880000a7c14d427084b1096e15dc2a105290b5c150c2bc0559000000000000000000000000000000]),
  (2, 24, 132, [0x57e0ad6129425f0000095c163c00000000afe155425684ed0a6a129400000000ab2162c000044a0a4612dc28f85350a1812b429185a10b50163c2bc051e0a4613fc2d0857e0000151c25f058b00000000000000000d200000000000000000000000000]),
  (2, 24, 138, [0x25b844a0b18163c2b585470afe16702bc057f000016002bf85590a6a14d825b84ae09b612b426484e90a4612f82be85350a40000029185a8000016702b5851e0a4616842d404ad09da12942bf844900000000000000000d200000000000000000000000000]),
  (2, 24, 142, [0x5890a7215ec2c804490b52153429d04ab097a00002d8854d0b4614d429b04b8097a147829185130b5c13e42cd84ac000004c40ca800000d200000000000000000000000000]),
  (2, 24, 144, [0x15f429080000b3816142bf85470aac129425b80000b04000026a84b10000130824f85470b1614d429b04be096e169c00004ed09d2132429184ae0b2415f828f05230b501618276858f099e16302a38000023a0000000000000d200000000000000000000000000]),
  (2, 24, 150, [0x15f82c78585099212b825f04b709da12b42648536097c162c2ac85550b02148028f853509b613b429184c9097c155828585170a5213e42c505910986153428f05230a26136c2ce0578094a156424c800000000000000000000d200000b68000000000000000000]),
  (2, 24, 152, [0x2708523094a145c27685430a8e148c270856e0aca12640000000000005500000069030c00000000000]),
  (2, 24, 162, [0x4a5097c00002c285140ad612f82bc05470ab214d825284ed09d412b425705230b1e15642c605820a4615f82c084be0a3c148c2be857e09d413242bc04be00000000000000000d205b40000000000000000000000]),
  (2, 24, 164, [0xa8400002a18000000000000000000]),
  (2, 24, 170, [0x25f8547093e15dc29a84b1096e13842d38000000012c42ac85290b2013542d48578000000000000000000000000000000]),
  (2, 24, 174, [0x16702c2857f095a160800004a50000130800004d5093e13a42ab05350a6c16a025c05780a8e15642908000000012dc29a84ed0b50148c2c784cf0a40161827f85230a2613b425705920b1613242a3800000000000000000000d2000008e8000000000000000000]),
  (2, 24, 182, [0x5650a4612942918595094412c40c30168000000000000069000000000aa0000]),
  (2, 24, 188, [0x65]),
  (2, 30, 32, [0x59]),
  (2, 30, 42, [0x92600002c005560b42124c2aa850c09b6000029a85200b5015f42bf04930a2216a00000536000015ac26d8547096e15f82c7859c0000148c24984ed094a16702bc00000b0c144c28a04db09261324240857f0b0c145028f855609fe16a02498000000000000000000000000000000000030c00000000000, 0x0]),
  (2, 30, 44, [0x124c000053b0962145c2b605290a2614c428804e1000047787e491bb1f9e3e248ea8fd71f2e3e948e0123f23cc3ef07cb84810b36000025e8000000000002d500000926000028884c90a46153425c05370a3e00002800000093214d40000000000000000000000000000000000000000000000000000, 0x4e709c213e40000559092613b4000056d0912138424c85aa0aaa14e026d849308f614e02d6857a09fe000024f8493000016882c205360a001384274044a1f9e3e247eb8f971f4a47907e08fcf1fd648fc8f30fbc1f2e3fc82bd0589000000000000000]),
  (2, 30, 46, [0xa9a145023d8000000000000000000]),
  (2, 30, 48, [0x926000025705200b0414d42ab05200afc000024985110a4015f429b04ff09b615ac27684be0000167000005780a46124c2568fc11f2e48dc8e5123a0a6c00002b585780000144c00000000926147824085470000000028f85800b4214802498000000000000000195000000000000000000000000000000, 0x26d84930aaa13fc2c005a8]),
  (2, 30, 50, [0x58b092612e428a05a1097e124c2d0857d0a76163c24984b70b181414257056b0a8e15f42c785170b0a15fc24984ed0902161425e857f0b16145026d84930a22148c2a685130a3e13fc2d084db09da00000000000000000000000000000000000000000]),
  (2, 30, 58, [0x63]),
  (2, 30, 60, [0x53]),
  (2, 30, 62, [0xa52124c2a384b10a76130c28b85050a5213842a384930ab214ec2588517098614a4282854709c2156424985550902145c25885290986151c282855909c2155424985840a2e120429484b10a8e130c2ac85050aaa13842c204930a7600000000000000000000000000000000000000000000000000000000, 0x151c249855909c2156424985550ab213842aa84930b0814142aa84e10b08124c29d85550a0a1610270853b0926145c26185840a0a14ec2708517092614a42c204c30a76141428b84e1]),
  (2, 30, 68, [0x2af849308f612dc29d85110a2e12042b885470a9a136c000019002d000000000000000004c40000000]),
  (2, 30, 70, [0xaaa1604249857d09b613b427484b10a2e14a4298854d090215ac2a385590b4213cc28884a5096e16b826d85830a6a0000000016d000000000000000000004740000000]),
  (2, 30, 72, [0x138400004ed0ad612942ce00000a2e000029184930a8e496c7cb923824d23e5c2648000000014a40000513000013b4249925b1f2e144824380000962000025c000009c2161024c851e090200002560000097c16a026d857e092611ec000000000000000000000000000000000000002da00000000000, 0xa9a000000000000b50124c00005590000000024c8535096e15f82ce053b092614442bf04b7]),
  (2, 30, 74, [0x2a384930000156400004930000162400005aa092600002cd85aa0a7015e824984810b3c14e02bd00000000124c28b851e0a5214c425f05390af614ec0000000000000000000000000000000000000]),
  (2, 30, 76, [0xca8000]),
  (2, 30, 78, [0xa2212b827f853609b613b400004e90a28000000005800a40148c249858c0b2a14ec26185170a520000298854d0a1c14d82c004ae0a4015e028980000b42124c29111de1f2e47548e50f970a3c12042b585780000147c000057d000000002498000000000000000000000000000000000000000000000000, 0x4ed0926156426d80000afc124c2d080000000148829a84ff000016700000493]),
  (2, 30, 80, [0x4e709f214042d0857d092614ec2be858f0b0a145c24984a5096e000027980000ad6163c2c2857f0a52162c2498547090215fc2c584bd0000168427684930a22148c289854d09fe136c2be84ed0a6a00000000000000000000000000000000000000000]),
  (2, 30, 82, [0x29d85710a9a14442a385590932145c2a6855f092611ec0000000000004c40000000032005a00000000]),
  (2, 30, 84, [0x15e0274854d0b421564279858609b600002c185550a6a15f42aa84e10a28124c28884a50a1812e026d85800000148029b05210a2e12942b584db0a8e16a028f04810a5213242a384ff0ab215f82498000000004740000000000000000b68000000000000000000]),
  (2, 30, 90, [0xae2130c25b854d09da00002af84930b2a144428904870a460000267856b0956154c2a384bd0ab20000279858f093214d428b851e090214a400004c90ae212942a3854d096e157c00004ed0b2a124c29d847b000000000000000000000000000000000000000000000000000000000000000000000000000, 0x210614880000000000014d80000000000000000000000089416542ce04a50a7612f825b851709da148c29484930ae2000026480000a7612940000517096e14a427c84ed0ae2124c2c0854d0a7614d826485170000129429484b70ad615c4276854d0000124c2af93d22444120400005170992000029484a5, 0x96e13a02af84ed00001654249853b08f6157c2bf04b70b2a1484276853b0926144428b84a50a00165425b80000a7613b428b849f092614a48dc8f891f2e47a88f191ea1f2e3e949298feb24a649307cb921424a63fac7fc92141f2e47fc7e09214241a3fac8ff8f97245248e07e491be24d249449188f9f, 0x493094015c4000056b0894167c2b88578092615342c084ed0000153424980000abe15342d404ed0abe00002498595097a00002ac84f30000163c24c8535]),
  (2, 30, 92, [0xa52124c2b584d50a7612c428b84c30a5213cc2b584930a8e14ec26a8517096214a4261856b09e6151c24985590902145c26a8529096215ac261854709e6156424985900a2e120429484d50ad612c42a384c30ab213cc2c804930a7600000000000000000000000000000000000000000000000000000000, 0x15ac249854709e6151c24985590a8e13cc2ac84930b20130c2ac84f30b20124c29d855909861640279853b0926145c2588590098614ec2798517092614a42c804b10a76130c28b84f3]),
  (2, 30, 98, [0x2af849f0926132429185290a6212042b585710a9a13a40000131000000000000000032005a00000000]),
  (2, 30, 100, [0xaa615342b28547097c156423d85590000155424f849309fe140026d850109d2112829d853609aa12e026184c20a9a120400005210aee15ac2a3857d0000144428905230962129425b84ed093214d40000000000004740000000000000000b68131000000000000000]),
  (2, 30, 102, [0xa8e000027505350a9a0000281053b08f612942ce05860926144428b8f9723d4143025284b7000013a400000000992161828a05560a4614a4249856b0a6c14502ab0000097c12e02d405470926147824080000b50147c256057e09da16702498000000000000000000000000000000000023a00000000000, 0x12dc2bf0493]),
  (2, 30, 110, [0x57d0b1e124c27384f90a76145c2c785850afe124c29484c9094a12dc0000000089416142bf858b0aac14c4249856b0902162c2ab05a1097a15f42a384930a22148c27f84db0a9a13b425b84e90a6a00000000000000000000000000000000000000000]),
  (2, 30, 112, [0x2af84ed0926121c291856b0a8e120429485710a9a11ec0000000032005a00000000026200000000000]),
  (2, 30, 114, [0xa8e000000004ed096e156424c85350b1e156425b853b0926144490691f80992000027684b800001450000050c0aaa129427985810a46124c2d40512090e12e4280057709c2154c25c05650a3c120425685050ad6136c2a384be0ab211ec000000002da0000000000000000000000011d000000000000000, 0xb4413082a6857d]),
  (2, 30, 120, [0x54]),
  (2, 30, 128, [0x16882c2056b0962151c2c8857109581534245047b0a9a167c2af850f093e124c27384e109f212c42c9050d0b5a14ec29b051709c212c425284b70ad8144428905230a00132426784ab0a9a12640000190000005a00000000000000000988000000000000000000]),
  (2, 30, 130, [0xa8e156424984db09da16182d085590aaa1604249857d0a22148c26484a50a8e12dc28b852909aa12c42a684c308f60000000016d000000000000000023a00000000000]),
  (2, 30, 132, [0x92614442a680000a0214ec28b849f0a5240549110000099214d825284b7000000002d390151f2e12b4000058b0000161829184930a62000029b0000000016182d405130afc12e02b584930a3c12042d085a80afc147c2ce04ac0a8e00002498000000000000000000000000000000000000000000000000, 0x25b84930b1e12942ce058509263e5c91b856b000000000000535099200002bf8000]),
  (2, 30, 134, [0x12f8261853900001624249857c20723e5c000056b0000000024980000a8e16a829d8538092616a82ac85380a2e15e8000049323cc3e5c24085550af414a400000000000124c0000000000000000000000000000000000000]),
  (2, 30, 136, [0xb4e162829a8000000000000000000]),
  (2, 30, 138, [0x9da00002ac8580092614442a6800009da14d827484be096e168400004db0b00155429000000a46124c2be923a1f2e48348fc12220a7613fc2900000000000002898000096e124c8e50f970a2e147824085a80000000028f8578094a00002498000000000000000000000000000000000000000000000000, 0x12e025b857e0a6212f8249856b0a4413a42bc0547092600002c78000096e12b829a8000]),
  (2, 30, 140, [0x163c2c284930b0a15fc2c584930a8e132425284b70b5c139c27c85170a5214c42c191c0200015fc2c580000b42124c0000000090200002d0857d0b1e15ac25e84930a2213fc26d84ed09d212942a680000a6a00000000000000000000000000000000000000000]),
  (2, 30, 142, [0xafc12dc2b605900956153424c80000a9a12ac29d85110a9a000029b04b109700000274055f099e145c29184930b08144824385a209c213b42b584b10a8e147824085ae09b613e42b884ac0a9a11ec0000000026200000000000000006400000168000000000000000]),
  (2, 30, 144, [0x15f424985560b3812942a384b70a0212c42a684c308f616142a384a50ab2144428b8547000014d82c004be097016a02bf8559099215542918529092615f828f04810b0c148427684f30ad600002a38000023a00000000000000000000b68000000000000000000]),
  (2, 30, 156, [0xb1612ac24992471f2e13b429104c9000012e800000000a8e162c2748000099e168424985860ab2000027685a10a5215f42c785140926144824384e10b1215f82cd80000ad812b024c851e0902136c2be858a0b1e16142bc057f092611ec000000000000000000000002da00000000000000000000000000, 0x2498000096200002c88000000016140000493097a15ac2bf8000]),
  (2, 30, 162, [0xa2213a82a38536099212942d084b723f03e5c7e5900020540000000058c000016a029184930000153429d85010a2e14a42cf05310986000029b00000b4216a02bf05130b38000024984b80a3c12042be857e0b38147c28a056b0aac12b02498000000000000000000000000000000000000000000000000, 0x4a50926161426485140af0124c25700000aac000029a84ad0aac162c0000493]),
  (2, 30, 164, [0x14e02cd84930000135400004be0af412e800004930a7647987cb80000ad600000000517092647987cb80000a8e000000005290b54124c2408559000016a829885380af4124c0000000000000000000000000000000000000]),
  (2, 30, 166, [0xa22160c0000000000000000000000]),
  (2, 30, 168, [0x9121294000053509d215e02c105470000124c288857809d2153429b00000b4212942be920a1f2e13b4000053b0ab200000000523092612dc26d80000a2e16a000005800a261480252849309fe1204294857e0b00148028f8000099215e02498000000000000000000000000000000000000000000000000, 0x94a167025c1000247c000024980000000161800004c00ad6124c2c28582]),
  (2, 30, 170, [0xb160000000049f092615ac2b605470a6c132425884a5096e47e081c9223200e3e7c2c58000000000002d085890afa124c00004e709c213e42d105290a2614342d004b10000488c803848100001684000057d0b36163c2c28000092612f40b68000000000000000000000000000000000000000000000000, 0x4b1097c163c2c80493097000002c88489096212642c2857c0afe12b0249847b249a401c2bf8000]),
  (2, 30, 182, [0x65]),
  (2, 32, 34, [0x59]),
  (2, 32, 42, [0x94047ac7e0857d097a00002bb800009fe139c26d80000962164028b85910a9a15fc2d1858b093200007e08feb23e23e949378511090e129400000000000167c000052109b6160c264848d0a4615fc2ac85a30adc16bc2d100000932163c0000000000000000000000000000000000000000000000000000, 0xa26126425685000ada136c2d685370adc12fc24c84ed0a701688245057e09c212642a185ae0000150426d849308f612e02bf053c0b2014002c88499]),
  (2, 32, 44, [0xb0014e024c857e0000000029b04e10a2414e000000000b201264294923a1f4a000000005770a16000028984990afa166c2b600000a9a13842ac856d091a15dc000057f000014dc2c004990b4e132425884b800001450000050b08c2138429a8000000006540000000000000000000000000000000000000, 0x140027084ed])
]

private def rChunk_10 : List (Nat × Nat × Nat × List Nat) := [
  (2, 32, 56, [0xa78145c00005230a8e13cc2bf058a097a142c2bb857f0a26126425691ce1f4a12c425284b808c4140000005a30000000025c848d0902164425e85390a1614dc00005a1093213b428e85110ad8153425c05590a0015b426d84610afa14d40000000000000000000000000000000000000000000000000000, 0x168c27384990b24000028a056e0a1613fc2d104990000169c2a1857d09c2000027684bd0b5c142c2c80581093214a42c4857d]),
  (2, 32, 62, [0x63]),
  (2, 32, 66, [0xafa166c24c859b0000000024c857b000015b02a6855924b43e9491b92681f4a00000000000000012642b685170a4613fc27385ae0000162824680000000169c2be850e093214f00000000000000000000000000000000000000]),
  (2, 32, 70, [0x9ce136c2c185650ab212642c784be097014d829085120962129428b84db0a46128000005220a18167427405470a4412342408571096e151c27404ed097e147428884ab0a8e12dc290857d0a4414d40000000000006180000168000000000000000023a00000000000]),
  (2, 32, 72, [0x54709e613a427085590ada161029b85a2093212fc28084b80afc164029e04ed093212c42c805910a2e13842bf8499099216442bf85230a00168c00004990a2412342d184ac0a9a00002d1057e093200000000000000000000000000000000000000000]),
  (2, 32, 74, [0x2c00591093214a400005800a7015fc2bb85130932166c0000502000015b0276854d0ab2123429c05770a16000029b8000093215f428e84c90962000028585a20b24145027685350a2e148c29e85470b02161829c8000000014f02c28000000000000000000000000000000000000000000000000, 0x9c213b42bf0000000012642c804ba000014d82768512]),
  (2, 32, 76, [0xb2a12942a38000000000000000000]),
  (2, 32, 80, [0x9ce128800005950b4e15f424c85010a78142c28105360b22124c289057d0b3615b82768517093214a42cd856e0000138429180000a26126491b8fa5091a00000000500096e000029b85a70932147429c00000974151c280055909c213b429a8000000005b40000000000000000000000000000000000000, 0x15342ac856d]),
  (2, 32, 84, [0xb4213b42ce058909c2168024c857d09b60000249847b0a28129426d84ea0944000029b0517097c15c42a3854d0b06144400004a509fe139c26d80000a64144829184ac0a8e15942ac858f0932155800000000000000008e8000000000000000186000005a00000000]),
  (2, 32, 86, [0xa1612f42c8856e093214a42c8050b097a00002d185130932132425884b809c214e000000000b0214f028b852308c213a02a384f30b121610246857f0a1615dc25e85a70b44126428084bf0a3a00002b604b10a9a13842ac856d0b3614f829a8000000000000000000000000000000000000000000000000, 0xa0400002c904bd0afc126428a057d09c213b40000512]),
  (2, 32, 90, [0xa4612642b604cf0a78129428b84c30a4613e42b604990a9a14f02678517094a148c261856c09f2153424c8559091a145c2678523094a15b0261854d09f2156424c858f0a2e123429184cf0ad812942a684c30ab213e42c784990a7800000000000000000000000000000000000000000000000000000000, 0x15b024c854d09f2153424c85590a9a13e42ac84990b1e130c2ac84f90b1e126429e05590986163c27c853c0932145c252858f098614f027c85170932148c2c784a50a78130c28b84f9]),
  (2, 32, 92, [0xa8e15342768565093200002ca91c023f014742888487000000002bb850b0956169c25b84bd0afa13042cd8590000014d428b8512091a148c26485710b0212c42a384e10986159427685950000126429e0000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1f1247007cb8fa523d63fc87f58fa524a63f047e78feb1f4a400090a120d23fe488c8ea9007241a486c8fc1229239c3e2400000000000142c0000462097a00002c10000000000002d5853a0a7814d826485170962148c23084e10ae213b4279854709321594000048d0902145c2648523096200002b884e1, 0x9c2130c2b284ed0b2a1264000053c0aca1564270859509da14f000004990a2e15642af84db097a13e429b00000926144823d84b1094a1654270853c09da000028b84990a4614a42ca8590096214f02708517000013b42918499094015c426484cf0a7812c428b84e10000148c27685710ad812642a391ce, 0x24c84a00ae215c42b604990a8e13b42798547093215948fc12291fd63e948e700000b5a0000000053a0000151c2a684ed0aca12642ca8000]),
  (2, 32, 94, [0x6b]),
  (2, 32, 98, [0xafa15342aa0559000012c425284b80a2814482ac855f0ada140824c8529099e000025280000a46128029e85920000140025c04ed0ad814042a3848d090214e42c0056c09da153400000000a3a14442d185000b4415f425e8000000014d40000000000004c4000000000000000000016d000000000000000, 0x2d38520]),
  (2, 32, 102, [0x4ed0a9a156425c057e093215b42a384f309d2161429e04b10b20164428084990a2e13242c8857f09da168c29184990a6c15fc2d184e1000012f82d104990a24123400005ad0b4412b02bf0590093200000000000000000000000000000000000000000]),
  (2, 32, 112, [0x97015f82a384ed0a9a00002c884e10ab213e42bf849909b6157c290859d092611ec280056d09b612e02c084990940144424385220a4215ac2a98547000014482468523099215b02a685540ab20000000000002da04740000000000000000000131000000000000000]),
  (2, 32, 116, [0x97a164824c85290a1615fc2d18514097a169c24c84b9099212c427684b80b4416042c0048d0a1600002b705a20afa12f424c8538202a3e9428e8000000013242b604ed0a9a156400005350a2e148c2d080000b12151c27984e90b0a14f02c30000000000000000000000000000000000000000000000000, 0x2bb80000a0415f825e8499000013842768536000014482c80591]),
  (2, 32, 120, [0xa46126429e85050a78133c28b84a50a46130c29e84990b0614f02828517099e148c252853d0986160c24c854d091a145c2828523099e14f425285830986153424c85590a2e123429185050a7a133c2c184a50a9a130c2ac84990a7800000000000000000000000000000000000000000000000000000000, 0x14f424c85830986160c24c854d0b06130c2a684990ab212942a684c30ab2126429e054d094a1564261853c0932145c2678559094a14f026185170932148c2ac84cf0a78129428b84c3]),
  (2, 32, 122, [0x64]),
  (2, 32, 124, [0xa8e153423d8000000000000000000]),
  (2, 32, 126, [0xa7800000000000093212808f88fa50a0015b426d8000094a00002cf80000ad814d80000517000014c82d3857d0b0612642a68511090e00002d684db099212c425284b800001440289048d0a46169c2ab057d0b36163c0000559093200000000000000000000000000000000000000000000000000000000, 0x97a12642bb857d097a00002d5056b0b3612dc24c84ae0aa600002558000091412642a384f3094a1504000049308f63e94935925a20703e949111237207047540000000]),
  (2, 32, 134, [0xa8214d825e85120000160029e05380970126429485800a70145c00004b10000144c24c85590ada13e423105920b4e12f42be859b24a03e9424680000a46000026480000a6e15dc24c854d0a3a142c2d404b9000013242c804b1097012f429a8000000000000000000000000000000000000000000000000, 0x499000015f825e85470b2215dc0000000093215fc0000000]),
  (2, 32, 136, [0x90214f42a38000000000000000000]),
  (2, 32, 138, [0xa44000024c857c0000167824c80000b3c14802bd04990a1614802bd00000000126428e84870b5c16282b6054d0ab248cc7d291ca24ba3e9428b848d000000000000000093215b40000000000000000000000000000000000000]),
  (2, 32, 140, [0xa46128029e91eb1f4a3f2091b8fa50000128400000000a02169c25e8499000015fc2ce85a308c400002d1057d097a00002bb848d090200002d384ed0afa14dc2cd84b70932164428e85110a0013842be84ed0ad814042a38461097014d40000000000000000000000000000000000000000000000000000, 0x15f42c184990962129425c054d0b36163c00004990ab214e42a180000a6c12e0289123e1f3e48dc7d28f890000000000000000ada126429484e709b614f028b84a5]),
  (2, 32, 148, [0x195000000000000000]),
  (2, 32, 152, [0xb0813242ca8590096215c424c84bd0a8e401c7d2851d0a22121c2d380000afa00002cd80000a7415dc25584610a9a12dc29a85170a24123429184e10b0813b42ca84c9099e15c42588547000012642b284c2000000000000000000000000000000000000000000000026200000000000000000000000000, 0xb0815f824c85951f4a48fc91f8fa5239c401c8e70fa52380470080a921b200e47e090d8feb23f040549148fa51f9e47e07f59229202a48fc8e7000009ce000029d000008c416ac00000000a72000000000000aca1564270851709da148c2648584096212942ca84990ae2000024684810a2e138429184ed, 0x96212942ca84990ae216542c804b10ae212642a384c9099e15c42588547093215942b8856c0992151c25885650932145c2b6057809aa15342a08559092612f423d84ed09e6151c26485650962145c24c85230a52151c2a684ed0aca132428b84b10a461264261858409c213a02b284ed0a2e132429184b1, 0x126426185840b0815f824c8595]),
  (2, 32, 154, [0xa8e14f02be84db0a44148428a05110a4214882528547000000000000000023a00000000000]),
  (2, 32, 162, [0x590096212e026485910932153425c857f0b46156424c80000b4600002d685a20932151c2798517099e148c29e80000a6c00002d105010afc164024c84be0a2412342bf04ed0b2016442bf84ac093200000000000000000000000000000000000000000]),
  (2, 32, 166, [0xa8e15342528000000000000000000]),
  (2, 32, 170, [0xa2815b80000559093212f42b700000b4e15b42be85130932168c00005a2000015f82588590097a139c28b85230b0814f42c08000000014f824685a70afa14042cd85370b2412642bb84b70a3a1384276859b0a02000029d04610962151c29a8000000000000000000000000000000000000000000000000, 0x99212c425c05920a2812642a68502000014d82588512]),
  (2, 32, 176, [0x69]),
  (2, 32, 180, [0x65]),
  (2, 34, 60, [0xa24123428a0000000000000000000]),
  (2, 34, 64, [0xa2e14482d38000000000000000000]),
  (2, 34, 72, [0x32a00000000000]),
  (2, 34, 76, [0xa2e12342c90000000000000000000]),
  (2, 34, 100, [0x6b]),
  (2, 34, 118, [0xa2e12342a68000000000000000000]),
  (2, 34, 128, [0xa24166c2558000000000000000000]),
  (2, 34, 132, [0xa8e15342768000000000000000000]),
  (2, 34, 140, [0xa2e00000000000000000000000000]),
  (2, 36, 44, [0x9c216242c805290ab2161028b8547097213cc2588000000013842b705ad000000000000000000000000000000]),
  (2, 36, 50, [0x156429b8000000000000000000]),
  (2, 36, 56, [0xa2e12e429b8000000000000000000]),
  (2, 36, 60, [0xb16147c2ac84db0926160025705a80b00124c29b00000a18112826d858c09da15f829a84ff0a18136c2bc000008921508261050b0a1c139c24f80000b1e1294275056b0a18151c26d85a109e614782b5857f094a12f825b85a109b6160c29a800000000000000011d000000000000000000000000000000, 0x0]),
  (2, 36, 62, [0x27080000a6a000027080000b20000029484bf0ab212c42bb800009c2169c2d00577096200002d384e10adc14d40000000000006400000000000000000000000]),
  (2, 36, 66, [0xafa12dc22500000b1815fc92091f8000014d400000000ad613b428980000892142c29484e70a9a00002c911d51fd63f748f18feb20b048dc9348feb0b38000000000000b0400002ac84ed000014782648000000012f82d405140afa1488276800000000000000000000000000000000002da00000000000, 0xb0c16a0276855909b6124c2c784b70afa14d42768511]),
  (2, 36, 72, [0x53]),
  (2, 36, 78, [0x9da14d828604ea0b1e16142888fc11fd600002860000000013b42b585140a6a12dc290057f0b02144c22485420b221674294849f0a9a14049260feb0992161400004ea0000000027685590b2414782900578095c13fc2ac857d0000000029a800000000000000000000000000000016d000000000000000, 0x4db0ab2124c2d40586]),
  (2, 36, 84, [0xa8e147c2d400000926148826d85590000124c29b057d096e167029a85560a2212942c784db09d413b400005200a64112428b859e0a521680251054d0000155825284ff096e136c2a380000b0614782bf856b0af013fc2d084b70afc13cc29a80000000000008e8000000000000000000000000000000000, 0x4ed]),
  (2, 36, 86, [0x25884e1000016402b70529097e14f828b80000a8e14dc00004b109c200002ac8584000000000000000000000000000000]),
  (2, 36, 102, [0x25f057e0b1e151c27684930a6c12942c7853509d214442c784a5097c0000275058b09fe14d428a00000aac13a42d091e3249812b828a00000000160000005470afc3e5c926051e095a000000000000afc12dc2c78535000000000000000000000000000000023a00000000000]),
  (2, 36, 114, [0x9da12dc249857e097c13a429b00000a4212f82bf85111fd6473800000000aaa000027484ea000014d425284b70b16155828984ad09fe14502ab05a1096e15f82a3851e000016042bc04db0a8e163c25b853500000000000000000000000000011d000000000000000]),
  (2, 36, 140, [0x2b88000000000000000000]),
  (2, 36, 142, [0x2c484bd0ae200000000493097a166c255854d0926157c27c854d095614d425e85110a9a13e429c844a0af614e82d704e80a6a16ac00005390b5a12f42c2051e0a16000029c80000af614e8256054d000004c40000000000000000000000000000000000000]),
  (2, 36, 162, [0x95c145024980000992161400004930a6c15ac274844a0a6a000028884ed0a8e13242c584a50b5012f82bf85350ab213a42aa85800afc12dc7f591ce0000000027684ad0afc13242c780000a2813fc2aa857d0afc163c2ce04e90af0000029a8000000006540000000000000000000000000000000000000, 0x12942c7851f]),
  (2, 36, 176, [0x65]),
  (2, 42, 44, [0x59]),
  (2, 42, 56, [0x2898493097212dc2be853b092615f425b85050ad6151c252858f097a161424984ed09921204255857f0b42136c2498000000000000000000000000000000000]),
  (2, 42, 58, [0x2a800000988000032005a00000000])
]

private def rChunk_11 : List (Nat × Nat × Nat × List Nat) := [
  (2, 42, 60, [0x57f0a2612e425704db0a6415542ac851409c215f429004b70aaa160c26d80000a223f0491b857e0a6c12e000004db0000000024084a50a2e15e0000054709b616a028f05780910129428984be0b50136c29b00000000000008e800000000000000016d000000000000000]),
  (2, 42, 62, [0x97c169000004e1000016c080912250a6a166c2ce04bd0000000024f84930000123425885170ad814a400004e109d0168800005110ad6120425580000b3e00002d40449092614ec289056c091012c428105130b4416b827080000a6c14400000000000000000000000000000000000000000000000000000, 0x153428984f90a26156424984ed0974138429f056d0adc12e02b6858409c212642d204be0b1215f826d84930b1811ec2bf0536]),
  (2, 42, 64, [0xa3e12f82708000000000000000000]),
  (2, 42, 66, [0x9fe15f426d8536000013b42be84ff0b1e16702c604930a46160029b0520095c15ac2bc0000000014ec2ca850b09860000273849f09f2000024080000b0a15ac257057f0a26124c00004b90a3c15ac00000000a26161825705140afa167829b0000000000000000000000000000000000000000000000000, 0xa8e144c2ac8449000014882be85a109b6124c2bf0000]),
  (2, 42, 68, [0x6400b4000002a800000988000]),
  (2, 42, 70, [0x5830a2e14a425284db09da153428885470ab213842be800002da00000000000000004740000000]),
  (2, 42, 72, [0xb501124249853b0b1e1400286057e0a6a126427685110b0815f8286059c0a2e161424985230962129429b04b709c216082b584ed0a8e12342408582000014a42bf80000a26124c27685120a3c1324000054d0a2613fc2ac84db0afc13b40000000000000000000000000000000b68000000000000000000, 0x49f0926000027084e80b4400002d685a10ab215f425c8000]),
  (2, 42, 82, [0x63]),
  (2, 42, 84, [0x53]),
  (2, 42, 86, [0x547092615642618559092614ec2ac84c30a76124c28b84b10a76130c28b84930a5214ec2588517098614a424985470902145c25885290986151c24985590a2e120429484b10a8e130c2ac84930a7600000000000000000000000000000000000000000]),
  (2, 42, 96, [0xa6a14d8000051123f03e5c000059c000012f800004930a4613fc29b04db000013a8276856b0b4214ec28005170000130c294849f0a62153424084ae000015582b585780a26124c2be85220a3c1558264856b0a2612942be84b709d4165429b0000000000000000000000000000000000000000000000000, 0x5130a44151c2be8559000000002bf04930b0c155428f8000]),
  (2, 42, 98, [0x2a684f90a7612942c784930a2e13fc25284b709e615ac26485850afe12f424985470a2212042d084ab0afa13b42498000000000000000000000000000000000]),
  (2, 42, 100, [0x151c2a684ed032005a00000131000000000000000]),
  (2, 42, 102, [0xa2612e0261854d0a0214e029004ed0ab216482a98547096e163c29d8000096212942ac84ed0932145028885650ab212942c284f309d4124c29185000a1814d828a04b809da00002c005a80a2414782bf84c90b44144c000057e097c13b4000016d00000000000000000000000000011d000000000000000, 0x2d685a1]),
  (2, 42, 110, [0x151c2a684ed000004c40000000000006400b40000]),
  (2, 42, 112, [0x8c2153400004e10b20159428084db0b381564288047b099214d826d84b80b5a1684246850009aa16b425c04c30a9a144400004810000154c2a384b70a76144825c84880a2615342aa04b80a6c00000000000000004740000000000000000b68131000000000000000]),
  (2, 42, 114, [0xa8e163c2bf04490926161428f859c0a6a13a428884e8000014ec280851708f616702c105860afe124c2918529099214d825284be096e16842d3856b0902143028a05a10b5012f825c04930a8e147825684ff0a26136c2a3854d09da12f829b000000000000000000000000000000011d000000000000000, 0x57d]),
  (2, 42, 116, [0x53b0926000028b80000926120429480000000124c24405050ad6151c2ac8555000000000000000000000000000000]),
  (2, 42, 126, [0x54]),
  (2, 42, 132, [0x92612dc29d85900b3813b429a85590932144427405800b0a148025285170926148c7cf0f8900000000264800009da16482910514095c1234240857f0000132429480000afc124c2c085120a3c1604000051409c215ac27685470b001564000000000000000000000002da00000000000000000000000000, 0x127c249857d0a0213a42bf00000afc162828080000a9a0000000058f]),
  (2, 42, 140, [0x26485850926153427c85170a52136c26484a5096e160c29a857f0b42124c25e856b0a2212042be858f0956151c2498000000000000000000000000000000000]),
  (2, 42, 142, [0x162425c04b1094a15b00000461089216402a685810992133c2a68536093212e02a3854d099e16a428b84c20a4613842740536000012c42d684b80b08144828f05ad097215f82898590095815340000131000000000000190000000000000168000000000000000]),
  (2, 42, 144, [0x15f425f058f0892167025705470992151c2528536097c13542a684b10a84143823d8547099215642bf85200a4614a491b8f97000014d800000000b4212f825c057e241a401c28f05a1000012b4289859c000000002a38000023a00000000000000005b40000000000000000000000]),
  (2, 42, 146, [0x2b584930970151c000053b0926156400005170b50124c2d684810a5215f82ce0493000000000000000000000000000000]),
  (2, 42, 148, [0xa2213842988000000000000000000]),
  (2, 42, 150, [0xa6a129400005110b0a13b4267857f0ab212b824984b7241a400081191ff205649007f5923823aa000029b00000b00000025285200000000024084db0a2e16842d400000afa129424985780a3c16a0244058609b6144c28a05780aac129429b0000000000000000000000000000000000000000000000000, 0x493097c12f42bf0513097015ac22484a5000016302c2858f09d212ac24985470b0213b42c2854d]),
  (2, 42, 152, [0xafc144c25f0514096212b82c884ed0b22151c258858009f212282a684ac0b3c11ec2a6853609f2160025885920b12123427085170b44164825884a50ad814482d1048809c2144c2b60578096214d80000190000005a00000000000000000988000000000000000000]),
  (2, 42, 154, [0x4ed09e6151c2a3854d09da15f426d84e10ab2124c25b816d00000000000011d000000000000000]),
  (2, 42, 156, [0xa3e155829a8536000014442ab058c000000002d084930a46151c29b04c9000012b8252857d096e14ec00005170b3c1404294849f0a62130c24084ea0b5000002be857e0a26124c2b584b809fe000026d857d0a2613b42b584e9095c153429b0000000000000000000000000000000000000000000000000, 0x144c000058f0ad616142ab059c0af0124c000057f]),
  (2, 42, 162, [0x16042a690071f120000000056b0926000029d84b70ad815e026485350a6c12642ac8511094200002a3858c09d2145c25284930a46140827504ed000013242d10580000015f825f048d0902156400004ed0a5213240000513092614500b68000000000000000000000000000000000000000000000000, 0x127c24980000962129428984b70a2614c425880000b2216402ce0514]),
  (2, 42, 170, [0x65]),
  (2, 44, 46, [0x59]),
  (2, 44, 50, [0x97200002d485350000142c0000529093212e429e84ed000015b025c054d0a00156428a04db0a6e15b490691ce23fe47007d2851d091a164800005130000169c00004e10932000028884880000000029885ad097e14dc26d84930af211ec0000000000000000000000000000000000000000000000000000, 0x2bf84990adc140029b857d0a6c12f42d204ba093215dc25c057d000013842b604ed0a1a14f000005170940148c2a3857d097014000000591]),
  (2, 44, 56, [0x24c84ed0ab214dc2bf0536097015f427084990a2414dc2bf05810b2015dc2c884b10b3614000000529093215fc2808577000012f42c904ba0ab20000264848d0a9a164825e85a70b4412642d20000000000000b68000000000000000000032000000000000]),
  (2, 44, 60, [0x4e10b14000026d800008f63f047e785370000136c0000000094a15e400004e709b616a42d58517097c151c2a6850f0a6415e42528000094416a426d85370b0614442440547097c12e028a057d0a6c148000000000000000008e8000000000000000186000005a00000000]),
  (2, 44, 62, [0xa6e000027085a400001184258859b000015b0270854d0afe14d42c805770b2214a424c80000ab2160428b84610a46151c27400000a7c13cc2cd84b10000142c2bf800009c214dc25c85840a3a1234000057f0a16168825d057d093214f02768000000000000000000000000000000000000000000000000, 0xb2412642c0000009c2000027685140afc14e024c8512]),
  (2, 44, 70, [0x29080000a6c14dc2ce00000a4215f426d8517094014847e0923e0a1a000000004bf0a8e00002ce05210a18151c25f80000a6e147425585470a180000270858a095a1444252854d0a00148426d8000000011ec0000000000006180000000000005a00000000000004740000000]),
  (2, 44, 72, [0x27404f30b08168824c84ed0a7815f82c804e10a2e126424685910a00148c2bf84990a2414a425885470a0013842768000000000000000000000000000000000]),
  (2, 44, 80, [0xa28140025c04e10ad813b400005470a6a142c28104bd0a52126427685a1097200002c885000afe12e02d10000097e15f42bf051d091a160428585a7097a13842c48000093216402888488000012ac29884b709b615f425f84930b3811ec0000000000000000000000000000000000000000000000000000, 0x54d0932000025c057d0a28166c2ac84bd0a721264289057d097000002b705910aee129429e00000a2e128029185a9]),
  (2, 44, 86, [0x63]),
  (2, 44, 90, [0x20703e947eb90001f9e3e780000541094a000026d80000b5200000000532091a145c2cf04610a4012f82a684990b063f5c80000000b6015e427f84a509ce136c00000000a6e16b02888512091014a429005530a8e15f429b80000a6c14500000000000000000000000000000000000000000000000000000, 0x24f84990b5c00002d68000098013842bd058a0932000026d84e80a6e124c000047b094a156426d84bd000012882bc926f1f4a1400000053c0000000024c84a00ad83e947d0915d]),
  (2, 44, 100, [0x13b42a385530a9a13e42c805470aa814dc2ce047b0a6e143c2ce0521000012fc000055909b612e024c84a00000143400005210000169c29105470afa144428904880a0012c4252800009700000000000002da04740000000000000000000131000000000000000]),
  (2, 44, 110, [0xab212f42890537000012e028a046123ca40ac00004a50000128029180000a00164428a04b80aee15b025f85910a0000002b604ed0afa151c29b851d091a169c270854d0a7013e42c805920a22122000004db0aa8148029b859c097e11ec0000000000004c4000000000000000000016d000000000000000, 0xafa12e00000000]),
  (2, 44, 114, [0x2bf04990ab213a027984c30a2e16402c884ed0932148c246857f09c2168825f04990a2414a426484e10a8e13b429b0000000000000000000000000000000000]),
  (2, 44, 126, [0x58309861534252854d098615642a684a50ab2130c28b84cf0ab2129428b84c30a4615642678517094a148c2618583091a145c2678523094a160c261854d0a2e123429184cf0b0612942a684c30ab200000000000000000000000000000000000000000]),
  (2, 44, 130, [0x6b]),
  (2, 44, 140, [0xafa000029a800009da169c29484990afc12dc00011eb20561400000000008c415f42bb856c000012e025e851d091a13842be85130b3616402558000093214e8288848809b6160c298858f0b38129400004930a4411ec0000000000000000000000000000000000000000000000000000, 0x4b1093215342b60537097014d826480000ab2126425e85370b2200002bf84b80b44151c29e04a50a2e1280291850d1f3e40e08e00fa523c84000906902b23fe47ac84111e51f4a40ac2c88000]),
  (2, 44, 148, [0xa26153423d8000000000000000000]),
  (2, 44, 164, [0x69]),
  (2, 44, 168, [0x65]),
  (2, 46, 102, [0x4740000000]),
  (2, 46, 116, [0xa52162425e8000000000000000000]),
  (2, 46, 142, [0x32a00000000000]),
  (2, 46, 156, [0x6c]),
  (2, 46, 166, [0x65]),
  (2, 48, 50, [0x59]),
  (2, 48, 58, [0x29d050d0a9a145c25284be0a8400000000131000000000000000]),
  (2, 48, 72, [0xa6c000000004ed0afc14d42c7859c0926000000004a509fe12f825b856b0af000002a391bf230048c48df8feb207249308f212381fac478c815120d1fd6163c000000009fe12dc00000000000000028f056b0a46000027f85a1096e136c2bf0000000000000000000000000000000000000000000000000, 0x92600002c085a8000015f42bf12691f2e00002ac857e000000002c104b7]),
  (2, 48, 78, [0xab212f829b055509da144427f8535096e136c2498585095a14502860000097c14802b584ed089416702ab04ff0a1812f825b85a1000013b428b8591000014a42a685a70986157c2c505420a3c1324291858c0b4216a025f057d0a3e13b40000000000000000000000000000000000000000000000000000, 0x92613b42c304db0b1615f827684b70000147c291058f]),
  (2, 48, 96, [0x53]),
  (2, 48, 98, [0x95615f82d78000000000000000000])
]

private def rChunk_12 : List (Nat × Nat × Nat × List Nat) := [
  (2, 48, 102, [0x144c25b851f0a8e12f82ac84e9094a147c25b85850a22147c2528000092614842bf858f0000161425b84ed0ad6112829084ff000015ac2d084b70a8e15f89110f971fac4000815051e000013fc000058b0afc000025b8000000000000000000000000000000000023a00000000000]),
  (2, 48, 116, [0xa4616bc0000000000000000000000]),
  (2, 48, 142, [0x6b]),
  (2, 48, 144, [0x24984ae0b1815ac2c780000a8e15e02528547000016042ab0547094a160025705110a8e14d429085590926168425b80000b0013b400005a80aaa12b82bf051e0b50148c29080000992163c0000547000004740000000000000000000000000000000000000]),
  (2, 48, 150, [0x249812842a680000000145c000050d0a3e13240000580092616a025f04bd0b0a00002ac857f094a13a40000583096e13a826d85a8000000002be84a50a6415ac2ce133e23803f048ff900009fe000029184db000014502ce00000b1812940000000000000000000000000000000000000000000000000000, 0x124c000058f0a2612942ab051f0ad6160828f85470000132428f8536094a15fc28891c9]),
  (2, 48, 156, [0x926000025b85130af0000028f858f0000147c2c284b709da147c29b04e90ab214448e4902a0a3e13b40000000092600002aa85470b0215fc2ac84e9094a15f425f00000ab200002c1057d0afc13a42c7857802da00000000000000000000000000000000000000000]),
  (2, 48, 162, [0x61]),
  (2, 48, 164, [0x65]),
  (2, 50, 56, [0xad813b48f192620a6a00002b6000009741648000102d24c6478c93111bb0962000000000000b2212e400004ed249c40b4841922323c6401c8f191bb205a00002b600000a1600002bf85130000000028e85010a9a000028585a20b0012642be8000000000000000000000000000000000000000000000000, 0x16882d18513097414d42d205820afa138425c8577000014d425d0499]),
  (2, 50, 60, [0x9b6168427985a109b6160c29a85800a6a12e826d856b094a163025e856b09b616182c604a5098016142c304db0b00132427484ab0a8e13fc28a04930a4000000000000023a00000000000000000000000000]),
  (2, 50, 62, [0x25d055909da169c27085350adc142c2bf05380b361448000053509c212642bb800023c6483425880000aee0000270854d00003f3c8dd10071fba49a000004b10b2214a4000000009c2000026485820a04160428005590a7212640000000000005b40000000000000000000000032000000000000]),
  (2, 50, 70, [0x9b6145c2b580000a4614d425b8571000000002a384ed0a6c12f829104e80a8e0000000059f0b1e13fc29484b709d016b824984ad0000147425585470b5a14842b284e1093214882798511094a15342d080000ab2136c249800009da11ec0000000000000000000000000000000000000000004740000000, 0x4b70a6a13cc28600000b38144827f858f093212b42be057d]),
  (2, 50, 72, [0x59009c2145c29484b10a8e13840000000000000000000000]),
  (2, 50, 78, [0xa46156424c8000000000000000000]),
  (2, 50, 80, [0xb0a000029185350b0012f42c1000009da151c8170feb0a6c14002bb80000afe00002d4000009921608294857f0000144c24984ed0afc14742bb85000b4412e025e8565093200002cd85110ad612ac2d704be096e156424980000b1e11ec000000000000000000000000000000000000002da00000000000, 0x144c2ac84b9000012e000005120ab214d424c84ed0ad812942750517]),
  (2, 50, 96, [0xb2a16c02600000000000000000000]),
  (2, 50, 98, [0x63]),
  (2, 50, 100, [0x53]),
  (2, 50, 110, [0xa0215f427685590b2400002c804b80a0414482c0855909da12f428a0000000012942c284f309d4000029184c90b04145000004ed0ad81600000051d097415dc2c004e10a9a14e026004bd0a2212b82b5859e09b615502900000096e11ec000000002da04c40000000000000000000000000000000000000, 0x54d]),
  (2, 50, 114, [0xa8e14e000000000000000008e8000]),
  (2, 50, 122, [0xa9a14e023100000970144827084b10000164424c856d0a2814d42708517096200002d384bd0aee14d82c904c00b4815fc2d10577097a16002c8856d0a7c138429484b10afc144c000059b0a3a140029184c90aee15f40000582093212e02810000000000000000000000000000000000000000000000000, 0xaee144c2a384ed097016ac2c804b1000012dc29a8559]),
  (2, 50, 128, [0xb58145c2d4853e0a4614d400004ed0b4412e025e85710a6c138425885140b4615dc2c205020a1614e829485a30adc144c24984bd0b20147400004e10afc12c42768547093200002ac85110b5a136c2c504ac09561534249848a0abe11ec0000000000000000000000000000000000000026200000000000, 0x5130a9a14e02c004b1000014482a68535093212f42d384cf]),
  (2, 50, 130, [0x54]),
  (2, 50, 132, [0x94a145c2918000000000000000000]),
  (2, 50, 140, [0xa2e00002918535099213b42d380000afa12dc80a91bb0a6c000000005a20afa15f825f00000ab215fc26485290ad8144c2498581097014742d104e10afa00002cd84ab0932140425e85110b5c136c2c180000b1e12942498000096e11ec0000000000000000000000000000000b68000000000000000000, 0x12c4280854d0b2000000000501099213b42ac84990000151c2c284a5]),
  (2, 50, 154, [0x290859c0a8e0000000054d08f600000000000000004740000000]),
  (2, 50, 156, [0x4c90b560000294857e0000151c0000000000000000000000]),
  (2, 50, 162, [0x65]),
  (2, 56, 58, [0x59]),
  (2, 56, 62, [0xa18145c00004a00a46151c25884a50a1612f400004e10a9a164827c90382376123424080000970000025d0592000016a027685a40b1812c42858591097a169c270853e0b00000028e8511000014a42c900000a261564249857d0a6a15b80000000000000000000000000000000000000000000000000000, 0x138424f85a2000000002898582097a16b827085360ada14002860535093200002bb850b09fe12f4270859b0ad813b42a08535]),
  (2, 56, 70, [0xb38148400004b1094a12f426d84a00a46000092613ed0a6c150825f0000000000002a385a2091a12042b884b709d0151c00004ed000000002d5850c08c2151c274059d0a1e148800004d5099212ac27f8000096e0000249858a0a6a13080000000000000000000000000000000000000023a00000000000, 0x139c26d84f3097c12e029b00000aca156424c858f0a2414300000522]),
  (2, 56, 72, [0x4b10b2013840000000032000000000000]),
  (2, 56, 80, [0x972164429b059000001384000058109723e948f211e3246e40b02468000000015b000000000b4e16488160feb249a3e948f211e423c648dc8160590000000002810000000000002be84ed1fb23f3c28e856c0a1600002bf851309c2000029a8000000000000000000000000000000000000000000000000, 0x97a144c2d180000afa14d82c100000a6a126400004ed0afa14d82c80000]),
  (2, 56, 84, [0x12dc28984f30afa136c25e85550902129428b84db0b4214442b58487094a136c29a8000000004740000000000000000000000]),
  (2, 56, 98, [0x240e14e800005360970000000005650ab2129428b84a00a4616a024684810a2813842b604ed0000151c7f591ce1fac48348000fdd2436401c7c48000000014002bb857f0000153400000000a3a14442648529000015f42bf04b709da00000000000000004c40000000000000000b68000000000000000000, 0x4b8098615342a68554097014d825884a50ab212f42891000]),
  (2, 56, 110, [0x63]),
  (2, 56, 112, [0x53]),
  (2, 56, 114, [0x94a145c2918000000000000000000]),
  (2, 56, 130, [0x148828705470a8e153429b04be0a6c1508000059d097c14302c28522000000002a3800000000000000011d000000000000000]),
  (2, 56, 134, [0x64]),
  (2, 56, 140, [0xa02000027384db0b0a13cc25284a00a4600007fc8fa524803fac7ec05360a84000000005a20ada00002be8000091a120426485a709da00002be857e096e000091b92f8202a47907f584b90a1e00002b684610afa000000005ab0b2000000b68000000000000000000000000000000000000000000000000, 0x57d093e140425884a50a2612f400000000b2014d825c059b0b1e13b424c85590a243e9481c05900b3814d80000000]),
  (2, 56, 152, [0x69]),
  (2, 56, 154, [0x61]),
  (2, 56, 156, [0x65]),
  (2, 58, 60, [0x59]),
  (2, 58, 90, [0x6c]),
  (2, 58, 98, [0xa22148c2558000000000000000000]),
  (2, 58, 128, [0xa2e12042618512091a12e023d80000000000003e816d026200000000000]),
  (2, 60, 62, [0x59]),
  (2, 60, 70, [0x4b1000014a424084930a8e13cc2aa8547092614c42ac84c90b5c12dc24c85350a3e00000000000000001a4000000002da04740000000]),
  (2, 60, 72, [0x95a16a02bf84b7092615f42bf04be0a2615f829a851f0b0215f82c584930b38144425280000b1e167024985820000496c91c044a0902143000000000a46124c0000fac247013240000585090216a02910000092600000000154000000000348000000000000c30000000000000000000]),
  (2, 60, 84, [0xa4613b42a685a10a8e13cc2c3057f092614c4256855909b612dc24c85590a6a147c2be855909c212dc249855509da3e948ff851e0ad6000000004810a8e0000290800002da04740348000000000000000000000000000000000]),
  (2, 60, 100, [0x124c25f05470a8e155024985590b1800002ac84930aaa13542678517096214a426185110a24132429184a50a261654000016d000004740348000000006540000131000000000000000]),
  (2, 60, 114, [0x9f2130c2a6857e0a2612f82ca858b0a42161827985110b1e1564252851709da15ac28604810a28138429184930a8e14482b684cf0a4613842a984990aca14782aa84c90a52136c2a384930ab211ec0000000000000000348000000005b4000011d000000000000000]),
  (2, 60, 128, [0x2a680000000120400000000ae2157c0000000092615340ca800002a80000034800003200618098800002d000000000000]),
  (2, 60, 142, [0x2d184930a9a13e42558535097a166c2a684930abe14440c80186026205a00348000000000000aa0000032a00000000000]),
  (2, 62, 70, [0xa62148428905590b1e15c427984a509b612e42c88523090212dc24c85290a8e13b429104be09d0151c2d6852209e615b4000054709d0126429e85650b6214442a385ae097c12dc2be85350a6c162c0000000000000000000000000000000000186023a00000b40000]),
  (2, 62, 84, [0xa52151c27685470b3a000027984e8093214f42b2858b0afa156426d84bd000015b428a058f094a12e826d80000b5014442bb8578090e129400004db0a6c14482b88501091a12b02a384a1000000000000000030c000008e800002d000000000000000000000000000]),
  (2, 62, 98, [0xa9a14e0290057d000015342aa04990ab2166c25884a50a6c12e028a05120b02167c2ac8499097a15b42bb853c0a6c129428b8000098616a029185000a18145027085910adc000027685470a3a14442c885a2000015fc2be857e097c14d8000016d000004c40000000000000000000000000000000000000, 0x24c84a0]),
  (2, 62, 102, [0x57f0a9a12e429c04990b4615642a3853d09e6165425104b10b46126427685140a2e14d82c805140ada126425f05a2099212342c884e10b44148c24c857e0a24164424680000afe12b02bf04990b2000000000000000000000000000000000000000000]),
  (2, 62, 112, [0x13b42a384e10a7214f025c04db0a8214d825f047b0a6c156426d85910ad815e0280048d0a2e12c424c84a00a9a1444285850c0a42154c2a38000000014482b685050afe15342aa04990ab200000000000000004740000000000005b40000131000000000000000])
]

private def rChunk_13 : List (Nat × Nat × Nat × List Nat) := [
  (2, 62, 132, [0x4ed0000153425884990b2014042898590093215642c885470a7813cc2c2851709d21324000059109da12642bf85230a6e12342d1056d0afe126425f85a30a24168824684e10afc168c2560499000000000000000000000000000000000000000000000]),
  (2, 62, 140, [0xa46123424080000b4e13b424c85290afa12dc23105af0b221688000057f0afa15dc25f04bd23bc48f88dd8fa51f120000000048d000015b42be8000093214f42cd859023c83e9428e8511000013842be8000000013b42a385350a6c14040000000000000000000000000000000000000000000000000000, 0x24c8583000012c425280000a9a000025084990000140428985310a6c14dc2c885120b36163c00004990ab2169c25e91e41f4a139c26d80000a2e12940000000]),
  (2, 68, 70, [0x59]),
  (2, 68, 140, [0x69]),
  (2, 70, 72, [0x59]),
  (2, 70, 80, [0x9da13fc2b584e1096e144029185471fac400000005780a7012f8291859f000000008000f9e000013a80000523097c12dc000057d0afc133c24385230a74112427084990aca143800004c9090212ac2c305ac09b6124c2ac8000000011ec0000000000000000000000000000000000000000001a40000000, 0x4ae0a28167826085390a1c14482be84b70b2a15ac00004a5092612f42ab057c]),
  (2, 70, 98, [0x93e124c29d84b1094a165425b84c1000014e425f0578091a120428b849309da00002b2855909c215ac25b80000a8e133c00005ad0b5c12802a680000a1e147428884870a4615f42bf0535096e00000000000000004c4000000000000654000000000d200000000000]),
  (2, 70, 110, [0xafa12dc2ca8000000013e4289000009d4130025b80000a6a124c28b84ed0ad8160025705140b3e15ac25f04b70aac13fc2b584e10a4612802be8547096e1444240852909b6155029004930b0c15640000195000004c40000000000000000000000000001a40000000]),
  (2, 70, 116, [0xafc12f82d884e10aca112425b8000089413e425f05ae243640e422500000b5a000000005230b2a12c4225056b0a46130429c850c089215e0291857d0afc12f825b851d090e148c2d804490a9a13e42250000000000000000000000000000000000000001a40000000]),
  (2, 70, 128, [0x2a685ad000000002500523000014e429184a009f213a80c80186000000000ca8168000000000000154026201a40000000]),
  (2, 70, 140, [0x61]),
  (2, 72, 78, [0x95c12f829b055909da000029b04be096e163c28885360b0012b826d85780aac14848f211f809020000000058f096e16300000523205448c47d611e41f82000027f84ea0a4000002d084b7000000002b585200b0213fc2c3044a0000124c25b8000000000000000000000000000000000000000000000000, 0x16a02c304ed09b612dc29a8536]),
  (2, 72, 84, [0x5470000161825f05350a6c136c0000536000016002be85360a2812f82ce0511094a160826d80000ad615e029010002108000028604a50000168426d85470000132429104ff0b42151c2750521092600000000000023a00000000000000006180000000000000000b40000]),
  (2, 72, 100, [0x151c2a684ed0a7814d824c84b80a0a140025885020a9a145c289048d096212642768000000000000000000026200000000000]),
  (2, 72, 102, [0x9da1264250054d0b24154c2a38000096e000025884a50a6c156425c05110a7814d825284ea0a2e12f82d4048d0902156428a04990ad613b429185000a1814502c004e10a4416082a384ed0a24147826485820a5211282bf04930a6c13b4000000000000000000000002da0000000011d000000000000000, 0x2b70556]),
  (2, 72, 112, [0x15342d204e10a6c13b425c048d0b2012642d684b8099212e825885800a04153428b850c0a4600002a3853c098614482d685290adc153429b04b808f600000000000000000000000000026200000000000]),
  (2, 72, 114, [0xa9a15f42a38535097a000029b058f000012f829b00000ab21264000056b0902167025285170b4212f829184c90a4414502708000000013b42a385120b5a15b024680000aa6126429e04b80a3c16842bc04880a42151c2498536097c11ec000000000000000000000002da0000000011d000000000000000, 0x2948000]),
  (2, 72, 132, [0xa6a14d825c057b0000000029b058f0b3e12dc2b705560a6c000027685920ab2144427405360000148025284f30b500000275048d090216040000559093213b429105140a4647287d185380a4013240000582000014502b584ed000016000b68000000000000000000000000000000000000000000000000, 0x15dc2b5857d0ad815e02bf04b7093212802c080000a9a12c425284ed]),
  (2, 72, 140, [0x65]),
  (2, 78, 80, [0x59]),
  (2, 78, 98, [0x26200000000000]),
  (2, 78, 102, [0x92615f825b85470b1812f82ac84a50000000025b84ed095c129424980000b00112428980000a2815ac2d084b70aac163c28a056b0b0a13a80000547096e4888906851e09fe161400000000afc14d400004b7000000000000000000000000000000023a00000000000]),
  (2, 78, 134, [0x65]),
  (2, 80, 82, [0x59]),
  (2, 80, 98, [0xa5215f42bf854d0a6a12f427684b1000011842c805120a6a144c2cd8000097a169c000059009c214dc2b680000970142c28085a2000014e8000054d0a6c3f3c91c851d0a6e000000004620afa126400004ed000000000000131000000000000000000000000000000]),
  (2, 80, 100, [0x151c29a84b70a6a144c2c784b70902136c28a056b0aaa13fc27485ae09d4151c2be85110b42161425284930a6a13b40000000023a00000000000000000000000000]),
  (2, 80, 110, [0xb24000029c85900a7414d42898559097215b024084a509d4145c00005850a26156428a0499000013b425b84c90a28160027080000afa151c276851d0aee15b429c854d0932150425c84bd0a2215ac2aa84870aa8124c29a84ad096e11ec0000000000004c40000000000000000b68000000000000000000, 0x294854d]),
  (2, 80, 128, [0x69]),
  (2, 80, 132, [0x65]),
  (2, 82, 84, [0x59]),
  (2, 82, 100, [0xa22145c25b8000000000000000000]),
  (2, 84, 102, [0xb64161429185230a52153427c84a00a4015f825f04c00962129427504490b2a12f82468481094a163c28b858009da15942ac85140b42138427505230a8e144828f05a100001220291857e0a6c12f8000000000d20000000016d00000000000011d000000000000000]),
  (2, 84, 112, [0x148c2bf054709401534000050f09c214e424c856509f2136c00004930ab2000023d85950892145c25885b00a4614a40ca816d000004740348000000000000000131000000000000000]),
  (2, 98, 100, [0x59]),
  (2, 98, 110, [0x69]),
  (2, 98, 112, [0x61]),
  (2, 100, 102, [0x59]),
  (2, 100, 110, [0x61]),
  (2, 100, 112, [0x65]),
  (6, 12, 18, [0x59]),
  (6, 12, 24, [0x22]),
  (6, 12, 30, [0x22]),
  (6, 12, 36, [0x22]),
  (6, 12, 42, [0x22]),
  (6, 12, 48, [0x22]),
  (6, 12, 54, [0x22]),
  (6, 12, 60, [0x22]),
  (6, 12, 66, [0x22]),
  (6, 12, 72, [0x22]),
  (6, 12, 78, [0x22]),
  (6, 12, 84, [0x22]),
  (6, 12, 90, [0x22]),
  (6, 12, 96, [0x22]),
  (6, 12, 102, [0x22]),
  (6, 18, 24, [0x59]),
  (6, 18, 42, [0x9f2127c249849908f6129425584c3096e12f42b685550a2815e428704c00b0014e028584ff0a0a139c26d84e109f2127c249849900000550000000000000000000000000000000000000002da04c4000007d000000000000000000000000000195000000000000000000006400c3011d02d001a40168000, 0x9c213e424f8493093211ec25e85230a5215c42a9854d0aca15642af856d0aaa145027f84db09c213e424f8493093211ec25b84bd0ae2154c2a385650ab2157c2b685550a2815e428584e709b6138427c849f0926126423d84c3096e12f42a3854d0ab2157c2b685550a2815e42b705800a0a139c26d84e1, 0xa76147428885170a5e14a42b885530a1613fc28284e709c2124c24c847b0a3a144428b852f0a4615c42a985470a9a142c27f850509b6127c249849908f6144428b852f0a4614a42a985470a9a15942ac850b09fe139c27c849f0926126423d85170a5e148c29485710a8e15342b285590abe15b42858505, 0xa1613fc28284e709c213e424f8493093211ec2c4857d0b06142c27f84e709b6138427c849f092612642cd85410a6a14ec28e850b09fe141427384db09c213e424985410a6a14ec28e85110a5e142c27f850509ce136c270849f08f614d429d851d0a22145c29185290a1613fc28284e709b613e424c847b, 0x493093211ec24f8493093211ec27084f9093e124c24c84db09c213e424f849308f6139c26d84e109f2127c24c847b0a0a139c26d84e109f2124c24c847b09fe141427384db09c2127c249849908f6142c27f850509ce136c27c849f0926126423d85a1]),
  (6, 18, 48, [0x6b]),
  (6, 18, 54, [0x9f213b427984930932120425884a50956130c25b84bd0abe15b42aa84a20af2145025d050b09ce136c27084f909da127c249847b000000000aa000000000654000000000000000000016d02620000000007d0000000000000000000000000000000000000000000000320061808e8168000001a40168000, 0x9c213e424f8493093211ec26784b7097a15dc2b585710aa6151c2a685650ab2142c27f84e709b613b4279849f0926126426484c3096e12f42b885530a8e15342b285590abe15b4285850509ce13e427684f3093e124c23d8487094a12ac26184b7097a15942ac855f0ada15542c905790a1613fc26d84e1, 0x96e14ec28e85110a2e14bc28584ff0a0a139c26d84e109f213cc24f847b0986147428885170a5e148c294850b09fe141427384db09c213b4279849908f612ac28885170a5e148c29485770ad6142c27f850509ce136c27c84ed0926126423d84a50a2e14bc29185290aee15ac2b885530a1613fc28284e7, 0x9ce136c27084f909da13cc24f8493093211ec2ab050509ce136c27084f909da13cc24f8493093211ec2d0850b09fe141427384db09c213e427684f3093e124c24c85a70b1e142c27f850509ce136c27084f909da13cc24f849308f612f429a853b0a3a144428584ff0a0a139c26d84e109f213b424f8493, 0x4f9093211ec2708493093211ec26d849f0926126423d84e709e6127c249849908f6141427684f3093e124c24c847b09fe13e427684f3093e124c24c847b0a16138427c84ed09e6127c249849908f612e826d84e109f213b4279849f0926126423d84ae]),
  (6, 18, 60, [0xb36127c249849908f6120429484cf0962129425584c3096e12f42b68555095c15e428584e109f213b42798595093e124c24c847b000000000000000000000000000000000000000c80186023a05a0000007d00000000000000002a80000000000000000000000000002da04c40000195000001a40168000, 0x9b616b424f8493093211ec26a84cf0956130c25b84bd0ae2154c2a385650ab2142c27f84e709e6169c24f8493093211ec28884c9094a12ac26184b7097a151c2a685590abe15b4285850509da13cc2be849f0926126423d848709aa12c425284ab098612dc25e85650abe15b42aa858609fe13e427684f3, 0x94a130c28885170a5e148c29485300a16141427384db09c213b424c847b096212ac25e852f0a4614a429805770ad613fc28284e709b613e4249849908f6133c25284b7097a14a429805770ad615c428584ff0a0a139c270849f0926126423d84c90962130c25b84bd0aee15ac2b885530a9a142c27f8505, 0x9fe136c27084f909da13cc2c8049f093211ec2d6850b09ce136c27084f909da13cc29a8493093211ec2d3857d09fe141427384db09c213e42768517093e124c24c84c3097a14ec28e85110a2e142c27f850509b6138427c84ed0a9a12ac25b851d0a22145c29785230a1613fc27384db09c213e4279847b, 0x4f3093e11ec276855f093211ec27c84f30926126423d84e109da127c249849908f6136c27c8489093e124c24c847b09ce138427985a1093e124c24c847b09fe139c27c84ed09e6160c24f84930932142c28284e109f213b4279858f093e124c23d8514]),
  (6, 18, 66, [0xb36163c24f849308f6120424384cf0962129425584b7097a157c2b6855509d413fc28284e709f213b427985950b20127c24c847b000000000000154000000000000000000000000b6813100000000000007d000000000000000000000000ca8000000000000000190030c04740b40000000001a40168000, 0x9da13cc24f8493093211ec26a84c9098612dc25e85770ae2154c28584ff0a0a139c27084f909da168424f8493093211ec2888517094a12ac26184b70a8e15342b285590a1613fc27384db09c213cc2be8583093e124c24c84870a5e12c425284ab098612f42b285590abe15b4285850509ce136c27684f3, 0x94a12ac28885170a5e142c28284e709b6138427c84ed0a9a159424f847b0962129428b852f0a4614a427f850509ce136c27084f909e615642af849908f6133c25884bd0a4614a4298050b09fe141427384db09c213b427985010926126423d84c9099e12dc25e85300a2615ac28584ff0a0a139c26d84f9, 0xa16138427c84ed09e614d424f8493093211ec2c4857d09ce136c27084f909e6144428b849f092612642be85830a0a139c26d84e109da13cc2978523093e124c23d84bd0b3613fc28284e709b613e427684f30a5214c024f849908f612ac261851d0a22142c27f84e709b6138427c84ed09e6151c24f8493, 0x4f30aca11ec27684f3093211ec27c84ed0926126423d84db09c2169c24f84930932139c26d85890afa127c249847b0a0a139c27985830b36127c24c847b09fe141427684f30b1e1654249849908f6142c27f84f909da13cc2c8049f0926126423d85a1]),
  (6, 18, 78, [0x6c])
]

private def rChunk_14 : List (Nat × Nat × Nat × List Nat) := [
  (6, 18, 84, [0xb38127c249849908f6120424385300a26135426484cf094a12ac26184b7097a141426d84e109f216702868489093e124c24c847b0000000000000000000000000000000320061808e816800000000000007d000000000000000000000000aa0000000000000b68131000000000ca8000000001a40168000, 0x9e615642af8493093211ec28e85110a5e135425884a5095612dc25e850509ce136c27084ed09e6169c24f8493093211ec28885170a4614a426784b1094a130c25b84bd0a0a139c26d84f909da13cc2ca849f0926126423d84870a5e14a429804c9099e12c425584c3096e12f428284e709c213e42768590, 0x9aa132425884a5096e12f428284db09c213e427684f30ad6154c2a3854d0a82135426784b1098612dc25e84e709b6138427c84ed09e6151c2a6856508f614d429d84c9099e12ac26184b70a0a139c26d84e109f213b42a685650ab2126423d853b0a3a135426484a50956130c25e850509ce136c27084f9, 0x9b613e4276859c0b22143424f8493093211ec28284e709c213e428084e90afe14d424f8493093211ec25b84bd09ce136c27684f30a6a14742888517093e124c24c84c3096e141427384f909da13cc28885170a5e148c24f849308f612ac26184bd0a0a138427c84ed0a2e14bc29185290a60127c24c847b, 0x49f092611ec2b88553093e124c2a985470aca127c23d85470a9a15642af849908f613b427985a70b12127c249849909f213b42c4857d0b1e127c249847b09c213e427985830b2a164024f849908f6136c27084ed09e616402ce04890926126423d84e7]),
  (6, 18, 90, [0xb381224249849908f6120424385290a60135426484cf094a12ac26184b7097a138427c84ed09e6165428685a9093e124c24c847b00000000000000000000550000000002da04c4000000000000000000007d000000000000000000006540000000000006400c3011d02d000000000000000001a40168000, 0xaca15642af857d0926126428e85110a2e14bc25884a5095612dc25e84db09c213e427985590abe15f42c1849f092611ec28885170a5e148c26784b1094a130c25b84bd09b6138427684f30afa160c2cd8590093e126423d84870a5e148c29484c9099e12c425584c3096e12f426d84f909da13cc2cd858f, 0x99e12c425284ab09c213e427685290a60144c2868537093e124c24c847b0972135426484cf096e12f426d84f909da13cc28085770ae2154c2a3849f0926150429a84d50992130c25b84bd09c213e427684f30ad6154c2a3854d0aca127c23d853b0a3a144428b84a50956130c25e84db09c213e4276854d, 0x9b6138427c857f0a1a150424f8493093211ec26184b7097a136c2a085350a76144428b849f0926126425584c3096e12f4279853b0a3a145c2978523093e124c23d84a50956130c25b84ed09e6144429785230a5214c024f849908f612c425284ab098613e427684f30a4614a429805130912124c24c847b, 0x493093211ec2b885530a8e15342a985470a9a159423d85470a9a15942ac849908f613b4279855f0afa127c249849909f213b427985830b38127c249847b09c213e427684f30b22122424f849908f6136c27084f909da14342bf84890926126423d84bd]),
  (6, 18, 96, [0x912127c249849908f6120424385290a60144c25f84b90992133c25884a50956130c25b84f909da16542bf8489093e124c24c847b000000000000000000000000000190030c04740b40000032a0000000007d000000000000000000000000000154000005b40988000000000000000000000001a40168000, 0x9e6151c2a68559093211ec28e85110a2e14bc2918529099e129425584c3096e12f427c84ed0a9a15942af8493093211ec28885170a5e148c2948530099212c425284ab098612dc25e84f909e615642cd849f0926126423d84870a5e148c29485300a26135426784b1094a12ac26184b7097a13b4279858f, 0x99e12c425284ab098612dc27685170a5e148c29485300a26122424984990a8214d429d84d50992133c25584b7097a13e427684f30a0215dc2b885530a9a14d429d851d0a22135426484a5098612dc25e84f909da13cc2b585530a8e159423d853b0a3a144428b852f09aa12c425584c3096e12f427c84ed, 0x9da13cc2c785950b2016a424f8493093211ec25e84f909da13cc2c8059c0afe122424f8493093211ec25b84bd09f213b427985010a1a150429a849f0926126423d84ab098612dc25e84f909da150429d851d0a22145c24f84930932129425584c3096e12f427c85350a3a144428b852f0a46127c249847b, 0x493093211ec24f8493093211ec244849f0926126423d856b0ae2154c2a3849f0926154c2a3854d0aca15642af84990a8e15342b285590abe166c249847b09e615942ac855f0b36163c24f849908f613b4279855f0b36163c2ca84890926126423d84f9]),
  (6, 18, 120, [0xab2157c249849908f6120424385290a60144c29885370a0a139c26d84d50992133c25884ab098612dc2af856d093e124c24c847b000000000000000000006400c3011d02d00000000019500000000000007d00000000000000000000000000016d026205500000000000000000000000000001a40168000, 0x96e15dc2b585710a8e153428e85110a2e14bc291850b09fe135426484cf0962129425584c3097a15c42a9854d0aca11ec28885170a5e148c29485300a16136c26a84c9099e12c425284ab096e12f42a385650ab2126423d84870a5e148c29485300a2614c427384db09aa132426784b1094a130c25b84bd, 0x9b6135426484cf0962129425585110a2e14bc29185290a60127c24c847b0a0a139c26d84d50992133c25884b7097a14a429805130a6214dc24f8493093213fc28284e709b6135426484cf098612dc25e85130a6214dc28f85ad093e124c23d853b0a3a144428b850b09fe141426484cf0962129425584c3, 0x98612dc25e85590abe15b424f8493093211ec25284ab098612dc25e856d0aaa122424f8493093211ec25884a50956130c25b84bd0b16150429a849f0926126423d84c9099e12c425284ab098612dc29d851d0a22145c24f84930932135426484cf0962129425584c30a3a144428b852f0a46127c249847b, 0x493093211ec24f8493093211ec244849f0926126423d85ad0b42127c249849908f615f42bb856b0ae2154c2a3849f097a15ac2b885530a8e15342b2847b096e12f42a985470a9a15942ac849908f6130c25b84bd0a9a15942ac855f0926126423d84ab]),
  (6, 18, 126, [0xaca15642b684930932120424385290a60144c298853709b6138427c84d50992133c25284ab098612dc25e855f0aaa127c249847b000000000ca8000000005b4098800002a80000000000000000000000007d000000000000000000000000c80186023a05a00000000000000000000000000001a40168000, 0xb1215f42c1849f0926126429d851d0a22142c27f850509ce132426784b1094a12ac26184bd0aee15ac2b885530a8e124c28e85110a2e14bc28584ff0a0a135426484cf0962129425584b7097a15c42a985470a9a127c23d84870a5e148c29485300a26142c27084f909aa132426784b10956130c25b84bd, 0x9b6138427c84d50992133c25884bd0a4614a429805130912124c24c847b09ce136c27084f909aa132426784b7097a14c028985310a6e127c249849908f6141427384db09c213e426a84c9098612dc25e85310a6e147c2d0849f0926126423d850b09fe141427384db09c213e425284ab098612dc25e85a1, 0x94a12ac26184b7097a15b424f8493093211ec26784b1094a12ac26184b7097a14d424f8493093211ec26a84c9099e12c425284ab098614742888517093e124c24c84f909aa132426784b1094a12ac28885170a5e148c24f849308f6138427c84d50992133c25884a50a2e14bc29185290a60127c24c847b, 0x493093211ec24f8493093211ec2d6849f0926126423d85a10b4e127c249849908f612dc25e856b0ae2154c2a3854d098612dc25e85530a8e15342b2847b0956130c25b84bd0a9a15942ac849908f6129425584c3096e12f42ac855f0926126423d84b1]),
  (6, 18, 138, [0xaca15642af849908f6120424385290a60144c28584ff0a0a13b42ca859009aa133c25884a50956130c25e855f0ada124c24c847b00000000000000002da04c4000000000000550000000000000000000007d000000000000195000006400c3011d02d000000000000000000000000000000001a40168000, 0xb1e16542c8049f093211ec28e85110a1613fc28284e709b613842c484c9099e12c425584c3096e12f42b88547093e124c28885170a5e142c27f850509ce136c2be84d50992133c25284ab098612dc25e854d0aca127c23d84870a5e148c294850b09fe141427384f30b1e135426484b1094a12ac26184b7, 0x9c213e427684f30a8214d426a84c9098612f429885ad093e124c24c847b09ce136c27084f909da13cc2888517094a130c25b84bd0afa160c24f84930932141427384db09c213e427684f30a5e12c425584c3096e160c2cd858f093e124c23d84ff0a0a139c26d84e109f213b427984cf094a12ac26184bd, 0x992133c25884a50956130c25b849f093211ec2a3854d09aa132426784b1094a12ac288849f0926126427985650ab2135426484cf0962129428b8523093e124c23d84ed09e6157c25c84d50992133c25884bd0a5214c024f849908f613e427684f3095a12e426a84c9099e12dc29805130912124c24c847b, 0x493093211ec24f8493093211ec2d3849f0926126423d85890afa127c249849908f615f42c1859b093e124c24c847b094a12ac26184b7097a154c2a3854d099e12c425284ab098612dc25e85590932132426784b1094a12ac26184b7097a124c23d84d5]),
  (6, 18, 144, [0x95612dc25e856508f6120424385290a60142c28284e709b6138427985950b20167025c84c9099e12c425284c3096e12f424c847b000000000000190030c04740b40000000000000ca800000000000000007d000000000000000000005b40988000000000000000154000000000000000000001a40168000, 0x96e160c2cd849f092611ec27384db09c213e427685170a5e148c29484cf0962129425584c3097a163c2ca849f093211ec28885170a1613fc28284db09c213e427685830b36163c26a84c90962129425584c3097a151c2a684870a5e148c28584ff09ce136c27084f90b36163c2ca859009aa133c25884a5, 0x9e615942ac855f0972132426784b1094a12dc25e85290a60127c24c847b09da13cc2af84e9095a135426484cf0962130c25b84bd0a2616b4249849908f6138427c84ed09e614d428e851109aa132425284ab098612dc25e857d093e124c24c84db09c213e427684f30a22145c29784d50962129425584c3, 0x99e12c425284ab096e12f42ac855f093211ec26a84c9099e12c425284c3096e12f42b68493093211ec2b584d50992133c25884ab098612dc25e849f0926126423d85530a8e153426a84c90962129425584c30a22145c24f84930932151c2a685650ab2135426784b1094a12ac25e852f0a46127c249847b, 0x493093211ec24f8493093211ec2be8583093e124c24c84bd0b36163c24f849308f612dc25e85950b20127c24c847b098612dc25e859c0912124c24c847b0962129425584c3096e154c2a3849f0926133c25884a50956130c25e854d0aca127c23d84c9]),
  (6, 18, 156, [0x94a12ac26184b7097a1204243850b09fe136c27084f909da13cc2ce050d097e15fc25c84d50992133c25884a50956130c25b847b000000000c80186023a05a0000000000000000000000000000000000007d00000000000000002da04c4000000000000000000019502a800000000000000001a40168000, 0x96e12f424f8493093211ec27084f909da13cc28b852f0a4614a42d684c9099e12c425284c3096e12f424f8493093211ec26d84e109f213b429785230a5216b42d084d50992133c25884ab098612dc25e849f0926126423d84870a1613fc28284e109f213b4279859b0b2016702c884ad09aa132426784b1, 0xa8e15342b285590a6a14ec26a84c9099e12ac26184b7097a124c24c847b09e615942ac855f0a76147428884d50992129425584c3096e127c249849908f613b4279855f0a82147428885170a5e135425884a50956130c25e849f0926126423d84f909da13cc29a85110a2e14bc2918529099e12c425284ab, 0x972135426484a50956130c25b84bd093211ec2c585770ad6135425884a50956130c25b8493093211ec2b585710aa6151c26484cf0962129425584bd093e124c24c85710aa6151c2a684d50992133c25884a5096e12f424f849308f6154c2a3854d0aca150426a84c9099e12c426184b7097a127c24c847b, 0x493093211ec25b84bd093e124c26184b7097a127c23d84ab098612dc25e849908f6129425584c3096e124c24c847b0962129425584c3093e124c24c847b09aa132426784b1098612dc25e849f092612e426a84c9099e12ac26184b7097a127c23d84ad]),
  (6, 18, 162, [0x956130c25b84bd0926120424384ff0a0a139c26d84e109f213b4279857f097e12b425c84d5099e12c425284ab098612dc25e847b000000000b6813100000000000000000000000000015400000000000007d000000000ca8190030c04740b40000000000000000000000000000000000000001a40168000, 0x956130c25e8493093211ec26d84e109f213b4279852f0a4614a42d085a709aa132425884a5095612dc25e8493093211ec27384db09c213e427684f30a5216842d385890b20135426784b1094a130c25b84bd0926126423d848709fe141427384db09c213e427684f30b3612fc2bf84b909aa132425884a5, 0x9e615942ac855f0a6a14ec28e85110a2e14bc25284ab096e12f4249847b09da13cc2af85350a76147428885170a5e148c25884a5098612dc25e849908f613e427684f30a76147428885170a5e148c29484cf096212ac26184b70926126423d84e109f213b427985110a2e14bc29185290b42132426784a5, 0xb5e15dc2b584d50992133c25884a5095611ec2bb856b0ae2154c2a3854d09aa132426784b1092612642b585710aa6151c2a685650ab2135426484cf097a124c23d85710aa6151c2a685650ab2157c29a84d5099212dc25e849908f6151c2a685650ab2157c29a853b0a3a144428b84ab098612f42498499, 0x493093211ec25e8493093211ec25b84bd0926126423d84c3096e12f4249849908f612ac26184b7097a124c24c847b094a12ac26184b7097a124c24c847b0962129425584c3096e12f4249849908f6162c25684b909aa132426784b1094a12ac26184bf]),
  (6, 18, 168, [0x956130c25e849908f61204243850509b6138427c84ed09e616542c8059c0afe16742d1853e095a12e426a84c90962129425584c3000006400c3011d02d00000000000000000654000000000000000000007d00000000000016d026200000000000000000000000000000005500000000000001a40168000, 0x96212ac26184b7097a126427684f30abe147428885170a5e148c29485a70b12135426484cf094a12ac26184b7097a11ec27c84ed09e6144428b852f0a4614a42d385890afa163c26a84c90962129425584c3096e126423d84e109f213b428b852f0a4614a42d385890afa160c2ca859009aa133c25884a5, 0xad615c42a9854d0aca15642af853b09aa132426784ab098612dc24c847b0ae2154c2a385650ab2157c29d851d0a22135426484a50956130c25e849908f6154c2a3854d0ab2157c29d851d0a22145c29784d50962129425584b7097a126423d84f30aca156429d851d0a22145c29785230a52169c26484cf, 0x95a12e426484cf0962129425584c3096e12f425f85af095a135426484cf0962129425584c3096e11ec2d784bf0adc15ac26a84c9099e12c425284ab0986126423d84ae0aee15ac2a985470a9a135426484cf0962129425b84bd093215dc2b585710a8e15342b2855909aa132426784b1098612dc25e847b, 0x4b7097a126426184b7097a11ec25584c3096e126423d84a50956130c25e849908f612c425284ab096e12f424c847b099e12c425284c3096e12f424c847b0992133c25884ab098612dc25e849908f6135426484cf094a12ac26184b7097a126423d858b]),
  (6, 18, 180, [0x94a12ac26184b7097a13e427685170a5e148c2be85830b36163c2ca8590097e15fc25c84d50992133c25884a50956130c25b84bd0320061808e816800000000000000000000000000000000000000000007d000000000b68131000000000000000000000000ca8000000000000aa0000000001a40168000, 0x962129425584c3096e12f42a3854d0ab2157c288852f0a4614a42be85830b36164026a84cf0962129425584c3096e12f427985650abe144428b85230a5215f42c1859b0b1e167025c84c9099e12c425284ab098612dc25e84ed09e6144428b852f0a5215f42c1859b0b1e16542c884ad09aa132426784b1, 0xaee15ac2a985470a9a15642af85110a2e14bc26a84b1094a130c25b84bd0ad615c42a3854d0aca157c28885170a5e148c29484cf096212ac26184b7097a15c42a9854d0aca156428885170a5e148c294857d0992133c25284ab098612dc25e85530a8e15942ac855f0a2e14bc29185290afa160c26a84c9, 0xa04164825684b90992133c25884a50956130c260057a097e14502bb84d50992133c25884a5095612f42c9053e0aee15ac2b885470a9a135426484cf0962130c25b850e0a2815ac2b885530a9a15942ac84d50992133c25584c3097a14502bb85710aa6151c2b285590abe144426a84c9094a12ac25b84bd, 0x4ab098612f425284ab096e12f426784b10956130c25b84c9099e129425584c3097a135426484b1094a12ac25b84bd0972135426784b1094a130c25b84bd095a12e426484cf096212ac26184b7097a162c25684d50992133c25284ab098612dc25e8520]),
  (6, 18, 186, [0x69]),
  (6, 18, 198, [0x65]),
  (6, 20, 30, [0xafa139c23d8000000015f428584ff09261264000057d0a6a147428884db09c213b42be857e0a6c144828f00000a6e000027405840a2215ac2a985470a3e122825704db000047947d285120a8e144c29b851f0a40000000005210000136c00000000000000000000000000000000000000000000008e8000, 0x27084990804136c249847b0000148827f84e709b60000000050b]),
  (6, 20, 48, [0x8f60000000057e0a00143024984991f2e3e24251057e0a6a14742888000000000002c180000a6c144828f04db09c213b4000057e0a221124200848a0aa8139c000053e000046e491c0511000015b02a685540914145025d000009c200000000000000000000000000000000000000000000004c40000000, 0x4e70000126429f0000092611ec24500000a1813a02bf00000b12140027084e8]),
  (6, 20, 56, [0x9b613842768000000000000000000]),
  (6, 20, 90, [0xa8e155023d84db09d014342bf84e709c215fc286847b09fe140028084e9092612647eb8fcf094a000028e85110a4200000000fd71f9e15fc00004e709b6147c00000000a8e144428904b1094a136c27084ed0afa1488000000002620000000000000000000000016d023a00000000000]),
  (6, 20, 120, [0xa1a0000000000008f648fc91f04c9000013a425b80000000124c24c84db09d0129429a851d0a22145024504ae23783e5c7e090152000000027384e80a6c12ac28f00000a6e000000005110a24145027f84e709b6129425584b70a8e0000000011d000000000000000000000000000000000000000000000, 0x2d084620ad616242c18553093215f42c20547092611ec25285540afe15542bc85221f2e3e9425884ab]),
  (6, 20, 160, [0x94a130c25b8000097200002588559098611ec2b5856c0000132425884a50926126427480000ab214d428e8511096e12f42be8fca205400002ac80000a6c144828f04be097015f800005590000144422485ad0b4216b82608521096e00000b68000000000000000000000000000000000000000000000000, 0x163c2c800000b5812e025e84990b0a12f825b849308f612b42610000]),
  (6, 20, 174, [0x944000026784a50956000028a0000099212c4252847b00001408000054d0992133c24984990a1a00002a685350a3a1444255857d097a154c2a680000a6c144828f04ac096212e0000054d000014442d684010b12162829084c1095600000988000000000000000000000000000000000000000000000000, 0x5ac097012f400004b1000012642d484ac0956124c23d84bf]),
  (6, 20, 180, [0x94a000025f84a209aa151c258847b00001308275054709aa132424984990a2800002a385350a3a144425284ab096e46f080000000a8e000029b05120a3c15f825604be0000403c7d285470aa814442d085890afa147c0000000094a000008e8000000000000000000000000000000000000000000000000, 0x585097c12dc2d484ac095612642bf8402094a124c23d85200a74145026484b1]),
  (6, 24, 30, [0x59]),
  (6, 24, 54, [0x93e124c24c854108f6145c26784b1094a12ac2a684c3096e12f42af856d0aaa145027f84db09c2160c27c849f0926126429d847b000000000000000000000000000000000000000c80186026200000b4006900000000000015400000000000000000000000000000002da000008e819500fa00000168000, 0x9b6127c2498499094011ec24384a50a46130c25b84bd0aa6151c2a685540ab2142c27f84e709f2127c24984990afa11ec24084b1095615c426184b7097a15342aa05650abe150c28585000b4e13e424f84930932128023d848d0a4612942558553098612dc25e85650ab2150c2b685550a0a13842c484f9, 0x94a12dc28885170a2414bc29185290a1613fc2a384e709b613e4250047b0962130c25e85120a5e148c29485710ad8142c282850009ce13a024c84a008f614d428884b7097a148c29485710ad8154c2a384ff0a0a156427084930932168423d84cf0956130c25b84bd0ae215b02a985470a9a142c27f8505, 0xa0a139c26d84e109d013e424f8493093211ec2bc84ff0afa139c26d84e10a8213e424f84930a2211ec2d385830a1613fc282853b09ce136c2708517093e124c24c85830a6a14f028e85110a2e142c27f85050a52136c2708547092612ac25e851d0a22145c289052f0a1613fc28284e709b6138424f847b, 0x54d093211ec2708493094011ec26d849f0932128023d84e709f2124c24c85ad08f6157c274049f092612642d3847b0a0a138427c849f092612642c4847b09fe136c2d084f9093e124c24c858308f614502d084db09c215f427c849f0926126429a8532]),
  (6, 24, 66, [0x6b]),
  (6, 24, 84, [0xb2a127c249854108f6145c24084870a60133c2b884b10956142c26184b7097a136c270858309f213cc2c8059c093e126429d847b00000000000000002a80000000000002da000008e8000000000000000069000000000000000000006540000000000006400c30131000005a0000000000fa00000168000, 0xb5a15942ac84930b0611ec24385110a2e132425284ab0a1612dc25e84e709b6138427c84ed09e616242c184930932165424085170a24135425884a50956130c25b84bd09ce136c2ac84f909da13cc2c2049f0926126423d848d090e14bc29485770962129428584c3096e12f427384e10b1213e4276859b, 0x99e12c4252850b09ce136c27084f909da13cc2898577093e124c24c854709aa133c29d84a5096e12f427384e109d013e427684f30aa6151c24f84930ab2150426484cf0962130c25b84bd09b613842b584f909da151c2a685ad093e126423d853509aa132428b850b098612dc27384db09c213a027c84f3, 0x9ce136c2c785850a8214d424984990a2211ec28584b7097a136c27684f30a78144424f84930932148c25584c3096e139c27c84ed09e6145c289049f0926126423d84a50a16130c25e84e809f213b4289052f0a46127c24984a008f612c4255850b096e138428884f909e6148c2948530093e12642b5847b, 0x49f093215c427985470a9a124c276854d0b5a127c23d84f909e615942af84a008f6138427c84ed0afa124c24c84a009b6157c27c84f3093e124c24c847b09ce13842be84ed0b20127c249853508f612f426d84e109f21670274849f0932128023d84b7]),
  (6, 24, 90, [0x93e124c24c854108f6145c24084870a5214c028984c9099e12c425284ab0a0a130c25b84e10b0613cc2c2849f0926126429d847b000000000000000000000000000190030c04c40000168032a00000000069000000000000000000000000aa0000000005b4000011d00000000000000000fa00000168000, 0x9f213cc2d3855f0b1e11ec24385110a2e144826a84cf0962129428284c3096e12f4270854709da13cc2c18499094011ec24085170a2414bc29184c9095812c42558505098612dc25e84e109f213b42c204930932128023d848d090e14bc291852909aa133c2bb84a50956141426184b7097a156427c859b, 0x99e12c425284ab0a0a12dc270851709da13cc29485300912144c24984990a82135426484cf0a22129428284c3097a138427404f909da13cc2a98547092614d429e04d50992133c25884ab0a0a12dc25e84e10ad613e427685470a9a127c23d853b0a3a144426a84c90a46129425584c3096e12f427084e8, 0xabe13e427684f30b2a167024f84990a6a11ec25b84e109d013e42768590091216442498499094011ec26184bd09c2163c27c84f30a02150424f84930932144423d84ab098612dc25e84e109f213cc29d851d0a22127c24984990a46129428284c3096e12f42a084ed09e6144428b8512093e124c24c847b, 0x493094011ec24f84990ad611ec2bb849f092612642a385710aa6151c24f84930ab213cc2a3854d0b4e127c24c847b09f213cc2b285590abe127c24c85950a9a13b4279855f0b06166c249849908f6138427c84ed09e616102c7849f0926128023d84bd]),
  (6, 24, 126, [0x97a15942af854108f6145c24084870a5214f428585a709b6138426a84c9099e13cc25284ab0a9a130c25b84bd0912126429d847b00000000000000003200618098800002d000000000000000000000000069000000000000000000000000b68000023a05500000000032a0000000000000fa00000168000, 0xb1215f424f8493093215c424385110a2e142c282852909c2132426784f30962129425584c3096e12f42a985470a9a124c24085170a2414bc27f850509b6135426484cf09e612c42528571098612dc25e854d0aa8127c23d848d090e14bc291850b09fe139c27084d50992133c27984b10956154c26184b7, 0x9ce138426a84c909e612c428884b7097a148c2948530093e12642d0847b0abe136c27084d5099e13cc25584c3096e12f429804890a26124c24c84a008f6141427384db09c2132426784a50a46130c25b84bd0a2616b424f8493093215f423d850b0a0a14ec27384e109aa13cc25284ab0970130c25b84bd, 0x94a12ac25c04b7097a15542498499094011ec26784b1094a12ac26184b70a82127c24984990a2211ec26a84cf09e612c425584b8097a1474288849f0926126429184e10992133c27984a5095612dc28885170a24127c249849908f6136c26a84c9099e12c425284c3097a14482978523093e124c250047b, 0x4930b5a11ec2d68493093216242d0849f0926126423d84b70b0615dc2b584930932160c25b84bd0b2a151c24f85590956130c25b84bd0a9a155024c847b094a165426184b70aa8159424984a008f612c42558547098612f42ac849f093214d423d84f3]),
  (6, 24, 132, [0x97a1564249854108f6145c24084870a5214c028584ff0b4e160c26a84c9099e12c425284ab0a9a130c25b855f093e126429d847b00000000000000002da000008e800002a800000000000000000000000069000000000000195000006400c30131000005a0000000000000000000000000fa00000168000, 0x97a15dc2b5849f0926151c24385110a1613fc282852309ce1384264857d096212942bb84c3096e12f42a985470926156424085170a24142c27f85050a00136c26a84cf095812c42558571098612dc25e854d093e126423d848d090e14bc291850b09fe141427384f90992133c2bb84a50956154c26184b7, 0x9ce138427404f909aa132426784b1098612f424485ad092612642c4847b0abe136c270853509f2135426485170a5212dc25e85a1093e124c24c858308f613fc29a84e709b6138428884f9099212942d084c3096e15f42c1849f092612642b5853509fe141428884e709b6138427c85a1094a12ac2be84b7, 0xa8e12c425284ab0ab2130c25e84930a2211ec27c84c9099e156425884a50956130c28884930932148c2a684d50992133c25604b1094a14ec28b849f0926126423d84e109f2135426484cf0a8212c425584bd0a46127c24985ad08f6136c2af84f909aa1324267853b094a12dc2948530093e12642d3847b, 0x4930b4211ec24f8499094011ec2d08493093215f423d85a7093e124c24c84a008f612dc2c18584093e124c24c8571094a15ac26184b7097a151c2a684930ad612942558547098612dc25e855f0a6a133c25884a5095612e026184b70912126423d84c9]),
  (6, 24, 150, [0x6c]),
  (6, 24, 174, [0x956124c26184b7097a121c270851709da13cc2be85830b08166c2c78590095a12e426a84c9099e12b025884a50956124c26184b703200618098800002d000000000000000000000000000000000000000069000000000b68000023a00000000000000000000ca800000000550000000000fa00000168000, 0x94a12ac24984c3096e12f427c84f30aca157c28885a10a5e148c294857d0b08132426784b1094a12ac24984c3096e12f42a684ed09e6144428b852f0a4614a42be85830b36135426484ac096212942558493098612dc25e84e109f213b428b85a10a4614a42be85830b08163c2c804d5099e12b025884a5, 0xad615b02a9854d0a6a15642af851109aa132429184a50956130c25b84bd0ae2154c2a385350aca157c28885170b42135426784b1094a124c26184b7097a13cc2a3854d0aca156428885170b4214bc29184c9095812c42558493098612dc25e84ed0a9a14d42ac855f0a2e168429785230a521354267858f, 0x95a12e426a84c9095812c425284ab092612dc25f858b095a15ac26a84cf0a8e12c425284ab098612f42c585770ad615b02a984d50992133c2ac84b10956130c25b85140ad615c42a985470a6a135426484cf0a22129424984c3097a15dc2b8856c0a8e15342b2855909aa132426784b10956124c25b84bd, 0x4ab098612dc2528493098612f42ca84a50956130c25b84cf0962129424984c3097a132425604b10956124c25b84bd09aa133c25604a50956130c25b84bd0a86132426784b1094a124c26184b7097a12b42ce84d5099e12b025284ab0926130c25b859d]),
  (6, 24, 192, [0x65]),
  (6, 30, 36, [0x59]),
  (6, 30, 48, [0x8f6135424384a5095600002a684b8098612dc25e855f0a3e15b42aa80000a0a139c26d84e1093e124c24c84ed09e611ec000000000000000000000000000000000000003200618000011d000001f40b4000000000550000000000000000000000000000000000000002da0000098819500d200000168000, 0x12dc25e85470a9a155029885650a1613fc00004e7093e124c24c84ed09e611ec24684a50a4614a400004c3096e12f42aa05310aca156428f850b00001430270849f0926126427684f308f6132425884ab0aa600002a384c3096e12f42b285590abe16bc2b680000b5a136c270849f0926126427684f3, 0x94a130c25e8577000015ac29785230a52154c28584ff0a001594000049f09da13cc23d84b10a2212dc25e85100a5e148c29485530a8e153428585050ab21440270849909da13cc23d84870a2e130c25b8000097a14a42a985470a9a155029884ff0a0a000026d8493093213b4279847b090212ac29784c3, 0xa6a142c22504ff0a0a147428884e709b613842498499089415f429d85950a3a000028885170a1613fc28285230a52136c270800009da160c25e851d0a22100828b85770ad6142c27f85050aa6139c26d8402093211ec25584b70a22145c00005770ad614bc291850b09fe141428604e70000124c279847b, 0xa1c13fc2c4857d0a74139c26d84e1093e124c24c84ed08f63e787c48fcf1ff23e247e08feb1ff23e247e40fa51fd63fe47c48fde1f2e3e947f58ff91f123f907e78f9e1f2e3e947f58ff923e648509068fc81f823f3c7cf0fa50000000000000000a6a00000000000000016ac2c0859f000014e425e8583, 0x139c24984ed09e6000023d8559093e1264276800009e611ec2af84e10926126400004ed09e611ec28284db093e124c2d6049909da13cc23d84ff09ce138424f85820926126427684f308f6142c2d684db09c2168024f8493093213b4279847b0a86141428604e70000136c270849f0926126427684f3, 0x9c213b423d8feb1ff23f3c7cf0fa500000000000000009b61264279847b]),
  (6, 30, 60, [0x53]),
  (6, 30, 66, [0x9f2127c24984990a6a145c24084cf09621294255854d0970130c25b84bd0a1613fc282850c09ce13842c204f9093e124c29d847b000000000aa0000032a00000000000000005b400001310000000003e8000000000000000000000000000000000000000000c8018600000474000016800d200000168000, 0x9d013e424f84990b4e11ec26784b10956130c25b84bd0a1613fc28285530a8e139c26d84e10ab213e424984a00b5011ec2408517096214a42b884c3096e12f428584ff0a0a14002b284e709c2168427c84930932160c2c20511090e148c25284ab0aa6151c26184b7097a142c27f85050b5a139c26d8589, 0x956130c25e85050a22145c27384db09c2148c29484f9093e124c2a3854d096214ec261850b09fe1414297852309ce136c27084e80aa613e424984990ab21504255851d097a142c27f85050a5215c427384db09c2151c2a6849f0926157c23d8535094a144425b84bd0a1613fc28285000a18139c26d84e1, 0xa18136c2bf04f9093e124c24c84a00a6c11ec285858909ce166c2a084f9093e124c24c851d0a2211ec25e85050a18138429a853b09f2127c24984990a2e144823d84c30a16141427384db09c2147428884f9093e124c24c85230a5215f425e84ff0a18139c26d84e10a2e144827c849f092612642b8847b, 0x547092615642a6849f093211ec27084f90926140423d84db0abe127c250058908f6139c2d684f9093215f42c1847b0ab213842aa8493093212802bf047b0abe136c274049f092612642cd854108f6141427384e109f2127c24984990a6a14ec23d84ff]),
  (6, 30, 90, [0x8f6145c24684810a5213540000571095812c425284ab0a9a12e026184b70000157c2c204f909da165424f84930a7811ec0000000000006540aa0000000005b40000131000000000000000000001f40000000000000000000000000000000000190030c0000000011d000005a0000000000d200000168000, 0x962000029484b8098612dc25e85710ad813e427680000a9a155024f84930abe11ec24684870a24135426780000962129425584be0970130c25b84bd09d0000027c84ed09e6161024f84990940144424084870a461324000056b0962129425585530a8e130c25b84bd0000156427c84ed09e6163c2498499, 0xb2a12c4252853b0986000028b851209f213b427985290a60127c24980000ae215b023d84c90a6a14ec2528511080412dc25e85230a5213e427684f30ad615c420104930932151c2a685350992133c28884a50984148c26184b7097a15dc2b584f909da13cc2610547093e124c24c85590a7613542648517, 0x16ac2cf85350a7214840000000000015ec0000000000012942c78595096e14d423104ed09e6144428b849f09261264291852908c412c425584be098612f422504f909da13cc289051e093e124c24c84a0089411ec2c784a5095614d425b80000a2213e427684f30a5e148c24f8493093200002b5847b, 0x9e6000024f84930932128029b047b0ab212dc25e858f09da000029a849f0926126428e851108f6157c26184b70b2a13e4000053b0a78127c24984990a2e144823d91ba1f123e948e391e41f2e3e947cf8f891f3c3e5c7d291f11f123f047e78fc91fe43fac7fc8fc81f823f3c90d8ff21fd63e242878000, 0xad6124c24c85470a1e000000005ab0b3e13b42a3854d0926156429d04f909e6155024f84990a4411ec2a384ed09e6156424980000b1e11ec2a684f909da157c24f80000b2a164023d84bd0aca13e4279859b00001264250054108f612dc2ac855f09da163c2be0493093214d429d847b098612f427404f9, 0x124c2b58571]),
  (6, 30, 96, [0xb2a12642a0853508f6145c24684810a5214c026a84cf09fe12c425284ab09ce136c26184bd09f213cc2c80493093214ec29e047b000000000000000000000000c801860000047400001680000000003e8000000000000000000000000000aa000002da0000098800000000654000000000d200000168000, 0x9da15342c4849f093211ec24085110a2e1354264850b096212ac27384db098612dc25e84f909e615f42ac84930b2011ec24684870a2414bc26a84cf09fe129425584e709b6130c25b84bd09da13cc2af849f0940143423d85110902121c29185290992142c25884a50956139c26d84c3096e13e4276859b, 0x99e13fc25884ab09ce130c25e84ed09e6148c2948530093e124c2b5857109aa133c28584b1094a139c26184bd09f213b427984890aee15ac24984990a8e14ec29b04d5099e142c25884ab09b6130c25b84bd09f213b427985470a9a124c2ac84870a3a144426484cf09fe129427384db098612dc25e84f9, 0x96e12f427684f30b38127c24c84a00a6c11ec27384c3096e13e427684890a6a124c24c851d0a2211ec25584db098612f427c84f30a76127c24984990a2e144823d84b10956139c26184b709f213cc2888517093e124c24c85230a5213fc25284ab09b6130c25e84ed0a2e144828f049f09261264250047b, 0x4930aee15ac24f84990ae211ec2b5849f0926151c2a684f30aa6151c24984990ab213e427985890aca127c24c8595097a13b427985590abe124c250047b096e13e4276855f0b36127c24c854108f6130c25e84f909e6163c2c804930a6a14ec23d84db]),
  (6, 30, 126, [0x97a159424c853508f6145c2468481090e14a428585050a18135426784f909da12c4255854d0970130c25b84bd092614ec29e047b00000000000000002da000009881540000000000000000000000003e8000000000000000195000006400c30000023a00000b4000000000000000000000d200000168000, 0x97a15c424f84930932151c24085110a1613fc282852f09ce135427c84b1094a12ac2b584c3096e12f42a3849f0926156424684870a24142c27f85050a18136c26784ed09621294255858f098612dc25e8554093e157c23d85110902121c297850b09fe16b427384c909f213b425884a50aa6151c26184b7, 0xab2136c26a84c9099e13e425884ab098612f4298049f092612802d4047b0abe139c26d84d50992133c27684a50a4612dc25e85a1093e12642c4857d08f6141429a84e709b6135426484f9096214a426184b7097a143424984990aee15ac23d853b09fe1414288851709ce135426784b1095612f82c484c3, 0x962129425585650ab212dc29a84990a2211ec26784ed09621294255855f098612f424985170a2411ec26a84cf09f213b425884a50a76130c28b84930932148c29484db0992133c27c84ed096212ac28e84bd093e124c24c84a008f6139c26a84c9099e13e427684a50a2212dc291849f092612642d3847b, 0x4990b4211ec24985a70a6211ec24f84990940162423d84bd093e124c24c856b0ae2130c25e856b093e124c24c85470956166c26184b7097a15342498559096212ac2a3854d098612dc2ac84930a7613b425284ab097c12e026184bd093e128023d84f9]),
  (6, 30, 150, [0xab2145c2468481090e14a428604e70000136c2c184f90b20135426480000ae212b025884a50a9a12e026184b70abe11ec000000002da00000988000000000000000154000000000000000000001f40000000000006540c8018600000474000016800000000000000000000000000000000d200000168000, 0xa2e144827c800009da14a426a84ac0962129400005950970130c25b85710ad811ec24085110a2e139c26d84e10a4616b029484ed0afa133c2c785950b581294255856b0ae212dc25e85470a9a144424084870a5e148c27384db0b4013842be84ed09aa132426785a00ad612c425284ab0a8e130c25b84bd, 0x9b615642af84f909da13cc28884020a2e132429184ab0afa160c20104b7097a163c2ca84e709c213a029b04f909da13cc000051209aa133c25284ab097c000026184b7097a128023d855909b6138428e851109f213b400004f30a46132425884a5095600002c784c3096e12f42b5847b0abe139c26d84e1, 0xa9a135426484cf0ab211882af84a50a2212f4291852908c413e427985540b40135426484cf089414f025884ab096e12f4250044a08f6151c27684f30aca156426a84c90000133c28884a5098612dc25e80000afa11ec2a684f909da13cc2af853c09aa00002648517096212e026184b70000160c2c2047b, 0xae2135426484cf0a9a12b02588000094a157c261851208f646e87c48f9e1f2e3e94800100e20723e948039000201c3e5c7c4900f200e40007cf124d1f12408c903100f24603e9492d1238202a408c911900e1f2e3e947cf8f890a72130400000000af6000000005590000143c0000000000000002768547, 0xb1e11ec92d12381f4a3e7c7c4853909820000000057b000000002c184c3096e12f42ca859008f60000252858f0b2a130c25b84bd0ad614402b8858f094a12ac2bb856b098612dc00004bd0a8e1354267856c095812c425284ab000012f826184bd0ad6132426785530a8e12c425280000956156425b847b, 0x97a162423d84b70afa160c23d84c3097a12802bf047b0afa12dc25e859b]),
  (6, 30, 174, [0x69]),
  (6, 30, 180, [0x61]),
  (6, 30, 186, [0x65]),
  (6, 36, 42, [0x59]),
  (6, 36, 84, [0x6c]),
  (6, 36, 90, [0x93e150429a853b08f6145c289048d090e1324267856c0a161294255854d097c139c26184bd0afc13e427984990a7614f029b047b000000000000000000000000c80186000004c4000000002d00000034800000000000000000000000550000000002da0000000011d00000654000007d000000000168000, 0xa8e13b424f84930abe11ec246848109aa133c297850b094a12ac25f04e7098612dc25e854d09f213cc24f84990b1e11ec28e848d090e132429185290962129428605ad09ce130c25b84bd0b1213b427984930b2a150423d85110a2e120426a84cf0aee142c25884ab0aa6151c27384c3096e159427c84ed, 0xb1e142c252850c09ce130c25e851209f213b4279849f092612642b6047b099e14d428584a50a22145c26184b70a4614a427c84ed09e6127c24c85470a9a121c26a84cf0a2e12c425285230a52130c25b84bd0af016b427c84f3092612642ac8481090e1324289050b096212ac2bb84e7098612dc25e8553, 0x98612f42c504ed09e6124c24c85360a8411ec2b284e7096e166c27c84ed093e124c250051d0a2211ec2ac855f098612f42a084f909e6127c24c85110a2e144823d84a50956163c26184bd0a7813e4276849f09261264250052f0a46142c25884ab0a76130c25b85110a2e13b4279849f092612642bb8571, 0x4990ad615b024f84930b5a151c279849f0932153423d84f909da127c24c85650ab2154c27c84f3092615642af847b097a155027c84f3092612642c78595096e12f42b284ed093e124c2ca854108f6130c25b855909f213cc24f84990a6a14f023d84e7]),
  (6, 36, 126, [0x64]),
  (6, 42, 48, [0x59]),
  (6, 42, 66, [0x8f6145c2678481090e1294255854d097c148828584c3096e12f42af85a809ce13842c185220926126427c84ed09e61654000015400000000000000000000000000016d00000000098800000fa00000000000000000000000000000006540000000000006400c3000000000474000006902d000000168000, 0xa5e142c26184bd0000151c2a6855409ce136c270849f093213e400004f30afa11ec26784870962129429185290a1612dc00004bd0a18144c24484e709b6157c2498499000013b4279858408f61324240856b096214a429805530986000025b84bd0a1816b42b284e709c2127c249800009f213b42798535, 0xa7612ac28e8511096e12f42b885230b04139c26d84e10a8e127c24984f909e615642c10487094a144428b84c3096e12f429485a00a60139c26d84e109d0127c24c84ed09e6168023d8481096212ac289050b098612dc28600000aa6151c27384db09c213a024984f909da00002d7047b091a144425284ab, 0x1ff23f747eb103823e248fc7e40fc11f9e3f247cf0fa51fe43fac7c4925a23d43f5881c1237248a49c07e40fc11f9e3e787cb8fa51ff247e0800100e246e3f747eb0fe42070483490d926f1f823f3c8ff8fa51fe43fe40000000000000000000000000000002918000000000000000000000000000000000, 0x23723e247e792291f2e3fc87f58ff9249a3e247e08fcf1f3c3e947f90feb1ff249307c492301f903f3c7cf0f971f4a3fc87f58ff923e246e88e00fc124a63e787cb8fa51fe43fac7fc8f89238046e47e40fcf24b43e787cb8fa51fe43fac9228f891fac3f9092d11e31f903f047e792371f3c3e5c7f90feb, 0x926126427c84ed09e614a4255853b098612dc288851709ce13840000571093e124c24c84f909da1534252859b0a16130c28b85120aee136c00004e10a46127c249849909f213cc23d8ff923fe3fc87f591d51f4a3fc87fc8f891f2e3e947f592221f123e787cb8ff21ff246e87c491ce1f3c3e947f58ff9, 0x9f213b42c7800008f612f42d704db09c2124c24c84f909e600002c8047b096e162427384db093e124c24c84ed000013cc288847b098615f42c204e70b36127c24984f9000013b4279851208f6142c25e85410a6a13842ca849f0932000027c84ed09e615ac23d857d098612f42cd84e709b6138424f8000, 0x9da11ec26d849f093213e42c4847b0b5a138424f849309da13cc2a08ff91f123fac9228f891f2e3fc87f58ff91f3c3e947f90feb1f123f3c7cf0f971f4a3fe48fc126f1f823f3c8ff8fa51fe43fe40000000000000000000000000000002b284db09d0127c27c84ed09e611ec000055909ce13842be8499, 0x24c84f308f6153424c84ed09e6138424984f9]),
  (6, 42, 84, [0x53]),
  (6, 42, 90, [0x926126429a853b08f6145c289048d0902133c2b884ff096212ac2a6855409ce136c26184bd0abe162824f84930a7614f02a1047b000000000000154000000000b68000000004c40000000000001f40000000000000000000000032a00000000190030c0000000011d000000000b40069000000000168000, 0x9f2124c24c85890aca156424684810a2e144827f84b10a5215c426d84c3096e12f42a3854d093e124c24c85590abe11ec28e8511090e133c297850b094a12ac2d084e709b6130c25b84bd0afa13e424f84990940150429a85110a2e120424385230a5212c425285530a8e139c26d84c3096e15942ac84f9, 0xa1613fc255853609ce136c25e851e09f2127c24984990ae215b02d6847b0a6a14ec25884a50a22145c26184b70a4614a427c849f092612642a985470a9a133c29e04ff096212ac28904db098612f42b8856c09f2127c24985470a9a155023d8481090e144428584b1094a148c27384c3096e12f42d08553, 0x9ce12dc25e854109f21264250051d0a2211ec2b28559098612dc29a853b0926126428885170a2411ec255855f09b6130c25e853c093e124c28b85120a3c140423d84b1094a14d427384c3096e144427c84930932128029785230a5213fc258853b0a78136c26185170a24127c24984990a4614a42b8847b, 0x5290ae211ec24984990aa6151c24f84930a8e153423d85530a8e124c24c85650ab212f42a6849f092615642af847b098612dc2b284f90926126429a853b09b6130c2ac855f093e124c29d853c08f6139c26d84bd0b1413e424f84a00a6c140423d857d]),
  (6, 42, 126, [0x54]),
  (6, 48, 84, [0x93213b429d858f0b2a145c28904c9091a121c29484b1094a15342aa05a2097c139c26184bd0abe127c249849909e616542a1047b000000000aa0000000000000b680000000000008e8000000001a40000000000000000000000032a00000000190030c000000001310000000003e8168000000000168000, 0x93e126427685890aca1564264848d0a2e144825884a50a4614a427384c3096e12f42a685540926126427985590abe11ec26a84c9090e147828584b10a5214c02d684e7098612dc25e85a2093e124c27684f30afc150423d85110a2e1234240852f0a46129425585470a9a12f827384c3096e15942ac8493, 0xa6a142c255850c0a3a144425b84bd0ad6127c249849909da13cc2a985470a76163c25284ab0a22145c26184b70a5e148c24f8493093213b42a3854d08f6121c2ca84b1094a145c28904e7098612f42948530093e124c24c84f30aa816b823d848d0902144428584a5095614bc29184c3096e12f42a98547, 0xaca12dc25e8535093e13b4279851d0a2211ec2b28559098612dc29d858f093213b428885170a2411ec2ac855f09ce130c25e85950926126427985120a3c12b423d84a5095614ec2c784c3096e144424f849909da13cc2b5852f0a4612c4252858f0b2a139c26185170a24124c24c84ed09e6148c294847b, 0x4f30a5211ec24c84ed0a8e153424984990a9a155023d85470a9a126427685650ab212f42aa0493093213cc2af847b098612dc2b2849f093213b429d858f09ce130c2ac855f092612642c7859508f612f827384bd0afc127c24984f30a8412b423d8589]),
  (6, 48, 90, [0x63]),
  (6, 48, 120, [0xab2145c289051e0a16120424385820a52132426784e10b0612b025884a50956160827684f30b2a127c26184bd0a6c16440000195000005b40000154000004740000000000000000000069000000000000000000000000000190030c0000000013100000000000000002d0000003e8000000000000168000, 0x9ce136c00004e1095812c427c84ed09e615ac24f84c3000012f42c2057e0aa6151c285848d0902145c26484cf0000139c2708523094a12ac27c84ed09e6160c00004c3096e12f42a6859b0b2a1474288850b0902143026a80000992139c26d85710962129425584f909da00002a3849f098612dc25e8541, 0x992133c27384e1095812c400004a509f213b424f84c3096e12f42948530000015ac23d84d50992133c26d84e80a3a000025884ab09f216b424f84c3096e12f42bb80000ae2162423d855909aa132427384e10a22100828b84a5095613cc291849f098612dc25e84020b1215f42c1847b0902121c28604c9, 0x1f4a40e091b9245249840008070ff2246e3e787d29038239c1304000050f0000148400005360000000000000000000000023084490000139c26d84e10ab21294255800009f213cc28884b7097a14042d6852f0a46000026784e709b6157c25884a5000012ac27684f3098612dc25e852f0a4614a4000047b, 0x97a1474288847b0a9a166c25884ab09da13cc225055f098612dc28885170a2411ec270858f0b2a129427c84ed000013cc24f84c30a2e144828f057f08f646e87c491c0249e3e247cb91e4242848347cf1038241a486c7c48ff91f2e3e9481c125a23fe3fac7cf0f971f4a47fc8fc0f8920003fac7fc91ff, 0x97a15f42c2047b000015c424f84c3097a154c2a380000a9a13cc2be849f096e151c2a680000b3611ec25584f909da153426184b7000012f42b28559094a12ac27c84f3093e130c00004b70ab2157c23d84b1094a12ac27684be093e000026184bd0a6c164823d85470962129427c84f30aca118824f84b7, 0x29785230a5212f429805770ae212dc25e856b0b1211ec81c11ce0982000028780000a42000026184b7]),
  (6, 48, 168, [0x65]),
  (6, 66, 96, [0x8f6145c28904d50992142c27f848d0902121c29484b1089412ac27384db09c2161024f84b7089412f427c84ed0b2011ec0000000000006400c30000000000000000000023a065403e8000000005a00000000000000000aa0000000005b40000000000000000988000000001a40000000000000000168000, 0x90e144825884a50956139c27085220a46127c2498499096e12f42c205220afc11ec26a84c9099e142c282848d090e16842d384b10956000026d84e10a8e1534249849909f2000027684f30ab2144426a84c9099e13fc2828481090e14bc29184a508c4139c26d84e10b12127c24984bd08c413e427684f3, 0x57b0000000020080000000000028785ad000013042c0859f000000000000505091a1204243851d096212ac27384db09c216b400004930932130c25b84f909da11ec00004ff0a0a123424085110a2e129425584e709b6168429d049f0926126426184bd09f2160c29d047b0a1613fc282848d, 0x1f123e947f90feb24603e948188ff91f9e3e5c7d28feb1f123f047cf0f971fe447c47c490001f9e49688188feb1ff249148038fc11f9e3e947f90feb1ff23e247dd1000201c48f8818902a20703fe48ee0fac200e400091b8fa5206240a87f58ff91f123ecc8f190071f9e3e5c7d290311fe43fac9110f89, 0x9c2159424f8499098612dc25e84ed0b40145c289047b0962129425584e709c2166c24f84930932130c25e800009da13cc2b585710a6a12c425284ab09b613842c8049f0926126425b800009f213b427985ad08f6123424084870b2a12c425284e709b613842bb849f0000126426184b7097a13b42798feb, 0x20543fac7fc8f891f2e3e948188ff21fd648887c48000000000002bd80000000100400000000000143c270857d0b06127c24c84c3097a13e427684f30b2a000026d84e109d015f82498499096e12f427c84ed0b20130823d84e709b613842a0849f0926130c25b84bd09f213cc2c1051108f612ac27384db, 0x9e614bc29184f909da13cc294847b096e12f427c84ed0a8e153426184b7097a13e4279858908f6126426184b7097a13b4279858408f6124c24c84c3096e13e4276857e0a8211ec2a3849f0926126425b84bd09da13cc2b2855923e23e247f58ff9248a3fc87f58ff91f1240c481510381ff247707d29031, 0xae216b423d84ed]),
  (6, 66, 126, [0x63]),
  (6, 66, 150, [0x65]),
  (6, 90, 126, [0x65]),
  (10, 20, 30, [0x59]),
  (10, 20, 40, [0x22])
]

private def rChunk_15 : List (Nat × Nat × Nat × List Nat) := [
  (10, 20, 50, [0x22]),
  (10, 20, 60, [0x22]),
  (10, 20, 70, [0x22]),
  (10, 20, 80, [0x22]),
  (10, 20, 90, [0x22]),
  (10, 20, 100, [0x22]),
  (10, 30, 40, [0x59]),
  (10, 30, 60, [0x53]),
  (10, 30, 70, [0x926126423d849f0926126423d84f9093e124c24c847b09b6138427c849f0926126425e850509ce136c27084f9092612dc25e850509ce136c270849f08f6129425584c3096e12f428284db093e124c0000154032a0000000016d0262000003e8000000000000000000000006400c3011d02d001a40168000]),
  (10, 30, 80, [0x6b]),
  (10, 30, 90, [0x93e124c0000ed82026404c76c11f80000121c2528000098612dc25e800009da13cc00004991db040bc8178ed823f0000024084b1000012ac26184b7000013e42768000092611ec000000002a80000000016d02620000000000000fa00000000000000006540000190030c04740b4000000d200b40000000, 0x29085b10000000076c11f8000012ac2768000093e124c24c80001db047e000004a509f20000279849f0926000023d8f971f4a3e787cb8f891fe43fac7cf0f971fac3f907e08fcf1ff2148400000000a4416c400000000a8e00000000ed81f7e3efc76c11f8000013242618000097a13e42768000, 0xa8e000000005b209f212642d90000097a124c000047b000012dc24f8000093211ec7cf0f971f823f3c7fc8522]),
  (10, 30, 120, [0x54]),
  (10, 30, 130, [0x94a12ac26184b1094a12ac23d84c9099e12c4249849909aa132426784bd092611ec26d84d5099212dc25e849908f6121c27f85050962129426184b7097a120424384ff099e12c425584c3096e11ec000000002da04c40aa00000000000003e8000000006540c80186023a05a00000000000001a40168000]),
  (10, 30, 140, [0x94a12ac25e84b1094a12dc23d84cf0962130c24c847b09aa132425284b7097a126427c84d50962130c25b84bd08f6138427c84cf0956130c25b849908f6120424384db09aa132426784a50956130c0000190030c04740b400000000000003e8000000000000b68131000005500ca8000000001a40168000]),
  (10, 30, 150, [0x214c420c82c901224984b548df1251000000002d880000000000000000000b1e0000000000021683efc7df90b42498000026d84e109f213b400004b1094a000026184b708f600000ca816d02620000000000002a80000000000000fa000000001900000061808e816800000000000000000d200b40000000, 0x96e12f400011b12498000027684f309aa132400004c3096e000023d90832498000027084f909da13cc00004a50956000025b84bd1f2e3e248070f971f4a40007cf0f971f124be0852908220b041287fc90152046400080710f91fd6407080a9007200046f47c48fcf1fd63fe480a902324a03e5c7d2917e, 0x25e847b000012dc25e847b1f2e3e942c780000b6200000000000099e12c425284ab0000000026484cf09621294000047b20b24048800100e25aa401c80011bf1f12405481192521f2e3e9482c104a2498456c8de9250000000002d880000000000000000002300493000004f309aa13242678000]),
  (10, 30, 160, [0x956130c25e84a5095612dc25e84c9099e129425584c309aa132425884a5095612f42a3854d0992133c25884c3096e13cc2b284d50992133c25584c3097a13e427685170a5e135425884a5098612dc0c80186023a05a000001950000000003e8000000005b40988000000000000aa0000000001a40168000]),
  (10, 30, 170, [0x69]),
  (10, 30, 190, [0x65]),
  (10, 40, 50, [0x59]),
  (10, 40, 70, [0x63]),
  (10, 40, 140, [0x96e000023d90fa23f047e076c10fa0000136c26a84c9000013cc000049f0986000025e847b225647e08fc0ed82256000024084e709b6000026a800009621294000049f098612dc0ca816d000004740aa0000000000000000069000000000c80000030c04c4000016800000000000007d000000000168000, 0x130c0000ed81db2000026784b1094a000024f800008f63e787cb9000201c40e080390001f4a3e247f58ff91f3c3e9481c054700000000000052100001488000000025e447e08fc108325e4000026a84cf09e600002528000096e12f4000117823f047e085a11780000138426484cf000012c400004c3, 0x25b847b1f4a40e0290800000000000000049f096e12f40000fa51f123e787d290380a44000000000000a8e000076c1289000013cc25284ab]),
  (10, 40, 150, [0x956130c25b84b10956124c25b84cf0962129424984b70992151c25884ab098612f427c84c9099e12c425584c3096e153426a84c90a22129424984c3097a121c270851709aa133c25884a50926130c0c80186026200000b40195000000000348000000005b4000011d00000550000000000fa00000168000]),
  (10, 40, 160, [0x69]),
  (10, 40, 180, [0x65]),
  (10, 70, 80, [0x59]),
  (10, 70, 130, [0x69]),
  (10, 70, 140, [0x61]),
  (10, 70, 150, [0x65]),
  (10, 80, 90, [0x59]),
  (14, 28, 42, [0x59]),
  (14, 28, 56, [0x22]),
  (14, 28, 70, [0x22]),
  (14, 28, 84, [0x22]),
  (14, 28, 98, [0x22]),
  (14, 42, 56, [0x59]),
  (14, 42, 84, [0x53]),
  (14, 42, 98, [0x12ac26184bd000005500b68131000001f40000000032a06400c3011d02d001a40168000]),
  (14, 42, 126, [0x54]),
  (14, 42, 140, [0x132426184b70320061808e8168000001f4000000002da04c40aa0195000001a40168000]),
  (14, 42, 154, [0x69]),
  (14, 42, 182, [0x65]),
  (14, 56, 70, [0x59]),
  (14, 56, 140, [0x69]),
  (14, 70, 84, [0x59]),
  (14, 70, 140, [0x61]),
  (14, 84, 140, [0x65]),
  (30, 60, 90, [0x59]),
  (30, 60, 120, [0x69]),
  (42, 84, 126, [0x59])
]

private def allChunks : List (List (Nat × Nat × Nat × List Nat)) := [rChunk_0, rChunk_1, rChunk_2, rChunk_3, rChunk_4, rChunk_5, rChunk_6, rChunk_7, rChunk_8, rChunk_9, rChunk_10, rChunk_11, rChunk_12, rChunk_13, rChunk_14, rChunk_15]

private theorem rChunk_0_ok : checkRecList rChunk_0 = true := by decide +kernel
private theorem rChunk_1_ok : checkRecList rChunk_1 = true := by decide +kernel
private theorem rChunk_2_ok : checkRecList rChunk_2 = true := by decide +kernel
private theorem rChunk_3_ok : checkRecList rChunk_3 = true := by decide +kernel
private theorem rChunk_4_ok : checkRecList rChunk_4 = true := by decide +kernel
private theorem rChunk_5_ok : checkRecList rChunk_5 = true := by decide +kernel
private theorem rChunk_6_ok : checkRecList rChunk_6 = true := by decide +kernel
private theorem rChunk_7_ok : checkRecList rChunk_7 = true := by decide +kernel
private theorem rChunk_8_ok : checkRecList rChunk_8 = true := by decide +kernel
private theorem rChunk_9_ok : checkRecList rChunk_9 = true := by decide +kernel
private theorem rChunk_10_ok : checkRecList rChunk_10 = true := by decide +kernel
private theorem rChunk_11_ok : checkRecList rChunk_11 = true := by decide +kernel
private theorem rChunk_12_ok : checkRecList rChunk_12 = true := by decide +kernel
private theorem rChunk_13_ok : checkRecList rChunk_13 = true := by decide +kernel
private theorem rChunk_14_ok : checkRecList rChunk_14 = true := by decide +kernel
private theorem rChunk_15_ok : checkRecList rChunk_15 = true := by decide +kernel

private lemma allChunks_ok : ∀ c ∈ allChunks, checkRecList c = true := by
  intro c hc; dsimp only [allChunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rChunk_0_ok
  · exact rChunk_1_ok
  · exact rChunk_2_ok
  · exact rChunk_3_ok
  · exact rChunk_4_ok
  · exact rChunk_5_ok
  · exact rChunk_6_ok
  · exact rChunk_7_ok
  · exact rChunk_8_ok
  · exact rChunk_9_ok
  · exact rChunk_10_ok
  · exact rChunk_11_ok
  · exact rChunk_12_ok
  · exact rChunk_13_ok
  · exact rChunk_14_ok
  · exact rChunk_15_ok

private def allKeys4 : List (Nat × Nat × Nat) :=
  allChunks.flatMap (fun c => c.map (fun r => (r.1, r.2.1, r.2.2.1)))

private inductive KeyTree
  | leaf : KeyTree
  | node : (Nat × Nat × Nat) → KeyTree → KeyTree → KeyTree

private def lt3 (p q : Nat × Nat × Nat) : Bool :=
  (p.1 < q.1) || ((p.1 == q.1) && ((p.2.1 < q.2.1) || ((p.2.1 == q.2.1) && (p.2.2 < q.2.2))))

private def memTree (k : Nat × Nat × Nat) : KeyTree → Bool
  | KeyTree.leaf => false
  | KeyTree.node v l r =>
    if k == v then true
    else if lt3 k v then memTree k l
    else memTree k r

private def treeToList : KeyTree → List (Nat × Nat × Nat)
  | KeyTree.leaf => []
  | KeyTree.node v l r => treeToList l ++ [v] ++ treeToList r

private lemma memTree_sound (k : Nat × Nat × Nat) : ∀ t : KeyTree, memTree k t = true → k ∈ treeToList t := by
  intro t
  induction t with
  | leaf => intro h; simp [memTree] at h
  | node v l r ihl ihr =>
    intro h
    dsimp only [memTree] at h
    split_ifs at h with h1 h2
    · have hk : k = v := by simpa using h1
      subst hk; dsimp only [treeToList]; simp
    · dsimp only [treeToList]
      exact List.mem_append_left _ (List.mem_append_left _ (ihl h))
    · dsimp only [treeToList]
      exact List.mem_append_right _ (ihr h)

private def key4Tree : KeyTree :=
  (KeyTree.node (2,20,112) (KeyTree.node (2,12,40) (KeyTree.node (2,8,70) (KeyTree.node (2,6,102) (KeyTree.node (2,6,30) (KeyTree.node (2,4,88) (KeyTree.node (2,4,60) (KeyTree.node (2,4,34) (KeyTree.node (2,4,30) (KeyTree.node (2,4,14) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,4,32) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,4,44) (KeyTree.node (2,4,42) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,4,46) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,4,72) (KeyTree.node (2,4,64) (KeyTree.node (2,4,62) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,4,70) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,4,84) (KeyTree.node (2,4,74) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,4,86) KeyTree.leaf KeyTree.leaf)))) (KeyTree.node (2,6,14) (KeyTree.node (2,4,100) (KeyTree.node (2,4,92) (KeyTree.node (2,4,90) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,4,94) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,6,8) (KeyTree.node (2,4,102) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,12) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,6,22) (KeyTree.node (2,6,18) (KeyTree.node (2,6,16) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,20) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,6,26) (KeyTree.node (2,6,24) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,6,68) (KeyTree.node (2,6,52) (KeyTree.node (2,6,42) (KeyTree.node (2,6,36) (KeyTree.node (2,6,32) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,38) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,6,48) (KeyTree.node (2,6,44) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,50) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,6,60) (KeyTree.node (2,6,56) (KeyTree.node (2,6,54) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,58) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,6,66) (KeyTree.node (2,6,62) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,6,84) (KeyTree.node (2,6,76) (KeyTree.node (2,6,72) (KeyTree.node (2,6,70) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,74) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,6,80) (KeyTree.node (2,6,78) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,82) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,6,96) (KeyTree.node (2,6,90) (KeyTree.node (2,6,86) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,92) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,6,100) (KeyTree.node (2,6,98) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))))) (KeyTree.node (2,6,184) (KeyTree.node (2,6,144) (KeyTree.node (2,6,126) (KeyTree.node (2,6,114) (KeyTree.node (2,6,110) (KeyTree.node (2,6,108) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,112) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,6,120) (KeyTree.node (2,6,116) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,122) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,6,138) (KeyTree.node (2,6,132) (KeyTree.node (2,6,128) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,134) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,6,142) (KeyTree.node (2,6,140) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,6,168) (KeyTree.node (2,6,156) (KeyTree.node (2,6,150) (KeyTree.node (2,6,146) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,152) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,6,162) (KeyTree.node (2,6,158) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,164) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,6,176) (KeyTree.node (2,6,172) (KeyTree.node (2,6,170) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,174) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,6,182) (KeyTree.node (2,6,180) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,8,30) (KeyTree.node (2,6,206) (KeyTree.node (2,6,194) (KeyTree.node (2,6,188) (KeyTree.node (2,6,186) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,192) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,6,200) (KeyTree.node (2,6,198) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,6,202) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,8,20) (KeyTree.node (2,8,14) (KeyTree.node (2,8,10) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,18) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,8,28) (KeyTree.node (2,8,26) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,8,50) (KeyTree.node (2,8,40) (KeyTree.node (2,8,36) (KeyTree.node (2,8,32) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,38) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,8,44) (KeyTree.node (2,8,42) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,48) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,8,62) (KeyTree.node (2,8,56) (KeyTree.node (2,8,54) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,60) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,8,68) (KeyTree.node (2,8,66) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))))) (KeyTree.node (2,10,58) (KeyTree.node (2,8,154) (KeyTree.node (2,8,116) (KeyTree.node (2,8,92) (KeyTree.node (2,8,80) (KeyTree.node (2,8,74) (KeyTree.node (2,8,72) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,78) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,8,86) (KeyTree.node (2,8,84) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,90) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,8,102) (KeyTree.node (2,8,98) (KeyTree.node (2,8,96) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,100) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,8,112) (KeyTree.node (2,8,110) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,114) KeyTree.leaf KeyTree.leaf)))) (KeyTree.node (2,8,138) (KeyTree.node (2,8,128) (KeyTree.node (2,8,122) (KeyTree.node (2,8,120) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,126) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,8,132) (KeyTree.node (2,8,130) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,134) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,8,148) (KeyTree.node (2,8,142) (KeyTree.node (2,8,140) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,146) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,8,152) (KeyTree.node (2,8,150) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,8,198) (KeyTree.node (2,8,176) (KeyTree.node (2,8,164) (KeyTree.node (2,8,160) (KeyTree.node (2,8,156) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,162) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,8,170) (KeyTree.node (2,8,168) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,174) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,8,190) (KeyTree.node (2,8,182) (KeyTree.node (2,8,180) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,8,188) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,8,196) (KeyTree.node (2,8,192) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,10,32) (KeyTree.node (2,10,16) (KeyTree.node (2,8,204) (KeyTree.node (2,8,200) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,12) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,10,22) (KeyTree.node (2,10,20) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,30) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,10,44) (KeyTree.node (2,10,40) (KeyTree.node (2,10,38) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,42) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,10,56) (KeyTree.node (2,10,50) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))))) (KeyTree.node (2,10,146) (KeyTree.node (2,10,102) (KeyTree.node (2,10,82) (KeyTree.node (2,10,70) (KeyTree.node (2,10,62) (KeyTree.node (2,10,60) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,68) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,10,74) (KeyTree.node (2,10,72) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,80) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,10,94) (KeyTree.node (2,10,90) (KeyTree.node (2,10,84) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,92) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,10,100) (KeyTree.node (2,10,98) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,10,128) (KeyTree.node (2,10,116) (KeyTree.node (2,10,112) (KeyTree.node (2,10,110) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,114) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,10,122) (KeyTree.node (2,10,120) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,126) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,10,136) (KeyTree.node (2,10,132) (KeyTree.node (2,10,130) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,134) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,10,142) (KeyTree.node (2,10,140) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,10,194) (KeyTree.node (2,10,170) (KeyTree.node (2,10,160) (KeyTree.node (2,10,152) (KeyTree.node (2,10,150) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,156) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,10,164) (KeyTree.node (2,10,162) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,168) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,10,184) (KeyTree.node (2,10,178) (KeyTree.node (2,10,172) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,182) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,10,192) (KeyTree.node (2,10,190) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,12,24) (KeyTree.node (2,12,14) (KeyTree.node (2,10,200) (KeyTree.node (2,10,198) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,10,202) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,12,20) (KeyTree.node (2,12,18) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,22) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,12,32) (KeyTree.node (2,12,28) (KeyTree.node (2,12,26) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,30) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,12,38) (KeyTree.node (2,12,36) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))))))) (KeyTree.node (2,14,184) (KeyTree.node (2,14,20) (KeyTree.node (2,12,132) (KeyTree.node (2,12,84) (KeyTree.node (2,12,62) (KeyTree.node (2,12,50) (KeyTree.node (2,12,44) (KeyTree.node (2,12,42) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,48) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,12,58) (KeyTree.node (2,12,56) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,60) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,12,72) (KeyTree.node (2,12,68) (KeyTree.node (2,12,66) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,70) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,12,80) (KeyTree.node (2,12,78) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,82) KeyTree.leaf KeyTree.leaf)))) (KeyTree.node (2,12,114) (KeyTree.node (2,12,100) (KeyTree.node (2,12,92) (KeyTree.node (2,12,90) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,96) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,12,110) (KeyTree.node (2,12,102) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,112) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,12,124) (KeyTree.node (2,12,120) (KeyTree.node (2,12,116) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,122) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,12,128) (KeyTree.node (2,12,126) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,12,172) (KeyTree.node (2,12,152) (KeyTree.node (2,12,142) (KeyTree.node (2,12,138) (KeyTree.node (2,12,134) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,140) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,12,146) (KeyTree.node (2,12,144) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,150) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,12,164) (KeyTree.node (2,12,156) (KeyTree.node (2,12,154) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,162) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,12,170) (KeyTree.node (2,12,166) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,12,190) (KeyTree.node (2,12,182) (KeyTree.node (2,12,176) (KeyTree.node (2,12,174) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,180) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,12,186) (KeyTree.node (2,12,184) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,188) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,12,198) (KeyTree.node (2,12,194) (KeyTree.node (2,12,192) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,12,196) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,14,16) (KeyTree.node (2,12,200) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))))) (KeyTree.node (2,14,94) (KeyTree.node (2,14,56) (KeyTree.node (2,14,36) (KeyTree.node (2,14,28) (KeyTree.node (2,14,24) (KeyTree.node (2,14,22) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,26) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,14,32) (KeyTree.node (2,14,30) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,34) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,14,44) (KeyTree.node (2,14,40) (KeyTree.node (2,14,38) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,42) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,14,50) (KeyTree.node (2,14,48) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,14,72) (KeyTree.node (2,14,64) (KeyTree.node (2,14,60) (KeyTree.node (2,14,58) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,62) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,14,68) (KeyTree.node (2,14,66) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,70) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,14,84) (KeyTree.node (2,14,78) (KeyTree.node (2,14,74) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,80) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,14,90) (KeyTree.node (2,14,86) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,14,134) (KeyTree.node (2,14,116) (KeyTree.node (2,14,102) (KeyTree.node (2,14,98) (KeyTree.node (2,14,96) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,100) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,14,112) (KeyTree.node (2,14,110) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,114) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,14,128) (KeyTree.node (2,14,124) (KeyTree.node (2,14,120) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,126) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,14,132) (KeyTree.node (2,14,130) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,14,168) (KeyTree.node (2,14,152) (KeyTree.node (2,14,142) (KeyTree.node (2,14,140) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,146) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,14,156) (KeyTree.node (2,14,154) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,164) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,14,176) (KeyTree.node (2,14,172) (KeyTree.node (2,14,170) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,174) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,14,182) (KeyTree.node (2,14,180) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))))) (KeyTree.node (2,18,60) (KeyTree.node (2,16,102) (KeyTree.node (2,16,50) (KeyTree.node (2,16,28) (KeyTree.node (2,14,194) (KeyTree.node (2,14,188) (KeyTree.node (2,14,186) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,14,190) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,14,198) (KeyTree.node (2,14,196) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,16,18) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,16,42) (KeyTree.node (2,16,36) (KeyTree.node (2,16,30) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,16,40) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,16,46) (KeyTree.node (2,16,44) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,16,76) (KeyTree.node (2,16,62) (KeyTree.node (2,16,58) (KeyTree.node (2,16,56) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,16,60) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,16,70) (KeyTree.node (2,16,66) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,16,72) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,16,90) (KeyTree.node (2,16,84) (KeyTree.node (2,16,78) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,16,86) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,16,100) (KeyTree.node (2,16,92) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,16,170) (KeyTree.node (2,16,140) (KeyTree.node (2,16,126) (KeyTree.node (2,16,120) (KeyTree.node (2,16,110) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,16,122) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,16,132) (KeyTree.node (2,16,128) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,16,136) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,16,156) (KeyTree.node (2,16,144) (KeyTree.node (2,16,142) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,16,152) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,16,168) (KeyTree.node (2,16,166) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,18,24) (KeyTree.node (2,16,190) (KeyTree.node (2,16,182) (KeyTree.node (2,16,174) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,16,186) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,16,196) (KeyTree.node (2,16,192) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,18,20) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,18,44) (KeyTree.node (2,18,36) (KeyTree.node (2,18,30) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,18,42) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,18,58) (KeyTree.node (2,18,48) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))))) (KeyTree.node (2,18,174) (KeyTree.node (2,18,110) (KeyTree.node (2,18,84) (KeyTree.node (2,18,72) (KeyTree.node (2,18,68) (KeyTree.node (2,18,62) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,18,70) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,18,78) (KeyTree.node (2,18,74) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,18,80) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,18,92) (KeyTree.node (2,18,88) (KeyTree.node (2,18,86) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,18,90) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,18,102) (KeyTree.node (2,18,96) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,18,142) (KeyTree.node (2,18,126) (KeyTree.node (2,18,120) (KeyTree.node (2,18,112) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,18,122) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,18,138) (KeyTree.node (2,18,128) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,18,140) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,18,162) (KeyTree.node (2,18,150) (KeyTree.node (2,18,144) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,18,156) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,18,170) (KeyTree.node (2,18,168) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,20,60) (KeyTree.node (2,20,32) (KeyTree.node (2,18,192) (KeyTree.node (2,18,182) (KeyTree.node (2,18,176) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,18,188) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,20,22) (KeyTree.node (2,18,194) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,20,30) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,20,48) (KeyTree.node (2,20,42) (KeyTree.node (2,20,36) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,20,44) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,20,56) (KeyTree.node (2,20,50) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,20,82) (KeyTree.node (2,20,72) (KeyTree.node (2,20,68) (KeyTree.node (2,20,62) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,20,70) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,20,76) (KeyTree.node (2,20,74) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,20,80) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,20,100) (KeyTree.node (2,20,92) (KeyTree.node (2,20,90) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,20,98) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,20,110) (KeyTree.node (2,20,102) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))))))) (KeyTree.node (2,46,142) (KeyTree.node (2,30,166) (KeyTree.node (2,24,92) (KeyTree.node (2,22,70) (KeyTree.node (2,20,162) (KeyTree.node (2,20,132) (KeyTree.node (2,20,120) (KeyTree.node (2,20,116) (KeyTree.node (2,20,114) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,20,118) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,20,128) (KeyTree.node (2,20,126) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,20,130) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,20,146) (KeyTree.node (2,20,138) (KeyTree.node (2,20,134) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,20,140) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,20,152) (KeyTree.node (2,20,150) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,20,156) KeyTree.leaf KeyTree.leaf)))) (KeyTree.node (2,22,30) (KeyTree.node (2,20,182) (KeyTree.node (2,20,170) (KeyTree.node (2,20,168) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,20,176) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,20,190) (KeyTree.node (2,20,188) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,22,24) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,22,50) (KeyTree.node (2,22,36) (KeyTree.node (2,22,32) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,22,42) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,22,64) (KeyTree.node (2,22,62) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,22,148) (KeyTree.node (2,22,112) (KeyTree.node (2,22,86) (KeyTree.node (2,22,82) (KeyTree.node (2,22,72) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,22,84) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,22,96) (KeyTree.node (2,22,92) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,22,102) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,22,128) (KeyTree.node (2,22,120) (KeyTree.node (2,22,114) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,22,126) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,22,142) (KeyTree.node (2,22,140) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,24,38) (KeyTree.node (2,22,180) (KeyTree.node (2,22,162) (KeyTree.node (2,22,150) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,22,170) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,22,190) (KeyTree.node (2,22,182) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,24,30) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,24,70) (KeyTree.node (2,24,48) (KeyTree.node (2,24,42) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,24,66) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,24,84) (KeyTree.node (2,24,72) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))))) (KeyTree.node (2,30,68) (KeyTree.node (2,24,162) (KeyTree.node (2,24,128) (KeyTree.node (2,24,116) (KeyTree.node (2,24,110) (KeyTree.node (2,24,94) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,24,114) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,24,122) (KeyTree.node (2,24,120) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,24,126) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,24,144) (KeyTree.node (2,24,138) (KeyTree.node (2,24,132) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,24,142) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,24,152) (KeyTree.node (2,24,150) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,30,44) (KeyTree.node (2,24,182) (KeyTree.node (2,24,170) (KeyTree.node (2,24,164) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,24,174) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,30,32) (KeyTree.node (2,24,188) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,30,42) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,30,58) (KeyTree.node (2,30,48) (KeyTree.node (2,30,46) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,30,50) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,30,62) (KeyTree.node (2,30,60) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,30,112) (KeyTree.node (2,30,84) (KeyTree.node (2,30,76) (KeyTree.node (2,30,72) (KeyTree.node (2,30,70) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,30,74) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,30,80) (KeyTree.node (2,30,78) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,30,82) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,30,100) (KeyTree.node (2,30,92) (KeyTree.node (2,30,90) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,30,98) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,30,110) (KeyTree.node (2,30,102) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,30,138) (KeyTree.node (2,30,130) (KeyTree.node (2,30,120) (KeyTree.node (2,30,114) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,30,128) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,30,134) (KeyTree.node (2,30,132) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,30,136) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,30,156) (KeyTree.node (2,30,142) (KeyTree.node (2,30,140) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,30,144) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,30,164) (KeyTree.node (2,30,162) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))))) (KeyTree.node (2,36,114) (KeyTree.node (2,32,138) (KeyTree.node (2,32,84) (KeyTree.node (2,32,62) (KeyTree.node (2,32,34) (KeyTree.node (2,30,170) (KeyTree.node (2,30,168) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,30,182) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,32,44) (KeyTree.node (2,32,42) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,32,56) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,32,74) (KeyTree.node (2,32,70) (KeyTree.node (2,32,66) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,32,72) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,32,80) (KeyTree.node (2,32,76) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,32,116) (KeyTree.node (2,32,94) (KeyTree.node (2,32,90) (KeyTree.node (2,32,86) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,32,92) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,32,102) (KeyTree.node (2,32,98) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,32,112) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,32,126) (KeyTree.node (2,32,122) (KeyTree.node (2,32,120) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,32,124) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,32,136) (KeyTree.node (2,32,134) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,34,118) (KeyTree.node (2,32,176) (KeyTree.node (2,32,154) (KeyTree.node (2,32,148) (KeyTree.node (2,32,140) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,32,152) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,32,166) (KeyTree.node (2,32,162) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,32,170) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,34,72) (KeyTree.node (2,34,60) (KeyTree.node (2,32,180) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,34,64) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,34,100) (KeyTree.node (2,34,76) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,36,62) (KeyTree.node (2,36,44) (KeyTree.node (2,34,132) (KeyTree.node (2,34,128) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,34,140) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,36,56) (KeyTree.node (2,36,50) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,36,60) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,36,84) (KeyTree.node (2,36,72) (KeyTree.node (2,36,66) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,36,78) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,36,102) (KeyTree.node (2,36,86) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))))) (KeyTree.node (2,42,144) (KeyTree.node (2,42,82) (KeyTree.node (2,42,60) (KeyTree.node (2,36,176) (KeyTree.node (2,36,142) (KeyTree.node (2,36,140) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,36,162) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,42,56) (KeyTree.node (2,42,44) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,42,58) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,42,68) (KeyTree.node (2,42,64) (KeyTree.node (2,42,62) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,42,66) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,42,72) (KeyTree.node (2,42,70) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,42,112) (KeyTree.node (2,42,98) (KeyTree.node (2,42,86) (KeyTree.node (2,42,84) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,42,96) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,42,102) (KeyTree.node (2,42,100) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,42,110) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,42,132) (KeyTree.node (2,42,116) (KeyTree.node (2,42,114) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,42,126) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,42,142) (KeyTree.node (2,42,140) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,44,72) (KeyTree.node (2,42,170) (KeyTree.node (2,42,152) (KeyTree.node (2,42,148) (KeyTree.node (2,42,146) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,42,150) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,42,156) (KeyTree.node (2,42,154) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,42,162) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,44,60) (KeyTree.node (2,44,50) (KeyTree.node (2,44,46) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,44,56) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,44,70) (KeyTree.node (2,44,62) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,44,130) (KeyTree.node (2,44,100) (KeyTree.node (2,44,86) (KeyTree.node (2,44,80) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,44,90) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,44,114) (KeyTree.node (2,44,110) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,44,126) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,44,168) (KeyTree.node (2,44,148) (KeyTree.node (2,44,140) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,44,164) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,46,116) (KeyTree.node (2,46,102) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))))))) (KeyTree.node (6,12,90) (KeyTree.node (2,60,100) (KeyTree.node (2,50,130) (KeyTree.node (2,48,164) (KeyTree.node (2,48,98) (KeyTree.node (2,48,58) (KeyTree.node (2,46,166) (KeyTree.node (2,46,156) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,48,50) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,48,78) (KeyTree.node (2,48,72) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,48,96) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,48,144) (KeyTree.node (2,48,116) (KeyTree.node (2,48,102) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,48,142) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,48,156) (KeyTree.node (2,48,150) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,48,162) KeyTree.leaf KeyTree.leaf)))) (KeyTree.node (2,50,96) (KeyTree.node (2,50,70) (KeyTree.node (2,50,60) (KeyTree.node (2,50,56) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,50,62) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,50,78) (KeyTree.node (2,50,72) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,50,80) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,50,114) (KeyTree.node (2,50,100) (KeyTree.node (2,50,98) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,50,110) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,50,128) (KeyTree.node (2,50,122) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,56,114) (KeyTree.node (2,56,70) (KeyTree.node (2,50,156) (KeyTree.node (2,50,140) (KeyTree.node (2,50,132) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,50,154) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,56,58) (KeyTree.node (2,50,162) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,56,62) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,56,98) (KeyTree.node (2,56,80) (KeyTree.node (2,56,72) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,56,84) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,56,112) (KeyTree.node (2,56,110) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,58,90) (KeyTree.node (2,56,152) (KeyTree.node (2,56,134) (KeyTree.node (2,56,130) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,56,140) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,56,156) (KeyTree.node (2,56,154) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,58,60) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,60,70) (KeyTree.node (2,58,128) (KeyTree.node (2,58,98) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,60,62) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,60,84) (KeyTree.node (2,60,72) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))))) (KeyTree.node (2,78,102) (KeyTree.node (2,70,98) (KeyTree.node (2,62,112) (KeyTree.node (2,62,70) (KeyTree.node (2,60,128) (KeyTree.node (2,60,114) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,60,142) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,62,98) (KeyTree.node (2,62,84) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,62,102) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,68,140) (KeyTree.node (2,62,140) (KeyTree.node (2,62,132) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,68,70) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,70,80) (KeyTree.node (2,70,72) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (2,72,102) (KeyTree.node (2,70,140) (KeyTree.node (2,70,116) (KeyTree.node (2,70,110) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,70,128) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,72,84) (KeyTree.node (2,72,78) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,72,100) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,72,140) (KeyTree.node (2,72,114) (KeyTree.node (2,72,112) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,72,132) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,78,98) (KeyTree.node (2,78,80) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (2,100,102) (KeyTree.node (2,82,84) (KeyTree.node (2,80,100) (KeyTree.node (2,80,82) (KeyTree.node (2,78,134) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,80,98) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,80,128) (KeyTree.node (2,80,110) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,80,132) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (2,98,100) (KeyTree.node (2,84,102) (KeyTree.node (2,82,100) KeyTree.leaf KeyTree.leaf) (KeyTree.node (2,84,112) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (2,98,112) (KeyTree.node (2,98,110) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (6,12,48) (KeyTree.node (6,12,24) (KeyTree.node (2,100,112) (KeyTree.node (2,100,110) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,12,18) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (6,12,36) (KeyTree.node (6,12,30) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,12,42) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (6,12,72) (KeyTree.node (6,12,60) (KeyTree.node (6,12,54) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,12,66) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (6,12,84) (KeyTree.node (6,12,78) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))))) (KeyTree.node (6,42,126) (KeyTree.node (6,20,180) (KeyTree.node (6,18,138) (KeyTree.node (6,18,66) (KeyTree.node (6,18,42) (KeyTree.node (6,12,102) (KeyTree.node (6,12,96) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,18,24) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (6,18,54) (KeyTree.node (6,18,48) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,18,60) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (6,18,96) (KeyTree.node (6,18,84) (KeyTree.node (6,18,78) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,18,90) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (6,18,126) (KeyTree.node (6,18,120) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (6,20,30) (KeyTree.node (6,18,168) (KeyTree.node (6,18,156) (KeyTree.node (6,18,144) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,18,162) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (6,18,186) (KeyTree.node (6,18,180) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,18,198) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (6,20,120) (KeyTree.node (6,20,56) (KeyTree.node (6,20,48) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,20,90) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (6,20,174) (KeyTree.node (6,20,160) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (6,30,90) (KeyTree.node (6,24,150) (KeyTree.node (6,24,84) (KeyTree.node (6,24,54) (KeyTree.node (6,24,30) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,24,66) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (6,24,126) (KeyTree.node (6,24,90) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,24,132) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (6,30,48) (KeyTree.node (6,24,192) (KeyTree.node (6,24,174) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,30,36) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (6,30,66) (KeyTree.node (6,30,60) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (6,36,84) (KeyTree.node (6,30,174) (KeyTree.node (6,30,126) (KeyTree.node (6,30,96) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,30,150) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (6,30,186) (KeyTree.node (6,30,180) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,36,42) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (6,42,66) (KeyTree.node (6,36,126) (KeyTree.node (6,36,90) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,42,48) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (6,42,90) (KeyTree.node (6,42,84) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))))) (KeyTree.node (10,40,70) (KeyTree.node (10,20,90) (KeyTree.node (6,90,126) (KeyTree.node (6,48,168) (KeyTree.node (6,48,90) (KeyTree.node (6,48,84) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,48,120) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (6,66,126) (KeyTree.node (6,66,96) KeyTree.leaf KeyTree.leaf) (KeyTree.node (6,66,150) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (10,20,60) (KeyTree.node (10,20,40) (KeyTree.node (10,20,30) KeyTree.leaf KeyTree.leaf) (KeyTree.node (10,20,50) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (10,20,80) (KeyTree.node (10,20,70) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (10,30,130) (KeyTree.node (10,30,70) (KeyTree.node (10,30,40) (KeyTree.node (10,20,100) KeyTree.leaf KeyTree.leaf) (KeyTree.node (10,30,60) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (10,30,90) (KeyTree.node (10,30,80) KeyTree.leaf KeyTree.leaf) (KeyTree.node (10,30,120) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (10,30,170) (KeyTree.node (10,30,150) (KeyTree.node (10,30,140) KeyTree.leaf KeyTree.leaf) (KeyTree.node (10,30,160) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (10,40,50) (KeyTree.node (10,30,190) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))) (KeyTree.node (14,42,56) (KeyTree.node (10,70,150) (KeyTree.node (10,40,180) (KeyTree.node (10,40,150) (KeyTree.node (10,40,140) KeyTree.leaf KeyTree.leaf) (KeyTree.node (10,40,160) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (10,70,130) (KeyTree.node (10,70,80) KeyTree.leaf KeyTree.leaf) (KeyTree.node (10,70,140) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (14,28,70) (KeyTree.node (14,28,42) (KeyTree.node (10,80,90) KeyTree.leaf KeyTree.leaf) (KeyTree.node (14,28,56) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (14,28,98) (KeyTree.node (14,28,84) KeyTree.leaf KeyTree.leaf) KeyTree.leaf))) (KeyTree.node (14,56,140) (KeyTree.node (14,42,140) (KeyTree.node (14,42,98) (KeyTree.node (14,42,84) KeyTree.leaf KeyTree.leaf) (KeyTree.node (14,42,126) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (14,42,182) (KeyTree.node (14,42,154) KeyTree.leaf KeyTree.leaf) (KeyTree.node (14,56,70) KeyTree.leaf KeyTree.leaf))) (KeyTree.node (30,60,90) (KeyTree.node (14,70,140) (KeyTree.node (14,70,84) KeyTree.leaf KeyTree.leaf) (KeyTree.node (14,84,140) KeyTree.leaf KeyTree.leaf)) (KeyTree.node (42,84,126) (KeyTree.node (30,60,120) KeyTree.leaf KeyTree.leaf) KeyTree.leaf)))))))))

private theorem key4Tree_eq : treeToList key4Tree = allKeys4 := by decide +kernel

private def units210 : List Nat :=
  (List.range 210).filter (fun u => Nat.gcd u 210 == 1)

private def dsList : List Nat := [1, 3, 5, 7, 15, 21, 35]

private def evens210 : List Nat :=
  (List.range 104).map (fun k => 2 * (k + 1))

private def keys3List : List (Nat × Nat) := [(2,4), (2,6), (2,8), (2,10), (2,12), (2,14), (2,16), (2,18), (2,20), (2,22), (2,24), (2,30), (2,32), (2,34), (2,36), (2,42), (2,44), (2,46), (2,48), (2,50), (2,56), (2,58), (2,60), (2,62), (2,68), (2,70), (2,72), (2,78), (2,80), (2,82), (2,84), (2,98), (2,100), (2,102), (6,12), (6,18), (6,20), (6,24), (6,30), (6,36), (6,42), (6,48), (6,66), (6,90), (10,20), (10,30), (10,40), (10,50), (10,70), (10,80), (10,90), (14,28), (14,42), (14,56), (14,70), (14,84), (30,60), (30,90), (42,84), (70,140)]

private def aff3Row_0 : List (Nat × Nat) := [(0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (26,113), (2,97), (0,1), (0,1), (0,1), (0,1), (38,11), (2,199), (0,1), (0,1), (0,1), (0,1), (0,1), (52,109), (2,101), (0,1), (0,1), (0,1), (0,1), (0,23), (66,187), (0,1), (0,1), (0,1), (74,17), (2,193), (0,1), (0,1), (0,1), (0,1), (0,127), (88,83), (2,179), (0,121), (94,89), (96,67), (0,1), (0,1), (0,1), (104,107), (0,107), (108,103), (2,209), (2,209), (2,209), (116,143), (118,121), (2,89), (0,31), (124,127), (2,83), (2,209), (2,169), (2,209), (2,209), (0,17), (138,193), (2,209), (2,209), (2,71), (146,23), (2,187), (2,209), (2,209), (2,181), (2,209), (0,109), (160,101), (2,209), (2,209), (2,209), (2,209), (2,209), (0,11), (174,199), (2,209), (2,209), (2,209), (2,209), (0,113), (186,97), (2,209), (2,209), (2,209), (2,209), (2,209), (2,209), (2,209), (2,209), (2,209), (2,209), (2,209)]
private def aff3Row_1 : List (Nat × Nat) := [(0,1), (6,209), (0,1), (8,209), (6,53), (0,1), (14,131), (16,13), (0,1), (0,1), (6,197), (0,1), (26,113), (28,19), (0,1), (6,97), (34,37), (0,1), (38,11), (6,173), (0,1), (0,43), (46,73), (0,1), (50,167), (6,137), (0,109), (6,139), (6,101), (60,31), (62,149), (6,29), (0,1), (68,71), (6,23), (0,73), (6,139), (0,47), (78,67), (6,193), (0,41), (6,97), (86,83), (0,179), (0,1), (6,127), (0,143), (0,11), (98,89), (100,67), (102,37), (104,107), (0,107), (0,37), (6,103), (112,103), (114,103), (116,143), (118,121), (6,59), (6,67), (0,83), (6,139), (6,31), (130,127), (0,43), (6,169), (0,17), (138,73), (6,163), (0,71), (6,67), (0,187), (148,139), (6,139), (0,181), (154,61), (156,109), (0,109), (0,71), (6,31), (0,73), (166,43), (6,139), (170,137), (6,167), (6,139), (0,37), (178,151), (6,29), (182,173), (0,113), (6,139), (188,191), (190,97), (6,139), (0,13), (6,209), (6,139), (200,197), (202,79), (6,139), (0,157), (208,1)]
private def aff3Row_2 : List (Nat × Nat) := [(0,1), (4,157), (6,53), (10,209), (0,1), (12,209), (10,53), (0,197), (10,79), (0,1), (0,191), (0,149), (26,13), (10,187), (0,1), (32,19), (0,173), (10,97), (0,199), (0,1), (42,59), (0,43), (46,73), (48,11), (0,1), (52,109), (54,167), (10,137), (0,29), (10,17), (62,149), (0,23), (0,191), (68,71), (0,1), (10,61), (74,187), (0,47), (10,139), (0,1), (82,169), (84,17), (0,127), (88,31), (0,1), (10,41), (94,67), (96,83), (10,179), (100,23), (10,121), (104,107), (0,107), (0,107), (0,23), (10,103), (10,103), (116,103), (0,89), (120,19), (0,31), (124,127), (126,143), (0,169), (10,41), (132,179), (10,83), (136,193), (138,41), (10,13), (0,71), (10,163), (146,23), (0,149), (10,41), (152,29), (10,19), (10,187), (158,61), (0,67), (10,181), (0,73), (166,43), (168,101), (0,47), (172,199), (174,137), (10,167), (178,151), (10,41), (10,11), (0,113), (10,37), (188,191), (10,41), (0,23), (194,97), (10,61), (10,19), (10,41), (0,131), (10,13), (0,157), (208,1)]
private def aff3Row_3 : List (Nat × Nat) := [(0,1), (4,157), (14,131), (0,79), (10,53), (14,209), (0,1), (16,209), (14,53), (20,209), (22,19), (24,61), (0,97), (0,1), (30,13), (0,151), (34,37), (14,191), (0,199), (40,113), (0,1), (44,167), (46,59), (14,173), (50,29), (52,11), (54,31), (0,1), (58,181), (60,73), (0,61), (64,187), (14,101), (0,139), (0,1), (14,29), (74,17), (76,149), (14,23), (80,89), (82,71), (0,1), (0,127), (88,31), (90,163), (0,121), (94,67), (14,41), (98,17), (100,83), (14,179), (104,107), (106,89), (14,143), (110,59), (0,17), (114,151), (0,67), (118,121), (120,103), (0,31), (124,127), (126,13), (0,169), (130,143), (14,89), (134,47), (136,179), (14,83), (14,29), (142,41), (144,121), (0,187), (148,61), (150,193), (0,181), (14,29), (14,71), (0,109), (160,23), (14,149), (164,137), (166,29), (14,11), (170,179), (172,101), (174,181), (0,37), (178,151), (180,43), (14,29), (184,97), (14,11), (0,19), (190,173), (14,59), (194,197), (14,29), (14,113), (200,149), (202,79), (204,1), (0,157), (208,1)]
private def aff3Row_4 : List (Nat × Nat) := [(0,1), (4,97), (0,1), (0,79), (0,1), (12,47), (30,13), (0,197), (18,23), (30,41), (0,191), (30,139), (26,113), (30,209), (0,1), (32,209), (34,37), (36,29), (38,131), (40,41), (30,53), (0,43), (46,13), (0,127), (0,17), (52,19), (54,61), (30,97), (0,29), (0,1), (62,149), (0,23), (30,41), (68,71), (70,47), (0,73), (74,167), (76,163), (78,13), (0,29), (82,169), (30,109), (0,127), (88,181), (0,1), (0,121), (94,187), (96,19), (30,139), (100,23), (102,37), (104,107), (0,107), (30,97), (110,13), (30,41), (0,59), (116,83), (118,121), (0,23), (122,89), (124,127), (30,11), (0,169), (130,29), (0,43), (0,163), (136,103), (138,103), (140,19), (0,71), (144,121), (146,23), (0,149), (0,17), (152,29), (30,83), (0,31), (158,41), (30,13), (162,97), (164,47), (166,43), (30,67), (170,37), (172,139), (0,29), (0,37), (178,61), (30,13), (30,181), (0,113), (186,79), (188,191), (0,31), (30,13), (194,197), (30,167), (0,17), (200,1), (202,79), (204,1), (206,173), (208,1)]
private def aff3Row_5 : List (Nat × Nat) := [(0,1), (4,199), (0,1), (8,131), (42,59), (12,17), (0,1), (0,197), (18,79), (42,19), (0,191), (24,61), (0,97), (42,29), (30,53), (0,151), (34,79), (0,41), (38,11), (42,209), (0,1), (44,209), (0,137), (48,139), (42,79), (0,101), (54,31), (56,11), (58,181), (60,23), (0,61), (64,19), (0,121), (68,71), (42,23), (72,67), (74,59), (0,47), (78,29), (42,199), (0,41), (0,1), (0,127), (88,31), (90,13), (0,121), (94,109), (0,11), (42,19), (42,29), (102,37), (104,149), (0,107), (108,19), (42,139), (0,17), (114,11), (0,67), (118,121), (120,43), (0,31), (124,169), (0,17), (128,41), (42,179), (132,97), (134,89), (0,17), (138,59), (42,13), (0,71), (144,121), (0,187), (148,61), (150,103), (0,181), (0,11), (0,31), (158,101), (42,89), (162,127), (164,179), (0,167), (42,19), (42,169), (0,11), (174,41), (0,37), (178,151), (180,73), (0,37), (184,139), (0,61), (188,191), (42,149), (192,47), (194,29), (196,1), (198,109), (42,109), (0,131), (204,1), (0,157), (208,1)]
private def aff3Row_6 : List (Nat × Nat) := [(0,1), (4,157), (6,23), (0,79), (0,1), (12,29), (0,1), (16,13), (18,101), (20,17), (22,19), (24,137), (0,97), (28,37), (70,47), (0,151), (34,37), (36,173), (0,199), (0,37), (42,23), (0,43), (46,73), (48,191), (50,11), (52,109), (54,197), (0,19), (58,181), (70,41), (0,61), (64,187), (66,53), (0,139), (0,1), (72,209), (0,193), (76,163), (78,131), (80,13), (82,169), (84,29), (0,127), (88,31), (70,11), (0,121), (94,67), (96,113), (0,13), (0,19), (102,59), (0,103), (106,103), (108,11), (110,19), (112,13), (114,167), (0,67), (118,121), (70,17), (0,31), (124,127), (126,11), (0,169), (0,13), (132,149), (0,163), (136,193), (138,71), (0,1), (142,139), (144,17), (0,187), (148,61), (70,29), (0,181), (154,19), (156,83), (0,109), (0,67), (162,89), (0,73), (166,43), (168,17), (170,23), (172,199), (174,107), (0,37), (178,151), (70,23), (0,37), (184,97), (186,143), (0,19), (0,31), (192,179), (0,13), (196,1), (198,41), (200,1), (202,79), (204,47), (0,157), (208,1)]

private def getAff3 (d b : Nat) : Nat × Nat :=
  let row :=
    match d with
    | 1 => aff3Row_0 | 3 => aff3Row_1 | 5 => aff3Row_2 | 7 => aff3Row_3
    | 15 => aff3Row_4 | 21 => aff3Row_5 | _ => aff3Row_6
  match row[b / 2 - 1]? with
  | none => (0, 0)
  | some p => p

private def sortPair (a b : Nat) : Nat × Nat :=
  if a <= b then (a, b) else (b, a)

private def sortTriple (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := sortPair a b
  if c <= x then (c, x, y)
  else if c <= y then (x, c, y)
  else (x, y, c)

private def mapKey3 (e1 e2 t u : Nat) : Nat × Nat :=
  let y0 := (u * sub210 0 t) % 210
  let y1 := (u * sub210 e1 t) % 210
  let y2 := (u * sub210 e2 t) % 210
  if y0 == 0 then sortPair y1 y2
  else if y1 == 0 then sortPair y0 y2
  else sortPair y0 y1

private def checkAff3 : Bool :=
  dsList.all (fun d =>
    let e1 := 2 * d
    evens210.all (fun b =>
      if b != e1 && (4 <= (pool3 e1 b).length) then
        let (t, u) := getAff3 d b
        let (k1, k2) := mapKey3 e1 b t u
        (Nat.gcd u 210 == 1) && (t == 0 || t == e1 || t == b) &&
        let img := [((u * sub210 0 t) % 210), ((u * sub210 e1 t) % 210), ((u * sub210 b t) % 210)]
        img.contains 0 && img.contains k1 && img.contains k2 &&
        (0 < k1) && (k1 < k2) && (k2 < 210) && keys3List.contains (k1, k2)
      else true))

private theorem checkAff3_ok : checkAff3 = true := by decide +kernel

private def decodeT (k1 k2 c ti : Nat) : Nat :=
  match ti with
  | 0 => 0 | 1 => k1 | 2 => k2 | _ => c

private def mapKey4 (k1 k2 c t u : Nat) : Nat × Nat × Nat :=
  let y0 := (u * sub210 0 t) % 210
  let y1 := (u * sub210 k1 t) % 210
  let y2 := (u * sub210 k2 t) % 210
  let y3 := (u * sub210 c t) % 210
  if y0 == 0 then sortTriple y1 y2 y3
  else if y1 == 0 then sortTriple y0 y2 y3
  else if y2 == 0 then sortTriple y0 y1 y3
  else sortTriple y0 y1 y2

private def checkAff4One (k1 k2 c code : Nat) : Bool :=
  let t := decodeT k1 k2 c (code % 4)
  let u := match units210[code / 4]? with | none => 0 | some v => v
  let m := mapKey4 k1 k2 c t u
  let img := [((u * sub210 0 t) % 210), ((u * sub210 k1 t) % 210),
              ((u * sub210 k2 t) % 210), ((u * sub210 c t) % 210)]
  (Nat.gcd u 210 == 1) && (t == 0 || t == k1 || t == k2 || t == c) &&
  img.contains 0 && img.contains m.1 && img.contains m.2.1 && img.contains m.2.2 &&
  (0 < m.1) && (m.1 < m.2.1) && (m.2.1 < m.2.2) && (m.2.2 < 210) && memTree m key4Tree

private def checkAff4Loop (k1 k2 : Nat) (p3 : List Nat) : List Nat → Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | c :: cs, cur, rem, w1 =>
    let (code, cur', rem', w1') :=
      if rem == 0 then (w1 % 256, w1 / 256, 63, 0)
      else (cur % 256, cur / 256, rem - 1, w1)
    let ok :=
      if c != k1 && c != k2 && (4 <= (p3.filter (fun y => nonUnit105 (sub210 y c))).length) then
        checkAff4One k1 k2 c code
      else true
    ok && checkAff4Loop k1 k2 p3 cs cur' rem' w1'

private def checkAff4Row (row : Nat × Nat × Nat × Nat) : Bool :=
  match row with
  | (k1, k2, w0, w1) => checkAff4Loop k1 k2 (pool3 k1 k2) evens210 w0 64 w1

private def checkAff4List : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | r :: rs => checkAff4Row r && checkAff4List rs

private def aff4Chunk_0 : List (Nat × Nat × Nat × Nat) := [
  (2,4,0xbebebebebe0000bebe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xbe00000000000000bebebe000000bebebe000000000000bebebe0000bebebe00000000be),
  (2,6,0x63000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8e00000000000000000000000000000000000000000000000000000000000000000000000000),
  (2,8,0x5f00630000000000000000000000000000000000000000000000000000000000000000000000000000004800000000008f0000000000,0x330000000000760000007600000000000000000000000000640000000000004100000000000000),
  (2,10,0x6300000000000000007000000000000000000000000000000000670000000000000000000000004900000000008f000000000000,0xbd0000000000000000760000007600960000000000000000640000000000000000000000000000),
  (2,12,0x5f006300004f00000000000f0000000000b0000000000000000000596700000000000000000000000000000000008f0000008e000000,0x3bdbdbd000000000000000000000000000000002b0000005b640000000000000000000000000099),
  (2,14,0x1c0000000000005f006300000000006c000000007e000000000000000000000000005967000000000000000000000000000000008f0000008e00000000,0xbdbdbdbd000000360000000000000000000000000000865b640000000e0000410000b300000000),
  (2,16,0xab4005f600000000ab400000000000000b4000000000000000000000000590000b4000000000000000b00000077008f0000008e0000000000,0xbd00bdbd00000000000068008b00000000000000000a5b0000a5003b0000000000a30000000a),
  (2,18,0xab500005f0063000ab5000000000000001600000000000000b500000000075967b50000000000b8000037000077008f0000008e000000000000,0xbd4bbdbdbd00000000005768000a000000bb000000170000640000920000a800000000002f0a00),
  (2,20,0xa30000000000005f00630000009300000000701600002d0000000000ab000000ba0059670000000000b90700370000556b8f0000008e00000000000000,0xbdbdbdbd8bbdbd060000574600350000bb040000007b005b64009200000000411e000000000000),
  (2,22,0x120000000000ac5f600000122e000000a100000000a7120000000000ac0000ba00125967007900130007000000000055000000008e0000000000000000,0xbdbdbdbdbd00bd0000460000000000a604002b0000005b002fac1b000000120000830000ac99),
  (2,24,0xad005f0063122e0f3f0000ad003a00a7129300b00000ad0000871912ad59676b00009700000012007700005400008e007600000048000000,0xbdbd4bbdbd00bdbd00005768001200a6003b00120000000064ad00000000120000830000ad0000),
  (2,30,0x4d3f530083720000005f606300000081ab00004f7000000000000000000015230000005659670000000000b9079d8f0000558e000000000000000000000000,0x3bdbdbdbdbdbdbdbdbdbd6968008b9faabb0400000000005b640073a33b173e0000000000000000),
  (2,32,0x88000000004f003600885f60630036008800000071000036008800000000360088008856005967360b88000077078f0000008e6b760000360a00000000000000,0x3bdbd4bbdbd36b788bdaf576836008b008804002b00360088644e00003600364188000000003699),
  (2,34,0x899c1c22000022890000006300000000806c9c002236000000000000360000009c0000000000000000977700000000008e0000000036000000000000000000,0xbd00000000000000006822360000bb009c920000005b000022363e00000022000000000000),
  (2,36,0x279d00225100220093225f609d00169d81009d1f000000242a0000b0009d8a00000000a7005967002200002200b800008e9d006b130000000000000000000000,0xbdbd2bbdbd00bdbd001b576817bd0000bb9d9295009a0000a32200a42200a82200009d002f9d00)
]

private def aff4Chunk_1 : List (Nat × Nat × Nat × Nat) := [
  (2,42,0x4f00a31c6f2e000000005f6063000000006d6ca147000000ba939e0f000000000000000000596777798f0000b98e23760000556b000000000000000000000000,0x3bdbdbdbdbdbdbdbdbdbd5768bdbd212f0504002b7b1e005264000000000000000000b39153001f),
  (2,44,0x28001d962e6f3c0096005f6063a70028673f6c00280028ba009693280000961328000018005967008f0000008e0700960000556b961200000000000000000000,0x3bdbdbd96bdbdbdbd96af2868bd962f28bb0496002b00285b6496a51b3b0096412800820c902800),
  (2,46,0x2678002e51000000780000600000290000007897a07846000000290046960000000b1900290000000000008e0000000088000000000000000000000000000000,0xbd00bd000000005700bdbd00000004469600000000000000784600000000820091000046),
  (2,48,0x7946001c466f0079ab3a5f006300460000006ca100709b9e3700004600ae7915008746007759670000008e79000723000a00006b00790000b400000000000000,0xbdbdbdbdbd00aa4600bd7968bd8b0027bb4ea3bd0000000064000046000046000079b3004f4600),
  (2,50,0x730000510083003a005f606367000000006c1f0070238a0000000f00007c0b870000770059580000000076b90700003700556b6a0000b50000000000000000,0xbdbdbdbd3bb7bdbdbdbdb368bdbd00bd4ea3bd9500bd005b640000a485a9173f7f00a2002f0000),
  (2,56,0x984d001c1600830000005a5d634797003f006ca1004f005600aeb10f00007cab00008f000059670076290000b9b8000000576b6bad1300060000000000000000,0xbdbdbdbdbdbdbdbd92106968bd73009fbbbbbd2bbdbdbd65640000003f00171f7f00262f009300),
  (2,58,0x4300ab518300a6185a5f000018a600ba0023004f709b0018a60000a67d0077008f00000059007600001800b900a600570055001300bb000000000000000000,0x300bd00bdbd18002f110027684ebd9f001800bd180000bd5b00bd181b3b17007f182618000018a6),
  (2,60,0x73a63a51a73c005aa65f5d63a600baa63f6c1971700019a693b1a6000019a68f0000008e5967004719000007a600008800556b19bb00000000000000000000,0x3bdbdbdbd19bd2fbda6bd57681ebd8b19050419a6457b195b6419a6a6851f4fa60019b3910fa6a6),
  (2,62,0x2716871c513d833800865f5d6300380023376ca11f860024380b380f86007c8f1400008e00596700860a0000b938009c0000226b860000000000000000000000,0x3bdbdbdbdb386bdbdbdbd3868868b839fbb86bd867bbd385b64826e38a286a89b7f00380c860043),
  (2,68,0x274d001c6f0042472a425f0063238a423f0042130042b600429300428f000015007c19007c59007c79009700b9078b003700556bad0000000000000000000000,0x3bd7c00bd7cbdbd7cafbd5200bd7c009fbb00bd7c00bd825364a2421b2600172e7f00b3002fab7c),
  (2,70,0x7d1d1c7d6f002a42005f5d238a42007d426c1f42702542002d420f0000008e7d00007d00596700af970000b9079d370000552b000000000000000000000000,0x37dbdbd7dbdbd7da3bd7d57687d359f7dbb047d95bd7d425b6442a57d42a917424200430c907d42),
  (2,72,0x274d731c517a830000075f5d6300006b3f806ca14f70002477002cb000008eab768700a70059670000470000b90700000000557b000000000000000000000000,0x3bdbdbdbdbdbdbdbdbd3e5768bdbdbdbdbb04bdbd3f44bd5b64bd9ba4bd84a841bd00b3163a001a),
  (2,78,0x2d4d002a5100072d23375f006300ae002d00531f00709b920000002d002d92ab000a92a7af596a0000009792002d00008800005492132d000000000000000000,0xbdbdbdbdbd0092bd00105757bdbd0092bb2d6e2d0072920064bd00b23ba92d922d870d00002d00),
  (2,80,0x7a00a35100839e37005f0063ae00000b536ca100708f000000000f760043ab0038a718006a6700360000bb07072b000000556b13a60000b400000000000000,0xbdbdbdbdbdbdb7bd11bd5768bd8bbd20056ebd95007bbd5b642ea51bbd00171640bda70c900027),
  (2,82,0x274da31c6f00008a9a245f00009a000b9a009a77008f0000009300002443000a002419005759678b9f00bb00b900240037006b00a6000017007f000000000000,0x300bdbd24bdb700bd24006900bd2400009a04a2bd7b00bd5b00bd1b1b7e0000417fa79a00009a24)
]

private def aff4Chunk_2 : List (Nat × Nat × Nat × Nat) := [
  (2,84,0x2a4d1d1c253d8a9a00255f5d6300b69a3f9a6c1f8f7000008e9ab1250025b7ab2500009a005967229a472800b92500370000256b000017000000000000000000,0x3bdbd25bdbdbdbd25bdbd9a682535bd9abb0472959b44255b6425bd259aa9259a259ab32590259a),
  (2,98,0x2773001c136f3cb600005f00638f000081006c7671709b0a000000b06a0043360000bb00005967000000280007079d000000556b0e2f00b50b004e0000000000,0x3bdbdbdbdbdb708bdbdbd574fbd8b9fbd050fbdbd0044bd5b64bd1bbd85a9177a97bdb300902337),
  (2,100,0xbd6b73ae516fb6bd00005f5d630000008e804ba14f70b70000afb10f00438babab3800a79659670047290000b98617003700550e2f13000b0000000000000000,0x3bdbdbdbdbd09bdbdbd105768bdbd342e0f04bd2b4516875b64bda567bd3ba8977fbdb3919e8a27),
  (2,102,0x984d001c510083bdbd4a5f005c00008e81006ca11fb7009baf00000f008b22ab0000a718465967660000a600861700000000556b130000000000000000000000,0xbdbdbdbdbdbdbdbd11bd5768bd35009fbb04bdbd0087bd5b64bd671b3b002a7fbdba0d008abd99),
  (6,12,0x3e7e733d7e5f5e5e615d20606300814f00805300a00f00247e0093b0001a43005a87007a97007929009e28009d56002355000b6b001377008fbf00be8e003000,0x3337e4baf7e57b77e699f7e68217e96207e95457e2b447e3b647e7fa47e0e177e409a7eb31e7e6f),
  (6,18,0x1d00513d006f83065f5d206063233f5300930f00a07e0016b1002c7d445a4300ab3800590700798a004728009db82c233731134a008fbf00be8e0031bf00bd00,0x3af0374b7008b112f06af00689f00342016bb7b008617007f64000e92117fa800401e006f2f0773),
  (6,20,0x1d5f00a3006f83825f5d1f6063263f6d930071000070ab000f1a2c7d5a15434700871f00009e0097007828139d070b23550013548f0000be8e49768fbf000000,0x336a4bb7362208bb57af96009f00002000007b862b7b4200a5b33ba46f00174e002f5283992873),
  (6,24,0x1d004c3d3550835f5f5d20606323930f48807e00163a002d0f542c7d48ab430019872d598a00796b4847b9179d370f2377008f5400be8e007677008f4800bd00,0x333034b09160608002b104b359f16bb20003b170994443a0e922a3ba90084a83d402f07b399004d),
  (6,30,0x1d00733d3a6f835f5f5d206063233f7e00803a00a070559bb149937d44154300198700596b3b79970047280f9d7700235500be8e00760031b4490031bf00bd00,0x39f034bb77d2bb73a57af00689f003b2000957b3a0e442a406467851b007f173d4091575f992873),
  (6,36,0x27004c3d249b835f5f5d20606323166d371a7100a04f0024973f2c7d2415431aab561fa77d1779290f4728009db800238e00ad6b0eb50a2c0b770057bf00bd00,0x3330396b77dbd082f691b7d6817243420270e92572b9a1d4e64673ba4077fa83d40911ab32f0673),
  (6,42,0x1d009b3d35930f5f5f5d206063231a5304806c00254f002db11b2c7d44ab4300a73817597d0f794a0047b9009d8e0023880e136b16ac12000b770031bf00bd00,0x38c0374662f251b7d861725359f1a0e201a049a1a2b441d52a5073ba9257fa81a402f470c271aa2),
  (6,48,0x1d2b733d0050830a5f5d20606366676d0b802a001f700024373f937d4413430a0b871f59776479bf00478e009d890e230a00ad54486a0000b47700bbbf00bd00,0x366034b1b7d3bb7707f104b0e9f0a0520274ea30094440a405b1c3ba46f7f173d405347a24f0a9b),
  (6,66,0x98004c3d6c6f3c5f475d5d6063233f37003f6c4a134f2eb6b112937d448f4300198e6518126479b70b7812009d891b235500bb6b00ac46000b5b0031bf00bd00,0x38c030e2f6c52087d73af7d528336052018957b122b7b088253671f72007f176f400f460c996cab),
  (6,90,0x1d00233d3550835f5f5d5d6063233f4a04805300a08e554bb13f2c7d4415434bab381f592264792900477b009d6600236b008617001300000e920031bf00bd00,0x33e0374097d62637d69107d3f9f19a2207d2b7b5693441d40646e16877d7fa83d4091477a2f284d),
  (10,20,0x985f73a31250615d6e141f4f632600a1710f2500a070ab9b001a2c1539007c47978700ba79293700b97828130007b69cad004a548fbf00be8e310100bd8d3000,0x3336a7426112208bb26af964605265b954504263b2b7b422685a992a42627174e1e2699834d1d26)
]

private def aff4Chunk_3 : List (Nat × Nat × Nat × Nat) := [
  (10,30,0x98837353001f4f5d26149660636d17a14fab2500a7700f9b007d47973900ba261487001879971305070b28370077558fbf00be8ebeac0049b431bf00bd335700,0x39f09bb031196464e00af2168051e3b957b7f005b2b2fa50027a94e1e008417914000275f4da300),
  (10,40,0x984f73a3206f2e5d46147e60636d17a74f3f6c19a070979b2fba939e3900195614871f180b976700777828bf00078e2376008eb50aac0049b457bf00489f3000,0x333464b03111e69a607af21687f008b202f042e272b7b1e0052a9ba4100841791400027b390532e),
  (10,50,0x982eb21c1343835d3a141a60636d3fa14f802521ba709e8a0b7d6b0f391f7cb614870d7779975800078e287600b855b7370512546aac00499f31bf00bd334600,0x668c091b0311aa084225af212f052334957b1e2c523e44a53e5ba95ea40c841791532e270c4da31a),
  (10,70,0x983d735a0e505f5d5d11ba60633717a14f3f251f1f70b19b00432cab3900be8e14870da77997671e0747288900366b9c1300a99646ac005b0b31bf00bd338f00,0x30eb7740311394e1e25af835705258b957bbb3d652b821b3c3ba911260084170f7f0027b34da300),
  (10,80,0x984773a3136f5f5d37112056636d171f0b3f250077700f9b007d93ab3900436c0a870d184757670ab99f28372e07552313005b6b48a60049b48f7f00bd8d2f00,0x333094b031183b71425af2168bb258b954553231f2b7ba5183ba90f1b257e1791401827b34d1d1b),
  (10,90,0x9883731c1350565dae11600b636d10774f3f25001f700f9b00432c0a391e19ac57870a8b9f9767210747283719b86b9ca60086b5847f0049b32fbf00bd338f00,0x38cb774031162691425af213f53231f957bbb0b5b2b441b3c7ea9164119a71791670a27474da322),
  (14,28,0x980a4c1c536fa2720c26816d63a1710025806c871f1a007d5a15390f19007c59143837a70056b9ae9d890b0055b8ad9c88bf00be8e4976310100bd8d48753000,0x336221106691a2b35211005681a1b8b86aa65421aa57b85a964411aa4a33b523e991a4d1d2f513d),
  (14,42,0x72009b1c5f6fb28b0c7e81ab87a14f0025676c931f2a0024ba15233719155659133847a7001f584a9d8fbf006b8ead4b880b000a3bac12315700bd332275bb00,0x34603746669031b359faa057f002b8b92a7049a2273a385173e4100a4b33b5e6f40004d3f535183),
  (14,56,0x980b431c5f6f831a10375a5363a1710f25076c231f4f239b53ae870f19007c59773847a700be671b7637970055b8adaf880b006b36132706bf00bd8d48755b00,0x333864b874203b73521100527172b8b9f52bb07101b7b85a9644113a43f3b17a27f0026a32f513d),
  (14,70,0x9807731c5f6f3c970937075323a14f0f9b3f6c931f70007d1377870f19007c67ab3847a700b7b91baf3757156bb81323880b00547b497f5bbf00bd33484b8f00,0x38c2f114b270373359f10bb57112b8b20636567061b3f8517647f06a4b33ba80f990043a32f5183),
  (14,84,0x970b4c1c5f6f838b09563f5363a1b60825806c931f4f009b8eab870f1900b759143847a7221f672223379700967bad9c880b006b3b13aa8fbf00bd0e2f753000,0x333034b3e5703b73562630568192b8b9fa7bb72051b7b852e0f4119a4b33b176f7f0073a32f517a),
  (30,60,0x981373a300a73c075a0e5547972317ba263f3700a0703b9b18710bb00f2743258fbf00188e7e67267078282f1e0701578800366b7dbb0417b4460a005b003000,0x333197f03330eb7090a274b681e0a8b831804135f2b7b293c6437821b0a1f4f6f400b56b30f281b),
  (30,90,0x9805233711a14f4aae0b555fb15c104a138f5300a770654b180e7997161e0725ab890018221fbb05700b28310f5b1e31bf0086177d13252cb4920f0077005700,0x383360516226263093d6538686e031f9f187f2c3d2b0f4609276e161b0c3b3d10400e0b472f2822),
  (42,84,0x27004c1c1b6f37070b564a135c5cb60804806c7f1fbf00248e7e4bb0441a436c14384ba7221f58221abb28009607249c8867141b3bacaa127f00300e77003000,0x3a303743e360e081462af38680f378b53270472089b44082e5b1c04a4133b876f4012666790287a),
  (70,140,0x98114c1c0d503c290c14b9605c89100855806c05a070012418492cb001007c8d143825181009580c1178282120b8219c882d145445ac0465b400a50048a93000,0xbc8c9174249918081d1c103d68201534205d042c0994446d3c647104a41984a8b140007d0c903908)
]

private def allAff4Rows : List (Nat × Nat × Nat × Nat) :=
  aff4Chunk_0 ++ aff4Chunk_1 ++ aff4Chunk_2 ++ aff4Chunk_3

private theorem aff4Chunk_0_ok : checkAff4List aff4Chunk_0 = true := by decide +kernel
private theorem aff4Chunk_1_ok : checkAff4List aff4Chunk_1 = true := by decide +kernel
private theorem aff4Chunk_2_ok : checkAff4List aff4Chunk_2 = true := by decide +kernel
private theorem aff4Chunk_3_ok : checkAff4List aff4Chunk_3 = true := by decide +kernel

private theorem keys3_eq_aff4 : keys3List = allAff4Rows.map (fun r => (r.1, r.2.1)) := by decide +kernel

private lemma allAff4Rows_ok : ∀ r ∈ allAff4Rows, checkAff4Row r = true := by
  intro r hr
  have h1 : ∀ L : List (Nat × Nat × Nat × Nat), checkAff4List L = true → ∀ x ∈ L, checkAff4Row x = true := by
    intro L hL; induction L with
    | nil => intro x hx; simp at hx
    | cons a ls ih =>
      dsimp only [checkAff4List] at hL; simp only [Bool.and_eq_true] at hL
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hL.1; exact ih hL.2 x hx'
  dsimp only [allAff4Rows] at hr
  simp only [List.mem_append] at hr
  rcases hr with ((h | h) | h) | h
  · exact h1 _ aff4Chunk_0_ok r h
  · exact h1 _ aff4Chunk_1_ok r h
  · exact h1 _ aff4Chunk_2_ok r h
  · exact h1 _ aff4Chunk_3_ok r h

private lemma pool4_eq_filter_pool3 (k1 k2 c : Nat) :
    pool4 k1 k2 c = (pool3 k1 k2).filter (fun y => nonUnit105 (sub210 y c)) := by
  dsimp only [pool4, pool3]
  rw [List.filter_filter]
  congr 1; funext y; simp [Bool.and_comm]

private lemma checkAff4Loop_mem (k1 k2 : Nat) :
    ∀ (cs : List Nat) (cur rem w1 : Nat),
      checkAff4Loop k1 k2 (pool3 k1 k2) cs cur rem w1 = true →
      ∀ c ∈ cs, c ≠ k1 → c ≠ k2 → 4 ≤ (pool4 k1 k2 c).length →
      ∃ code : Nat, checkAff4One k1 k2 c code = true := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ c hc; simp at hc
  | cons c0 cs ih =>
    intro cur rem w1 h c hc hne1 hne2 hlen
    dsimp only [checkAff4Loop] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [pool4_eq_filter_pool3] at hlen
      have hok := h.1
      simp only [hne1, hne2, hlen, bne_self_eq_false, ne_eq, not_false_eq_true, bne_iff_ne,
        decide_true, and_self, ↓reduceIte] at hok
      exact ⟨_, hok⟩
    · exact ih _ _ _ h.2 c hc' hne1 hne2 hlen

private lemma checkRecList_mem (L : List (Nat × Nat × Nat × List Nat)) (h : checkRecList L = true) :
    ∀ r ∈ L, checkRec4 r = true := by
  induction L with
  | nil => intro r hr; simp at hr
  | cons a rs ih =>
    dsimp only [checkRecList] at h; simp only [Bool.and_eq_true] at h
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr'
    · exact h.1
    · exact ih h.2 r hr'

private lemma mem_evens210 (e : Nat) (hpos : 0 < e) (hlt : e < 210) (hev : e % 2 = 0) : e ∈ evens210 := by
  dsimp only [evens210]; rw [List.mem_map]
  exact ⟨e / 2 - 1, List.mem_range.mpr (by omega), by omega⟩

end H3R1H1R1H1R1H4

theorem OMA.solution :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1.H4 := by
  classical
  intro B0 hB08 h0B0 hE04 hnB0
  by_contra hnc0
  let E0 := B0.filter (fun x : ZMod 210 => x.val % 2 = 0)
  have h0E0 : (0 : ZMod 210) ∈ E0 := Finset.mem_filter.mpr ⟨h0B0, by decide⟩
  have hE0e_card : (E0.erase 0).card = 3 := by rw [Finset.card_erase_of_mem h0E0, hE04]
  obtain ⟨e1, e2, e3, he12, he13, he23, hE0er⟩ := Finset.card_eq_three.mp hE0e_card
  have he1_er : e1 ∈ E0.erase 0 := by rw [hE0er]; simp
  have he2_er : e2 ∈ E0.erase 0 := by rw [hE0er]; simp
  have he3_er : e3 ∈ E0.erase 0 := by rw [hE0er]; simp
  have he1_ne0 : e1 ≠ 0 := (Finset.mem_erase.mp he1_er).1
  have he2_ne0 : e2 ≠ 0 := (Finset.mem_erase.mp he2_er).1
  have he3_ne0 : e3 ≠ 0 := (Finset.mem_erase.mp he3_er).1
  have he1E0 : e1 ∈ E0 := (Finset.mem_erase.mp he1_er).2
  have he2E0 : e2 ∈ E0 := (Finset.mem_erase.mp he2_er).2
  have he3E0 : e3 ∈ E0 := (Finset.mem_erase.mp he3_er).2
  have he1B0 : e1 ∈ B0 := (Finset.mem_filter.mp he1E0).1
  have he2B0 : e2 ∈ B0 := (Finset.mem_filter.mp he2E0).1
  have he3B0 : e3 ∈ B0 := (Finset.mem_filter.mp he3E0).1
  have he1_ev : e1.val % 2 = 0 := (Finset.mem_filter.mp he1E0).2
  have he2_ev : e2.val % 2 = 0 := (Finset.mem_filter.mp he2E0).2
  have he3_ev : e3.val % 2 = 0 := (Finset.mem_filter.mp he3E0).2
  -- Helper for affine image invariants
  have aff_inv : ∀ (u : (ZMod 210)ˣ) (t : ZMod 210) (B : Finset (ZMod 210)),
      t.val % 2 = 0 →
      (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
      Function.Injective (fun x : ZMod 210 => (u : ZMod 210) * (x - t)) ∧
      (∀ x : ZMod 210, ((u : ZMod 210) * (x - t)).val % 2 = x.val % 2) ∧
      (∀ x ∈ B.image (fun x => (u : ZMod 210) * (x - t)),
       ∀ y ∈ B.image (fun x => (u : ZMod 210) * (x - t)), ¬ IsUnit (y - x)) := by
    intro u t B ht_ev hnB
    have hu_odd : (u : ZMod 210).val % 2 = 1 := by
      have hcop2 : Nat.Coprime (u : ZMod 210).val 2 :=
        (ZMod.val_coe_unit_coprime u).coprime_dvd_right (by decide : 2 ∣ 210)
      have hndvd : ¬ 2 ∣ (u : ZMod 210).val := fun hd => by
        have := Nat.dvd_gcd hd (dvd_refl 2); rw [hcop2] at this; omega
      omega
    refine ⟨fun x y hxy => ?_, fun x => ?_, fun x hx y hy hunit => ?_⟩
    · have h1 := congrArg (fun z : ZMod 210 => ((u⁻¹ : (ZMod 210)ˣ) : ZMod 210) * z) hxy
      simp only [← mul_assoc, Units.inv_mul, one_mul] at h1
      exact sub_left_inj.mp h1
    · rw [ZMod.val_mul]
      have h1 : ((u : ZMod 210).val * (x - t).val % 210) % 2 = ((u : ZMod 210).val * (x - t).val) % 2 := by omega
      rw [h1, Nat.mul_mod, hu_odd, one_mul, Nat.mod_mod, ← H3R1H1R1H1R1H4.sub210_eq_val]
      dsimp only [H3R1H1R1H1R1H4.sub210]
      have := x.val_lt; have := t.val_lt; omega
    · rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
      apply hnB x0 hx0 y0 hy0
      have hmul : (u : ZMod 210) * (y0 - x0) = (u : ZMod 210) * (y0 - t) - (u : ZMod 210) * (x0 - t) := by ring
      rw [← hmul] at hunit
      have := (u⁻¹).isUnit.mul hunit
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using this
  -- Step 1: scale e1 to 2*d via unit_scale_even210
  obtain ⟨u0, d, hd_mem, hu0e1⟩ := H3R1H1R1H1R1H4.unit_scale_even210 e1 he1_ne0 he1_ev
  have hd_in : d ∈ H3R1H1R1H1R1H4.dsList := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
    dsimp only [H3R1H1R1H1R1H4.dsList]
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hd_lt : 2 * d < 210 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
  rcases aff_inv u0 0 B0 (by decide) hnB0 with ⟨hf0_inj, hf0_mod2, hnB1⟩
  let f0 : ZMod 210 → ZMod 210 := fun x => (u0 : ZMod 210) * (x - 0)
  let B1 := B0.image f0
  have hnc1 : ¬ H3R1H1R1H1R1H4.Coll2 B1 := fun hc => hnc0 (H3R1H1R1H1R1H4.coll2_of_affine u0 0 hc)
  have hB1_8 : B1.card = 8 := (Finset.card_image_of_injective B0 hf0_inj).trans hB08
  have h0B1 : (0 : ZMod 210) ∈ B1 := Finset.mem_image.mpr ⟨0, h0B0, by simp [f0]⟩
  let a1 : ZMod 210 := ((2 * d : ℕ) : ZMod 210)
  have ha1_val : a1.val = 2 * d := ZMod.val_natCast_of_lt hd_lt
  have ha1B1 : a1 ∈ B1 := Finset.mem_image.mpr ⟨e1, he1B0, by dsimp [f0, a1]; rw [sub_zero]; exact hu0e1⟩
  have ha1_ev : a1.val % 2 = 0 := by rw [ha1_val]; omega
  let b1 : ZMod 210 := f0 e2
  let c1 : ZMod 210 := f0 e3
  have hb1B1 : b1 ∈ B1 := Finset.mem_image_of_mem f0 he2B0
  have hc1B1 : c1 ∈ B1 := Finset.mem_image_of_mem f0 he3B0
  have hb1_ev : b1.val % 2 = 0 := by rw [hf0_mod2]; exact he2_ev
  have hc1_ev : c1.val % 2 = 0 := by rw [hf0_mod2]; exact he3_ev
  have hb1_ne0 : b1 ≠ 0 := fun h => he2_ne0 (hf0_inj (by simpa [b1, f0] using h))
  have hb1_nea : b1 ≠ a1 := fun h => he12 (hf0_inj (by
    dsimp only; rw [sub_zero, sub_zero, hu0e1]; dsimp [b1, f0, a1] at h; rw [sub_zero] at h; exact h.symm))
  have hc1_ne0 : c1 ≠ 0 := fun h => he3_ne0 (hf0_inj (by simpa [c1, f0] using h))
  have hc1_nea : c1 ≠ a1 := fun h => he13 (hf0_inj (by
    dsimp only; rw [sub_zero, sub_zero, hu0e1]; dsimp [c1, f0, a1] at h; rw [sub_zero] at h; exact h.symm))
  have hc1_neb : c1 ≠ b1 := fun h => he23 (hf0_inj h.symm)
  have hb1_val_ne : b1.val ≠ 2 * d := fun h => hb1_nea (ZMod.val_injective 210 (by rw [h, ha1_val]))
  have hb1_pos : 0 < b1.val := by by_contra h0; apply hb1_ne0; exact ZMod.val_injective 210 (by simpa using (show b1.val = 0 by omega))
  let O1 := B1.filter (fun x : ZMod 210 => x.val % 2 ≠ 0)
  have hE1card : (B1.filter (fun x : ZMod 210 => x.val % 2 = 0)).card = 4 := by
    have hEq : B1.filter (fun x : ZMod 210 => x.val % 2 = 0) = E0.image f0 := by
      ext z; simp only [Finset.mem_filter, Finset.mem_image, B1, E0]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩; exact ⟨x, ⟨hx, by rwa [hf0_mod2] at hz⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxv⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rw [hf0_mod2]; exact hxv⟩
    rw [hEq, Finset.card_image_of_injective E0 hf0_inj, hE04]
  have hO1card : O1.card = 4 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := B1) (p := fun x : ZMod 210 => x.val % 2 = 0)
    have hOeq : O1 = B1.filter (fun x : ZMod 210 => ¬ x.val % 2 = 0) := rfl
    rw [← hOeq, hE1card] at hadd; omega
  have hpool3_ge4 : 4 ≤ (H3R1H1R1H1R1H4.pool3 (2 * d) b1.val).length := by
    let Xvals := (O1.image ZMod.val).toList
    have hXlen : Xvals.length = 4 := by
      rw [Finset.length_toList, Finset.card_image_of_injective O1 (ZMod.val_injective 210), hO1card]
    have hXnd : Xvals.Nodup := Finset.nodup_toList _
    have hXsub : ∀ z ∈ Xvals, z ∈ H3R1H1R1H1R1H4.pool3 (2 * d) b1.val := by
      intro z hz; rw [Finset.mem_toList, Finset.mem_image] at hz; rcases hz with ⟨x, hx, rfl⟩
      have hxB : x ∈ B1 := (Finset.mem_filter.mp hx).1
      have hxodd : x.val % 2 = 1 := by have := (Finset.mem_filter.mp hx).2; omega
      dsimp only [H3R1H1R1H1R1H4.pool3]; rw [List.mem_filter]
      refine ⟨H3R1H1R1H1R1H4.mem_allOdds x.val x.val_lt hxodd
        (H3R1H1R1H1R1H4.nonUnit105_of_not_isUnit hxodd (by simpa only [sub_zero] using hnB1 0 h0B1 x hxB)), ?_⟩
      simp only [Bool.and_eq_true]
      have hodd_sub : ∀ e : ZMod 210, e.val % 2 = 0 → (x - e).val % 2 = 1 := fun e he => by
        rw [← H3R1H1R1H1R1H4.sub210_eq_val]; dsimp only [H3R1H1R1H1R1H4.sub210]; have := x.val_lt; have := e.val_lt; omega
      exact ⟨by rw [← ha1_val, H3R1H1R1H1R1H4.sub210_eq_val]; exact H3R1H1R1H1R1H4.nonUnit105_of_not_isUnit (hodd_sub a1 ha1_ev) (hnB1 a1 ha1B1 x hxB),
             by rw [H3R1H1R1H1R1H4.sub210_eq_val]; exact H3R1H1R1H1R1H4.nonUnit105_of_not_isUnit (hodd_sub b1 hb1_ev) (hnB1 b1 hb1B1 x hxB)⟩
    have hle := H3R1H1R1H1R1H4.list_card_le_of_nodup_sub Xvals _ hXnd hXsub
    omega
  -- Step 2: map {0, 2*d, b1} to canonical triple {0, k1, k2} via checkAff3_ok
  have haff3 := H3R1H1R1H1R1H4.checkAff3_ok
  dsimp only [H3R1H1R1H1R1H4.checkAff3] at haff3
  rw [List.all_eq_true] at haff3
  have haff3_1 := haff3 d hd_in; rw [List.all_eq_true] at haff3_1
  have haff3_2 := haff3_1 b1.val (H3R1H1R1H1R1H4.mem_evens210 b1.val hb1_pos b1.val_lt hb1_ev)
  have hcond3 : (b1.val != 2 * d && decide (4 ≤ (H3R1H1R1H1R1H4.pool3 (2 * d) b1.val).length)) = true := by
    simp [hb1_val_ne, hpool3_ge4]
  rw [if_pos hcond3] at haff3_2
  let tu1 := H3R1H1R1H1R1H4.getAff3 d b1.val
  let kk := H3R1H1R1H1R1H4.mapKey3 (2 * d) b1.val tu1.1 tu1.2
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at haff3_2
  rcases haff3_2 with ⟨⟨hu1_cop', ht1_mem0⟩, ⟨⟨⟨⟨⟨⟨himg1_0', himg1_k1'⟩, himg1_k2'⟩, hk1_pos'⟩, hk12'⟩, hk2_lt'⟩, hk3_in'⟩⟩
  have hu1_cop : Nat.gcd tu1.2 210 = 1 := hu1_cop'
  have ht1_mem : tu1.1 = 0 ∨ tu1.1 = 2 * d ∨ tu1.1 = b1.val := by
    rcases ht1_mem0 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have himg1_0 : 0 ∈ [tu1.2 * H3R1H1R1H1R1H4.sub210 0 tu1.1 % 210,
      tu1.2 * H3R1H1R1H1R1H4.sub210 (2 * d) tu1.1 % 210,
      tu1.2 * H3R1H1R1H1R1H4.sub210 b1.val tu1.1 % 210] := himg1_0'
  have himg1_k1 : kk.1 ∈ [tu1.2 * H3R1H1R1H1R1H4.sub210 0 tu1.1 % 210,
      tu1.2 * H3R1H1R1H1R1H4.sub210 (2 * d) tu1.1 % 210,
      tu1.2 * H3R1H1R1H1R1H4.sub210 b1.val tu1.1 % 210] := himg1_k1'
  have himg1_k2 : kk.2 ∈ [tu1.2 * H3R1H1R1H1R1H4.sub210 0 tu1.1 % 210,
      tu1.2 * H3R1H1R1H1R1H4.sub210 (2 * d) tu1.1 % 210,
      tu1.2 * H3R1H1R1H1R1H4.sub210 b1.val tu1.1 % 210] := himg1_k2'
  have hk1_pos : 0 < kk.1 := hk1_pos'
  have hk12 : kk.1 < kk.2 := hk12'
  have hk2_lt : kk.2 < 210 := hk2_lt'
  have hk3_in : kk ∈ H3R1H1R1H1R1H4.keys3List := hk3_in'
  have hu1_unit : IsUnit (tu1.2 : ZMod 210) := (ZMod.isUnit_iff_coprime tu1.2 210).mpr hu1_cop
  let u1 : (ZMod 210)ˣ := hu1_unit.unit
  have hu1_coe : (u1 : ZMod 210) = (tu1.2 : ZMod 210) := IsUnit.unit_spec hu1_unit
  let t1 : ZMod 210 := (tu1.1 : ZMod 210)
  have ht1_lt : tu1.1 < 210 := by
    rcases ht1_mem with h | h | h
    · omega
    · omega
    · rw [h]; exact b1.val_lt
  have ht1_val : t1.val = tu1.1 := ZMod.val_natCast_of_lt ht1_lt
  have ht1_ev : t1.val % 2 = 0 := by
    rw [ht1_val]; rcases ht1_mem with h | h | h
    · omega
    · omega
    · rw [h]; exact hb1_ev
  rcases aff_inv u1 t1 B1 ht1_ev hnB1 with ⟨hf1_inj, hf1_mod2, hnB2⟩
  let f1 : ZMod 210 → ZMod 210 := fun x => (u1 : ZMod 210) * (x - t1)
  let B2 := B1.image f1
  have hnc2 : ¬ H3R1H1R1H1R1H4.Coll2 B2 := fun hc => hnc1 (H3R1H1R1H1R1H4.coll2_of_affine u1 t1 hc)
  have hf1_val : ∀ x : ZMod 210, (f1 x).val = (tu1.2 * H3R1H1R1H1R1H4.sub210 x.val tu1.1) % 210 := fun x => by
    dsimp only [f1]; rw [hu1_coe, ZMod.val_mul, ZMod.val_natCast, ← ht1_val, H3R1H1R1H1R1H4.sub210_eq_val]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hf1_img : ∀ z : Nat, z ∈ [tu1.2 * H3R1H1R1H1R1H4.sub210 0 tu1.1 % 210,
      tu1.2 * H3R1H1R1H1R1H4.sub210 (2 * d) tu1.1 % 210,
      tu1.2 * H3R1H1R1H1R1H4.sub210 b1.val tu1.1 % 210] →
      (z : ZMod 210) = f1 0 ∨ (z : ZMod 210) = f1 a1 ∨ (z : ZMod 210) = f1 b1 := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · left; have h0v : (0 : ZMod 210).val = 0 := by decide
      rw [← h0v, ← hf1_val 0, ZMod.natCast_zmod_val]
    · right; left; rw [← ha1_val, ← hf1_val a1, ZMod.natCast_zmod_val]
    · right; right; rw [← hf1_val b1, ZMod.natCast_zmod_val]
  have hz_B2 : ∀ z : Nat, (z : ZMod 210) = f1 0 ∨ (z : ZMod 210) = f1 a1 ∨ (z : ZMod 210) = f1 b1 →
      (z : ZMod 210) ∈ B2 ∧ (z < 210 → z % 2 = 0) ∧ (f1 c1 ≠ (z : ZMod 210)) := by
    intro z hz; rcases hz with h | h | h
    · refine ⟨h ▸ Finset.mem_image_of_mem f1 h0B1, fun hlt => ?_, fun hc => hc1_ne0 (hf1_inj (hc.trans h))⟩
      rw [← ZMod.val_natCast_of_lt hlt, h, hf1_mod2]; decide
    · refine ⟨h ▸ Finset.mem_image_of_mem f1 ha1B1, fun hlt => ?_, fun hc => hc1_nea (hf1_inj (hc.trans h))⟩
      rw [← ZMod.val_natCast_of_lt hlt, h, hf1_mod2]; exact ha1_ev
    · refine ⟨h ▸ Finset.mem_image_of_mem f1 hb1B1, fun hlt => ?_, fun hc => hc1_neb (hf1_inj (hc.trans h))⟩
      rw [← ZMod.val_natCast_of_lt hlt, h, hf1_mod2]; exact hb1_ev
  rcases hz_B2 0 (hf1_img 0 himg1_0) with ⟨h0B2, _, hc2_ne0⟩
  rcases hz_B2 kk.1 (hf1_img kk.1 himg1_k1) with ⟨hk1B2, hk1_ev_f, hc2_nek1⟩
  rcases hz_B2 kk.2 (hf1_img kk.2 himg1_k2) with ⟨hk2B2, hk2_ev_f, hc2_nek2⟩
  have h0B2' : (0 : ZMod 210) ∈ B2 := by simpa using h0B2
  have hk1_ev : kk.1 % 2 = 0 := hk1_ev_f (by omega)
  have hk2_ev : kk.2 % 2 = 0 := hk2_ev_f hk2_lt
  let c2 : ZMod 210 := f1 c1
  have hc2B2 : c2 ∈ B2 := Finset.mem_image_of_mem f1 hc1B1
  have hc2_ev : c2.val % 2 = 0 := by rw [hf1_mod2]; exact hc1_ev
  have hc2_pos : 0 < c2.val := by
    by_contra h0; apply hc2_ne0; exact ZMod.val_injective 210 (by simpa using (show c2.val = 0 by omega))
  have hc2_val_ne1 : c2.val ≠ kk.1 := fun h => hc2_nek1 (ZMod.val_injective 210 (by rw [h, ZMod.val_natCast_of_lt (by omega)]))
  have hc2_val_ne2 : c2.val ≠ kk.2 := fun h => hc2_nek2 (ZMod.val_injective 210 (by rw [h, ZMod.val_natCast_of_lt hk2_lt]))
  let O2 := O1.image f1
  have hO2card : O2.card = 4 := (Finset.card_image_of_injective O1 hf1_inj).trans hO1card
  have hpool4_ge4 : 4 ≤ (H3R1H1R1H1R1H4.pool4 kk.1 kk.2 c2.val).length := by
    let Xvals := (O2.image ZMod.val).toList
    have hXlen : Xvals.length = 4 := by
      rw [Finset.length_toList, Finset.card_image_of_injective O2 (ZMod.val_injective 210), hO2card]
    have hXnd : Xvals.Nodup := Finset.nodup_toList _
    have hXsub : ∀ z ∈ Xvals, z ∈ H3R1H1R1H1R1H4.pool4 kk.1 kk.2 c2.val := by
      intro z hz; rw [Finset.mem_toList, Finset.mem_image] at hz; rcases hz with ⟨y, hyO2, rfl⟩
      rcases Finset.mem_image.mp hyO2 with ⟨y0, hy0O1, rfl⟩
      have hy0B1 : y0 ∈ B1 := (Finset.mem_filter.mp hy0O1).1
      have hy0odd : y0.val % 2 = 1 := by have := (Finset.mem_filter.mp hy0O1).2; omega
      have hyB2 : f1 y0 ∈ B2 := Finset.mem_image_of_mem f1 hy0B1
      have hyodd : (f1 y0).val % 2 = 1 := by rw [hf1_mod2]; exact hy0odd
      dsimp only [H3R1H1R1H1R1H4.pool4]; rw [List.mem_filter]
      refine ⟨H3R1H1R1H1R1H4.mem_allOdds (f1 y0).val (f1 y0).val_lt hyodd
        (H3R1H1R1H1R1H4.nonUnit105_of_not_isUnit hyodd (by simpa only [sub_zero] using hnB2 0 h0B2' (f1 y0) hyB2)), ?_⟩
      simp only [Bool.and_eq_true]
      have hsub_ok : ∀ (k : Nat), k < 210 → k % 2 = 0 → (k : ZMod 210) ∈ B2 →
          H3R1H1R1H1R1H4.nonUnit105 (H3R1H1R1H1R1H4.sub210 (f1 y0).val k) = true := fun k hklt hkev hkB2 => by
        have hkv : ((k : ZMod 210)).val = k := ZMod.val_natCast_of_lt hklt
        rw [← hkv, H3R1H1R1H1R1H4.sub210_eq_val]
        have hodd_sub : (f1 y0 - (k : ZMod 210)).val % 2 = 1 := by
          rw [← H3R1H1R1H1R1H4.sub210_eq_val]; dsimp only [H3R1H1R1H1R1H4.sub210]; have := (f1 y0).val_lt; omega
        exact H3R1H1R1H1R1H4.nonUnit105_of_not_isUnit hodd_sub (hnB2 (k : ZMod 210) hkB2 (f1 y0) hyB2)
      exact ⟨⟨hsub_ok kk.1 (by omega) hk1_ev hk1B2, hsub_ok kk.2 hk2_lt hk2_ev hk2B2⟩,
             hsub_ok c2.val c2.val_lt hc2_ev (by simpa only [ZMod.natCast_zmod_val] using hc2B2)⟩
    have hle := H3R1H1R1H1R1H4.list_card_le_of_nodup_sub Xvals _ hXnd hXsub
    omega
  -- Step 3: map {0, kk.1, kk.2, c2} to canonical 4-set via allAff4Rows_ok
  rw [H3R1H1R1H1R1H4.keys3_eq_aff4, List.mem_map] at hk3_in
  rcases hk3_in with ⟨row4, hrow4_in, hrow4_eq⟩
  have hrow4_ok := H3R1H1R1H1R1H4.allAff4Rows_ok row4 hrow4_in
  rcases row4 with ⟨rk1, rk2, rw0, rw1⟩
  dsimp only at hrow4_eq
  have hrk1 : rk1 = kk.1 := congrArg Prod.fst hrow4_eq
  have hrk2 : rk2 = kk.2 := congrArg Prod.snd hrow4_eq
  subst hrk1; subst hrk2
  dsimp only [H3R1H1R1H1R1H4.checkAff4Row] at hrow4_ok
  obtain ⟨code, hcode_ok⟩ := H3R1H1R1H1R1H4.checkAff4Loop_mem kk.1 kk.2 H3R1H1R1H1R1H4.evens210 rw0 64 rw1 hrow4_ok
    c2.val (H3R1H1R1H1R1H4.mem_evens210 c2.val hc2_pos c2.val_lt hc2_ev) hc2_val_ne1 hc2_val_ne2 hpool4_ge4
  dsimp only [H3R1H1R1H1R1H4.checkAff4One] at hcode_ok
  let t2N := H3R1H1R1H1R1H4.decodeT kk.1 kk.2 c2.val (code % 4)
  let u2N := match H3R1H1R1H1R1H4.units210[code / 4]? with | none => 0 | some v => v
  let mm := H3R1H1R1H1R1H4.mapKey4 kk.1 kk.2 c2.val t2N u2N
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hcode_ok
  have hu2_cop : Nat.gcd u2N 210 = 1 := hcode_ok.1.1.1.1.1.1.1.1.1.1
  have ht2_mem : t2N = 0 ∨ t2N = kk.1 ∨ t2N = kk.2 ∨ t2N = c2.val := by
    rcases hcode_ok.1.1.1.1.1.1.1.1.1.2 with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have himg2_0 := hcode_ok.1.1.1.1.1.1.1.1.2
  have himg2_m1 := hcode_ok.1.1.1.1.1.1.1.2
  have himg2_m2 := hcode_ok.1.1.1.1.1.1.2
  have himg2_m3 := hcode_ok.1.1.1.1.1.2
  have hm1_pos : 0 < mm.1 := hcode_ok.1.1.1.1.2
  have hm12 : mm.1 < mm.2.1 := hcode_ok.1.1.1.2
  have hm23 : mm.2.1 < mm.2.2 := hcode_ok.1.1.2
  have hm3_lt : mm.2.2 < 210 := hcode_ok.1.2
  have hm_in_keys : mm ∈ H3R1H1R1H1R1H4.allKeys4 := by
    rw [← H3R1H1R1H1R1H4.key4Tree_eq]
    exact H3R1H1R1H1R1H4.memTree_sound mm H3R1H1R1H1R1H4.key4Tree hcode_ok.2
  have hu2_unit : IsUnit (u2N : ZMod 210) := (ZMod.isUnit_iff_coprime u2N 210).mpr hu2_cop
  let u2 : (ZMod 210)ˣ := hu2_unit.unit
  have hu2_coe : (u2 : ZMod 210) = (u2N : ZMod 210) := IsUnit.unit_spec hu2_unit
  let t2 : ZMod 210 := (t2N : ZMod 210)
  have ht2_lt : t2N < 210 := by
    rcases ht2_mem with h | h | h | h
    · omega
    · omega
    · omega
    · rw [h]; exact c2.val_lt
  have ht2_val : t2.val = t2N := ZMod.val_natCast_of_lt ht2_lt
  have ht2_ev : t2.val % 2 = 0 := by
    rw [ht2_val]; rcases ht2_mem with h | h | h | h
    · omega
    · rw [h]; exact hk1_ev
    · rw [h]; exact hk2_ev
    · rw [h]; exact hc2_ev
  rcases aff_inv u2 t2 B2 ht2_ev hnB2 with ⟨hf2_inj, hf2_mod2, hnB3⟩
  let f2 : ZMod 210 → ZMod 210 := fun x => (u2 : ZMod 210) * (x - t2)
  let B3 := B2.image f2
  have hnc3 : ¬ H3R1H1R1H1R1H4.Coll2 B3 := fun hc => hnc2 (H3R1H1R1H1R1H4.coll2_of_affine u2 t2 hc)
  have hf2_val : ∀ x : ZMod 210, (f2 x).val = (u2N * H3R1H1R1H1R1H4.sub210 x.val t2N) % 210 := fun x => by
    dsimp only [f2]; rw [hu2_coe, ZMod.val_mul, ZMod.val_natCast, ← ht2_val, H3R1H1R1H1R1H4.sub210_eq_val]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hf2_in : ∀ z : Nat, z ∈ [u2N * H3R1H1R1H1R1H4.sub210 0 t2N % 210,
      u2N * H3R1H1R1H1R1H4.sub210 kk.1 t2N % 210,
      u2N * H3R1H1R1H1R1H4.sub210 kk.2 t2N % 210,
      u2N * H3R1H1R1H1R1H4.sub210 c2.val t2N % 210] →
      (z : ZMod 210) ∈ B3 ∧ (z < 210 → z % 2 = 0) := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · have h0v : (0 : ZMod 210).val = 0 := by decide
      have heq : ((u2N * H3R1H1R1H1R1H4.sub210 0 t2N % 210 : Nat) : ZMod 210) = f2 0 := by
        rw [← h0v, ← hf2_val 0, ZMod.natCast_zmod_val]
      refine ⟨heq ▸ Finset.mem_image_of_mem f2 h0B2', fun hlt => ?_⟩
      rw [← ZMod.val_natCast_of_lt hlt, heq, hf2_mod2]; decide
    · have hk1v : ((kk.1 : ZMod 210)).val = kk.1 := ZMod.val_natCast_of_lt (by omega)
      have heq : ((u2N * H3R1H1R1H1R1H4.sub210 kk.1 t2N % 210 : Nat) : ZMod 210) = f2 (kk.1 : ZMod 210) := by
        conv_lhs => rw [← hk1v, ← hf2_val (kk.1 : ZMod 210)]
        exact ZMod.natCast_zmod_val _
      refine ⟨heq ▸ Finset.mem_image_of_mem f2 hk1B2, fun hlt => ?_⟩
      rw [← ZMod.val_natCast_of_lt hlt, heq, hf2_mod2, hk1v]; exact hk1_ev
    · have hk2v : ((kk.2 : ZMod 210)).val = kk.2 := ZMod.val_natCast_of_lt hk2_lt
      have heq : ((u2N * H3R1H1R1H1R1H4.sub210 kk.2 t2N % 210 : Nat) : ZMod 210) = f2 (kk.2 : ZMod 210) := by
        conv_lhs => rw [← hk2v, ← hf2_val (kk.2 : ZMod 210)]
        exact ZMod.natCast_zmod_val _
      refine ⟨heq ▸ Finset.mem_image_of_mem f2 hk2B2, fun hlt => ?_⟩
      rw [← ZMod.val_natCast_of_lt hlt, heq, hf2_mod2, hk2v]; exact hk2_ev
    · have heq : ((u2N * H3R1H1R1H1R1H4.sub210 c2.val t2N % 210 : Nat) : ZMod 210) = f2 c2 := by
        rw [← hf2_val c2, ZMod.natCast_zmod_val]
      refine ⟨heq ▸ Finset.mem_image_of_mem f2 hc2B2, fun hlt => ?_⟩
      rw [← ZMod.val_natCast_of_lt hlt, heq, hf2_mod2]; exact hc2_ev
  have h0B3 : (0 : ZMod 210) ∈ B3 := by simpa using (hf2_in 0 himg2_0).1
  have hm1B3 : (mm.1 : ZMod 210) ∈ B3 := (hf2_in mm.1 himg2_m1).1
  have hm2B3 : (mm.2.1 : ZMod 210) ∈ B3 := (hf2_in mm.2.1 himg2_m2).1
  have hm3B3 : (mm.2.2 : ZMod 210) ∈ B3 := (hf2_in mm.2.2 himg2_m3).1
  have hm1_ev : mm.1 % 2 = 0 := (hf2_in mm.1 himg2_m1).2 (by omega)
  have hm2_ev : mm.2.1 % 2 = 0 := (hf2_in mm.2.1 himg2_m2).2 (by omega)
  have hm3_ev : mm.2.2 % 2 = 0 := (hf2_in mm.2.2 himg2_m3).2 hm3_lt
  -- Extract verified record for mm
  dsimp only [H3R1H1R1H1R1H4.allKeys4] at hm_in_keys
  rw [List.mem_flatMap] at hm_in_keys
  rcases hm_in_keys with ⟨chunk, hchunk_in, hmap_in⟩
  rw [List.mem_map] at hmap_in
  rcases hmap_in with ⟨r, hr_in, hr_eq⟩
  have hr_ok : H3R1H1R1H1R1H4.checkRec4 r = true :=
    H3R1H1R1H1R1H4.checkRecList_mem chunk (H3R1H1R1H1R1H4.allChunks_ok chunk hchunk_in) r hr_in
  rcases r with ⟨rm1, rm2, rm3, rws⟩
  dsimp only at hr_eq
  have hrm1 : rm1 = mm.1 := congrArg Prod.fst hr_eq
  have hrm2 : rm2 = mm.2.1 := congrArg (fun p => p.2.1) hr_eq
  have hrm3 : rm3 = mm.2.2 := congrArg (fun p => p.2.2) hr_eq
  subst hrm1; subst hrm2; subst hrm3
  dsimp only [H3R1H1R1H1R1H4.checkRec4] at hr_ok
  let O3 := O2.image f2
  have hO3card : O3.card = 4 := (Finset.card_image_of_injective O2 hf2_inj).trans hO2card
  let X := (O3.image ZMod.val).toList
  have hXnd : X.Nodup := Finset.nodup_toList _
  have hXlen : X.length = 4 := by
    rw [Finset.length_toList, Finset.card_image_of_injective O3 (ZMod.val_injective 210), hO3card]
  have hBnd : [0, mm.1, mm.2.1, mm.2.2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by simp⟩
  have hBlt : ∀ z ∈ [0, mm.1, mm.2.1, mm.2.2], z < 210 := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> omega
  have hBmem : ∀ z ∈ [0, mm.1, mm.2.1, mm.2.2], (z : ZMod 210) ∈ B3 := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · simpa using h0B3
    · exact hm1B3
    · exact hm2B3
    · exact hm3B3
  have hXprop : ∀ x ∈ X, x ∈ H3R1H1R1H1R1H4.pool4 mm.1 mm.2.1 mm.2.2 ∧
      x ∉ [0, mm.1, mm.2.1, mm.2.2] ∧ x < 210 ∧ (x : ZMod 210) ∈ B3 := by
    intro x hx
    rw [Finset.mem_toList, Finset.mem_image] at hx
    rcases hx with ⟨y, hyO3, rfl⟩
    rcases Finset.mem_image.mp hyO3 with ⟨y2, hy2O2, rfl⟩
    rcases Finset.mem_image.mp hy2O2 with ⟨y1, hy1O1, rfl⟩
    have hy1B1 : y1 ∈ B1 := (Finset.mem_filter.mp hy1O1).1
    have hy1odd : y1.val % 2 = 1 := by have := (Finset.mem_filter.mp hy1O1).2; omega
    have hy2B2 : f1 y1 ∈ B2 := Finset.mem_image_of_mem f1 hy1B1
    have hyB3 : f2 (f1 y1) ∈ B3 := Finset.mem_image_of_mem f2 hy2B2
    have hyodd : (f2 (f1 y1)).val % 2 = 1 := by rw [hf2_mod2, hf1_mod2]; exact hy1odd
    have hnot : (f2 (f1 y1)).val ∉ [0, mm.1, mm.2.1, mm.2.2] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hinp : (f2 (f1 y1)).val ∈ H3R1H1R1H1R1H4.pool4 mm.1 mm.2.1 mm.2.2 := by
      dsimp only [H3R1H1R1H1R1H4.pool4]; rw [List.mem_filter]
      refine ⟨H3R1H1R1H1R1H4.mem_allOdds (f2 (f1 y1)).val (f2 (f1 y1)).val_lt hyodd
        (H3R1H1R1H1R1H4.nonUnit105_of_not_isUnit hyodd (by simpa only [sub_zero] using hnB3 0 h0B3 (f2 (f1 y1)) hyB3)), ?_⟩
      simp only [Bool.and_eq_true]
      have hsub_ok : ∀ (k : Nat), k < 210 → k % 2 = 0 → (k : ZMod 210) ∈ B3 →
          H3R1H1R1H1R1H4.nonUnit105 (H3R1H1R1H1R1H4.sub210 (f2 (f1 y1)).val k) = true := fun k hklt hkev hkB3 => by
        have hkv : ((k : ZMod 210)).val = k := ZMod.val_natCast_of_lt hklt
        rw [← hkv, H3R1H1R1H1R1H4.sub210_eq_val]
        have hodd_sub : (f2 (f1 y1) - (k : ZMod 210)).val % 2 = 1 := by
          rw [← H3R1H1R1H1R1H4.sub210_eq_val]; dsimp only [H3R1H1R1H1R1H4.sub210]; have := (f2 (f1 y1)).val_lt; omega
        exact H3R1H1R1H1R1H4.nonUnit105_of_not_isUnit hodd_sub (hnB3 (k : ZMod 210) hkB3 (f2 (f1 y1)) hyB3)
      exact ⟨⟨hsub_ok mm.1 (by omega) hm1_ev hm1B3, hsub_ok mm.2.1 (by omega) hm2_ev hm2B3⟩,
             hsub_ok mm.2.2 hm3_lt hm3_ev hm3B3⟩
    exact ⟨hinp, hnot, (f2 (f1 y1)).val_lt, by simpa only [ZMod.natCast_zmod_val] using hyB3⟩
  exact H3R1H1R1H1R1H4.checkRoot_sound B3 hnc3 [0, mm.1, mm.2.1, mm.2.2] 4
    (H3R1H1R1H1R1H4.pool4 mm.1 mm.2.1 mm.2.2) rws hr_ok hBnd hBlt hBmem X hXnd hXlen hXprop
