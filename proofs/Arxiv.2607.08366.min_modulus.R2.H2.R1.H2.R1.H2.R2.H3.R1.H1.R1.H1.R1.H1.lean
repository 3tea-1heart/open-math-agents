import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-
Pure-GMP witness-tree proof of
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H3.R1.H1.R1.H1.R1.H1
(|B| = 8, E(B) = {0}, |O| = 7 odd elements in ZMod 210 with gcd(x, 105) > 1).

Splits O = O0 U Oout where O0 = {x in O | 3 | x} (size <= 35) and Oout = {x in O | 3 not| x} (size <= 22):
1. |O0| >= 5: Any 5-subset S subset O0 translates and scales into ZMod 35 (6Z) to one of 38
   depth-3 surviving 5-sets T; every shift T + a (a in O0) either collides with 0 directly
   or maps under (ZMod 210)* to one of 7 canonical 5-sets whose 2-element extensions in allOdds
   are refuted.
2. |Oout| = 3 (|O0| = 4): Scaling Oout under (ZMod 210)* either collides directly or maps to
   one of 51 canonical triples whose 4-element extensions in O0 are refuted.
3. |Oout| >= 4: Any 4-subset maps via step 2 to one of 97 canonical 4-sets whose 3-element
   extensions in allOdds are refuted.
-/

open Finset

namespace H3R1H1R1H1R1H1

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


private def o3List : List Nat :=
  allOdds.filter (fun x => x % 3 == 0)

private def outList : List Nat :=
  allOdds.filter (fun x => x % 3 != 0)

private def z35List : List Nat :=
  (List.range 34).map (fun k => 6 * (k + 1))

private def units210 : List Nat :=
  (List.range 210).filter (fun u => Nat.gcd u 210 == 1)

private def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x <= y then x :: y :: ys else y :: insertSorted x ys

private def sortList : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

private lemma mem_insertSorted (x y : Nat) (L : List Nat) :
    y ∈ insertSorted x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons a ls ih =>
    dsimp only [insertSorted]
    split_ifs
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto

private lemma mem_sortList (y : Nat) (L : List Nat) : y ∈ sortList L ↔ y ∈ L := by
  induction L with
  | nil => simp [sortList]
  | cons a ls ih => simp only [sortList, mem_insertSorted, List.mem_cons, ih]

private lemma length_insertSorted (x : Nat) (L : List Nat) : (insertSorted x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons a ls ih =>
    dsimp only [insertSorted]; split_ifs
    · rfl
    · simp [ih]

private lemma length_sortList (L : List Nat) : (sortList L).length = L.length := by
  induction L with
  | nil => rfl
  | cons a ls ih => simp [sortList, length_insertSorted, ih]

private lemma nodup_insertSorted (x : Nat) (L : List Nat) (hx : x ∉ L) (hnd : L.Nodup) :
    (insertSorted x L).Nodup := by
  induction L with
  | nil => simp [insertSorted]
  | cons a ls ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons, not_or] at hx
    dsimp only [insertSorted]
    split_ifs
    · exact List.nodup_cons.mpr ⟨by simp [hx.1, hx.2], List.nodup_cons.mpr hnd⟩
    · exact List.nodup_cons.mpr ⟨fun h => by rw [mem_insertSorted] at h; rcases h with rfl | h'; exact hx.1 rfl; exact hnd.1 h',
        ih hx.2 hnd.2⟩

private lemma nodup_sortList (L : List Nat) (hnd : L.Nodup) : (sortList L).Nodup := by
  induction L with
  | nil => simp [sortList]
  | cons a ls ih =>
    rw [List.nodup_cons] at hnd
    exact nodup_insertSorted a (sortList ls) (fun h => hnd.1 ((mem_sortList a ls).mp h)) (ih hnd.2)

private def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  match sortList [a, b, c] with
  | [x, y, z] => (x, y, z)
  | _ => (0, 0, 0)

private def sort4 (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  match sortList [a, b, c, d] with
  | [w, x, y, z] => (w, x, y, z)
  | _ => (0, 0, 0, 0)

private def collectBranches (f : List Nat → List Nat → WSt → List (List Nat) → Option (WSt × List (List Nat)))
    (r : Nat) (B : List Nat) : List Nat → WSt → List (List Nat) → Option (WSt × List (List Nat))
  | [], st, acc => some (st, acc)
  | a :: rest, st, acc =>
    if rest.length < r then some (st, acc)
    else
      match f (B ++ [a]) rest st acc with
      | none => none
      | some (st', acc') => collectBranches f r B rest st' acc'

private def collectLeaves : Nat → List Nat → List Nat → WSt → List (List Nat) → Option (WSt × List (List Nat))
  | 0, B, _, st, acc => some (st, B :: acc)
  | r + 1, B, cands, st, acc =>
    if cands.length < r + 1 then some (st, acc)
    else
      match filterAlive B cands st [] with
      | none => none
      | some (st', alive) =>
        if alive.length < r + 1 then some (st', acc)
        else collectBranches (collectLeaves r) r B alive st' acc

private def z35Data : List (Nat × List Nat) := [
  (1, [0x2b40504032806200d40000000000000000000000000000000000000000000c800000000000000001b0000000000000000035800000c6014c02e801900000000000000000000000000000000000000000000000000000000001b00000000000000000000000000000000000000000000000000000000001a, 0x2f005ac0c701750312054c0b3815202ca057c0ad0141030e05a40be8178030406380ba8189030a0470098018b02a405940af815a028205b80be8178030405ac0ba818902a6064c0b6018f023804c00a9016502be05680a0816902f006080b5818e031204c40c9818a000006140b6018f023805480b2815f, 0x2dc05a40be817802b405040c28188031a06300c3816902fa05e00c1015f02b405040c9018d0318061c0b7017d02f006080b5816502be05680a081880318061c0b7016902f006080b5818e02a405940af815a028206340c3816e02d205f40c1016b031c05d40c9815202ca057c0ad0141031805b80b4817d, 0xc6014c000005d02b4057c0a0816502b405040a9015f02b40504098815202ca057c0ad018a02a605480b2815f0282054c0bb018a02a405940ad014102ee04740b6815402a4057c0ad014102ce05a00988192031006300c3816e02be04c00b38192031006340c3816e02d205f40a0818f032406200c6818c, 0x31c05d40a9816502be05680a0818702d205cc0bc0182030805ac0c7016c031205480c9816502be05900a0819102e605f40c1018402d6063809d017502d8064c0a9013002ca05680b2014100c20194031006a00000000000000000d800000000000000001500000000000000000000000000001ac0000000, 0x30e06440b7016902be05900c78188031a061c0c8816e02d205cc0be815a028206140c6818c032205b80b4817302fa05e00af8164028206480c6018702dc05a40b9817d02f006080b2815a02c805040c6819102dc05cc0be8178030406100b5815202ca057c0ad0164031805b80b4817d02f006080c2016b, 0x19000000000000000003580000000000003180530000000002e815a02be0504098815a02c805480af815a028204e80b2815f02c805040c5013a02ca05680b20141000005480b6815f02b405900a08153023a05480b2815f02b405900a08167000004740c4018d0318057c0ad0164023806480c4018c, 0x2f006080b2815a02c800000a08187032205a40b9818302f006080a9016b02be05680b20189028206440b50173030605f40c1016d030806380b2815f02b40590000014102d405b80c1817d02f006140c2016b02a405d40b2815f02b405900c9814100d20184032806200d400000000000000000000000000, 0x282054c0a9016502be05680c6014102ce062c0c4018d031805680b2016e026006480c60187032205b80af815a02fa06480c40187032205a80b4817302be05900a08188031a06440b5016e02e6060c0be815a030805040c6818c02d405b80b4818302fa05e00af8164031c05040c6018702dc05a40b9817d, 0x2c8059c0ba814102fa05e00c10184031c00000ba818902a406280c2819302ca057c000006900c20194031006a0000000000000000000000002a0000000001ac000000000d80000031805300000000000005d028205680b2015f02b405040b2815f032805040bb811d02b405900aa01520314057c0ad0164, 0x31a06440ad0164028206340c6018702d405a40af817d02f006300c3819102dc05cc0b28164030405040c3819102e805a40b6818302b405900c20141032205d00b50173030605f40af815a02d606380a0817402d405b8098817d02f005940af8164000000000a0816a02dc05a40c18178030406100b2815a, 0x2ea05940af817d02f006080a9818402d606380ca0175031205b00b2814100000000034806100ca0188035006c00000000000000000c801ac000000000000000031805300000000000000000ba05040c4814102b405900c9816502be05680c9013102ca057c0c4014102a406480c4015f02c805a80c90188, 0x2b405900c4014102ca057c0ad0164032205040c4018d0318057c0ba016a02dc061c0c8813102e8057c0ad0164030606440a9017402d405cc0af815a02fa05040b4017402d405b80c8016502be05900c5814102e805a80b701690260060c0be815a032806100a0818302fa05e00c10194030805ac0a9016c, 0x2d606380ad0164030605f40bc0182032805480b5818e02d8057c0ad014102fa05e00c1016602ee06100c70176031405940af818c02820000000000000d20184032806200d40000000006b00a8000000000000000018c029800000000000000000000ba05040ba8141031206180a0815a02c805b40c9015f, 0x1740a0816d028205d40c48141031205b40c9014102b405900c60187032206300af815a02c806280b701870322057c0ad016402d205040c8811d02ca057c0ad017302ec05040ba016a02dc05a40b9815a02fa05e00c1016a02dc05a40b9811c02be05900c10194028206500c1817d02f006080a98184, 0x2fa060809d016502be05900c70000030605f40bc011d031e05b40b2815a02c805040c1817d02f006080a98185030805ac0af815a031a05040be81780304054c0a9018402d606380b2815f0318061c0a0800000000000000006900c20194031006a00000000032000000000000029800000d800000000000, 0xc20194031006a00a80000000006300a60000000000000000000000005d028205b40a08192031005040c6818c030e06440ad0164031405b40b5015f02b405900ba016e028205940af815a02c805a40c5014102e805a80b7015f02c8059c0c1817d02d405b80b4817302b4060c0be8178028206280b30183, 0x31205040c88189030c04e80a0815a02c805a80b7016902e6057c0ad016402d205cc0c98141000000000c1817d02f006080ad016402a4060c0be8178030405b00af815a0282060c0be8178030405980a9816502be06300a0817d02f006080a9819402cc06100b28187032205040000000000000000358069, 0x30605f40ad01640282064c0b6018302fa05e00af815a03240504000018302fa05e00c1016502be06200c6814102fa05e00c1015302ec05980b6018c030e0644098000000d600000000000000001a4030806500c401a8031805300000000000000000000000000005d028206340a0818c030e05040c38191, 0x28205f40bc015302d805940af818c030e064408e013002820000000000000000000000000000d20184032806200d400000000000000001b0000000000ba05040c88141032006180a0815302da05d40a08175031205d00b5016e031205d00b5016e02d2050409d0166032605940af81640304063c0c98166, 0x2a604e80b3817402dc05d00b50169028205a80b70173027605040b2815f02c8060c0be8178026205940ad017d02f006080a08177023a057c0b20182030c05500a0818f026205f40ad016402da06480c40141030a060c0bc015f02b405900c4018d031805040c1817d030405940af815a031a06300c38191, 0x2c80598098018302ca057c0ad017d02f00648098816502be05900c101880282063c0c1817d02b405900c681870282060c0be817802be05680c60191031c05040be8178030405940af8187031c04700980141000000000000000000001b0000006300d20184032806200d4000000000000000000002e8141, 0x2d405b80c48130032805680b201830324057c0ad017d031005040b2815f02c806340c88141030605f40ad018c026006100a0817d02f0057c0c3818402d606380a0800000000000000000000c6014c000005400d20184032806200d40000000000000ba05040a9814102e805a80b7016a02dc05a40a0815a, 0x31a061c0c8818c030e06440aa013a032600000318053000001b0000000000a80000000000000d20184032806200ba05f40bc0141030406480a081880318061c0c8818d030e064408e0141031806440b3013a0308050400000000000018c029800000000000032000000d20184032806200d401b002e8141, 0x30605f40ba818302fa05e00a0818302fa05e00c10187028205f40bc0182031806440b3014102f006080c60187026005dc0b30141030406300c381910000047009801660282014c000000000000000000000000c800000000000000001a40308065028206240a0818302fa05e00be8178030405040c10188, 0x2da05480a0819002ec06480a08192031006340c6017d031006340c6017d02f005040c6017d02f006080c4815302a405f40bc01820312054c08e0130028205e00c1018902d005b409d018b02a405040000000000001b0000000000c80000000000000000000035805d028205980a0817602cc05040b68175, 0x2e8141032006180a90192028206480c4018c028206340c6019102fa05e00c6018702fa05e00c10141030e06440bc018202a406240a0819102fa06080b68175026000000a0817d02f0054c0ba818902a404700980141000000000000000000001500000000000001ac000000000ba05040a90141, 0x30404700be81780304054c09d014100000000036006b00a8000000000000000000002e8141032405040c4018d0282061c0c8816d030606440a9018302fa05040b4018302fa05e00c58141030605f40bc0182026005d40a0817d02f006080a98175031204c00a0800000000000000000000c801ac0000000, 0x30605f40bc0182028205f40bc018202a604c00a080000000000002a000000000000000005d028205b40a08176031405040980193030605f40c9818302fa05e00a0818302fa05e00c10153028201ac00000000000019000000000000000002e8141031805040c38191028206440b681760282060c0be8178, 0xba050403600540000000002e8141030605f40be81780282000000000640000000002e814102ec05040c1817d02f005f40bc018202820000000005400000000000005d028206280a08130030605f40be81780304064c000006c000001900000000000001740a0816d028206400bb01410238060c0be8178, 0x6400ba0150000005d02fa00000320000]),
  (5, [0x2820540030806400000164032800000000000031000000d80000000006a00a800000000000000000000000000000001ac031805d00d2000002980000000000000000190000000000000000000000000000000000006c000000000000000000000000000000000001a000000000000000000000000000000, 0x2b4060c0c2016c030e05a40bc016b0322057c0c48193031805a40bc016b02ea06440b9818e0312057c0a0819202dc05e00b58175032205cc0c10165032605480af815002b405f40b58175032205cc0c1018e032605940b60192028206200ad0155030406380c4819302d0064008e8192000005940ba015f, 0x35800000c6000002e800000a601a40af815202b406480ba015a02d00618000015a02ec0540000018d02b405940a0815002d4060c0ad018802d4057c0a08150031805b80ba018302a4057c0a0815002fa0568000018c02dc05f40c2015202be05400b5818d02dc05f40c20130030e05a40a08150, 0x31205040c9015a030e05a40bc016b02e605d40c7018902be06480a08150031005a40bc016b02ea06080ca0165032405480b6015f028205400ad017802a205d40b4018e032006480b2818502ec06200af8141031a0568036006100b20000000006500000000000006200000000000000000d400000320000, 0x2e805b40c5015a030606340b5015f028205b80a8016a030605480af817d028205680aa018c02dc05f40af818402a005ac0c18131031e061c0c2015f032205680ba818c02dc05f40c20169026005040a8015a032805b80be818402ca05e00c8815f028206380a8015a02fa06100c2819102d605cc0a9015f, 0x2f0054c0b5819402ca06480c4815f031005040ad018d02aa05e00b9816b030405d40c9016502a406200af8174028205680a8006400b20184000000000000194000000000000188000000000a80000035000000d6000000000630000000002e800000a600000ad016d02b406200ba015a02be05040a8016a, 0x31805480b7015f02fa06100a8016a030605b80a9017d02be05040ad016b031805b80c3817d02d20610098014102b405400c1813a02fa05b00c2019102be04c00ba815a032405b80be8169030805e00b2815302be06380a0815a02a0061c0b4819102f005cc0b58175031c057c0c48141031005400be8151, 0x31005940a9017402be05a80a0815a02a00164000000000c20000000000000ca0000036000000c40000000000000d601a8000006300000000000005d00a60000000015a028205400c4815a030c057c0a0815a02a006200ba018d02b405a80ba019002d405d80c1815a031a05a80c6015f02dc05040a80000, 0x2fa05a40c88184026005040ad019202a205f40c2818402f005480af819202ea05040c4017d02d206100bc017302ca06480af818e031e05680a80169032205e00b9819402d605d40c7015f031005040c6815002aa05e00b30151030406480b28188031205d80c6814102b406300bc015502d606080a88175, 0xca01ac0000000000001880320063000001a8000005300ba00000000000000005400ad0189028205680a8013a0282054c0a80174031a05680b5018c026005a80b3818302dc05680b5018c02be05b80c3814102a006300a9016e02be05b40be818402a005500c1818f023a05f40c8815a032800000b70187, 0x2e6057c0b5815a028205900b4817d02a205980bc0192031e06200ad018d02c805540ca817302f006480b5815f031c05d40a081890318054c0aa8178030805440b2818e02be06340ad014102d405900b9817802aa00000c1018802ea06340af818c02b405040c3816400d20000000000000c200000000000, 0xca000002a000000c60188000000000a601a802e8000000000000000164030a05900c7017502c805680a0813a031206240c6016a02b4061c0c5815402be05b80b6817d0238061c0b7015f032205040b2018702dc060c000016902b406100b20151032205a40be813a030805680a08130032205a40be8152, 0x2be06440ca014102c805a40a8817d02cc06480c2015a028205f40ca015202e605b00af816b02b405900aa817302a605e00c1018802d806340c6016402e605540bc0192031005ac0af818e028206240c38178032406100aa815102ca06380af815a028205b80b2000000d20000000000000c20000035806c, 0x2be06380c60175028206240bc000002ce06080c68166031805d80ad018702c80644000000000d20000035800000c20000000000000ca018c000006400000188029800000ba01a80000000000005b40b2018e031c05900ba811d02b406240a0816a031205680c3819102be05dc0b70190030c05f40b7011c, 0xd80000035000002da05d00c7014102ea05900c3815a031206440c4816e000005b40be819102be04700c9814102c8060c0b3015f02fa0648000018802d200000c9817302b406100b20168032605f40a88192030805680a0818d026005540a9019202a2057c0b5815a02e805040b2019202f005540c4016b, 0x2fa057c0b30192028205900b6017d02f006200a9818d031405cc0c7815a030805900ba017d032406200c2015a02820630098015202aa05440af816b02b405a80a0816402f006200c6816b02be06380c3817502820624000000000d601a4000000000000184000006300a80194000000000a60000031005d, 0x26206140c1015f02ec05b00c6015a0314063c0c38141000004700b701780000059c0aa8182023a06140af818c02ec05b00ad01870314063c0a0816e02620470000000000000000000000000000000000000000000000032800000000000000000000000000000018502ea05040ad019102ce05b80c48186, 0x2fa057c08e818f02f005680a9811c030405040b40130031805f40c5016c02be05e00a9818f02b4060809d011c02820630000013002aa06140a9817802be05b00c5018202b4063c0c3018c0282047009d018702a605540bc018502ec057c0c1016c031405680c6018f02d005040c3811c0274059c0bc0155, 0x2b404c00c80169028204ec0bb017d023a05680b4813002da05040be800002ec04700b4815a032004c00be8141030c062c0bc0169023a04700ad017d02da04c00a0817802d005dc0af818f027405f40ad011c02da05e00a0813002a60608098815f02fa063c09d015a02f004700a98141030404c0000016c, 0x318061c0a0819102dc05e00b2818202be06300ba016a02c805b8098811c00000000000000000d20000031800000c20150029800000000194000000000ba0188000000002da06140c3818702a606140a0816702da05b80c5014102dc059c0c3015402dc05040c5016702d205b80bb0000028205a40c50167, 0xd20000000005300c2000003200000000019402e800000d801880b5014102dc05900a0816902cc05d4000018902ea05980c4819202fa05440c9011c031005900a0815f02fa05680bc0166031a06300aa818802a206340ad01840282061c0c40155031a05440c2015a02c805a809d016502f0057c0c1016c, 0x34805300a8000003080000000000002e8065000000000b4817502d006480c4817d02fa05900b3018d031004700b20141031805e00ad018f031805040c3818d02a205680c20187028206440af8182031805d00b2016a031c05b80aa818c030805680b5016402dc04c408e0000000000000000063, 0x174000000000ca05b80a08169032005980ba8169028205cc0c5019202ea06200be8189031005440c68164023805040be815a02f0054c0b2018c030e057c0bc015a031806080ba016a02d606340aa818c02b405440c20141032205b80bc015f030405b00ad0187032205040c7011c000000000000063, 0xc8000002e800000c201ac000016902da05980b9814102ec06200ba817d031205f40b20189030c06300c6815102c804700a0818702b405e00c6018202e806100b5017802b4063c0b20187028206440b5818c02aa05680a88184032205040b701660000018c00000000000014c0000069000000000320061, 0x28205480c2016e00a600000000000000000000000054000001a402e806b00000000030818e028205480a8817d02ea05900ba816d030e05f40c6017802e804c00aa816402a205040c8816a02b406240b20191028206100a9017802aa06080b50184028205b80b580000000014c0000000000001b00000069, 0x2c805540a8816a0282065408e016e02f005d40b2016a02a205480a0816e03080648000000000000000000000000000000035805d00d200000000000031c05040a9015102fa05d40be818c02f005d00c60000028206240c1016402ea05d00c8813a02d405540b20151028205a808e013a02f005540c1016a, 0x2aa06440c10189023805b80b2019102aa05a80a0816e03240470000000000000000000006c00d6000002e8000000001a4000016d02e606380a88152028204700c6017d02f006300be815102ea05d00be8000032005d00aa019102aa00000c38141030406240b5016402aa05e00c1014102d4047009d0187, 0x2a605540bc000002da05040c1011c0274059c0bc0155032005500c10141030c04700b7017802d0059c0aa818202da062c0a0816e026204700000000000000000000000000000000000000000000000c2818e030a0630098017d02fa061c0a8817402aa054c0bc014102d4054c0bc017402a2047009d0167, 0x2a205f40be811c028205e00aa819102e805440b5019102aa05e00a0818202ea01a803580000000000002a000000ba0000000000002da06140c6018c031406140a0813002ec05f40c8014102fa04c00bb011c02fa05040b6813002f005f409d011c028205e00a9813002aa00000a981780282047009d0182, 0x2aa06200a8800000000000035005d000001900000151031c05f40aa814102f0059c0aa816a02a205e00b5015502dc0620000000000d4000002a005d000000000000183028205f40aa817402a205d00aa816a032405e00c9818202dc05d4000006a00000000036000000ba0190000000002da060c0c70141, 0x31806500ca0150031805d00000150031000000ba0188036006402820000031005d00a80000035014102d405b80310000000001740350064000005f40aa816a02f005040b7016a]),
  (7, [0x3060568030806c00c80000000005900ca0000000000000000000031000000a80000000000000d40000000006b00c60174034800000000000029800000000000000000000000064000000000000000000000000360000000000000000000000001a000000000000000000000000000000000000000000000, 0x2b406300b7017d02d205e00a9015f028206080c9815a02dc05f40a8817802d604700c8815f02a004c00c4015a02fa06100ca016502ea06440b98182028206200ba013002b405540c38169032205cc0b28193030a05d00af814102a006340b5014602aa05e00b98182032605940c4018502a4057c0a08150, 0xd601a8031806c00ba0000000006900a600000ad018202b4057c0a0815002a4057c0a0815a02ce04c40c681950318063c0c6816a031805b80ad018d02d4060c0a8017d02ec05680c1816502a8057c0a0818702d205e009d0195031804740c3814102a0059c0c88151031805b80c3816902be05040a80173, 0x23805400c6815a028c05e00b58188031205d00a9015f031a05040b5018302b405a40aa819102ca05d00c98185031a057c0b5014102a006300b70178028c05540c9811d02ca06340b501520306057c0a0815002fa056800000610000000002c8000000001940000000000000000000062000000000000064, 0x2d4063c0c6015a02d2060c0c6016e027605e00ad015102dc05f40980150032205680c6013a026205040c8815002ce06540aa017d02ca06440a08173030405680c4016e02a2061c0af8173028205400c4015a02e805f40c3816902a406080af814102a0064c0c7815a02aa05a40bc0194031c06200af8141, 0x2b405a80aa8178032205cc0c1015202be05040c9815002b4060c0c8817302aa06200ba0165032606140af818c028205b80a8000000c8018402c800000000000000006500000000036000000a80188000006b0000018c000006a00ba00000000053000001a40c1015002b406340b3811d0328060c0af8187, 0x2b405400c2814102a005680af814103060568098818c02ce06540c3818c02dc063c0c3816902b405b80be818702d205e009d815a032a061c09d011d032205040a8016702fa05440b4817802d604700c4015a0260061c0b48151032205cc0af814102a005680c6818402a605e00b28175031005d008e018d, 0x2d206440a8817302be05d00a0818d02b405400b5016902aa05e00b98151032806380c68141023805680a8018c028c05e00aa8188030405480c2815f02d4064c0a0818302b40540036000000b20184000000000000000000006500000000000006b0000018803200630000000002e806a0000014c0000000, 0x28204740a80190028205680c18193031804740b38187030605500af817d028206440a8816e030e063c0b4815a02e605b80a8817d02be06100980150031005980c38131027406440a0818802a006540c3817d02d206440bc013b030405680a8016802fa06500b2817802a606200a0817402b406340980155, 0x31a05400980155032205cc0c40182031405680c7816802a006440aa818802a205d00af814102d405680c60150030805e00b2818202ea06340b50141031805680c1816e00c80164000000000c20000000000000000000032806b00a80000000006300c40000000005d00d8014c0350000000006080ad0150, 0x6100000000035800000d80194000006300000190000006200ba014c0000000000001a80a8014102b405a80a0815002be060c0ad017d0262064c0ca81670322061c0a88191031e05cc0ad016502fa057c0bc0141031005d00ca8166023a04e80c4014102a006340be816902f0057c0b5811c, 0x2fa057c0c2015a026005a40c8815102e6063c0ad018d032204c40b30188027405040ca815002a605940bc0194030406340ad016a031805540bc017302a2057c0ca0141031804700a8017802aa06200c1018d02ec05a80ad018a030605400b9818802aa05d00a8815f031805040ad016e030e054002c8000, 0x2d405900c4017302f0057c0a8819402b405040c7011c030e05cc0bc0165030405500c6018602b405040c3816e02c801a4000000000d6000000000610000000000000630000019400000640000014c02e806200d80000000000002a006140a8014102b4060c0c1816e028205f40c3811d032606440b38151, 0xa80000032805300000174000000000c400000000164031805900ad014102dc05b80c1815a02fa05440b3011d032606200af819102d205040bc01680322057c0be815a030804c00b2016902fa057c0bc0141031a06080b20155032604c40b3018d028204e80ca818c032605540c4015102e805680c7818c, 0x2d205f40c8815102cc06540c4019302fa057c0c4017302f005040b401550310057c0bc015102b404700b2018802aa064c08e818d02cc050409d013102a605cc0bc015f032806080c6011c02c8061c0b9819302aa06340ba015102b4063c0c3816402dc01ac034800000000000000000000c2018c0360000, 0x32606300b30141032a061c09d0178031a05540af815102b406500a0818e02c804700c6819302e805540b5015102b4061c0b7018f02c80644000000000d20000000000000c60000030800000000000029806400ca0174000000000000000031016a030a05900c7018702c805040b7018302c8060c0ad0141, 0x18c00000000000018402a00530000000002e8065000000000360000030e05900b7016e02c8060c0ad0169028205f40b4815a02fa05040bc011d02a206200b3018d032605f40c4015102b406100b2013002be05cc0a98178028206080c6016402aa057c0bc018d030405040b4016a026204c40aa818d, 0x30605a40b2017d027405440ca8166031a06200ad0173028205e00c9817d02e605680bc0141031806080af818d02f005680a8811c02c805ac0b38155023a064c0c6014102cc061c098818d02be05540c60182031405040b3016e027605e00ba015f030405500c38186028205900c88183000000000000069, 0x2b406340a88164026005540c6815a02f005040c9816a02be05e00ba01940304061c0b2011c0262059c0aa818c032605040ca8166032205e00af818c02aa05680ca014102c8063808e000000000000031806900000000000006c00a60184000006400ba00000000065000000000c28164032205040b20169, 0x28206080c3815502f005680c6015102c804700b5817802aa06300ad01820282064c0b3016e031804740b38155030e064c0a081910262059800000630000000000000690000014c00000540000018402e800000000000000006502dc06440c28164030605a40b4814102c805f408e813a02a206340b3017d, 0x27405680aa817802c805040a9018c02f005540c38164023805b80ba015a031205a80c1019102a405ac035000000000000029800000d201b002a0000000001740308000000001ac000018e030605a40b48188030a05040b2017d02e605f40b9814102c805e00c68195027405440c60166031205680bc0174, 0x2e605cc0a0817402fa05900bc015302aa06300a8818702d406300aa818702a204e8098817502e805040b50182030806440bc015a030405900a0816e02a404c4000006a00a600000000000000001a4000000000ba01900358061000000000c40169031c05040c6817302c805cc0be818602aa06540c60151, 0x2d405b80c2018802380000000000000d40000000006c00d60174034806400000000000018d031c05cc0c6014102e805900ba014102d405540b20178027406080ca8155030e05440c8813a02f0061c0aa819102a205b808e0053000001a800000000000000002a006900ba01ac0000000000001840b48141, 0x2e606300a8818e02fa05d00c38155028205a80b2017802d405040b7019502ce05540c88151031005e00b2019102aa06200a8811c00000000000000000d401ac02a005d0000000003480000000060c0a8817302aa05d00a0816402aa061c0c88167030e05540a88131030e05e00b2018602dc04ec0bc0175, 0x2e805f40a0815502d4054c0a0817802ca06440b50155031005b80b50178028205b80c1016500c40000000000000000174035000000c80000000017d02e805440a0817802d405540b5019102a205a80aa814102dc06200c8816702aa06200988151000000000358000000001a802e8000000001900000069, 0x31000000c805f40aa816a028205e00b28178028205b80c10000000001740310054000000000000165031005b80a08155031a0000000006200ba0000036000000c801a80ba017d02ca05040b5017802d405040aa816e02f006400a0818202ca000003100000000017402a000000d400000000165, 0x6b00c60150032800000ca018c036017800ca000002a000000c6055402e800000000150036006202aa05e00b7016e031a0554000005d])
]

private def shiftRows : List (List Nat × Nat) := [
  ([0, 6, 198, 36, 96], 0x63039f03b702d30357093f08af08c707e308670a5f095708d300240a83000200f3000a0006036302a309cf0b13001a087307b3083703c30a23096f090f0327000000160123),
  ([0, 6, 192, 102, 162], 0x630b130a8309cf0a23093f039f03b702a300020357096f03c307b3003808670123001a00040006083709ff0a770aa70363032702d3002e09570873090f07e308d300f30000),
  ([0, 6, 192, 120, 180], 0x630837000a09cf03c3093f03270a2303630ad702d3096f00240873001207e30123000c001600060b1309ff00040b0708d3039f03b702a309570357090f08c707b300f30867),
  ([0, 6, 186, 54, 66], 0x6303c30363087302a307b300140b1f00100a5f083703270ad7000e095700f309cf00180006039f03b708c702d307e30357086700240a23001c0aa70b430a83096f0123090f),
  ([0, 6, 186, 66, 78], 0x63093f08d30363087302a307b300360032083703270a5f0a77003e095700f309cf0018000603c3039f03b708c702d307e3035708670b07002a0a2300000aa7096f0123090f),
  ([0, 6, 180, 18, 120], 0x6302a3000a003e035708370957087303c3090f07e30a2300020b430ad7012303630018001602d3001a08d3001c09cf096f08c7093f07b30a5f0a770867032700f3039f03b7),
  ([0, 6, 180, 60, 78], 0x6303c3036308af08c702d307b300360b1f086703270a23002209570ad70123090f000e0010039f03b7087302a30a8307e303570837002e08d30a770032096f00f3000c09ff),
  ([0, 6, 180, 60, 72], 0x6303c3036308730b4302d307e300140b07083703270a77003e0aa7096f012309ff00080010039f03b708c702a307b3001e03570867002e0a2300000b13095700f309cf090f),
  ([0, 6, 162, 30, 150], 0x63083702a3095708d30b1309ff00240873001c093f032707b300f30a5f039f03b7001800060ad702d3096f003209cf0357090f08c7002e0b07002a07e301230a23036303c3),
  ([0, 6, 156, 36, 144], 0x6308370ad702d3096f0b43003e08730010093f0327002207e301230a5f039f03b7002e00360aa702a3095709ff000008af0357090f0b1f002a07b300f30b130a23036303c3),
  ([0, 6, 156, 36, 138], 0x630aa7001202d30957000e08af08c70010090f032707b308d301230a23039f03b7002e0032083702a309cf096f001e08730357093f0b07000807e300f30a5f0a77036303c3),
  ([0, 6, 150, 30, 138], 0x63083702a3095709ff003e087300140b1f093f032707b300f30a5f039f03b703c3001800060ad702d3096f000008af08c70357090f000e000807e301230a2303630a830867),
  ([0, 6, 114, 24, 54], 0x63003e02d30a8307b308370a23096f001000f30357036309ff08af08c7090f00180038000202a3093f000407e303c309570327001a0123039f03b7086708730ad708d30b43),
  ([0, 6, 96, 24, 36], 0x63093f02d307e30a5f08370327096f0123039f03b708c70b1f003808d30b430018000a001202a307b3000c0a23001c095700f309cf036308730357086703c30ad70016090f),
  ([0, 30, 204, 18, 90], 0x32702a3006303b7035709cf0a5f07b3093f08c703c30a770038096f0a830018000a001203630123000c02d3001c0b1f087309ff0a2307e3095708370b13090f0016039f00f3),
  ([0, 30, 204, 90, 192], 0x8c7086700630837039f0b070aa702a3095703b70357090f002403c300020873000a000607e301230b1f0b43001a0a23036309cf08d302d3096f032708af0000001607b300f3),
  ([0, 30, 204, 132, 150], 0x96f0012006309ff000e0b0703c30010032708af03630b1307b302d308c70957002e0032090f01230b1f093f001e0a230837039f0ad7000802a3087303b7035707e308d300f3),
  ([0, 30, 204, 138, 150], 0x9cf090f0063093f0a83003e0a230010039f08af002202a307b303b7035703c3002e0036096f012309ff0a5f00000b07083703270a77002a036308730b4302d307e3095700f3),
  ([0, 30, 192, 90, 186], 0x7e30b1f0063039f00100a2309cf02a303b70ad7096f035700180038000207b308c700040123086708370a83001a03630aa7095709ff02d30327090f03c30873003e00f308d3),
  ([0, 30, 186, 78, 90], 0x123090f006303c30363087302a307b300320b1f0837032700000038095700f309cf00040ad7039f08af08d3002e0b1303b708c702d307e30357086700240a23001c0aa7096f),
  ([0, 30, 174, 12, 150], 0x3b70ad7006302d30837096f03570038090f08730b07002207b30a2300f303630aa7001e02a300120957001c000c08d308af0a8303c3001a09ff08c7039f093f07e303270123),
  ([0, 30, 174, 78, 150], 0x8670a2300630363083709ff02a30036095708730327002207b30b1f00f300040a5f001e039f0a8303c30a77000203b708af0b1302d30016096f03570008090f07e30b070123),
  ([0, 30, 162, 6, 150], 0x2a30957006308370b1308d30b1f00240873001c09ff039f07b300f3093f032703b7001800060ad702d3096f003208af0357090f0b07002e08c7002a0a23036307e3012303c3),
  ([0, 30, 162, 54, 150], 0x36303c30063083702a3095709ff00240873001c093f032707b300f30a5f039f0b4300100a830a7703b709cf003808af02d3096f0004003e0357090f0b07000e07e301230a23),
  ([0, 30, 162, 66, 90], 0x90f036300630873093f02a30b1f07b30837003603270957000a00f30b4309cf039f001a08af03c308d303b7002208c7003802d30b0707e3001e03570a23096f000801230aa7),
  ([0, 30, 162, 90, 144], 0x9cf0002006303630a7708af001402a30327003608c7096f000c00f307e3090f0b13002a039f0a2303c30837001603b7093f0873095702d30a8307b30b1f0357000801230a5f),
  ([0, 30, 150, 6, 138], 0x2a309570063083708d3003e0873001409ff0a5f039f07b300f3093f032703b703c3001800060ad702d3096f000009cf0b070357090f000e00080a23036307e301230a830aa7),
  ([0, 30, 150, 12, 36], 0x90f0a5f006302d3093f07e30a77000a03570b4309570ad700f3036309cf08730b07002402a3001207b30a23000c0016000603c308d30004039f0837096f0327012303b709ff),
  ([0, 30, 150, 36, 48], 0x3b7090f0063093f0a5f02d307e3000a003e08d30357095700f309cf0ad70363087300020b130b0702a307b3001800160a23001a03c3001c08370327039f096f012309ff0b1f),
  ([0, 30, 150, 48, 54], 0x2e03b700630b0707b30a8302d300000a2303c30837035700f30aa7096f09ff0363000208d3090f093f02a300380a5f07e3001a000400060327095709cf039f01230ad70873),
  ([0, 30, 150, 78, 96], 0x8af03630063001a0ad708c702a3003603270b0707e308d300f3096f0a230867039f000a090f03c3087303b700140b43083707b302d3001209570a5f000803570123002a0a77),
  ([0, 30, 150, 96, 132], 0x39f0a23006308af000e03b70aa7000c08c7095702d303c300f307e3001603570a5f003208670a830363083700140873032702a30ad7002207b3096f08d30b070123002a090f),
  ([0, 30, 144, 90, 108], 0x320a770063087303b70837001402a30b1f0a83095707e3001e09cf012303570a23002a090f036308d3093f000e08c70327000a07b302d303c300f3096f0a5f001209ff039f),
  ([0, 30, 108, 36, 90], 0x3208c70063000c095702d30a8307b30327039f0a230123003609cf03b7090f0873002208670b0702a30837000e0010096f0a5f00f307e30b4303630a770357002e03c30b1f),
  ([0, 30, 102, 24, 90], 0x8d308670063083702d3096f03c307b300f30a230363003600320357090f0b1f09ff003e08c702a30957001800060a830a5f039f032707e301230a7703b709cf002a08730000),
  ([0, 30, 102, 36, 90], 0x8d30867006308370ad702d3096f07b300f30b130a230363001408af0357090f0b1f003e08c70aa702a309570008001003c30327039f07e30123001e09cf03b7002e08730000),
  ([0, 30, 90, 18, 66], 0x86702a300630957083707b3039f00f303270a7708af03b700020a8303c308c708d3001200240ad7000c02d30022096f0a2307e303630123001e0b1f087303570004090f0aa7),
  ([0, 30, 90, 24, 78], 0xb4308670063083702d3096f07b300f30a230363001408af00100b1f0357090f08c7000e0aa702a309570018000603c3039f032707e301230a7703b700240873001c0b0708d3)
]

private def extRows : List (List Nat × List Nat) := [
  ([3, 9, 105, 165, 195], [0x6c92f785f00bf9175030865c64b88976230aa5fa88f9e000000007d28fb300003ee871200001c56186482a1339208c41340001069227600008b6000022e646a86d300001b5a3f580000fc80c323f3c99c8feb00004ad472e00001c9c426800010a1235441f88578000216c44280001126237200000000000, 0x80c2e0c5c0cbda17372fd45e60c1396f8301c6010b6696ff30aa5d40bcc179c303e5d88bde16f730aa5c70b6497982dfe607cc0797bc2e225fc8b6097622e585facbcc16c9303e5bfcb8197502fe45c44bd1184330085aa4bcc18272e386038b6697062e065e88b9b982e30185ed0b7c17982d525cb0c0f9, 0x3ce181f2df05d88c0797bc2f785c54bb117f22e225f00bf9176230865c64bfc97f62d8260a8b7b97502fec610cb8898042ec45be0c2197032ea06010b8898552fd65e60b7f982a30085d40c2a97112e2a5d88c0f9]),
  ([3, 15, 21, 51, 111], [0x7ef2d746020b6b97982f945c18b7c97152ff25fb08d592798426484d10a11b923bd483f1054000042bc8230000209a00008700fd6000042f47e410991f3c47a47d28f491fd63bd480a8fb30c323ee80000e5c000044ec0000e4e1c484f307158e7123d23d2474d8da6000036b474a06191b7600000000000, 0x1e74b8a97ca2e4a5f04b9017c02dfe5fe4c0217ef2df25fb0c0996ba2fec5b24c04179d2e065c98b6818042d9a5bfcbe297a42f805b04c0996ce2df25e90be51]),
  ([3, 15, 69, 75, 105], [0x81f2df05ee4bd196f92f6c5b78bf617112e085f448d59247a3d2475810541fac00008230fc800003f3c83480001cb800006f60e4e000039547628f491ce200007cf06191f4a000085e90ee000038900000da6000036b4000123d1c72426800010a10c32444483f0000201c42bc00010b61d1a00000000000, 0x6c32f865f44b7c98042d9a5e60be29711303e5f44b5796c330085be4bce96de2d9c607cb8897b92d8c5f00c0216c32f305b40c0f980f2dbc5ee4b8897b62e3a602cbfb96b12f8a5b44c07980e2d925e8cb7f981c2db26010b8d96c62f305b0cc0716f92da25ee4b6f17b62e225fb0be2172c2fec5e60b631, 0x3ce981f2e065c44c0717b92f725b34b8897b62d725e90bf597182f865ed8b6816de2fd85c44be0181c2da25b24be216ff30165b64b7c97eb2fd85b78be8970330085fdcbf616f82df25f44b6f17f62e225c10bcc1]),
  ([3, 15, 75, 81, 105], [0x7c92ff65be0bd396f92f485b40b5d17ec2dfe5eb48d591e9247a482a0fd6208c00007e40fcf000039707f593cc1c9c000072a8dec000039c46e491e921b200007cf00001f4a000085e8e24000036989e60dad0000000084d0f4921423708000107e000040548578000216c40380000e9b1d1a00000000000, 0x6c330325f0cb9317c12f805b38c0417112f925ac4bd617ad2df25f00bf917072f305bfcbfd97152f5a5ac0b5897f22e485be4bce96ba2ff65bfcc0717a72d685fe8bf916b130105e60b5c97fb2d745e9cb6696ff2f485fc8b8696b42f305b04b5898002df25e9cb5d17b42f485bfcbf617082fee5e60b5a1, 0x3ce97fb2e085bfcc0017a7301c5b38b8897b42f4e5c1cb7f97a42e2a5b44bda17eb2d9c6064bd617a42d725ae8bf616cd2dfe5fe8b7c97eb2fd85ae8be197ad2e085fc8bf616f82df25eb4b6816ba2fee5bfcbcc1]),
  ([3, 15, 111, 135, 165], [0x80c2e225ad0c0216c62f445ee4b6197b630565fb08d5900004e8883f0d75215e00007cf0fa5247a43d4000115700003890715800022764e886d300001b5a0000720000020a836ec0001046000041340000fd6000041a47e400001f9e401c0000e5c00004444727123d1caa3a340000e71213400000000000, 0x7b62e325c44b5796c62f305e74b619738303e5be4be017d42dc25facbf6180e2f305b18b61181f2f785b0cbea17292df26010b6697ea30265e60c0816af2d625ef0be497362fe45bdcb9497a72e365cb0bd017982f86607cb8897162fa85fc8b6318042e6c5b0cbdc96f92e405e60b55172c2d9a5b84bea1, 0x7b92d825fd8c0497a42f6a5c70c0216c22d865ca4b7c97b62fd65e9cb5897362dee5ca4c1597ea2e365b18c0497b930525ed8b7c96ad2fd8604cbdc97162d8c5cd8b6197ec2f405be4b9017982d685e90c1497ea30385ce0b7b980e2f305c80be197112f6a5ed8c0e17ec2d865be0bcc18102df2607cb8d9, 0x1e74c0f96ad2f805bdcb9017d42df05be4b8d96c330186010bd11]),
  ([3, 27, 33, 93, 105], [0x6c930065e60b6b97ca2e065c40c0196c92f785fd88d5926480000823104d21c037e46ba8dc9000041a47eb022923644f3072e0e01247a3f207cf00001c9c3d2471200001c5637e47f58e71235408a474d93cc1f664ce47dd0e39264836986d68f49213400008509111000046a883f10541b764ce491e8000, 0x7ca2d925fd8bfb1]),
  ([3, 33, 39, 93, 105], [0x6dc2d9a5c0cbe7972c2d5e5f80bdb17ec2d9c5f008d5926480000823104d21c018648bd0fd60000372472e1099217a00007708fc800003e7872700001c4819b47158ef51d8a18647f58e710452426474d800022bc48f46d30dad26484268850866d1d283bd4888800020fc08a482a11031b7648f40000000, 0x38197b52f9e5fb0be016ce2fa25fd8b6f17112e3a5b08c0717e02f6a5fd8bcc1])
]

private def checkExtOne (r : List Nat × List Nat) : Bool :=
  checkRoot (0 :: r.1) 2 (allOdds.filter (fun y => !r.1.contains y)) r.2

private def checkExtList : List (List Nat × List Nat) → Bool
  | [] => true
  | r :: rs => checkExtOne r && checkExtList rs

private theorem extRows_ok : checkExtList extRows = true := by decide +kernel

private def shiftKeys : List (List Nat) := shiftRows.map Prod.fst
private def extKeys : List (List Nat) := extRows.map Prod.fst

private def checkZ35One (r : Nat × List Nat) : Bool :=
  let d := r.1
  let pool := z35List.filter (fun x => x != 6 * d)
  match collectLeaves 3 [0, 6 * d] pool (0, 0, r.2) [] with
  | none => false
  | some (_, acc) => acc.all (fun L => shiftKeys.contains L)

private def checkZ35 : Bool := z35Data.all checkZ35One

private theorem z35_ok : checkZ35 = true := by decide +kernel

private def checkShiftLoop (T : List Nat) : List Nat → Nat → Bool
  | [], _ => true
  | a :: rest, w =>
    let code := w % 65536
    let shifted := T.map (fun t => (t + a) % 210)
    let ok :=
      if code % 2 == 1 then
        checkColl210 (0 :: shifted) (code / 2 - 1)
      else
        match units210[code / 2]? with
        | none => false
        | some u =>
          let img := sortList (shifted.map (fun x => (u * x) % 210))
          (Nat.gcd u 210 == 1) && extKeys.contains img
    ok && checkShiftLoop T rest (w / 65536)

private def checkShiftRow (r : List Nat × Nat) : Bool :=
  (r.1.length == 5) && r.1.Nodup && r.1.all (fun t => t < 210 && t % 6 == 0) &&
  checkShiftLoop r.1 o3List r.2

private def checkShifts : Bool := shiftRows.all checkShiftRow

private theorem shifts_ok : checkShifts = true := by decide +kernel

-- Case 2 (|out|=3, 51 roots) and Case 3 (|out|>=4, 97 roots)
private def checkC2One (r : Nat × Nat × Nat × List Nat) : Bool :=
  match r with
  | (k1, k2, k3, words) => checkRoot [0, k1, k2, k3] 4 o3List words

private def checkC2List : List (Nat × Nat × Nat × List Nat) → Bool
  | [] => true
  | r :: rs => checkC2One r && checkC2List rs

private def checkC3One (r : Nat × Nat × Nat × Nat × List Nat) : Bool :=
  match r with
  | (k1, k2, k3, k4, words) =>
    checkRoot [0, k1, k2, k3, k4] 3 (allOdds.filter (fun y => y != k1 && y != k2 && y != k3 && y != k4)) words

private def checkC3List : List (Nat × Nat × Nat × Nat × List Nat) → Bool
  | [] => true
  | r :: rs => checkC3One r && checkC3List rs

private def c2Chunk_0 : List (Nat × Nat × Nat × List Nat) := [
  (5,7,25,[0x237c41607e40feb0ad6153400005920000000000000000000000000000000b2800000000000000000000000000000014e427384ed000006240b5000003180000000000000000000000000000000000000000000fa00000000000000000000000000031400000000130000000000aa8000026204bc0970000, 0x25b048888ea92a2237249388508feb1f3c449c8ff92d82444475495111b9249c47c47e410a11fd63e7889392d82444475495111b9249c47c492610581f9042847f58f9e224e475495111b9249c47c492613e2248a44a481790581f9042847f58f9e249c47c492613e2248a4f289b091bf234e4be49e59129, 0x1f3c449c8508feb1f3c449c7e410a11fd63e7889390581f9042847f58f9e224e4cd882c0fc821423fac7cf1127264200008949374273a3f208508feb234e493c9ba139d23fe4b607e410a1224e493c9ba139d23fe4b6091111d51f903e789261374273a47fc96c122223aa4a888dc8feb1f3c49149ce91ff, 0x266a47fc9d992d823723fac7cf10a126684ecc911115e27c4449c7f58f9e214247fc91111d527c445787e411271fd63e7885091d523724f8882c124522bc3bd49bb0fc8224e3fac28885290ad6153400005920000000000000000000000029c8000000011842c980000000139c00004ed093e3e788938feb, 0x25ea4c947e40feb2372493092291a726404bd48de93772768449c7f585410a2200002b580000a7400002c9000000001184000059300000000000000009ce0000276849f00003fac8508df8224e3fac9ba8fc8224e42849ba115e266a449c7f5939d266a45787e411d521424e5499a11ff23aa3f207cf10a1, 0x8c2164800005940b26000000000000000139c00004ed093e00007e40f9e224e3fac8d59128234c3e788d593ca1f903fac7cf11ab273a4cd08938fc8234c3fac99a915e205e48888ea8fc81f3c4cd08ff922223aa4f888dc8feb23564ecc91113e222bc4b608f88fc81fd63e7891111b923e249309511245, 0x21dc415c84b132525f24cd88df1375224e3f2000005410b22000029480000a9a0000000059200000000000000008c4139c00004ed093e00007e40f9e1bf03fac99a112722f63e789d9939d1f903fac7cf11ff249e47fc91111d51f9046e48ff91d52372493896c124c1fd6163c2c885110a5215ac2a68000, 0x1f3c16242c785410a2211882b580000a9a00002ca05920000000000004e7000013b424f8000272a3fac99a93b323fe44a08d30feb1f3c4ecc8ff91d51fd649388af122223723f207f58f9e23fe475492711f1205e3fac950922222bc4b6089391a61f903fac7cf11b925b045789509128224e4c947e40feb, 0x1f903e788d30fc81fd647fc8ea91b9249848888dc91f11fd63e7896c12a222bc44a099291a621dc415c97a91be26ea449c7cf00000000163c2c885110a5215ac000054d000000002c9000009ce0000276849f00003f207cf117b1fd647fc9e38fc81fd63e788ff91d523723f207f5915e237247c49260fc8, 0x9da127c00011ab1f3c46e47e40feb25b0449c97a91ab21dc4bd499293951f3c000000005890b1e150428880000a5215ac000054d00001648276849f000047fc92711b923563f20922912726403f208771096264a4e547f580000b1200002a08591000014a42b585940a9a000000004e708c413b424f8000, 0xa82139c28884ed093e3fac7cf00000000000029d05890b1e15042c8851109ce14a4276854d00003f208bd8ef41fd646988d580001eba164c00000000b1200002a085910a22000029484e70000127c29d12452356415c8bd8f9e21dc449c7e40feb0000164c00000000b1e164428885940a5215ac00004e7, 0x9da127c2c48feb264a3f207f58f9e0000000000000000a72139c23084ed093e163c9ce8f9e1f903fac95092a2278e4bd47f593c725ea4c947e40f9e00000000231000000000000273800009da127c2c88feb26683f207f58f9e25ea4c947f59058264a00007e40feb1f3c0000000000000000000000058f, 0x9ce13b424f8fc81f3c000000004ed0000000029d04e709da127c96c105921dc3fac7cf0000000000002ca04ed0000415c7f592d825444c8023080000000139c000049f000014e423104610000139c276849f00004a887f593e21f903e7800000000a7200002308000]),
  (5,7,35,[0x22d83f3c84011270a5212c425b855900000000000056e000000000000000000000000000000000000002c1058109fe168424f854100000000000016b03100608000000000000000000000000000000000000000fa0000000018a00000000000000002d8000000000000000057c000016d000004bc0970000, 0x1f9e42509068f9e240c3f588b60fcf21284cd07cf13a31fac45b07e791d52100449c99a933423aa3f588b60fcf249a3e7899a11d5254446e47eb116c212848f893092a223724f208f8924d25ec45b07e790801f3c4f208f8924d25ec48f898b90821fac3f3c84a0f9e23e2493497b123e262e49849da9082, 0x1f9e42bc7cf10e0249a48f898f9096234e4e809da917d266c4ed87eb0fcf2128401c91f131724ca4e809b0109600004cd88be908226423f587e78f9e000000002a980000ab2000000000000adc000000000000ae0000000000000b02000000004ff000013840000f9e224e42007cf1127212842007cf120d, 0x1fac3f3c857909426424dcc906917f25cc3f3c85792a1212c483490312e623aa3f588dc90941f3c4e78903103023aa46e495091f11f9e42bc7cf137325cc47548df12a123e2493498f8fcf21284d8090691d523724a8492693d4247c49947eb0fcf21283e7890311b923e2493491f131f262e42089b00fd6, 0x27a8420c91f12611fb645b07e79128237247c491f12f624c245f46fc12651fac3d207cf04b1096e00002a980000ab2118800000000adc000000000000b02000000000000ade13fc00004e100003f587cf13b5212842108410fcf21283e7899b1321215e42509b9917d1fac3f3c8578f9e241a00009cf11bf, 0x14a4000055300001564000056f0000000000004ff000013840000000093e00007e790af000044a08400fd61f9e3e7884013211fac4e8c8578f9e273c000099a8fcf22503e789b993a31fac00007e790af2100483490311d5279045b08f89128215e4cd479a13c823724a887eb0fcf225042008ea91b9, 0x1f3c3f587e793351f3c4e8c99a8fcf241a467499a91281fac3f3c8be0f9e241a48189d911d523723f3c9269206212c45b08dc91f11fac3f3c7cf11d523724b98926923e254244a07e7917c237247c4926923e24c245b097b0fd61f9e3e7891f10e0234e4bd898b917d1fb445b09cf0fd61f9e00002a08511, 0x1fac1604000054108c2144423100000ade154c0000000000013fc2b704e10000000024f8000234a4e8c8940fd6279045b097b91d522f846e4973124d22503f3c973117d247c4bd87eb0f9e0b0616400000511000014a42c10553000015642b800000adc13fc23104e10000000024f800022f846747e7917c, 0x9fe13842310000093e00007eb0f9e225047c48ce91d51fac3f3c95091f124c24a847e7919d0b42160c2c805410000144429480000000154c2ac8000000013842b70582093e00008ce933421084ec87e7920d1fac4e80932920627a847548ce8f9e22d846e484b13b51f9e4674870126125424c7c98b9128, 0x14a42b804ff00000000000049f00003f587e790961fac3e788ea91b925cc49848dc91f11f9e4a887cf11f122503f587e7934b1f3c4b98930934b25ec3f587e793a321c04a88894131726e63f587e78f9e2544438098b912827464cd47eb13c81f3c000000000000b20150400000000a5200000000000, 0xa82000028884ff09c2000024f85591f9e3e788d28fcf26e64a847eb0fcf1f3c44a099a917c27900000000056f0000160c0000590000014440000529000013842ac849f0b0448349030fcf237e3e788dc91f11fac3f3c91f1261224e4a887e792a221c045b097b13351f9e00002d08583000016402a08511, 0xae01384000059000004cd47cf0fcf25ec4c5c7eb0fcf244a3e7898b8fd61f9e42587cf00000000000000005a10000000027f854109c2160424f917c1f3c4dcc9e40f9e21c04a909ea0f9e0000000000005a10000160c2c8054109fe144429480000aa645f07e792a1233a4f202b780000b4200002c18582, 0x1f3c000000004ff000013842b8049f00003f5884090e025ec3e78000000008c213fc00004e10000127c2d093d41f3c4c5c7ed0f9e000000000000581000013fc27084610b06127c7eb12e626e63f3c9508f49266a3e789e410e025423f3c98f931722f84f207eb0fdc1f9e3e78000000008c400000000000, 0x9c215b82b80fcf1f3c0000000049f000013fc2708000093e000000004ff09c200002b8049f27644b987eb0fcf25424a887eb10841f3c0000000058209c20000000000021c042049510fcf]),
  (5,7,49,[0x1f9042847f58f9e0a52000000004c90ad6153400000000000000029d0592000000000000594000014e427384ed0b22118424f8541000000000000000000006240b5000003180000000000003140000000000000fa00000000130000000000000000000000000aa8000000000000988000000004bc0970000, 0x225014e829484c9000012ac000054d0000000000000000000164800000000a72164c27380000b12168824f800025b0449c83f93341f3c47547f591f1278e4a888508feb212a49148dc8fc8214241fc7cf1127237a4f1c7e40feb1fb43e788939262248a4cd884b10a11fd641fc84a93e226c244a40001058, 0x5940b26139c00004ed0000127c2d1105820fe44b09ca933525463f208ea912826e84cd48dc907f1f3c4e7499a10a123e244a09261395206047c485092621f3c49148ff91d51f90416492612451f3c3f6c96c11b9249c4578850907f212a44a07cf100e278e4bd4922915e264242849ba907f, 0x224e3e7896c115e214241fc893924c266847547f5924e27c43e78922905723723f207f590a120fe4c947cf11b920ae4c8084b0fc81fd64284990912723e2493882c126522bc3f209e50feb249e3e78877124c24ca4160990915e212c3f207f593951f3c14440000000095600002b580000a9a00000000000, 0x237247c48af13e200003fac8508f9e21dc46e48f8905724c4493097a8fc81fd6449c7cf11d5278e4a849f1124c1fb637e09929375214241fc9ba0594099212ac0000000000015ac000054d0a74000000000000b240000000000009da00000000000273a47fc84b0feb1f3c457896c11272544488884b12a2, 0x14a40000000000015ac29c854d000000002c984610b24139c2768000000000008508f9e1fd6449c7cf0fc826e84e547cf124f1fd642848ff9222273a00007ee1334224e41fc9ca91ff1f903fac85091d5278e415c91112d81f903fac8dc907f1f3c488882b91d522bc47c47e412622142491496c11d5, 0xa72150400005110a5211842c98000000015ac2a68000000013b423105920000127c8df909523fe3f2084b115e1fb44b607cf112a276646e489410a123aa46e482b8feb224e42548dc91f125443f207f593211f3c43b89f1124e264a3f2089390a11f3c4f88877124c22bc4c847f5939521423e782648000, 0x1fd649387cf11ab237244a08938fc81fd646988bd8f9e22bc4930951124522503f6c7f592f5264a49389511245205c4be07e412f51fd6493c8d5858f0b44000000005410a220000294800000000000273800000000000000049f00003fac7cf13c723e24d848ea8feb249c4284817124522543fac9928591, 0x234c45ec7cf10ee24c43fac9ba13951f3c493892613741fd64bd49929335248a457889413251f903fac8d311ff0000163c2c880000000000028880000a520000000059409da15342310000000046988d591ff1f3c46ac7f591a622f63e788938feb23724b608bd912823723fac8f891a6235647547e411f1, 0x23564bd489390ee1fd64c947cf1128224e4c947f591bd234e000000000000b1e168800000000a82139c28884ed0000000024f856b1fd645ec7e40feb1f3c449c9511395235616242c985a20b2200002a080000a22000029484e709da0000000054d093e3f207f591d5237249308dc92d8248a3e7896c1128, 0x13b42d10591000000000000fc8266a43b882d0f9e25424f289928f9e266a3f2082c11a724ca000000000000b1200002d104e7000013b42a085390000127c9229334272a3fac9e392a222f647fc9f1000000001624000058f0b220000273854109da1444294853900003fac82b91a61fd6469c9ce9395, 0xb123fac87711a71fd64c94000000009ce118427680000000162424f858f1fd64f8887711ff20ae000000005390000139c27680000b1e16882c8849f249c49307f591a7237e3f207f593351f3c45ec7e412a200003e7899a117b1bf24f1c97a8f9e254446988bd8feb234e37e00000000000000002310000, 0x54d000000000000000093e164c27680000000164824f800009da164829d00000b2844a482c924f1f3c4a847f5912921dc3e78273800000000000000049f000043b87cf13c722524f887e40feb237e43b800004e709da00000000000093e000087712a20b24118400004ed0a740000000049f]),
  (5,7,55,[0x1fd647fc7cf0529000016500000000099215ac2a680000000000000000000000000000000000a72139c27685910000118424f8541000000000000000000000000c4816a00000630000000002620000000000000fa04c00000000000000000000000000005540000000000000000000000000004bc0970000, 0x23aa4a888dc912723fe41fc8dc91bd1f3c449c96c0feb20fe47c49e38f9e224e48888508feb20fe49389310f9e27c44be07e410a11fd6498892613e21f3c449c8ea926224984f887e410a11fd641fc84a924f201c49309f1124520b03f208508feb20fe42548939015248a415c9b0937525f2493c7e410a1, 0x20fe42548941015225245787e410a1249e42547cf11d5249c4dd48af124f214241fc9ce91ff237249309b0924f22bc3f2085091ff25b03e780000529000000002648000095600002a68000000014e800000000b2414e42ca04e7000016242d10591093e00007e4112720b03e78893937426684754951139d, 0x23724f1c99b13e21fd64284992907f23e24cd89f113201f904dd47f590a11f3c14442ca05290992000025580000ad611882a680000000000000000000b24000000004ed0000163c24f859120ae42849ba133527664e548af11281f3c47fc8ea924e24c44bd496c11b924984bd49928f9e201c4ecc99290a1, 0x24984bd47f59128212a3d789f110ee264a415c8af0fc81fd642848ff80000a22132429484ab00000000000056b0000153429c8000000000002ca04e709da0000000049f0b1e41fc7cf10a124443e787e410a120fe449c96c0feb23aa46e49e3915e2768428483f8f9e266c4cd07e40feb23e2449c7cf13e2, 0x214246e48f892a227c44c807cf13c725444a848af0feb20fe4dd02a084c90a2212ac29480000000000029c856b0a741534000059308c2139c0000000000000002c4936122503f207f59095266a3f688dc92a120ae475495093e224c447548dc8fda214244a07cf11b923e249887f592f520fe3e789d992a1, 0x2a084610a2214a400000000000000000004e7000000000000000093e449c85092d823aa3fac8af13b325f0425487713e22498449c92784c90a8212ac28880000a5214e42310000000015ac2c9854d08c2139c00004ed0b240000000107f2546428483f8f9e26684b607f591d523aa45789e392a2, 0x1f3c42847f591d525b046e489392d823724f888508fc81fd64f888f88f9e21424b609f10feb237e49887cf10a123723f208938feb24984be07cf10a122bc493097c12451f90449c7f59395264a498887712451fb64c807e413951fd637e0850924c22bc43b881712f5272a3f208938feb1f3c42842c88000, 0xb1e16882c880000000118800005110000139c00004ed0b2815ac000049f24443e787f591d523723f207f591f11f3c4f2c927124c1fd64e749ba90ee25444dd09ca91ab249c49309228fc81fd63e788d5858f0b441644000000000001504288853a0a520000273800009da00002a6800000004a8c8509222, 0xb1200002c785a20b22139c00004ed000014440000529000046e47cf0feb23563e788770feb272a46ac92290ee1f903fac8d59395224e43b87e4117b1f3c00002c480000b1e16882c880000a74139c00004ed000014a4000049f00003fac7cf0fc8248a3e78931139d234c493c8770feb20ae45ec9928593, 0x13b42c785a20b22000024f800023563e787e411ab00004a887f591ab1f3c4a848d313ca23fe488899a8fc81fd600007cf13e20000000000005890000163c2d1000009da00002a085940a2200008f88f9e1fd649307cf12451f903fac99a11281fb63f207f58f9e25444cd48771320244446f40000000, 0xb2413b400000000000000024f800000004a887ed93e221dc00002c904e708c413b400000000b12000024f85a21fd64a887e410ee1f3c493c9e391ff24441648000000009ce0000276853a0000163c2d1049f00003fac99a0fc81fd63e788d30fc8266c3e78951117b23fe48888948000000014e400004e7, 0x48887cf000008c40000000049f0b263e7887711ff1f3c43b82768000000000000000592093e4f887cf112923fe488800004ed08c400002c90000000016509d98f9e1fd644a487704e7000013b42c900000a74000024f800021dc3e7877a124f278e4dd88770f9e25423f207f5912b23fe43b800004e7, 0x56b093e1534000054d093e14e88ff92220a9a0000000049f]),
  (5,7,65,[0x274648187cf11270a52000000000000000000000004b1096e156400000000b04000000000000b0213fc2c805a30000118424f854100000000000000003140000000000002d606200c1016d000000000b6000000fa0000000000000000000000000002be00000000000000000000000000000004bc0970000, 0xb46127c0000fd61f3c4e8c9511127254846f47ed0f9e26c047c484b1321224e4cd08b61094247c498491291d51fac3f3c98b9225276a449c81512f622d83f3c84012f71f3c449c870123e1fac45b084a1080273c3e789069007262e48947eb0fcf21284dcc9068f9e240c47c4930908125ee45b07e7920d, 0x27903f587e790af262e42007ed0f9e233a4a849d913d4263e3f3c857909425ee44a09b991a523e2498c91f0fd6244a3f3c8579080273c3e7890691b9200e48f8912908225ee42047eb0fcf241a48189731128000014a42b800000000000025880000aa600002ac800000000000000000009fe00000000590, 0x12c400004b708c4154c00005590b020000000056f0ae013842c180000b2000007e7939e21024834894139e1f9e4cd47cf137325cc4cd089412a1237c3f5884011b91f3c46f4906908123aa4a848940f9e2790481899a8fcf21004f209d911281f3c43808ea90811f9e42509ea123e263e44a080391b9, 0x274642bc9030f9e0000144400005290962000025b8000000016042a985820ab200002b784ff09c211840000583093e3cd081813a31fac4a889030f482250449c81511d51fb642bc98b900721c04bd87e790941f3c47548150fd6262e42bc893920d2372401c000116c1f9e48349030f9e0a2200002948000, 0x27f80000ae00000000000023aa44a07e793c81f3c4f207e79080234e3f687eb10af21003e7895113d424c2425098f93730ae015042588511096e14a40000000000000002b780000aa6118427f84e10000000024f85a122fc4f508ea90af1f3c46e47ed11271f3c40a87eb10af27464834803916c, 0x4ff000013842ac846200004bdc99a0fcf274042bc7eb112723aa3e7893291d5224e42509510fda1f9e4ec895110941f3c43809520fd6249a48f8990909423724a889508fcf24c2449c97b0f9e200e48f899092f6262e3f587e7920d240c00002588541096e14440000529000015bc0000461, 0x241a45f09030583000016402d1800000000000000058209c2000029480000ae00000000000023aa3e7889410af25423f3c9510f9e21003d2095090af1f3c4200841923e24c248949cf10af25443f3c893937325ec4e8c7cf0fdb26e64e8c7e79128224e483485784b1000012dc2a080000a2200002948000, 0x233a449c7eb0fcf262e48187cf00000b0600002c805a30000000027f84e10000144400005290000160424f917c1f3c47548dc8f9e23724b988be0f9e1fac3f3c926923e24c2449c931939e2544489499091281fac3f3c93090841f3c4cd49319127254448949b011a51f3c4bd891f126122503f587e7931f, 0x26684a847e7917c234a48349510fd621083f3c8be13c800000000000056e09fe118827080000b20000000000000000127c000139e1f3c3f3c95111a51fac3f3c8410f9e0adc16840000583000013fc2d184e10b0200002a080000a22000024f91a51f3c48f893091a527464a848be13341fac3f3c99a91a5, 0x15b82d0849f00004a849d904ff0000138423104610adc16840000000093e168c7e793c81fac4c847cf000009fe0000270856e0b4200002c185900b46127c0000fd62764160400004ff0adc138400005830b04168c2308570093e00009b992e61bf23e789d112e622fa3e78799923e24c2489499a9334, 0x1f3c43809330f9e21c048349a592061f3c4d2c90312651bf04380000000008c4000000000000000127c7cf12a225443e7890692a1241a3e78903120d1fb648187cf132109c20000000000000000000000056e0ae04cd8950917d1f3c483493290e01f3c48187e79206264243807cf000009c200000000000, 0x118824f85530ade154c24f85590aa600002ac849f0b04483490312061fb63e7800005590000000024f80001f3c45b09030f9e22d8156400000000000000024f856f]),
  (5,7,77,[0x1f3c14a400005820000000000000000000000025884b70ab2000000000000b0213fc2d085900b46000000000000000118424f8541000000000000000000000000000000000000000b5818803040000000000000fa00000000000000000000af8000000000000000000000000000000000000004bc0970000, 0x27904ec88151335266847549e413b2249a449c870102a23aa4a889d9124d25ec3e78893900721c040a88dc924d25ec48f87ed0f9e224e475480390e02054425091f1317205e4e787cf120d22f846e480390e01f9e4c5c930939e26e648347cf1206237a47c48be11a51fac45b07e7920d274648189520fda, 0x237247c48de9007247c4d307e7920d240c4b987ed12a41f3c000029480000ae000000000000000012c40000553000015642c0800009fe000027080000b20168c23080000000127c0000f9e247c48f87cf126122d83f3c84a10801fac45b07e79094224e42087eb116c1f9e3e78893917e1bf04cd499a0f48, 0x240c46f895210af237244a1c7090e0000045f87eb1080000044a080390e0266846e485793b227a83e788ce933421c04a847e79080247c44a09d011a5200e47548f893c821284c7c8178f9e26e64cd08ce9007237a3f5885793171fb44dcc7cf120d23aa46e48d290e0249a4c7c84a1373241a3cd09030f9e, 0x21c045b093193731f3c48348ea91b9205445f87eb13b6241a3e7890311b923e2401c9ea123e241a481889412e61f3c144400005290000000000000000962000025b85810aa616082ac856f000013840000583000016402d18000093e00009d9124d247c4c5c9a60fcf2128420097313b500003f3c8df9128, 0x2790401c870123e1fac3f3c9d190af240c44a097300000a2215c02948000000012c400004b7000000000000553000013fc2708000000000002c180000b20127c000123e24c242bc8400fdb1f9e42bc7ed0f9e20544cd08ea93a12128401c81511b9237a4ec87cf108323aa4a887eb0fcf224e3d208ce9007, 0x215e483490313a3210044a099a8fd625cc42bc89411d522d84cd4952108023723e789730fd61f9e46e484013c8237a43808b60fd623e242bc89413d41f3c40a88ea916c1f9e4f209ea1128247c3e7880391b923e23f588de90af2100498498b8f9e23aa40a887011bd1fac48f8930931f26e64e8c90691f1, 0x168424f8583224e3e788dc92a227644a8884013d424c64a8484a1127249a3f6c7e79263212848f897b0f9e24c63f3c93092f62746449c906916c1fac3f3c98b90af241a48187cf05410000144400005290962000025b8000000015bc000000009fe000023080000ae016842c10583093e16409308f9e, 0x2544449c84a139e27a849348700fd61f9e44a09068582000015042588511096e14a42b780000000118427f800009c2000000005590000000024f85a121004b987e791b9215e46e47e792a1247c401c8de916c24cc42bc00005410b0214442588529096e0000231056f0000160827f846109c215640000000, 0x44a0840134c23aa4f207e791b921003e788701128254442bc84011b91f9e44a0893923e2746401c7ed0fd6274646f898b90af0ae000002588541096e1444000052908c2000027f800009c2000000005530000156424f8000215e3e7889410801f3c4b9885791b91f3c3f588f89128215e42007ed13b2, 0x240c12c42b784b7000000002a080000a22000027f84e1000000000000000000000002a98000215e449c8df93b2225047547cf13a01fac47c484192a2215e40a893193b51f9e46fc97b1007273c45fc7eb11bd241a3e7800004b1000012dc2a084610a22118829480000b0413840000000000015c02a98000, 0x1fb84bd898b917c000016402d18000000013fc00004e10000150428880000a520000000049f000042bc7cf11d5215e42009e411b91f3c4f508dc8000215e3e78840112724ca4a9095112a1249a3f3c89412a1249a4dcc91f0f9e1fac43809b9923e274649849a68f9e25423f587e793a324c237e08de90af, 0x22f83e789cf0f4824c646949b990e0249a48f8952923e1fac3f3c99a120d269a160c00005900b4613fc23104e1000000002c100000a2200002948000000047548ce91b922f83e789a61373210449347e790e0249a48f87cf0fd61bf048f893093351f3c4e8c7e792a121c04cd0906919d247c44a07eb0fcf, 0x1f3c3f3c95112a122f843807eb0fcf276c48349030f9e000013fc00004e108c416402d180000b0400000000000093e00009d1919d26984694842124d247c46747cf0fcf266a438000011a51fac3f3c906917f27403e780000583000013fc2d184e10000160400000000a8200002888000093e46e47cf12e6, 0x21083e789a6119d276a3e787e7920d279045fc7cf000009c200002d080000b0600002c805a30000127c00010e01f3c498c8df9335247c467487012a224c245f08ce80001f3c3f3c950917c241a43807cf04ff000013840000583000016402d180000000000024f800025cc3ccc87012631f3c45f0870123e, 0x1bf03e780000559000000000000000093e00007cf116c27a83f6c7cf05590000118800000000000160824f856f24ca3e788bf920d21c04a889e40f9e21c04f2000013d41bf03e7800004610000000000005a10000160c000049f27644f502708000000011882d080000b0616082c805a30ae048f88701261, 0x160424f80000000000024f85530ade00002a9849f0ab200002a9856f0ab2127c2c112061f3c154c0000559000015bc24f8000279048349d90f9e240c48349030f9e22fe48187ed934c])
]

private def c2Chunk_1 : List (Nat × Nat × Nat × List Nat) := [
  (5,7,85,[0x24444be07ed11270a5200000000000000000000000000099215ac2a6853a0000139c2768591000000002c900000000118424f854100000000000000000000000000013000000000000018902d400000c6000000fa0000000000002aa00000000000000000000000131000006280000000000004bc0970000, 0x127c000124c27c44f8892291271fd641fc00013362254499c7e410a1234e403899091d51f90415c92611ab201c4a888dc92a31f3c491480a91ab237246f49d992451f3c449c8ea917b201c44a884a936126e84e747cf11b9237a40548d58feb273a47fc96c12221f3c46f48f8917b202a42848ff92d8, 0x9da00002c785a20b220000000049f0000493892610a123fe469c80710582668469c80a900e22bc4f307cf12fa266a44a884a924c248a45ec80a91b920fe4bd47cf1374237247c48bd924c23fe4b608d39057000014a429d05940000000000004c9000012ac29c854d0b2600002c485a20b2200002308592, 0x2c785a20000127c000112727c44c948d391ff1f903fac850905721dc4be07e411b9224e4054807132121423f689f111ab264240387f591a724984c948bd91ab202a3f209f11245224e3e788dc91f122f643b87f5939524444b608938511000014a400000000000132423104ab000015ac00004e7, 0x2668475483f92a1225040388af11b9214241fc9e38f9e202a40388f88feb214241fc8938f9e235640548af0fc81fd6428497a93251f3c46e48d5900e21dc3f207f5932523fe48887cf11f122f640549f110ee1f9047fc91112d8224e3e7800005110000000000004c9000012ac00005930a74139c0000000, 0x13b40000000000000002c4853a0b444c9499b0feb2668449c87712f823724ecc99a0feb26ea4f1c8de900e21dc4a8484a92622498150429d05110a52132400004ab0b26000000004e7000013b42a680000b1200002c7849f000049149ca932523fe4b60850922222503e787f590a1266a449c7cf115e, 0x25b03e7883f93ca1f3c42848ea91b91f3c469c8dc91f125443e788ea90a120fe4a8492793e21fd647c49511127205e3e7892711f11fd6469c850907f24984e7492292a21f903fac92710a1248a449c9900f9e202a49389260fc81fd6469c8ff90a1224e4b6000005410b28000000004ab08c400000000000, 0x93e14e8850912724ca428482b8feb23aa425495090ee1fd641fc84a924e1f9043b889393e21f3c49308dc8fc82142449c9260f9e248a40548af10ee1fd64bd485093252444425880a8fc821dc47fc99290a1224e415c00000000a82132425580000000000000004e709da0000000056b0a9a0000000049f, 0x1f3c428483f93c723aa46e47cf112a1fd643b8950939d272a3f207f590ee224e49307cf05920992118400000000a22139c29484ed0a7400000000000000000002a69095276646e47cf112926424f289f1109524983f208d38feb23fe00002c984c909561444231052909ce0000276800000000000000056b, 0x26e84e7487711291f3c4c84877124c21423fac99b133523fe4a8c8938feb266843b891110a10b22000000004e709da000000005410000144429480000000127c97c909523aa3e7884a91b9214244a47cf0fc8224e43b892612450992164825580000a82139c28884ed0a5200000000000000016500001375, 0x234c45ec7cf000009da00002d10000000014e82c90461000016506fc8f5e22f63e78927000024c443b87cf133624984cd487712a11fd644a47ed91ff244445ec273800009da164400000000b2400000000000093e000077a0f9e26ec49308d5858f0b44139c27685920000000029d00000a821444000049f, 0xb2611882b5849f27c44258000056b0b260000000056b000015342c9849f0b1200002a684620000162424f858f24443e789e3800027c415340000000000000002c7849f0b22000023080000b12163c2d10591093e164c8ff917b09da00002c4858f0b22118400000000b24127c92612a225443f6c8d59096, 0x49f]),
  (5,7,95,[0x240c4cd899091270a5200000000582000015c000000000000000025884b709fe16402d180000000000000000000000118424f854100000000000000002d800000000000000000000000000000005ac0c4018200fa0000000015f000000000000000031400000b68000000000000000000000004bc0970000, 0x262e49849068f9e240c45b07e7909421004cd499a0fd622d83f3c84a133423aa449c8150fd622d83f3c8ea90801f3c449c80390e020543f588b60fcf276449347cf12a22372469480390e0205448f898b9261274646f48f8922522f846948039261241a4e8c9520f9e23e2489484b12f722f8469490693a3, 0x240c3e7895211d5254245f08d2919d21c0425098f920d1bf04b988940f9e205e46e4912800025ee45f08038fcf241a481897312a41fb44c848940f9e000014a40000000000000000000000000012c400004ff000000002c805a30000000000004610000127c0000f9e224e4bd87cf1317247c4c5c7cf120d, 0x21004cd48ea9128200e3f587e790af212846e47ed0f9e233a438099a0fcf215e4a8497b9128276445f080390e01fac46e484a1265276449347cf133523aa401c95090e01f9e4f20926923e263e3e7899a117c233a401c91292f727644f5098f931722504b989a691b923e246748038fd6210048f898b920d, 0x23aa46e48d2919d244a40a897b12061f3c46e48f8922522f84694803920d25cc44a07cf0511000014a400005700000000023104b1000012dc2c104e10b0600002c805a300000000000000000004f207cf13b227a84c7c931923e1f3c483491f120d240c4b988940fcf2100000099091bf266a43807e79094, 0x21284c5c9b0117c27903f3c9731127000014442c105290000160400004b10ade12dc27f84e1000011842c180000b20168c0000000093e449c93191281f3c4e7893191271f3c4bd891f1261241a44a0903102a26423f3c99a90af23aa4674803926720543f588f8912822f846740001007254440c09cf0f9e, 0xadc150400005110000000027f800009c200000000000000015642d08000093e000084a112826424d2c951100720544e7891f12a2200e49349308f9e0adc15040000511000014a425884b709fe00002708461000015642d080000b06000024f85a324c2483484a1080266a45b08150fcf279046e484b102a, 0xaa600002ac849f0b04481898b9335212845f897310af26424d808700fdc23aa48947cf0fcf21c046e495112a11f3c40a88dc90e021284f509b993a3200e40a87e7939e215e4e8c91f0f9e22d8401c7eb1263274642bc93092061f3c4a887ed90071f9e4cd89069206224e4cd48418000, 0x266c4984906856f0ae000002b704b108c213fc27080000000160800000000000154c24f855921283ccc894117d1f3c47549e413b22542438084012a1273c3e787eb0df8274642bc91f1261200e45fc91f1261241a42bc99a139e1f9e00008700fdc22503d248420000000015b82a08000096212dc00004e1, 0x240c3e782b800000962000025b84ff09c20000294800000000000000049f000042bc84111d527643e78990908024ca4e78870109427a83e7895092a125ee48f893090e0237a16080000461096215b825b85110a520000000000000000000000049f0aa642508bf11272764420c8dc908022fa4dcc815124d, 0x21c042507cf11b9273c42bc7cf0fcf25444a84926923e2054493489392f721c042508038fcf25ee483490312f61f3c00002588000096e13fc00005410a22000029480000000000000012e6279043808400f9e23aa42509ea137323724e7885793a31f3c40a8894112721c000009069007212c48f8930920d, 0x25ee45f07cf00000b0600002c805a30000000000004610000127c8be11a5266a48f87cf120d1fb64bdc8be04e1000016402d18462000000002c10000000015b82b8139e215e3d209d18f9e25444a848701261225048f89069206215e12c400004b709fe0000270856e0000144400005290000000097313b2, 0x93e00009cf0f9e000015bc00005530000127c000055308c415642d0856f093e48188b60553000015642d080000b06164000012611f3c48189e41096000015642d080000b0600002d1849f000045f08ce85590b4200002c184610b200000000049f0ade46947cf1334234a3e78930934b22f846749a593b5, 0x118824f80000b02000024f800026e64e8c9510f9e1fb800000000000]),
  (5,7,115,[0x26c244a489385920000000029d0000000016500000000000014e427384ed0000000000000000000000000000000000118424f8541000000000000000000000000000131000000000000000000000000c50155031205a8000018c000000000000000000000000000000000000000000000026004bc0970000, 0x23e2449c7e410a11fd646ac80711b9237a47c48df0f9e224e4cd499a0fc81fd640548d5900e212c46fc9ce91ff1f3c4cd08ea92a221423fac80a91ab201c42588ff92d824444f8895111b9237a469c7e410a11fd640548d5922224984f888948f9e237246f48f89265234e3f208508feb202a49309f11245, 0x99215340000462000000002ca04610a74000024f80001f3c449c9ba139d1f3c4e748ff92d8249847fc96c12221f3c491496c1222249849147cf1127244449309f113ca22523e78893924c27c449149b0937722523e788938feb202a46ac99a933423aa4a888dc91bd21423fac80a900e23aa4a888dc91bd, 0x23aa45788bd90ee212c4a8489413b422bc46e48071096266c3e789ba9334202a47c4877137423fe4b6099a924f21424054807139d249c3e7897a933423aa45ec850907f272a4b6097a8f9e264a493c9518fc822f640548ff924c248a4c947cf105a0a52164800000000000000000005390000164c2738000, 0x224e45787e4124f214240388f88fda273a493c8d3915e1f903fac850939d23fe449c8dc91f120b0469c8d30fc821dc4b609929127000014a42c900000a721650000059308c4139c00004ed000016442a680000000118400000000000127c0001374272a4e748ff924523fe4b608940f9e214241fc99a9334, 0x214246e47cf117b2356405480713cb23fe45788bd91ab202a47fc9110f9e0a2214e429485920000164c000000009ce000027684c9095615ac2c8854d000016500000000093e0000893939d273a449c7cf0fda249c48887cf11ff24444b609229325201c43b884b13b4266a4cd07f593b4201c43b892791d5, 0x224e4dd07e4101523724dd09ca8f9e249e3fac80a939d225047fc911115e25443f2087711ff24984b6099011f1234c45ec8ff90ee25b04bd48938f9e0000144400005290b24000000004e7000013b426480000000163c2b585910a9a0000000049f0000449c7cf11ff24443e787f590a120fe43b87e40feb, 0x244443b897a8f9e0000150400005110000139c2c904ed09920000255800000001624000058f0ad6164424f9245264040387ed11b923723f2080711ff0a82164c28880000a521648273846209da132400004ab08c200002c7856b0b221534000000023fe493099293352668428484a90ee1f3c3fac85091d5, 0xb28127c2c49096249e47548770f9e20fe46e49ba1395237241fc9ce8f9e00003fac80a912c225048889260fda1fd647fc850924c20fe416400000000b28139c23084ed099214a425580000000000000000000000162424f858f23aa3e788dc92a11f3c403887713e223fe40549f110ee24443e789ca90a1, 0xa82000028880000a521648000049f00004c9487710a120fe3e788dc91f121dc4f887f592a3224e42849260fc81fd647fc91112451f3c0000273800009da13242a084ab0a220000294859200000000000049f00004e7495190a120fe47fc29d046109ce000027684c90a2212ac2948592000000000000539, 0x95600000000539000015040000511000016488dc90ee23e24f887cf112b21424a847cf1127254641fc8771222201c4a84850922221dc3e782ca04ed099200002558000000015040000511000014a40000000237243b88f893e21f3c403895091ff24443fac89390a1248a4258273800009da132400004ab, 0x8c200000000593000014e824f80001f3c42848af0f9e214249388af0f9e21424888926115e1f3c428492612f8248a45787cf10a125f049147ed91a722bc3e78850854d00000000000000000000000000000008c2164c24f907f1f3c428483f8f9e254247fc911133423fe488899a10951f3c13b42648000, 0x14e424f8000272a416000000000b12000024f856b00001624000058f0ad6127c2a6858908c4163c2b585910a9a127c29d11ab24444914950917b0000163c2b585910a9a0000000049f000044ac8ff917b1f3c48882c7856b0b2215342c980000000000024f800022bc3e788d39222235615ac2c8854d, 0x49f00004a8c9f100000000127c0000462]),
  (5,7,119,[0x247c45f47ed0f9e0a5200002b70000000000002b800000b0213fc2d084b70ab2000000000000000000000000000000118424f854100000000000000000000000000000000000000000000003140000000015f00fa05ac0c4018200000000000000002da0000000000000000000000016c000004bc0970000, 0x241a4e8c9030f9e224e4e8c903124d25ec3e7898b9206249a4bd891f13171f3c449c7e79094234a401c870102a254446e499a8fd622d83f3c8dc91a5200e43809d1933423aa3f588b60fcf23e246948039206247c475495111b91fac45b07e79094234a49347cf1261237246f48f891a721043f588b60fcf, 0x3f3c803920627a84c5c7cf11d523724a848de8fd61e664674973123e269844a09b011b923e246f49a712a524ca3f3c91f1317274045f48940f9e00000000000056e000000002c0800009fe000027085530000118800000000ae0000023080000000127c0000f9e224e4e787cf120d26e648347cf1206, 0x582093e0000894108322fa4dcc7cf1373241a4ec87cf1084276448189ea131f240c4f5091f1317269a44a07e7919d200e438099a109623723f587e790af200e43808df11f11f3c469c99a0fd61f9e46748038f4922fa4ec899a8f3323aa46e4857919d21c04834903123e1fb83d208dc91f1, 0x9c2000000000000b2000002ac857000000000000049f00004dcc90692651f3c481890693d425cc3e78857902a21c04cd484b0fcf200e4cd081511d51f3c45b07e7919d215e42009b993a323aa4a888b60fd61f9e4c849ea11280a2214a400005810adc15c000004ff0000138400005900aa615640000461, 0x1f3c3f587e791d51bf040a89db112827463e788b60fd623723f3c8579336276448349030f9e23aa46e47eb11f122fe40a8906917d249a4b9893091b923e245b00000fcf215e481892692e624c24c5c7cf11f1234e4a949d08fd6274643809731261262e44a08938f9e000000002948000000015b80000000, 0x23aa4bdc9b98fd61f9e46e48039080224e48342a085110b0414a42b8000009fe138400000000962160c0000553000015640000000093e00009d1920d224e3e78903120622504b987a492e624c24c7c98b934b215e40a899a90e0212c46e49a59094205448948ea917d266c3f3c91290af21284380950939e, 0xab248948dc909423e23e78857917d22fc4ec880392a1276445f87cf0fcf215e4834903124d247c45f0799908021c04b988941335000015bc28880000a5213fc0000000000012c400000000b0616402a980000ab2127c2c1120d240c48188df8f9e247c49848939317200e40a884010e023724cd0857902a, 0x21c04e8c7e78f3322fa49847cf0000000013fc2a084e10a22118800004b70adc000000000000b02127c000108023724e8c9ea10af000016082a084ff0a22138429484b10adc12dc00000000b42160c000049f0aa64a84803856f0a82000028884ff0a5213842b704b108c212dc2d08000000016402a9849f, 0x21c04b98000057009c2000000004b1000000002948000000011880000000225046e48ea90942542401c8be9082241a3f3c8039206249a49849510fcf247c42bc87012f6000013fc00004e10a82000025884b7000000002b705810000127c00012e6262e42bc87011b9205447c489390821fac42108039206, 0x1f3c138400004b1000012dc2c080000a82000028880000ae040a8903117d2128425827f84e1000000002588462096e144400005290b02000024f90af210047548dc92f7237247c49ea0f9e205444a087012a51f3c401c8151080241a48187cf13a325ee483484010e0247c49847eb0fcf225048f88579080, 0x16402a980000ab20000000120d249a45b091f0f9e0b0616402a980000ab20000000049f000045b08be120d240c467491f1261274245b0000055308c4156400000000ade000024f800021283e78857908021c015c02588581096e1188000000000001504000051121284a8490690af247c481899a9261, 0x24f80000000000024f85a1000016042d0849f0b0600002d080000b06127c2c805a10b0600002c805530000127c9030f9e22d849848ce926122d845f07cf0000]),
  (5,7,125,[0x24c237e07ed11270a52000000000000adc000000000000b0213fc2d08590096212dc2ac8000000000002b800000b04118424f8541000000000000000000000000b68000000006280000000000000000af800000fa00000b58188030400000000000000000000000000000005b00000000000004bc0970000, 0x1f3c00002948000000000002b70570000013fc00004e10000168c2a980000ab2000000000000000000024f800027903e789d9123e24c242508ea90e020543f3c8be100721c048188b611b923e2401c7cf112725443f3c840117c249a4bd87cf11bd1fac3f3c84a123e262e49847cf11f1210445b07e79317, 0x22fa4cd47e79094234a401c99a11d523723f687eb0fcf215e46948ce91b923e245f47cf1335269c3f587e790af234a401c9cf120622504cd08ea934d25423f3c84a119d26e64b98926931f23aa46e495091bd1fac3f3c84a10e0249a48f88940f9e237247c48d39082266c3f587e79007247c4c5c7ed134b, 0x2054483479a0fd61f9e42007a493c8274446e48f88fdb1f9e42bc9ea13172250144400005290b040000000056e09fe11882708000096212dc0000553000015642b800000000127c0001128273c4e788940f9e26e6483489412e6241a4818973124d1f3c4818931924d247c4c7c7cf100721c04d308bf134b, 0x224e467480393a023aa4a84894137322d84ed47e7919d20544380903109623724a847eb0fcf200e40a89ea12e61f3c16042888000000015bc2b804ff0adc13840000000000000002d184610aa600000000000093e00008940f9e240c4b9889412e622fa4bd87cf10af21004cd48ea91b922d84bdc8be1007, 0x215e42008701334200e4bdc8de8fcf23aa47c49e4120d1fac3f3c8579128240c3e788f892a11f9e43809731261263e150400005110a52000027f800009c215b80000000096e160c2c805a30000154c2ac800000004834932920625cc3e78870131f262e44a0815000022fa4cd47cf10af266840a887011f1, 0x237247c495110af205447c495111271f3c46e48f8902a26e6438090692061f9e4a88857902a279048189318f9e1fac3f3c9d190af2054438089412611f3c4e787eb13c8241a42bc8be90e0224e4c5c7cf00000a82000000004ff0000138423100000adc00000000000000016402d180000000127c89412e6, 0x200e46e489392a21f3c46e480393a3225048349030fd62746401c857912821c04b988d28fcf24cc0000926923e1bf04c7c8be13c8241a401c8401128266a3e780000000000000002b804e1000014a4230800009620000000000008c4160c00005900000498497b1128262e3e788701128212c3e78815117d, 0x23e24f2089413b7200e40a8903133527a845f485790e025cc13fc00004e1000000002a084b10a2212dc29480000adc0000000049f0b424e7800013d422fa449c9069007247c4c5c000000009fe1384230851108c414a42588000096e000000005a10b02160c24f90e0263e44a07ee0f9e215e47548f8939e, 0x240c498c7cf102a24c642509308f9e2250493485793a0234e4b982708000000000002588000096e15040000511000000002b7057025ec3e788dc93a32790401c89392a2240c4ec881512a126964cd07e7920d200e48f800012e6000013842b80000000012c42a084b70a22000029480000000127c00011b9, 0x22d848347cf116c212848187cf116c215e425099a0f9e22d8000091f103024c242bc84a0559000012c425b80000000000000000000000150424f90af1f3c4bdc90690e02054493491f1080200e48f893090af1f3c00002b800000962160425b80000000150400005110000127c8400f9e22fe483490312a2, 0x154c0000559093e1608906919d240c45f07cf123e24c245b09cf00000b20168c2a980000ab20000000049f00003e7884010af1f3c483497b90af1f3c48189069335215e3e789509335240c4a888578f9e210049347ed923e237e49846fc13a10962000025b8462000000000000000000000000000f9e, 0x49f27644a849510f9e1fb800000000000000000002c085a1093e000000005a10000160424f85a30b4200002c185900b46127c2a9856f0b0611882d180000aa6127c2ac8df8234a160c0000590]),
  (5,7,133,[0x202a3f687cf11270a5200000000000000014e82c9053909da16440000000099215ac2a680000000000000005940000118424f854100000000000000000000628000000000000000000000002aa0000000000000fa0000000018902d400000c60131000000000980000000000000000000000004bc0970000, 0xb4416442648000095611882a6800000000000230853a093e000096c112724443e7889392f8278e3e788939262248a4dd49b0909623564d8489492a300003e788ea8feb23e2425493291ab273a4a888508feb20fe425480a900e248a46e47e410a11fd641fc8bd91ab1f3c449c8de90581f9042847f591ff, 0xa520000000059309ce0000000058f0b44000025580000ad600002a680000b28000024f8000272a4ecc8ff8f9e2256403897a9245264a4cd085091f120fe40547ee11f1214241689ba124523aa3f207ed90a122f63e7881791b920ae45787e411ff212c44a07cf00000a52000000000000a72164c2738589, 0x2b580000a9a0000000000023fe3e7891111281f3c43b89f11320224e40389900fda249e3e7899291ab266844a48dc91f11fd641fc8ea9015225246f4893915e2372428483f91ab273a4b6089411d51f903fac8de9374202a4f1c9271245237245787e40feb272a47fc877124c264a3e782888000, 0x27c449307ed92f5264a4cd480a900e264a43b8951912823aa4c9499a9015201c47548dc926625f23f207f591b923e246ac80a937421dc48888af11f11f903fac850939523564038877124523e245789bc0fc81fd642848ff901527c444a07cf00000a220000294853a000016502768000000013242558000, 0x9ce144427680000000118425580000000163c2d100000000165024f856b26403e7899a11282546405489492a2273a45ec8509395201c449c2a085930a22000029484e709da00002c904c9000016882c88000000000002b585940a9a127c8ff922224444b607cf12d822504f887cf10ee24c449309228f9e, 0xb2400002c485390b44127c000112820b03f209e39015254447fc85092f800000000273854109da144429484610992164800005890000163c2c88539093e000099a12f5224e43b87cf1015212a4e748939129202a4e5489411a71fd6415c8509015249843b88d30feb237a44a48941245264a00000000541, 0x132400000000000164823100000b2843b87cf11d521dc4dd0893926520b04a889509015201c4f88927105723fe4054850924c1f3c139c00004ed000016502a08511000012ac0000000000000002c4849f0b4440388f88feb1fb6449c7e41129212a3e7800004e7000013b42a0846108c414a4000053a, 0x9da000000005940000000026480000a52000000000000b24127c8d3939d23723bd09bb90a1278e4a888ff901520fe42549110f9e2766449c8ff8fdb249c49309e390a1224e4c849310f9e25b04a887ed90a1212a493096c0f9e25f244a47ae9015224e4b608d3924f1bf03e7800004ed000000000000000, 0x26484620000000000005290000000083f9095201c4a8499a101520ae49307cf1128202a469c8de915e000000002ca00000a72132425580000a220000000049f0b264c94877107f278e469c80712a227c44c8489410a123fe4be487713e22250403893112451f3c47fc80a912824984b609bc10ee, 0x95600002a680000000164c00012a32668415c83f8f9e201c498885092450b28132400004ab08c4000000000000a74000084a915e24c449307cf053a0a9a000026480000956000000005410b26127c8f893c7234e00009b092a3214247fc9bb1015201c428484a9262224e4a8899a907f249849942a68539, 0x118824f80000b24000024f8589000000002c4849f0b1e1624000058f0b44164424f924e249849148d3117b0000163c2d1059100000000000124e214216442308593000000002b5854d000045787cf105721423e78950915e21423e782648000])
]

private def c2Chunk_2 : List (Nat × Nat × Nat × List Nat) := [
  (5,7,145,[0x224e14a4000000000000000000053909ce13b42c88000000000000000000000013242b5854d0000000000005940000118424f8541000000000000000000000000000000000000000aa800000000000000000000fa00000000000000006240b50000031800000000000000000000000000000004bc0970000, 0x23aa4a888dc8f9e224e3fac84a91b9237a46988bd9015201c4b6091110a1237242548f88000234c45ec8d5900e2254449c7e40feb23e242549ba139d23fe40548d5900e1f3c49308dc90a11fd641fc9ce91ff25b045ec80a91ab24983e7892291bd1f9042847f591ff25b048888d3117b202a4f889228f9e, 0xa52000029c80000b26139c00005890b44164400000000a7400002648000095600002a6800008c20000000049f0000488889392f81f3c449c89513c7249c4988807124e24c4493089391ab24c449309f10f9e224e45ec8d5900e22544cd499a0f9e249840548d5900e26684754951112727c445ec80a91ab, 0x202a4038877126225ea3e788d31262202a40388df93352250493892612f5264a43b899a11d52542428483f933423aa46e48de91be273a4e548af11d5214241fc8de8fdb22f637e080713c723aa45787e410a120fe4e748ff912b202a49387cf11b923e246f47e410a123fe4b608d3117b24984c947cf0000, 0x1f3c3fac9e511b922f646ac9ce8fdb1f903fac8f891bd22f646ac6fc0f9e237247c47f5939523fe48887ae924c248a144400005290b260000273800009da11882c785a20b22000000004c9000012ac000056b000015342ca0000093e00009ce91ff23fe4b607cf12d81fb44be07cf100e1bf04ecc7ed1262, 0x272a43b88938f9e1fd642849ca91ff201c43b89f1124c1f903fac8509222202a4f8887712451f3c000028880000a52139c00004ed00000000000058f0b44164426480000956118400000000ad600002a6849f0a74488889390ee2766449c80710ee27c43e7880a900e26404c947cf124e202a000099a9128, 0x202a43b87cf11b922f646ac9ce8fdb25b044a87f59395214247fc80a93e221dc49302a080000a22139c29484ed0000000000005890000163c2d10461095600002310000000000002b5849f0a9a449c7cf10ee22504bd499293761fb446e48bd91ab202a4a8489511d5237246ac9ba11281f3c46e48f8917b, 0x23724d888ea9015000040389ba1266237241fc9ba139d272a405491113c727943fac9e591ff2142488880a924e224e00002a084e70a2213b429480000b280000000058908c2132425580000000000000000000000127c2b593e21f3c449c9260f9e2668403897c90ee2356475480a900e26c245ec8dc91f1, 0x202a44a08ff80001f3c46e49ca909525424038911112721dc3e787e413ca23fe45ec84a92d8202a493892612450000139c2a084ed0a22000029480000000000000004c9000016882c880000000000029c849f000046fc7cf124e24c44160877124c1f3c4cd492610ee266a3e7897a9015264a00008ea9128, 0x202a4a8487711f12142403889393e21fd645ec8de93e2224e43b8273800009da150400005110b2814a4000000009920000255858f0b44164429c8000093e000077a8f5e249c3e7899a100e25ea00008771015264a449c8ea8f9e26404be48ea9127273a4a88992901526ec403895090ee20b042848f8939d, 0x21dc4f1c8171128249849147cf04ed0000118400000000a8200002888529000012ac29c80000b1200002c785a2093e4bd47cf101524cc4a848d5909527944b608bd93ca212a449c7cf000009da000029d054108c2144423100000992000025580000a72163c2d105910000165080712f5202a4c947cf1325, 0x264a4ddc7cf115e2142405480712a124444f889e391ff202a4f888070fdb1f3c4a849110f5d2142405483f93ca1f3c48889f10ef4237c428480a92451bf0457800000000a7400002ca000008c4150426480000000000000000000000127c2c991b9205e4054950922225444f1c7ed8f9e214240549f1124e, 0x2766449c951100e212a499499a8f9e278e47fc8509376201c4be499a124e25b046f8951112721423f6c99a924e24c43e7892291ff244444a089390a12668498896c12451f3c4f282a68000000000000000539000000000000529000000000000000093e00009ba0f9e23aa4e548af139523723e788af11b9, 0x202a41fc8ff9222278e40389f112a12668449c850900e212a3e7892712222250449c80a92d8248a4164000054d0a72165000000000000132425580000a520000000049f00004dd07cf139d264000008ea91b91f3c4164807102e00004ecc9e390a1201c4f1c89591ff1f3c449c9d9909523fe4a888181265, 0x127c00011ff254240388af0f9e266a428484a92d8000015ac2ca054d0000132400004ab0000164c2888000093e45787cf1325278e4578850907f23fe3e7882d0df825444cd47ed91ff202a428499a115e249815ac29d054d0000000023104c90000000028880000a52000000011d525ea46e48af0f9e, 0xb28132400004ab0b2615ac000054d000000008508f9e22bc41fc7cf100e214241fc7cf101522bc428483f8f9e254449389261245272a4b6000000000992000025580000a9a0000000049f00004c948df90a120fe3e788ff922226684a8480a900e214241fc931053a0b2800002648462095600000000000, 0x118824f85890000162424f858f0b1200002c7849f0b2200002c785a20b22127c000117b2356163c2d105910000000024f80001f3c42849ce8f9e2142493097c12451f3c16440000462000000000000000093e42847cf12a124c4428426480000956118823080000ad60000000122220fe40389509262]),
  (5,7,161,[0x22f8469498b8529000000002c084ff0b4216402d1800000000000000056e000000000000000000012c425b8559000015c024f854100000000000016d00000000000000002be0000000000000000000000000000fa05b0000000000000000000000002d606200c10000000000000000000000004bc0970000, 0x8bf112720543e7889390e0249a3e7891f100725ec48f87cf1261249a438081513352668475497b100721c040a88ea92a2224e48f88d2900721c040a88dc8f9e224e4c5c99a11d5200e4380815139e1f3c483484a1373241a4e8c90312a424cc45f08d290071f9e48349d1920622fa42049a59225, 0x21c047548dc91bd24c64f508d291d521c04a847cf1373247c4c5c8ea91a5233a4e78906917e240c3f3c8ea917d21024834903119d200e4d2c7ed0fd61f9e4dcc9329206269a45f08d2919d21c03e782c08529000013fc00004e1000016402d1800000000000000056e0000000023104b10000154c2308559, 0x241a46e49cf1081241a46948039265000047c48de920d240c3ccc8ce92a420543e78288856f09fe000027080000b0600002c805a30000000000000000adc00002588000096e00002a98570093e43809a5919d1bf04ec88d2900724c648f800011a527a84c5c7cf13c824c6401c99a136022504ec8926919d, 0x215e4e8c9d01206200e40a87cf0fcf274642bc906934b1fb4401c8700f9e09fe000027080000a5200002d080000b0600002c805a308c200002588462096e00000000000093e00009e40f9e205444a07cf1263247c498499a119d262e43808ea9127234a401c81513a023724e7899a11d5237247c481513a3, 0x240c46949da900720543e787e790af21004d349e41336200e48f87cf000009c2000028880000a5200002d080000b0600002c800000962000025b80000adc160424f800021c03e7889393c8266c401c815112721c048f88ce931f262e46e4930931f233a47548f88f9e215e46e48f892a2233a40a889391b9, 0x233a4204803902a266c3e7890690af22f84b989d9100727a849347cf04e10000150400005110000000000005a10000160c00004b1000012dc2c08000000015b82b8102a1f3c401c99a0f9e247c4c7c8ea91b924c247548dc91f11f3c4bd88dc91f1254442087cf11b925424834903100720544f208f8920d, 0x25cc42048039127266843809a5920600004cd89ea1081200e48f87cf10e00000000000005410000144400000000000168400005830b4612dc23100000000000024f9335247c44a081511d525ec401c8dc8f9e23aa4e788f892a11f3c4e788dc9007241a48189d0117c234a4834803902a25cc4f2084a12a1, 0x22d8481884a122527a8401c0000f9e0ab2000023080000000150429480000b02000000004b1000016402d18000093e15bc7cf10e0200e449c81512f623aa401c7cf11d5262e46e490690e0262e46e49d1934b1f3c438084a11a5233a401c81512e6266c4a8885790942790401c893902a1f3c48349a590af, 0x266c40a87a493351e90449c80393d400003e78931919d22504f50803902a24c63e788bf920627a844a09731007210848f86fc0f9e0000156400000000000000000005290000000025880000b0611882c8049f000040a88dc91d5262e45b08dc902a241a3e7884a1206200e4ec891290af205c449c803902a, 0x22d84a8484092e6215e401c840916c0000154c2c08559000000000000511096214a425b80000b42127c2c1902a22d8481880390812764449c803916c0aa600002ac85820000160428880000a5212c400004b70000160c24f8590200e3e788ea934b241a46e490692061f3c42bc803902a266c4f509a593c8, 0x215e4ed49731084266a4d80803939e1f3c49940000000000015c02a98000000012dc2a080000a220000903100727a842bc84092a2266a48f89d18000000016082a980000ab212c42a084b70a2200002948000249a3e788b6139e0000000000005530000156400005410962144425b85290ade127c2d09007, 0x2b80461096215b825b8000093e154c2b780000adc12c423084b70aa6127c2ac90941f3c401c840117e000015b82b78000096200000000559093e16088b610af26c0401c9d1922522d83e78973056e00000000000056f096215642308000093e00009069206200e40a899a92a2212840a893192a1, 0x8c4127c00005830000127c2d180000b20168c24f80000962000025b80000b0215b88151094200e45f47cf00000962000025b856e]),
  (5,7,175,[0x23563f687cf11270a5214e427384ed0b22000000000000000165000000000000000029d05920000000000004c90ad61534230854100000000098800000000554000000000000000000000002600000000000000fa0000000018a000000000000000000000000c4816a000006300000000000004bc0970000, 0x23105920000132400004ab0000127c7cf1127235640389e390152356403892291a622f6405499a0f9e24c449309f111d52544449c9229335266840548d5939d23fe4cd499a11d523e2405480712d8224e4cd08ea92a2234c45ec8d5900e1f3c449c8ea92a223724e748ff9015, 0x249840388771128254246f89261245202a46e4807139d1f3c493897a9325237240548f890ee23fe4b60931124520b445ec8f89015201c43b87cf137524984c948ea91f122f64e5497c900e22503e787ed91b9273a47fc8d392f820b2499895191a622f644ac80a859309ce00002c485a20b2200000000000, 0x20b2469895191ab201c3e79ab490a123fe488896c11a70000000095191a622f640549f10f9e000013b400000000000163c2d10591000000000000000000014e80000000099200002558000000016508070f9e22f64c8487711a6202a4038926105727663f707cf12450000469893110ee22503e789d9924e, 0x224e3e788d59321237e449c7cf117b1dea498899a11271f3c46989f111ab202a403877a139d24c4493092291ab202a40389508f9e24984cd097a91d5237247c489391ff2444469c8ea91b923e246987af0000202a403889391b9273a4a848ff922225b045ec9279336202a4be48f892a123fe488896c1266, 0x14e829c84c909560000000049f0b264f88877101526404bd482b900e23aa43b88d5901523724a887cf11b9254446ac80a912825b0488896c13cb00004698951901509da000028885290b1200002c785a20b220000000000008c2000000004c9000012ac29c8592093e4a8c7cf100e224e3e7880a93b3, 0x52908c200002c480000b1e164429c8000099211880000000093e00009311015249844a08af13742356403895093952372405482b8f9e23724c948941015237a4578950922222f642589e3901520ae42848d391a622f64be0894101522bc000000005410a22000000005890000163c2d10000, 0x205e42848bd9059202a488884a912827c43e78000054d000015042310529000000002c485390b44164426480000956164c24f800025464f8880a900e24c446ac9ce91d523e245ec8d591b9224e3e788f8902e23fe46ac80a900e214241fc911117b225040547cf11ff244441fc8d313c7224e4cd0931054d, 0x2544428496c112827c44cd47cf00000ad6000029d05940a22000029480000000000026484ab08c40000000112823e2475480a92a1237247fc82b8f9e264a4a8480a93c722bc48889279127237a405482b856b000015340000511000014a400000000b12163c2d100000956164c24f8000272a47c48d59325, 0x22504dd88af10151f3c44a40000000000015ac00000000a82000028884c90956000024f858f25443e7896c0f5d202a4f8899a9096272a0000000056b0a9a15040000511000014a400004c90b2616882c8849f202a403884b10151f3c47548dc91ff244446e48f8900e25443e78850907f22504b6084b1015, 0x4620000132400004ab0000000000010151f3c4b609270f9e0000164800000000b26153400004c90a8212ac29d049f278e4cd083f92d81f3c4a8480a939d24c4164800000000000153400005930a82132428885290000162480a8f9e22bc4a8489492a122bc4258807107f25b0405484b1395, 0x4a887cf000008c2000026485920a72127c0001395202a428489491a7000000002ca046109560000000049f0ad64e547cf00000b2600002c904c9000012ac230854d093e47fc911100e26403e7880a900e264a3e78850907f254240548071334254241fc818139d24c44a8885092fa212a40547cf0000, 0x5910000127c2648000095600008508f9e0b281324000000000004a8896c000000001324255849f000040388d390a1201c3e7829d059400000000000049f]),
  (5,25,35,[0xa22118800004870a52000000004b70ab2000000000000adc0000000057000000000000058109fe16842c10461093e15042b78000000000000c1000000000000000018800000000000000002da00000000000000000000000000000000000c5000000000000000012f00000000000000002be00000000000, 0x25444e7885791d500004a908b610af244a3e78973116c237a4cd484a11b91f3c45b08579321237242509ea13a022d849949068fd6262e44a07ed0f9e22d842bc81511f1269842088df126126c03e788b611d524ca4c7c8d390821fac44a084a0f9e215e3ee8930908426c000008d3939e1fac44a07cf116c, 0x22d845fc95111bd23e23f689d00f9e26c0475498b8fd622503f68930916c215e40a89a6126126c04a947eb139e1f3c45b08dc931f26c0469c84112a5225042507cf10af0ae014442438000000014a425b8000000015640000582000015b800000000000160400004ff08c411842d0849f0ade00002a091a7, 0x262e4d807ed11281fac45b07cf1094237240a898b909624c24e809cf1128266a45b07cf119d08c4121c2888000000012dc2948000000000002ac858100000000000056e08c2000027f8000000015bc24f85a10000000091292a2266a4754857908222d84a908579321212845b09ea000026e646e484a0f9e, 0x15bc000049f000000002d0916c1f3c37e08b6119d1fac4894906932120603f688df916c00003ccc9b993a323aa42508ce9373241a47549510f9e2548467484b13a327a846e4799916c1f3c42509d191d523724b987eb11bd22d83e788ce91d525444b9895211f11fb64d808b6139e233a40a88dc91f1, 0x233a42589ea11b91e903ccc8b60f9e27a846e497311f11fac46f48b6119d23724b9884b131724c246f89cf1335233a40a88f8931724c24e787ed112822d83e7890691f12054415898f91a722fc4cd49b9916c1f3c467424380000000144425b8000000014a400005810b0415640000461000000002b704ff, 0x1e663e788dc908325cc47c493091bd1fac45b08ce902a23e2415898b931f22fc44a099a9373233a15042c10000096e14440000581000014a42310461000015640000000000013fc2b7056f0000127c000000000003d208ce916c1f3c42507eb120d264247549d10fdc22d84a980000f33274647549ea1094, 0x263e40b8894137322d84e8c8ce80000a8212dc00005810a22000000004610a52000000005700ab2000027f856f000015b824f8582000000008ce92a51f3c467484a0fd622d83f707cf36b9210800008b611bf000048347eb132123aa46e48bf93a31e6647549ea102f233a42509ea1096237245f89b0116c, 0x24c24a908ce9225234a160825b854108c2000000005110000118800005290ae015bc27f80000ab20000000049f0adc000000010841f3c45b07ee12a6264247548dc902f23aa4f509da919d21284a888dc91f125483e788ce91b9205c4d808b60f331f3c425097311f124c246f47eb116c1f3c4674870102a, 0x26e63e7879993a324c24cd49521096244a46747cf120d234a12dc23080000a82000000000000a220000000056f0a5213fc00000000000156424f80000b0415b87cf120d233a3e788ea917e274000009531096205c3ccc9b0119d23724a888b60fd622fc4cd482b1360212c4e788b60f9e26e64d808f8939e, 0x27463e7890693d421c041589521373233a48347cf11a523aa16840000000000015040000000000014442b7857009fe14a400000000000127c2ac846200004e808c00f9e237200007eb119d22fc3e789b00f33233a4e7899a91f11fac00009309030234a4b988b6102e1fac3e789b991a5273c42588b61335, 0x27463e789ea0f33262e44a0952931f22d83f589ea0f9e23aa4ed800005a1000000000000541000015bc000051109fe000000005290000127c00000000ab23f709d011d5237240bc9b0139e233a3ccc9510fd6205c46749b991f124c200007eb11a5244a4e7899a916c212c3e789d18f3325cc4c5c8df116c, 0x2746415890691a523aa3cd000000000b4200002b780000a8200002c104ff0a220000000049f000014a42c08462237e45f87cf11b922fc46e47cf13a123e23f588ce902e1f3c49849cf1096233a4cd4799937325cc45b07ed8fd6233a3e789d19261266a000084b0fd6244a4694906933520ac45b09b99096, 0xb02127c2888000000011847cf1082233a4e808d29056233a42589ea116c237c46747cf108221c045b082b12651f3c4d8000000000ade1684000000008c4150427f85700000144424f858100000000294902e23e24e809308f9e233a42589b993a31fb646747eb0f9e27a845b082b13a327a83e78817102f, 0x1e66438098b92a41fb447549d0119d1f3c47549b011bd0000000000000000000168427f85820b02150424f800008c2144400010821f3c000093092a600003f587cf1225233a415884b13d41e664e808ce91a51f3c48347ed10e0262e4c7c8d2908223aa46f4000056f000000002d08000000013fc2a08000, 0x262e3e786fc0f33241a4b987ed917f1fac4c5c8df8fdc1f3c48346fc0f3370d243808179180262e3f588bf91bf241a3e78000000023aa4e848701317205e40c07eb120d22fe4a987cf11d51e923cd00000000000000000000000000000000000000000000000000000210646948bf8fd6241a467482b0df8, 0x1e923cd000000000000160400004ff0b421184000049f0a82000000012a523e247c48df92a51f3c00009d0926120603e78930800027423ccc9308f9e237e000097312611e903ccc7cf12e6210642107eb0df921064b987cf0f331fb64c5c8418fd625cc00007ed8f9e262e3ccc7a4117f25cc3f587ed9084, 0xadc13fc00000000000127c00000000b42420c97310e01fac4c7c2b7000008c213fc00004620ae0127c2d0800000004b987ed8fd620ac4c7c870102f23aa425800005810000000027f84610b04168424f8000000015047cf12611fac41587cf12e6234a4c5c98f90e027a8415884b11d527a843807eb0f9e, 0x11882ac8000093e15642b805820000156424f84620ae015b887011d50ab20000000049f0adc160800012e61f3c438090691d509fe0000000056e093e15c000000002544469c9128f9e20ac3f58870131723aa000027f856e0000118824f80000000000084192e61f3c489484b10561f3c4c5c9068461, 0xa5200002c0849f]),
  (5,25,55,[0x23fe14442310000090e14a40000000095615340000000000016480000000000000002c9853909ce162429d0461093e1504000000000000000097000000000000000016a000000000000000031800000000000000004c00000000000000000aa800000000000000012f000000000000000031200000000000, 0x22bc4a8c9ba10a123aa4a8c8af10552668415c9ca9320234c46e49ca905723723e789e3905525b047fc83f93c71f3c47c499b10ee273a4a8489411f11f3c4698922900e2356428499b0fc8248a4f887cf11a623aa403897a915e21423f20894107f1f3c41547dd11b920ae4f88992915e26e83f208940f9e, 0x22bc41fc9e3939d20ae46e47cf13362544475485093361f3c4f888771334254244a092291a620aa46e480712f522bc4284894107f1f3c3ee88f890ee26e84a8c9ca8fc823fe47540000511090e00002ca052909560000000054d000014e800005920000164c29c800009ce11882308589093e00000000541, 0x2668475483f90ee26684f1c8dc90a11f3c4cd087711b926403f208d3112723aa4a88990105723e24f889ba1127201c46e487712a127c444a08d30f9e20fe118824385110b280000255852900000000000054d0a72164c000059208c200002738000000014e824f85890000000089412a3272a42848ea92d8, 0x21dc4c807e411a6224e46e499010ee248a4dd09ca9127201c47c49509374225046987cf11ff2356403882b115e272a4e748ff8f9e23aa121c00000000a2212ac00000000a52000029c85930a9a000023080000b24139c2ca04620000127c00000000b1246987cf1325234c449c7e410a123fe4b6082b939d, 0x1f3c46e499a105723aa4f1c850933620fe4f1c87711b9266c415c9f110a11f3c46e499b132021dc4f889228fc8234c449c2a0853a0b2812ac28880000a720000294859308c200002a680000000139c2c900000000127c000000000004c948938fc821424b6082b933423aa41fc87713c7237242847cf13c7, 0x21424f8883f91b9266c415c9ba10a11f3c4c808f8937420ae3f208d31127212a40388af132522504e7499a11d50000150425580000a721444000059308c214a400000000000153427380000b28164824f853a0000000089393251f3c449c83f90a11f3c4a8c8ff8fc823fe42847cf11d523fe3f2096c10a1, 0xa9a127c000053a0b243e788508fc823aa3e788ea8fc8237247c4877133620ae42849ba11b9254447c49228f9e272a41589f110ee20ae4e547cf139d0a7412ac2a084610b260000288800008c4000029480000000139c2a685940000127c2c9000000004a8c85090571f9046e496c11d51f3c47c48ea93c7, 0x5110a74000027385290000165024f854d08c400007cf11b923723e788508fc823e23e7892293e220ae4dd0850939521dc3f209228f9e214245ec99012451f90449c7cf139d22f64dd0877139520ae4e747cf10a1266812ac23085930a82000000000000a22000000000000a52139c0000000, 0x272a43b87e4105722f642849ca9056273a43b899a0f9e278e42842ca058900000000000054100001188000051109ce00000000529093e0000000054d1f9047c49f11057272a4a889228f9e273a47c47e4105722f642849ba10ee273a3e7899a10a1264046987e413341f3c47fc9e385890b2600000000541, 0x1f3c43b89ce93341f9043b882b91ab224e3f207cf13c72356415899a13c71f3c415c99b133420ac43b88bd8f9e23aa46ac00000000b12000000000000a82000029d04e70a220000000049f0a5214e42310f9e237246e47cf10a11f9047c47cf124526e843b89ca9057273a4c809228fc8224e3e7899a1245, 0x22f64c948ea91ab25460000000000000001624000000009ce15040000539093e1444000046123e246ac922917b1f3c41588771334278e4e747e410ee23fe46ac8d311271f903e7899b11ab212a41589e393361f3c415c9f10000000000002c48000000011882a084e700000000288849f0a7200002949245, 0x2252000000000000a720000273858908c2000024f85410b2800007e411ff20ac4cd882b92a123564c948ea91271f3c46ac9f1105700000000000000000001624273853a0a72150424f800008c2144492291ab1f903e7882b905621dc4f1c82b912722f63e788d5933626683f208770f9e2356475495092f5, 0x20ac3e7895090ee08c2164827380000000000024f80000000162499011291f9047fc97a859200001184273800008c4000024f85890000165099011ab1f90415897a9095266c475487700000a72000000004e708c214e82c4849f000000002a08fc81f3c4c8095092f5212a415887711d5278e3f207cf1325, 0x14a40000539093e0000231054d0b26127c2a680000a7400002a6849f0b2600002c911ff23aa15340000000093e16482c98000264047fc84a8f9e22bc139c00000000b24127c000059300003e7882b11ff2542475400004e70b240000231049f000000002c9912926403e7889490ee]),
  (5,25,65,[0xa2211882b804870a52000000004b10aa600000000000096e15642c1058109fe1684000000009c2160c2b78461093e15040000000000000000970000000000000000182000000000000000031000000000000000005b0000000000000000000000000000000000015f00000000000000000fa00000000000, 0x22d83e780000511090e16080000529096200000000553000012dc00005810ab213fc00005700b4213842b784610b06127c00000000a823f3c8b612611f9e481881512061f9e45b0000117e237e46f49d01206205446e47e7923e2698401c8ea8fd623e23e78000126121c0401c8f88fd6215e3f687cf120d, 0x20543f3c9d0120d240c118824385110000000025885290b02000025b80000aa600002c104ff0ab211842b784e10b420000000049f0b060000000120d1f9e48187eb0f9e210445f88de9180205447548b6123e274047548150fcf1f3c4d309309007237248f88b611be1f3c48347dd119d24c248348418fcf, 0x247c3f6c81511b923e23e7800010af090e15c02c10511096216040000529096e000000000000aa613fc230856f0ab2138400004620b42127c00000000b063e7885792611f3c48349030fd622d83f3dc7080001fb845f87ed0000205447547eb11b9215e40bc80390e0205447c4930934c1f3c46e480391f1, 0x9c200000000559093e000000005a1241a42bc7ed000022fc40a87eb116c269a43808f88fd6000042bc8f890e020544d309030f9e0a8200002c084b10a22000000004b70a521188000046109fe154c2b7857009c215640000000093e16842c10000241a3e787eb11d5237240c07ed11bf237a47547eb0fcf, 0xade13fc00005290000000027085530000000024f8559000016087cf1206240c3e788578fcf23aa3e788dc934e000046fc8bf108423723f588f88fcf247c46f481511f11fac45b07e7917e241a4380815123e1fac49849d08f9e215e16042a084b10000000028884b700001184294800009fe15bc0000553, 0x96211840000541096e00002b7851109fe000000005820a5213842b800000aa6127c00000000ab23e788ce91d51f3c46e47e791b91f3c46749d00000237e45f88420fd623e23f3c91f0f9e22fc43807eb123e1f9e49848de920d247c40a88700fd6241a45fc9030f9e000012c42a08461000012dc2888000, 0x93e00002c085531f3c46749d00000210447c47cf123e21043f3c91f0f9e1fb646747eb12611f9e40b89068f9e0b06160800004b70a8215bc00004ff0a220000000000009c214a40000000093e154c23105811f3c475481713a0230046e47e791f122fc45b07eb123e269a3e7881510e01fac46f49069206, 0x1f3c00007e7919d205c49848700fcf21043e789068fd624c24d348ce8f9e240c15bc25b85830000000027f85410000000027080000a221604000049f0a520000231102e206047c48ce8000247c49848170f9e22d848348df0fcf1f3c00002c184b70ade00002a084ff08c40000288800009c200002b80529, 0x49849d012061fac42087cf11d50b42000000004ff0b0600002c084e10a8216080000570093e144400004611f3c47c49a611bf205c48f87e7919d27403f588700fcf210448189308fd6241a00007cf11d5096e0000000058309fe0000231054109c2160400000000a22127c00000000a52420881711f1, 0xb06127c2b800000000150400011bf1f9e43807ed119d1f9e3f6c9030fd6241a40bc7cf11d5000013fc2d08000000013842c184610b04127c00005410000000091f10831f3c3f689308fcf22fe48347cf120d27403f3c8ce91d50000168427f80000b02160c270800000001504000049f000011842888fcf, 0x1f3c47540001180000000000000000000000000000000000000009a6120608c2156427080000000168424f85820ae0160c000123e27423e788419261241a3f687e790e00ab2000023084e10b421188000049f0b06000000000001f3c4d307e78fda1f3c46749a6920623aa13fc00000000b4213842308000, 0xab200002b80f9e23aa138400000000ab2127c00005820b423f3c870000009c215640000462093e16842b800001e664b9897310831e663e788bf91bf241a37e07cf120d22fe3f6c842120d1f3c3f6c8bf9206241a3f6c0000f9e240c37e08bf8fcf205e00009030f9e1e923cd08ea934e1f9e481881791bf, 0xa5215bc000049f0b0215bc2a98000093e154c2c0856f0000154c24f8462000015647cf10e00aa60000000049f])
]

private def c2Chunk_3 : List (Nat × Nat × Nat × List Nat) := [
  (5,25,85,[0xa22118800004870a5200002ca04c90ad600000000000095615342c9853909ce1624000000009da163c0000461093e1504000000000000000097000000000000000013000000000000000002d40000000000000000554000000000000000000000000000000000012f000000000000000031400000000000, 0x2b580000956164c29c854d09ce0000000058909da1188230858f093e0000000054124983e787f5924523fe49147f58f9e244440388af11d51fd646e4000112a206046fc8de8fdc244440387e411b91fd649309bb11d5202a40388508fc8248a3f687cf0fba237247c4807115e1fd64f288ff9222, 0x132429485390b2612ac000056b000014e8273854d08c2000027685890b28000024f858f000000007f591ff23fe3fac8ea905822543f688de900e22bc3fac8f8937723aa40388f88feb26ec491480a91b91f9049308df0f9e23fe3ee88f8900e22bc4f287f592221f3c000028884870a74000029484c9, 0x23e24054807124523fe44a87f58487000014e828884c90a72164c29484ab00000000000056b09ce1184000054d09da00002310589093e0000000058f1f3c49147f591ff1f3c48887e411d52372e40400013ca22544f300001015237240387e4124526ec46e480a915e24983fac8df122208c4121c2888000, 0x1fd647548508f9e23723f688950000225840388f88feb24984ddc8f8900e248a3f209bb12220a82000029c84c90a22164c00004ab0a521188000046109ce15ac000000009da15340000594093e162429d000023fe3e787f5922223aa3f2085091b91f3c40c07ed11bf000046f48ea8fc81fd647c49260fdb, 0x9921504230800009561444000046209ce00002948000000013b42b580000000127c2a680000a743e7891112221f3c47547f591d51f3c46e49bc0000279444a882d11b91f9042847f5924c237a14e42a084c90b26165028884ab00001184294800009ce14e8000056b09da0000000054d093e00000000589, 0x49148f8924c1fd64ddc7cf11ff201c3f2092291bd21423e7891104c908c200002a084ab0000000028884e70000000029d052909da0000000056b093e1650000054d1f3c47548508f9e23723fac8dc8f9e23e24de000011bf22544f287e411f11fd649307cf112a23e23f209260feb214246f48ff8593, 0x8c40000288800009da00000000529093e000029c856b1f3c47c48df800020b042847cf124c20b03fac9260f9e279449149260feb21424f2c7cf11ff0b1e14e82ca04ab0a82000000004e70a220000000000009da14a40000000093e15ac231053923aa46e4817112c000046e48f88f9e22543f207f590a1, 0x249840b89228feb20b03e78850924526ee47fc7cf12220a7412ac2c780000000139c2a08000000013b400005110a72000024f85290b2811887cf11f1205c416081811f11f3c4930000124c1fd649148170f9e1f9049147f58000214248889228fc823fe46f87f58f9e23aa00002c784ab000000002a084e7, 0xa224dd87ed0feb248a00009228feb26ee48887e411ff20b03e78850858900000000273858f000014e427685410a740000000049f0a2200002308f9e21424dd88df902e24983fac9228fdb1f9049147f59058214212ac2ca00000b1e139c00004620a8213b429c80000000144424f8000000014a47cf0000, 0x1f3c4ddc7f5922222bc139c00000000b1213b423080000b1e127c00000000b2615049228fda1fd63f6c8af11ff205e3e788ea800009ce1624000000009da163c230853a093e00002a080000b26493082c8f9e1fb442847f5912b23fe3e782ca058909ce000029c858f09da000000005410000127c0000461, 0x1fd640bc9e592221f3c3bd400011d526f03fac911102f27963e788ea80002258000000000000000000000000000000000000000001f3c4dd88ff922208c2153427680000000162424f85930000163c0000f9e20b247fc7ed12220a9a000023084ed0b121188000049f0b1e164c000000026ec49147ed11ff, 0x15ac24f8462000015347cf12220ad6164c000049f0a9a000000004ed0000164c2a6849f000014e82c4915e1f3c3fac91111d5000013b42a680000b26127c2c4800000000000922924520b241687cf112b237e47fc6fc0f9e23fe44ac7ed905a23fe3e787ed912b244447fc7ed80001f3c48886fc112b, 0xa520000000049f0a7211882b58000093e15ac29c8000]),
  (5,25,95,[0x1f3c14442310000090e14a42c100000000000000005810962154c0000000096e15642b78570000016400000461093e1504000000000000000097000000000000000016b000000000000000030400000000000000006200000000000000000af800000000000000012f00000000000000000fa00000000000, 0xade00002ac800008c411842c8049f0b0400002a0924d1f3c4f5084010551f9e45b08940fda240c3f3c9331128237243807eb0fcf22d847c47cf119d254437e08dc912825ec4c5c8bf90e021283f3c9cf108020aa4834951119d23724f2097b124d241a41549b98fba237246749cf0fcf22d8481884013a3, 0x127c2c8000000004c7c9da8fcf26683e7884a1128237247c48d291b922503f6c97b10e022d842bc9268f9e262e4cd07e7939e27a8420090690552372469484a10af26e64c7c7cf0df81f744f507eb0fcf22d842bc8940fda23aa00002888487000015c029480000000160400004b1000000002a984b7, 0x215e3e78840112722d83f3c8ea92a2279046e4973116c254444a08dc8f48224e3f588700fcf237244a09cf124d25ec47547eb116c1f9e4e788f88f9e2100483482b13c821c04e787e7909426e6483484013a308c4121c28885810b0400002948000000012c400000000ade12dc2a98461000000002ac8000, 0x1f9e4e788f8908021c044a09ea12f6241a3f589ea124d215e3e78903139e1f9e425090693a3210049948f8916c1f9e4c5c8578f9e2100449c2438581000014440000000000014a425880000ade000025b84610000154c000057008c4156424f80000b0416407cf120d241a3e7890310af274642006fc13a3, 0x2372449c7eb116c1f9e47c49ea12a1215e46e47eb10e01f9e44a084a12f6240c4e7882b13d421c03f3c9b9920d22fc42008f893d4249a3f588b610e0262e42bc7cf11270a8200002b800000a22000000004b10a5215bc23084b70000160800000000aa60000000049f0ab2000000010af224e44a08dc934d, 0x1fac45b0926937321284bd890693d420ac43807e7920d2746425099a12a1234a45b09d190e01f9e48187cf13c800001504000058200001444258856f08c214a425b80000000000000000000ae0154c24f8000000015647cf1206215e3e78840102f215e4cd0840131f205e3e788ea93c822504b9895212a2, 0x237247548dc90af27a846e48f8909426e63e787999056241a3f3c817133426e63f5897b112821c042508be000000001504230856f096214440000462096e14a40000582000000002b80000093e154c2c08000215e3e7899a10af21004d3097312a223724b988ea91b9273c42008ea93c81f3c449c8bf11f1, 0x237242508dc90af27a84e789510f9e215e45f08dc909423e23e789b9924d1f9e40b89b99094224e3e7885791f121c0493495093a3241a3e789030f33241a41587a40fcf21c04cd084a13c8000011842b78541096200000000511096e00000000529000000000000000093e16040000553263e4b9884a10af, 0xb0214a424f8000000000008ea92e6273c46e485792e6212847c49b990e025443e788be10af1f9e438089393a31f3c48348f88f492746449c9068f9e215e3f5882b120d1bf24bd89030f9e22f816402b78000096215040000000096e14440000000000014a40000581093e000023100001f3c4b988ea90af, 0x22f83e787e7920d25424cd0903119d241a3f3c903112727903e788ea8000096216400000000096e15042c08000000014440000000093e14a40000462263e42bc8dc93d42128438095111f1274641587e7924d21043e789a7124d1f9e449c90310af0ae0164025880000000150425b8462000014440000582, 0x21c04ed484a124d1f3c467499a13b521c03e788ce92060ab216082c084b70b20000000000000a820000000049f0a22000023090e0205c3f3c870117c241a4bd89e4119d096200000000590096e16042310541000000002c10511093e15c000005291f3c46749b99094274643807cf1094233a49347ed90e0, 0x96e00000000559000011840000590093e0000000054120ac438099a0f9e234a48348ce939e234a160825b855900000000000059008c2000024f85410ae000007cf120d21c04cd084a120d1f3c46749e4133421c03e788ce90940b02156425b80000000164000000000000150424f800008c214447cf1094, 0x93e00002b7855927a84dcc9a691d522d8000000005530000118824f8559000015bc7cf1206240c3e78870139e20ac4f5087004610aa6000000000000ab2127c00000000b2041588d2855300001184000055908c4000024f85900b0415c07cf10e020ac4f2087013c8240c3e788d29206254246749ea11d5, 0x29480000000127c0000462000037e0894056f093e000000000000000000024f856f0b02154c8b612f600000000000049f0aa615bc2c08f9e22d84dcc82b13a3000000000000553]),
  (5,25,115,[0x1f3c14442310000090e14a429d0000000000002c98539099215ac0000000095615340000000000016440000461093e1504000000000000000097000000000000000018900000000000000002aa00000000000000005a80000000000000000c6000000000000000012f000000000000000026000000000000, 0x212a3e789ca909520aa4b608ff922227c443b89ce8f9e225241547f591ab22504dd47cf11d524443fac9ba912823aa3e788dc915e25444a8c8dc91ab254244a09901375214241fc7f593b321dc4dd084a91ff254445788dc93b31fd646ac990112820aa4e747dd11b922bc4dd07e4117b1fd646ac84a93e2, 0x22504a84894932026683fac9ba10ee272a42548ff92a326e83fac8d592d823fe42549f111b922f641fc7f590ee273a4bd489490551f744e547e411ff1fd646ac87713751f3c47540000511090e000000005290000164c29c800009920000000056b09560000000054d000011882308591093e14e80000541, 0x23724a8c95091271f9042847f591b922504dd07cf1095264041589d990a126e83fac83f90ee273a47fc84a8462090e144429c8593000014a42ca0000099200000000000095615ac2308000000015340000000093e1644000000025ea4dd4877112923aa3fac99a0f9e237241fc89411b91f3c47c48bd91b9, 0x24444e547f5907f23fe43b89f1109526ea121c29c85930a22000000000000a5213240000000000012ac23080000ad6000000004620a9a127c2ca053a0b223e788ff91ff1f3c488887713e2212a4dd49f110ee1f3c42548938feb20fe4cd087711291f3c46ac7f591d525444ecc8dc91f1264a46ac9511128, 0x272a42847f5939d23fe425495191f11f9046ac9ce8feb20fe449c99a05410b260000000051100001650264852908c4118425580000a740000000056b0000000024f854d000000008ea9127225246e495190ee22523e7895092a326e847c484a912723e244a09ca93201f3c47fc7f59395225043b88ff8f9e, 0x20fe43b899a117b1f9046ac9f110a11fd648888948f9e276600002a080000a74000028884c90000118429484ab000000000000000000000002b5849f000016502a68f9e244443b87cf109526ea43b899a109525ea44a47cf11d5276644a09929129254446e489391b91f9042847f5912820fe4c809ba1056, 0x1f3c469800000000a82118400004c90a22000023104ab0a52000029d000000000000000049f0ad614e40000f9e23aa43b89d99095264a449c95111b923aa3e788dc9374212a4ecc8770f9e224e4a8c8f88feb23e24e5489492a121dc3e788d58feb22504e7483f932023fe488882b139d21423fac8ff93e2, 0x266841fc00004610a7415042648594000014442558000000014a400000000000000024f8539000015ac89391d525ea4c948d3107f21dc4dd08dc91d523723e788771395237247c4951907f273a3e787e40feb21424a8489491ff21dc415c82b13e223fe3fac9ba933421dc4e747e411ff264044a0850907f, 0x264048887cf11a625423fac89490a1266841fc7cf10ee0b22000000004c90a82000000004ab0a22000000000000a52000029c849f000011882ca0f9e264a475487711b920fe46e4877139526e84a887cf10ee234c46e483f91f11f3c4e748d30feb25464e7483f91271f3c43b882b91ff20ac4dd47f590a1, 0xa5200002c992f521dc46e49ca907f21424a888f893e2254641587f591272444415c7e411ff26684b608ea80000b22132400005940a8212ac23100000a22000029d05390a52127c0000000000046e4877107f23e24e749510f9e234c43b8850912727c43e788ff92a327c4449c8ff8f9e21dc41588ff9375, 0x127c288859308c24f889ba91ff214246987f5932027664578264800000001644255853908c4150400000000a74144424f80000b2614a47cf115e273a41fc9f110a11f3c41fc8af105626ea42848d30f9e23fe3fac911112727663e7800004c90b22165000004ab0a8214e400000000a220000000049f, 0x20ac4cd099a11ff22f647fc951937422f614e8255854d00000000000059108c2164c24f85410000000099a107f1f3c45789d990a11f3c457883f85390a9a12ac00000000b22000000000000a82127c2c984610a224dd483f8f9e22bc4cd08508f9e22bc48882a6853a0a7212ac2c88000000000002a08000, 0xad6127c00000000a9a4e549ce8593000015ac0000462093e1534000053a1f3c48889ba1056272a11842b580000b2600002a6849f000000002c893b326e8488882b117b0ad6000023080000a9a164c000049f0b2214e8000105627664ecc911117b09561650000054d000011842c98591093e00000000541, 0x14a40000000093e00002310000254644a07cf11d52542000024f8000000000000000000093e118829c856b1f3c475495091ab264000000000000093e15ac00005391f3c41588bd8f9e2356415c9ce905627c400000000000]),
  (5,25,145,[0xa22118800004870a52164c29c84e70b1200002ca04ed0b1e00000000000099215ac0000000095615340000461093e150429d0000000000000970000000000000000155000000000000000031200000000000000000000000000000000000b5000000000000000018c00000000000000000fa00000000000, 0x201c46ac0000511090e164c29c852909ce0000000058909da0000000058f0000132429d00000ad612ac23104610a9a127c00005940a82403892612221f3c491480a91ab1f3c475497d112a1fb444b09bc124c201c43b87cf11b9237a491480a91b9201c43b87ed0f9e1f7447c47f591ff202a416491111ab, 0x201c48887cf10ee23e23fac8ff8000235640389260f9e248a164c24385110000000027385290000000027685890000000026480000b1e118400004ab0ad60000000049f0a9a165029d1376279449147cf12f9202a43b88de91f123aa40388950f9e23fe3fac8f88fda21dc3e78911115e1fd64ddc80a924c, 0x23e23f207f59059235649147cf11d5090e0000000051109ce0000000052909da1650000058909921184000053a0b1e12ac00004620ad6127c00000000a9a3e788771376237e44a880711d51f3c00008d5900e237244a88f89015237240388de8f9e21dc46e480a91ab1fb647fc7cf12221fd647c480a8fda, 0x23fe405400011ab1f3c3f208508feb24443f6880a924521dc1504000000009ce144429d000009da14a42310461099216240000000000012ac2c780000000127c2b580000a7249307cf12f81fb8000080a91d5237240bc7f591b923e246f47cf11b91fd640548df122224983f2085091ff1fb440387cf10ee, 0x244449307f591ff202a46f4911100e1f3c43b88ff8feb244440b880a91ab248a3e788ea80000a82139c00000000a2213b400004610a52132400000000b12000025580000000163c24f80000a7215ac7cf10ee248a3e788ea92f8237e4dd882c100e23aa3e788771058237240548d5900e279447fc8f88feb, 0x164c2c7905825f047547cf1376201c46e49bb915e23fe3fac8de901524980000273854108c214e827685110b28118826485290000000025580000b1214e4000049f0b1e00002c98f9e21dc4be082c137623aa3e788dc9377201c46e47cf105821dc40548f8900e000047fc7cf11f1202a46ac9e5100e, 0x2768541000016502648511000014e425585290a740000000049f0b12164c00011bf25f046e47cf1376201c47c497c915e23e2403882c0f9e244440548ff902e24443e788af10a1202a0000807124c1f3c49142738461000015042768000000014442648000000014a42558539000000002c4849f, 0x12ac28880000b26127c0000529000011887cf105923724be08f890151fb640389110feb000040549260f9e00001534276853a0000150426484620a7214442558000000014a4000049f0b2600002c48fdc000046e48f89376214247fc82c0f9e1fd640548df124c22bc47fc8508000201c3e788ea854d, 0x13242a68000000012ac2a085930000127c2888000000011848dc902e22bc4ddc7cf04ed0a7214e82a684c90b2811882a084ab0000164c288849f0000000000005291f3c40b88f892f823fe403897c8f9e244442849bb12221f3c49309111058214240389228f9e000013b42a68539000013242a08000, 0x21424b607ae90591f3c475497c93780000000000000000000000000000000000000000000000000000097c124c237c40388ea80000ad6132400005940a9a12ac2c980000a82127c29d04610a2200009e511f125f245787cf12f8201c4888926112a244440387cf124526ec405485092451f3c47542b58000, 0x225648888ff93cb26ee3e7891100002256428497c8df824443e789bb8fdb24983d78850922225f23f6c7cf124c26ee4f2c7ae922221423f6c97c924c1f3c37e09bb92d824443f6c7ae90a1249846fc97c8f9e25b037e09bb9015205e3bd092610a11eba46fc96c0f9e25f241648ea92fa202a49308178ef4, 0xa9a3e78911058f0b261184255856b08c4000024f854d000000008071245099200002c9856b09561184000054d093e000029d05411f3c47fc80a924c201c0000264856b0b28164c255854d08c2000024f85410000000000011f123e2416482d0f9e225646fc8ff90301f3c47fc895800026ee47fc7cf11bf, 0xa520000000049f000011882c48f9e23aa000024f85890000000029c8589093e1188000058f248a3e782c480000a72127c2c78000000012ac2ca00000b1e127c29c80000ad614e8255858f0000118824f856b0a7200007cf124c21423e7892284610b1e12ac00000000ad6127c0000000]),
  (5,25,155,[0xa2211882c084870a52000000004e10b0615bc00000000b20000000000000adc160800004b10aa600000000461096e1564000000000000000097000000000000000000000000000000000002be00000000000000005ac0000000000000000c10000000000000000188000000000000000031400000000000, 0x22fc48187cf0000200e46948bf124d2696438098b93a0266c4bd88ce93a0247c3e7899a124d27a84d3080391d5234e46e49ea1080233a438099a0f9e26c0415498b923e237c467480393601f3c48349b98fcf22d84d348dc92a126e6401c90313a31f3c47547e791bd26c048348ce90e0200e46949129055, 0x23724d8091f1336269846e47cf11a7241a4cd8840119d26c04e847cf137320aa3f3c8b60fdb274446749d19007234a4d2c8dc8fcf237a48189d1919d21c0401c8d2923e0b0214442438000000014a4270856f0ae0160c0000000000016400000000000015b8258846208c2154c00004b7000000002ac8fda, 0x1f3c4e849d1933426984d808dc91a71f3c4818893916c205c4834950934b234a401c9ea124d08c4121c28880000ade13842948570000000002c18000000000002c804610b0412c42b70000000012dc00005530b0200008df917e200e469400010e0200e3f688ea93d421c04c5c99a1055262e46749d00f9e, 0x254248189a591a71f3c4f508b60000274246749ea11a5200e4cd87cf0487000015bc28884e1000016082948000000000002c1800008c200002c804b1000011882b704b70b02000000005531f3c42088d3934d224e420098b90e026684cd87ed100721c0449c8ce800023aa401c9b9920d215e46748401360, 0x234e449c7e793a0241a46749d111a527a84cd891f05590ade00002708511000015c0000052908c4118400005830000000025885900000160425b856e00000000000124d1fb6401c81791d521004c5c9b013a026683f688700f9e224e46748df1007241a4e8c90310af233a4dcc8700f9e27424d2c8dc902e, 0x240c4b988d29336247c4cd07cf11d500001564270800000001444000000008c214a400000000000160c25885820b02164025b80000ae015b80001225274243808410f9e200e000091f11d5247c00008038f9e23724cd098b908021c04dcc9d01360233a42bc84013a321c03e788dc934c26e64e8c9031007, 0x237c3d207cf11d5000046000000000000000000000000000000000000000000000000000000000000000000000000000000000000210647548bf9007241a4c5c84013a327403f689b990e01f3c449c8ce90af269643807cf13a1269a467480391a727a8449c99b134c2746420080391a71f3c449c91f117e, 0x27a8401c8418f4925cc3e786fc117f247c48347ed934d233a48188c00f33215e4f5084191be200e4b989a710841f3c48f86fc117f1f9e40bc9d09206233a4d3484193d4215e3ccc8df92e6200e46f87a4123e1f3c4e8800011d576e24d387e79206205e420c8ce93d4269a000085792e61e663cd0803923e, 0x22fe48187cf0fdb1fb84f51d8891b9000046f8857920d1bf04e8880392061fb645fc7cf13d4274200008ce8f331e90483485791be1fb648188038df91bf04f507cf117f21064b98818119d241a3ccc7ed90af240c46f88df900727a83f708418f9e25cc45fc000134d241a46747ed8f33240c42bc7a411be, 0x2372420c80391d5000046fc7cf11b9205e3d208bf91d5200e000084211b91f3c3cd0817920d23aa4e848bf9007237246fc0000f9e241a4d3881790af1e9246008dc900722fe4e849068f9e00004d389030df8215e46e48420000200e48348bf93a11f3c48187a48fdb237c46e48578df80000483480391bf, 0x27443f3c9ea1094266c469c91f11271f3c0000270855908c2000000005110000118800005290b02000025885830000000025b85900ae0000079992e625cc46fc7998f9e269a3f6c91f0fdb1f3c48f89a68df8205e48f87cf11bf269a475491f0f48205e3e788ea9083269a401c7ee108323aa3e788178f48, 0x274642bc9030f9e274042509a593d421003e78870134b240c42bc80391271f3c37e02708461000015640000570000014440000581000014a425880000b04160c25b80000000164091f11d5200e3e7887010af21004e8c87011b9241a401c90313d4212842bc9a590801f3c4cd89d1934b215e401c89390e0, 0xa2212c400000000a5212dc00000000b063e78906920d1f3c43809a5908027a843809ea10af266c42007cf12a1234e401c893933426c0425099b10af200e449c9d110e00aa6000000000000ab216082c080000a22000000004b10a52000000004b70b0611882b811d51f3c401c8dc90e0215e4e8c9a590e0, 0x215e4e808b600000000154c2b80582000015640000000096214440000000096e14a4000056f1f3c46e48dc8f9e21c0401c9068f9e240c4d2c85793d421004cd890313d4215e401c92693a027a8425099b10af26683e7887012a1234a4e88926900726c047549b980000aa6000000005810ab200002310000, 0x244a3e7899b10af26684d8084a1007215e48f88b612a1224e401c7cf137322d84cd084a136026e63e7884013a3000000000000553000000002310559096200000000511096e00002b785291f3c45b08578f9e240c401c9030f9e22d84f50857933621004cd099b1094266842bc9b00f9e212c4cd084a1007, 0x12c42a984610ade12dc2ac80000b043e788b61360215e4dcc803923e1f3c4e8c000056e000016080000553096200000000559096e15bc23085111f3c45b08578f9e249a4cd085793602100425080390af1f3c45b02b700000ae000002a98000000012c42ac8000000012dc288856f08c23e788b61007, 0xb2012dc00000000adc15bc25885900b02118825b856e000000002308590096215bc000056e096e00002c08553200e48f82c8000008c212c42b7056f000012dc2a980000b0242589b980000ae016082b704b108c215bc2a984b7000000002ac9007247c4d8085793a3249a3e78857917c000000002b70000, 0xa52000000004b7000011882c18582096e160c00000000000160c25b8462000016407cf119d0b06160800004b70b2000000000f9e247c12c42c08000]),
  (5,25,175,[0xa22164c29c84870a52000000004ed0b1e000000000000b22000000000000b2414e800004c90ad600000000461095615340000594000000000aa8000000000000000000000000000000000026000000000000000006240000000000000000c5000000000000000016a000000000000000031800000000000, 0x45ec89511ab20ae45ec9e593b4249c41649260f9e27c44f1c9bb101523aa46ac877109525ea415c9f10f9e272a43b892611be23aa40549ca8f9e23564e749da112b27c446e48bd91ff1f3c46ac87711d5279446e496c139d202a48889d98f9e23563fac8de939523fe469c911101522f6493c7cf10ee, 0x1f3c46ac9da109525ea4e549e50f9e21dc4bd48ea8000202a47fc9ce91ab27663fac8dc93ca279648889d9917b266c3e788dc8feb237a48889d991a7202a45ec92710ee0a7214442438000000014a4276853a0000163c00000000b281644000000000001648264846208c215ac00004ab000000002a68f9e, 0x23564cd88af0000273a47fc8bd901523563e78927102e23fe4b6099b117b278e46ac7cf115e08c4121c2888000000013b42948000000000002c78594000000002c884610a7413242c90000000012ac000056b0a72164c8df912a202a45ec000124e202a3f6887713c720ae45ec9f110ee24984ed09bb11b9, 0x266c45ec80a924e2356493000013cc234e4f1c8bd901527683e788af04870000000028884ed000014e82948000000000002c7800008c200002c884c9000011882c904ab0a7200002c9856b26ee45788bd905727c43f6880a91d522bc4bd484a93951f3c4f289bb1395237246ac7cf115e000046e499293b3, 0x22bc42848179336212c4f1c8bd91ab24983e788ea854d00000000276851100000000000052908c41184000058f000000002648591000014e425585920b260000000102f23aa45ec9ca93cb1fb446e47cf115e237c40548d593b322bc4bd49ce90571f3c4f2899b102e25b0488899b11ab1f3c4f1c0001222, 0x9da0000000051100000000230852900000000000058f099214e829c85910956164c00005920000493882c10150000457892600001f3c46e49f1117b20ae4e749e5939525ea42549d990571f3c4bd481711ff202a46ac99b13c723724dd89d99222202a46ac8af124e1fd63f6c91113cb22f64f1c9da0f9e, 0x82c9015225647548ff917b272a4ecc9e58fda237248887cf115e25ea4e7499b10571f3c4f289bb9325202a46ac9e3915e27684dd88ff9095202a46ac7cf115e249844a87f592a322f64ed08d593e21f3c4578000054d, 0x23fe3f6c9bb907f25b04f2c000117b278e41648df1015249c4de07ae8f9e249837e089590a1205e40c096c107f26ee41649e3917b1fb84f2c9271015237c3bd09260f9e1eba00008ea937821424b60817905920fe4f1c9bb8f5e22f649386fc93cb202a49308df0ef41f3c47547ae912c000000000000000, 0x237c45ec8ff8df81eba405496c0fdb22563e789e39030000041fc82d0ef423fe45ec8df0fdb25b040547ae8df8278e3e788959059249c4f2c83f91ff1dea3f6c8bd92d8237c46fc80a93c71eba41647cf124e225600009bb91ff20fe3f6c9e612d822f63bd08df13c7202a41647ae924e1f3c37e0895924c, 0x1de844ac8ea90151ebc41688dc8f9e279640bc8ff91d5225844ac80a91b9237e00007cf11ff279640bc8bd8f5d225846e480a912b237e47fc7cf000026f04b606fc117b23723d747af101523fe44ac0000f9e25b03bd47ed91be237245ec6fc0f5d23fe40548df912b25b03e787ed8fdc278eec448dc8000, 0x13b42a6846100000000288800008c400002948539000013242c780000b2612ac2c8800000000000927124e237e00007cf13771fb649307ed8f9e24984ddc6fc102f24983e788df937723aa493077a102f1f3c475482c9377202a3f7082c91d51f3c40bc77a11b920b240548ea800027963e788dc902f, 0x27c44cd89111096202a45787cf124c279413b423080000a9a000000000000a22000029c80000a52132400005930b1e12ac00000000b2245787cf101523aa46e484b139d2766415c8dc92f5202a45789e3907f27664cd884a8f9e27684ecc8ff9222202a457892713ca1fd6428483f93b4235649308af0f9e, 0x20ae4cd89e393b4212a3e7899292d8202a45789f11395214241fc927101522bc4f288ea856b00000000000054d0a7414e400005110000000026485290b260000255858f08c400008af0f9e202a46e48ff909627664cd882b93b323fe48887cf13cc23fe4c9480a915e2768493883f9336278e42547cf1057, 0x22520000000056b000014e8000054d0b28164c2648511000000002558529000011887cf11b9266c42589e39222278e42586fc13c720fe4ed07cf105725b045ec9e5939523aa4e74000056b0000000029c854d000011882ca05110992164c000052909560000000058f202a3e788dc91ff24444ecc99b13c7, 0x202a493c7cf107f276842589f11395276841fc80a924e249844a48d592d822bc40547cf139d23aa42849f1107f272a4e747cf10952766000000000000ad6000000005930a9a132400000000a2212ac00000000a523e788ff93c7212c4ed0992915e202a4e549da107f27c43e789ce90a127c441fc77a11d5, 0x8c20000255854d000014e87cf1095249e3e78927107f272a42589ce915e202a49307cf13b3000016480000593000015ac264800000001534255800008c214449f11096202a49389ce907f202a44a48ea859200000000000056b0b261650264854d0000000025585110a7411847cf11ff23fe3e78911115e, 0x9561648000000008c2164426480000b28164825580000a7215ac80a924c0b22000023084c90b24118800004ab0ad6000029c8f9e212c493880a924c21424e7483f93360000000029d059209921184000056b09560000000054d20fe3e7880a924e24984e5483f90962766164c000059200000000264856b, 0x2948000000012ac2ca04620b1e14e8255858f00000000000058f0956118800005910b1e14e82ca04ab0b2200000000f9e2498132429c80000b2212ac00000000b24405485080000992164429c8462])
]

private def c2Chunk_4 : List (Nat × Nat × Nat × List Nat) := [
  (5,35,55,[0x22e614442818000091a14bc0000000095615340000000096e15642c1058109fe1684000053909ce162429d0000093214ec0000504000000000be800000000000000016a000000000000000031000000000000000004c00000000000000000b6000000000000000018900000000000000002c800000000000, 0x23d449147d291731f6647a8807124524c23f208ff8fa5000014442468582000014bc25580000000153425b853a0b02156427f80000a72168427380000000162424c8000000014ec7e4120d23fe3f588dc902a23b83f2085b11dc205447a87d29173201c46e47eb12611f4a42d88dc900e248a3f209068fa5, 0x1fac49147d2900e205449147eb1173232c4364922902a24c23f207d291dc000012342888000000012ac2978581000012dc2a685390b0413fc2ac80000000139c2d080000a7412642c480000a063e948b992611f4a42d89068fc823fe3e9481511dc1fac46e48f511dc205446e47eb0fc8216c40388dc902a, 0x139c2ac8000000012642d0850300003e948cb11ff1f4a47707e411731f4a46588dc8fd623d43f20922900e248a40a89308fd622e6123400005820a2212ac2c080000a5e12dc29c853a0a9a13fc00000000ab2139c00000000b42126400005030b1248348ff8fc81f4a46588ee11b91f9047a88dc91ea, 0x248a49848f512451fac49849068fa50b0214ec25580000a72144425b8000000014bc27f85820000153427380000000156424c85030000168490691ff1f903e948cb11ff23b83e948dc91dc23723f208f50fa5237247a87eb12451f903e9429d853a0b0212ac28880000a7212dc29780000a0813fc2a68000, 0x932000029d055923b846e47e40fa523d446e48f50fa5248a3f587e411961f4a49848f512451f9049847d2920d20543f588b98fc8232c3e948ff853a095614ec0000000096e1444000000009fe14bc000000009ce1534000050309321564000058223fe47707e40fa5232c3f587e411731f4a46e48f50fc8, 0xa9a46587d291731f903e947eb124524c248349228fd61f903e948ff85890b04000025b853b0000000027f85110a740000273852f0a06000024c854d000016048f512451fac3f20906924524c23e948ff902a1fac46587d291dc09560000000053b096e0000000051109fe14102c1052f09ce0000281854d, 0x140c29d84e70b02000028884990a7200002978fd61f9045cc8cb11ff0b0412dc2c48000000013fc29d85040a06139c288858100001264297853900003f2092291731f9048347eb12611f4a47fc9308fd6232c3e948ee00000b1212dc00000000a7613fc00005040a22139c28180000a5e12640000581, 0x241a140c27f85a10a72000027385890000160824c853b000000007eb11960000168427f85030b021624273853a0a7214ec24c8000000014447eb119621b23f588ee05a10000000027f85890a061604273853b0b0414e424c8511000000008cb12611fac3f208ff9173232c3e948ee04b7000000002c484ff, 0x139c2ac8504000012642d0800000003f208ee00000ab2139c00005040b4212642c100000b123e9493092611f4a48347e4120d1f4a47fc86c8fc823fe3e948ee05590000000027385a10000000024c8589000000007e4120d09fe14e400005a109ce141029d058909320000000053b248a3e947e41261, 0x29780000a7212642c080000a9a000024c854d0b0214e87d291dc0000153424c8000000015642a680000a0812642ac853a00003e948ee04e7000000002ac8499000016082d08fa5241a3f2086c8fa5]),
  (5,35,77,[0x1234297856b0000000000004b10aa6169400004b80a00140825d800009c2160c0000000000013b42c784990a7600002808000000000000000000000000000000000000000000000000000000000000150000000000000191000000000000000000000000000000031600000000000000000000000000, 0x25f448f87f593e926583f3c99a8fa5240c4ecc84d0fd71f9e477099b0feb200e48888d910f523724dd49ba134927903f5c8d910f51f9e3e949c71222200e46e47eb91b223d448f896893351f6640548039250249840ac99a8feb26943e949bb93c924a0401c9a5909a1f9e4d287f593b32790144425c8000, 0x23504dd49cf115724444cd087a8fcf278e3fac9af91dc200e46e484d139e24984dd07d293351f6640548f5100722ae42689c7000026583e9425c8511000012342d304c9000015ac2d284b1000000002a984ba0a001408000000009c212ec0000583000013b400004990b1e000029d80001fd63e949bc134c, 0x200e455c9c711b221343f3c903139f235046f897c00000000123400004c90b4a14bc00004b10000000000004ba0aa61408000000009c200000000000097613b40000499097800002c780001f4a48f87f58fa525a24e387f5937326583f3c9b98feb1f4a4d2487a8fcf273a3fac7d29334273e42688ee0f73, 0x279246e49ba80001f4a4f208d913df1f9e4dd49e38feb269646a491111dc1fb243d47e7939e26963fac91f138e6ac2401c9ef91b2273c000087a937400004ddc99a8fd8202a4f1c8039374205a46c89c700001cc24d287f58fa51f6640549261157000048f884d0fd921304cb09030feb23b84e788f51374, 0x1fd63e948ee0fd80000123400004c90000000000004b1000015ac25e04ba097014000000000000000002d30000000013b400004990000000028080001f4a46fc99a93e9269400007f591aa273e4fa48d40fa52692426087a932c26923e9499b11dc6ac200007e78000266c3e9497d13c9737240b484d0000, 0x1fd6401c9af11b9205642688f5124c26be00009ee0fd876224d78803939e000040ac926135f27b83f3c0001251273a46e49cf100723d446c8815909a247c489c7e78fa5240c4dddab09015254c47a8803935f000048f884d000027d23fac7d28f7324443ecc80a924c26be401c91f133527d23f5c84d1227, 0x13b400004990000160c28084bc247c4cd47d293e926e63fac7d292d11fb04dcc9688fa5273a4d2496893b31fd63e949e40fd81f9e48189a48feb1f4a4cd07ec35616ba2e2049ce93490000000099a0fa500004d789030fcf279048887f58000279246e49e391dc236440ac84d139e213047a89261251, 0x24a43fac7d2922827924d788dc8fcf21ea4d2c7f591b91fb24d2c8f50fcf237a4dcc84c91ea24984d7c84d0fcf1f4a4e74803924c205a40ac9c712501fd63e947ec124c200e4e388d9133526e648187f5922223b8123400004c90000144400004b1000014bc000056b097014002810553000013840000000, 0x24984f708de8feb1fb04ecc9d911b224983f5c9c7109a1f9e43d47d29349240c489880391b2205a48f89f4909a1f9e3fac9e40fa5244414ec26480000b4c000028880000000000029784b80ad61408000000009c20000000000009da000024c8000000014042c1939d240c3e9499613e0240c4f207ec1222, 0x97014bc281056b000013840000553000013b400004990b4a00002808000273a4b447d29206265848187d2933624444cb07f58fa523b83f6087a92221fd63e949ba91b91f9e47709af0feb237246a49d90fd7237242687e791ea24983fac7d291b91fae4d2c8f50fcf21ea4e3891f134a205a40ac9d9109a, 0x1f4a4b447f58fa51fb04cd89290fa526ea42688ee13c723724ec89cf0fd726e83f3c87a923e237240ac8f5109a00003fac9ce900723d440ac7ec909a26944b44903137423644e387eb937327be3e9484b93e06ac247a88038000247c00007e78e621f4a488884c84c90a76000000000000962000000004ba, 0x266843d49960fa523b846a87f593c926ea398899610f51fd63e948dc934b26e847a8815938e237c42689b9900724984e38815937300004d287ec124c200e4cd491f0fd71fb24ecc91111dc0b1e000029d80000962000028884ba09701400281052f097815ac0000000000013b40000499000000002808000, 0x1f4a39889cf109a23724d7c7d2935f205649309f48fcf1fd647a8926102b247c46f89cf934d200e4cd497c134a0000425c9ef9222266a401c91f102b1fae3f3c7d291dc1fb000002c780000962000000004ba0a22140028105a6000014bc27085a5000000002a9849900000000280800026924f207d29336, 0x2768000000000002a980001fd63e949a5937421ea46e47e78feb269447a89260fcf21ea3e948039373273a4268903122227d248f87eb920621343e949a70000000012c425d853b000012e02800511000000002d284e10a5e15ac00004ed0932154c0000501000049409688feb1f4a4d789ef935e, 0x269646e47f58fa523d449307e7935f21343fac7d293e926e64d7c7e791ea21343fac7d2923e1fb049309f49373247c3f3c9cf909a1fd63e949f4902d247c4ecc9cf8fcf279042687f59222200e00009d9902b1fb2426499b1206213447707ec0000096200002c780000a76140028100000a2200002708000, 0x26e63f5c9ce91a9279039847f593e01f4a000091f139f1f9e426499b109a1fd639889cf134a27664d248df0fcf2668481884d0feb23b84cb02588000000000002c784b80a040000000000009c20000000000009da000024c80000a02000096892221f4a47707ec0feb1f4a4d2c8dc909a1fd646e49af93dc, 0x23544f2491f0fd727904cd87e7800021344d2c2c18000000012e825c058f0a76000025d84e100001444000000000001264000050100003e949a5909a23724f709ba0feb21ea49308dc909a1f4a4fa49b98fcf271c3fac87a934a247c4f708f5109a1f4a43d49d9939f271c3f3c9b9923e1f4a43d49a48000, 0x163c270853b0000000000004ed0a22000000005011fd643d48d40fa527be3f5c7e7935e1fd600002c184ba0970140028100000a76138400004bb000014442768499000014bc2b58fa5237242689ee0fd823723e9487a924c27b842687d290f51fb047a89b9934a247c3e9487a902d1fb200007e79336, 0x139f247c48f884c13341fd63e9484d1157266c3fac7d2909a1fb04f807308feb1f4a4e787ec04b80a001408000058300000000000058f000013b400004990000144425d909a26e64dcc84d10f51fd64d2891f10f51f9e4d247f5933421343f5c99a0fcf240c4dd484d00000974160c2800502, 0x9da000024c80000a7614048f5124c1f4a4e7c84d0feb1f4a48f884d1349247c3e9499a1099716200007f59336000042689e48fcf269a49487f58fa5278e481899a0f7323544d789e38fa500004ec9c0c80001f9e4f249ba8feb1cc43e9484d00000a0014080000000000013840000000000013b40000499, 0x932160c000050100004dd47d28feb273c46c89a6920624444f7090313b21f4a47708d90000000013842d28000000013b42c1849900000000280858f26683f607d2915721343fac7d291571fb04d787f58fa523524ec89ba939e1cc43e948ab909a0a0412f0000000009c200000000000, 0x4ed000000000000501000046c89e38feb1f4a4ec89a58feb1cc448889d912521fd646c895284e10000000025e000009da126400000000b0600007d293751fd63e948d913c722ae481897d139e1fd64dd08d911a926984d2c7d28f7323644e387e793741fd63e948ee1335236400002708000, 0xad61694280800009da000024c80000aa614047f591dc000013b425d8499000012f00000fa51fb03fac91111dc09760000276800009320000280800022ae3f600000553000013b425e04990b4c1404000139e26ec3e949d90fd81fd63e948d913dc22ae4d7c7d2938e266a48187f593dc236447709f48553, 0x14bc000052f000015ac0000499]),
  (5,35,95,[0x12342978000000013242b584bc000012c42a98000000000002708583000012ec276858f0000000000004990a760000000000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000c8800000000000000018b000000000000000000000000000000, 0x25f246e48d90feb237c49307d291dc244c405484d11bd200e3f3c87a91a81fd648f89030fb326ee46e480a909722ae49307e792f923643fac7d2922224503ecc8de92a6202a425c9bb11bf1f9e4d308d411aa25f049488dc91bd1f6647a89281015200e48f89a60fcf21ea48887d291dc244c14440000000, 0x126425e00000a7600008f512501f4a4be492612521f4a4dd88d5124c26ec3e9491f134c21ea46a07f5920625483e947e791a923643fac9bb922223b84d387e792a423503fac97c1226254c48189520fcf21ea46a07f58fa5237246f4803922724443f3c8df11b223723e948d491ea202a425c8ab9007, 0x240c48988dc91bd200e49307e7937621ea3fac9030fa524443ecc97d101524a046a89bb0fcf24504d308d412a426f04be09288fb3212e455c803923e254a3f3c8d90feb24443e948ee11be00001444000048d0000000029784c9000000002b584b1000000002a9800009c20000000058309da000025d858f, 0x1f4a46fc8d4123e26984ddc7f5934d24444d3087a91a81f4a47707e793781fd64be097d1226237c3f3c92891dc1f4a46e49a692a424444be07f591b91f4a46f48f512f9200e489c8d90feb23d449447d2924c25f042689130fcf21ea3fac8d4124c1f4a48f884b9015235247a87e791b2244e3fac91f0fa5, 0x235248187f59227254c48887d291be26f047709140fb323d44ddc953101524984d34730909a25a242608df8fcf240c4be48d48feb2444489c84c8fa523b846f89290000000012340000000000000000000000000000000000000000000002708000000000000000000000000000000499000000000000000, 0x1cc23e94903125126f04d348dc901521324a948f5109a23524be49260fcf237e489c9688feb1cc246f89030fa5269c426091111b925f44d3480a91ea269c4a9484d124c23524be47e792d11cc2489c7f59206254c42607d29222213249447d99377213247a880a934d269c493084d12a51cc24b447e79098, 0x23d43fac914125124983e94953137725a247709531098213446e49bc12271f9e47a88df91be1fd6493084c92511f4a4b449a71377202a4a948d491b921344be49bc11ea1f9e489c8df924c1fd646f897d12d11f4a4944730920625f440548dc92a5235242688f512f924a43f3c926122721323fac96891be, 0x237e4ddc8dc8fa523524d348f512221cc246f87e791dc213249447f591b924504ddc7d291ea2352426084d1227269c47707e791be24a446e47f59098245047a87d2937721324930953109a23b8489c84c8fcf237242608df8feb23d4494497d0fa524984ddc9a712f923b842689a7109823723f3c92911be, 0x245048889bc0feb240c42608df8fa524444a9497d1098240c3fac929134d24443e9484c92a523b848188d493771fd648888df934d1f4a477073092a51f9e49449bc12221fd64ddc73091dc1f4a4d3497d11b9269c3f3c91112511cc23fac8ee137723523e948dc934d254c46f89110fcf1cc249448ee0feb, 0x1f4a47708d40000091a00002888000000013242978000000012c42b580000000138400005530000000027685830000000024c80000b1e12ec25e1227249849308df92271f4a4be48df92d124a43e9496892f924504a949688fa5237e4be490312d124a44a947d2920624504be47f5934d24a448187d29098, 0x23723e948d491ea25f03f3c8dc8feb21ea46f47d2924c244e46c87e791ea1fd649449260fa5247c4898803909a1f9e49309280feb21ea3e9490312a523d4401c8d90fcf244e48f87f592061f4a488880a91bd269c49409290fcf26ec48a09a611aa254846a08de90152498401c84d13761f9e48187f590f5, 0x212e455c9a690152498401c8d912f91f9e3fac9110fa523b8425c24680000000000028884c90000000029784b1000012f02b584e100000000000055309da000000005830932000000000000b1e4be4903134c1f4a48889a692221f4a47707f592a4237e4be08d412a41fd643d47d291b9235049448ee0feb, 0x1f4a47709a60feb23544a90914109724444ddc7f591dc1f4a46e484b91b2237c3f3c8dc8feb23d44ddc7d2900725f042687e791ea1fd646f487a923e237246a480391b21f9e49308df0feb1f4a481880a922623d4401c84d0fcf24a048f887a8fa52444489880a92a6237a46a89280fcf237e4be89a6134e, 0x202a48989a711bd24a43f3c928122826ec4a9884b937823d4489880a924c200e42689280fcf240c3fac87a8fa523b84a9029d800000000000264851100000000258852f00000000270856b0000000000004ed0aa6000000004990b0600000000000247c425c7d29376240c48189528fa524443fac9a610f5, 0x26f03fac9a611bf212e4be8911134c1fd643d47d291b925f03f3c92891dc1fd646e47d2909723d442689520fcf23723fac87a92261f4a4930803922723643f3c8f50feb24a249307d2923e23724be0803909a1f9e49308de8feb21ea3e949031015254a47a880391b21f9e46a491f0feb240c3e9491112fa, 0x237c3fac7d2920625f047a8803909a1f9e46f491f10f51f4a488880a92a6244c4de08de8fcf237e46a884b934e269812ec29d800009920000000051109620000000052f09c212f0000056b000013b400000000aa6126400000000b06000091f12501f4a425c90310f526ec3e949110feb235248887d291dc, 0x26480000000000000000000000000000000000000000000004ed00000000000000000000000000000024a0481884b8fa524444dd887a8fa523b83fac929109724504a909bb8feb23b83e948dc91a9237c3f3c8dc8feb23d4425c7d292a421343f3c8f50feb244c43d491f12f9200e46c87e7924c, 0x1f4a4a989bb922223d44a9897c900724984de0913909a247c39848df0feb25a24be89288fa524444d3884c1015254a4a98926100725f2398491f109a244e46fc9688feb213046a49110fa524a242648ee12fa202a49309528e61200e48f897c909921344b4484c12281fd648888df11a91f4a47709289378, 0x269a48f88dc9099213042688f5125224a23fac926122826ee3e9491f12a6269a401c91391a923d442688df125224983fac9289099247c3e949bb8e6125a2426480391ea244e46a484d124c237c46fc7f5923e24a239847d292d126ee4d3897c91ea200e4d38913924c213446a48df123e1fd6398492892d1, 0x269a46fc7d291b9254a46a49bb91dc1fd642649a691b91f4a48a095291ea23b84de09bb8feb237246fc9a68fa523d44be8952909a24a242648dc8feb26ee46fc8f50fa521304be8926134e213446e492892521fd647a884c12281f4a49309a692a6237c46e484d1378213047a87f591bf26ee49307d29099, 0x24443e949a600000992000029d84bb000012c42888000000013842978000097813b4000056b0000000024c85530000000091392d125a246fc9138fa525f246fc91112521f4a488884c1099213048887d291bf25f2477091111a9254a3e948ee0e6125f23fac9a68e6123b83e9495291a9237239847f591dc, 0x9c20000000052f09da000000000000ad6126400000000aa63e9487a92221f4a47709bb1252269848a08ee0feb23723e949528fcf21343fac8f512f821ea46e47e791ea1fd64ddc7d2923e200e47a87e7909a244c48f87d290f525f046a091313781f9e46fc92812fa26ec40549261007247c46f484d0feb, 0x3e9487a9376237e4d308ee0fa5237246a47f591b91f4a4a9087a91b91fd647a89a68fa524983f3c84d0feb25f049307d290f5200e49307e7922621343fac9030fa525f046a084b8fcf24a446f48d5125026ec46c8803923e212e3f3c9030feb244447709bb84c900000000000053b096212ec0000511, 0x1f4a4770929137624503fac8dc8fa5254a42687f591ea254843d48f50fcf21344be091f0fa5200e49307e791be1fd6481891111aa212e46a07e791bf237a49409a7124c200e48f88d4109a1fd63e9487a93760b1e00000000000096214ec00004bb09c21444000000009da14bc25e0000000012642b58000, 0x237e4dd87d291b925f246e47d2934c21ea42687f592a424983e947e7924c23523fac91f120624983f3c8d4109a1fd63e9487a934e25f03f3c8d41226237a4a989281007247c489c7e7920624443e948ee11a90000163c00004b10000000029d84e1000012ec28884ed00000000297800009320000000056b, 0xa7613b400000000a22126425d8000097814bc92811bf1f4a46e49bb0feb213446a07d291ea1fd64d3492611571f9e49309520feb1f4a48189260fcf24a248f89030fa522ae4a909a70fcf25f048988d411bd254c12f025880000b1e000000004e10a76000000004ed0a2212ec0000499000014bc0000000, 0x247c3fac9030fa522ae3f3c95211aa25f048a091311a80b0612f0000000009c2163c000000009da14ec000000009321444000000009764a948ab934c1f4a48f88d4923e1f4a455c9520feb21343e949110fcf25f046fc91311a8237a46f89030feb24443e948ab91a90962000000000000b1e13840000000, 0x254a3e948ab937621343e9491f13771fd648f87d29157269848f87f5909a1f4a48887e79378254846fc97c12fa212e46f87e792061fd648887d29157212e00002c1800009c20000000058f09da0000000053b09320000000051100004be48ab93761f4a49309a6924c1f4a455c9a60feb21343e949031251, 0x25f44ddc91f0feb1cc24d34903109a23524a94911123e1cc24ddc7f59206237e4d3484d122223524a947e7925126f048187f59377237e488884d134d25f44b449a70fcf240c49449290feb24444ddc914109a25a2426084c80000000138400000000000000000000000000000000000000000000092811ea, 0x1f9e48187f592221f4a4268913000009c200002c18000000013b42c780000000126429d80000000489c8f511ea237e489c84d12f9237e4930929109a24984be491412a5249842688df9098247c49309291098213448f884c92f91fd64d348d4923e21344a94730920626f03fac91f134d1cc2426890312a5, 0x1fd648887d2909a25f0154c0000000000013b42c18000000012642c7800000003e9484d11571f4a481884b9252254848a09030feb22ae3e9495284e10000000025e058309da0000000058f09320000000053b1f4a42688ab8fa5247c3fac91f0fa5213448f87f591571f4a48889a611aa212e46fc97c12fa, 0x269813b425d80000000154c24c80000000160c9030fa526ec49488d50feb24444770952000009da00002a98000097812642c1800000003e949031252269848a07f591571f4a4a940000553000013b425e00000b06126400000000b1e3e9491f123e1f4a42687f591571f4a48889bc134c237e4a908d51206, 0x52f00004770928052f0000000000011dc244e12640000000000015ac84b91bf1f4a47709bb0000093200002b58000000046c897c80000ad6000024c80000976154c911134c0ad6000000004bb0932154c25e00001f4a48889bb11bf]),
  (5,35,115,[0xa220000000048d0a5e14e8000058109fe1684281853909ce16240000000095615340000000096e15640000504093214ec2c10000000000000c4800000000000000016b00000000000000002fa00000000000000005a80000000000000000b20000000000000000000000000000000000026000000000000, 0x22fc47700000511091a00002c0852f000013fc28185390b42139c00000000b1212ac2c100000a9a12dc00000000ab2126429d00000a7640a892290b61f4a498480712611f4a4770922902a23b83e948dc9082237a4168895122822fc3ecc8cb0fc8241a40388b9932223723f5886c8fc823fe403800011dc, 0x21b24038922902a22fe000024685110a72140c27f80000a5e141000004e70b42000000004ab0b12000000004b70a9a000000004990ab200002c111ff248a40a87d29261201c40a88ee0fa524c242d881511b923d4416084211bd237e00008bf11b921b23f2090690b6205400007d98fd6232c3f208071173, 0x91a14e4281851109fe000000000000a5e139c00000000b4212ac00005820b1212dc00000000a9a1264282053a0ab23e9492290b61f4a498481512611f4a4770930902a216c3e948dc900e23b840a88dc8fa523d4436480711b9205442d87d2920d2644489884211bd237e44a8000117e23d43f589068fc8, 0x4c8891311bf000044a88f50fc822e640388151245225414ec281800009fe14442c100000a08139c2978000000012ac2d0853a000012dc2c48000000012642a680000b0247707d2902a216c47a88dc902a1f4a483480711ea216c3e948ff922620b448a0895000022fc45cc807102a23fe3e94922917e, 0x1f4a47fc0001322244c48a08de9082225445cc807120d205447fc7d29245225448347e41173201c49148151261237c3e94000053b09fe14e800005110000139c00000000a5e12ac00000000b4212dc00000000b12126400005810a9a3e9493092611f4a47708ee102a23723e9480711b9205442d8906b8d9, 0x205442d88dc91ea1f4a47fc0001180210446f482c1173241a40a89228fa521063f587e410d92054498484110b6000013fc29d80000b04139c000051100000000255852f000014e825b85a10b02000024c85890a7200007d291dc23b83e948dc902a216c3e948f511b9205447a87d2920d201c47a881510b6, 0xab2000000004e70a7600000000000095614440000581096e14bc2c1053909321684000050420543e948dc91ea241a40388150fa5216c0000896122620b046f48b991ff248a40a8930905909fe000029d053b09ce141000000000a2212ac00000000a5e12dc2c080000b42126429c80000b1247708dc900e, 0xab2160400004ab000014ec29c8000096e14440000582093214bc000050321b240a8841112c244c3f208ff926120b200002ac84e70b04141029d8000095600002c08511096e14e829c852f0932000000005a123d447fc8c01226264440387d290b6237a48349228fa5210649847e4102a24c241607d290b6, 0x716242108df80000000483486c8fa5248a45fc2a6853a0a7212ac2ac80000000000025b853b0000000024c85110a06000086c91ff20b448a000004e70b0216082ac84ab0a720000000053b096e000029d051109320000281852f21b2483482c11bf0000483486c8fa5244c47fc922902a237a3e9400004e7, 0xb0414ec8cb0fa522fc4168914102a23fe436489591ff20543e9400012610a7412ac2a68000000012dc00005590000140c24c853b0000000086c91ff20b448a0000102a1f4a465800011ff21b23e9489592610a72153425580000000156400004b70000000029d84990a06000028890d9241a40a87d29196, 0x2a6912a22e6140c25b85890000000024c80000a9a160429d132222fc3e94922917e0a08162425b8503000015340000499000000002ac9322245040a87d2917e0b12160800004b70a9a140c00000000932156429d00001f4a0000922932321b212ac28200000a9a12dc00000000a06156424c8000, 0x29780000000126400000000b423e948ee0000093216840000000244e498493091bf244e3e9400011bf23b84c8c7d291dc000048a000000000000000000000000b02168424c80000a72162400010821f4a168400005810932162400000000a723e948411261264445cc25b80000000162424c8581]),
  (5,35,145,[0xa2200000000581091a14bc000053909ce16240000000000000002818000000015b02c10000095615340000000096e156429d0000000000000b6800000000000000018900000000000000002d600000000000000005900000000000000000b50000000000000000188000000000000000000000000000000, 0x266845cc8bd931f234a46e48de934a2692420099a0fa526bc483497a931f23b840389af0fa524a03d2492290b6266846e48d2920d26403ad88ff91dc23724d7885b117b23fe4bd88d292231f4a420882c1250000042d88df93aa25da4c88895117e237248347e411ff22e642d8976917b210040387d29226, 0x201c4d8884a8fa526be46e47e413b6216c45ec97b1223234a425482c11bd24a0494885b13aa24504bb4991117e0b021444000048d000014e429784e70b0400002c480000a06000000000000a7400002b604ab000014102a684b7000000002ac91ff244640387d2922827544d2884a934925da40389228fa5, 0x22f64d2885b11a5248a3e948ee108200001234000051100000000273852f0000140c000058900000000000000000001608255856c0a08000025b854d0b0214e89118fa5201c4694922934a2100425499a117b25ea4c7c91311b925ea49148ee0fa526bc46f49a490b621004d787d2920d22fc4c7c8b991b9, 0x2b604b70b0200002a692f520b242009af11b9201c46e48950f4823b83e9484a9082241a42d89b0920d1f4a42549af91b9201c42009af91ff1f4a4ea89b090b62640469480712231d6c42548b99320216c4ea88d2900e26943e9492291bd24a44ea885b112c24504bb482d112a21043f2083f92f6, 0x23b846e480710801f4a4d7c8ff907f216c45fc906935f1f4a42549d50fc826be47fc99010b6234a40388400eb6787248988de8000275446fc85b000021084bb4895120d22e64c8083f92f626944694807134923b844a824680000000000028884e70a08140c2978000000000002c48000000014e800004ab, 0x24a4494085b122800004bb484110581f904ea8990107f2694469485b100e1e9049148ee10580ab20000000000009ce14442818000000014bc0000000000016240000000095600000000581096e15b0000053924a4491497692f5210649148ee0fa5212a42d8840135e237244a899a100e237248a09068ef4, 0xb04160400004b7000014e42b612ed25ea49148ee1095201c3e9498f91b9216c42008dc8ef4212a47708dc90801f4a48349af935e201c46fc9068fa51d6c47fc83f90b6241a4d7c8400fa5275442548dc920d216c40388ff93aa1f4a488c9a5117323fe41fc99011a52694403889593491f4a48988de93aa, 0x96e0000000000023b84200807131f241a42d88dc935f212a46e485b0fa523fe4ea8842125223fe3e9475b122320fe48349d510801f4a4d2884a9226275446fc92810b621040000976917321284bd88d29349201c491499a12510000156400004e70a0614102888000000000002978000000000002c484ab, 0x97b11a61f4a4914976900e216c4bd47d2907f225646e485b108026c446e498f900e1f4a46988dc931f20fe48348ff934a244642509af920d20fe42d87d29080269245f899113aa244c46f485b125020b04bb428184e700001564282053a000014440000000000014bc2c080000956162429c8000, 0x4bd480711b920fe420098f935f1f4a469884a120d24464d248d3120d212842d87d29080266845f89d5100e1d6c3e9492291a6275445f88de90b624a04168976918020b447fc8df9334248a3e949af11dc0000139c0000000000015640000000000014440000581000014bc25585390b04162425b8504, 0xa9a0000000053a0b02156400000000a7214442558000000014bc25b80000a0816247d291dc2372403885b135f20fe4ea884013aa21284d2885b0fa520b445f884111bd216c4bb48ff934a212840387a411a62256153400000000a0800002ac85820b02000028880000a7212ac297853a000012dc2c48000, 0x225449489131322216c3ad499a107f26bc3e9497693492128403892291a624a045f000000000000153429c858200001564000000009561444000053a096e14bc28200001f4a483480710b61f4a41fc9a510b6210042509a4907f216c3e948bf1058244c46f485b12ed234a4c80929124526bc46000000000, 0xa2216082820fa5216c48347d291ff201c47fc7d290b623fe40389118fa522f842509a4907f266842d89af112a000045f88df9226264442d875a933421284d7883f8f481f4a4bb40000539000014e82a68000000000002ac84ab0000000028884b700000000297900e216c48347d2922321284d2485b1334, 0x26684d7883f93b5000046fc8bf1084216c14102b6000000001608000054d095600000000559096e14e800005111f4a488c83f8fa5216c4cd083f935e216c40388d30fa5248a4d88929117e2450489885b1322212840389228fa522f842d88de856c0000000000000000a9a000000004ab0ab2000000004b7, 0x1de842509af91732754000000000000b0415b025580000000153425b80000a0615647d2917321283e9483f900e22f83e948b98000225446fc8bf108426bc4250895107f26be45cc928900e248a3e948ee122622e6000000000000ad8000000004ab0a9a000000004b70ab2000028191ff216c40387d2917c, 0x15b08c013aa0a7412ac00000000b02140c25b856c0a720000841112a22e64c809d50fa522e644a883f8000000000002558000000015b025b85030b0215347d29173237e44a8841117c264045cc9d500000a74000000004ab0ad8000000004b70a9a140c2c08fa522e649488951228201c49147d2917e, 0x52f00004770928052f0000000000011dc244e12dc00000000000162492811bf0b0412dc0000589000000008df924527544c8800005390b12000025b8000000000008bd922720b000009d505890a06000029c84b700000000000112c275412ac2c080000a06000025b8539]),
  (5,55,115,[0xa22000000000000000164c00004870a52000029c84e70b12000000004ab0a9a0000230849f0a82118800000000b240000000000000000000000000000000000000015500000000000000000fa00000000000000005a80000000000000000c5000000000000000018c000000000000000026000000000000, 0x2372475482c0fc822f641fc7cf10ee272a3ee8817112b26683f208d38f9e235647fc8af10a1254646e48de92d8234e3f6897a9129266845788508fba276841fc99b0f5d21dc4e748ea92a326ee45789da0fba23e240388ff91ab26424be09f111b9237a4ed08af10a11f9047fc8070f9e21dc4c9489491be, 0x27c400009ca8fba23e247fc80711ab21dc4c9499a00000a2200002c980000000121c00005390a52139c23100000b1212ac00004610a9a127c00000000a82000029d05940b24000092793cb272a4b607ae92d820b247c499b11ff1fb43e788d590ee201c44a8922939d1f3c44a49228000201c469c8ea9334, 0x9d99376225249147ed11ab21dc4f888df13e21f3c46ac8dc905822f646e48070f9e21dc42848dc917b25f24b608d592f527944ed07e4117b23e23e789228df822bc3ee89ca909620fe4ecc87711d5, 0x1ebc3d747cf124520b246f887711d526f037e48af13771bf04e54850902f20604b607e40fdc1de847fc807112b20b249147cf0f5d0000475487711be1fb64c947af115e272a4ddc6fc10a125b040bc9bc0fc823fe3bd482c900e248a44ac9e58f9e23aa3d747ed90ee264a46f80000000000000000000000, 0x237c44b08ff90ee279837e0922b6711fb642848dc8df927963f209ca912b0000403896c0f5d1ebc3e788ff91be000043b89228ef520b240bc8dc90a11de800009ca8fc8279644ac96c100e237e3d748ff8f9e225846f892290ee20b241688ea91b9225840bc85093951de841687e412d8279644ac80711ff, 0x26f040388dc91be1fb63e789ca8df9225843b896c13771de844ac9928fc820603d748dc900e1fb646f89ca8f9e1bf03f7096c10ee00004ddc8ffbaa9264a00008958fc823723f6c7ae900e272a46fc8df0f9e25b037e000010ee23fe40c09bb90a100003f6c8dc8fc822564de09ca900e1eba46fc96c0f9e, 0x2372e2a4818100e23aa000077a0f9e264a4ddc82c90ee237240bc00011be23aa40389bc0000264a3e7882c9377237243b89e5902f272a47546fc11be201c4c9482c93cc1f3c46e477a137721dc4e547ed902f1f903d7482c9325201c46f86fc11b91f3c41687ed939521dc4ddc77a12d820b23f209928f5d, 0x22563f6c82d11ff21dc3f6c895924523fe3f6c00010ee248a37e08958f9e205e000092290ee1dea3d788ea93781f3c491481791bf21dc4754000112c26ee49147cf0000205e47548770f5e1bf24c9492293cb26ee3e788ea91bf205e43b8992912c000040387ee0ef423aa3e789bb93cb264a43b88179059, 0x1f3c493c99b117b276840388d58f9e23e247fc99291b9234e46f88d592d826ee4dd882b8fba266c42589d9907f1eba4f888ea85930000144429c853a090e0000000000009ce14a42308000095616240000000093e15340000462000015042ca00001eba4b6096c10591eba43b889591bf23fe37e087711ff, 0x23563e788771245214245ec7e411f1201c47fc97a93e221dc4cd87dd10a1276642589ce91d51eba4cd087700000a72000028884870000000000004e708c2118829484ab000000002c4849f000000002a68000000014e82a091ff273a3e7889490ee23564f8899092fa201c46ac9bb93b421dc3f208d391b9, 0x225445ec99b0fc823e240387cf124526ec47542c904620000121c288800008c2139c0000000000012ac294853a0000127c2c48000000000002a680000b2843b86fc12f527c447548ea9129266843b87cf133422524c948dc91a723724a8c8d58df8225246e48d3900e20fe3e788f88ef51f904e548d3900e, 0x1f744ecc7e411ff201c46ac83f91d500001648243853a08c2144427380000b2800002558000000014a424f80000000162400004620000153492293e227c43d7887711d526684c8481791ab27683e788dc92a3201c46ac8dc8f9e249e43b899291b923564a8c89491bd25b03f208d39096201c47c48ff939d, 0x20fe47c497d11ab201c47c48ff92d827c44ecc8d5900e1f3c41fc922915e08c4121c2c900000000139c2888594000012ac00000000a74127c2948000000000002c485390b264bd499a11d51ebc43b87cf13b4264a46e483f912923724e5487711ab237244a49518fdb1de846e48d5907f1f3c47c49d992d8, 0x23724c948af0ef4266c493c9519336249e4a8c97c115e22523e788f8902e273a47fc9d991f11f3c41fc8ff92d822bc4e748d5900e212c49147cf11d525ea121c000053a0b24139c00000000a2212ac00000000000127c00000000a52000029c85930b124ed08af139523724c948dc932520b245788948f9e, 0x9ce00000000592095600000000511093e14e829c80000000164c000052920fe45789bb11b9264a3e7899b115e20b442848948f9e237e47fc7e4139d23fe42587cf115e23e246ac80712d8248a4ed09bb854100000000273859200001650255851108c4000024f8000000014e400005290b2600009ca915e, 0x22bc41fc9d9900e25463d788ff91f121424f887cf11d51f903bd489490a1272a41fc00004e70a82000000004ab0b2414e4231049f0a2200002c9800000001184000115e23723e789d9907f212c37e095191ff201c4e7484b12d822bc42848948f5d248a4cd08ea8fc827c442847cf11d525ea45780000541, 0x14449d9907f1f3c45789f110a11f3c4578922854d0a7414e425585410000000024f85920b2611840000511000000008dc907f212c45789ce93251f3c45788ff92a3201c3d7892293b420ae47fc99a0f9e22bc44ac27380000000150425585390000164824f80000b26144400004610000000083f91b9, 0x93e153400000000000150429d0000212c4cd08ff92a3276812ac23085930a9a127c00004620a82000000000000b2442589f113e223e245ec8f89325266847fc29d04ab0a9a11842c9849f0a82000000000000b240000000139d20fe42847cf115e0a72153425580000b28150424f859308c216480000000, 0xa72428499b13362142469c24f85940000162400000000000153485091a725464cd88ea91d522f64ecc8508000093e1624000000000001534000053a276842589519245272a42849ca917b23aa3e788ea933625b045ec0000589093e0000000054d000000000000541264a4ed0850917b248a16242c98594, 0x8c2415c9f10000000000002949057235600000000529000011882ca05290000000029c8589234e42842948000000000002c48462])
]

private def c2Chunk_5 : List (Nat × Nat × Nat × List Nat) := [
  (5,55,125,[0xa220000000058109fe16840000000090e14a4000000009c2160c00000000962154c2b78461093e15042310000096e15640000000000000000b5800000000000000012e000000000000000030400000000000000004bc0000000000000000af8000000000000000188000000000000000000000000000000, 0x8c2154c24f80000000150425b80000000156481511f1200e45b07cf123e200e42bc8dc8fcf23aa401c815120d21c03f3c930920d205447c47dd119d1f9e3e788f8902a240c49847dd10e0215e3e78903102a247c42088de934e27404a907ed134c254c45f88dc8fd6241a481880390af1f3c47548150000, 0x90e1684000000009c214a4230856f0962160c0000582093e154c0000462096e15042c0800020544818903102a247c401c8b60f9e24c23f3c930900722d840a88dc8fba21c03f3c857923e210846f4953102e1fb44d388bf05810a22000027f80000ae016842438582000014a427084620000160c258856f, 0x23e245b0803902a24c23f6c27f8000000000002888487000016082d084e108c215bc29484b1000000002c1849f0ae000002a984b70b0200002a0923e20543f3c8dc90af24c2401c7cf12061f7443808f8902a247c00009530fda25484e809a60fd623e243807cf10af2054420800004ff000014442b80000, 0x2372401c93091b9205448348dc8fcf200e47c47cf10af210840c08de8fdc205c0000952055908c400002b804870a22000023084e10b4215bc00004b10a520000000049f0b0600002c084b70aa600000000f9e2054475493091b9237245b08f88f9e1f743f3c803920623aa00008de902e237e42089a6119d, 0x12c42d085810000127c2948570000012dc2c18000000049849069007205447c490692061f3c42bc7ed11bf205c42089520fba200e48f87cf1261274000002ac8000090e0000230851109c215bc00005a1096200000000529093e16082c08583096e11880000553215e40a87cf11d524c247547cf102a, 0x240c48f89531082237a40b89a704870ae000002b7855909c2000000005110962160400005a1093e00002c10529096e00002310583205442bc7cf12612054401c8700f9e205446e4803920d23e248188b60fcf23e2481891f102a22fc4d388c011bd205c42109530462090e00002ac80000ade13842888000, 0x8de902e0ae0150400004e1000016042ac84b100000000288849f000000002d084b700000000294926120543e788dc920d1f9e47c49030f9e274045f800011bf254c15042b78000000013842ac85820b0212c428884620000127c2d080000ae012dc2948000000046e485790e023e240a88038f9e, 0x16848dc919d241a47c481511f1240c3e78815134c22fc4e800000fda1f9e401c91f10e024c23f6800004e1000015040000582096215640000462093e14440000000096e16842308000205446e48dc902a215e3e78906902a23e243807cf11f1205442bc8f8900721c03e7891f102a729242088bf0fdc, 0x240c3e78870102a24c246f42a980000000000025885410000000024f85590000118425b85110b040000906919d1f3c40a890311f1240c40a88ce90071f3c438081511d5269845f89d000001fb446f4903123e1f3c4754815119d254a138400000000000150425880000000156424f80000000144425b8461, 0x11882a084b7000000002ac902a21c04d308df917e1f3c47548150000000012c4000055308c2000024f85410000000025b85590ae016089a613a0247c40a895280000aa6000025885820000150424f846208c2156425b80000ae014447cf119d23e240a891f1007247c40a88ce92a622fc3f688c0134e, 0xb06160400004b70aa600002b7902a21c04a90841134c233a40a8930934d0000160c000049f000000002a984b7000016042a0902a21c0467481511d5254846fc9a610821f3c475481510e02104160c00000000000127c2a98000000012dc2a080000b02467481512a41fb800002588461000016082a9849f, 0x23085a100001684000000008c2498481704b70000000000005290ade12dc0000529000011888151083000014a400004b70ade00002c18fdc000014a42c10000000012dc2c1856f000046fc952049f0b0200000000583096e00002b7855321044a908ea902a2698000024f8000]),
  (5,55,145,[0xa22164c00000000b4400000000539090e14a40000000099215ac000000009da163c00004610956153423100000000164429d0594000000000aa800000000000000012e00000000000000000fa00000000000000004bc0000000000000000b50000000000000000000000000000000000031800000000000, 0x8c2163c2558000000015340000000000016449e6122227663e788d5917b23aa4f8887713741fd646e496c11ab225049887cf1055266a43b899293ca00003f6889512fa26ec4f288dc8feb23fe3e78926139d25f03f209ca9056278e4f2c9ce9055235643b89ca8fc823fe3fac9260f9e244446f88d59374, 0x235643b880a926227c43fac8dc907f202a44a08dc8feb21dc4be88171325279446f49bc137623723f209e5107f202a48889d992f8272a4f287e4133520fe4ecc82a91ab21dc4b6089393351f9047fc7cf11d5225446ac9f100000a22000000005390b4400002438000000014a426484620b2815ac276853a, 0x202a47fc7f5924c23564a88895115e266a3f209e3907f273a41589e59374235641549f110a1279447fc80a924c1fd63e788ea92f827c441548af0000000014440000000090e00002d10000000013242948461000013b42b58000000012ac2c7800008c400002a680000b264f1c87713cc23564e74926139d, 0x1688264846108c414a427680000a7415ac25580000000163c00000000b2615349e613b3244446ac8ea8f9e26e84bd48af11d5279849889ca91b920fe45ec8dc8f9e249c4f1c80a93951fd649387cf11ab22bc4be89928fda237a4f28000112a26f046e4894107f1fd647fc7cf13b324444dd87e41335, 0xb1e164c29c922222bc4a889ba115e1f3c4f888d593cb237245ec7f5905623fe3f68992902e00004f288951015266a45ec7f58f9e22bc44a89271128202a47fc926137426ec47547e413c723fe40547f591ab237c4bd48af13c71f904f289ce93b3279646ac9f11055272a000000000000a22121c0000000, 0x992000000005a209da0000000052909560000000056b0000164c29c858f22bc47549f112f522bc46ac9311395237237e08dc8f9e249c4f1c992905a205c46fc8de9030278e40548ff8feb249846ac000059108c4000024385110a74000023084c90b4400002ca04ed0a52000000004ab0ad600000000000, 0x9da16880000000095614a429c8593000015ac000000022bc41549ca93cb22bc46ac8dc933520aa4cd47cf11ab25b045789e610561f3c47fc9ce924c73024c94000102e1fb846f482c000022f647fc7f5924c1f3c48889ba1058273a40549260feb24443e788d591be22bc00002c88487000011842888000, 0x164426480000000000028884ed0b2800002d104ab0a72164c2948000000011882b593ca27c43e78931115e23563e7899a91271fd646e48d5939d23fe46e47f593c722bc4b6092612f826f04c948171058237a4be88bd9015273a46ac7cf115e27984f2823104870b22000029d04c9000014440000000, 0x202a47fc9d98feb279840b88ea90a1202a4f3092611d500004e54931054d0000000026485910000000000004ed0a22118829c84ab0b44164c00000000a52000000011b922bc41fc8d593b320b44c9481711bd1fd64e748af122226ee47fc77a0f9e27c444ac8ea9015276646ac8af102e2544449c2438000, 0x25ea46e49e3907f1f3c45788ff905825f04c948df902e1fd646ac9d98f9e244440b880a924c26e83fac8af0000254400002a684c90a7400002c8800009da000029c85110956164c00005a2000000000000529272a4f289511127266a3fac8d5939d1f3c4de097c132520b04be89270feb235647fc91111bd, 0x2794449c9d991ff26ec4c9497c0fda22bc4dd092612d825f2132429c853a0a9a13b400000000b2616442558000000014440000461000016888dc939d26ec4c948df8feb22bc49307ed1015235648888de9335000013242a68539000013b400005910b28164c2558511000014e800005a208c2000099a93ca, 0xb2200000000fda264a3e789f112f91fd64e5482c93cc0000163c27685930000153400004ab08c411842c880000a740000288939d20ac41fc9d993ca27944dd899292f81fd645789f1122226ee42847f5915e1f3c3f68931058f00000000276854d0b2600002ca04ab0b22000023080000a220000000139d, 0x25b044a88ea856b0a740000255858f0000000000000000a9a000000011bf264a48889e512f809da1184000058f0956165000004620a9a0000000053a0b2241fc9ba137423fe44a08ff93cb27c449308950000264a4dd89e50f9e24984f289ca922225f0164c276858f08c2000025580000a9a00000000000, 0x15ac0000539000000002c793cb264a4cd482c117b0a7412ac2b5859400000000000058f0a7200009ca907f237e44a89929222266a44a09bb0f9e23aa4f1c9e51262000015ac25580000b28163c0000000000000002a693e220fe4f2c9261395000044a89928fdc24984e54894122226ec3e789111335, 0xa5242849e60000000014a40000462205e47548ea93cb205e42847ae91bf25b0000085092d81eba40c00000000000000000000000205e4754992939d279614e42948000000000002b58000278e4c94850905822f614a40000539000015ac231000000004f2c99293c720b045ec8ea92f9273a45ec2558000, 0x2d1000008c200002ca0000]),
  (5,65,77,[0xa02169424684b10aa614080000000000000000000000097412e027085830a7612e4000000000000000276858f00000000000018b000000000000000000000000a80000000000000000000000000000000000000000000000000032200000000000000000000000000000000000000000, 0x20563f3c8dc91bd1fd64dd88ee122626be40ac8de924c26ec3fac84c109a200e46e47ec902b1f9e46c87d291a820583ecc84d1007249847a89688fcf23643e948d4120623723ecc84d100725a248f88158fcf23643e947f591dc1fb049307d9909a247c4d309e4102b1f9e46c88ee0feb26be1444264856b, 0x205a40ac90311dc24a4132428880000ad61694000050100001234000052f0a04154c2d300000000000000004ba097013840000499097214ec25d8000000012f00000feb247c48f87f593c823643e949a492061f9e46c87d293e9266840ac7e791b21f4a3fac9e3920627d23f3c8d913c71fd646f49f491dc, 0xa76000025d84ed271c4b447d293dc26e64dcc8d48fa5273a4e7c7e7939e266c4dd09a4902b1f9e4cd07f59335237c47709961375266a3fac9d9909a26684dd481590f527644e388f50fb324444dd09e4938e1f4a43d49688feb1fb046e484d134b20563f3c9e40fa5273e3fac8dc8fd822ae47a8952934c, 0x273a43d49110feb25f048888dc92f823644ddc87a9228213449309af13b225f23e949688feb1f66401c9c711ea205a46c87e7920623b8455c7d9909a247c42609ee137323b84cb07f5858f00001444000056b0a02000024680000962140829784bc0aa600000000000097412e02708000093200002c18000, 0x1fd64dd87d9934a23d4426895293491f9e4e787d2934a1f66401c7ec92d1236440ac7e7920624440000000058f0a021444246856b0962140028100000000000029780000aa612e027080000932000025c8000000000002c184ed0a764dcc9a4934927d23fac00011aa266c4dd47e78fa526684f1c00011b2, 0x27d249407d2902c09760000280858f091a1444258856b0a04000000000000b4c000029784b809c2000024c8000097200002d28000000013b42c193e91fd63dc89030feb000043d499b0feb26683e9481610f5237240ac7e78fa5237243d47f59374205648988df935e212e46f48d912221f9e3e94816134a, 0x97612342c784b10a2214082b580000000000000004ba0970138400004990b4a12e4000000000000000276800024a04d7c90310f51fd6477099b13c71fd63f3c996122223724930816902b1f4a49309d90feb266a48889e4934b271c4f208de93b3236440ac9c7134a21ea4dd87f58fb300003f6484d1373, 0xaa600000000000000013b400010f51fd600009ef939d26be43d47f593341f4a40b09ba000021ea4dd07e78fa5212e46e487ab561000040ac7310fa526bc000084c932c24443f3c9af0fa526943fac9ef109a237249308158fcf205843d49ee0feb1fb03ecc803923e27b846c88158fcf240c47700000501, 0x6ba240b49e48fa526964930000000026583f3c9a58fa5271c4d289e4000023644e38816902b1f9e3e948f5139f21ea401c8d50000236442689b9902b26ee40b09030fb323d43f6491f137321344fa484c0fa523b83fac2808000091a0000258858f0a041444000056b0000000025d04b809c2000024c8000, 0x1f4a48f87f590071fb247a89cf9097205648188ee0fb3200e48f88d9139e25a247709ba0feb0000123400004b10a0014082c780000a2200002d284ba097013840000499000014bc00005530b4c0000000000000004cd89ee8feb26ea481887a8feb26e847709ba0e6121ea3fac7d2933500004cb09110feb, 0x205a3f3c7d2902c23504268815934927d243d49b9934927d242688158f73266a123400004b10a00140800000000b1e12ec288856b097013840000499000012e4000052f0000154c00004ed273a4cd08ee1374244e40b099a80001fd63e9481613df23723fac84d124c20563e9481611ea2498426884b8fcf, 0x26e647a884d0fcf27d24f8099a0feb22ae4f708f51349247c42687e78fa525a248187f5915726e64d2491f13e9273c42688d4120626e847707f59157096214ec28100000000000000000000000163c27084bb0932000025c800000000000000000009da00009280feb269848887f59222237249307f591be, 0xa76000000000000000000025d04b800001264000056b0000000000004bc000013b400013b322ae39847f5915727924d2c7f5915726bc48889c70feb22ae48888dc932c24984f207f5902d1f9e46a07d2937323d448f8000109a1f9e4dcc7d2934927d2455c9ef13dc21343f3c9a48fa520583fac8ab91be, 0x23723fac00011b9249800009ef0feb1f4a40b000013dc26e63fadae8b889703240b484d0fa5000048f8000000027b840ac8d48fa5273c4d7c9ee937526e647a884d139e1f4a40b09ce8feb25a24e7c9bb902b21344d7c9ee933625a23fac8ee11ea247c40b4815909a1f4a4cd09a691dc1fd64ecc2c18502, 0x13b425e1157269446e4926115724984f788d40feb205a3f3c84d102c27ba4d249f48fcf25484e7490311ea247c40ac7d2902c1fd6477091f135f25483f3c7d293b322ae3fac2810583000014ec0000000000012e825c04e10932000028880000ad612ec000000009da00009a58feb276446fc0001222, 0xa7612e02708000093212e4000058f0000144400004ed0b4a455c7f5937322ae3fac9a491ea22ae3fac7e7909a273a4cd08ab902d1f9e42689e3934d1fd64e7499a0fcf213440b08ab8feb266c4dd4815920625a24d2c9c71222000000002c180000a76000025d04b809c20000000058f00001444000056b, 0x240c47709c71334278e3f3c99a8fa52134455c7f5934a26ea4dd08158fcf240c4770968934a1fd648880000000000000002c184b809c2000024c800000000000000058f000013b4000139f1fd647a891f13dd1f9e3e948161335266840ac91311dc27644dd49ba0fcf25a24e389110000000012f02c18000, 0x20563f3c0000fa521344ec884c1374266a40ac7e7920620584b447f592220000000000004ba097013840000499000012e4000000000000000276800026e63fac9cf91bf273c455c9f48feb26be42688ab923e27ba3fac7d2909a22ae4cd899a0feb273a3f3c7d293742134455c84b933620564dd07d29335, 0x1fd6455c84d1375278e3fac7d2915726e842687310feb266a40ac7e7920623b84e3896880000b4c12e825c04e100001264000053b00000000000000009da00009a4932c720200007f58000265846fc7f5800023d448f89ce933626683e94816109a26ea4f1c7f5b5d1205a3f3c0000fa500004f249a593c7, 0x42687f593c721343fac816134c21343fac7d2902c26bc42687f584ba097013840000499000012e4000058300000000276800026584e7491f1375278e40b09ba109a1fd64ecc7e79206271c4d2800004ba0970138425e04990000160c000053b000000002768000273c4d7c9960feb27ba426891f1336, 0x9da4cd49d9800021344f249d993c921344d2c000135e26964268903135e2764481800011dc21343e9481611dc00004f209f0109a09c2000024c80000972000000000000000000000000001cc44cd47f5935e20584d2c84d0feb1f4a4e388ee134a1fd612e027080000932000025c8000000000002c184ed, 0x1fd648880000000000013b429780000b4a000029784ed0aa64f707f593732364488800000000a5e00002a984ed000046fc7f584b90a5e00002a98000000013b425d91dc236414bc25c85530000000025d800009da16989d90feb271c481884d134a23b84a947f585530932000025c8000000012f00000000, 0x9da00009bc1222000000002768000]),
  (5,65,95,[0x13242b580000000123429780000000000025885530000000000004e10b0600000000000093214ec00004bb09da163c25e0000000000000c58000000000000000150000000000000000000000000000000000000000000000000000000000000000000000000191000000000000000000000000000000, 0x24983e948df11b21fd64ddc91f109a200e49309bb0fcf23d449407d290f523503fac90310152498401c95291ea1f9e46a491f0fa525f246c87f591dc23544dd8929100724a046fc7e7934c24503e9495211a8244c4de08dc8fb323d44940803923e26983f3c90312a41f4a43d47f5922225f014440000000, 0x14ec27680000976163c7d2920624a44a90914123e1fd647709130fcf23643fac9a69222269c48988d40feb25f04a989030fa521ea46a07f591b9237a401c9110fa526ee46c87f5925124984a9897c11bf1f4a46f48d40feb26ec46a88ee0fcf237246f47d290f523503fac8f512501f6646e47e792f9, 0x240c3ecc926100726ec47a87e79250247c4d3087a8feb23b846f49a71376200e4de09280fcf25f43e948d512a4235048988ab8fb323d44d34803923e254a3f3c9138fa523643fac91111be0000144400004c9000000002b5848d000000002978000096212f000005530000138400000000b06000024c8000, 0x1fd648189a611a8254846c87f591dc254a3e9487a8feb2350488895211bf244c3fac8d412f823b83e948d912511fd646e48d4922623544be07d292fa237a3fac8d412221f9e46e48df0fa523644ddc7f59251200e46e47e791bd24983e949bb10f5235048f88dc9007249846a47e791ea25f23e948df0feb, 0x23523e948df12061fd6477097c1228237a4d38803937626f03f3c97d0fa526984a9884b9252202a49307d9909a26ec401c91f1250240c4d307d291dc1fd643d49130000099200002888000000012342b58000000012c4000052f000012f027080000aa6000000004990000160c000000009da14ec0000000, 0x2698494895211bf1fd6425c91411dc1f9e46c87d2925123723fac84b92a4269c48989bc0fa525f04be87f591aa200e48887e791b925f03e9492611bd21ea4dd8911100723723f3c8df11b21f4a4ddc7f59097247c3ecc84d1007249846f47e791ea26ec48f89280feb21ea46e47d9924c200e489c8f50fcf, 0x1fd643d497c12a6237a401c92913761f9e46fc9280fa52354425c9a712a4099212ec00000000a22123400000000ad612c40000000000014bc2708000000000002a9849900000000000058309da0000000053b1fd643d491f0feb240c49408d5109725f43e949030feb21ea4a908d90fa523b83fac84b9222, 0x1fd646e48d48fcf24443e9491311b91fd64be087a92a4235448987d291bf212e3fac91411bd24443f3c8d913771f4a493084b8feb23d44d3480391b91f9e4be09260fa5237a47a87f5937621ea46e4803924c23523f3c8d911be1f4a48f884b8feb240c3ecc84d1007237a47a87e79376247c3e949281206, 0x24983ecc84d11bd200e48f89bb120624a03e948ee0feb2548163c0000000097612342888000000012c42b5800000000000270852f0978000000004990aa60000000000009da160c00000001fd643d484b91bf269848187f591dc244e3e948ee0feb254843d49a61378212e3fac97d122623643e949111097, 0x244446a884b91bf1fd64a909140fcf23643e9484b91b91fd64d349a712a426f03e9484b92fa1fd64a989110fcf237248987d2924c25f043d48de900723723f3c8df11b21f4a425c7f59251247c4268803924c25f03f3c8f511bd247c4dd87f590f523504be08d51007237a4de07e792fa1f4a425c953134c, 0x23504be08039252237a3f3c8df90971f4a48a0928134c1f6647a89529007247c489c7e791b2212e3e948ee1222235200002c78000091a000025d851109620000000056b0000138400000000a5e000024c80000000154c00004ed000000002c18feb240c4de092812fa240c3fac87a934c1f4a47707f591a9, 0x24a03fac8ee122723b83fac9a610f526f04d307f592fa25483e94911134d1fd646e495292221f4a4a908dc8feb244c43d492910971f4a46fc9130feb23544be07e791b2212e3e9492612511fd647a89a691b91f9e48989260fa525f047a87f591bd21ea426880392f823d43f3c8de923e1f4a4dd89030feb, 0x249848987f591ea25f0401c84d11a81f9e47a897c0fa5247c46f47f5924c200e425c8d90fcf237c48f87d291a9240c455c91311aa200e425c8d40fcf237a46fc7d2937624a04d3825e048d0000163c00000000962144425d800009c200002b5800000001264000052f0000000027680000aa6000000011bf, 0x2352123400000000000163c25880000000144427084bb000000002b584990000000025e052f09da000000000000aa64dd88df8feb23b849408ee0feb2352455c92813781fd64d3097d0fa524444d307f591b9254848887d2934d23723fac9529157269849487d292a4237e3fac91312281f9e46e49520fa5, 0x22ae4be49280feb237e48889528feb244e3e949a611b9254849309a60fa526f03fac8d512261f9e46a0926122623d43fac97c11b2237c3f3c8d48fa5247c49448ab9007244c42688d4123e1f4a46f47f591dc212e401c9a70fcf235046f47d29376254c49408f51097200e4be47e79206237c47707f59157, 0x25483fac9130fcf235249307d2925123d44d348ab909a25483f3c8f511a81f4a4be07f59206200e4be48d90fcf237c48f89bb92061fd6455c9531007244c49487e792f81f4a46f49141376269c14ec25e0000000012c42c78000000013842888000000012ec24c856b0000000000004ed0a5e00000000000, 0x269c3f3c97c0fa5235046f49531376244e401c97c9206237c3e948ee0feb22ae4944000053b000012c400000000b1e138400000000a22000024c8000097615ac00004ed09780000297800023b84dd87f5922722ae4de07f59250235448889280feb23724d308d40fa5269846fc7f592a4237246a07d2924c, 0x23b84ddc9140feb244449449a70000000012c400000000000000000000000000000024c80000000000000004ed0000000000000001fd646fc8d411b926983e948d40feb254849447d2934d22ae4a949a6124c23503fac913123e237c3f3c9bb923e23523fac8ab92a4213448987d291a8240c3fac8ee1007, 0x1cc23e9491f125123523fac968934d254c46f88f5109a1cc24ddc91f0fa5237e49449688feb23524d348ee11ea1cc246f884d123e21324ddc7d292d125f449447f591dc2352426080392f9269c48f884d11be26f04b447d2909825f447707f59251213248889531007247c4be484c909a25a242608df8fa5, 0x237e489c92611b926f04a947f5924c25f4489c7d2934d26f049307f5909825f447a89290fa5249842608df8feb23d44a94914109824983e949bc134d23d43fac84c92a5247c49308d492511f4a47a88df934d1fd648f873092a521344ddc92911ea1f4a4944730923e1fd64d3491412d1269c42688f51377, 0x244c3fac9031377247c3e9492891571fd647707e7922623543e9497c12fa237a46a09130fcf21344be07d291dc1fd648888d400000962000029d8000000013842c780000000126400005110000000027680000ad612ec25e12f9244448888df92f91fd6489c8df91b926f03fac8dc922725f44a948dc8feb, 0x23d43fac952123e23d449447d2915723523fac90312a41f9e49489130fa5237e4be0914123e237c3f3c90313771f4a455c7f590970962000000004bc0a76138400000000b1e12640000000000014442768000000000002b5922724983fac9a611a826983fac8f511a8269a455c7f592a5247c4a907d2923e, 0x25483fac9030fcf26ee48f87d2925122ae3fac8ee134e1f9e4a909bc0fa5244c4be884b91aa247c4a907e7909a244c3e948ee0feb244446f42c1800000000000270853b0000000024c858f0000000000004ed0a22000000000002372425c7f59250249849407f591bf212e455c9528feb23d4425c7d2934c, 0x269848f89288fa522ae425c7f592061f9e46a89520fa5237e425c91411be1f9e48189bb8fa522ae3fac9a680000b06000027084bc000014ec24c80000000163c00004ed00000000288800023724dd87f59097249846a87f5909725f449309280feb23d44d307d291a922ae3fac84b923e21344d307d2923e, 0x247c4948928909a240c46fc9a68feb25a248a09528fcf26ee4264903109a24a246fc9688feb213048a0911134e1f9e48189bb937821344b4484c12fa1fd648889a692a60000000027080000000000000000000000000000004ed00000000000000026ec49307f591bf24a0425c7f591ea244e49408f50feb, 0x978126429d8000000013b4000058f0000000097c924c249846fc97c8feb244e46fc8f513781fd647a884c1099213047a87f591bf244e48f88f511a9254a3fac91f0e61244e42689a68e61247c3fac95291a9240c398484d123e269a46fc7f59206254a46a4928923e213442649a692061fd64be895292d1, 0x1f4a4d3084d0feb23b84d307d2937825484be8913115724a23e948ee0feb24444a942708000000000002c184990000000029d84ed00000000000058f26ec46fc7f591ea24a047a87f59227247c455c7d2934d240c3fac84b92521f4a4a908df91aa1f9e48189520fa52134488897c000009c200002c18000, 0x240c494084d0feb23b83e949bc134c23544a9025d85530000126400000000b0613b400000000a7600008f513761fd646a491f0fa5269a48187f592521f4a4d308df9228240c4d307d2909a244448982a980000000000024c858309780000276853b0000000000011ea25f23fac928123e247c4a947f59206, 0x13b42c180000000426091f123e1cc24be484d1227237e481884c909a240c489c97d12a5240c42688df922723b848189bc12a52134477097d12271f4a4d349bc11dc21344a9497d12d124a43e948ee134d237e4268968909821320000000049900000000000000000000000000000026ec48f89528feb, 0x2979376237e3fac9111250000013b4000052f000000008df90971fd6488884b80000a5e000027680000000154c92811a81fd642688d4052f0000000000004ed0aa6000025d9222244e126400000000000154c27684bb0978160c7f5909a24a046a09a60fa523b83fac9520000093200002a984bb, 0xad6000091113760ad60000000000023644be42768000]),
  (5,65,175,[0x1fac14442c10539096e15640000504091a14bc0000000000015b42818000000015b029d0000093214ec0000581095615340000000000000000c4000000000000000016b000000000000000026000000000000000005900000000000000000b6000000000000000016a000000000000000031200000000000, 0xab2123429d00000a5e000028180000ada000000000000ad812642c105810a7612ac00000000a9a47a87eb0fa522f646989d5105721004d7c976922423b83f5899a1349216c415c99a0fd6266a4bdc8b9920d1f4a4cd47eb135e23b84d7c99a11b922f647fc8d311ea241a3ecc99a90b622fa47a88bd9223, 0xa5e000000000000ada160429d04990ad8141000004ab0a7614e40000fa522f648907d2920d2692415c99a109425ee47707eb11b9266a4d7c85b133521003f589af12f522e63e948ff935e1fac4d287d991b925ec47a89a50fa527543f588dc8fb3216c4d288be922322f642008ee05390a2212dc0000000, 0xa08140c2ac80000000000029780000b0200002b68499000016082b604ab0a72000029d90b620ae4d7c7d291a523b848349af11ff210242d87eb1080269445cc8dc934a23d43f589d50fb326bc45ec7d29223234c42008dc9173275445ec7d293491fac47702c104b70a220000000048d0ab200002818000, 0x241a15340000000091a14442818000000015642c10581000014bc0000000093215b40000539095615b000000001f4a483485b133521004cd08dc8fd6234a48347d291ff269447a8840935e20ae3f5884013aa1f6647a89d5117b1f4a48908d311ff25ec488c9a4917b1f4a4d7c90684b700000000288848d, 0xa9a123428185040a22000000005810ab2000000000000a5e126429d05390ada12ac00000000ad848907eb0fa523b8483485b0fa51fac46e499a10b620ae4d788401335210242d89a510571fac4bd48dc91ff1f4a47a89d513491f6645cc8f512f622f64d249af8fd623fe3ecc9d51223269245ec8d311dc, 0x20fe4d2884093aa216c3f589af934a23fe4ea88f50fa5234a48908be0503091a15342c080000000144400005820000156429c8000093214bc0000000095615b400000001f4a483485b0fa523fe4cd485b134a210046e49af11ea1fac46949af10812754415c7eb10801f6645cc951917b26be477099a0000, 0x2754415c9a510b61fac45f08ff8fa5234a4d7c8be107f269242d87eb105726684ea89118fa5234a3f588ee117c091a1604000054d000000000000511000014e400005590932000029d052f09561410000056d1fac47708ee0fd6241a3e9485b0fd6237242049af10b62694415c8dc92f523fe3e948f51349, 0x14e42a680000b0400002888499000000002ac84ab0000141029790b623723e947eb11ff237242d87eb11ea26944ea885b134920ae4ea89a4908126be42d87eb11ea20fe4d7c9120fa5234a45f029d80000a0800002a6853a0a7200002888000000012642ac8000000012ac297858200003e948ff9081, 0x1f4a45f07eb133520fe4cd084093351fac4d7899a107f1f4a47708be10b622520000000053b000014e8000054d0000000024c85110000000025585590a0816087eb11ff23fe3f588f51081269242d89af934924463e9485b117c20fe4d7c84093341fac415c8bd92f6234c3e9499a920d26bc000029d8000, 0xa76000000004990a9a000000004ab0a2214e82c08fd6216c47fc7eb11ea23d43e949118fd620fe4d7c8409334266a4d7c83f8fa5244842d88949095266841fc99a935e1fac42d80000504000014ec00000000b04153424c8000000014442558000000015647eb10b623d43f58911908126be42d899a11a5, 0x1f4a3f589069173000000002b600000000126429d8581000012ac2a680000a063f5885b12231fac489083f933521024d78282056c000014e8000053b09320000000054d095600002c085111fac488c9118fd6216c4cd08409335216c3e948be0fd623b84d7883f8fa523b83f5889490b60ad800000000000, 0xada12ac00000000ad83e948ee0000093215b429c8503095615b000000000b0215b424c8000000015b025585030a7214ec2b680000b0212642b60582000012ac29d85030a723e948ee135e20fe4ea800000000a7415b024c8581000014ec25580000a06153483f8fd61f4a48908b9933520fe42049a51095, 0x2ac8000000012ac00005820a5e14e8255852f00000000000052f09561608000056d1fac47702978503000012ac2b680000000126429c8503]),
  (5,77,95,[0xad6000000005000a020000000048d0a5e000025885530974140800004e10b06126429d8000097212e00000000097613b42c785a60000000000000000000054000000000000000000000000000062c0000000000000000000000000000000000000000000000000000000006440000000000000000000000, 0x12e82a9800009c200000000000000014ec25c000000000000276800009764dcc7f591dc27b846c87e793e9244443d499a922223724b447f59222205a3f3c81611ea247c46e48de902d1f4a48f88d40feb26963ecc80391ea26e646c887a93dc271c4b447d9923e1f4a477081590f51fd6144400004c9, 0x25a240b08f510f51fd646a084d124c271c3ecc803939f276447a884c11a92692481800011dc26964e380001360273e401c8f50fd91f9e3e94903102c23644dd48d4115721344b449af0fb323d4401c91f0fd9240c3e948ee102c20563fac911000009920000000056b0a0014040000000091a000000004b1, 0x1f4a40b08ee11b221ea3fac99a93dd26ea00008160e62266a3fac9d98fd926e84fa47d29222205646e49a58feb244c42647e7932c278e46e481591b200004d78803933526583f3c7d2934b24984e389b00feb27644a9891113b3278e4f7c92611be26c040ac9d90feb269c3ecc80393c723723f3c9c70fa5, 0x27d24f7884d0fd826bc4e7891f0fcf1f4a4f708ee12a426e83fac99a04c90000144400000000a020000000048d0000000025880000a5e140800004e10000000024c8583097212e029d8000000000002d2800021ea46a08f5123e26e648f89af90f51fd64dcc9a4920621ea4dd49af902b236447707f59374, 0x200e4cd084c0fcf23644d809af13b2244c40b491113c7205846c89688feb24a23ecc803800023724d7896891b223543fac84bb8e12450398880380001f4a4f20816139e00003fac929109a27bc3ecc9528fcf23d43e9481611be240c4f707f5b581237249300000fb323d43f3c91f134923644a988ee0000, 0x26943ecc9e411ea1f9e481881591dc26e8163c25d80000a2214002b58000091a000000004b1000012e8281052f09c200002a98499000012e42c18000000014ec00004ed000046a89cf11ea247c00007d293dc236446a490311dc205846c89110fcf1f4a4dd09f48feb237240b47e7933526684f789260feb, 0x12c400004ba0a040000270852f000012642a98000097000002c18000000013b4000137321ea48f87f5920627ba4dd484b937426ea4dd081593351fd640b47e792221f4a4e389a5100724443f3c8dc9360273e43d4913132c23723f3c9a5102b1fd648f87d99007271c49309cf9376247c3fac87a938e, 0x1f9e4d2c7d2924c273e3fac911132c237246f89af102b2354494480391b9271c3f3c7d2902c23d43fac87a91b9200e49309af13b2237c40ac9ef8feb240c3f609cf8fb3237a47a87e78fa5205847709ba1377273e4ec884d0fb3200e3f6490311dc27d240ac99a12220000163c00005000a2200002468000, 0x205840ac911134a1f9e3e949c711b927903fac84d10071ee440b49af923e205612f028005010b1e000028884bb096215ac25d0502000013842d280000932000029784b909700000000000009da160c0000feb21ea4f747f59375205647709ba0feb26e840b081592a41fd64cd47d293b3244446e47f593b3, 0x235247a8815923e27b8455c7d9909a200e3f6497c91b227b84dd490311dc1fd648a07d9939e23d43f3c9bc0fa51cc440b099a909924a4140028080000000123400004b1000012e82b5800009c2000000004990000000025c852f0000154c00004ed000000009ba9157240c47708ab933527664f1c0000fa5, 0xa0400002708000000012640000000097212e0000052f000013b400000001fd6455c8ee13351fd640b08158e621fd64ecc9e3934b271c4d287d2934b244446e47f5915723643e949c7134a27903fac9528fcf271c3e9492600001ee43fac8ab91b926943f3c7d2902c205647a89688feb200e49309d911be, 0x269640b091111b924983e94911102c273e3fac84c12221f4a46e492600001fd64dcc7e791b21f4a40b09cf13731fd647a8816924c1f9e3e9481611ea25a248f87f5909a200e4e787e78fa5247c40b081592061fd63ecc9cf10071fb246c89ba9098240c40ac00011a90a0212f0000048d000012c40000511, 0x22ae3fac9cf135f23d44b449ba937421344d247e78fa5237e4818928935f27ba4b4484c1374266a3fac9ef0fb3213440b47e7920623b8455c7f593600000000024680000000163c25d05020a221384000056b0932000000004b90970000025e000009da00002a98feb23b839849d98feb205840ac9ef0feb, 0x1f4a4930815932c273c3fac7e78fa526e6000081611ea1fd6401c7ec91b21f9e4f709bb920622ae3ecc803909a25a23f6490311dc20563fac000048d0978000025884ba0b1e00002708511000012642b58000097212e0000000000000000297800026964e389c7134a1fd648888dc9157244e3e9492611bf, 0x1fd648f87e78fa5269240b08ab923e1fd64fa480391b226ea46f89bb92062056477000013dd213446c87e78fa526684770815915726c01234000000009621698281000009c200000000499000000002b584b8000012ec000000009da00009a5938e22ae000091113de1fd64d289af12222372455c9d90feb, 0x26583e949a4902c20563fac9a48fa5000047a89f4920626ea42689ba0fcf2766455c9ef053b000012c425e04ba00001384000058f0932000028884b9097015ac0000000000013b4000138e2444455c7f591b92058455c9260feb237249308ab932c26923e94816132c22ae3fac8f5124c265840b09a491ea, 0x1fd64d248ab902b27ba4cb07f5934922ae4cb09ee11ea247c3e94996115723d44dd07f5933426583e948f51157247c4cd07f593c726e848f884d13341f4a455c815938e000012c4000053b0a0412f0000000009320000000058f097000002888000000013b400000001fd64f209cf91b9000049308ab9098, 0x1cc23fac92813e9247c4cd09e38fcf1f4a4818816138e000012e82c1800009c214ec24c8000000012e425c00000000163c00004ed0a220000815934c27b847a899a134c27d23fac90305830974140829d84e1000012640000000097212e02c785a50000144427680000ad63fac8dc91b91fd649309cf124c, 0x27c240b08f51335247c00007f591ea205848f800013b3278e46a484d123e205840ac9a692061fd64a9491f109a278e40b090311bf00003fac9af0fcf278e426800013de25a24d289af0feb2764140800004e1000000000000000097212e00000000000000002768000000000009ee13dd1fd64cb081611ea, 0x278e3dcc9a60fa52134477081592d109c200002d304990b0612e429d80000000000000004ed000000009ba11ea27d23fac91f0fa5240c4e388ee12061f4a4b448161222000013840000583093214ec25c84b8000000002d3000009da00002c78feb237e4de07f592fa27b84dd4000137426ea42607f591ea, 0x23b84e7c7d291dc21344b447f58000093212ec00004b90b060000000053b09da00000000feb23d447a87f5923e213440ac903134c24a042689a6136027643e949a6109a20563fac9528553000012640000000097012f029d8000000013b400000001fd64fa49f48feb266846a48f5132c247c47a899a0feb, 0x27ba12e000000000a5e16942a9800021344dcc25c84b80a5e000000004ed000016949b98feb000014bc25c00000aa6000027684bb0b063fac996109a26bc3fac29785a60972154c00004bb000013b4000000026bc000024c80000aa612e425c00000b0612f0276853b00004f1c7f5923e26584e389c7109a, 0x13b400000001fd6488800004ed000000007f5909a0000488884d000000000000276800026f04be89af909a000016940000000000013b40001373])
]

private def c2Chunk_6 : List (Nat × Nat × Nat × List Nat) := [
  (5,77,119,[0x992000025d0000000012340000000000013842978000096200002c180000932154c0000502000013b42d284b9097000002c78000031605400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006440000000, 0x26683fac8d913c71f9e48887d291b91fd640b0926134b266a4e3899612d1269446c88ab92221f9e46e47d28fd91fd640b08f511571f66000080392d124983f647f591b226ea48189f492f825f246f47d2939e23d440b08d9135f22ae40b48dc8fcf24984e787d293b21fd64d2491f12a426e812f028884bb, 0x1fd646c88ab9015000040b47d9939e1f9e47a89f012061f4a48f89ba0feb2056455c28000000992000025d00000b4c1234000056b0000138400000000962000000004bc093200000000553000013b4000053b0970000000000001fd648189030feb23b83e9495213dc24444a907d28feb26684be08038000, 0x21324fa47ec8feb237200008ab934b200e48887d2938e23723fac81592d124983f3c99a13e9271c3e949960fd926bc46c89cf115727d24be47e7900726583e9496893e01fd646c88f51157271c3ecc8dc8fcf25a2493073091a923d44dd47f591b2247c46e49e3932c25a23f3c9cf100727643e949031349, 0xa220000000048d0000000000004e10000000025880000a5e000024c80000b06140800004ed000012e425c053b000000008ab91ea236440ac9030feb269246c88ab8fd9247c3fac8ee1157247c3f649ba11b22696488a010939d1f4a00007311334205600008ee13771f4a48887f591b2271c4f1c803934b, 0x23d439887e7800026584b449cf11b223d4455c9af938e25f2401c9a5124c26e63fac816102b240c49447d991b92694401c9b993c81fb23fac8d9102b22ae4dd08dc8fb31f9e493084c8fa5237c48187f5923e2056455c8ee102d265849307e7900700003e949e4923e1fd646c88ee115724a414042648000, 0x12ec27080000ad612c42d280000000126400004bc0a04160c27680000aa612e000000000a7648188158feb236447709ce93dd2058455c7d293dc1fd640b0000134b1ee43f647f591b925f0401c911138e276646c881592d12444401c7d291b91fd64d788ab93731f9e46a48dc8fa526bc3fac9b99157, 0x23723e94911138e00004d2880390971f4a3fac96891571f9e46e49a5137327903fac9a491b91f9e401c73093b223d4455c91f0fb326583f3c8f50fa526923fac8ab91dc266c4d340001007240c4f249ee934b2058488896893731f664818803923e23b84cd47f591570000000000004ba000014442468000, 0x1f4a46e49af0fcf23723e949e411ea23723f3c92613b21fd648f87d99336200e4d7c903102b23b84cd87d99375269246a88ab902b27d2132425d0000000012342888000000013842d284bb096215ac00005a6093200002978502000013b42c184b90970154c000000022ae4e747ec92a524444cd499a0feb, 0x1f4a4f207f5934927924be47e790071f4a4d247f5923e20564cb0926137523504f248d90feb22ae4fa47d993c81f9e4f2490311be26963fac928138e0b1e0000000048d0000169428884e1000000002588000097615ac24c80000000140829784ed000012e42c180000000154c7f591dc266a4cd09d99222, 0x26be46a09030feb27ba40ac8ee13731f9e47a87d2939d27ba3fac816133427d212e82d2848d0000000000004e10a22000025880000000000024c856b0000140800004ed0a5e12e425c00000b0600008ee133524a03fac81591b2271c4f1c9a513c71f4a46c8816132c269846e499b0feb22ae47a8803934a, 0x205840ac9280000091a0000000000009c2000000004b1000000000000499000000002b584bb09da000025c852f000016980000feb244448887f591b91f4a46c8816137324a446a09cf102b26ea4a907d28feb24984b449af9007266c49307f591ea00004f247e793731f4a46c87f59206273a48f89cf13df, 0x205840ac8f513c9200e4dcc8d90feb23d440ac9ba1206273c49487d291571fd640b090313dd247c3f3c926135f237e4dd07f58000247c46a499a93c826584b448d9120622ae3fac9a5902b23b846a49260fcf200e3e948d9123e22ae3fac8ee13e926ec4e3884d11ea1f9e48f89a58fa523644fa48ab8feb, 0x1f9e401c903123e22ae3fac816138e213442609031007266a47708ab8feb2444000000000000b1e12f02708000000012c400005110000126400005a60a0400002768000097212e0000052f000040b091113c71fd646e49281157205842607d291b91fd64930996134a2364455c996000025a246e47d28fd9, 0x22ae4fa47f5800020564a982468000000013842d30000096200000000000093200000000502000013b4000056b0970000025d84bc244446fc7f5902c23724d288dc937327903e949cf0feb24984d249cf0fa522ae3fac9689374200e4ec8996115726e848189ee13c824983e949688feb205848f899a932c, 0x96200000000000093200002888502000013b400004b9097015ac00005a520584dcc7f5902b26ea4dcc9d9124c2692455c7f59349279247a89d9135f265847a896893dd1f4a4d247f592d1205648189ee135f27924b447f59206205648f899a93c9273a3e948ab923e1fd64fa48ee138e23d44f748d9123e, 0x278e3fac815935e0000138400000000962163c00000000932000000005020a2213b400004b909700000000056b23724ec89e4124c2698455c7f5932c25a23e949e491ea00004d2c926132c1fd6481897c123e200e3e949030feb27d240ac8ee11ea23643e949f48feb271c40b0911053b00001384000058f, 0x1f4a4ecc9e3902c266c000029d80000962000025e058f093200000000502000013b428884b9097000000000000237246fc9ba8feb20563f649af902c27ba49309520feb25a248187d293c923d448188d4923e236447a89688feb27d240ac8ee100723643e949f48feb23b840ac8de8fcf240c46c88ee0000, 0x23d43fac96893dd1f4a4f7090313e923b8401c9a61157247c4e3881591aa09c2000025885a60000000024c858f0b4a140800004ed000012e42888000000000009cf13731fd60000816135f26923fac8f5134924984f24996134b26e8455c7d28feb247c40ac803932c27b848f87f5938e254a42689689335, 0x1fb23fac911102b26e64a9400000000000000024c80000000140800004ed000012e425c000000000000816124c1fd64e748f5139d1fd640ac90312a41f4a48f87f591dc0aa612c4000053b0b4a126425e00000b1e00002768000097212e00000511000046e49d9102c20564d247f593df24984e747d293dd, 0x962154c0000499000014ec28104bc09da00002c784b80000000000000002792493081593dd1fd600009ee133527b847a87f59206244e47a87ec933520584b449d98fa5266848187f5902c23b84f8216893341f4a000000013c7205646a89af120626ee3e949d98feb205840ac911134d21344b4484c11dc, 0x97214ec000000000004818816123e254a4cd87d291dc24444ec800004990000154c281000009da14ec25c84b8000000002c7902c23d43f64903102b240c4e38968935e0b0612ec24c80000000140829d84ed000012e425c058f000000009ba124c205840ac9a5933427d2481891f0fa526584e387f5935e, 0x2058488884d0feb2056425c000000009da00002c184b80000154c000102b26bc4cb08ee00000a5e140800004ed000012e42a98000000012ec7f59222093200002c1800009da154c25c84b8000014ec2d311ea23524e3890313b3247c4cb07f5902b21344b4499b0feb26ea00002c180000a04154c2768000, 0x25c056b0000488800004b900000000000056b09700000000052f09da12e425c052f0000000081593e00b4a000029784b8000000002c191dc265814082768000097212e02c18000000040b08ee0feb]),
  (5,77,125,[0x12e82648000000015ac246800009c200000000583000012c4000000009320000000053b09da1408000058f097212e0000000002a00000000000000000000000000000000000000000000000000000000000000000000000000000000000018b000000000000000000000000000000000000000c88000, 0x22ae3f3c9ee9007271c46e47f593b3000040ac8d9139f1f664e3880393c71f4a4d28730937323d440b099a93341f9e4f1c803934a1f4a4e787f58fd9240c455c9f490151f664d28926139e200e4f7890313b21fd640b08ee138e23724f1c7e7909826e647a89ba8fa51ee44d248ee102c22ae14442808000, 0xad61384000052f0000000025884bc000012640000553000013b429d8000000012e42c7800000004e789b993751fd64d2490313b2247c455c7d2935f26e840ac8d9135f1f4a3fac911102b22ae401c9b00000273e4cd481591b226e847707d28feb1fb24e388dc91b223b84a989ee0f721fd646e4996102b, 0x254c4cd499a138e1fd64cb08d911571f66398897c91b9200e4cd89af0feb1fb24dd5c6090991f663f3c8d5000026943e940000feb279049489f4938e244e3f3c99b1007273c47a89ba920622ae4dd08dc90151cc23ecc7e7937323d448187d2934923b840b08d905010a22000025d04c900000000000048d, 0x144426480000976000024680000000000000000000a5e12c40000583093200002d2800009da1408000053b097212e0000058f205846c88f5102c00003fac7ec902c23644d7c9a49374273a455c7d2923e1fd63f649111157200e47709bb922226684fa48d911dc200e3e949cf8feb271c46e496893dd, 0x24443e9497c13b3236446f499a938e23723fac9a5124c26e648988038fa525a23f648d9115723d43f3c8dc932c26943fac9ef11b222ae48189a713c7200e46f484b93c8276448188ab92a623723f3c8de90071f4a48187f5934926c046c895210151f663f3c8f510071f4a4d8091f0feb23b800008ab84bc, 0x1fd6481881591b91f663f3c9261007240c3fac8ab91dc265840549260fcf27644dd07d28feb2364455c00004ba099214440000000091a12ec00004e10ad6000000004b10a5e169424c85830000000027685020aa6000025c853b000000007ec9157247c4f749110fa51fd648988ab9007244c3fac8dc9157, 0x1f4a4e748ab93dc244412e826480000000144424680000000138425d80000ad612c4000000009320000000058309da140800000000aa612e0000053b22ae40ac7f5923e22ae48f87f591b22668401c91113e91fb246e491110071f4a3fac9e3939e1f9e48988dc8fa525a246c88ab8fb323724cd8803924c, 0x97212e02a98000273a4f747f5915724444f708d91157244e4cd47f5938e205646e47d2938e1fd646e4815934a200e3e949d9934a23644b4481593b3266c401c9b9924c1fd64f208160fcf26944d787d293de27903fac8ab939d1f663f3c9b9900723d43e949030feb205847709af13731f9e47a88039206, 0x23724d289ef93361f4a4e788d913751f9e46a08038fa527903fac8158fb325a24930803935f240c455c8ee0e611f9e4dd48f513491f4a46c88161222273c4dd47e7935f200e4dd07f5933527d24e382648000000000002468511000013842d28000097612c42b5800009320000297800009da160c0000000, 0x247ce225b34baa123543ecc0000000200e4dd00000feb22ae4cd4816132c25a23f3c9031374200e3e948ee0feb22ae48889bb8000000012f024685a5000013840000000000012c400004bb09320000000000009da14080000583097212e00000000247c4e7c7f5922227d24cd48ab800027663e947f591b2, 0x15ac00004ed0a0414bc25e04b90b06000000013dc23b83fac8ab902b21323fac81612fa24444e389d991b9269446a07d28feb244c40b081593c7200e48987f5915725a240ac8df11b91f4a4cb07f5915723d448188dc934a26e64b449e40feb26924dd09ce8fcf244c401c7d2800023d4455c816102b, 0x200e46e47ec92d1205647a88dc90071fd639848f5102b240c4d309cf11a81fd64d80903102b269c3f3c9130fa526c03fac7ec93dd247c4e7c9130fcf237c48188d90feb247c4f708ee13761f66493080391bd27ba48f87f591dc26ec488895305a500001234000000009c200002888000000000000000499, 0x26984f207d291571fd63f6490311bd27bc493099611b222ae3fac000123e273e3f3c9a491ea240c3e9484c115723b840b09f4858f091a000025e04e10000000000005110962000024c80000000000027685020000000029784b80000160c7f58fd9235046c89a60fa5278e4dcc9ef13c71f4a489881592d1, 0x2658455c9030feb20564cd08ee11ea1f4a46c88ab91dc27d24e38928848d0b1e000027080000000000000004b10a2212640000000000013b4281056b000012e425c052f0b4c48889d993b3205840ac7f5934a23724dcc8ab91b923544d309ef134a1fd64dcc816102b2498401c7d293c81fd64d248f5102c, 0x23b84e389961099200e455c91f0feb23b8000081613b31f9e48189ee8fa522ae47707f58000244440ac99b00000000138400004bc0000000025880000000000000005a609da140800000000ad612e000004bb273c4dd49b993c8276446c896891ea26e83e947f59374273a4f709af93741fd6481891f1335, 0x24444cd800004e10000163c2d300000962000000004990a22000027685020000000025c84b80ad6000081611a81fd64f78816137326ea4f209a491571fd63f6499612d11f4a49447f592d1205648189d9115700003988903102b27b8401c7d29157240c4f749ee102b26684d24968939d00003fac91f1334, 0x23b840b091111ea2658455c91f0feb0000425c9a7133609c2000000000000b1e12c400000000932000000004ed0a0400002d284b909700000000135e00003fac816102b1f4a3fac7ec91ea236439847f592d127b8401c9ba11ea240c40ac91f1360000046c89cf93e923b840ac7e79098200e3e947f58fd9, 0x200e3e949c710982058488899612d122ae47707f593c720564d78000053b00000000258858f00001264000000009da14082888000097212e0000000026e646e47f593c820564ec8952936023d43e949a4939d25a24f708ab8fa51fd64818815933426e8401c9030feb247c4e388ee139d23d43e9499a13e9, 0x1f4a425c7f5902c27d24a907d2920627d248f88ee11b2200e3e947f591dc2058488890311b227d247707f5922220584e7800000000a7612c400000000932169400000000a04169800005110970000000011b920564d7c7f5937426924a949ce92d11f4a4dd07f5902b2668401c8ab92d1247c4e388ee11ea, 0x269448888159373000012c400000000932000000004bc09da140800004b909700000000000021323fac8f5102b24a04e7c90313e91f4a3fac968923e269a401c9c7123e23b84be09110553000012c429d8000093200002c7800009da000000004b90970144400013b220563fac7ec902c26c03fac9521206, 0x1f4a4770911137326ea000000004990aa6000000004ed0a0412f000004b8000000007f59335266848189e3938e1f4a4d2891104b10000154c24c80000a76000027685020b1e12e425c0000000040b081593781fd648188f5139f0000489c7d292061fd647709a692061f4a4944816102b2444401c9689098, 0x24444ec80000583000013b428100000aa612e425c053b1fd64b449e391dc244448f88d413de26ea12640000000000013b42a984bb000014ec25c000023504b447d28feb2056000024c85a60000154c27685020a76000025c858f00004f708158feb240c40b09030feb265847707d2932c1fd640b0911132c, 0x4b8000015ac25c856b000000002b584b909700000297902c2444488896893740000000025c852f0000000028100000a5e12e425c058300004dcc8ee04ed0a5e1694000058309700000000052f09da14082c18000097212e00000553]),
  (5,77,175,[0x22e642d87d293350a22000000004e70b1212dc282048d0a5e00002818000000015b0000053a0a7600002c1058109fe168425585a400000000098816b03100000000000000000000000000002600000000017d00000000000016400000000000000002d800000c4816a00000000000016d000000000000000, 0x248a499084a1080266842d87eb131f201c42507d99196216c4ed47d291a61fac47fc7d993cd24a042d87d292ed241a14e42888000000012dc2c4853a0000140c297800000000000000056d0932160429d800009fe000025585a11fac4cd08bd9094237a4cd07eb109423fe4d288f510b626204ea87d990d9, 0x248a3f588dc926426bc43649228fa523723f5880711ff24c24bd48bf11b91f4a47fc9308fd6201c47a88cb0f491f6642048f513aa21b23e940000fd60a9a12dc00005030a22123400005810ab2000000000000932000000000000ad812ac0000000000014ec8bd8fd6234c46fc75b1057241a46e49b0920d, 0x13fc0000504000015b02b69335216c43647d2935e248a45ec80711a526404bd482c100e275412dc2a685030b48123428880000b1200002ac800009320000297853909fe12ac2b6056d0000000091191a5262040388ee0fd623b8403890693c925da3f58922917c266a42d8906900e25ea46e49068fa5, 0x22f63e9486c91be248a00002d08581000014102d20000000000002c4849900000000000052f09560000000000025da491485b100e23724bdc85b100e23fe45ec7d292611fac47a88be92611f4a47a87eb11a51f6647a8840917b1f4a42d880705a10000153424685a4000000002c10589000015640000539, 0xa9a000000005110a72000024c85890ab2000027f84ab0a5e000000012a326463f58000100e21083f589280eb6241a49407eb11b925ea4e7c7d290d9000040388d292f726c43e947eb13b5201c4ea88dc92f524c849849918fd6263e00008ff93b524c247a898f8fa520b23f58807133622e63ecc84a9223, 0x23d442549120fa5279243647eb0fb322fa4bd88bd909521024cd48ee10d920ae000024680000a08153429d0000000012640000000000013fc0000000000000007eb10b61f4a4d28807107f23fe4d2485b11ff279a3e947eb11dc1f664ea891211be201c48349d50fb322f63e9485b100e26c20000000048d, 0x23d442547d29322266a45ec83f90811f4a4cd0976848d000000002d085390a9a169024c80000000000027f8000095600002821310241a42d897690571fac42d89a511b921b23f588dc932020ae4d288dc8fd6216c47fc9308fa5264043647eb10b627544d249900fa523fe43647eb10b623d44bd89d511a6, 0x225242d89e492242446469486c920d26944890911933423b8483486c9310216c0000000053b00000000000054d0000169027f8511000000000001095263e48988be10b624463e9492290b6000014ec00000000a74168424c85a40000144427f84ab000016242ac91b926403f5885b126121b240389d51349, 0x21b247a899a8fd6201c44b07d2907f24463f5880710d922f83e948c010951fac4d2886c856c0ada000000004990000000000004ab00000000000109521b215b428200000a76000024c85a109fe000025585a40a22140c8dc90b61fac4d2486c8fa522f847a886c907f1f4a45f099a10b623d441fc7d28fd6, 0x1de845cc24c80000a74000027f856d0000000092811291f4a47708b98000093200002b6056d09fe14ec0000000212a40387eb109522e63e948ee120d201c00002c084990ada000000004ab000000002d0907f1fac14102b6056d0932000029d84ff095600002a6800023fe4984807132021b23f5880711ea, 0x589000015642558559000000002ac84ab0000160829780000a7413fc255858200003f589e6919622e64ea82978000000013fc00004ab00003f58807135e]),
  (5,77,203,[0x4bc000012e425c0000091a13b42c784ba000000002810000099215ac29d85000a020000000000000000000258855300000000000000000000000000018b000000000000000032200000000000000000000000000000000000a80000000000000000000000000000000000000000000000000, 0x21344dd47ec1007271c40548ab909a1fae4dcc9a58feb27904ec899a923e1fb04f709a513351f6643d47f5902d21343f5c9ce93b3247c40ac8dc8fb31fd6405484d132c26be401c9b991b92056481887a939d22ae42689a492d11ee446e49a5920620563ecc8f5101522ae49309ba90071cc414442708583, 0x1fd64e7480a924c200e4e7c8dc9206237a40b08d90fb323d448888ee12262354401c27085110000160c0000000000012e425c0000091a169829784ba0b1e169428100000992000024c85000a7600000000000000000002588000200e4dd09ba100723d447a89961222200e42689a4924c271c4dd480a9157, 0x4b100004d789ce9374200e47a89f491a92444401c8f5122224a04ecc9af8fa51fae3f6092611dc25a240547d2909a23b84e7c91310071f663fac99a139e212e46e484d0fd8266846c87d991b9240c40b480a8fa526924e7881591b21f663fac9ee937427d24f7c8ee123e237240ac8d913dd, 0x21ea46e490313dc26bc0000803923e23723ecc7f593dc26e8405484d12f8249846e490311b21f663fac9f491ea1f4a49308ee1007240c00009ee11b21f6643d4911101523b84b449d910070aa6000028880000b06000025c84b80000123400004ed097414bc000058f097613240000499000015ac000053b, 0xaa6000028880000b0612e0000048d000013b40000000000014bc00004c9000012640000500000015ac25e053b0b4c12c400013e923d447a8911100724444f1c9af900721344be09c71375273e3e9484d0fd8273e4dd880391dc202a4dd89d91334247c46e47f59334273c48f880a93dd27b84e747d98feb, 0x25a248f8730925126944dd087a8fa521344d289ba13e9200e3fac80a934a21344fa491411ea200e3ecc8ab937427d2426800012222658401c8d910f522ae40547d2932c21344e3892611dc240c3fac8f51157202a3e949c7109a23b8398480393dc1f6648889961157202a49308ee109a27644e788038000, 0x202a3e949c7124c269440ac7d98000269240547d291dc200e4d789f48f721f66455c8df924c1fae4a9491f00000000154c00005110970160c24684bc09da000025d00000a0400002648000093216982800501000000002b58000096200009c712d11f4a4cd48039015273c48f88039157213446e49031007, 0x23d443d49c713751fae4f209a585a5000000002a984b80a2212342c184ed000012e800005020000132400004990000163c280800009760000000056b0a764d24803932c26ea4e7c7d293b226684e7880a933426e6426880392d126e64d2c91f134a200e4dcc91f101527ba4e748de93c9240c3ecc7f593e9, 0x23b83f5c00005a6097212e02a9848d0a2213b42c184ba0000000000004c900001264000052f0a02163c0000000000012ec25891dc2790426899a109825a24dcc9bb100723523f5c84d1206200e4054913120621344fa49a611b9237c3e949f4909a237a401c7d991a9205a488880a8fa5249842680000fb3, 0x26be46a88de92a42498477080384b909700000246800009da154c25d05110000160c00000000932000028005010b4c000029780000b4a12c400013b2200e4dcc84d00001fb04be484d1007266c48f88dc9374200e4f747d29206213446a4803901527b84d7800013c927664d7c9ef8fb31fd646a4996124c, 0x273e49308ee10071f664e389ba8fd921ea47709b98e62200e12e0000048d000013b400004ba0aa6000028880000992126400005000a02000000005a5000014bc2588000273c401c7eb923e21343e948dc9206200e405490313e92134401c8dc8fa51fae4f1c84d10071fd64ecc9af934c1fb04a909260fb3, 0x205a47a88d49222269a40549e411dc1cc24d2c84d05a6091a000027680000974000000005530000132425e00000a001404000000000000000000000000004d2c803800021344d287eb91b9240c426880a8fd7279248989af92061f4a3f5c9e391ea200e40b49e390f51f4a3f608de909a1fd64d249c71015, 0x21344f7499b13dd21344f71ac0800000004f7084d135e27ba4f70968935e21344e7496891b9273a481800011a9279240547d293c91fae3f609e3935f23d43f6480a93b31f4a4d7c7eb8fd8244442689e493b3202a4d7c7d2909823d43dc89e4124c27664d7c9a491be202a4a947d28fd82498477084d0feb, 0x271c401c80a93491f4a43d48f50fd82790401c9a49015271c3e9487a92222764493084d138e23d44dd480a939f1f4a49308ee134b200e40b4911139f1fb24d3480a91dc26964cd87311007091a000027680000974000000005020000132400004990b061404000000000000000000000009624d2c99b0000, 0x236448f880391b2237248188d490071fae4d7c9a4800027be40547d2937523d4488899a84ed0a7612e82d284bb0a04000026485a6093200002a985110000160c0000000000012c4000100721344d28803909a247c4b44803909a25a246e49f4900721343f5c7ec13b3278e4d7c9a48fa521ea3f5c9a49251, 0x244440547d2924c25f2401c25d056b000014ec00004c90000126425d85000a0200002a980000a22000025880002372401c7eb90f526ea3e947eb90f5200e40547d2922226e6401c8f510151f4a4d2c99b10070ad612e829d80000a0400002648000093200002800501097814440000583000012c40001374, 0x21ea46c88038fd723d443d48d90fa524444cd087a9007202a3e947eb934b2364401c99a10151f4a3f5c87a91b2200e4e789bb124c23b84d2899613e9247c0000000056b0000132400004990000140028084bb000000002a9800009620000903100721ea4e388d90fa523d4488899a10151f4a3f5c87a9007, 0x96212f0968937521ea4e7c80380001ee646a89d9139f21ea47a8803933423d4488899a10f521304d2c7d28fd726e64d2c00010f5200e40547d2934b249849448ee134a200e3f6480a924c23b83f5c9ee13742658401c0000502000013240000499000014002808000000000000000000096200008d91007, 0x235246c89a5100723b83f5c9af13742352401c00004c900001264000056b0a0214ec00000000000000025885a527904cd487a9007273c4cd49cf100700004dcc8d9000021ea49307eb9336249846c88ee10071f4a3f5c8ee13dc269443d48038502000013240000499000014ec2808000000000000000000, 0xb1e000000000000000000000004b100004f74926134a26e84ddc2c784990000140028080000b4a15ac000053b000012c48f5100724444d2c8038fd723644f709af0fa51fae46c89ce90070992000024c80000a0014042b580000a7600002d280000000401c9b990f5200e4d2dac091b200004930000124c, 0x29780000b1e12c400011dc22ae140425e052f0000163c2d30000096200009a5124c26bc401c8ee124c23b8401c7b911dc1cc24f248d490070a0014bc000058f000000000000000096200009ee91570000401c8ab93dc2498401c8ab934a26e847708039157249847709f493df200e455c2978500, 0x4b10000000000004b10976000025d800009621698803937526ea401c91f00000000000000004b10a5e000091f0000000012f0000052f0962163c730900727664d249c713c722ae401c91f0000]),
  (5,95,175,[0x201c1444000053909ce16240000000096e15642818000091a14bc0000000093214ec29d058109fe16842c1050409561534000000000000000098800000000000000018800000000000000002fa00000000000000006240000000000000000b2000000000000000016a00000000000000002d600000000000, 0x232c3ecc8ff91731fac46e481510d91f663e9485b120d0a72144427380000000162425b85030a0815642468582000014bc24c80000b0214ec27f8000000016842558000000015347d2917323b83e948dc8fb3241a40388ff902a232c3f58930900e248a40a885b0fd623d447708dc8fc823d43e9485b120d, 0x95614e400005a123b840387d290b623723ecc8dc90b6201c46587d98fa523d447707e4126121b23e947eb12450000139c28880000a0612dc2c48504000012342ac85810000126429780000a7413fc29d80000b0412ac2d08539000040388f511ea201c477085b0fd6241a40387d291731fac49148dc902a, 0x241a15342818000096e14440000581091a1624000000009321564000000009fe14bc0000539095614ec000000023b848347eb100e248a4834922900e237246e48b98fa524c23f588cb12611f6645cc7d2900e09ce00002818511096e000029d0589091a16042c1055909320000000052f09fe0000000053b, 0x1fac42d88070fa523b83f5890692450000153425b80000b02144424680000000162424c80000000156427f853a0a7214bc25585820a0814ec85b100e1fac4834922920d1fac40388dc8fa5248a46e480711ff21b23e947eb10b6201c49848dc8fb31f4a49847eb10b6201c40a88ff91731f4a47a87eb11dc, 0x162427f80000a74156425580000b0414bc90692451fac403885b0fa51fac47fc80711b923fe3f5893091ea1f663e9486c8fd6201c42d88b992611f4a47a88ee100e241a160825b854d0000000024685110000000024c85890a72000027f855900000000255852f0a0800008071261216c40388f511ea, 0x2c484ab000000002ac900e216c46e480711ff24c23e948f50fd61f6647a87d290d9216c16840000000091a153429d0539093214442c1000009fe16240000000095615640000504237242d886c9261201c498486c8fd6201c3ecc7d291dc241a491425b80000000153424685040000144424c8539, 0x9561604281858924c240387d291dc21b2000024685a10a0814e824c854d0000160827f85110000000025585890b02140c80711b92372403885b0fd623fe403893090d91fac498480710b624c23e9486c8fd623b840387d991ea1f4a47707eb120d248a00002d0848d000014e42a684990000000028884ff, 0x14ec24c853a0000168427f85820b0215342558503000014447eb119624c240388ee11ea1fac4364807053b0000141024c85a10000000027f854d0000160425585110a06000080711ea23d440388cb0fd621b2403890691dc1fac48348071196091a000000005a109320000000054d09fe00000000511, 0x95614ec00000000a0814bc27f8503000014ec25580000a7216848cb100e1fac483486c852f0000000027f853b0a06000025585a1000014e48cb100e0932160429d053b09fe000028185a109560000000054d23d443648ee120d201c000024c853b0b02000027f85a10000140c255854d000014e87d2900e, 0xb1200002c084ab000000002ac853a095615640000582201c45cc000055909560000000052f0ab214e800004ab0a5e1608000100e241a13fc29c80000a5e12ac00000000a7640388ee050309fe14bc29c8000]),
  (5,125,175,[0xa22000029c84e70b12140c00000000ad8000028204b70ab216080000581091a14bc29d0000000016900000000095615340000000000000000c4800000000000000017d000000000000000031000000000000000000000000000000000000b5800000000000000016400000000000000002d800000000000, 0x14bc00000000000169025580000a081534807117d216c40388ee1349216c4d7884a931f22e64038906935f210449400001324216c4c889118fa5248a3f588be11b900004ea884013341d6a3f589e49173212a4bb49228fa523724f247eb11be23b84d788dc8fc821b24f348d2908021044d7c8b990b6, 0x24464ea89af90b6201c45f49229250237e44b085b132222543f58922933422e642d880711bd248a3f588dc93c9264045cc000117d21004f2475a8fd6279a42508b990b626bc46e47d291ff279a3f588be105922e640389af85390a22139c28180000b12000029d00000ad812dc00005810ab200002468000, 0x22e647fc8de90b621b242009e68fd6269245cc9af10b627923e948ff917c24c800008ee100e234c46e48ff8fa526923f588bf131f241a4ea8911850309ce14440000000000016242c08000096e15b00000582091a00002ac80000a7400002978000000012ac2d205390000403890690b626be42548b9900e, 0x21004d247eb0eb522e64d7884a11ff24c83e949af11dc00003f588b9933409ce00002c105110000160429d0589096e1410000056c091a000000000000ab2000000000000a5e12ac29c80000b4847709069094216c4ea88b99223201c4cd08bf1250237e42d882c122322e64bb49e4900e26443e947eb11b9, 0x275442d87d2917c23b845fc7eb120d2754425080711a60a9a00002c080000a22000000004b70b120000000048d0ad800000000000000015640000539095614bc2c10504241a488c84a10b626684ea880710b6234c45f89281058216c46008b99245201c4f248dc92511fac4f248dc917d201c416085b10d9, 0xa9a000000000000a2212dc00005040b1212342c100000ad80000000053a0a7215642558000000014bc92293c924a042d8000100e234c42d800011b9279a403884191ff279a45f48ff9058201c42d88b99349264045f88be900e23b83f588b99264237a4d788ee100e216c42007eb135e22e63ad49af9094, 0x22e63f5899a100e248a465800000000a9a000000004b70a221410000048d0b1214e40000000000015b000000000956156400005032668425082c117e216c4bd892293cd24a246e47eb117d20b042507d291ff26bc4c88988120d21b23e948b991bd23b8403885b134921b23f588b9935f21284cd085b0581, 0x288848d0a7216082c480000000000029d056c095600002818559201c4658000117e20b44f2484a13cd232c491480711b924a046588dc934923fe44ac8d3100e21b23f58840105822fa4d7c8070fa522e63f588df135f23b848348cb135e21b24d7c8b98fd621003ad484a13c921023e9486c91bd, 0x23b84ea8988120d0b48160800004b70a9a14e829c848d0a22000000000000b1200000000000095615b02818581201c45f89e69196269247fc0001264234c3f58000132026be465886c905823b845f480710941f4a41647eb13aa244640388cb135f22e64ea87eb0eb5279242509e68000000000002a684b7, 0x84111ff232c4d7884a1083201c46589af925024c840388cb11dc22fe47709d511a6241a40388950fd6241a4cd098f9223232c00002d204b7000014e42a6848d000000002888000000000002c480000956140c2c0856c237242089a4919621284038928919626bc47fc928100e232c42507eb11be, 0x1fac494086c9196201c47708df0fd62792465892284b7000000002d2048d0a0800002a680000b02140c28884ab00000000000058900004c88840135e232c4d788ff9082234a47fc9769083275447708be8fd622544cd08cb100e0b0412dc2d200000a7412342a680000000000028885810a0612ac0000589, 0x1fac483498813cd000014bc246853a0b021690000050300001534255800000001444000100e26444d7c8cb13aa21b242088ee11a51fac000099013c9234a477092810d9232c4038922852f0000000024685a400001604000054d0a06000025585110a74000000011b9264442008cb135f26be420884011a5, 0x201c44b0928931023b83bd075a90d9241a46fc8bf900e262041649288fd621083ad890690d91d6a4164988100e22fe000092291801fac4834000105921b24c4075a8ef4201c49148bf92520000000000000000000000000000000000000000000000000000089591ff225440388d291962754420099a11be, 0x234a0000246852f0a08140c00005a400001608255854d000014e889591ff23fe46fc895900e000046fc9768f48201c4bb477a908324a24bb4807108321084770976908324a240388ee0f48000043648bf800023b840389289323241a3ad886c91dc22fe46fc807120d24a24c8c75a91dc21b200008bf920d, 0xa5e0000000134921004038922935e000015640000000000014bc25585820a721690807120d21b24f3484005590a061410000052f0000000025585a4000014e480711dc23b8403890690d9279242009e69196264046948071349091a0000281852f0000000000005a409560000000054d26684f2490690d9, 0xb12000000004ab0b0200002b6053a095615b02c080000a0815b025580000000156480712230ad814e800004ab0ab20000000135e21b2000029c80000ab212ac00005820a5e403886c9081269243649a49223201c45f000000000ab214e400004ab])
]

private def c2Chunk_7 : List (Nat × Nat × Nat × List Nat) := [
  (5,125,185,[0xb0600000000000099215ac00000000000126429d800009761234297800000000000276858f0978000000004b10aa600000000000000000000000000000000000000000000000000000000000000000000000000005400000000000000000000000000000000000000000000000000000000000000000000, 0x237246f484d11a81f663fac8ee1226200e47a89280fcf26ee46e480a91a91f4a425c8ab91dc1fd64d348f51007237c48889a70fcf237a494880a93781f4a425c91312fa1fd64940914100725f04a988dc91bd1f9e4818952124c26ec3e947d991ea24a03fac91112f8200e48f89a605110000000000004e1, 0x1f66488897c123e2698401c7d2909722ae3ecc8df0feb235246e490311aa1f4a425c8d40fb3237e3fac8de92a42450488897c0fa5213446a08dc91bd1fd6401c9261376202a494491f0fa5212e3ecc9a692062498401c95291dc25f440549a612281f4a46a07d992a426ec49488039226235448f89a61015, 0x200e48f88df00000a22000027080000000160c00004c9097800002b5800009320000000053b091a000025d852f000013b400000000b1e000025880000000154c00012062548401c8d4924c254c401c9bb134e1fd6489c8ee100724a24de07f59226237e401c97d11dc244c3fac8f5125024444be084d11a8, 0x1f4a4de08de8fb325484be89bb1007245046a480a91b9212e3e948ab92f924983fac8ee11be200e4a949a611b9202a46f49030fa525483ecc8ee0feb244c47a892812221f9e46a88de90152450425c7d29376235048987f59252200e4de097c12a51f9e48189bb90152498425c8ab8fb323d44be47f5934d, 0x26ec494480391dc25f24dd88ee1007244c47a87f592a6244c401c8d51250235047a87f592502444401c97c11be1f6648888d48feb247c4ddc8dc925021343ecc8d4123e1fd64d3080392061f4a48a097c0fb323504d307f591bd24a44a9084b8fa522ae4d347d991b9237c4818803924c235240549291097, 0x200e46f884c923e269c3f3c903137724a44054926122726f03e948ee12511cc24268968909825f43fac911134d2450401c91f11be254c000000004e10000000000000000992000000000000000126400000000000000000000000000000027680000000000000004b10000000000000002548493080391bf, 0x237240548d49251240c3e949bc12f9249842688df934d23b83fac97d11be25a2401c73092a5244446e497d1227202a48188d492511f4a493095312f92134477084c934d1fd64b4473091be200e48889bc10981f9e4ddc97d1206202a489c914124c1f4a49448d491dc21344be473092d11fd642609291222, 0x21324ddc8ee123e24a44be47d291b92132426084d1206237e46f87f5924c25f44a9480391dc24504ddc80a909824a446e47d292f926f0481884d134d237e49307f591be2132477080392a524504b448d490152372494484c8fa5240c4be4953109a24984d349a70feb23b846f8929100725a24a947309227, 0x240c488891411be213448f873092a51fd646e48d49377200e481892912271f4a4d34730923e213446f884c91b91fd64a949a71206200e42608d4924c1cc23e9491f134d26f042688dc91be237e3fac903109825f4401c926137723524be491f0fa524504d348dc909a254c42609030feb269c4a949261007, 0x237e401c911109821324ddc9688feb254c42609111007269c494491f12d126f042607f59222237e489c803923e25f4494484d12a5235248887f59377237e48f880392271cc246e4914109a24444a948d48feb247c4ddc73090072372489c92911be244442689bc12a5247c3fac73093772372401c97d1227, 0x13240000583000012f024c80000ad60000000048d0a76000000004ed000014bc25d8000096200002c7800000004260926124c1cc24d3480392f9237e477084c900723b84be49a7125123b8401c8df92f925a247709531251200e4b449a712f91fd6489c95312d1200e49449a7122226f03fac9689227, 0x237e4a908d41007235440548dc934c1f4a46f47d9909a1fd647708d411ea244c46e480a91a922ae4be49260fb323b83fac8df1007254a488884b92fa202a46f47d292a423544dd89a70feb2350401c92813781f9e48188de901525483e948ee0fb32134489891111a8200e48f897c000009c200002888000, 0x976000025e058f254846fc80391dc26ec4dd88d41007244c3fac8f511a8200e49408f50feb244e4888928923e1f6642689280feb2350401c8dc92221f664a9491f11a92372401c903125024503ecc97c0feb269846a08de925222ae3e949a691b9237c48187f5924c200e4ddc97c12521f4a4d307d991bd, 0x26983e948de924c1f6642687f5937623d4401c8d41222202a46f47d29378254846fc9bb0feb25f4489880391a824a0489c8ab92511f4a47707d991ea269a3fac91111be200e48f895284e10000000000005110992000000000000b0612640000000000015ac2468000000014ec27680000000000029784b1, 0x244c494491112f9244c401c8d4123e235248f89139007237249407f592f82372401c9030fb325f03fac8df934c235046f48df11b9254a3fac9031007249846a497c0fb3269842687f5924c200e46a08ee0fa526983ecc8d511bd269c4a9080391a826ec4be4903134d1f6649307f591dc254a401c8f51377, 0x24983ecc8ee0feb237c401c9529222202a4d309140fa5237a4a98952134e1fd646a8803922623504d3080a924c237a3e948ee0fb321344dd89111226200e48f88d405530000000000004c90a22000000000000932160c25e0000000012342b58000000013b429d800000000000258852f0000000025d9007, 0x26ec401c91111a8244e48888039251247c48987f5923e24a0401c8dc92a5247c3fac9bb91b9200e48187d9925023543fac97c134e269846a09a691b91f6646f89030feb2498401c9bb8fa525f04de07d9934c237e46f497d100723504be07d2920626983ecc84d0feb23b84a908f511a824a2455c7d291a9, 0x200e4dd8911101524a44d307d291aa237a46fc9520feb25f44dd88039228212e489c80a915724a23e948ee0fb323d446a47f59222237c401c91f10970000154c00004c90000000028880000932000000005830000123400000000ad613b400000000a7600002588000000014bc00012f923d4401c9bb11a8, 0x24a046e480392061f664de09280feb237e4be097d1097237c3ecc8dc92a51fd64818803924c212e49408dc8fb325f042687f5924c200e46f48ee0fa524504be07d992a626984d388de90072354425c8d48fa5240c4d347d9924c1fd64770952900723d4425c97c12061f4a4d309260fb321343fac95211ea, 0x23b84be47308fb323d44d348d4909a25a242609291007247c4a949bc00000000132400000000000000024c800000000000000048d00000000000000000000000000000009620000000000000004a908f51007237e425c92890072444425c9bb1222200e489891f13771fd648f88d490072372489884d0feb, 0x1cc24be49030fa523524d349260fb3254c46f88ee109a21324a948f510071cc24ddc968920621324be47d2924c23524d347d991dc237e46f884d11ea1cc24a9480392d124504ddc80a925124a449307d292f926f047707d9934d1cc247a884d11be25f44b448039098245048f884c9015249849449140fa5, 0x2498426084c91be23723ecc84c92a5240c42688df90982498401c97d122723b846e491411be1f6648189531098213449309a71377200e477092912271f4a426084c92061f6646f8953124c21344a949a711dc200e4ddc92911ea23523e94903134d26f03ecc92611be237e42688ee12a525f4401c8f51377, 0x200e48f884c92f92134489c8d4923e200e494473091b926f0426891f12271cc2401c8dc925125f44ddc91f109a1cc2489c8dc900723524944903123e1cc24ddc84d11b9237e489c8039206235249447d992a526f046e484d1377237e4818803922725f449309140fb323724a94953109a240c4ddc9a71007, 0x26ec48a080a924c26983e948ee0fb323d44a907f5909a26ec401c91f12260000132400005530000000024c80000a220000000048d0000160c000000009da15ac00000000962000029d800000004d348f511ea237e4d3480392f9237e4b44953100725a24be49a7125125a2401c8df9098247c4b449531098, 0x237e4be097d0fb3237249407f5909a200e49309a611b91f664a949030feb2498401c91391dc24a048a07d992f8254c425c9a71007237a49487d2920625f03ecc9260feb213446f480391ea254848187d291a924983ecc8ee0feb212e47a8803937724444be09290fa526984de08de91bf1fd6425c8d51007, 0x237a426880392a424444be07d291aa26984a987f5934e2548401c9291376099212ec00000000aa612640000000000014442468000000012f02c184ed000000002b584b100000000000053b254846fc803922226ec488880392f9247c3fac84d1226200e46e491f0feb212e46e48039206244c46a87f59097, 0x1234288800000000000276858300000000258856b000000000001222269a401c9bb123e247c46a480391b9212e3fac9531250269c46e484b8feb240c401c9288fb324a048187f5909a269847709280fb326f0425c8df9007235446f490311be1f6649307f59377200e47a89138fa525f049307d991dc, 0x244c3fac84d100724984be07d99097240c3fac9261007244e47708d50fb3212e4a9897c134e200e4d30929120624a03ecc9260feb21344d3080391ea237a46a07d292f826f0425c8df8feb237a4be880392a4249846a07d291dc1f6647a88de8feb21344a9080393760b1e000000004bb0932154c0000000, 0x200e46f47d291a8212e4a987f591aa237a401c95212f91f4a47707d991be1fd648888d4923e26ee00002c780000932000025d85530000123400000000a22000027684bc0000160c2588000000015ac00012222548401c97c923e21344dd880391b91fd6489c8dc9007240c4de07f59226237e49408d511b9, 0x237c46fc7f59222254a46a484d12d12130426400000000932000000000000000123400000000000000027680000000000000000000000000000012a4247c494480391b91fd64a98913134e26ee3fac903100724a248989030feb21344be08ee0fb326f049408df900725f44d308d4124c1f6647709a6109a, 0x1f66493095292a61fd647709bb9099213447a89138e61237c49307d991a9254a47707f591bf26ee47a884d0e61244e48889261228237c3ecc8ee11a9254a3fac8f50e6126ee42689111252244e3e949a6922823b83ecc8df0e6123d43fac95291a9244442689bb925225a249487d291dc269a39847d991ea, 0x24a246e484d11bf25f248188dc909924a24268903134e25f23fac91392a6240c4268928934e249842647f59206244e46fc84d124c24a24be89bb92061fd64a98913924c21344d3884c11dc240c4de09bb8feb249846fc84c109a23b842649288fb321304de09260feb26ee46fc8ee109a244e4be88f511a9, 0x1f6649308ee12f8200e4d309260fb31fd64ddc8f512272444494091411a81fd64d3080391bd24a43e948ee11ea23503fac8de900721344a9000004990000163c0000000091a00002a984bb000013b40000511000012f02588583000000009a692d125a246fc84c109a25f239848dc8e61213446e497c91a9, 0x25f049307f591dc244e47a89288fb323b83fac8d4100726984268928137825f03fac9a6100725f446f48ee0fb323d44a9491111a9200e48f8913849900000000000058f091a000000000000aa613b425d80000000144425880000000160c8dc900726ec4a988d50feb240c42689281226235046fc80392f8, 0x1fd649448ee1378200e494097d124c2350401c84d12f81f6646a48f51007244e48889140feb25f046a0803934c24a4477097c0feb244446a0803909a237a14bc0000000000012342c780000000000027685530000000025d84b10a2212f0000100721344dd88df92261fd649308039250244c46a09281007, 0x9da00002c78000000012c400005530000000092612f9200e46a084d1226200e46a092811dc244e401c8f512511fd649408f51007235042689280feb237e4be080391a8269847a89528feb24444ddc803923e235200002978000091a0000000058f000013b400000000aa600002588000097614449031226, 0x23d44ddc7f59222212e401c8ab91a9091a000000000000a5e13b400000000000163c2588000000000002a99097237e401c92613762498401c84b915726ec46a88039097269c3fac8ee1226200e47a892811dc1fd646a48f51007212e455c91313781fd649408df9007212e4be825e048d000014bc0000000, 0x22ae4a988039376269c47709bb100723d448987f5909723d4401c8d4915723543fac84b91bf200e494097d053b0978000000004ed0a5e000000000000962163c00000000000455c9a6900726ec477084b9007237e48988ee1097200e455c97c8feb244c47a88039250244448987f592a6212e401c9a712f8, 0x1fd6488891391bf200e48f892892fa0000000027680000000000000004b10000000000000002548477080391bf26ec46a4803915725f24dd88f51007244c48887f592a6244c401c9a71250212e3fac9111227200e455c92880000a7600002768000000014bc00004b1000000002c7800024984a9080392f9, 0x23d44dd88ab9007235248889bb12a6200e48989a70feb24444898803923e24a0000027680000a76000000004b1000014bc0000000269a47708ee11bf269a401c84c11bf23d446a480391ea25f2398492891ea200e398497c922223d439849289007244446a497c8feb244e4264911100724a24d3891f1378, 0x25f24d3800000000962000000000000000401c8df84bb0ad6000025884bc000014ec00011ea2548401c97c9222254c401c9bb11aa24444dd8803923e244c15ac0000000000012c429d8000000000008f5134d26ec401c8df915724a2401c97c84ed0000000025e053b0962000000000000a5e4a908df9007, 0x583000048f8952058300000000000123e212e12c40000000000015ac00004b1000015ac25d84bc269a488891111bf269a401c97c91bf247c4a98803923e]),
  (7,35,49,[0xae000002c10000090e14a400000000000000025b855900000000000058109fe1684000000008c4118424f8541000015bc0000000000000000000182000000000000000000000000c40000000000000000000000006280000000000000000000000025e0000000000000000000000015f000000000000000, 0x20544a888ea912823724c5c8b610af254440a88d391b922503e788f8916c263e41588ea93a31fac4f508f88f9e273c42bc93091d520ac40a89ea0fd621284e787cf116c215e4cd47dd12e62372469c8f8931f225049847cf132122d842bc87011b927a840a89cf12611fac4cd484a120d1f3c4dcc8578511, 0x205449847eb137321283e788ea93a3215e000028880000000121c00000000a52000000004b708c400002ac85810ae013fc00000000b421184000049f0b0415bc2a08000000045b0857909424c24cd493090941f3c4dcc9908fd6225047548b61096241a4dcc7cf13a32372483484b0fd627463e7885793d4, 0x26e644a0990916c23aa4dcc84b13a31f3c46e481511d51fac4f5084a139e23aa40a88dc9128262e45b085793a320ac4f507eb11f11f3c4cd485791a525cc469c8f88fd624c245b0990920d1f7446e4815139e212c4cd47cf116c26e642bc8700fba23e2469c98f9128241a3e788b612a2215e4f50870139e, 0x23e245b09309056205446e484b0fd6273c3e7899a90af25cc46e4815131723e244a0930916c264242bc8dc93d420ac47c49cf0fd6266a3e789069373215e15c02310511090e00000000000000014a425b80000b0200002c1055909fe000023080000000168424f856f0000000000005411f3c45b099a9094, 0x225048348b611d5254446740000000090e144400000000b02000025b852908c40000230800009fe15640000000000015bc24f85a10b0400000000000263e42bc7cf116c264242507cf116c215e48349b9909423aa4e8c84b0fd623aa42507cf13d423aa4e8c84b11b927a83e789cf102a234e4b987eb1128, 0x1f3c4674906932122d84a888ce8fd6212c4e8c84a13d423724e8c8ea8fd622d83e7884a139e205441589ea1096273c47c47cf133527a846e481511f11fac425899a8f9e26e646e497311a7262e44a07eb126122d848348ce8fba21c04e7882b133524c23f589b98f9e274647548d28fba21c040a8930931f, 0x23723f5884b116c266a40a88dc92e622503f5898b9261233a46e48151056273c47c484b0f9e26e64834870139e23e240a882b126126e63e7884a13a308c4121c00005810a22000000004b70000118429480000b0413fc2b800000ab215bc000049f000000002d0800000004cd48ce916c1f3c48349b9916c, 0x273c47c47eb109622d83e789b99094273c40a882b133524c242589b98f9e241a4e8c24385810b0400000000511096e11840000000000014a427f8000000015bc0000559093e000023100000000168498f919d21284dcc8ce8f9e241a4c848ce932122d83e788ea92a223aa3f5884b13d42372425082b13d4, 0x22d84e8c7cf109427a8150400000000000118425b851100000000231000009fe14a42b8056f0000000024f8559000000002c10000241a46747cf13a3233a45b08ea92a2233a47548b60f9e23724b987eb13d422d83e7884a119d27a83f5884b139e23e2425099a912823724b988b60f9e262e4674930902a, 0xa22000000004ff0b0415bc29480000000127c00000000ab20000000119d27463e788ce91d5264247548ce92a21fac45b08dc8f9e25cc41587eb139e212c47c484a11b9273c3f588b61096233a4dcc97311f122504c5c7eb131f241a4674870102a266a415893090961f3c4e8c8ea91f1266a40a89309056, 0x212847547cf119d254446e47eb116c273c42587cf119d23723f588b612e623e23e78930939e20ac3f588f89335212c4dcc84a112825cc47c47eb116c262e467498f920d205447c499a90561fac45b07cf119d2746425099a90e0205449849b99056274642587cf11d527a800002a08461000012dc0000000, 0x22d84b988f88f9e262e3f588b61335212c467484a11f11fac45b098b8f9e263e483499a90561fac498484b120d27464250815126126e641588b610961f3c46749ea00000b04150425b800000000000000051109fe15bc0000570000014a424f8000000000002310559274642508ce932123aa3e788ce93d4, 0x22d847c4973119d1f3c4cd47eb105626e6467490691f122d83f589309317263e4694815137324c23f5882b109627a8475489410e0262e45b07eb0f9e23aa4c848d28000000012dc2a08000000000002b784ff0a2216082b800000000127c29480000000160400013d42128467495111b923723e788ce92e6, 0xa5246e48d28f9e266a47c48ce91f125cc469499a8f9e212c4dcc93091f1233a3e789309317234a45b09309317233a3e78906931f26e63f5882b13a3233a3e7884b11d50b0412dc00000000a8215bc00004ff0000000028880000000127c00005810a52000023111d5234a3e789cf11b9233a46e495111a5, 0x1f3c475484b05a1000015bc000000009fe150400000000b04160424f8511000000000000461234a46e499a8f9e23e247c48ce92e6234a3f589b99056274648348b612611fac483498f91a521c045b098b919d1f3c475499084b7000000002b780000a8213fc0000462000015c0288849f0b0200000000000, 0x8c200000000511234a47c49b98f9e24c246749308f9e241a3f589d1905627a84258870119d262e469498f91d50ade1684000000009fe000000005410b0215c024f8000000014442308000212c4cd48f88f9e26e641589b98f9e27464b988ce9261234a48347eb1261233a48348d2931f21c04e8c7eb13d4, 0x24c24e8c9308f9e20ac4f5093092e6234a3e7890691a71fac43809ea120d1f3c4e788ea8581000013fc2d0800000001184000049f0a8200000000000000047c49b990561f3c4e8c93093a31f3c4f507eb119d241a46948ea90e01fac4f507cf139e212c000000005a109fe00002c0800008c4150424f8000, 0x1261234e3e789ea120d27a83e7882b139e234a483498b91a723aa13fc2308000000000002d0849f0000160800000000a824a888d392611f3c415887013d4241a4e787eb120d262e47548d3800009fe000023085a10000118824f857000001504000000026e647c48f892a2234e3e7882b13a3, 0x23aa4cd482b00000000156424f8000000015c02c105a127a841587cf120d273c43807cf11a723aa4e788700f9e266a415800005590000000024f846200001684000000020ac49847cf12e6234e4b987cf120d262e43809068f9e20ac475490690e0273c475482b13350ab2000000000000000127c2d08570, 0x529000014a42c085700a52000000004620b0244a098b849f0000000000005700ab24cd48ea91d5262e44a0000049f000000002ac80000b043e7887011a71f3c44a00000000093e156423105700000000098b91d5]),
  (7,35,77,[0x29d0000090e14a42ca000000000000255854d0000164c000053909ce1624000000008c4118424f854100000000000000000000000000012e000000000000000000000000b50000000000000000000000005540000000000000000000000025e00000000000000000000000189000000000000000, 0x201c4a888af10a1225046e495091f1254440388ea915e237244a07cf11a625ea41588ea900e26683f209e391f126e841549228fba264045ec8dc915e21424bd49228f9e25b0469884a91b91f744f1c8071374248a4e5483f91ff1f3c41548dc9095278e3ee89ba100e21423f208ff907f273a475499a0511, 0x201c49149ca939d20fe3e788ea933420aa000028880000000121c00000000a52000000004ab08c4164c2a685390000139c00000000b1211842ca049f0a7400002a08000000041548f891f120aa4dd083f92451f3c4e54922907f272a3e789ce92d81f9047fc89411d5234c4578850939d1f904cd07cf1055, 0x1f3c44a096c11ff23aa3f208ff939d26684154807115e26684f1c83f8f9e23aa40388af1128254247c4922933420ac40387e411f126e84e5482a917b264046e48f88fc82250469896c11ff1f7446e49e3937421423f207cf11ff273a41548dc8fba22f6457897a90a123fe3e788d312a223aa4f1c84a8fba, 0x225047c48d31320237240388af12a1214244a092292d823724f1c82b100e23e24dd07e4139523fe415484a8fba23e24dd082b100e272a3f2083f91d5266800002310511090e00000000594000014a425585930a72000029d054d09ce000023080000000162424f800000000000000054126e841549ca907f, 0x248a4bd489410a12544449c0000000090e144400005940a72164c255852908c40000230800009ce153400000000000000024f85890a740000000000025ea4914922939520aa3e788d312d823fe41fc7cf11ff273a41548ff939d20fe3e788ea933421423f208ea933420fe3e789e3900e22bc4c808dc8fc8, 0xb2800002c4800000004e549228f9e20fe4e748d30f9e23fe449c9ce91ff1f3c4cd08ea91ff25b046988ea92a2224e3f2085093341f3c41fc9e391b9266847547e413c723723e7883f937423724c808af11f1254244a07e41245234c3ee884a9374201c41589ca92451f904e748ea917b1f7447c48af100e, 0x234c3e78951112721424cd08ea907f278e46e48ea8fc8214246e47cf107f26e841589e391b921424dd08f88f9e272a40388dc93201f9047c495091a6248a449c84a937422bc41589ca92451f904e747cf107f08c4121c00005390a22164c00004ab0000118429480000a74139c00000000a9a0000000049f, 0x214246987cf11b9224e4c807e413c723723e789ba107f23e24f1c7e410a126e83e788f8907f272a44a08dc9320234c47c47cf12a1224e491424385390a74164c2ca0511095611840000000000014a4273800000000000000054d093e000023100000000162497a91271f3c47fc96c11ff1f3c41fc8ea92d8, 0x23724dd08f890a1272a3e78922939d264047c49508fc8248a469897a91ff224e45789ca924520ac4e747e411ff26683e7883f85410000164c000046109561444000000008c400002738529000000000000000093e15342ca00000a7400008ff91271f3c4cd08ea93341f3c41fc9e391a623aa4a8889391b9, 0x272a42847cf139d20fe44a099011f11f9046989509245224e4bd48ff85930a8211842ca04ab0000000028880000000139c29d00000a520000000049f000000002a6800000003e7889392d823aa4a888508f9e20fe46e48ea93c7237241fc9ba0fc8234c3e78990112723e241587e410a123e23e789ca907f, 0x21423e788ea93c7000014e82a084ab0000000000000000a22139c000000000000000294849f000000002ca04620a9a4cd083f912725b047547cf11d5278e41fc8508f9e224e4a888dc93c721423e788dc937420fe3f208dc937421423e788f8939523723f208d3132021423e78893924526e841587e411f1, 0x27385110a7400000000000093e14a400005940a72000095111b923724dd083f8f9e224e4c808f890a11f3c47c49ca907f264047c47cf1127254249148f8939521423e78922939d20fe3f208d312a121423e7889392f523fe41587e41245273a42847cf11ff266841fc922939d20ac3f208ff9334, 0xa7214a400004621f3c46e489392a222f64dd0850939523e23f208f88f9e21424e748d31320224e3e78850917b272a41589ce92451f3c4cd08ff91f11f904914950912723fe4bd48bd900e248a3f2082b13341f3c42849e391d522504a848d30fc823fe449c7cf10a125b045ec0000000095615040000000, 0x1504273800008c400000000511093e14e400000000b2814a48dc917b1f3c4e548f8912721424c808bd93951f3c42849ce924523e2449c7cf1245254245ec7e4139d248a3e78850933423fe469892292a1224e3e7885092f522f614e8255859400001504000000009ce000000005110000000024f8000, 0x25ea49147e413341f3c4f1c85091d50b12165000000000000139c2a08000000014e829c849f0a220000000000008c24e548508f9e23e24e748939320214245ec9ce90561f3c4cd08ff8fc8248a4cd07cf10a1278e49147e4112723fe4bd48bd91d5234c4a848ff91271f3c42848bd92d8095600000000000, 0x14449ce90a11f3c491499a12451f3c45ec8ff933420ac3e789e390a1224e4a848ff917b25ea42847e411ff278e3e788ea9374214200002c480000000139c00000000a8214e4000049f0000000028884610b2842849ca91f11f3c4e7482b139d1f3c4cd09901127248a45ec8508fc8248a449c8ff917b, 0xa82164c00012a222bc415899a1245248a3e7882b13c7264045ec7cf11ff22bc42549e391ff1f3c4dd08ea85390000139c2c4800000001184000049f0a82000000000000b2647c49ce90561f3c4cd092293341f3c4f1c7e4112723fe45ec8ea85940000162427380000a7200002310541093e00002308000, 0x20ac47548ff90951f3c457882b13950a9a000000000000000127c2c480000b2600000000f9e22bc4f1c82b137422f64a848af11d509ce118400000000000162424f80000a74164c000054120ac45789229056278e42548ff8f9e26e83f20950917b23aa457800004e7000011842c4800008c4127c0000000, 0x93e0000000054d000014e89ba11ff22bc3e788ea80000b26127c2a6846200000000000115e25423e788af1056000000002a6849f0b260000000053a0b123e788af11ff1f3c47549ba1095272a4158000054d0000000024f84620b261624000000022bc41587cf132023fe4c807cf115e254242548ff9374, 0x14a400005290a72000029480000000118829c912823aa475489412a1093e00000000000000015349ca91d523aa4a848940000]),
  (7,35,119,[0x90e14a40000593000014e4264856b0000000029d000009561534000000008c4118424f85410b280000000000000000000000012e000000000000000000000000aa8000000000000000000000005a80000000000000000000000031800000000000000000000000130000000000000000, 0x264a3f208ea91b923564a848f8912922bc428499a13741fd646ac9ca8f9e20aa3ee8951915e22f647c47f591ab21dc4bd491112a31f7446e48f8917b25b047fc8d58f9e22524c9482b91b91f743f209ca907f1fd64e7491113e220aa47548dc905726e84e547e411ff273a3fac8770f9e23aa415499a0511, 0x23e24e547e411ff273a41fc7f5933420aa000028880000000121c29d05930a5214e42ca04c908c400002b58000000012ac00000000a9a1184000049f000000002a08000000041548f890ee23fe3e788d590ee273a4f887f592f5235644a48ea907f24443fac7cf133420aa488883f93e226683e788dc9374, 0x23fe3e788ff939d20aa4e748770f9e24444f888d592f524443e7889491d51fd646ac9f110ee1f3c4cd082a92221fd646ac99290ee22524a8c8dc93e220fe3fac8ea93341f3c46e49ba10551f7445789ba10a11f904e5483f8feb23564e748dc8fba22bc4a84850917b25b047fc7f591ab23aa4dd082b8fba, 0x23e24e5482a92a323723fac8d591f11f3c44a496c11ff23724dd083f8feb272a43b87cf11ff273a41548af139521423f209ce907f1fd646ac9f110ee1f3c00002310511090e164c29c8000000014a4264800000000000000056b0956000023080000000153424f80000000165029d0541272a415489492d8, 0x1fd641fc9ce8f9e27c4488829c8593090e144429d000000000000264852908c400002308000095615ac00000000000000024f854d00001650000000025ea488891113e220aa43b87cf11d526684c948ea8f9e225246e48d5933421dc3e789ba10551fd646ac95190ee22524a848f8907f1fd646e49ba0f9e, 0x2a680000a7447fc96c0f9e21dc48888948f9e25ea449c9f1122221dc4cd08ea922225ea3e788ea9325224e3fac83f91d51f3c43b89ba11b9266846ac83f937423723e7887713951f9042848dc8feb20fe4e548f88f9e273a45ec7e412a323563fac8f892a1225243b88939374237242849ca91ab, 0x272a47c48dc92a323563fac8f892a122523e788ff8fc821424e548f88feb20fe4e748ff8f9e244445ec7e410a1254246ac7f591ff25b044a497a9127272a47c47e410a1273a46ac7f5907f27c443b899a11d508c4121c00000000a22000000004c90b2811842948000000012ac00000000ad60000000049f, 0x1fd6488889492f521dc449c99284870000000000000000a22132423080000000000029484ab000014e800000000ad6127c0000462000016502a693e22444488897a91271f3c43b899a11d522523e788771325224e4cd08ea8f9e21dc4dd08dc91d5264a44a47cf11b92546449c7f5907f26e846e47cf10ee, 0x93e15ac0000000000014e499a11d51f3c43b89ba11291f3c43b8893937423723e789ca91f11fd641fc9ca8f9e21dc4e748dc92a3225247c4950912723fe4e548d58feb273a47fc7cf13e221dc3f20850939d1fd641fc9f10f9e24444cd08f892a1235647fc96c112924443e7889391d522f63f2085091ab, 0x224e4c948ea8f9e26e843b88dc907f26e83e788dc90ee272a4c9489491b91f3c4a8c89390ee23723fac9ca907f23e23e789ce90ee23e23f209ce90a123fe3fac9f1107f1f3c415c9ce8fc8235642849f10feb24444cd09ba05410000000029d0461099214442ca000008c400002558529000000000000000, 0x20fe3e788ff93e221dc47c47f59129254247fc7cf112725b048889ce90a11fd647fc9f1107f1f3c488899a10ee1f9047fc9f110a11fd6488899a107f1f3c47549ba00000a82118400004c9000000002888000000012ac00000000a520000000049f000000002b585390b2843b899a12f5224e43b87cf11d5, 0x24443e7897a91d51f904f887f59222266841fc8ea937421dc000000005410992000000005940000144425580000000000029d0529093e000029c800008c415ac9ba10ee224e4c948770f9e23724e5487711b91f3c449c95191f1272a41fc7cf11f1273a43b889492a323e23e7889392a121dc3fac8f8939d, 0x1f3c41fc8ea8fc823fe4a8489490a125b0449c7cf12f522bc000000004c90a8200002ca0000000012ac2888000000014e4000049f0a52000000000000b263e789ca91b9224e43b89ca8f9e273a43b889491f1224e4a848ff90a1225247fc7cf112725b04e747f593e220fe3e7891110ee235647fc89492d8, 0x1f3c475497a915e0000132400000000a82000000004ab000014e428880000a74127c00000000a52164c23112f522bc41fc9ca91b923723e7883f939d264a449c7cf11f122bc42849ce91f11f3c4f888ff8feb21424a8c89391ff2542457895191291fd647fc8938f9e24444b6082b93e223fe3fac99a1222, 0x273a47c483f93e227c447fc85093341f3c47fc9508feb2142449c8af04c9000014e800005940a8212ac29c846200000000288849f000000002c980000a5241fc9ce91f11f3c4f88951912723fe457885093e21f3c4cd09110feb2142449c91112d822bc47fc7f593341f3c41fc9ba115e254244a49111127, 0x127c29d05930a221184000132523e23e788af12a323e24f8883f91ff21423e788af107f26683fac89392a11f3c48888af11ff266842849110f9e26e8475482b8feb244442849ba0f9e20fe4e542a680000000000029c84ab0a82000000000000000127c28880000b26000023091b9264a3e7883f915e, 0x9561534000000008c2164c24f85410a740000000000021423e7895190a1244447fc99a137420fe415c7f58f9e22bc4e54000053a0a9a12ac0000000000011882a0849f0b26118400000000a2242848ff93e2266841fc893915e2542488899a137421423e788ea80000a9a14e42ca04ab000000002a08000, 0x214245ec9518f9e26e84284911115e24443e78950917b0956118400005930000153424f8000000000000000541264a45ec850933423fe14e8255859408c215342c98462093e00000000541000000009f111f1266845787cf11ff254645788bd8feb20ae4dd09ca91d5224e3fac91110a125b045ec0000000, 0xad61188000053900004a8c8509222272a42847cf117b254247542ca00000ad6127c0000000000000002a6937421423e78911139524443e788bd90a10b2615ac0000000093e1188000054d000000008ff93741f3c45ec85092a3244445ec950856b0b28164c0000000093e153400000000a7400008bd91ff, 0x29493e220ae00002948000000046ac9f105290000000023100002356475424f853900000000000056b20ae4e747cf11d52356000024f80000a7215ac00000001f3c4e748bd91d523560000000049f]),
  (7,35,133,[0x581090e14a42b80000000000002708583000015bc00000000962154c000000008c4118425b8559000000002c1000000000000000012e000000000000000000000000b580000000000000000000000057c000000000000000000000003100000000000000000000000016c000000000000000, 0x1f9e45b085791a523723e78950920d263e47548b611b9234a4a847cf117d25ec42507e79334200e4f20840120d26e6415490312f7237245f0906916c25ec401c8d292e61f3c48f88408fd627903f3c9b990af240c4e8c840123e1f3c47548dc93c81fac4dcc7e7916c215e401c91f10802696415499a0511, 0x241a3f3c9d190af269642007cf11d52668000028885810000121c00000000a52000000004e108c415bc2c18000000012c42c100000aa611842b804b7000000002ac8000000048349b990801f3c4e8c90313a31f3c4d2c80391a5247c45f48ea92e6247c46948ea917d25ee45b09a5900726683e788dc9055, 0x240c4e8c8400f9e247c401c91f134b21004cd08579007234a4c7c8be91b91f9e45b099a10af27903e7890691d51f9e45b097b91a5241a3e78903133421283f3c8dc900726e642009d1905522f84bdc8dc8fcf241a469497b117d25cc48f87eb11b9279042509b99007240c3e7891f134b20aa4f208408fd6, 0x25ee46e47e7916c254242bc8d292f6240c3e788dc93c821283f3c9069373200e48189d1908020aa42047eb120d26e642507e793a3215e401c91f11d5266800002310511090e000000005700b0414a4270856f0000000000005830962000023080000000154c25b800000000000000055926e641548be92f6, 0x15bc270852908c4000023080000962160c2c100000000000025b8553000000002c0800025ec481890313a320aa3e788be92e6247c42007cf123e2696415491f134b21003e788ea9334200e469498f91d51f3c45f48dc90af200e475499a10801f3c4f2082a931f215e401c8d292f7237245f4950920d, 0x25cc449c9a58f9e21004cd08ea9007266847547cf108027904cd080390af279046e47cf137322d846e497b91a5200e42bc8be9206237245b07e7920d25424694903117d25cc3f589b9920d1f9e42509d19007269642008ea917c241a4a848b60fcf240c46948578f9e263e449c0000000090e14440000570, 0x23723e788401373241a42509e410af26e648347cf108027464bdc8b612a1234a401c85792f622fa48f8840937321284e8c9031007215e4d2c7cf11d508c4121c00000000a2215bc2c104e1000011842948000000012c400000000b06000000004b70ae016042a98000000048188938f9e269648f88be923e, 0x241a4694903100725ec45f491f0f9e241a45b090311a525ec401c857917d25cc4c7c2438000000015bc2b8051109c211840000000000014a42588000000000000000583096e160423100000000154c7cf123e247c3e788ea92e622fa4c7c89390af266842009e411b9200e47547cf11b925ee449c8ea9007, 0x200e48f899a0f9e21001564000056f000011842708511000000002310000096214a400000000b04160425b85830ae0000000000001f3c4cd099a0f9e279045f48ea9127237242bc8be91b9224e4bdc80393c81f3c4dcc840120d2790401c9b98f9e241a42009d191a5237245f49068f9e2542449c903116c, 0x240c4d2c840056f0ab211842b804e10b0400002888000000012c400000000a52160400004b7000000002c180000000420091f10af23aa3e788ea90af27904dcc803931f22fa449c90690942372401c7cf13a3210046e484a137327463e78903134b25ee3f3c906920622fa4bd891f112722d842049d1934b, 0x2790420000000000ab2138400000000000000028884b10000160400000000a5212dc00000000ae011882c193342100449c97311d51f3c47549e41080279042bc7cf11b926e645f498f91b91f3c449c906900723724dcc8578f9e274642008dc900722fa4bdc8579127254248189b99094200e48349d18f9e, 0x962144400000000000000025b8529000015c00000000263e46e48dc9373210042bc7cf120d27464bdc9068f9e224e481890693a3215e3e789a59080200e45f495090af224e4bd891f1094200e48189a58f9e247c4cd084012a1240c401c8be923e1f3c449c97311d5240c4d2c84a1007266842bc7cf11d5, 0x11888ea92e61f3c42bc8dc91271f3c4c7c8be1373237242bc9d1920d23724c7c7cf120d25ee45f08039094241a3e78857934b240c4e8c9069094269648187cf10af26683f3c8409206200e425099a123e1f3c4f208d28fcf254245f4803923e25ec449c857917c0000000027085590b0400002c08000, 0x15c02949373237246e498f917c1f3c42bc9d1920d224e3e7885792f722f84e8c9068f9e215e4d2c903120d25ee449c7cf1206254245f08039094269648187cf10af266848f890312a122fa401c91f12f6224e3e788ea800009c215c02c08559000000002588000000014440000000096e00000000529, 0x212848f87cf13c8215e154c2b800000b0400002588559000000000000000096e14440000000000011849d1920d1f3c42bc9a591271f3c42bc8be134b240c3e7899a123e200e425099a0f9e215e4f2090312a1224e48f897b117c23aa13842c08000000000002ac84b10000118800000000a2212dc0000582, 0x247c4f208579127254248f87cf117c25ec42bc803923e279042507cf11d526e642bc0000553000000002588000000015640000000096e0000000051108c215c085793a3263e45f08578f9e241a45f097b920d1f3c4d2c857920621284d2c7cf1206215e4cd097b9127240c3e78950917c215e48188039334, 0x22f8475497b116c000000002588553000000002308000096e15640000000000015bc7cf1334240c45f085793341f3c4f208579127247c45f097b11d50ae000002a984b10000000000004620ab212dc000046100001608288934b215e45f097b90af1f3c481899a10af240c3e788be12a1247c4cd084a0f9e, 0x1f3c42508b613c8247c42509b984b108c2160800000000aa612dc00000000ade00002ac9094279048f87cf1373254245f08ea916c000012c400004610aa6000023104b7000000002ac856f0b044c7c8b61094266848189030f9e21284f2097b917c1f3c48f88b61081279048f87cf137323aa401c91f12a1, 0x4dcc91f05810ade12dc2c184620000000000010811f3c00002c10583096e15bc2c080000000154c91f11d526e64e8c84a00000b06000000004b708c415bc2a9858100004bdc91f0f9e22d84a8491f1373212847548408f9e22d842509d18583000000000000000096e154c000056f0000160490312f7, 0xa524d2c84080000a52000000011d5269614a4000000008c400008d291d523aa469495084b70000000000000000b064bdc8d29081274647542c104b7000000002c18000]),
  (7,35,161,[0x164c0000539090e14a4000000000000000276858f0b2800000000000099215ac000000008c41184255854d0000000029d0000000000000000155000000000000000000000000c48000000000000000000000004c0000000000000000000000002d40000000000000000000000018c000000000000000, 0x1fd644a48ea917b23723e7896c11ab25ea475489491b922f64b607cf11ff264041fc7f593e2202a4e5484a91ff1f3c43b891111d527c43fac9ca901523fe42549ce91ab21dc4f1c99291b9234c47fc8949320202a48889518f9e249846ac8af13951f904e747f5922220ae4f1c9261095266c3e788770511, 0x1fd64e7480a9222278e3e788d5933621dc164c28885390000121c00000000a52000000004ed08c400002c780000000132429d00000ad6118400004ab000000002a680000b2846ac9ce90951f3c4f1c91113c71f3c4cd880a917b249846ac87712a3249845ec8ea91ab264a415c80a93361f3c4f8887711b9, 0x21dc42547cf124c266c493099b10951f3c4f8880a917b25ea47548d590ee20ae40548ea93e21f3c4e5487711d527c4415c80a93951f3c46ac9ce8feb22524c948dc917b23fe3e788d590ee20fe3fac8dc9395202a4e7484a8f9e278e43b899291b91fd644a48ff917b264048888d592a3249846e49ca907f, 0x22524b608ff917b26403e788d590ee23724e5483f8feb23fe4e7480a9222212a3e7899b10ee21423f208ff939d20fe3fac9e3905724984cd87cf11ab27c400002310511090e000000000000a7414a4276800000001650000058f099200002308000000015ac255800000000000000054d264048888d593c7, 0x12ac2b58000000014e42c9932021dc48889e390ee1f3c46ac951924c212a3e788d5933621dc493099b10951f3c47549f1101522f64bd48ea8f9e235646e497a91d5202a45ec99291b923564b608ea93e220ae40548dc93951f3c47fc877107f1fd646e49ca9057202a4e7484a91ab278e4c948dc8feb, 0x23724c948bd901523fe46ac8af0feb20fe4e748ff9015278e4cd88af11291fd647fc96c117b24444930951915e273a47fc7f5907f278e40547cf109527c4475485092d822523fac911117b23563e788ea92f522bc000000004870a2200000000000000013b429484620b28118400004c90b1e14e80000000, 0x25b045ec80a9222264046ac926115e21423fac83f93c72444405482b93361f3c4f888af0462090e00000000511000014e8276800008c214a4000000009920000000058f0000000025580000a7215ac2c98000266c493092612a322bc3e7884a93e222bc4f888ea8f9e212a4e549ca91b9202a415c9ce8f9e, 0x9da118400000000b2814a4264800000000000000058f095614e42310593000015ac7cf115e24984f888ea92a323aa4bd48af10571f3c42549ca915e202a46ac7cf11b9264a45788ea939523723e7884a939d23fe41fc80a9057273a46ac7cf1095278e46e49ce91ff202a415c9e392221f3c4cd899291ff, 0x164c000000027c44e548d5915e237247548dc915e264a4e549ce8f9e23fe42548bd91ab23fe3e7896c12221fd640549e3905723564cd884a939d278e405491110571f3c49309f1112922f6488880a932024983e788af11d5214248888bd9320202a46ac95191d522bc4bd42438000000000000000511, 0x202a4bd48dc915e23fe41fc8dc939d1f3c4f1c84a91b920fe40549e38f9e22bc4cd89928feb22f648888d593202498457885091ff278e405499b10571f3c4f888ea91ff21423fac99b101523564f887cf1095272a15340000000000011842768511000000002310000099214a400000000a7414e4255858f, 0x1f3c45788ff91b9202a4c948ff915e25b04e7483f91ff278e3e7891110951fd647fc83f9015266c415c8af13e2278e42849111336202a493082b8f9e272a00002a68461000013b429d00000a2200002ca04c9000000002948539000012ac00005930b1e0000000115e212a415c8ea93952356415c7cf139d, 0x25b048888af132024984f1c83f9222266c3e7892613e2212a45ec96c1015235649307cf115e254647547f5922220fe40549f110571f3c45789ca9095000000002a684ed0000000000000000a22132400005390000000029484ab0b26000000004620b1e45789518f9e22bc42549ca905723724e748d592f5, 0x1f3c415c9f10feb21424cd8911107f27c449307cf139522f63fac85092d8202a4930990115e23aa4698000000009da153429d00000a7200002648511000000000000593095614a40000000000000008af12f51f3c457884a939d20ae47fc9e391ab264a3e788af1222202a46ac82b8f9e266c42548ff9015, 0x202a41fc8af1057272a488896c11ab202a4c807cf11d5234c000027680000a72153400000000992165000005110b2600002558000000014a40000462272a47548ea92a3234c45787cf11b925ea4e748af0f9e20ae47fc8dc92f522bc3e7899291a6202a41fc9e391ff20ae4cd891113c72356405483f915e, 0x278e47fc8ff915e1f3c488880a933622bc3e789261336202a41fc9f11057272a46ac91112d822bc4c808d311d509da14e4000000000001534264800008c4164c00005110956000029d0000000014a49ce91b923724bd48d3115e1f3c47fc99291ff264a45787cf12d8202a41fc99b122220ae493099b11ab, 0x20ae00002b580000000132400005930a9a000000004ab0000000028884610000415c9e392f5234c47fc7cf11ff234c4c94992915e24443e7896c1222202a4f8883f924c20ae42849f1101522bc41fc8ea939d0ad60000000053a000013242a685940b26000000004ab0a220000000000008c246e48d30f9e, 0x956153400000000000000091111a622bc49309901015272a475482b8000000015ac264859300001650231054d0956000023080000a7414448d311ff1f3c4cd882b91ff234c4c94911115e24443e788d312d8202a4f8883f8f9e2498415c850915e25b049307cf132023aa4f8880a924c272a41fc8ea939d, 0x16502b584ab0000000000000000a9a4f889110f9e20fe4e549ca924c1f3c4e7492612d8234c4754894800009920000230856b00001188255800000001534000053a266c47fc8ff92f522523e7883f93e22444488899291a61f3c49308af101521424b608d313200000164c264856b000016502308000, 0x956000029c8000000015ac8509129273a3e7883f80000b1e00002ca04ab08c400002b58539000041fc9ca9325225249307cf124c22524b609260f9e273a41fc8ea90a1273a3e788ea907f278e163c000000000000000255856b000000000000539225248889111129264a4e547cf124c20fe1324230853a, 0x16500000529266c4284000052900000000294859400001188000117b23aa42848bd92d80956000000000000000163c992917b0a7412ac2ca00000b1e0000000139d24983e7885093c70a720000255858f08c40000000000024984e748508f9e278e000029d058f])
]

private def c2Chunk_8 : List (Nat × Nat × Nat × List Nat) := [
  (7,49,77,[0x140c29d0000091a14bc000000000001604255854d0a0800002c10539096e156400000000000000024c853b00000000000000000000000000017d000000000000000000000000b50000000000000000000000006200000000000000000000000031200000000000000000000000164000000000000000, 0x212847fc7e4134920fe47707d293aa26403f588ee11a525da3f208dc91a623d442548ee0fd6275442508dc8fc8279a3e9490691dc212a4ea87eb11b921284f347e41335216c4d287d992ed22f646e47eb1310234a47a88d3131f22e642d88cb10d9279a3ecc8f51095266a3f589a5107f26923e948b98511, 0x1fac469497a920d234c4c7c8ff9173216c140c2888000000012342c100000a5e160400004ab000000002a68539000012dc00000000ab2000000004990a74000029d80000a0842d88f51173216c4cd47d292f522e642d897a8fa5241a45cc98f907f241a3e949a510b623fe483483f934a1f4a45cc85b1349, 0x216c41fc7d29349216c4c7c8ff9173264047708ff93491f4a45cc9d510b621283f209d5107f1f4a46e49e6932023b8469897691b91f4a45cc8f511dc27543f208dc93cd20fe3e9499a90b6212a3f589e690941f9047a899a8fa5241a4d288dc93cd1fac47a899a90941f904d2883f8fa526923ecc8bd91ea, 0x279a42547eb11ea266a42507e40fa523fe4d248bd931023d43f588d292f5241a47fc7d2917323b83ecc8f51335212a3f58906934a269241fc7d293aa216c00000000511091a00002c08000000014bc25580000a72141029d054d096e000000000000000156424c8000000000002c1053b22e64d287d29173, 0xa720000255852f000014100000000096e153400000000000000024c85590a7400000000503269442d88b9931f23fe3e948b99349216c47fc7d29173264042d89a4907f1f4a47709d510b6275442507e411b9279a41fc7d291a525da46e47e411a6262047a89068fd623724f3484a0fc823d44cd49a510b6, 0x2754465898f917323b84c808cb109427543e9483f93cd23723f208ee11731f4a46e49769196264046988dc92ed22e63e948f51310212a4f347e41094266a47a87d2907f241a46e47eb133523d43f2084a134a22e641fc9a490d9266a3f5884a934a241a3f2084a11ff1f4a4ea82c08000091a14442c10000, 0x266a47a87e4109426943e9483f934923fe47a87eb1095269448347e4134922e63e9483f93aa262046947eb120d25ea46988ff931f22e63e948ee11960000123400005390a22000000004ab0000000029780000a7412dc00000000a9a00000000499000000002ac85030b0441fc9a48fa523fe46588b98fa5, 0xa2212ac00000000000141029784b70000160800000000a9a126400000000a0600002ac931f232c41fc9d511dc1f4a4770990119622e63e9483f93cd232c42509e691b91f4a41fc99a8fc823724bb48b98fa523d446588dc8fc821284cd48b98fa52694465897691a61f9047a89881173241a4bd48cb1095, 0xa9a0000281853a0b0247fc98f8fa520fe46589d511dc20fe4f348ee13201f4a46e48cb13cd2372425099a8fa520fe46987e412ed22e647a8988120d23724bb47e411ea22e63e948cb12f51fac42548f50fc8269445cc9a4907f232c4cd48f5109526943f2084a0fa523fe41fc9d5048d0a7214e80000000, 0x26204cd484a11ea1f4a4d2883f920d1f9045cc84a134a1f4a465883f934923d43f209881173241a3e9497a919623fe4d2884a920d1f904d2484a11ff1f4a4ea883f8fd6241a42549a48fc822e642509d50fa5232c4f3429d80000000160800004ab0a2200000000000000012dc2978000000000000000499, 0x269246589d5107f21b24c409068fc822e63e948cb131f23b84d289069349212a3f2084a0fa523b84f3483f80000a76000000004ab0000000028880000a0812dc29d00000a5e000000004990000140c2a685810000465899013cd20fe46e47d2919620fe4cd48dc8fa525da46588f5117325da3e948f51196, 0x23fe4ea883f90d91fac3f208b993aa21283e948cb13cd000014e829d84ab0000000000000000a2212dc00000000000160829784990a06160400000000a9a3e9483f91dc264046e49e691b9266a41fc8dc92ed23d43e948cb133523d44d2884a0fa520fe46987e411732620483497a91ff1fac42547e41173, 0x21284f348ee11a621b24c408ff91961f4a477098f917b00000000255853b000000000000000096e144429d00000b02140c24c852f0000000029c800021283e9499011b923d446e499a934a20fe3f208b991962620483484a8fc81f4a46589a4907f25da47a89068fa5232c4bd48ff91ea26944d2484a0fa5, 0x269247fc9769173241a4bd48bd90d926923f2084a13cd23b814e82558000000014ec0000000096e14102c085110a06160824c80000a7214bc000000023b845ec99a8fa521283f209a511ea269245cc8f512ed241a45ec9a50fc8212a3e949d511ff23d445cc7e4119623fe4bd48bd8fd6269248349d50fa5, 0x96e14ec28205030a7414e424c851100000000000000022f646e47d2934a212846588f50fa522f63f209a490951f4a42509a48fc8241a4ea88ff93cd21b245cc98811ff25ea47708bd84ab0000160800000000a7612dc2c080000a06000028884990a72000000000000a5e425099a8fc823d446588f50fc8, 0x288934a21283e948f51349232c4bb4906917b1f9046589d50fa521284ea886c8fc8279a477099a80000ab2160400004b70000140c29d8539000012642c100000a2200000001094237246e484a134a25da3f20906919621b248347e413aa23b845cc86c93aa1f90425099a8559000000000000581, 0x1564000000009320000000053b000000009a491ea1f4a42549d5117b1f4a48348d2920d25da45ec8ff93100a72140c25b8559000014100000000093214ec2c100000000000099011ea23d44d2484a0fa522f64bb490690d91f9046589e69095000016082ac84b70a0614e428200000a7612640000000, 0x24c8559000000002c10000241a46949e68fa5212a45ec8ff931023b843648bd8fa5234a4bd425b80000000000028205590932000029d0000000014ec99011a5212a4ea89068fa5241a4bb48d2920d1f4a42549e691ff25da45ec7d291ff2620469486c93cd23fe3e9484a933523b8160825b8000, 0x212a469498811dc1f4a47709a51095000000002a6849900000000000053a0ab24f3484a91a525da47fc86c8fa5234a4c4099a90d91f4a477084a80000a9a00002820499000000002ac8000000048349e68fa5234a47fc97691ff234a4c4086c8fa5266a42548ee11ff266a3e948ee1095269415340000000, 0x504000014bc000052f0a72000029785040000000029c91a623b812642c08000000000002a68000093214102c0854d000014e88ff91a61f4a4d288ee11a521b24c408d30000000012642a68000000016040001335]),
  (7,49,119,[0x581091a14bc0000503000014e427385890000000029d00000956153400000000000000025b85590a0800002c1000000000000000016b000000000000000000000000be8000000000000000000000005a8000000000000000000000002c800000000000000000000000189000000000000000, 0x248a4ea88b990b626683e948dc935e25da4770990100e237245cc97b120d234c465899a11b920fe4d788071173279a3e94840132023724bd87e4120d22f64c408ff91731f4a469884a8fd621b248347e413cd20fe40389a51245275447708dc935e232c43649e68fc823fe4d2880710b61f4a420099a0511, 0x241a4f3486c8fc8269441fc80712452668000028885810000123429d05030a5e14e428204e7000000002c48000000012ac2c100000a9a000000004b7000000002ac800000003e948d3131023fe4bd485b0fa5210049148b9934a248a42009d5100e22e63e9497691a623b841fc80710b623b83e9499a1080, 0x23fe3e948ff934a210042d87d291a625ea49149a510b61f4a49149d51080201c45cc9d510b61f4a477099a1245201c45cc97690b61f4a46988dc93aa20fe40388ee1334216c3e949af108022f64bb48ee100e22e64c808dc91a625ec48347eb119626bc43647e4120d279a40388b9934a216c4d7884a8fd6, 0x23724d7883f900e22e64f3485b0fa523fe4d2897b120d1f9045ec98811ff201c45cc97a9245234c46589e690d91f9047fc9a5107f201c45cc9d50fa5210000000000511091a140c29c80000b0414bc27380000000000000005890956000000000000000153425b80000000141029d0559279a42008d31310, 0x273852f000000000000000095616242c100000000000025b854d000014102c0800025ea491492293aa21003e948d312ed23b842d87d291dc2668420097691dc1f4a469899011b922e64cd085b0fa523724d78840100e22e64c8085b0fa5234c4bd8906907f201c46e49af10b61f4a48349e69080, 0x2668477080711dc1f4a42d89af117325da46987d290b622f84cd083f935e23723e949e6920d23b840388dc9320234c483497b117c1f9046e4807107f279a3e9485b134a23fe45ec9901173201c48348d30fa5216c4c408be135e21b24f348b9900e269447fc7d290b62754491429c8503091a144429d0000, 0x21b24bd88b9900e23fe4c408d30fa522f84f347e410d9269445cc807107f2754491499a11dc241a45ec7e411ff262045cc807124525ea4770976917c0000123400000000a2200002c104e70a0800002978000000012ac00000000b12000000004b7000016042a680000a743e9492291a625ea45f09d510b6, 0xa22139c00000000000000029784ab000014e800000000b1212dc2c08000000014102a6924522f83e9499a11dc234c42d8976917c26683e9485b135e237247708d30fa523724c808be100e26bc46e47d290b6279a48348b991b9264046987d290b625ec45f07e413cd241a403883f934a23fe3e9485b117b, 0x216c4d288dc900e234c483497b117c23fe45cc990120d234c3e9485b117c26204f3486c900e269447fc7d293aa216c49147e4120d2694403883f93aa1f4a491485b1334241a3f208b991ff262046989228fa525ea45f08ee117b25ec43648b9900e248a469897a8fa5216c45f0976848d000000000000000, 0x23fe3e94988117c241a3f209a5100e275441fc9228fa5216c42549a50fc827544038922907f266847709af05590000000029d000009ce1444282000000000000255852f000000002c10581096e16240000000000014e499a10b61f4a47709af11a625da42d88be135e20fe3e949e6920d201c46e49e68fa5, 0x216c3f208ff93aa201c491499a107f1f4a4d7885b00000ab2000000004e70b0400002888000000012ac00000000a5e160400004b7000000002c485390a0842d899a11dc1f4a4d7883f935e1f4a4f3497691a6237245f085b100e23724698906917c25ec46e480713cd1f4a4d2885b11ff264045cc86c91a6, 0x2ac84e70000000028200000a2212ac0000581000014e829784b7000014e400000000b124d7885b0fa523724f348dc8fa522f848349e6907f1f4a4d2885b11a6264048348be12f6216c4038906934a1f4a47fc9d510b62694436480713aa20fe3e94922933422e64bd886c91a6262049147d2917c, 0x27385590b0414102c080000956144400000000a72000025b852f00000000000050323b84d7883f8fa5279a46e49e68fa5269440388d3120d22f847fc99010d9234c47fc8be1310241a4d2880713aa1f4a491485b0fc822e647fc8d312451f4a4bd48ee10951f904ea8807133420fe47709af10b6, 0x20fe4d787e412f6234c49148be0fa523b8465800004e7000016042ac8000000012ac00005390a22000029d04b700000000297850300004bd48cb107f279a46e48dc8fa520fe4d28976917c1f4a48348cb10d9269448347d293aa23fe42549d511ff201c4cd09228fa51f9047fc97b11a621b24c408be1196, 0x12dc28880000a0600000000fa5232c4d2883f93aa22f84c808cb11ff2754436499a0fa5248a139c2c0853a000014102ac84ab0a72000000000000a2212dc00005820a060000297907f232c46e483f934a21b248347d293aa201c4c808be11ff232c483486c93aa1f4a4cd0922909523fe403899a0fa5, 0x21b23e948ee00000a9a14e428204ab000000002ac8000000012dc29d05030a220000000119620fe3e94976920d25da3e948cb132021b248349d5107f23fe483486c8fa5232c41fc99a109523fe4cd086c92451f4a4d788ff9095201c491486c935e1f4a4f342a680000000160829c84ab0ab200000000000, 0x956153400000000000140c25b85590a7400000000000232c4c807d2919620fe43647d292f6248a4cd086c924526bc41fc807124521b23e948cb13cd000014e82a684ab0000000000000000ab212dc2818000000016082888fa5232c43647d291ff2754436499a107f22f84c808cb12f6248a4cd084a935e, 0x21b212ac00005820a0600002a684b70000000000000000ab24cd08ff91ff264045ec8cb0fa521b24bd829d04ab0a0800002a68503000012dc00000000ab200002c113aa241a46587d290d9266846587d2924523fe4c808cb12f622f6403884a935e21b24f348ee117c201c49147d290d9262045ec0000000, 0xb1200000000539000049149e685040b04162425b80000b020000000054d22f649147d293cd21b249148bd92f621b2140c2c48000000012dc00000000a9a1604000117b21b249148bd92f60b1214102818000000012dc2a68000000014e82c0917b23fe43648bd93201f4a4d7886c9245248a465897b0fa5, 0x29793aa212a00002978000000042548ee1173212a4ea8297800000000000000117323b812dc29c8000000000002c490952694160825b80000a7216240000000248a45cc7d2934a23b8160400004b7]),
  (7,119,133,[0xae000000000000096e156400000000000118424f8541000000002310000090e14a400000000b04160427f85a1000015bc0000000000000000000182000000000000000000000000b60000000000000000000000004b8000000000000000000000003140000000000000000000000015f000000000000000, 0x26423e7889391b9234e4c5c930916c212c48349d18fba27a842047eb137323aa483484b0f9e27a83ee893093731fac42bc9d9102a25cc46e489392611f74469c8ea92a122d842bc973102a22fa498489392f723aa469c7eb11f122d84c8487011b927a83e789b990551f744ec88f88fd6273c42bc9068511, 0x26e63e788ea90551f744e787eb13a3215e00002888000000012dc23100000ab21184000049f0b0400002a080000ae0121c00000000a52160400004ff000015bc2d08000000045b0857908123aa4ec88ea90811fac4e787dd12a123e245b0857905523e24e787eb13a3215e47c482a8fba27463f588b613d4, 0x215e4ec884091f1273c469c9508fd622d848348f88fba264248348b612e6273c415490693a31fac46e48578f9e241a41547dd13d4210245b09b993a3212c46e49ea0fba24c242047eb13b2205446e484b0f9e26e641548ea93b21fac4e78870102a262e498489392f71f74469c8f8916c215e4f508701261, 0x24c24dcc857912725cc3ee88d392611fac45b097b91d51f3c46e482a8fba26e642047eb116c276442bc9ea109624c24dcc7dd11d5276442047eb11f1273c15c02c10511096e000023080000000156424f8000000000000000541090e00002c08000000014a427f856f0000000023105a122d84bdc7eb116c, 0x23aa3ee89cf0fd621024e8c2308000096e144423100000000000024f85590b0400002c08000090e15040000000000015bc27f852900000000000000022d84a847eb116c215e4e78840920d2746469c9908fd622d846e47dd120d21023f589ea10af241a3ee897311b922d84c5c85793a320aa46e49ea0fd6, 0x23e24a849cf116c1fac42048ce91f1254245b07eb1321233a3ee882a93a3241a42049ea11b9274648347dd105522d83f5884093731f3c42589ea11b920aa4dcc9308fd62764449c7cf11b925cc3ee8930931722d847548ce93d423723e7884b12611f7441549d90fd6273c467481510e026e6498484b13b2, 0x23aa46747cf109626e6498482a91d51fac4e788f891271f3c498498b8fba25ee45b08f892a1233a4dcc9308f9e212c475482a939e1fac42049d1919d0b0412dc00000000a220000000049f000016042ac80000000121c2b800000a8215bc00004ff00000000294800008c44ec88ce91d525ee46748b60fd6, 0x1f7447c48b612a1241a467499084b70000000000000000a22127c2c08000000000002ac8487000011882b780000a8213fc000058200000000294939e233a47c4950919d22d83f589069321241a4c848b60fd625cc3ee882a93d42372420493093d423723ee882a916c21024ec88dc92e6234e3ee898b8fd6, 0x9fe15040000000000011848f8919d1fac4e8c8ce920d22d83f588dc8fba27a845b07eb119d27a83ee882a937321024ec88d391b925cc45b098b919d23aa3e789b992611f7445b07eb139e21024dcc7cf1096276441549cf0fd623e24e8c8939261262e469c97b916c23e23f588ce920d21c0449c7cf11d5, 0xa821184000108127464a848ce920d1fac48348ce9321264245b08dc8fd625cc46e47dd137320aa4984840909626e63ee88b61055233a4e789308f9e276442588ea90551fac4e8c87013b21f3c475484b116c27463f589ea05a1000000002310581093e144400000000b04000024385590ae015bc0000000, 0x237245b097312611fac4c5c8ea93731f7449849d9105523aa4e7884091a724c23ee88b613171fac467497b91f11f3c4ec884b0fba22d841547eb119d274642049d90f9e23aa4e7884b11f1274641547eb120d27a800002d085810000127c00000000a2200000000487000015bc2ac8000000013fc0000000, 0x25ee47c49d90fba20aa47c49d19081234e475497b8fd6233a4a849068f9e273c45b082a8fd6233a4f5084080000000168424f8000000000000000511090e15bc000057008c4156427f800008c200002c10541233a48347eb13d4210248348ce9321237245b08dc8fd6233a4b987dd137320aa3f588ce9081, 0x1f7442589cf105523e24984973116c1f7447547eb12f722fa3e78870139e23aa3ee88f8905527a848348d38f9e21c04c5c8b612f71fac4834950917d0000000024f85a100000000000056f090e1444000057008c2000027f8559000000000000000237246748b61261262e3ee89d9119d210249848b60fd6, 0x23aa45f48b60fba23aa46748f892f7273c45b07dd13a31fac415490691d5262e45b08f8919d1fac4a848be8000093e000000005a10ade0000243800008c21444000046209fe00000000559000016089ea120d241a4a848be8fd620aa4dcc8dc91b9264246747eb126122d83ee893092e6233a4c5c9d9116c, 0x118424385a100000000000000009fe14440000000000016048be91b9237245f499093b21fac498482a8fba273c42588ce93a321c045b098b8fba233a483424f800008c415bc00005a1090e11842c100000ae0144427f800000000000000055926e646e47eb105527644ec88ce8fd6273c4984973119d, 0x20aa46748ea931723e23ee89d191f127a841542b7852908c20000243800000001684000057009fe118800005110b02000082a93b2264245f49308fd624c245f497312611fac4e7882a91d5212c4e787eb11d520aa4e8c7dd11d5233a4c5c7eb11f122fa43809d18fba233a42589ea0fd620aa14a4000056f, 0x27a83f589b9920d233a3ee8870117d241a4bdc89380000000121c29480000000160400004ff0b4211880000000000049849cf10961fac4e8c97311d522fa47c48ea93a31fac4f5082a90e01f744f507eb120d26e600002310529090e000000000000b04168427f80000b020000000051124c245f49cf0fd6, 0x27a842588f893d41fac47c484b137322fa47c47eb1317224e4834243858100000000000052909fe0000000000000001684990912723aa3f5884b10e027a847c49b98462090e00002c085290000160827f8570000016840000000273c49847eb109627464e8c8ea8fd627a84754973117d23e2449c7dd10e0, 0x2a084ff000000002b800000a524f5084b0fd623e24dcc8700fd6224e48349b990e01fac4ec884b00000a82000000004ff0b040000294800000003f5889392e623e24c5c8700fd6212c48348f89373241a42589d9054100000000000000009fe14a42b8000008c4000089391d523aa449c9730fd6, 0x559000015640000570241a4e782ac80000000160800004ff08c2000000005700a8243809d90fd6241a469c00004ff000011842a080000000449c8d38000000013fc2a085820ae0118400011f1212c3f5898b920d21c048349d91096])
]

private def c3Chunk_0 : List (Nat × Nat × Nat × Nat × List Nat) := [
  (5,7,25,35,[0x1b9c45f08d3112620544444803932122bc3ecc2ac83d907e2117c2a985130872118c29785110afe15f800000000b060000000058900001458000000007ec16980000000000002580000000000011840000000000000000000539000012ac23004b8096212e400003f400001264210843e09c20fcc27f8000, 0x266a4e788dd9222235645e8950120d232c4498815100e222240548f312f724984e548ea920623644a808ff91ab233a4a2c8cb12e6256a4b6096890071f744a91b4491f123d4488899011ff244846c893e92a222f400008d311262214403889410151f7400009b911b9240c4a809068f5d25424a2c97c91ab, 0x23d445cc80a8fba1f66420c9ae93aa224c4dc8927102a22224dd080391bb25ec3ecc9ae926122f446948cb11a6224c4bd08dd900e25ec48907dd113b278e4d209ca91b9234a465897a112624444c40888901524fa4a2c9129245247c46c8992917a23ca4888988117c224c000089412ed22e63ee88af0000, 0x1ee445f09e6102c22bc39888cb0fd9202a44ec9ae8fb3234a44988b9935d22764f20930932422f844a080a93c822764578842117a27c440388b9901523523ee88af134a1bf248f491411110000401c80a9335227649388d50f4922f8493099a900e222248e4803902c2276000084b9196221447c4815100e, 0x201c401c7ec911122bc44988150fba]),
  (5,7,25,49,[0x24fa4ad482c92f700004be099b919622f8444400003d907e2117c21d056c0872118c29b85130a240000288853b0b22164000000000b06118421f05a10000141000005390b02140c00004bc00000fd421e8502000012dc000056f096212e42300000000012341fa05a400001404210853802dc0fcc1f90000, 0x22bc401c9e5100e23ce4f208be11281fb24054922923b26444f2099a900724704d749d511962222493889d91bb2644491499a924d2372403880392f5248a48e092691d5240c47fc894116c200e4cd4926924e237646589069111251645787d99238237447549069320237845f095a9128200e405490692a1, 0x45787d99111]),
  (5,7,25,55,[0x25404a848d5912622143b288889250202a4f882b703d907e2117c21d056d0872118c00005530a6e144800000000a2214ec2c8057e0000160c2c080000b1216840000000000002581fa85820000140800004b70956000025c04b100000000230048d000000001fa050109c2140021085040a700fcc1f90000, 0x222247c48f511dc1f664ea88cb13cb220648e08af00001e903ecc8bd119d234c442888891ba237648907dd131f2364493091c91b92214440c894132025404a107dd11ea237246ec911119d232c4698951117325da403880a91b923b847948d9117a262045f089412ed22e640a88038fb3214248889069323, 0x81612fa200e40549bb902a201c40b07dd1173279a4f2099d13492250373c8071099266a3f708be11a6220644a09cf1239200e46589d51395]),
  (5,7,25,65,[0x20d2413482a10b6256a42688ce91962746405400003d907e2117c21d00000872118c2ac854d0000154c29b85130a2414d829785110afe15f82a080000b0610f400004bb0b12025828a80000956000025e04b8096212e4243800000001264000000000001404270800009ce13fc210800002dc0fcc1f90000, 0x1ebc401c80a9228224c4f348b6115e26744d2480a919622064ce87a4116c201c37e0926134127544dc89e59127247648f08ee1007213445e88cb11a6224c440c92711d5201c4c9482690b620fc479491111b200004658893117322d843808269054210042d883f12f6251645e88851103202a4888870131f, 0x201c3ee8842102c25f44bb480a93e91f664ad4807101526ee3ee88c00000]),
  (5,7,25,77,[0x216c42508bd119622f84e8c9b9902a201c405400003d907e2117c21d00000872118c0000000000015642b600000ae0154c28985290a6c14bc288857f0b2015f800000000b1e025800004b8099212e400000000978169824c8000093e118027085000a2c000027f84ba00000000210800002dc0fcc1f90000, 0x20a84254857919622064cb08b612f622ae49308269055237445e889312f425ec45b089d8fba247847a8834905421424bd0893111124fa4a2c81613b321c046e48ee104620fc46588d3110325164a8880a933a1f6646e487011bb20d242d88bd12a0224c440c888900e202a4cd47dd122223fe483485e904d, 0x11a71f664a8093e928b25da4ad496c1007276245b089d93b3202a444477a135d26904e5493091262206444499a939e202a469c84d112622144e748bf900e23d43ee89a411a6224c44448af102a237246ec7d9904d]),
  (5,7,25,85,[0x241a3f6899610bd20d24fa48ce911124a0405400003d907e2117c21d00000872118c2b7051400000fd42ca056d0a9a15b02b785530a6e144829b00000a2214ec2c884b70956025825880000b121684000048d097812ec000050109c2140000004e7000000001fa05820000118421080000a720fcc1f90000, 0x4bd49e5900e20583ecc950128b212e4b9884212b51e684f2080a92d827904cd09a493a32058444484c13a322ae45f46fc123e233a4698881911122e649388dd100e217a48e48d91046244445f0881917324fa46e48dd922321b241a484010a1221444ec80a9222]),
  (5,7,25,95,[0x20a842849d19373273c4c8477a102a201c405400003d907e2117c21d00000872118c000000000001450000000007ec00002ac854d0000154c2b58513095614d8000052f096212e42bf0000093200000000589000013b4270800009ce13fc25d0000087c00001fa000000001698210800002dc0fcc1f90000, 0x201c40547dd12d825f442f48d511bb209a425484210a11b9e3cd097b0e6225cc40b08c0133523e243b887010d920d24150927907e265842688ab92ed256a40549d513a31f6646e48dd9222217a48908269054216c4bd083f113b256a4b448071372202a4dd07dd1222241a4ce484090f521c04fa482692a0, 0x205446e4803904d212a42d8857912822d84754911112923fe40ac8d9119d249849348f511d522d847fc91213e100003ee88701056209a4118840107e213445b08af124f264a405494590bd25f241a48dc9095215e4834765113b23784bd080392a21f66493091c91b220d2479485b107e249e48948b612f5, 0x405499192f425ec4a8075b100720584a8894212a2201c401c8d4928b27904ad481513351f744bb496c0df8266a40a880a9098227645fc99a1372205e40ac9ba926121344d289d1939d26e8403880a8fba247c4dc89ba1321227600008949238]),
  (5,7,25,115,[0x23e246ac8ce90ee217a493c950128b202a4bb42b783d907e2117c21d05820872118c0000516097814e000000000000140825b84ab000012c4264856d0a9a15b02c1048d0a6e144828084e10a7615fc2c804e70000163c2c185700b12168400000000a0816081fa00000000140c210800007ea0fcc1f90000, 0x202a426075b100720584cb098b90151f664c4099a927d273c4b9885e912820d242548f891d525f442f49bc104d23b8373c8c0119d234c42f482b106922ae405497b117a22f843b889411e4241a401c9900fb3]),
  (5,7,25,119,[0x216c425097312b52134416497b939f2054405400003d907e2117c21d00000872118c28b00000000000029c0580000000000000000097012e400000000ada156424c85810aa6144c27080000a5e144427f85910afc00000000000000011800000000000000001fa05a600000000210843d02dc0fcc1f90000, 0x217a43808b991ff209a44ec83f800025e84c409a4901526e44a2c8ce91b9224c442890310ee23fe45cc82b106921004bd09a4100e25404e54803937422fc46c88dd922323fe45ec8cb110a249e4380888913b26924a8093e928b25da44b095a9015247a47fc90692f8236448949f4919d276246588be1111, 0x249c455c85b11d52376483480a91e61f66d685cecb96126c043b886c924e20d241348f21054216c48180000000200e4f1c0000df8247c45cc86c91b920d246e88231206216c35e891e13cd00004c947d99196247042f487011ba23aa481882691ff241a46f09ae902a200e40547dd1320249c46948dd11d5, 0x200e405491d92b526404a80945938e25da401c7dd12d81f664e389ba12b525b000007ec900e2546401c80a904d2276498485b109426c042848f8909a247246ec82b106920a8455c85b123e215e42848f511b9244448948889245209a44ec91c124d237241fc8dd10af23fe4f887dd10e0222241a4826915e, 0x4cb09ae901526823ecc815900727544c4084c932526204d247d9902a201c4a109b913ca25424c7c9d51007202a49f47dd117e26924c8093e928b]),
  (5,7,25,125,[0x22f64658893110321b241f8807000000003ee825d83d907e2117c21d00000872118c0000000087c000028200000956160025c04b1097214502c90000093215b42ac854d012c138428984e709fe000029785110afe16402bf00000b0611800000589000000001fa000007ea10f421080000a2a0fcc1f90000, 0x202a4cd49d1909a201c401c80a8fba262049f49a5937525cc40ac870104d208c415085b107e2374465888190bd21c045b08269094201cd5e4000124e225000008701099210037e497b3901000045f08dd91e5222248906e78000205849f48f8919623ca488888190e027c4426880a8fba1f66f6848dc917a, 0x8f3132c201c3ee87d9935d]),
  (5,7,25,133,[0x244448349a6111122764c7c834927d256a405400003d907e2117c21d00000872118c230843e0a0412dc0000539097012c429c0487000012342b705920000000028084ed0a0015b0000056b0a6e144c28905360000144429d85900a8211802c1858207ea10f42d08000000015bc210800002dc0fcc1f90000, 0x202a4f1c9b9131f26204c4085b127d202a4a2c83492b52470401c85e92b520d249388ea920d22e6457885e91d523fe4f8880a9126222248e090693e226ba4f1c80391b92376488889d90d920a84dc8988128b])
]

private def c3Chunk_1 : List (Nat × Nat × Nat × Nat × List Nat) := [
  (5,7,25,145,[0x233a4658888913b274643d487012a0216c425000003d907e2117c21d05700872118c25b84ab0a0812c425c80000000169024680000a70127c28084e10a0000002b704e7012c00002b6854d0ad8000000005530a6e14a428900000a2214ec2c8057e097800002c180000b121684210800002dc0fcc1f90000, 0x42689d19372201c401c99610942142405482690b6215e40ac93092521bf242548d5101520604a10976904d20fe40a884d11bb227643d48771069244441fc841902b23004f3092711bb241a3d7883f8000266a444489d91ea217a41a49d8908020fc40549ba1222]),
  (5,7,25,155,[0x273c43d47ed10e0263e41a482a12a1216c426800003d907e2117c21d00000956118c25c04b1097200000000000093212ec000000009c2140000004e709fe000025d0000012c145000003f5087a16502ac854d087c15bc2a985130a2414d829785110afe16442bf00000b06118421080000a720fcc1f90000, 0x26f040b097a90bd200e3d2094212ed20fc489091d928b256a42d884193411f7442109e6109520fc00008161335256a47c48269080275441f884d137425b048e08349095216c42bc803902c1f6646009270000208c42546fc939e200e48a0929119622064e8c9ba1058209a4150840107e21424bd89111196, 0x438082692fa]),
  (5,7,25,161,[0x1fb44d208410eca20a846f4850900725f04bd02d303d907e2117c21d043e0872118c25c80000000000024c80000000000028084e10976000027f8503097414e02c00000012c10f428a00000a2c000028a85930ab215b000005530a6e144c29b00000a5e14442bf857e000014e4210800002dc0fcc1f90000, 0x254448f883f100725404a2c96c11ea20a8488880a928b212c49348701069241a40a899a92ed25b047a891110d920ac4200803939e22bc48f88dc9206279a4e8084a90a126983ecc95a9238237447fc85e93c8266a40a880a909a24a0493089d91e5279a4ecc8771069210041f880a902c273e44448dc9206, 0x272a401c8269095200e46f483490b624fa42f497c1095200e4ad497a12f6]),
  (5,7,25,175,[0x27904cd49ba123b000042f483490542100405425b84ab07e2117c25880000872118c24680000000000028084e10a00000027384bc07ea10f400000000b4800002b78515012c14e02b8000008c210f82b705140a08000029c856d0a9a15b000005530a6e144c28900000a2214ec21080000b060fcc2d08000, 0x20aa401c97d1099262e405484b131f21dc41a4840000025ec4a2c86c904624484bd095010f5247246ec83f00002540420892711bb241a415085b101525164ad49f1135d210641a49cf102a2476421092711d5241a4cd09ba104d1bf2405497d113b237248889d99335266e3738834908020fc4944888913b, 0x4f2880a923b]),
  (5,7,35,49,[0x256a416496892f727d245e888513c820543ee800003d907e21534000056b0874117822b84390a240000288853b000000002bf85910afc11842c785a602dc00002d08000000002582c080000000118025b8000000012e026484b900000fd021e0000000012340000000085a0fd800004ed0000139c1f90000, 0x22f44888903122322144a880001007248a48f89d191a8237247708d59206234c47fc893100e269c40ac7d9923e247041f88dc91ba23aa46c88ff920d22f849f48de12ed20543ee89e50fcf1f90411890311ff216c41f88de12ed212e46c88f30000232c40a8807100723aa3fac7eb120d254249f485b12e6, 0x200e4d047d993ca22f8449891d900e279045cc91f124c22f44f889e6910a220640a8803913b1f744e8c84b923b26ba45f09228fd92754401c80a91b922d800009909341232c4f2c9af13e02056401c8ee0f481f664f349e3917a24c24d2491f110a23d446e480a91d52444481885b10af213447c48f511b2, 0x24fa44ec80391bc256a4038803916c23cc40a897312d11f743ecc8851103200e4fa489d8fba22f84f289f1100e200e40548b6119625ee4ec4815102b]),
  (5,7,35,55,[0x208c42d89bb11b227d246949d880002054403825d03d907e200002a6843b0aa615ac22b84390a6e144800000000a2214ec25d80000afe15f82d100000b06160400000000b1202581fa80000956118000004b8096212e42b7851500000fd021e048d0000000029c0000085a13b427081b609ce0fcc1f90000, 0x22764578893902a201c45b088511032222401c8ab91962104498488891ea22bc45ec93092452206405489d8fb322f44ea88cb110a2374401c7dd12230000493891c917c1ebc44a080a902c254441f88f5109a22f447fc885102a201c401c00010af237247708d5920d224c493c81511731cc23ecc83491ff, 0x3ee87d99007]),
  (5,7,35,77,[0x24fa4a2c8bd13e2224c4d748b9934a275440a800003d907e2164825e043b0874117822b84390ad800002b580000000000028985290a6c14bc288800002dc000025b84ab0b2016882648000000016242d080000000000024c8000093e10f02ca05700a0213b4280053a085a1410000058000000fcc1f90000, 0x205447a88dc901523aa46ac8d291f1237245b081511bb200e48348269046224c440c9111206244645cc803928420d248f884d1127222244a08ff9317205640b07d98f48273c4d8c903112722064c5c9b11284200e4f2c99c123e20d2428489311ff241a4444988102a25163ee897312d823aa3fac8269054, 0x8b9916c27c449987dd111125cc4cd49d19103256a4ea89308fb325cc4444816139d247c493089312d1200e48f89cf0fba249c4ce883f1173]),
  (5,7,35,85,[0x27c44658850909a22e64d288af13a324c247c400003d907e2000028a043b0874117822b84390000153400000000aa615ac00000000a6e144829b0000095614ec00004b8096212e42bf00000b061180000048d00000000000000007e810f027684e1000000002738000085a12e800001b60a700fcc1f90000, 0x224e42688ff9325201c401c9510fba24a246ac8dc91dc215e3d749111103241a45cc81512841cc248e87d9923920d246ac82310b625f24cb083f110325ea45b0815102c25da3ee896c11e521dc47fc90690692640493c823117b216c449c95a908326bc40a880710071fd63f588701325264041a482692a0, 0x1cc249849c7132326bc44ec8af100726e84e7891f12382694440c9309245227649388151157202a4790840107e220642688f8800022d845788ab90072658411884a924e247244a08dd11d523ca3d78000102c25ec46ac8cb109423e242688ea91bb279248888af101526403ecc82b104623d4465883f1098, 0x27964f888160fba1f664a8880392e6256a44ec7a4902c00004d288b61157202a40b099a8fb3205e40a899d10071f7449449d193c822d840a88071372]),
  (5,7,35,95,[0x22f44a808931111256a44ec9ce902a1f7447c400003d907e20000000043b0874117822b84390b280000000056d0a9a15b000005530a0812ac000051309621324000052f0a2202580000591093200002c78583097800002c4850109c2140000004e7087c000029d0000085a000000001b600000fcc1f90000, 0x24c441a48dc91e4244448346e7102a202a4a8485e923821b246a88be10542222421089d92f625404a2c8c00fcf1f903f5891411aa21b246589901103254445b08ab9030200ed605c34b7616b82dc85aa4800023ca000087a90ee26584fa48231095215e42689d5100e000000008ea8feb1f9e3f5889590bd, 0x21303ee89e592f626404a8081513d4200e4f2c9e4116c25164a8877a901526944f208bf92ed256a40a89d19261220641f88508df91e92455c80a92392694420085b107e24c245b081510152376465882a13732100493091c11b92054405490691ab20d2413482a1239220646ec911102a202a4bd49289083, 0x3ee87d9923c]),
  (5,7,35,115,[0x232c4d74888905422bc4ad484d132224c247c400003d907e2000029c043b0874117822b84390000145000000000956000025c04b1097215342b600000aa615ac000048d0a6e144800005110a76000027684e10afe164027380000b0610f025d0589000000000000000085a12ec00001b607ea0fcc1f90000, 0x249a444482b106923aa42bc90693d4279a46988850df822064444823115720fc4038803934822f8449884191b9220645cc90690af20544bd07ed0fb3247243b897c9126221441a489d90b625e840a89a50fba251647948d90000235645e8877110320d245b085b109a205440388038feb1fac46c884093e9, 0x11bc213248f09ae92f620583ee89900fb325ec401c9a513aa24fa4cd49b9117f205440388d3908020fc4dd0973109a200e48e09ba113b210049848ab9262202a479082b1046000044ec8af107e2374401c91190e0]),
  (5,7,35,119,[0x27c442f4992911125404e38973102a24c23ee800003d907e2164c000043b0874117822b84390000000025b84ab0000141026484b9000015b42ac856c02dc14e824c8000012c144c29b00000a5e13b42800000000013fc2c885a207e8163c00000000b1216840000000085a0000000043d00000fcc1f90000, 0x23aa41f8928102c248a48f88771127225046e48349250240c47fc8071317247c48e087a90bd237246e88ea905423fe42008de1310269446ac8d291f1237242f489390d9241a41189d8907e200e3f689458fcf1f903f588d5920623fe43d486c912820ac4c80850900e200e4b608ea8feb1f9e3f58906919d, 0xfba1f664f888bf0fba200e46f099612f4201c401c80a92f5264040a8992900726203ee87d9931020fc4284815128b26e64e38840134a215e49f48071007202a4b449a51080216c41f89ba100e25cc45f891f105626e84bb495a9080248a42bc91c9007237242f496890d9247c41348231054])
]

private def c3Chunk_2 : List (Nat × Nat × Nat × Nat × List Nat) := [
  (5,7,35,133,[0x222242f49929069254049f485b107f256a3ee800003d907e212ec000043b0874117822b84b7000012e026484b90000000028a048700001234000016e000015642a6856c012c13b4000000009ce13fc28905360000144429d83f60a8215fc2bf05a207ea163c2d30000085a0000000051500000fcc1f90000, 0x256a46e48dd909a241a444497310ee25a247549a6107e279a3ee88851103222243b88231223216c42689a08fba224c4b44881924e269847fc9ea102b20584cb07d99196247247c48dc920d237a41189a4107e21344e5482c0fcf1f903f588cb10ee21b245788231395216c41f885092ed23aa3fac7e78fd6, 0x7dd0fb3279a4f1c7dd1325263e42d883f131020a84dcc840108220d24e38823127d25a2493893e913b22bc41a483f101523aa43b89ba92ed]),
  (5,7,35,145,[0x221444448b9915e25ea4c80950128b1e9047c400003d907e2000028b043b0956117822b84b1097214e025e00000000169824680000a28127c000016e0000140427684e1012c139c00005530ad6165025d00000a6e14a428900000a2214ec00000000afe16442bf0000085a00002c481b600000fcc1f90000, 0x256a4b448f511d5213043b8976905620d24118840107e241a000097690ee247247c483491e5216c42687dd110325b0493885e90e02376413491210af20584cd47a4112c23e2000087713e920ac41189a4107e213446a5abc800027d2481800013dc268245fc877137420d2411884a90b623643f3c7eb1126, 0x7dd100e2142000085b107e21343ecc9a510b620fc4bd87dd104d20a8425483f10a125444dd08349046210042d883f000022bc49f400012e6]),
  (5,7,35,161,[0x23fe455c99a8fda273c4364826900e200e4a1029d03d9096e12ac00004c90874117822b84390000000024c80000978160025d80000a0213b4280016e000013fc2c90000012c10f42ca00000ada15642b60000000015ac2c985040a6e144c29b00000a5e14440000000085a1688000058f000016241f90000, 0x2104491495a900723724c408be90bd2516469c82a12d1202a488889d927d247c43d487711d520d24f3485b133a248a48f8973102e23724f3490311ff201c40ac83f123e247044ec8dc91ba217a47fc841133520a84e389281103256a46e489d93d4241a43b89a4106926e4401c85792f41f9e3f208819206, 0x99d107e200e4cd49b9100e200e42bc9cf138e20d2415097a10b6273c4940992900e200e49f4928108220d24bd8807107e247c3f6897b12a0]),
  (5,7,49,55,[0x269840b484012d827a840a88b992381f7443d42b603d907e2000000000000000000022f843b0874144821c84630a2214ec28180000a0411800db05a30b2216402d10000000012dc1fa84b109720fd021e05380b0000000000000000000002b7848d084215b80000000000005b800000000a0214001f90000, 0x23d4411882a11d5216c4888857907e233a39849e493cd272a413498b9046263e42008d91284215e42849e492ed20583ecc7f593251f903f588231206254047fc90690af27d2493c80390f522bc4bd08dd1069209a3f2094211ff24fa42d884a109625cc440c7dd133421ea475497a8feb1f9e41a4906927d, 0x2222401c97312b527a845788071103202a40b0840923a21ea40a89731007202a4b447dd116c1f664428815111125a2405497b8fba21ea457884d117c26ba4d049309103205640b09d50ef4234a46589a092f8248a449c8889015205847c47d9923e26684934927107e23724c948dd11d525ea4a109119069, 0x7dd116c241a49f47d99173254443d48af1007205846f091292b5]),
  (5,7,49,65,[0x20d2415099b13e9233a42d8968901527543ee800003d907e2156400005530000118422f843b0874000021c84630a2414d82978511097611802a0800007ea10f4255857f0b2212e025c800000000fd02c480000000145424385800000126428b000008420000000056e0a2805b828084e1000013fc1f90000, 0x202a47988b60fb3000040a89a0933a269449389d5109a22064038803924c22bc3ee88ab917a249842689319103200e40549929317209a46c88dc91ba20fc4dd4911110a23fe4fa47ec1325208c4bd88d59284215e49f4951102a268246e47e4104d208c46c893e90b622f841f895a933a000043807f59222, 0x25084fa493e913b244a40389e692b522bc4428815902c268244ec89312d1]),
  (5,7,49,77,[0x20a849f48be1094256a40389a5101527463ee800003d907e212e800005590ad800002a9856b0874000021c84630000000028985290a6c14bc25b80000a0812e026484b9000002582bf857e00000fd02c785a60000000024c8000093e160000000000842000000004ed09c205b800004ff00000fcc1f90000, 0x27464e388d311b923b842bc9929111262045cc8af0fb3274641a482a11b92374475485b107e26204444950128b1f744f207f591ea23aa41348231054232c47fc84013c9225040388b6113b25a2438086c8fc8262e41a48269054232c4a80950922525da40548b9916c1f74475485e8feb2444488c8ff904d, 0x201c401c8b612ed25cc3ee89e6902a202a4ad48af12d11f7444449e412e622e645b089d9157247c4f20888902a269045cc9a5115e24704e8c84a934824c244449d51096272a4dd08b611b9232c4984926107e272a42688f891b9200e46ec840904d208c46588f891ea216c41f884d12f425ea48909421069, 0x8ff908122d84a80945917322d8455c912901524fa4f347dd0fb3]),
  (5,7,49,85,[0x208c41508851103267445cc80a9334237a4dc828183d907e214e40000000000015b42b6043b08740fd421c8463000000000000000096e144829b04b10a2214ec2c985820000025800005a30b2216402bf048d0b06000000005a10000000029c058008421404280000008c205b800000000adc0fcc1f90000, 0x232c4e748dc91dc23aa46ec80a92231f6641a482a9054221442d8857907e22e645b09e6927d22f4413482311262214440c85792f6205849f49458fb31fae46e48dd1196208c4bd8911910324fa4d048b6137626743fac7eb8fd6244448188ff920d2128428480390152276457882d10bd2374469c834904d, 0x120d279240548b613c7200e49f49128fb3201c42588160fba266840a89e4101526683ee87d9909422064cd080a902c249c4e7496c110a22064934927102c22d846e891f1046249c47a888191ba23aa40b097b124c]),
  (5,7,49,95,[0x20a8449888892e6256a426880a92f71f7447c400003d907e20000000000007ea10f422f843b0ab2000021c846307ec00000000000097012e40db05130a2414d8000052f0a2202580000000093210f02bf85910afc000000000000000118400005010842160027f8000000005b8000053900000fcc1f90000, 0x227649f49458fba27be42f47e40fd6232c481882691ff241a440c9ee12a1200e405497692b5237246e88701321244445f08ff904d20aa4f70881907f266845b080a800024c43bd487a8feb1f9e45e8906919627624f5089313dd268240a884d116c25a23ee897b91d525f045fc89591ff233a4ec48cb117c, 0x249c48e49ef934a256a4ea8930938e21344a8c803901523c846ec8be104d249a411888891b920fe46e8857913b205847fc8cb1069249c48e488191dc216c47548dd916c202a48347d9924c249a413482a91b92222475485b107f213445b08ab92a0250849388de919622f8415088512a42206444483f12f6, 0x4c5c98813c925ec3ecc80a902e25084f200001284254249f49a4109a200e4a2c8ab8fba26944a1093e901526824bb491d12b527904a2c803901526943ee896c0fb3276a425083f10a1202a455c9261262271c440c99a135f247445b08161262]),
  (5,7,49,115,[0x263e4498885111120a84a2c8b9913b274648e400003d907e214082b705a5000015bc22f843b096e0fd821c84b1097215b42b60000000011800db000000001184000048d0a6e144800005110a7610f000000000a72000028085000b2216402818000084200002d08000000014e02c0000007ea0fcc1f90000, 0x26e841188f4124e215e46e48ee11bb27d2444497312b524c4498c97b90a1202a4940000120622144444968934c1fb24578815100e202a44a49068fba25b0449c881904d208c45b084010b620fc47fc84b132525ea45e88cb11ba237a4f24888904d20aa4c7c89d933a2054428493e908127924cd88ce9196, 0x120d1f664bd07dd12f621344d749a0933a2054428480a928b27544578950927d205848e8973113b201c4a2c80a93a3256a3ecc8b9913b22bc403885092d124c63ee882a92ed24c24ad48af101521344bdc8f21395]),
  (5,7,49,119,[0x20a845cc94593a3216c4e3896892391f7447c400003d907e2000000005140000000022f84b7087412e02648463000000002ac854d0000154c2b580000000000024c8000012c144c29b00000a5e14440000594000013b4270800009ce13fc2bf05a20842169800005a1097405b8000058000000fcc1f90000, 0x264a457899d1157216c41f884d13aa235646e48dd9206241a41a497a113b2690489481510af275442687d991b223563f208931103262e4bd4912916c22764a1085b107e21423ee896c133823ca4fa49ee131722064d0482312841d9645b07ae80002056498891c13e023aa42047f590e0224c4d7488892a0, 0x2372479099b137226e6411881510af23b842689f48fb32206498495a91f1237241f88dd80002444481889312e625a245b08ea90b6205644a48ff920d1f74438086c910320a845b09f491572658426899293171f7442f49689127208c4f248af13e221424c9484d112926823ecc7f591ea23aa440c8ff904d, 0x23fe4f1c85b10af21344ce8815107e1f7445b0950128b25da4ad49a5113b205444a491c123920ac4dc8930902b26ea45f48dc93a320d2415085b107e]),
  (5,7,49,125,[0x21c04d24834904d22e64e749b9909525a23ee800003d907e2145400000000adc145022f843b097012e421c84630000118400000000ab211800db05530932000000000000a72000028985120a6c10f0297851109c2140c00004ff07ec00002bf85910842000025d03f5087a05b800004bb0b000fcc1f90000, 0x201c40547dd0fb326e64578815100723764fa47d9910326ea47a88dd102c2642488c8ff90d9000046e48ea9015244647fc9068fb3221400008349046210040b0857907e26744d207eb93e9244447fc98f915e249e4d788039015214246e800010e0220641348231054227649f485b102c256a4cd88cb117f, 0x215e4d7c99a12841f7441189cf1015249c41348f3924d205846e883492ed])
]

private def c3Chunk_3 : List (Nat × Nat × Nat × Nat × List Nat) := [
  (5,7,49,145,[0x267445cc99a1225209a4dc8807101525083ee829c03d907e212dc00004b10972000022f843b087415b821c846300000000246800008c0127c00000000ada15342b60000012c1404280000007e8139c00000000a6e14a428900000a2214ec0000000084200002d185910b2005b80000583000016841f90000, 0x202a4f88850909a21ea43b889d92d822ae41a4815100e205641fc83f0fba222249348b9916c2276455c9e6932420a84d7485b13481f74440c92711bf237245b09f1104d20aa41189a0933a20fe42847d98feb23d444449e690f5217a45b089d8dcf20aa41508071015271c42d88dc91ba2214440c88890f5, 0x134126744ce899a11a7202a4d247dd0fb3201c401c9b910a11f744134823102c250842d883f10692746405484a9080215e3ecc97b104d250849f4945907f249c4bb49cf1284209a411882a102b210042d88dc928424fa4dd482692ed205446e48ee11ba234e42f4930915720ac41a48231007]),
  (5,7,55,65,[0x236445e89f4917b216c4ec8893133524723ee82ac83d907e200002a980000000118425d000008be10e829b85130872118c2978511087c14e42a08000095610f400004b8096212e42bf00000b06160000000000b12000024385150000126421080000000145000003f60b4c0000000000009c20fcc27f8000, 0x26e43bd08dc9325232c420085b107e24c642688071015273c4bd098f913b20ac3f207eb13742376479484a90842142373c912112820583f607e791dc23764bd89901324210048348c012a21e6844a089d91b91fb03fac7e4104620a845e88cb10b624fa41f8885100e00004d288ea91e5263e3fac8348fc8, 0x12221f6647fc9120fba24fa4a888b9913b2516420c9f48fba1f6640549bb8df925da4b9895a900e22504bb495a91bd25a23ee8976902a201c4054840935d2672498888513c825cc40ac9a0905722e644ec931909a1e9044988071007202a49889520fba22bc4d049e590af26bc442891c1007]),
  (5,7,55,77,[0x209a465884010b620fe4054816124e227647c400003d907e200002ac84ba0000154c000050208be10e800000000872118c28985290a6c14bc28884b8099212e40000000000002581fa057f0b2015f82d100000b1e160024c8000093e0000210800000000000000056e0a281384280000009fe0fcc1f90000, 0x220648909f4925220d24e388d311b923b846ec992912727d200009500fb323e241348bd104620a84c7c97b10b620544038951135d26823f608dd9069262e46ac8bd91a6241a4444894109a25b045b09a511d51fd64bd89ba8fc8209a45e89d89094224c4428922934a22d84ea887012f61fd63f5c91111b2, 0x116c25164a808ab8f3325083ee89ee0fb3251645b09ee92251f7440549ee916c22bc4bb495a909a202a4ad49da133a22d84d7c84a90a12222426891e102b20584dd099d107e220644a084d12f7202a4e787d99348215e449c88892382546401c77a13171f6641348cb139e23d446e48ea90b6]),
  (5,7,55,85,[0x25da43d491112a025164f208889015205844ec00003d907e212f029c856d0a9a15b0000055308be10e800000000872118c25b84ab0a6e12c426480000a2214ec2c1056f0a2a02581fa00000000168c2bf848d0000163c2c185700b12168421080000b040fd828084e10a0015b8273850400000fcc1f90000, 0x9e4113b22064cd491c9080202a455c9ba134a222240548dd913b249c46e488892f6201c44ec91c91dc22064c80815116c1f663fac9961222216c444480a9157]),
  (5,7,55,115,[0x263e4f28881906925084cd495113aa2472420c2b703d907e2000000005700000169425b84ab08be12c425c856d0872118c00005530a0805b8000058200001184000048d0a6e144800005110a76000000005160978000029c850109c2140021080000000160c00005890b420000000000007ea0fcc1f90000, 0x21423d788dd9228224e444491f12d825a235e88dc91ba215e48989ea122225cc4498885111120aa47c48dd900e27d2405484d120d25ea3f607e7919623764f300001111241a4f2097b0f34201c42d88508f5e22f446748be11aa24a448348889056000046a8942102a202a4ad48ea91e524a03fac8770fc8, 0x12221f6647fc9120fba21344bd8990135d26204c809e50fba1f66425485b10072142426891d92a02054403880a90a127544dd09a49335254242d8857907e25cc498c93e92a222e64038803901524723ee87ed1055247847a097692e6256a42bc77a109a23c84158826939526e8493891c9015]),
  (5,7,55,119,[0x25164be4815100e216c4e3897312b525a23ee800003d907e2145000000000ade14540000000097010e800000000872118c00000000aa6118400000000000000024c8000012c144c29b00000a5e144429c85810000000000004e1000010f8210857e0b4400002c000000000000000004ba00000fcc1f90000, 0x25404a1094592a21f6645e88bd8feb23aa46ec870110a220644448ff9055276845b089d900e254049f494593e124764e747dd11b9237447547f58fcf1f9048188ff920d2206415884b9349269445b08151007216c41f8850923e25da4ad48ea93cb27d245e88ce8feb241a4c7c97a912622224a8082a12a1, 0x244c44ec97a107e21424bd800011291f7442f496890d9276e4498893904d208c415084b916c262e42bc83f132026ba4ce89a40fb31f9e3f207eb11ea237246e8894105620d241548ff900e22ae401c83f934826944a8093e928b1fd646f87e410e023b84754888909820ac4134906902a2794455c85b1094, 0x276a455c85b10a127c448a09e49261271c48f882b106924c647c48f511b922ae42bc9ea133624444cb091f123825cc44448941056237246e88ea913b200e481891191ff25e83ee897692e6256a440c888918023b847548dd916c22ae4cb084d120d262e44a47d990e021b24b44893110a2206415482a1250, 0x1f743ecc8b61334269242d883f907e26e44dcc9c7134a00004a84815100e200e48f891c12e625b0415891d91e724c2491491f1007264442bc85091b9245041a48269373271c49889a610b620fe4ed48f211bd22504914834938e247c48e08071007216c42508dd12261f66440c9ce9373209a415482a113b, 0xfba1f66488891191ff240c47fc9068fb323fe35ec98f8fba2640401c9e510af269035ec9a5100e200e42d89a4934a1dea48ec8151157200e425095012a1]),
  (5,7,55,125,[0x20d2413482a90542746405484a92b5213447c400003d907e2000028a00000956000025c04b1097210e800000000872118c2ac854d0000154c2b58000093200000000000012c0fd028985120a6c16502978511000013b4270800009ce13fc210857f0b2215f800005830b0012e82c4800000000fcc1f90000, 0x21c0440c8269054210042d8992907e213448e485e912720d2411884a9325216c42bc9a40fb3232c3fac8ea93cd254a457899d1348269242d894592a2247846587e4110323fe3ccc8b6113b201c405483f10a1249800008bd0feb224c440c99a935f22e645b080710b6271c42687dd11b227d24658870135d, 0x21344bd880a907e22fe403885b0fba24fa41589ba10951cc44a2c9d19054202a47c47d992a226e441188039094244e3ecc84c1245209a403880a8f481f744f249cf1103256a45b08071083244448187dd124e]),
  (5,7,55,133,[0x22f843d49129173235041a48071015205847c400003d907e2000025b856e097012c4230843e08be10e800000000872118c00004870ada123429c856b000000000000000012c0fd028185940a6e144c28904ed0a00144429d83f60a82000021083f5087a168c2c805a20000160c2c005020b420fcc1f90000, 0x209a40ac83493b61f66415891d93d41f6645cc80712a327924cd89db906920fe425089490af22224754912132c00004d047dd110323764cb07ed135d212a4cd47d993d422144158834904d227649f49228000]),
  (5,7,55,145,[0x26584d249d511bc208c49f49459094247242bc25b84ab07e200002588000000000002b7051408be10e800000000872118c246800002dc127c2b6854d0ad800000000553012c0fd028084e10a00000000004e70a6e14a428905820a2214ec21085040000000000000000b4616402bf00000b060fcc2d08000, 0x42f46fc11ea20d241548be912925e8440c81790ee1fb646e482b104d27684ce898b8fb31fd63f588ea9111279a47fc8b612f4262e45f49c710b61fb03f208dd9103225048347ee13171e684be884a90801f6646e48dd8fc82646440c8b9933a20d2413480a92a0250849309bb91d500003fac9e41126, 0x11ff0000420083f134a26744d2883f0f3327544e5480a938e273c4134928902b20584a1093192a02516455c834905524a247a894212a2247441588268ef423723ecc85e923922e600008b613c9200e488885b1111]),
  (5,7,55,161,[0x25ec00008071069209a49f494591b2247242d825c83d907e20000000043e00000000000000008be10e824c843908c60000000000002dc0000000000000000000000050109c20fd027f80000000000000000000000000000000000a6e144c210852f0a22000000000000000000000000000afe15f825c0000, 0x22ae436499a93aa265840a88071069262e411897b1320248a46ac7d992b5237444987f58fcf22063f2099d11ff22e64d2499a916c217a43807ed13a3264a4c5c8de131f205441348039015247c46c87dd123823aa4f1c968912622143fac88191ff26924d289af90f51dea40b88b610ee262e46f098f938e, 0x1f9046e48ee12b523aa45b087013412444436499d122323fe48348071056209a4ea880a9046262e4e7498f8fb31fd647a88818fc81fac4754968935d22d843b8870122323fe43649a4934a1bf04ea88071056209a401c82a131025ec46ac85b13d41f9e477096c0fc827644f2087a920622d842f48ff920d, 0x278e403882b104d20aa401c9da133a244647fc99a0fba233a4a2c926924e27c240b48b610e0256a47549d912d120544038834904d20aa4ce89a411ff241a46c899a90b61f6644447e40fd623d446e497311ba21dc3f689ae9157240c4ed09a4122323fe41588349055200e4cb082a12f423784e7488193e2, 0x27a840548231054237447549d90fba212a42d88ce92a022d843b893e928b22ae498c9f111ea20d24b9880a91ba20a84f1c9688fdb26ba42548d5919d249843d4945916c21dc438091e11b9256a4b608071069209a401c80a902c244448188d913481f7446ac93e923822e6498c81710ee1fb44b988dd11d5, 0x23b83f648ab90d9276e4a8091d12a1200e411882a109825da4f508dc91dc25cc3ecc8701261248a4a1091d124c2516413480a902c20a847a88dc92e6256a4b6085b119d217a49147ec90d9247c4a8491c1069200e405482311b923b84ad496c11ba235642d87d9916c217a4380926115725164938807104d, 0x20a846c87dd12a1216c3ecc9ce938e262041588349055205848f893e928b249a42d88ce931f26204bd88071056209a405492611b224703ee88d590b61f664e3897b1320205440388349007254248e08d91239212a46ac8ce8fb37192000086c93e1248a4ed8942124c202a415000011f127c44bb48f511b9, 0x23563ecc8d913341f7442d88ce9349266a46c87dd1095216c4054823105427464c9498b931f209a401c80a905423784c7c97b10b620d24e8c803904620a84e3899011ab1f664038834904d202a4e3882a00001f7442d88ce92f4201c4e749881007205835ec950123e2356467498b902a201c413482a9015, 0x42d87d98fba235642d89a411ff]),
  (5,7,55,175,[0x266a45cc000113b265846f08071069209a3ee82c803d907e200002c180000b121684246845f08740000000043908c615b828a000007ea10f428084e10a00000000004e7012c0fd02b6854d0ad810f82b78553000012e800000000000140821085370a26144800005110a7612dc255800009620fcc1f90000, 0x208c4698929000022f645f0807106922fe3ee88be125021b24a2c80a906923e23f6491d12a2200e415882a8fb3227643d46e711b92790403891111ab24fa44ec8dd90bd00004364834904d233a4a2c8b611e521dc3f6c968905620d245e87d991111f90000089d934a22ae45f49ce9015208c41508850feb, 0x41589ba1015])
]

private def c3Chunk_4 : List (Nat × Nat × Nat × Nat × List Nat) := [
  (5,7,55,185,[0x273c43d4870131f2054403880a902c209a415000003d907e215fc2bf0000093200002c4845f08740000000043908c60000000000009c2140000004e709fe15c025d8000012c0fd000003f6000000002ac854d000000002a980000000169821080000000000028984ab0a6c14bc25884b90a2c0fcc1f90000, 0x20a846987dd13c8237247708f290f525cc42f496890d9205440b0834904622f846987d9916c22bc4bb496c13392694488891191ff21c040a880a924f20d2413482a13256b42000097312b52694488881691ff1fb200009d19374201c40549bb91b2209a46747dd0feb1fae48888b992a522764e8c9ce9373, 0x23d445f092710bd21c04a88807102b202a46e88ea904d234c000087a928b279046e48f2100e200e40548d913351f7449f49511084217a3d2486c91e520604b98816104d22f84be89458fd923e243b887011bb25da4b9895a901520d241509d18fb31bf047a88dc91bb25da43b887010d925a24038912104d, 0x273c3ecc823117c234c42608231054264641a48ce93251f744c800001069209a45f07dd123a205846c89881083247c4fa49269015262046c88ce924c24703ee87d992f6200e405482b104d234a415093e928b247c4f30000100720584a2c82b13c8]),
  (5,7,65,95,[0x241a41a482692a020a84498888902a275444ec00003d907e212f029d056d0a9a15b00000553000012ac22f843b0962132422b8439036c000023485130a2414d8000052f0a22025800000000932000000000000b28106c0000591085a163c2c1843e0000162428084e10a000000273850400000fcc1f90000, 0x27463d20815107e1bf042607dd137322064d24816113b26e6455c9cf11aa2694449c807137426ee45b08af11e42376413482a1128200e41f885091e51e6844ec97b35816dc2d60400011f120d2000089413e227a840a884a90af000046ac7e791e5224c4f5088192221bf040a880a917324c243d485e919d, 0x9e4100721423d24807101526944ad4815100721343ee87d98000210045cc91c9251]),
  (5,7,65,119,[0x233a42f47f5933726ba444495012e61f7447c400003d907e2000000004ab0000118026484b90b2615b42a6856c0874117822b8439036c118423485a407e810f024c8000012c144c29b00000a5e144400000000a06106c2c08580085a1400000000009ce16442d1016e0b1e1408000058900000fcc1f90000, 0x4c4083f11ff27944cd080710072128491481512a024c2479c7d9934a201c45f891f137625cc41589229373200e4c8885791b922f846e49d89226240c41a48ff900e237246e886c8fc823fe483482b0eca26e846ac8d28fcf2764449c8819341208c3f6896c11d5]),
  (5,7,65,175,[0x21343fac7eb13b422e64be48af13202540465800003d907e215fc2bf00000b06118024680000a28117c21d843a08bc115c21c81b607ea11a400003f40878140427684e1012c139c00005530ad610f800000000000106c28a8000085a12e800005370a26144800004ab0a7612e025884b90a700fcc1f90000, 0x1046234c41a48bf8fba25ec41188be1239264046ac8cb12a01f66401c82b1046232c46987dd12a02544401c8dc905620d241188dc91e521dc4b44817935e205441a5b248fcf00004d788af000021dc4ed08039196]),
  (5,7,77,95,[0x209a4888881902a202a42848b9924c227648e425e03d907e215b42b600000ad610f4255800000001324000000007ec000021d845108bc115c21c85130a2414d8000052f0a22164c0000000093200002ca05700b4a10b4000043308c216442c805a20000163c00000000b12140427685000a080fcc1f90000, 0x247242848d411572054499480a90b6237245b08dd905526e44dcc8151320212a41fc8d51395209a411888193d40000425485791571fac41a48dc9317202a4f349ee122225443ecc7eb91b920d2449895210072766488c89d8fba26903fac7eb8fd6264040a89e41015241a4d308af1261266a46ec97a0feb, 0x241a4a80951117322d8498499a124c25da4d2891f10b622e64e8c80a8df9]),
  (5,7,77,119,[0x20d2488880a934825484d7892291572498426829d03d9096e12ac25e04c9000000002b685590ad800002b585930000000021d845108bc115c21c80000000000024c8000012c144c29b00000a5e14440000000000010b400004330b020000000050109da140000004ff0b221688000058f000016241f90000, 0x200e40b099610972640455c84012061fd64e3897311b920d241189e6901527b84c948af13ca22ae42d884d138e1fd63f588dd11d5209a415099292f4202a488889d915e241a42849a510bd25a247547e40fd622064c40834904d279440b099d134822e6455c922923e21dc46e49d8932c1f904c5c97b1056, 0x27544dc884d134a202a45f88af124e216c41f89c7137420ac493091c9395212e4bb495a9157210046e491f106920a84dcc9c7117322764b448dc91e4237a49309269046202a40b0973116c22bc47708ab932c2134440c91c937225da401c96c11b922d844ec9d8907e25e84c5c7e78fc8220641a48269054, 0x262041f88af1157215e44ec8ff933a213445cc8b6115720fc428499d1334227642d891f10a1202a4d2893e9157210042bc9d1900725404a2c8f39157]),
  (5,7,77,125,[0x244440ac803901522e648f89260fba214246c825583d907e21694264800000000000000056f0ada15b000000000ad6118421d845108bc115c21c8000093200000000000012c140c28985120a6c000029785110b0210b429d04330000140427685000976000000003f5087a16442c805a20b1e0fcc2c48000, 0x1e9046e48d90fb3209a40a89bb93d427903ee8857910325b047548161320225449949ae92e627d246ec80a915e22fc48889a08fb31f9e44989e392f523fe45cc912113b24c249148ea8fcf220641a4816133a26904d249459080214246ec7f5912720ac40549a412a626944a8884a907e1f6643649138fd6, 0x269241fc93e915e247248e480a939e27d24150803937623d43ecc8231395]),
  (5,7,77,161,[0x263e4c409d5102a201c415482a128b27c44ec400003d907e216442d1058f000000002c485a10000000024c80000a0810ec228845e08ae10e42b60000000015ac00005a6012c10f400000000a0213b428000000a7410b425e04330a2614d8000052f0a22000000004b70956000025c04c90b280fcc1f90000, 0x279a4f708dc901525a241a49af134a23563f3c7eb11b923744b4480a933a240c41508d9125023e246e47eb12ed22d84d20803904d241a4c5c8cb1261220647547e78fc823ce4d288150df8262041588bd123e1f7447708dd8feb25b03f68911116c263e4bd899011ab249849887d990a1224c4d7489411ff, 0x903120d22f446589901056274646c88d5902c20d249308d913e2200e48f8826904627a84f35b2480002508401c00013b223b845ec8b9902a251640b08f5117a23aa4b60927116c27d240548d911ab233a45fc7d98fc8]),
  (5,7,77,175,[0x23fe483485e9325205449848d9124e20d247c400003d907e200001fb057f0b2015f824685a60000168425d8000000010ec228845e08ae10e40000570000015642a6856c012c13b4000000009ce13fc0000000000010b400004330a2a00002820537096e144825c04c90a760000000058100000fcc1f90000, 0x234a411895a8fcf1f903f588af102a200e4d749769058236441189030feb24fa3f2089d91572056405481612e625b045ec8d30fb324fa3fac7e791d522bc40a897312b5202a4b44834920d1f744c41b249251212800009af0000240c3dc8877132c1e904e5480392fa24c44fa48ea9126216c4b447e78fd6, 0x7dd0fb320d247fc82311b2235641a47dd1325263e46c891f0fba202a4c409b9105424724f888039372272a41189f492a01f664c4080a937320aa46987b9127d251640a89c7100720d2411893e92a21f744f2091f113b22bc49f48d9106923d446e482a11d521dc48e49f4900723e246e48d59069]),
  (5,7,85,95,[0x27b84f207f58fc8224c4d0499a90b620fe3ee82ac83d907e200002a98000095610f425c04b109720fd000000000a70160025d000008be10e822f05130872118c000052f0a22025828a80000932165021080000adc1450000000008c20000000057f0b2215f8000058308c000002c4800009c20fcc27f8000, 0x210042d8991907e213448e081510071e90469c9bb93aa26e44c9482b0fd62798403888890072058479484a91aa256a3fac7e41374224c46ec807101527b841fc91212d8275441a49cf132523ca40a880393b2216c00007d99196273c4fa47ec0feb20ac3f2082a100e2542420083f10a122f44fa49d88eb5, 0x84d0fba1cc44284912122220fc42687d99080241a4a8889d915e23fe42d883f0f331f744d28945935d216c4cd493112391f7440540001262]),
  (5,7,85,115,[0x262e41a49e513df2796420485b11572476498825b84ab07e212f0258856d0a9a15b0000055300000fd00000000000016942b7851508be10e822f00000872118c000048d0a6e14482b805110a7600002108000097600002c100000a0415b828a0000000014e428084e10a00164027385040b060fcc2d08000, 0x210041f88b6113b24723d748b9924d212a40bc83f13aa237842609ba12b522bc401c80a9374000046e49d8907e2250415882310071b9e4f2079a1095220644448dd91a9202a4bd497b913b213046e488191e525f2401c988117322d800007d991261f9044a09e41046200e48188b99335215e41f87eb932c, 0x4d2899a9095])
]

private def c3Chunk_5 : List (Nat × Nat × Nat × Nat × List Nat) := [
  (5,7,85,145,[0x266a47fc9e4902b20d24a2c9c7139e249e3ee82c803d907e200002c180000b121684000000000000fd0000056d0a9a15b0246845f0874127c000043908c600000000516012c14e000000000a04000021085370a52144828084e10a7600002738000000005b8000000008c012dc255800009620fcc1f90000, 0x22503fac8dd0fc825cc401c8161069244448188ff917b2060440c89411bb23ca3f586e79007205841509a5122424a446988f891dc21b23f5c9730fc8264a4c5c80a904620a8455c8df92a01f6646e48dd90bd220643647f5933a25ec4038834904d208c4a108ce92a21f7447548bf90f521dc42f49961349, 0x24a248f8942124d2746415882313cc249c48e494591a6202a000082313a322ae4c908cb11a625404a2c80a9055249e41188f511ab233a4a109511007209a41548b611b9213045e87d9927d26e84038803901520d246e88dd92e61f7445edd289103205e00008dc91dc25da4134000116c263e4ce88d910bd, 0x46748d3133a269445ec98813351f743ecc91111ab233a46588be104d]),
  (5,7,85,155,[0x201c4bd8912116c209a45e88ce91961f744a2c25d03d907e215fc2bf00000b060000000058900000fd00000000093215642a6845f0aa615ac000043908c615c00000000012c000000005380b000000210843e09da138428984e709fe14bc2888000000005b800004ab08c012e025884b90a280fcc1f90000, 0x237445e891391a61f743f208f511b922bc413491e11a9236445e89d911b923b844ec8348dce00004c948d58fb31fd646e87e4100722d8000099a922223643ee882b90e021b24bb4996101522d841a48269054232c4ea89d191d51fb03fac8151317202a45788ff939f249846947dd1284220642f487012f4, 0x7dd0fb3247c46c89ca904d208c4150840924e26e84e788d3000020584a8882b13c822f846e880a915e27d247a88cb0fba1f6640388039015]),
  (5,7,85,175,[0x1ee43f207ae93aa20564e78931104d1b9c3ee82b703d907e200001fb00000000168c24684bc0b0600002c105890b420000000045f087411782b6843908c600000000553012c000028084e10a0010f82108000000014e00000000000012dc25585370a2612c400005110a76000028b00000a720fcc1f90000, 0x25403f2086c91b923b840548dd93ca20d2411882a0fb325163f6087711bb23ca40a89ae9007266a41588349251263eda0400010a1237643b87e4000021b24cd4803920d244841348cb139e6b02d725b709111215e4f289a400001f904cd486c8000269c4c7c82b106920a800008851080215e4d2899a8feb, 0x1f7441a48ff931020ac465897b0fb3233a41a4823124c26e84c7c8bd119624703ee891c9310275441a492712391f744f880001015249c41a4826917c20a84f20931100e202a49f48d5919d209a47c47dd12382054401c94592a222f441a48cb11bb1f663f707eb12a223d4401c81611d523ca413482a134a, 0x134c]),
  (5,7,95,119,[0x20544038826902b23fe4a1089d8fba23563ecc26483d907e216242b6856c07e810f000000000000000029c058002dc0000000056f0b261184000043b0874117824c84390a06144c29b042d0a2214080000000000000002c9000008c0000000001b6000016042d200000a021400000043d0b2212ac2c78000, 0x27b84f1c99291e600004e549769069209a40549e3932225e846f49a591ab23784dd095a8fc81fac4038803901520a84c80911120d1f744dcc9d88feb25a2440c98b904d20aa401c82312a322764a108d59374237244987e793251f9040388349055200e4d20950115e247045e897691dc25a23fac7e79111, 0x113b26ba000090311ab205a457885b0fb3240c47fc8d9123e216c47fc922916c24704934840120d25404a2c8af124e1f743ecc99a12f8247045b089d91b2235645e8922923e22e648ec8f39376210042d88bd0fd620d241509ca91bc23e247a88dc92b5279a3fac888906925da401c8ee11d5]),
  (5,7,95,133,[0x1f9e40a89a5104d249a4be09e4916c1f7446582bf03d907e2000000000000b4210f02a6856c0a2a15ac000000002dc000029c04870000123421d843a08bc000022b8439012c0000000042d0a26144829b00000a2214ec1fb054108c014502c904bb087a13b4000000009ce000025b8000097012e41f90000, 0x20544754968915e26204e548888fd72762411884c92f526963ee8885137427a83f3c96892f5264045b08bd1196224c4e788888feb20aa4c408de935d235645ec7d991b925da46ec95a8fd6200e41a482a123e22bc46c894590ee23aa436479a112c2690401c91212a024fa45789521196213443b899612d1, 0x8de917b22f43ee88be120d24c245f891f123e208c493893e917a20d2493482a12f826e84658945902b20d2415489d91ab23763f3c84c134c]),
  (5,7,95,161,[0x1f9e4bd47e4102a22d844ec9d51069250849f42d203d907e20000281843e0afe16442d100000b1e000024c816e0ada15b000000000000000021d843a08bc14e022b8439012c10f4000042d000014e800000000000140428005370a2614d800004ab0a22000026480000000164800000000b260fcc1f90000, 0x24fa3f589e693c7205845788ea90692698415099292f424fa3f3c84b0fc8201c401c8b6115e000041348bd0fba266a4bd485e93c821b24be07e78fc8202a4dd46bd92b522764888903105723fe444497c10e0237246e87e7935d256a401c9a4132520a847fc8cb12452470475485b1126215e43d48771317, 0x20d24834823105424984ea89069069235645e88bd923926e845789229055247c48e08d313e224fa46f489d91b220d245e89ca928b21044f348b99336227645788269046279a4e809d913c825403f58807128b202a45cc8349055235641508cb12841f9040a88071007279046c882691ba208c45ec7d98fcf, 0x7dd12d1269042087d992f4266a3ee897b1196234c488890311ff]),
  (5,7,95,175,[0x26583f3c815116c22f44fa48cb1069209a3ee825d03d907e200001fb000007e810f0246857f0afc00000000583000000002c480000a9a15b021d85530ad6000022b8439012c14e0000042d087c13b427080000000139c00004ab08c012e025884b90a26144800005110a76000000000000a280fcc1f90000, 0x1fd63f3c7eb115e23764be08cb1054264a43b8870127d244a47549a591b226904b607dd120621344a888770fcf200e45b08af117a209a48187dd120d25164be49278feb22e64d7489d91ab20d24c4091192241f66444484010b620fc3f3c99a8fd6200e488c8cb1069272a411882a110a23ca4be085b10ee, 0x12ed1f664ad49918fba232c41588349046244648348bd9055273c45e87ed926120d23ee8932115e244e46c88bd1046279049f49b9937422e644ec8bd906920aa47907e7902f254040a88d911e422f441a499a12a0]),
  (5,7,115,133,[0x23aa440c888900e1fd64cd0926119d234c3ee829c03d907e215b42b605900ad600002c1843e0000168400005030b0415bc00004870a04123400004ba08c00000210845f087415b821c84630a26144829b00000a2214ec29c85410000000000003f5087a12dc00004b809621404276850007e80fcc1f90000, 0x22763ecc926122322ae47fc8cb127d227641549ea1097247645e87e413cd208c4dc88dc92b5202a4dcc7e4106925e845ec89d902a265847907eb905526ba499c99a91b9264a4bd080a8fc824cc4914911120d]),
  (5,7,115,145,[0x25cc444493090151fac483483492a027c44ea800003d907e212f029c056d0a9a15b02c805530000160c00005820b12168424680000000127c2b8000008c00000210845f0874000021c8463000015b828a05370a52144800005110a7612dc2558000000012c428084e10a000000273850407e80fcc1f90000, 0x2446455c911917322f64ec4834917a233a44ec9b99059209a41548bd115e23c84a2c84c905626e846988dd9099202a37e49e4000023ca45f097b12b527544dcc7e4106922f445cc95a800024a24e748dc9007237841348d9117322f84cd49ba91f1205440387f592d820d246ac99a917c2276483485e90a1, 0x4d787d99173]),
  (5,7,115,175,[0x1b9c3ee89278fd6233a4e74950128b210447c400003d907e2000029c80000000140824680000a7000002b6854d0ad816402a985040b0610f400005890b420000210845f0874160821c8463087c12dc25584bc097012c428084e10a0015b827385370a2614482b805110a7615bc28a800007e80fcc1f90000, 0x101525f04a2c83492b5217a4ad4834920d25f445f09bc1084230044448bd913b20a84dc89ba110a235645cc8269046]),
  (5,7,115,185,[0x25cc42687eb1196273c4f249ef106920a83ee800003d907e210f80000000093212e8000000002dc000000005380b0015642a6857f0aa615ac000058308c00000210845f087400002558463000012e025884b909da138400004e709fe000000000000000145028985120a6c14bc288800007e80fcc1f90000, 0x25e841a47d9928b215e41f88f2935d1fd645ec8b612f5256a3ee890692fa2376479483f10a12058373c8be12f626f048908c01084237242f48701080216c41f897a0fc822764888826937220a84dd1bac80001e683d7885e90e01bf23f6097b117c249c000082b139e208c48a09ae933526be43d48bf90e0, 0x8268fb320ac4f3000012ed1fb248887d992b5208c41509120fba22764dc89ca93c8273a4cd88cb139d26e64dd09cf104d24fa4dc889d915e244e469c95091b9208c42689501196234c45b08f891ba209a4d78870100721343f607f58fc822bc4d7c992904d217a46e4803902c23c846ac89d91a7])
]

private def c3Chunk_6 : List (Nat × Nat × Nat × Nat × List Nat) := [
  (5,7,119,125,[0x20544038881936023644be08d591a522f64ec42b603d907e200002c885a20000163c00000000b12000000005a50000118428180000a0411802b785a4093210b42b70592087611782890457087214bc28880000000000000003f6036c000000000000000000025583f5087a132425c843c0a0214001f90000, 0x1fac411891f10f522064c9480391ba23aa3f3c82692e61fac4cd0927115e221440a8807110322224ad47ec0feb25a24938942120d24fa449897a902a25da440c96c11291fb03f3c8ce919625423ee87d992f6273e493c88512e6205640b082b917d250849f48bd917c212c45b096c11bd244c4b449d01126, 0x10f51f664cd087a915e1f7445b087a8fb3240c4a808b991ff1f744a108ff920d24fa45cc87a919d241a46948cb117c22d83ecc8d5919d251646948bd8fba21ea45787ec0fcf1fae41349d193252374475497a902c26584e548dc8feb1f90411882a124f26744e5480a91dc25e84c5c8348fc8]),
  (5,7,119,133,[0x202a48887eb120d24fa46c89a613e922f43ee800003d907e21534000056b0b2015f8230858f0b4c00002d080000000000028a8487000012340000570000010b400000960876117800004570872144829b00000a2214ec1fb05410b02000000003f5096e000025c04c90972000000004ed0000139c1f90000, 0x220640b08dc8feb26204b988ce917b22e644ec7d9b5d126704ea89ee1007000037e497692d823564d048cb135e000049889e69126221446e48dd11d51fac41509ae917a24c248f87dd124e240c42d8857907e25da449888510071fb041548231206236445e88ce92f9232c475498f90b6256a46a0968902a, 0x247046c8906917324fa415482a1223251646749a6113b1fb04a2c951105427a8425c9b911b924fa3fac7e793b122544f348bd11e425ec401c97b93e91fac4ea882311b925e844ec95a902a27c4401c7e78fc81fac4754988117325a23ee88851103205447c47f58fcf208c425c990919626823ee889313cd, 0x3ee87d9919626ba4d048ce919626744d7c8bd133a232c3ee87d9923e]),
  (5,7,119,145,[0x240c4d8082313e9234a46589d893dc27644e5429c03d907e20000000054d000000002b585910afc00002c1800000000000246800008c0127c25d0000000010b40000096087611782b704570872000000005370a5214482d305110a76000000004b8096212e4000050109da145800004e700000fcc1f90000, 0x25da4ce88cb133422bc3ee89271206216c42bc84d131720543fac7e79055208c41508cb120d22d84578950108023724cb09128eb526823fac826924c208c45ec9120d7a22764a107d991b9237441f8881911126744d209ba9069209a45e88cb128427d249f47dd11a721dc47949128ecb213440ac8038fc8, 0x23724c5c942127d1f9041349d191b922e6469c7d9902a20564be47e40fd6235645e889d92b525b044449e390071fd63f3c98b91b222e64b448b60fba6ba2440c000102b23723fac82690552682000099d11571f6642689b911f1273e37e498f906922f64d207b98f4824a449888851103205446e88ea92f6, 0x115e22ae4ce899a0fd9232c4d2491f0fb3209a41188ff928422d841a4911120d23cc4fa47d98fd825084f888231054273c45b09500feb1fac41548d91173]),
  (5,7,119,161,[0x214240a8968926124443f588d9120d271c4dd000003d907e2164c25e0580000000002b685590ad814e824c857e0b44163c2c185940b1216840000000000010b400000960876117829d0457087200000000000096e12ac00004b1099214d8000052f09da140000004ff0000141029d043c00000fcc1f90000, 0x272a4e7899b115700004f889420fd6233a413482a11ea237246f09d893dc1f9045e8834904622bc47709960fb3200e3f3c945939e23e246e4823105422fc4bd098b90bd20fe475484d100726203fac7e7919d247c465882690ee216c46ec996131726903f607f5917a249845ec8348fb323aa4cb085e90b6, 0x98812d822bc4edc7ec904d0000455c8ff923e240c41508d38fba22f441548ff9157254049f48d5904d241a4f50942128b1f663f608d912a0]),
  (5,7,119,175,[0x202a48887eb119d22bc4e8c83492a024fa4a2c00003d907e212ec1fb0581000000002468000000015642a68000000015ac2c8857e08c0163c2d30000000010b40000096087611780000457096e000000004b8099212e4000050109da000000004e709fe144800005110a760000000043c00000fcc1f90000, 0x20d241347dd124e21dc4bdc8f891b9205642689a08fc81fac4bd089d92b525b048187ec920d222247a887711d5215e41f884d0feb1f9e4c408b992d122d8411882a13cd1f74440c8dc91dc23764d04857932c1fb03fac97b117c24984c849ea104624744ec87d991d5224c442888890e0264a42d897312b5, 0x208c41508dc93cd1fd63f3c7eb117324fa45788f511b920a84d748160fd81fd63f2093e9173227641348ee104626823ecc85b10af20fc42687f58fcf1fac45cc9a0916c262e411882a128424fa42bc81591b91fd63f209a091732674413498810461f6649f484010b620fc46e88ea8fcf26744d2099a12f6, 0x3ee87d99325263e3ee8826904620a83f6483492e6208c4b447d9915e22ae41a482311ff1f7445f0927116c23fe411882a1372232c4888903120d275441189ca8fb3249c45f08b9913b209a4e8c9b9927d25163f6091d13aa26e44a108b612a2]),
  (5,7,125,133,[0x22224a8093e800023aa442893e93e9232c3ee82a683d907e200002b580000b4615fc2bf05a2036c000028100000b42118000004870a2a123428b042d0adc14502c90096097410ec21d045e0a26115c21c84bb0a2214ec1fb05410000160425b83f5087a12e025c83f4087814e02c0000009da0fcc2738000, 0x8889069221447547dd000025ea49348af11b9]),
  (5,7,125,161,[0x216c4d249a51239210245ec834913b24fa4e542c003d907e200002c98502000015b42b60000036c000024c857f0b221688000058f000012e82c4842d000016900000096087a10ec21d045e0adc115c21c84ab0000000026485370a2614d8000052f0a22140428003f4087814e825d80000a060fcc1f90000, 0x41348ff9069241a3ecc9ea11a6273c45b06e71196208c415099612841f9046e48ee11bc268249f47e791ba23aa4bd899d1335271c46e87e791b2266a4b9891f12382222401c8de135d248a41a491c125023fe000080712f6264048f88bd9250240c45f89d011d5]),
  (5,7,125,175,[0x269442d800013e9234a48188179069209a3ee825d83d907e2000029c00000a72160424681b60a9a000000005530ad612e8000057f0afc1688000042d000000002c48096000010ec255845e087c115c25884b90adc1450000016e000013b427085370a26139c00005110a76000000000000a2a0fcc1f90000, 0x1f66d72484d000023643f3c9d011f100003ee89960fdc20fc428495111ea22f8413482a134a25ec49f484010b620fc47547e7934a20d2413482312272516425484010af23763fac99a905620d249149288fb36a92d9c5ae49111000043b89ef134820fc0000000126227d241588231054221447949ef10ee, 0x9928fb325ea4bd87dd106922ae4ad4968915e20ac41a4823120d00003f207eb0df920d24dd09ee0feb1f9e3f5893e915e1f744ec87ec0feb1f904a2c89d91bb]),
  (5,7,125,185,[0x205440388cb117322764e749c7104d20a83ee800003d907e210f800000000932000029d01b6000000002b6854d0ad800002a985040000168c2c8842d0000163c2c18096095610ec25884c90972115c21c84bc0000000028084e10a00000027385940ae0000028985120a6c14bc288800000000fcc1f90000, 0x1f9e45cc8dd90551f743ad4000102c23c845f08d312f524a24b9885e8000200e42847e7919625ec413482a118021ea47c48151007235645e88af12d8209a488c7dd0f4823723ccc8151323215e4b986fc105920aa48f07dd1103000042f486c9007202a493889d915720ac413482a11aa224c4d7487a90bd, 0x8268000262049847dd113b0000413482a116c25cc41a48230fb3244842689ba116c2544416480380001f9e3f5889d915e269440a884a91ab]),
  (5,7,145,175,[0x265842bc990135e1fd648e4834904622ae45fc2b783d907e212f01fb056d0a9a15b024680000a7216502b800000000108400003f50866000000005a30b2212dc2558096096200002c485a1087c0000000045f08a210e8000043908c6000028b05370a26144828084e10a760000273850400000fcc1f90000, 0x20d23ee87e78fd620a848907f58fc8208c455c7d980001fd641a482312a21f7445e8850928b26e841348ee11bb210042bc7f58fc820ac41a482312f600004a808f88feb23ca4cb083493351f74405493e91b923aa4c9497a131020a849307dd1007251642848dd8fcf262e4bd8823109924723ecc00011f1, 0x41a4823124e]),
  (5,7,161,175,[0x2128428495a92d11f9e3f5c7eb120d24fa4a2c00003d907e215341fb056b000000002468000000010b400000000a28164800003f5096e000000004b8099212e400000960afe15f800005380b1e169800000000b4212e8000045f0876117800004570872144800005110a76000000004ed0000139c1f90000, 0x27624f347dd13c8200e4dc88f891b9262e4d0493090af24983fac9ea0fd6208c4bb48b612b5205447a880391d52356465891f1080249c44a47ec0fcf1fac411882a12d11f74440c8dc91dc25e84d04922924c212a48e48be939f1fd63f2096c1046237a44ec7d991d5224c44288151349236445e89f1117c, 0x209a41189a091962444481890693aa23e246e47e412f4227649148bd11ff232c49f4857909a23aa3fac988117322d83ee88d911ab22f446588f5107e21344d747ec105520a84fa47dd128424fa46ac9d191b9215e4c409a0933a209a41188b9913b1f6649f484091b222f446e885b107e26744cd091c904d, 0x3ee87d9923e22763ee8826904620a845b07e78fc81fac411889d93cd1fd63f3c7eb11731f7445f49e40fd825cc41188b611ff279045f48948feb209a45cc89d927d212a46f4913122225084ea89b910462372469884a9080215e49f47f58fc8])
]

private def c3Chunk_7 : List (Nat × Nat × Nat × Nat × List Nat) := [
  (5,25,35,85,[0x21344b4484c0ef41bf03ee88f88f330000493000003d90000000022b800007e20000000043900001534000000008c6000000004b7000015ac0000000095600000000000090e0000246800009920000000000000000000276800008360000000042100000000273800000000000000042d000000000000000, 0x7082d5247f591b91b9e00008ee0fc8237e4f2c00012f421c04ce098b934d2508494485791e8237c4a2c76591031fb642847ae92d82276420c7651098248a3ecc0000eb573b2d5a5dd891b91fd637e40000f9e23aa44ac81790991fac4834000104d2670411891e127d24a247a083f11be256a4be499d0f48, 0x1f3c46e499c13391fac43808ea91e824a24118000120d1e904c5c97c907e24fa37e0850800021343b2895a92521e663ee896c12d12258000079a117f23723e7889592fa23aa47fc7eb0000267048349a6904624a242bc8f4127d20fc4be49458f48256a3f6c84d0df91bf04b448070fba213044b08f8b8e9, 0x23d03f588dc909826ee3d2082311d525f241506fc107e1af6483499c80002134373893e8f3325cc49487dd12b523d2000089639311f3c47a899c109823723f588f4132324a247548230f4825e84be4906922720fc37e0000127d1cc2426884c913b1e664ad47dd00001d6a4ce4968b5897622e94484c13cb, 0x267044add408fdb24a2491487011be210649308dc90af1eba00008ee0eca220642608508dcf25e844ec75a9317237e4a109e58fb300004ce094591e81e9247c47eb12511e9046e49111046213037e08ea8f5d20fc47a48818f34241a4268799928425f449f484c8fba1e92000095a90156d2247c47e40f49, 0x2796475400013381f7400009069098262e47a1c58b58978723f589b90df825f247c48230000210600008dc907e2132477079991d51af442680001098241a46fc7dd13381f6644ac93e92511fb63f588f88df825f2411885791b9225837e483f11a923aa3cd08ff90982134483497d100e00003ee88bf927d, 0x26e4415081813cb1af447a88509059237245fc91113cc201c47a081791ff24a440547a435497162e4c484c922725a24118000000023e247a883f0f33000046e475a909a267244ec99c11d51f7444ac97a11e8241a4c8daa8b6116b124b4487012f924a441188f880001d9444b083f11b91e66428479a109a, 0x25b04ce075a9103214249148f4000022763b2c9260fdb237200007d991dc2106411899d10991e664b4483f1338247837e48f8909a23d0493089591b9205e3ee87a4000023aa3bd08f49099208c4b440000f3320fc440c8f893381e92426882c91b923d048888958fba23aa3d2080a8df9209a4b607308eca, 0x491484c11f126ee4ce4991907e256a3d20895909a22764b446fc10981f7439848f8909923d4494499c0d7a256a41f884c11e825a24dc884d112b1e9047c499c8fba00003ecc6fc11b96b124ad48579098267041f8968800022fe47a084d11f1225640387a40fba1fb646e40000df86a9242609e590af, 0x22764a2c9a692511b9e3ecc96c11be6a92e6c5cec8df8205e49f484d000000004ad499d0fba24a2000096891be24fa440c8958df821344ad46fc8f491e683ee89689251202a4be87a413cc25cc42848178df826744b6080713241d964dc89289015213041f89730f4822564ad484d0df81af63d249688fba, 0x3d207dd11ff23d037e490692f924783ee890691e8213042609e5900e262e4164913901522584ddc9068fba25f24ce093e92e6241a44ec92880001f7449f497c92272670426898b912c24a249f47dd0f3427964be495ab8690000420c84d127d213249447dd0fb3256a000097cb8e9250842840000000, 0x3ccc6bd8f481d9447548ea8fb3]),
  (5,25,35,95,[0x21424b607a490831bf03ee88f88f330000493000003d90000000022b800007e200000000439000011780000000096e00000000469000012ac0000000090e00000000000091a000026480000000000000004ed0000000024c800008360000000042100000000280000000000000000042d000000000000000, 0x201c3ee8799800023e23fac8dc91a922fe47707e413cb26f040bc9f4906924784a80928931726ee411899192f925cc3b2c83f0f4822223d749a4109a1bf03b286e712451f66460075a91b91fd637e48d48f9e23aa48f489593cb1fac483482d10e0247841349d0928426ee4c8c82a12f92516489c95a9059, 0x23523ad491e92d81bf23b2c7cf11b9247848f47eb106923aa4c8c9bb904d230048347a412a0244e41509420df8222246a88508eca25164de07998fba26904b6082c905a235237e48dc8f9e26484f2c8ea91ff1fac46a891e120d24a241349bb904626464a1082a122725cc3d2094592a6214237e482c92d8, 0x250846fc7dd0f4927964a2c80a91f11f903d249918fd623724ddc84c0f48209a475491390af1bf041506bd920d247a00008508dce25083ccc93e91a91f744a2c992103027963e788f5123c264846e47eb1323269c4ddc8ea904d1e904fa4913920d254a41506fc13cc25083984850922821343ccc9458fba, 0x23aa46a48ff8f33214248349e5900e00003ee86fc928424784c907a41377248a41a497c8df8249846e48230f5d23004770765107e1b9c44448d493e921343ad495013cb262e4de07d9917f24784b9882c934d23e23f589bb8f482372488882692271bf047547ae905420b441f879a120d21423ccc98b91a9, 0x20d2489c9bc104d23e246a8765105920a846e479991112796428476591d520b448f07dd117f241a37e495013231fac4b446fc122723e2413482c912c000046e482a11a923b83ccc8ea8d7a21424f2c8d5120d26703ee891e0fb31e924a11d5c9377254c3f588f89059244e413482311b9000037e482a0eb6, 0x20a841f88f8923c1e9242847ed91b920b248889e60fba23aa3d2080a8df921c04d207308eca25a242bc9e591801af447a88888fdb23724e88911117f201c420c89591ff26f040547a41228254a4b6082693cc235247c48f510541e6641648dc8eb5214248f484d123c23aa3ee800013e9264648349a712d8, 0x1e6648f082a12d8000037e499190a123e24c908070f481f744a988dc91aa20b237389bc1046269048f075a907e22224914991917f21343b2c9260f48237240bc7d991dc1bf0413495a93cb1e664b6082a123c274237e48f890a12646493091e91b922563ee882c905a23aa420c82d11bf209a4b609e58f33, 0x225637e095a9348201c4d3476592d126ee40548df105424fa3d2082d128b214237e06bd8f4925b03ee8000124526ee47c484c123d269c41509458f480000428484d12d81bf04c907dd0e6123e248a08f51377247835e8945905423544c8c96c12d121423d247a411f1205e3ee89e60fb31bf046e49459046, 0x21424a8082c937725083ee89e58ecb244e4a2c9e6112c21424a108d493771f743ecc94593cb244e4c5c888902f23004268973125126ee46a47d9934825f237e0895928421424168000128b256a3ee89bb91a925b04be4942107e279837e0850928b1bf24d3479a0fba25b04ddc80a91a91e9045fc93e9111, 0x1e6635ec7a40eca23aa47547d980001e903ee88ff93231bf2483491393a11f7448349918f49237c460080712a01fb64a9480a93cb213048347dd122720b24a1093e920d21344ddc82c8fba2508489c952923c]),
  (5,25,35,115,[0x20fc4ad47a490591bf0426896890982132493000003d90000000022b800007e2000000004b7000012e00000000095600000000487000012340000000099200000000000000013b4000049900000000000049f000000002738000083600000000421000000001f9800000000000000042d000000000000000, 0x21343ccc00012d11fd646e46e7800023b83f2099c123c269a4cb089311e826ba46f897a12f921c03ad895292841d9642bc7a410541eba4a2c8ab8fdb1d94373896c0fb321064261ddc91b91fd637e40000f9e23aa47a48bf93381fac483489590bd23d041a499192a025f23cd082312a524fa00009730f48, 0x1bf2420c7cf11b923d042607eb112623aa44b097c9069000048347a4135d000041189500df820a8000083f0eca24fa4be8799909a25164ad400013396c62f305c948f341bf246e47cf0000267047548ff8fd6225647a090691be20d24be487000002540411899c92841e9049f484c907e1bf237e095a90a1, 0x3f588dc92f9244e3d2083491d5213041346fc10461af648348f4800020fc37389500f33262e426484d127d000046a499c0f9e23d447a089591b91fac4be8818109823aa41a47a4132c1e92483482d10461bf04ce49500e6120fc00008ab8f3324fa42688960eb523d24ad5c94b9316a92dae5d28ba49, 0x1e904be496c1126254a3f6c92611b921c03d7484191dc1d9442bc6e710541b9e4cb08ab909826ba4ce097a123c1f6600008f412847262426481792d11fac4be47a411b9244441a40000df823aa3d748231098215e3cd0906907e1e664bd000012a0279642687a4933824fa4055d5cbbb96c624b447e4112b, 0x23d04268842120d1bf24d748963af16b12e4a47eb138e1bf047a4968906922583f6c00011b9208c00008ee0f3323aa35e883f1338000048349d0909a23d03ecc84c12a079824be484c8fd625a237e099c906921c046e40000df9208c42648ea8f3423fe3ccc83f120d2670428484c109a1bf24a808f40000, 0x209a4ce091e0d7a23d441508f411b92648488891e90a120b245fc8ff9083202a3d21ed0800020b44ad4834933922584b448f510461e664ce08dc8eb520fc47a48ab91e823aa4268000132c25f4483481839297262d52495a912600004be883492d100003b28000104623723ccc82a133820fc420c8ea9339, 0x23d04260857905425b03ad800011571d9649307a411b9269a3ecc8ee0fdb20d24b9899c1098256a41188f413231bf24b4483f0f34249847a48dc917f21343d2089591d520b242609e59069256a4ce07999046215e4b448f40f4920fc373c8dc909924444ce484d11d51e90405489590bd25163984765138e, 0x25f24b44913bda123d240c0823127d1e90000083f1157256a37e0895909a1cc24b4400011ea2130e4c48f40d7a24fa41180000000256a4e3883f10981e904b449a6909a22563ecc6fc11b9767249f48700f3323d0411895a90981bf2000083f12d1000042847a4109a213246e48958df81b9c48f0870128b, 0x22ae4a108df12f91b9e3ecc94592a51bf045fc950107e2256426493e92e621344be400012b5254a4a8085793391bf041f893e912b205e3cd084d12b525f240540000f48247a4c5c82a117f1bf04b9894590a1205e3b2c9c712f9202a489dee49046262e3d20000127d20fc37e06bd912b256a426800012d8, 0x1f6600007a4109a23fe00006fc920d00004c8c84d120d1e683d24913923c21424d748f41098202a4ce0913920d213442608f412a0262e48348ab9098267042689500f4920b447a1ddc907e26ba000097c92a021344ce0841800024fa44ac7ed907e2540000097c909a1f6649f499c11e925e841509a69083, 0x7998d7b1e903b288ea91d5]),
  (5,25,55,65,[0x21344b4484c13231bf03ee88f8917f00004c9400003d90000000027f800007e200000000457000014bc00000000872000000004b70000118c0000000095600000000000096200002bf0000090e0000000000008360000000042100000000000000000001264000042d0000000000004e1000000000000000, 0x1f74426000011f1217a46e46e7902f23b841a492913cb1fb84818823133824fa4d3490691e9215e398492893d423d040a877a10a11d944b6080390831e6642609a40fb3206044adc3c91b9217a37e49140f9e23aa4ce47ee10991f9047fc0000fd626704150730928b247a48f083f1251256a3d749308ef4, 0x70f2f30484c13cb1f3c46e499c13391f9041188ea923c000041508f411ff1de849f47ae907e251637e0850922721343ccc95a800022fe3ee896c12d100000001c3c91801d6a46e47cf123d1ebc47549500fc800004ce08ff934d20a83bd4857923c251641f87ae93d41de84ad48df909a244e37e09689111, 0x1dea48f07e411b921304ddc77a105423aa3d748ce8df820fc46a48ff9227245042686e7128b22fe4b980000fba256a48f47ed800070f23e788f51338213046e47e4123c1e9000008ea90541de848187ae91ff237c41f86fc122725163b2c84d1099200e45fc95a8fba000044ac99c92d177a2eea5aa4b649, 0x1d6a4a2c99c123d1de847a49a4104624a2420c99291b9215e3b2881811dc1e6640a884c10a11b9e4818803912b24fa494890693cb1f6640bc99c13d424783bd48f88fc826723bd08dc92f420a842606fc11d51d9441f8913902a230047fc84d117f241a3d7894590991f743bd400012b521dcd5248f89069, 0x22fe42848c0109a2796475400013381f7440bc8ff909824fa48f07e4123e1bf03d748f890540000420c91391b920fc42648ee117f23aa35e884d1228213047fc9290fba26703ecc77a928b77523bd48df8fc823e237e07ae9054215e46e4000122720fc44b08ea91802540426084d11ff1ebc44440000fba, 0x1fac4b609bc0f33247c46747ed93cb1af447a8850905923723ad497a102f222248f084212a023d043b877a3bd17752d52484c91be25a24150913800023e247a883f117f000046e4895909a2672401c99c11d51f740000903123c23fe3d21de8bba96a924b448230f5d000041508f892271e66000083f11b9, 0x21304f2c85792d8267044ac81510a126903984817900723d04c9477a11b91fb83ecc8ee108320a8498484c917f25a241f899c0e611bf247c484d123c264a4ce48dc8fdc1f743bd000011d52646ef44913909920a84b44000117f20fc40a88f893381dea426882c91b924784bd00000fba23aa3bd08770df9, 0x1dea4b447dd1228269042608f893776af24ce47a4107e256a3bd0000109a200e4b446fc10981f743b2c8f8909923d4000099c0d7a256a41f884c123c25a248f884d0ef51de847c499c8fba00003ecc6fc11b96af24ad48579098267041f896880001d6a48f084d11f1247a444477a0fba237e46e40000df8, 0x1eba48348508fdc2060401c9ea134d23d2373c7d992d824a2e1e46fc0fdc251642680000000256a49847dd123d24504b44928928b205400006fc109a256a37e477a91801f744b4499c90ee1ebc3bd081792e6214242106fc126125b044447a48f34247c4f30877109820fc4b9877a0000256a42686fc11a9, 0x1de83ccc8ea91d51f66489c77a0fba254048f091391ff1eba39847dd11ff2478426084c13cb222249f482c91be21dc00009bb91ff1f743d7499c128b25cce6248ff9007000000007dd128b1eba46f899c3aa9213449f4000000025163ee88c013cb1eba4ad4000108321344a2c84c8df91f743ecc95a9228, 0x8bf91a9]),
  (5,25,55,95,[0x20fc4ad495290591bf04268968909821324e3800003d9000000002ac800007e2000000004b70000154c00000000956000000004b10000118c0000000090e00000000000091a000029b000000000000000041b000000002108000093e0000000000000001384000042d0000000000004ff000000000000000, 0x4b4487a91b91b9e44ac8ee10bd26700000817920620d248f09501251241a42108230e6127444d0499190af1de844447651348200e37e07998dce25b03ecc84190987292e485aa491b921ea45fc9530f9e23aa48f499c93381f9047fc0000fd62478413473092840000000082a133925163d749730ef4, 0x21303f2083491d500000000826932323fe3bd09500f5d20a84a106fc1111254a41f8799928b00003bd484d1348256a00008bfb8797372d525b34bba977a2000075a91b91f3c000099c11d525e83f20000123c23fe49448268ef5208c460094210541eba4d0477a128b213241f89528df8256a428484d123d, 0x213044286fc10541af647fc95292a620fc3738942000024fa426484d128b22fe40c099c36197372e4847cf11ea247800008dc8fc800003d2084c11d5209a3bd09030f5d23fe4be482a0df8254a4a10765907e1ebc401c6fc928b21340000731117f256ad525c3cbcc16c32d845e248df921063e788dc923c, 0x1bf04e388dc90461d94420c8ee0f33215e37388888dcf240c401c84c12a0267048340000fb3225648f09a0bc4921324ddc9688fc8247a3bd08dc932c209a3d746fc11d51d94415084c10af000047fc83f0000241a3d7894213cb213445fc99c128b22ae4b4485e8ef51ebc3f208dc9339237c3bd082691d5, 0x25400001e248fc8247c37e07ae92d1209a00008d492a5237241508c011dc000047546bd107e267045fc8ff93a1213448f07d990982508ef45dd4b5491dea42647e412d11bf03d7482690462372000095290542132475400012f4247a41f88ff93382142426084d0eb5250848f00000ef421084b6083493a2, 0x23723ad4996112b214241648d512f42106455c77a38216c22ef447af12f9256a4134952800025a247a882a0df9267046e4731107e22fe401c91e11d521340000903000023fe3d21b08b6196a924ad48348f5d0000413496892a51e66000082a11b91dea444499c107e210647548bf923c213444ac8ff8df9, 0x26464e3877a11b9205e3ecc8ee0df878824134973133821304ad482a123c1cc245fc968907e00004e3891e91b92672426877a000023aa416484c13cb209a4ad499c000020a842bc968923c22fe41f87ed91b921324cb099c909a23aa3bd08ab8df91fac4d208df8f33247c442899c112c1af447a88888fdb, 0x25163bd0000107e200e4ad46fc000021343b2c9688f5e23d4426091e0d7a251641508bf8000256a48f883f10981de84b44817909a26723ecc6fc11b96a924a2c823123d2478415095a90981d6a460083f12d10000428477a109a213246e40000df81b9c0000823134824784260857911125b039848959007, 0x2744d5246fc1339250841f8000109925164b9884d0000254c4ad499c9284215e4ce46fc107e251637e49bb800021344ad491e91571ebc3bd0895927d222246a86fc12e6269042849bb8f34247c00008ab91be20a849f477a0000251641f86fc0d7b1dea4ad484d12a625b04ce496891be6a9245fc7a41054, 0x23fe3d74730909a23fe000095291be225842849500fdb2130455c99c11be23fe426884c123c250849f48ff900721304ce084d12841eba4be491e3aa920fc4a8000000002508426899c10831eba4a2c99c91a920fc4a108c00df921343ecc94593381eba4834888902f2106401c9a092512108373c7d99348, 0x1af63bd079991d523aa3ecc9528ef421344bd08c012a5]),
  (5,25,55,115,[0x215e4b9877a91bf1bf03ee88f893a221064b4400003d90000000025b800007e2000000004ab000012c4000000008720000000048700001234000000008d20000000000000001448000049900000000000041b00000000210800009c2000000000000000160c000042d0000000000005a1000000000000000, 0x20fc3ee88f4934e23e246c88dc91a922fe477087713a124784ddc903112623d04d748df120d20b4440c73092f925083cd08150ef420a83b2894590071fb63ccc6e712b5214241649e611b9236437e48d48f9e23aa4d3489593a11f9047fc9288fd623d041a473092a021084c8c82312f924fa3d749308ef4, 0x1cc447a49733cc1269a41647cf11b9210649447e4112623aa4c8c0001069230047fc77a135d1eba41189500df820a846a88578f3324fa000077a8fba25164b988d493a221063ad48dc8f9e269a4e848ea93251f9049448f411ff237c41a477a910326464a808230f5d25083bd093e92a6215e37e46fc12e6, 0x1f743bd49d0927d2134edc48f890ee24a24c8c7e411b92744489c841906923aa3d748268df8208c35ec8ff91e9000042bc6e712a000004ce88d48fba24fa4c909bc13a11f3c4b608f4125123723f208418f48235447548348ef4240c3d748ff92a5208c37e084212a01d9642bc7af10071bf249f47dd11a9, 0x264a47a485791ff274241f88420fba1d6a4a808f4134d1de8416895a912625f23f6c96891b922063b2882c91dc1e6640a86e710542352481880393cc26ba4e84906923c214245fc8f41284264640bc8f88fc823d23bd08dc93e920d23d7484191d51d944118992102a000047fc8579084241a46a49501338, 0x1eba000083491f123543ccc8d4904623723bd482a13a1215e41648ea93a221063ee88bf91ff269a4d749918fc8247c37e07ae91f120d249487ed8000237241188d491dc264847546bd10af210646a88ff92fa1f7447a0850934d25403bd49530fc823e237e07ae9069220646e49a70df9208c4f2c8ea9083, 0x205447c48f40ef5215e373c8dc932327d24d347dd11d51de842689288fd6251646a4799923e209a4e8491e0d7a25b041508f411b91d6a4fa48bf907e264644ac992905921343bd07af12a525cc41a484211a923e24b608230df9274246e473110af23d2401c8f411d51f744d34903108323fe3d209731126, 0x23d0411897310841d6a4c8c85791f1269a41f877a0fba254c46e49288df81b9c48f0881928b23d04f308151054256a39848bf90071e684b4477a11b926ee42848ee0fdb20d249849d093a225cc41188f40e611bf247c4857932325a24d348dc912b1f743bd092891d5237e4c9099c106925cc4e848421046, 0x1bf04984945907e205e3cd091f123d2134489c823133a21064d3493e90af1bf035ec92892e61f74000095a93a223e2489c8f48f48208c49f477a134d215e401c9730df824a23ee876591f11ebc4b608d511e81af449f482311aa26464b9891f10af269a3bd08f890981f7449448508df8237249f488191e9, 0x26ba46a400012a01f744e8482c8f5d24fa49447ed90af254046a46fc8fba214249f48418f5d241a41509bb9059200e4a108df105a2352428494592f91bf044ac95010af24a2420c93e92611f7442108d492e625f24a80815134d210642bc93e9251205e00007dd12e623d242688d48ef422fe4ce882a112b, 0x1af63bd079991d523aa42840000ef41f744c949918df923fe3d747308fba23fe4c8c77a9227247841f89ae91e8254a42689d0922723fe3ee87ae91e825404ce88ff900723544e847dd12a01eba4a948f410af]),
  (5,25,95,175,[0x20d24a8099c93a11bf0411893e800024a44a2c000048700000000246800007e2000000000000afc000000004990000000024f800008ae0000000041b000000000000421000013b400000000000000025b8000000010b400004ab0000000025880000000144800004c900000000000053b000000000000000, 0x208c3d24000127d224c46e47ed91be23b842bc95312fa1d6a4cb07f58f4824443d7496c12f91f90420c84c131026f044ec99c1015269a49308ab8df826ee37389420fb3237e0001d5c91b9224c49448f40f9e23aa3d248bf92fa20fc4ad489590a11e90426884192d1213000007eb12a5241a3ccc9b91338, 0x21304a806fc93781f3c46e47a4112b20fc3fac8ea912c25f242688df92b5267048887998fd625a237e080a91e920d24ddc90692fa2130411892612a023d04945e6091e81bf246e47cf000021324754973107e22563d2095a8f5d21344be47e4125225a23f5884c13102670483481810691bf237e0950104d, 0x24a244b09069054706249f4857912b1e6841f88dc92f91d944ce084d11d51e6643646fc0fd61af64ad47a4909920d23738968800023fe47a0823120d24a246a40000f9e23d43d2089591b920fc42647ed92f923aa426899c132c1e664ad48178fd61bf00000968905920d23cd08ab8df9241a41188f41084, 0x2132413492890461bf24b447a4000026704be49420feb213037e094591b91f904d348df91dc26ee44ec6e710151fb64cb08ab800024444a9896c12fa1f6646f87a413107b42d9a5f008000267249f483f12f9267046e49ae909a1e6637e08ea934d1fac000089d8000256a41a48f492d823d04b447659046, 0x2372426080a800020d24de08ea92511e9041188df12b51bf24888896383120fc4e386fc0f3324fa4268896123c213046e47eb11e823b800008ea8d7a20d2000092892b5213241187a40fb326724b45d28bcc16aa24be4818107e24fa37e084c109a1f9046e40000df91fac00008ea91e825cc3d2483492b5, 0x41188ea933820a84260850924c20b24ddc9c710d9230046fc6bd11ea202a39848dc908426ba46f8826903021304b9897d10542670d9a479a102f2540426800011e824fa47a87eb0df924a446e484210692130455c7a411d5208c00009961099256a3f6c9500feb1e664be884d127d23d24ddc8f40fd6, 0x237244ac6fc0dce25f43f209260f48000044ec80a9284210646f88ab937825164ce08dc8eb51f6647706fc386921344dc897d000025403f587a4108324a249f4834800025163d248dc917f208c4ce089591d52742ebc5b34be0100003b2c84d12a0225847a47eb113b24fa3d2092890691cc246e4000135d, 0x213048348348df81af644ac950104621324a1097c927d1d9442607ed8fd6241a4ce0000106922ae4a806fc112b208c416493e8f3423d44be47a40d7a241a3f58928800025404e388349339267049f475a904622563ecc6fc11b9241a3f207a48f481fac4a809288df924a441a493e8000209a4ce08231030, 0x25f241187d9920d00003ccc96c10151d6a46fc8ab93101eba4be47ed8fb3249842606fc117f25a241a48959252241a4dc8823109823d04a80952bde125a244ec0000df820d2483484c13390000411895012f920a847a099c11be23fe405484c0df826e449308268fdc26f04e3897c90541d943f588ff9338, 0x6bd933826ee47548ea8fb321304ce082312e624a437e495a8f332106411895a800026723b288df904d24443984817905400003b2895a90461e663d2096891ff256a455c97c9252208c4b44799902f1e9041a491111e825f24b44823000026f03ccc906912b247841a496891e8]),
  (5,35,55,145,[0x208c49f477a8df80000415094591e91d6c4ad400004ab000000002588000090e0000000048d00001324000000008720000000000008bc000000004ed0000000000004990000127c000041b0000000000004210000000028900000a22000000000000000163c0000000000012dc0000433000000000000000, 0x26f04a2c8bd11b920b2494496c0f9e210640c084c1206220646fc99d1227275440bc8888f481eba4a806e790d91de841347651284216c48a06e70f3325cc40549290fdc6ec2e325c7491b922f43ad491e109a25a242608bf91e81f9047fc000117321323f58000120d205e3d208700f5d262e48f49880ef4, 0x1e9040bc7eb125223fe3bd099d109821c04834000104d247a41186e7131720603bd482a128424fa48f075ab66974a2e905da8bcc16dc2da05b08bda972c248f000011b921344ddc8f412d123aa3f2084c000023fe489c7eb102f22223d2090690e023d24a8077a131700004118000109924fa42bc82a0000, 0x210647fc0000000208c3ccc9069098269048f082a13171d6a39848f43b697582d9a5da8b6b96b12426892600001e9246e47e40f4820b240bc9688fd61de8481877a91ff1e9243800001098241a3b2c8230000216c000098b905424783d2475a927d7192d625db493771b9e42688dc800000003f2088192d1, 0x25b0373886c8f33209a416490310b61fb84ce884193aa2060405492891bf25403d20895928b1f9040bc77a11b927623f58000137825a23b288700f4921b242648ff9046247a4ea891e120d2742415084c11e8262e41f9d04bdb16cd24a2c7cf0ef51e903f208dc902f254a3bd07eb12d1000041a475b10e0, 0x21c048f096c0f4925a235e882311e81d6a47fc9919054206040549bb920d72c2e325aa4bcc16dc2d9a5b08bda974a2e90481780001f904a2c84c91e91fac44448dc9378000043807ed92d124784754000104623fe47a08578eb520a80000906800026ee3bd081792e622063d7491412b5237244447651252, 0x1e9249f47eb109824784a2c92610e0000047a08dc8f49208c3ad485b000025a241509bb92061e9047fc82c927d220642608180fd6251648f46e7123c21c046e477a904d23d041186e792d11d6a000082a125123fe4ddc99d0f487712d9a5e88bb696cd2ee247e412ed000000009458fd600004ce000011b9, 0x2132000075a928b208c3d2095a9098237245fc82a0ef400004b446fc0f4927423f5893e91e8247a438086c928b1d6c42608230f3423723d209d8937720a84b4477a107e000045cc942123c1b9c4bb48348e6124a44260926104d1af646e400013b124a242bc7a4117f23aa40c083f0fdb7192d625db48000, 0x24fa4bb482313771de84a2c8df105423d2405400011b97b52db85d88b8b16a92e32498b911100000000870127d1d6a00007a4104625164ddc8578ef420a800008dc909821323ccc8181111250846fc7ee10d9209a4b987a41251216c373c95a8ef42372426080a92d82450ecc47eb131023d047a493e90e0, 0x262e0000895909920a849f4817907e24783f6c9289348209a45fc0001310250842bc8958dcf25da40bc83f12a521c04d2077a1377262e411875b10831dea49f482a000025cc40bc94592a56cd23ad482c90e0262e3bd09bb9046216c49f40000f4920a83b2c9458000249840bc8180d7a262e438075a8f48, 0x48349a411ff216c40bc8f41054241a3bd47a48000208c4ce891e102f241a41508f40dcf21304c5c8f49338208c483491e109820a8405498b91e800004ea8826909824a442d89501227205e416480a92841ebaed44000117f241a41180000eb6262e4c4082a102f247849f47ae920d21b24ddc9bc1046, 0x109821063bd06e712d125a240540000ef420a847547a4000023fe48f4000105423fe3d2077a92a524a442bc99d0d7b000041f9c8091e8254a47fc82a0000]),
  (5,35,77,95,[0x216c444491f116c202a00007d9913b21dc416425b83d90a000000000000007e4000025583f1000000000db00000a520000000052f0000121c21c853a091a000021e041b0a220000000000008d20000000053b000015042c104990000000024f8000000011880ed0589000000000000000000000002d08000, 0x1f9e465891112a020563f588818000216c00008b6101525da3ecc840913b2746d545ae0bb096ba2d705aa8915722fa3e940000f9e1fd64a8c0000fcf232c3f649031321212c440c842100720ae45b080a80001f664204877000027d242f48be8fa523cc4bd086c9069262e3f3c82693cd208c4a1084b1103, 0x444482b9015210244ec87700006c624934870112920d248e899291ba209a4bd07eb9103262e41508038000222245b07d99081227643b800011e426e43fac87013e923724e388cb11dc209a40ac950134b240c42d88039111202a4ce87d992ed227643b9b48bd596c2248e87d280001fd64bdc87012f5, 0x220646e497a111125ea45b080a931725404f349a493a31f9e46587e411ea25b040ac8dc9103200e4770951922222d840547d990ee2508d70486c906900003f3c9129196208c46e48159395216c401c857911120ae45b0903113b21dc0001b1892b5225241a484211e41f9e4bdc7ec939525e8398885b1180, 0x2378415c8b61015210244ec91d000024c44ce884b1103266c48f89a49111249845b07d9932525b043b8730928b25da48f88158fd626904ad480391ea222240548dc92f7272a44ec8771238232c0000826939f249847908819325216c444497a138e202a41647d9913b23783f3c8cb124c256a41347eb1325, 0x21424d88950920622d8405483f1284241a43b899d13c7200e416488893c920ae4a2c7d9923e2276415085b10071ee44834888907e247c3ecc9a4124c24c240389e4920d2106498880a8fba247046f095a924d2792440c00010b6249e401c91c116c202a4e8c89d90ee2142de247eb10962206000082a10b6, 0x10a100004bd4877000022764a8c8ea9180254644ec8771317236440547dd134b2542420487a9310202a39847d99321279a46c89a5916c202a4f348ff8fb3]),
  (5,55,115,125,[0x1f7447c48bf8ecb2670415094592a500004dc800003d9000000002a98000090e0000000041b00001084000000007e200000000457000014bc00000000000000000000000874000021c80000000000025b800000001264000042d00000000000000008c600002558000000012c400004e1000000000000000, 0x237248f092893d42054000082c902f23b841a477a12a01d944b607311007210642609031323208c37e08888dce26903ecc99c1324269a48348578e612256e3a5cc4b5516ad2eae5dd491b9217a4ce491e107e256a3d7475a80001f3c475400010a11de8426884192d121304a987e4000023fe489c93e8df8, 0x20fc46e477a0ef51f3c41a495a80000000426882c91d51bf04a809138fc825a24ce0888917f1f7441688ff8000213041509a411f12478000091e1377237241f87ae9099256a49847cf123d1de84754765109a1bf2401c00012d11f9042609030df823fe46a47dd117f267047c47eb1054254a3d7894590bd, 0x2372000091e8df821344ad49138fcf26703f206bd91d522fe42647dd134d25a24a9491f123c20a847fc00010301ebc41f89730ef4000046e47cf1099279648f495a909a1bf0477091391d51e663f2099c117f25a2373c7dd12281f664a948ff9054247844ac84c11f17752d5e5e60bde16cd2f1047ae8e61, 0x1eba37e0731120d20d2426099c13722372401c6e70e6127a84c90823134d222248f08ee0fb322564a8000012d820b242bc9288ef4240c46008df128b1f3c3bd46fc11b925e842689139338256a37387e4117f208c4a988ea8fba254a4b6091e12d11e9041506fc800023fe44edabc928b205437e49140f9e, 0x254c3ee873092b500003bd082a125123aa3d7495000001f3c47a899c1227251642680001099213046e47e4123c27a84a9495a8d7a1f74460091e91d523d0415077a10af1eba4b446fc91a91f3c4a2c99c10982134401c8dc8f5e22fe3f207ed92b5247849849528fba23aa42647eb000020a84ddc9688ef4, 0x213042849a4123c1cc447a87e78eb624a435e897311111de846e49bb92f424a23f5879a109824c2398489d8fdb24503ccc8f8909a22fe48f094592e61f904a9400011b922563ee884c0fb31de84ad482a0f5d23b842648ea93cb7bc2d5e5dd491f120d2489c000109a251645fc82d123c1f9046e484c1111, 0x26704d3482c900726903bd089590462222483484192511f664c8c9b90df8237240bc85793d42670eea484d127d00004a948f88fc81de8420c99c928b1f744a989b90f5d23723ad482a0df800004ad4765917f1e9042688f88000254a3f20823128b1de837e47dd134e2372460097a0f5d20a84ad46fc113b, 0x267035ec6fc91f120a842649068000251648f484c13cb1f9047fc6fc0f5d1f743ecc8f89338000041506e7928b24504b9891e8ef41af447fc7e4123d1ebc47c48f50fba1eba37e0945902f20a8000085793382372f8048ff9007254a3bd07e411f100004ddc0000fba25163d747eb0df820a846a48dc923d, 0x244e4b60888902f1cc23ecc9030eca1cc448f085793482130ec45aa8b98926703ad49688fba000000008ff927d20a8426091e11f100004b448230f5d26703ee88ff9098237c4a9882a11f11dea44ec91e0fdb24a248f88889098267049f49a40fd6237c41648f5105a22763d247e4123e1bf042608ff8fba, 0x254a35ec6fc105a256a4ad485790981bf04150930800022fe4754913908320a84754953117f1e9249487eb12a01de83ccc89d8f5e247a475482a12271de84b4491f11d51f6648f4000105425a2489c7998ef41f744a8091e000025a241509530e61244e47fc00010991f744b4491e133920a842bc8ff9180]),
  (5,65,77,95,[0x232c4f34881933a200e48f88f5107f264a493000003d908a2000023101da0a521684255852f0000121c2300000091a000020d83f10000000021c853a0a2400002b700000a2200000000000000000000000000000000000000469000014ec00001da0a82000024c8589096e127c00000000b0410cc0000000, 0x44ec976b55122bc44a47d290e0209a4bd08cb000022064c847ec938e22d8401c84b0fb3262e41fc000111122764055b088feb000041a49500fa5234e4380816904d27924c5c82310b6232c000088193cd22d842587d9907f21dc44448dc90bd25e845788948fa51f9e438098b90d9209a4c4094210b6, 0x23cc43b800011111cc444ec80a8fcf205a41348cb11032498401c84b0fb323cc4bd082a107f21dc416488893b6227645f47d28fcf21c04dc88cb11b9244445b08038fd625404a8c7d9939520fe43b88ee11112276405489491a71f9e413485b119622063f648b612a3200e3f589ca8fb320ae47708771206, 0x22764e7c80a917d216c420c88190071f664c94877000022224e7c9261373227640548be933a232c48f88b613251f6641fc877124c2364444492691b92276405497a104d216c46587ec900726904dc892610ee20fc46e48d91111244444ec80a92a06aa24380826905a00003f648b610961f66415c82a1222, 0x269c4dd499b120d23784a2c91d1284200e4f3483f923e222244ec80a9325256a45cc9a68fba21ea483491c11ab24744ad48be93e9220645b080393a321dc47a8000113b202a4fa49a412f725da3f648b60fb323d443b8888800022764bdc80a934926e4d6848cb11031fb2425882b907f000044440001349, 0x113b22fa4e54000113b20fe0000888901523b843b898b913b279a481882b9284222244ec80a90071f66415c000105a227645f48b610961f6643b8888923e202a45f48070fba])
]

private def c3Chunk_8 : List (Nat × Nat × Nat × Nat × List Nat) := [
  (5,65,77,175,[0x27463f3c99011ff225642849f1123e1fb04c4000003d908a2160029b05140a7615f82ac80000a26118000003f20afe106c1f8800007ea10e42c903f30b4407682a684990000127c000052f09ce12e80000000000010f400004690ad8000029c05020a2415b824384ff0ada123428b0537000010cc2d18000, 0x3ecc8d39007225240549279046237848e87eb920d215e4c409ca93e22378411885791a7202a46ac91d10d9208c44a4926101523d445f48038fb323cc4f5086c90461f4a48949ea128b2352401c7d991dc215e49f48f311ab256a45f498f90071f66411880a8feb]),
  (5,77,95,119,[0x1fb048e0877111124cc415889d9322269041fc23103d908c0121c000000007e8000020d80000000000029c00000b2200000000000000000001f885a10874000000004390000000000000000a22000000004b70000000025c80000000000000000000000000028984690b04000000000000956000029d0000, 0x240c4c5c87711111fac48f882b113b202a42548f2128b20b441a495a922225e8488c7d290a1232c4a807e790e021b240b48269007212c42d87d991a5250843b893e911125da47a889d901520a84c9492691b91fb646e897a108025ea42509900fa5232c469c7e78fc823b84f348269007262e42d87d9923e, 0x209a41189ca90b61f6646948ee13cd21dc4c5c82b13102276405491f107f20d246f09459080256a46e89ae909a1f9e4f209119173201c401c9508fba2356479896c10f5278e47fc9881245266a493c93e923822f446f0834915e24c642507d290a1232c3e788d38fcf21c04e549c7104d200e477085b0fb3, 0x21283e948508fcf21c03f208dc90d9205a413480392f425ea3ecc95013951fb043b888891dc2276405482a131720fe483484013722378469c7e792b521c03f207ec9222209a401c99010b61f6646948be0fd821dc4444903113b23fe405484a928426924dc8926128b232c469c8dd0fcf2764438097a102d, 0x249a3ee88d591ba22f843d491192f526404d80950938e23cc45e89ee1196269048349b9124c251641349269007237242d87d993c825e83f608771111272a415889d91dc279a47549910fa5232c3e788700fd921b240b4931904d200e425885b10af234a45f095010ee2222398882b1015212a4f1c9031157, 0x215e46949b9124c21dc3f588dc90562276405497a107f1f3c3f3c8700fc8209a401c8231372237842d87d991a5237246e8877111125e8415889d9015272a42848d38fcf27ba40b482691bc200e411884b10b61f6646949d9122221dc444473092a02276405483f8fa5264442687e79173201c41349459007, 0x26e4493099a9007212c48e08d2917c27b83f6099110ee2222000082b11bc202a425483f90d9209a401c8230fb3234a4c8899293dd269043b88889372251644ec80a91b920fe3f20976904d25cc42d87d990af269048348be0fd821dc444492690562276405484a9222247047a881691e4264a42d89068fb3, 0x250848f893e913b247040548f5107f216c47fc988124524fa48e09f1123920ac4b988f213dc26444ecc7d991a5266a43b88888fd623d44b9882b113b202a4c949069046216c3ecc85792ed21dc4b988888fd60000415889d9015269241fc9881284216c49f48f50fd823c843b89ee1111264a4d2089d9054, 0x26c044ec80a90541fac415889d91e620fe444492711e622764f1c8bd138e2108477096c1206262e47fc87711e625b041589d991ff275445e89271111279a475480a9095262041fc99a91e621dc44447eb113b202a4150942124f247c4b607ec10ee2766415889d924f202a415084a92ed215e481898b91ff, 0x105420fe4054990117a]),
  (5,77,95,175,[0x22e645b09d50fc8200e3ee88bd11ea224c41342ac83d908c000001fb051307e814d820d857f0afc000000005830b2400002c480000a9a0fc40ed05530b4800002948439000014e02c8849f000015b8270850409ce15b4255856c000012c429b80000a24000028884690b20000021f05140000000027f8000, 0x25f24dc889311e4249e48f891c8fb322fa4d749ca90691f90420089d935d279046e48af11e4235645f093e91bc25cc4f3482310b623763e949068fd92222401c91193aa266a4f888b6107e00003f3c7e4102d213443648269015215e4d748b61083234a41a4992928b22f644989ba92a021ea4cb07f591e5, 0x202a48908939046249c4498826937420ae45ec86c91d5202a45789500fba]),
  (5,77,119,125,[0x21dc4a10816927d216c4c947ec12f6249844ec24383d90ade106c00000000adc00002c100000b12000021e00000a0214e80000000000000001f880000000000000004b7000016842890000087200002888000000011882300000000000000000000000012ac21d800000000000000000008d200002a08000, 0x22523f3c826916c262043b891f102d216c40548579284274647a882a120d26e43fac9b990691fb245789af0fa522ae4380911100720ae4e547e7912a27d23ecc87711a7240c42d88ff901523d44c947eb113b251646e497a11ba1fd641a484b12b522bc49387d290e02206401c8ee1317209a41188b60fb3, 0x22bc4c847d290e0220646c880391ba20ae44a4826912a22d83ecc8d3923a216c4054840933a247c4cd082a913b1fd64c849069096251649948851261201c440c990135e249c42688b98fba24744d048ea931027d24cd08bd0fd8247247fc93e907e1fd641a493291b925e83e948ab90e01f3c416088192a0, 0x22e63ee88dd12f526404d789270fd824464a84951123a271c4c7c870124c21b2440c8039129241a3f3c945904d23723ecc87711a7205a40549118fd81fae4e548ee113b23aa493c8af0fa522ae438082c100724ca46e485092f41f9e44a88b60fb321dc40b4951101523b84c5c7eb933a1fac48f89731096, 0x24c63ecc8771372216c40548408fd71fac000089d8f9e2206401c97b12ed249841347e4112a208c45b07d991b925e842d880a8fd8249c4888950113b22ae416088191b2200e415c7e79321209a3f20895116c21dc469c81690b621024cdc95010551cc244ec7d2910a201c440c973124d26423f3c84d104d, 0x4ea893e909a209a45cc7dd12f621dc493c8d392e6249a4c848bd128b24ca46e88ff93a31f9e4e74826912a1f66493c87712e6234e40b480a908126e446e40001320236447a899291e41f9e41348b612e61f66493487711a7216c40548dc92f420aa415089d90d9200e415c85091291f9e44a8823116c, 0x202a4a108ff8fd724fa4e8c8f5131021dc469c96c102d216c420493e93a327ba47a8992913b208c3ecc8771239240c4a1080a90af23d44e749928fd725da44ec7e4116c1f664d2c87711a7216c4e7480a90af21023f609260000227648e4826912a208c45b07d991a7263e40b497b10b6202a3f607eb9055, 0x244444ec911924e25404ed882a113b215e3f609ca923a23b84c5c80a917a24743f5c9c711d527d24a849ca91dc271c4c5c82a913b266842d891d117a26824754988133422764b609511015262e47547ec133a0000415089d9239247442d880a90af267448f882a8fd6240c415089d91d5267448f899a10b6, 0x7eb113b20aa493899b92b5]),
  (5,77,119,175,[0x24743f2084012a0244a44ec8f8904626ea3f580ed03d90b1e106c1fb04ff000014d829c0000000012dc2a68000000015fc25c857e0adc0fc40000000000014a400005700b000000000049f087215b000000000b22168823005140000000027385a10a2400002888000000000002ac800008d213242c80000, 0x244841189a591dc250849f47cf135e264a46e4888938e26824ce889d904d224e411887a919624fa45f07d293d420fc46e8973117a26744cd09f1123a202a413495a919d279246ac90693d41f4a46e49ca900725163f2097a0fb322764ad49229015240c43b89d8910323724bb49e3926126823e7897a1096, 0x24fa3f58992909626ea47987dd13722508415c9069046237243b88f511111f9e4b608bd124d24fa40549e693c725cc46f08d39096222249987e4127d234c4268826904621ea4d048cb100726e44b607e7924c26583ecc8dc909a24c241187eb128b27d23e947cf107e2798401c8888fcf1f66469882b90a1, 0x46748cb1338244846009f10fd6233a4770826904623aa3738877101523aa41187eb923e232c48f889d90a1240c405487a91ea21004f249a413a123fe41188f312d1279242009a491f1227641349e40fd624fa45e88ff8fb3000047a884d1015]),
  (5,77,125,175,[0x20d244449ba1348262e47a89ba912625084d2820d83d90000000029c05130a7213fc00005040a9a000000005530b2615b8000057f0afc0fc40000580000014a42c48000000015b4255849f000015bc25885940a2816440b705a20000138429b800009ce000028885a40ab2000021f05150ae012e82348000, 0x21343f608ce93e920fc00009a510e024a441346e79128244846a483f126423504ce89e590a1209a4118000109522d841a4976928b266a44ec89310f51fb645f49068fa51f3c41f89118fb32754425085090f5233a47c5b7091e51fd64ce891111d500003f3c7dd0fb300004498826935d22ae4e3894592f4, 0x3f609d190f5233a3f5873091ff224c47907e40000237642846e78f5d1f664dc89ae920d205e42607e4135d273c46e491e0fd623763f3c7e40fb3]),
  (5,77,125,185,[0x25404380000113b23d444a0826919621dc420c20d83d90a0000000000000000012dc29d0000000012e4231054d0a8200002a9800000000fc42c100000ae000002c180000956000025880000000000021c8000000007682708000090e139c00000000000000028905a1000014440000000000000002348000, 0x444483492f523b83f3c8700fb32690420080a91271fb0465892638d96c62da25ab0b5a16dc2455c816110320ac4e548be10bd249c00008b61007000044449901069000046988700fb32276420080a904d1fb043b8000131f216c40b088192ed1fd645f099a10bd1f4a425480393a320fc44448348fcf, 0x210040549d1904d1fb046589af0feb22f842f4992916c212a46e880391111cc23f3c9110fc821c03ecc89d93a3202a44a082692a0000049f49e693251fd646e49ca8fa5271c45b0803911120d24bd09120fcf23b83ecc91f113b202a449c903119621dcdb84857910320ac46e47f590bd00004b987d29095, 0x23ca4bb48940fd8232c43b9b7091e422d8425480393b720d2000093e8fcf21c0000089d92ed271c405499d104d2444465873091bb1f4a45b084a9007222241a4000132523723ecc976913b25cc4ce880a9222209a4bd087713a320a845f085e8e621f4a425480392f61fb841a47e791a621c04cd47d98000, 0x254241a40000fcf23d43ecc7ed937322764054894104d264a41188cb10ee20fc444483491ea1f9e43807d990d91ee44a109e69325209a4c7c8dc919625da47fc98b911120d24dc892610e025b03ecc89d9015224e46e497b104d272a43b899d0f9e212a401c842111100003f3c9a511a61f6644ec8401015, 0x1f66420c89d92a0240c44a08ff904d232c00007e410e01f664a8089d9015262e42848f5137221dc49988d30fba24724d2495091262790449c988109a273c4b609af12b5269043807d99206262e40549881127209a46588771284269448e47e791a621c03ecc89d908023c840549260fd8232c43b87eb13cd, 0x3f5800012e621dc3f6c823119621dc488899a904d1fb0465887710a1225041347ec11960000449c9119224213443d49ce937424464bd0894104d274643b800012b525ea477080a9127247c4d208cb134921dc4364000113b21004054894104d25443f60877139d]),
  (5,77,125,203,[0x1f6643808f51015262e49309a50fd8279a413420d83d9000012dc00004b800000000000000008c4144c00004ed0000000029d80000a820fc400004ab0adc0000000053a0000000021d00000000162421c8000090e07682468000000015ac0000000000000002d100000000118800005a1000014442348000, 0x26743e9499a10bd2222401c83f907e1f9e41a489d92f5247c44a082b919625404dc88268fd622bc4a108dc8feb267445b089510541f4a42f488893a3251647707e7906926923ecc8701015254046588f51317237641348af11b9267442d87ec8feb25da4f708b612221f4a401c8ea9348247c40b891c9069, 0x22f63f3c7e4113b1f6641609ba12f4247c42507ec0fd7209a4f1c8de920d24fa4e388071111263e45e893112e620d23ee8912112621c047548ce923927644ad49ba90f51fb24a108b611b91f4a42f47cf1111200e3f68911122320d244ec7d991d521c040548cb1094240c4a808af1046216c3fac8dc916c, 0x20fe46f49420fcf20d241609311128202a415c9ee90941fae457892610bd2222401c7ed1284241a4e548dc8fcf1f6649388701128202a488c8cb11dc209a45788b60fa5217a4444803939524fa46e4992933a22764f7082c10e02250489082b92f4247c41348af0feb22d84a107d290bd22224fa48038fda, 0x2694493493191bd265849f49c7109a254047a87e7906922763ecc9a5105821c044a08cb127d23724c948269046200e4c5c83f924c1f9e41a47e4113b1f66416080a93e9232c42507ec124e209a42f48038fda279a41fc817107e1f9e41a489d90e021b2405482b919625cc48888268fa52222401c7ed117b, 0x202a48188cb11ff26e447a87eb8fba224c4ad49ba91ff233a4d749b991e4237642688348fb3240c43809b9101526e6415c8cb1094209a41187e7913b1f664dc8870112821b2405482b91961fae3f588af102e20d244ec7d9905821c046ec894101520ae3f608de904d22bc4dd495093731f7446ec89313d4, 0x4bb48af0fd8209a457891113a3209a45788cb0fd823b841348af122325164dd08ea909a21ea4e8c8ee12f4269041348af1046202a46589a4123e1fae41347eb115e23b84d208cb10941fb03f5c9d9104d22bc3ecc8701128]),
  (5,77,175,203,[0x1f4a44448ea934825cc46748348fba23d44dc800003d90b22168821d800008bc154c280046209fe164c29b05700a2814ec000054107e2164000000000b1e11442b6000009da00002310433099200000000000090e0000246857f0afc141022f85590874000025b84e1097812e028a85940adc14440000000, 0x20fc41347dd13cd23764c9483492a026584ad4823119d23d43f208ff917c209a4f507d9907e1f9040b0942104d254041a487a907e24fa46e499d104d23e2465892710ee1f9e4d04816117c208c3e948ff8fb32674479487a907e1f904e3891c90bd26ea4e5491c90d9202a46589769222262e43b88dc8fd6, 0x47707e41348])
]

private def allC2Chunks : List (List (Nat × Nat × Nat × List Nat)) := [c2Chunk_0, c2Chunk_1, c2Chunk_2, c2Chunk_3, c2Chunk_4, c2Chunk_5, c2Chunk_6, c2Chunk_7, c2Chunk_8]
private def allC3Chunks : List (List (Nat × Nat × Nat × Nat × List Nat)) := [c3Chunk_0, c3Chunk_1, c3Chunk_2, c3Chunk_3, c3Chunk_4, c3Chunk_5, c3Chunk_6, c3Chunk_7, c3Chunk_8]

private theorem c2Chunk_0_ok : checkC2List c2Chunk_0 = true := by decide +kernel
private theorem c2Chunk_1_ok : checkC2List c2Chunk_1 = true := by decide +kernel
private theorem c2Chunk_2_ok : checkC2List c2Chunk_2 = true := by decide +kernel
private theorem c2Chunk_3_ok : checkC2List c2Chunk_3 = true := by decide +kernel
private theorem c2Chunk_4_ok : checkC2List c2Chunk_4 = true := by decide +kernel
private theorem c2Chunk_5_ok : checkC2List c2Chunk_5 = true := by decide +kernel
private theorem c2Chunk_6_ok : checkC2List c2Chunk_6 = true := by decide +kernel
private theorem c2Chunk_7_ok : checkC2List c2Chunk_7 = true := by decide +kernel
private theorem c2Chunk_8_ok : checkC2List c2Chunk_8 = true := by decide +kernel
private theorem c3Chunk_0_ok : checkC3List c3Chunk_0 = true := by decide +kernel
private theorem c3Chunk_1_ok : checkC3List c3Chunk_1 = true := by decide +kernel
private theorem c3Chunk_2_ok : checkC3List c3Chunk_2 = true := by decide +kernel
private theorem c3Chunk_3_ok : checkC3List c3Chunk_3 = true := by decide +kernel
private theorem c3Chunk_4_ok : checkC3List c3Chunk_4 = true := by decide +kernel
private theorem c3Chunk_5_ok : checkC3List c3Chunk_5 = true := by decide +kernel
private theorem c3Chunk_6_ok : checkC3List c3Chunk_6 = true := by decide +kernel
private theorem c3Chunk_7_ok : checkC3List c3Chunk_7 = true := by decide +kernel
private theorem c3Chunk_8_ok : checkC3List c3Chunk_8 = true := by decide +kernel

private lemma allC2Chunks_ok : ∀ c ∈ allC2Chunks, checkC2List c = true := by
  intro c hc; dsimp only [allC2Chunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c2Chunk_0_ok
  · exact c2Chunk_1_ok
  · exact c2Chunk_2_ok
  · exact c2Chunk_3_ok
  · exact c2Chunk_4_ok
  · exact c2Chunk_5_ok
  · exact c2Chunk_6_ok
  · exact c2Chunk_7_ok
  · exact c2Chunk_8_ok

private lemma allC3Chunks_ok : ∀ c ∈ allC3Chunks, checkC3List c = true := by
  intro c hc; dsimp only [allC3Chunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c3Chunk_0_ok
  · exact c3Chunk_1_ok
  · exact c3Chunk_2_ok
  · exact c3Chunk_3_ok
  · exact c3Chunk_4_ok
  · exact c3Chunk_5_ok
  · exact c3Chunk_6_ok
  · exact c3Chunk_7_ok
  · exact c3Chunk_8_ok

private def c2Keys : List (Nat × Nat × Nat) :=
  allC2Chunks.flatMap (fun c => c.map (fun r => (r.1, r.2.1, r.2.2.1)))

private def c3Keys : List (Nat × Nat × Nat × Nat) :=
  allC3Chunks.flatMap (fun c => c.map (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1)))

private def pop16 (st : WSt) : Nat × WSt :=
  match st with
  | (cur, rem, ws) =>
    if rem == 0 then
      match ws with
      | [] => (0, (0, 0, []))
      | w0 :: rest => (w0 % 65536, (w0 / 65536, 63, rest))
    else (cur % 65536, (cur / 65536, rem - 1, ws))

private def checkOut3One (d y z code : Nat) : Bool :=
  if code % 2 == 1 then
    checkColl210 [0, d, y, z] (code / 2 - 1)
  else
    match units210[code / 2]? with
    | none => false
    | some u =>
      let img := sort3 ((u * d) % 210) ((u * y) % 210) ((u * z) % 210)
      (Nat.gcd u 210 == 1) && c2Keys.contains img

private def checkOut3Inner (d y : Nat) : List Nat → WSt → Option WSt
  | [], st => some st
  | z :: zs, st =>
    let p := pop16 st
    let ok := if y != d && z != d then checkOut3One d y z p.1 else true
    if ok then checkOut3Inner d y zs p.2 else none

private def checkOut3Outer (d : Nat) : List Nat → WSt → Option WSt
  | [], st => some st
  | y :: ys, st =>
    match checkOut3Inner d y ys st with
    | none => none
    | some st' => checkOut3Outer d ys st'

private def out3Rows : List (Nat × List Nat) := [
  (5, [0xc70000001400a3001a00c30000000600000000004c000600400000000000380000002c000000000014000000a300c3004400000000001c00000000000000000000000000380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x38003a00a3003e00040000002a00c500c3003e00c7000400040000002a0016000000a30042000a000a003000c30000004c0000000a0000000e003800160056000a00a300140058001400c3002e0014001400140014001400140014001400140004001400a3004c00c500c3003800080000004c00c900140000000000380016, 0x140014002e0034004c001400a3005000020002003c00020002004c0002001800a3004c00c70000003800c9000c004c00c5001400c300a30038001e0038003800540038004c003800c30038003800a3002800160016001600160016004c00c3004e00160016003800a30000004400000038001c002000c30000000000020000, 0xa300a3003200a3004c001e00a3004c001e003800a3000800c90008005400a3000c001e000c005a000800a3004c0032004c004c0008004c00a3004c0000000000380008000c004c00a300140058]),
  (7, [0x5200560000002c00a300c3002c0006001c0020001a003600400002000e0006003a002c0052002c002c002c0000000000000000000000000000000000000000000000000000000000000000000000000000000000c300a3004400000000001c000000000000000000000000003800000000000000000000000000000000, 0x10003a005200a3005200520052005200c3003e003600520052000e002a00520052005600a300440056003000c3002000420036000a0056000e0030003a00560052001200a3004400c500c3001c002000c9003600000002000e00c7003a000000520056001200a3004400c30000001c00200000003600000002000e0010003a, 0xa0006001c003400000036001200a300440002003c001c0002000200360018000e00a3000e000e000e001c000e000e000e000e00c3004a00a3001e00c700100054005a00c5001000c3003c0046001200a30044003a0016001c003a002800c3004e0002000e0016001200a3004400020006001c002000c3003600020002000e, 0x43004400a3001200a30044004a00a300440006001c00a30044001c001c001200a300440020005a001c001200a3003200c900080008000c003600a3003600360036001c00360024002600a30044]),
  (35, [0x6001a00c300a300060008000c001a000600400002000e00060016002c0004000600400000001200c3004400a30000001c00200000003600000002000e0010003a00000052005600000000002c00c3004c00c700a3003800080000004c00c900140000000000380016000000c500000014000000000000, 0x10003a0004003e000400a3002a00c900c3003e00100004000400c7002a00040052000a0042001e00a3003000c3000c00420010000a000a000e0030000a0056000a00260004005800a300c3002e0034000400480004001800220004004e00040004000a00000000000000000000000000000000000000000000000000000000, 0xa300c5002e00340008004800120050001e00a3003c00020002005000100018000e005c00c500a3004600c7000c005c000e002200c3004a0010001e00a300100054005a0008001000c3003c004600120028001e00a3001600080016002800c3004e0002000e0016001200c5004400a300c9001c002000c3003600c70002000e, 0x5e00120032004300430043004a00c9001e00a300080008001e00a30054000c000c001e00a3005a0008005e0008003200a300080008000c0010002400c900a3001000c500100024002600c70058])
]

private def checkOut3 : Bool :=
  out3Rows.all (fun r => (checkOut3Outer r.1 outList (0, 0, r.2)).isSome)

private theorem out3_ok : checkOut3 = true := by decide +kernel

private def checkOut4One (k1 k2 k3 x code : Nat) : Bool :=
  if code % 2 == 1 then
    checkColl210 [0, k1, k2, k3, x] (code / 2 - 1)
  else
    match units210[code / 2]? with
    | none => false
    | some u =>
      let img := sort4 ((u * k1) % 210) ((u * k2) % 210) ((u * k3) % 210) ((u * x) % 210)
      (Nat.gcd u 210 == 1) && c3Keys.contains img

private def checkOut4Loop (k1 k2 k3 : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, w =>
    let code := w % 65536
    let ok := if x != k1 && x != k2 && x != k3 then checkOut4One k1 k2 k3 x code else true
    ok && checkOut4Loop k1 k2 k3 xs (w / 65536)

private def out4Rows : List (Nat × Nat × Nat × Nat) := [
  (5,7,25,0x233025b02d30000000000000000000000000000000000000038000000000000000000000000000000000000),
  (5,7,35,0x233025b02d502d30000001c0000000002630000000000000038000000000261000000000000000000000000),
  (5,7,49,0x233025b004402d702d3001c000002db000000000000000002d9000000000000000000000000000000000000),
  (5,7,55,0x233025b00000000000002d300000000000000000000000e0038000000000000000000000000000000000000),
  (5,7,65,0x233025b00520000031302d502d303230261000000520000002a005202a10000000000000263000000000000),
  (5,7,77,0x233025b004400000000001c02fb02d300000000000200000038003a000002c9000000000000000000000000),
  (5,7,85,0x233025b00440000001600000000031102d3004e0000000000380000003a0052000000000000000000000000),
  (5,7,95,0x233025b0261000000000263000e000002d5000002d300000038000000000000000e00000000000000000000),
  (5,7,115,0x233025b00000000003c001c0000000000360018000002d30038000000020052000000000000000000000000),
  (5,7,119,0x233025b004400000000001c00000000000000000018000002d3004e00000000000000000000000000000000),
  (5,7,125,0x233025b000000000000001c0036000000000000003602d5003802d300000263000000000261000000000000),
  (5,7,133,0x233025b003202db004c000802a10000000000000000000002d7031102d30323000002d90000000000000000),
  (5,7,145,0x233025b00440000005a001c000002c9003600000000000e0038000002fb02d3000000000000000000000000),
  (5,7,161,0x233025b004400000000001c005a004c00000000003c00000038001600000313000002d30000000000000000),
  (5,7,175,0x233025b004400000000001c000002d9000000000000000002db000000000000000002d702d3000000000000),
  (5,25,35,0x233001a025b02d3000603190323004c026300400000000000380000002c02a102ab00140000000000000000),
  (5,25,55,0x233001a025b0305000602d30311004c0323004000000000003802a1002c00000000001402bf000000000000),
  (5,25,65,0x233001a025b02fb000602d502d3004c03190040032302a1003802ab002c00000000001402c9000000000000),
  (5,25,85,0x2330028025b02d7001602fb0305004c02d3004e02a1032300380000003a02bf02c900140000000000000000),
  (5,25,95,0x233001a025b00000006026302fb004c02a1004002ab000000380323002c02c9000000140000000000000000),
  (5,25,115,0x2330050025b02db003c000202a1004c02fb0018000002bf003802c900020323000000140000000000000000),
  (5,25,145,0x233001a025b02a1000600080000004c02bf004002c902fb00380305002c02d3031100140323000000000000),
  (5,25,155,0x233001a02a102ab000600000008004c02c9004000020261003802fb002c02d502d300140319000000000000),
  (5,25,175,0x2a1001a025b0000000602bf02c9004c0006004002d90000003802d7002c02fb0305001402d3000000000000),
  (5,35,55,0x23300420305025b003002d30000004c0319000a032302a1003802ab0056025f00000014000002bf00000000),
  (5,35,77,0x23302d7025d025b02db001c002002d300fb02d9000200000038003a0000025f005600140000002c00000000),
  (5,35,95,0x233004c025d025b003802fb0305004c02ab001402d3000000380319000002bf02c900140000000000000000),
  (5,35,115,0x2330050025d025b003c02a102ab004c03050018000002d3003802bf00020319032300140000000000000000),
  (5,35,145,0x233000c02a102ab005a00080000004c00fb003402bf030500380016002002d3000000140000032300000000),
  (5,55,115,0x2330050000a02a1003c025b0305004c00000018000002d3003802db000202bf000000140323000000000000),
  (5,55,125,0x233004202a102ab0030025b02fb004c0000000a000002d5003802d3005602c9000000140319032300000000),
  (5,55,145,0x2a10042001e02d70030025b0000004c02fb000a030502bf003802c9005602d3000000140000031100000000),
  (5,65,77,0x23302fb005200000315025d025b02d3025f031700020000002a003a000000000056031700fb002c02c90000),
  (5,65,95,0x233004c02fb0305003802ab025b004c02d5001402d3000000380016000000000319001402bf02c900000000),
  (5,65,175,0x233003e03190000002a025d025b003e025f000402bf0305002a001600000000000a000402a102ab00000000),
  (5,77,95,0x233031502610000003802630020025b02d5000002d300000038003a00000000005600140000002c00000000),
  (5,77,119,0x23302db0044000002d9001c0020025b000000000002000002d3003a000003150056001402d7002c00000000),
  (5,77,125,0x2330000000000000038001c0020025b00000000000202d5003802d300000263005600140261002c00000000),
  (5,77,175,0x2330000004400000038001c0020025b00000000000200000038003a000000000056001402d3002c00000000),
  (5,77,203,0x23300000032000002d703110319025b000002d90002031700380028000002ab0042001402db031702d30000),
  (5,95,175,0x233004c025f0000003803190323004c03050014025b0000003802bf000002a102ab001402d3000000000000),
  (5,125,175,0x233004c0315000000380305000c004c00000014032302a1003802ab000000fb02bf001402d3000600000000),
  (5,125,185,0x233002400000317001002fb0305002400000014031902ab0010025b000002bf02c9001402d502d300000000),
  (7,35,49,0x1202330044025b02d3001c00200319003603230002000e02a1003a02ab0052005600000000002c00000000),
  (7,35,77,0x1202330044025b0305001c002002d3003602a10002000e0323003a00000052005602bf0000002c00000000),
  (7,35,119,0x2602330044025b02a1001c003402fb003600000018000e02bf004e02c90052000a03230000004000000000),
  (7,35,133,0x120233003202a102ab0008000c0000002402fb0002000e02c9002802d3003e004203190000001a00000000),
  (7,35,161,0x4a02a10044025b0000001c005a02bf003602c9003c000e02fb001603050052003002d30000000600000000),
  (7,49,77,0x12023300440305025b001c002002a1003602ab0002000e0319003a000000520056000002bf002c00000000),
  (7,49,119,0x260233004402a102ab001c00340305003600000018000e02d3004e02bf0052000a00000323004000000000),
  (7,119,133,0x260233004403190323001c00340000003600000018000e025b004e02d30052000a02a102ab004000000000)
]

private def checkOut4 : Bool :=
  out4Rows.all (fun r => checkOut4Loop r.1 r.2.1 r.2.2.1 outList r.2.2.2)

private theorem out4_ok : checkOut4 = true := by decide +kernel

private theorem c2Keys_eq_out4 : c2Keys = out4Rows.map (fun r => (r.1, r.2.1, r.2.2.1)) := by decide +kernel

-- Soundness lemmas for collectLeaves, shifts, out3, out4, and unit scaling

private lemma unit_scale_mul6 (z : V210) (hz0 : z ≠ 0) (hz6 : z.val % 6 = 0) :
    ∃ (u : V210ˣ) (d : ℕ), d ∈ ({1, 5, 7} : Finset ℕ) ∧ (u : V210) * z = ((6 * d : ℕ) : V210) := by
  obtain ⟨g, hg_dvd, _, ⟨v, rfl⟩, hz_eq⟩ := ZMod.eq_unit_mul_divisor z
  have hgv : z.val.gcd 210 = g := by
    have hmul : ((v : V210) * (g : V210)).val.gcd 210 = ((g : V210)).val.gcd 210 := by
      rw [ZMod.val_mul]
      have hmod : ((v : V210).val * (g : V210).val) % 210 ≡ (v : V210).val * (g : V210).val [MOD 210] := by simp [Nat.ModEq]
      rw [Nat.ModEq.gcd_eq hmod]
      exact Nat.Coprime.gcd_mul_left_cancel _ (ZMod.val_coe_unit_coprime v)
    rw [hz_eq, hmul, ZMod.val_natCast]
    have hmod : g % 210 ≡ g [MOD 210] := by simp [Nat.ModEq]
    rw [Nat.ModEq.gcd_eq hmod, Nat.gcd_eq_left hg_dvd]
  have h6dvd : 6 ∣ g := by rw [← hgv]; exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hz6) (by decide : 6 ∣ 210)
  have hglt : g < 210 := by
    have hle := Nat.le_of_dvd (by decide) hg_dvd
    by_contra hge; have hgeq : g = 210 := by omega
    apply hz0; rw [hz_eq, hgeq, show ((210 : ℕ) : V210) = 0 by decide, mul_zero]
  rcases h6dvd with ⟨d, rfl⟩
  have hd_dvd : d ∣ 35 := by rcases hg_dvd with ⟨k, hk⟩; exact ⟨k, by linarith⟩
  have hd_lt : d < 35 := by omega
  have hd_mem : d ∈ ({1, 5, 7} : Finset ℕ) := by
    have hdiv : d ∈ Nat.divisors 35 := Nat.mem_divisors.mpr ⟨hd_dvd, by decide⟩
    have heq : Nat.divisors 35 = ({1, 5, 7, 35} : Finset ℕ) := by decide
    rw [heq] at hdiv; simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv ⊢; omega
  exact ⟨v⁻¹, d, hd_mem, by rw [hz_eq, ← mul_assoc]; simp⟩

private lemma unit_scale_odd_out (x : V210) (hodd : x.val % 2 = 1) (hm3 : x.val % 3 ≠ 0) (hgcd : x.val.gcd 105 ≠ 1) :
    ∃ (u : V210ˣ) (d : ℕ), d ∈ ({5, 7, 35} : Finset ℕ) ∧ (u : V210) * x = (d : V210) := by
  obtain ⟨g, hg_dvd, _, ⟨v, rfl⟩, hx_eq⟩ := ZMod.eq_unit_mul_divisor x
  have hgv : x.val.gcd 210 = g := by
    have hmul : ((v : V210) * (g : V210)).val.gcd 210 = ((g : V210)).val.gcd 210 := by
      rw [ZMod.val_mul]
      have hmod : ((v : V210).val * (g : V210).val) % 210 ≡ (v : V210).val * (g : V210).val [MOD 210] := by simp [Nat.ModEq]
      rw [Nat.ModEq.gcd_eq hmod]
      exact Nat.Coprime.gcd_mul_left_cancel _ (ZMod.val_coe_unit_coprime v)
    rw [hx_eq, hmul, ZMod.val_natCast]
    have hmod : g % 210 ≡ g [MOD 210] := by simp [Nat.ModEq]
    rw [Nat.ModEq.gcd_eq hmod, Nat.gcd_eq_left hg_dvd]
  have hnd2 : ¬ 2 ∣ g := fun hd => by
    have := Nat.dvd_trans hd (hgv ▸ Nat.gcd_dvd_left x.val 210); omega
  have hnd3 : ¬ 3 ∣ g := fun hd => by
    have := Nat.dvd_trans hd (hgv ▸ Nat.gcd_dvd_left x.val 210); omega
  have hgne1 : g ≠ 1 := fun h1 => by
    apply hgcd
    have hcop210 : Nat.Coprime x.val 210 := by rw [Nat.Coprime, hgv, h1]
    exact hcop210.coprime_dvd_right (by decide : 105 ∣ 210)
  have hg_mem : g ∈ ({5, 7, 35} : Finset ℕ) := by
    have hdiv : g ∈ Nat.divisors 210 := Nat.mem_divisors.mpr ⟨hg_dvd, by decide⟩
    have heq : Nat.divisors 210 = ({1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} : Finset ℕ) := by decide
    rw [heq] at hdiv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv ⊢
    rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨v⁻¹, g, hg_mem, by rw [hx_eq, ← mul_assoc]; simp⟩

private lemma collectBranches_mono (r : Nat)
    (f : List Nat → List Nat → WSt → List (List Nat) → Option (WSt × List (List Nat)))
    (hf_mono : ∀ B cands st acc st' acc', f B cands st acc = some (st', acc') → ∀ s ∈ acc, s ∈ acc')
    (B : List Nat) (L : List Nat) :
    ∀ st acc st' acc', collectBranches f r B L st acc = some (st', acc') → ∀ s ∈ acc, s ∈ acc' := by
  induction L with
  | nil => intro st acc st' acc' h; dsimp only [collectBranches] at h; injection h with hp; cases hp; exact fun _ hx => hx
  | cons a rest ih =>
    intro st acc st' acc' h; dsimp only [collectBranches] at h
    split_ifs at h
    · injection h with hp; cases hp; exact fun _ hx => hx
    · cases hfa : f (B ++ [a]) rest st acc with
      | none => rw [hfa] at h; dsimp only at h; exact absurd h (by simp)
      | some p =>
        rw [hfa] at h; dsimp only at h
        intro s hs; exact ih p.1 p.2 st' acc' h s (hf_mono _ _ _ _ _ _ hfa s hs)

private lemma collectLeaves_mono :
    ∀ rem B cands st acc st' acc', collectLeaves rem B cands st acc = some (st', acc') → ∀ s ∈ acc, s ∈ acc' := by
  intro rem; induction rem with
  | zero =>
    intro B cands st acc st' acc' h; dsimp only [collectLeaves] at h
    injection h with hp; cases hp; exact fun _ hs => List.mem_cons_of_mem _ hs
  | succ r ih =>
    intro B cands st acc st' acc' h; dsimp only [collectLeaves] at h
    split_ifs at h
    · injection h with hp; cases hp; exact fun _ hs => hs
    · cases hfa : filterAlive B cands st [] with
      | none => rw [hfa] at h; dsimp only at h; exact absurd h (by simp)
      | some p =>
        rw [hfa] at h; dsimp only at h
        split_ifs at h
        · injection h with hp; cases hp; exact fun _ hs => hs
        · exact collectBranches_mono r (collectLeaves r) ih B p.2 p.1 acc st' acc' h

private lemma collectBranches_mem (Bset : Finset V210) (r : Nat)
    (f : List Nat → List Nat → WSt → List (List Nat) → Option (WSt × List (List Nat)))
    (hf_mono : ∀ B cands st acc st' acc', f B cands st acc = some (st', acc') → ∀ s ∈ acc, s ∈ acc')
    (hf : ∀ B cands st acc st' acc', f B cands st acc = some (st', acc') →
      B.Nodup → (∀ z ∈ B, z < 210) → (∀ z ∈ B, (z : V210) ∈ Bset) →
      ∀ X : List Nat, X.Nodup → X.length = r →
      (∀ x ∈ X, x ∈ cands ∧ x ∉ B ∧ x < 210 ∧ (x : V210) ∈ Bset) →
      ∃ L ∈ acc', L.Nodup ∧ L.length = B.length + r ∧ ∀ z ∈ L, z ∈ B ∨ z ∈ X)
    (B : List Nat) (hBnd : B.Nodup) (hBlt : ∀ z ∈ B, z < 210) (hBmem : ∀ z ∈ B, (z : V210) ∈ Bset)
    (alive : List Nat) (st : WSt) (acc : List (List Nat)) (st' : WSt) (acc' : List (List Nat))
    (hres : collectBranches f r B alive st acc = some (st', acc')) :
    ∀ X : List Nat, X.Nodup → X.length = r + 1 →
    (∀ x ∈ X, x ∈ alive ∧ x ∉ B ∧ x < 210 ∧ (x : V210) ∈ Bset) →
    ∃ L ∈ acc', L.Nodup ∧ L.length = B.length + (r + 1) ∧ ∀ z ∈ L, z ∈ B ∨ z ∈ X := by
  induction alive generalizing st acc with
  | nil =>
    intro X _ hlen hX
    rcases List.exists_mem_of_length_pos (by omega : 0 < X.length) with ⟨x, hx⟩
    exact absurd (hX x hx).1 (by simp)
  | cons a rest ih =>
    dsimp only [collectBranches] at hres
    split_ifs at hres with hshort
    · intro X hXnd hXlen hX
      have hle := list_card_le_of_nodup_sub X (a :: rest) hXnd (fun x hx => (hX x hx).1)
      simp only [List.length_cons] at hle; omega
    · cases hfa : f (B ++ [a]) rest st acc with
      | none => rw [hfa] at hres; dsimp only at hres; exact absurd hres (by simp)
      | some p =>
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
            have hxrest : x ∈ rest := by rcases List.mem_cons.mp hp.1 with rfl | hr; exact absurd rfl hxne; exact hr
            have hxnotBa : x ∉ B ++ [a] := by
              intro hm; rcases List.mem_append.mp hm with h1 | h2
              · exact hp.2.1 h1
              · rw [List.mem_singleton] at h2; exact hxne h2
            exact ⟨hxrest, hxnotBa, hp.2.2.1, hp.2.2.2⟩
          obtain ⟨L, hLp, hLnd, hLlen, hLsub⟩ := hf (B ++ [a]) rest st acc p.1 p.2 hfa hnd' hlt' hm' X' hX'nd hX'len hX'prop
          refine ⟨L, collectBranches_mono r f hf_mono B rest p.1 p.2 st' acc' hres L hLp, hLnd, ?_, ?_⟩
          · simp only [List.length_append, List.length_singleton] at hLlen; omega
          · intro z hz; rcases hLsub z hz with h1 | h2
            · rcases List.mem_append.mp h1 with hb | ha'
              · exact Or.inl hb
              · rw [List.mem_singleton] at ha'; subst ha'; exact Or.inr haX
            · exact Or.inr (List.mem_of_mem_erase h2)
        · refine ih p.1 p.2 hres X hXnd hXlen (fun x hx => ?_)
          have hp := hX x hx
          have hxrest : x ∈ rest := by rcases List.mem_cons.mp hp.1 with rfl | hr; exact absurd hx haX; exact hr
          exact ⟨hxrest, hp.2.1, hp.2.2.1, hp.2.2.2⟩

private lemma collectLeaves_mem (Bset : Finset V210) (hnc : ¬ Coll2 Bset) :
    ∀ rem B cands st acc st' acc', collectLeaves rem B cands st acc = some (st', acc') →
      B.Nodup → (∀ z ∈ B, z < 210) → (∀ z ∈ B, (z : V210) ∈ Bset) →
      ∀ X : List Nat, X.Nodup → X.length = rem →
      (∀ x ∈ X, x ∈ cands ∧ x ∉ B ∧ x < 210 ∧ (x : V210) ∈ Bset) →
      ∃ L ∈ acc', L.Nodup ∧ L.length = B.length + rem ∧ ∀ z ∈ L, z ∈ B ∨ z ∈ X := by
  intro rem; induction rem with
  | zero =>
    intro B cands st acc st' acc' hres hBnd _ _ X _ _ _
    dsimp only [collectLeaves] at hres; injection hres with hp; cases hp
    exact ⟨B, List.mem_cons_self, hBnd, by omega, fun z hz => Or.inl hz⟩
  | succ r ih =>
    intro B cands st acc st' acc' hres hBnd hBlt hBmem X hXnd hXlen hX
    dsimp only [collectLeaves] at hres
    split_ifs at hres with hshort
    · have hle := list_card_le_of_nodup_sub X cands hXnd (fun x hx => (hX x hx).1); omega
    · cases hfa : filterAlive B cands st [] with
      | none => rw [hfa] at hres; dsimp only at hres; exact absurd hres (by simp)
      | some p =>
        rw [hfa] at hres; dsimp only at hres
        have hXalive : ∀ x ∈ X, x ∈ p.2 ∧ x ∉ B ∧ x < 210 ∧ (x : V210) ∈ Bset := by
          intro x hx; have hp := hX x hx
          exact ⟨(filterAlive_mem Bset hnc B hBnd hBlt hBmem cands st [] p.1 p.2 hfa).2 x hp.1 hp.2.1 hp.2.2.1 hp.2.2.2,
                 hp.2.1, hp.2.2.1, hp.2.2.2⟩
        split_ifs at hres with hshort2
        · have hle := list_card_le_of_nodup_sub X p.2 hXnd (fun x hx => (hXalive x hx).1); omega
        · exact collectBranches_mem Bset r (collectLeaves r) (collectLeaves_mono r) ih B hBnd hBlt hBmem p.2 p.1 acc st' acc' hres X hXnd hXlen hXalive

private lemma checkShiftLoop_mem (T : List Nat) :
    ∀ (as : List Nat) (w : Nat), checkShiftLoop T as w = true →
      ∀ a ∈ as, ∃ code : Nat,
        (if code % 2 == 1 then checkColl210 (0 :: T.map (fun t => (t + a) % 210)) (code / 2 - 1)
         else match units210[code / 2]? with
           | none => false
           | some u => (Nat.gcd u 210 == 1) && extKeys.contains (sortList ((T.map (fun t => (t + a) % 210)).map (fun x => (u * x) % 210)))) = true := by
  intro as; induction as with
  | nil => intro _ _ a ha; simp at ha
  | cons a0 rest ih =>
    intro w h a ha
    dsimp only [checkShiftLoop] at h; simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨w % 65536, h.1⟩
    · exact ih (w / 65536) h.2 a ha'

private lemma checkOut3Inner_mem (d y : Nat) :
    ∀ (zs : List Nat) (st st' : WSt), checkOut3Inner d y zs st = some st' →
      ∀ z ∈ zs, y ≠ d → z ≠ d → ∃ code : Nat, checkOut3One d y z code = true := by
  intro zs; induction zs with
  | nil => intro _ _ _ z hz; simp at hz
  | cons z0 rest ih =>
    intro st st' h z hz hyd hzd
    dsimp only [checkOut3Inner] at h
    split_ifs at h with hcond hok
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨_, hok⟩
      · exact ih _ st' h z hz' hyd hzd
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exfalso; exact hcond (by simp [hyd, hzd])
      · exact ih _ st' h z hz' hyd hzd

private lemma checkOut3Outer_mem (d : Nat) :
    ∀ (ys : List Nat), ys.Pairwise (· < ·) →
      ∀ (st st' : WSt), checkOut3Outer d ys st = some st' →
      ∀ y ∈ ys, ∀ z ∈ ys, y < z → y ≠ d → z ≠ d → ∃ code : Nat, checkOut3One d y z code = true := by
  intro ys; induction ys with
  | nil => intro _ _ _ _ y hy; simp at hy
  | cons y0 rest ih =>
    intro hpw st st' h y hy z hz hyz hyd hzd
    rw [List.pairwise_cons] at hpw
    dsimp only [checkOut3Outer] at h
    cases hi : checkOut3Inner d y0 rest st with
    | none => rw [hi] at h; dsimp only at h; exact absurd h (by simp)
    | some stm =>
      rw [hi] at h; dsimp only at h
      rcases List.mem_cons.mp hy with rfl | hy'
      · rcases List.mem_cons.mp hz with hzeq | hz'
        · omega
        · exact checkOut3Inner_mem d y rest st stm hi z hz' hyd hzd
      · rcases List.mem_cons.mp hz with rfl | hz'
        · have := hpw.1 y hy'; omega
        · exact ih hpw.2 stm st' h y hy' z hz' hyz hyd hzd

private lemma checkOut4Loop_mem (k1 k2 k3 : Nat) :
    ∀ (xs : List Nat) (w : Nat), checkOut4Loop k1 k2 k3 xs w = true →
      ∀ x ∈ xs, x ≠ k1 → x ≠ k2 → x ≠ k3 → ∃ code : Nat, checkOut4One k1 k2 k3 x code = true := by
  intro xs; induction xs with
  | nil => intro _ _ x hx; simp at hx
  | cons x0 rest ih =>
    intro w h x hx h1 h2 h3
    dsimp only [checkOut4Loop] at h; simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hok := h.1; rw [if_pos (by simp [h1, h2, h3])] at hok; exact ⟨_, hok⟩
    · exact ih (w / 65536) h.2 x hx' h1 h2 h3

private lemma checkExtList_mem (L : List (List Nat × List Nat)) (h : checkExtList L = true) :
    ∀ r ∈ L, checkExtOne r = true := by
  induction L with
  | nil => intro r hr; simp at hr
  | cons a rs ih =>
    dsimp only [checkExtList] at h; simp only [Bool.and_eq_true] at h
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr'; exact h.1; exact ih h.2 r hr'

private lemma checkC2List_mem (L : List (Nat × Nat × Nat × List Nat)) (h : checkC2List L = true) :
    ∀ r ∈ L, checkC2One r = true := by
  induction L with
  | nil => intro r hr; simp at hr
  | cons a rs ih =>
    dsimp only [checkC2List] at h; simp only [Bool.and_eq_true] at h
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr'; exact h.1; exact ih h.2 r hr'

private lemma checkC3List_mem (L : List (Nat × Nat × Nat × Nat × List Nat)) (h : checkC3List L = true) :
    ∀ r ∈ L, checkC3One r = true := by
  induction L with
  | nil => intro r hr; simp at hr
  | cons a rs ih =>
    dsimp only [checkC3List] at h; simp only [Bool.and_eq_true] at h
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr'; exact h.1; exact ih h.2 r hr'

private lemma outList_sorted : outList.Pairwise (· < ·) := by decide

private lemma mem_o3List (x : Nat) (hlt : x < 210) (hodd : x % 2 = 1) (hm3 : x % 3 = 0) : x ∈ o3List := by
  dsimp only [o3List]; rw [List.mem_filter]
  exact ⟨mem_allOdds x hlt hodd (by dsimp [nonUnit105]; simp [hm3]), by simp [hm3]⟩

private lemma mem_outList (x : Nat) (hlt : x < 210) (hodd : x % 2 = 1) (hm3 : x % 3 ≠ 0) (hgcd : x.gcd 105 ≠ 1) :
    x ∈ outList := by
  dsimp only [outList]; rw [List.mem_filter]
  exact ⟨mem_allOdds x hlt hodd (nonUnit105_of_gcd105 hgcd), by simp [hm3]⟩

private lemma mem_z35List (x : Nat) (hpos : 0 < x) (hlt : x < 210) (hm6 : x % 6 = 0) : x ∈ z35List := by
  dsimp only [z35List]; rw [List.mem_map]
  exact ⟨x / 6 - 1, List.mem_range.mpr (by omega), by omega⟩

end H3R1H1R1H1R1H1

theorem OMA.solution :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1.H1 := by
  classical
  intro O hO7 hOprop
  by_contra hnc0
  let B0 : Finset (ZMod 210) := insert 0 O
  have h0B0 : (0 : ZMod 210) ∈ B0 := Finset.mem_insert_self 0 O
  have h0notO : (0 : ZMod 210) ∉ O := fun h => by have := (hOprop 0 h).1; norm_num at this
  -- Helper: unit scaling preserves odd, mod-3-zero/nonzero, gcd105!=1
  have unit_inv : ∀ (u : (ZMod 210)ˣ),
      Function.Injective (fun x : ZMod 210 => (u : ZMod 210) * x) ∧
      (∀ x : ZMod 210, ((u : ZMod 210) * x).val % 2 = x.val % 2) ∧
      (∀ x : ZMod 210, (((u : ZMod 210) * x).val % 3 = 0) ↔ (x.val % 3 = 0)) ∧
      (∀ x : ZMod 210, x.val.gcd 105 ≠ 1 → ((u : ZMod 210) * x).val.gcd 105 ≠ 1) := by
    intro u
    have hcop := ZMod.val_coe_unit_coprime u
    have hu2 : (u : ZMod 210).val % 2 = 1 := by
      have hc2 := hcop.coprime_dvd_right (by decide : 2 ∣ 210)
      have hnd : ¬ 2 ∣ (u : ZMod 210).val := fun hd => by have := Nat.dvd_gcd hd (dvd_refl 2); rw [hc2] at this; omega
      omega
    have hu3 : (u : ZMod 210).val % 3 ≠ 0 := fun h0 => by
      have hc3 := hcop.coprime_dvd_right (by decide : 3 ∣ 210)
      have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 3); rw [hc3] at this; omega
    refine ⟨fun x y hxy => by have := congrArg (fun z : ZMod 210 => ((u⁻¹ : (ZMod 210)ˣ) : ZMod 210) * z) hxy; simpa [← mul_assoc] using this,
      fun x => by
        rw [ZMod.val_mul]
        have h1 : ((u : ZMod 210).val * x.val % 210) % 2 = ((u : ZMod 210).val * x.val) % 2 := by omega
        rw [h1, Nat.mul_mod, hu2, one_mul, Nat.mod_mod],
      fun x => by
        rw [ZMod.val_mul]
        have h1 : ((u : ZMod 210).val * x.val % 210) % 3 = ((u : ZMod 210).val * x.val) % 3 := by omega
        rw [h1, Nat.mul_mod]
        have hu3_c : (u : ZMod 210).val % 3 = 1 ∨ (u : ZMod 210).val % 3 = 2 := by omega
        rcases hu3_c with h | h <;> rw [h] <;> omega,
      fun x hx hcop105 => hx (by
        have hmod : ((u : ZMod 210).val * x.val % 210).gcd 105 = ((u : ZMod 210).val * x.val).gcd 105 := by
          have : (u : ZMod 210).val * x.val % 210 ≡ (u : ZMod 210).val * x.val [MOD 105] := by
            have := Nat.mod_modEq ((u : ZMod 210).val * x.val) 210
            exact this.of_dvd (by decide : 105 ∣ 210)
          exact Nat.ModEq.gcd_eq this
        rw [ZMod.val_mul] at hcop105
        rw [hmod] at hcop105
        have hcu105 := hcop.coprime_dvd_right (by decide : 105 ∣ 210)
        rwa [Nat.Coprime.gcd_mul_left_cancel _ hcu105] at hcop105)⟩
  let O0 := O.filter (fun x : ZMod 210 => x.val % 3 = 0)
  let Oout := O.filter (fun x : ZMod 210 => x.val % 3 ≠ 0)
  have hsum_card : O0.card + Oout.card = 7 := by
    have hdisj : Disjoint O0 Oout := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : O0 ∪ Oout = O := by
      ext x; simp only [O0, Oout, Finset.mem_union, Finset.mem_filter]
      by_cases h : x.val % 3 = 0 <;> simp [h]
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, hO7] at hadd; exact hadd.symm
  have hcases : 5 ≤ O0.card ∨ Oout.card = 3 ∨ 4 ≤ Oout.card := by omega
  rcases hcases with hge5 | hout3 | hout4
  · -- Case 1: 5 <= |O0|
    obtain ⟨S, hSO0, hScard⟩ := Finset.exists_subset_card_eq hge5
    have hSO : S ⊆ O := fun x hx => (Finset.mem_filter.mp (hSO0 hx)).1
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haS⟩ := hSne
    have hSera_card : (S.erase a).card = 4 := by rw [Finset.card_erase_of_mem haS, hScard]
    obtain ⟨b, hbEra⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
    have hba_ne : b ≠ a := (Finset.mem_erase.mp hbEra).1
    have hbS : b ∈ S := (Finset.mem_erase.mp hbEra).2
    have hmod6_diff : ∀ x ∈ S, ∀ y ∈ S, (x - y).val % 6 = 0 := fun x hx y hy => by
      have hx3 := (Finset.mem_filter.mp (hSO0 hx)).2
      have hy3 := (Finset.mem_filter.mp (hSO0 hy)).2
      have hx2 := (hOprop x (hSO hx)).1
      have hy2 := (hOprop y (hSO hy)).1
      rw [← H3R1H1R1H1R1H1.sub210_eq_val]; dsimp only [H3R1H1R1H1R1H1.sub210]
      have := x.val_lt; have := y.val_lt; omega
    obtain ⟨u, d, hd_mem, huba⟩ := H3R1H1R1H1R1H1.unit_scale_mul6 (b - a) (sub_ne_zero.mpr hba_ne) (hmod6_diff b hbS a haS)
    rcases unit_inv u with ⟨hu_inj, hu_mod2, hu_mod3, hu_gcd⟩
    let B1 := B0.image (fun x => (u : ZMod 210) * x)
    have hnc1 : ¬ H3R1H1R1H1R1H1.Coll2 B1 := fun hc =>
      hnc0 (H3R1H1R1H1R1H1.coll2_of_affine u 0 (by simpa only [B1, sub_zero] using hc))
    let T := S.image (fun x => (u : ZMod 210) * (x - a))
    have hncT : ¬ H3R1H1R1H1R1H1.Coll2 T := fun hc => by
      have hcS : H3R1H1R1H1R1H1.Coll2 S := H3R1H1R1H1R1H1.coll2_of_affine u a hc
      rcases hcS with ⟨anc, hanc, U, hU, V, hV, hne, hsum⟩
      have hSB0 : S ⊆ B0 := fun x hx => Finset.mem_insert_of_mem (hSO hx)
      exact hnc0 ⟨anc, hSB0 hanc, U, fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hU hx)).1, hSB0 (Finset.mem_erase.mp (hU hx)).2⟩,
        V, fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hV hx)).1, hSB0 (Finset.mem_erase.mp (hV hx)).2⟩, hne, hsum⟩
    have hTinj : Function.Injective (fun x : ZMod 210 => (u : ZMod 210) * (x - a)) := fun x y hxy =>
      sub_left_inj.mp (hu_inj hxy)
    have hTcard : T.card = 5 := (Finset.card_image_of_injective S hTinj).trans hScard
    have h0T : (0 : ZMod 210) ∈ T := Finset.mem_image.mpr ⟨a, haS, by simp⟩
    have h6d_lt : 6 * d < 210 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
    have h6dT : ((6 * d : ℕ) : ZMod 210) ∈ T := Finset.mem_image.mpr ⟨b, hbS, huba⟩
    have h6d_ne0 : ((6 * d : ℕ) : ZMod 210) ≠ 0 := by
      intro h0; have := congrArg ZMod.val h0; rw [ZMod.val_natCast_of_lt h6d_lt, ZMod.val_zero] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
    let Trem := (T.erase 0).erase ((6 * d : ℕ) : ZMod 210)
    have hTrem_card : Trem.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h6d_ne0, h6dT⟩), Finset.card_erase_of_mem h0T, hTcard]
    let X := (Trem.image ZMod.val).toList
    have hXnd : X.Nodup := Finset.nodup_toList _
    have hXlen : X.length = 3 := by
      rw [Finset.length_toList, Finset.card_image_of_injective Trem (ZMod.val_injective 210), hTrem_card]
    -- Find (d, words) in z35Data
    have hd_in_z35 : ∃ words, (d, words) ∈ H3R1H1R1H1R1H1.z35Data := by
      have hkeys : d ∈ H3R1H1R1H1R1H1.z35Data.map Prod.fst := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
        rcases hd_mem with rfl | rfl | rfl <;> decide
      rcases List.mem_map.mp hkeys with ⟨⟨k, ws⟩, hmem, hk⟩
      dsimp only at hk; subst hk; exact ⟨ws, hmem⟩
    rcases hd_in_z35 with ⟨zws, hzws_in⟩
    have hz_ok := (List.all_eq_true.mp H3R1H1R1H1R1H1.z35_ok) (d, zws) hzws_in
    dsimp only [H3R1H1R1H1R1H1.checkZ35One] at hz_ok
    cases hcol : H3R1H1R1H1R1H1.collectLeaves 3 [0, 6 * d] (H3R1H1R1H1R1H1.z35List.filter (fun x => x != 6 * d)) (0, 0, zws) [] with
    | none => rw [hcol] at hz_ok; dsimp only at hz_ok; exact absurd hz_ok (by simp)
    | some pcol =>
      rw [hcol] at hz_ok; dsimp only at hz_ok
      have hBnd : [0, 6 * d].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
        have : 0 < 6 * d := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
        exact ⟨by omega, by simp⟩
      have hBlt : ∀ z ∈ [0, 6 * d], z < 210 := by
        intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> omega
      have hBmem : ∀ z ∈ [0, 6 * d], (z : ZMod 210) ∈ T := by
        intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl
        · simpa using h0T
        · exact h6dT
      have hXprop : ∀ x ∈ X, x ∈ H3R1H1R1H1R1H1.z35List.filter (fun x => x != 6 * d) ∧ x ∉ [0, 6 * d] ∧ x < 210 ∧ (x : ZMod 210) ∈ T := by
        intro x hx; rw [Finset.mem_toList, Finset.mem_image] at hx; rcases hx with ⟨y, hy, rfl⟩
        have hy1 := Finset.mem_erase.mp hy
        have hy2 := Finset.mem_erase.mp hy1.2
        have hyne0 : y.val ≠ 0 := fun h0 => hy2.1 (ZMod.val_injective 210 (by simpa using h0))
        have hyne6d : y.val ≠ 6 * d := fun h6 => hy1.1 (ZMod.val_injective 210 (by rw [h6, ZMod.val_natCast_of_lt h6d_lt]))
        rcases Finset.mem_image.mp hy2.2 with ⟨s, hsS, rfl⟩
        have hm6 : ((u : ZMod 210) * (s - a)).val % 6 = 0 := by
          have h2 : ((u : ZMod 210) * (s - a)).val % 2 = 0 := by rw [hu_mod2]; have := hmod6_diff s hsS a haS; omega
          have h3 : ((u : ZMod 210) * (s - a)).val % 3 = 0 := (hu_mod3 (s - a)).mpr (by have := hmod6_diff s hsS a haS; omega)
          omega
        refine ⟨List.mem_filter.mpr ⟨H3R1H1R1H1R1H1.mem_z35List _ (by omega) (ZMod.val_lt _) hm6, by simp [hyne6d]⟩, ?_, (ZMod.val_lt _), by simpa only [ZMod.natCast_zmod_val] using hy2.2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hyne0, hyne6d⟩
      obtain ⟨L, hL_acc, hLnd, hLlen, hLsub⟩ := H3R1H1R1H1R1H1.collectLeaves_mem T hncT 3 [0, 6 * d] _ _ [] pcol.1 pcol.2 hcol hBnd hBlt hBmem X hXnd hXlen hXprop
      -- L is in shiftKeys!
      have hL_in_sk : L ∈ H3R1H1R1H1R1H1.shiftKeys :=
        List.contains_iff_mem.mp ((List.all_eq_true.mp hz_ok) L hL_acc)
      dsimp only [H3R1H1R1H1R1H1.shiftKeys] at hL_in_sk
      rw [List.mem_map] at hL_in_sk
      rcases hL_in_sk with ⟨srow, hsrow_in, hsrow_eq⟩
      have hsrow_ok := (List.all_eq_true.mp H3R1H1R1H1R1H1.shifts_ok) srow hsrow_in
      rcases srow with ⟨L0, sw⟩
      dsimp only at hsrow_eq; subst L0
      dsimp only [H3R1H1R1H1R1H1.checkShiftRow] at hsrow_ok
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsrow_ok
      -- Shift L by a' = u * a (in o3List!)
      let a' : ZMod 210 := (u : ZMod 210) * a
      have ha'odd : a'.val % 2 = 1 := by rw [hu_mod2]; exact (hOprop a (hSO haS)).1
      have ha'm3 : a'.val % 3 = 0 := (hu_mod3 a).mpr (Finset.mem_filter.mp (hSO0 haS)).2
      have ha'_in_o3 : a'.val ∈ H3R1H1R1H1R1H1.o3List := H3R1H1R1H1R1H1.mem_o3List a'.val a'.val_lt ha'odd ha'm3
      obtain ⟨code, hcode⟩ := H3R1H1R1H1R1H1.checkShiftLoop_mem L H3R1H1R1H1R1H1.o3List sw hsrow_ok.2 a'.val ha'_in_o3
      -- Every t in L satisfies (t : V210) in T, hence ((t + a'.val) % 210 : V210) = (t : V210) + a' in S.image (u * .) subset B1!
      have hL_in_T : ∀ t ∈ L, (t : ZMod 210) ∈ T ∧ t < 210 := fun t ht => by
        rcases hLsub t ht with hb | hx
        · exact ⟨hBmem t hb, hBlt t hb⟩
        · exact ⟨(hXprop t hx).2.2.2, (hXprop t hx).2.2.1⟩
      let S1 := S.image (fun x => (u : ZMod 210) * x)
      have hS1_eq : ∀ t ∈ L, (((t + a'.val) % 210 : Nat) : ZMod 210) ∈ S1 := fun t ht => by
        have htT := (hL_in_T t ht).1
        rcases Finset.mem_image.mp htT with ⟨s, hsS, hst⟩
        have hcast : (((t + a'.val) % 210 : Nat) : ZMod 210) = (t : ZMod 210) + a' := by
          rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
        rw [hcast, ← hst]; dsimp only [a']
        have : (u : ZMod 210) * (s - a) + (u : ZMod 210) * a = (u : ZMod 210) * s := by ring
        rw [this]; exact Finset.mem_image_of_mem _ hsS
      let sh := L.map (fun t => (t + a'.val) % 210)
      have hsh_nd : sh.Nodup := by
        refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hLnd
        have hxlt := (hL_in_T x hx).2; have hylt := (hL_in_T y hy).2
        have hcast : ((x : ZMod 210)) + a' = ((y : ZMod 210)) + a' := by
          have h1 : (((x + a'.val) % 210 : Nat) : ZMod 210) = (x : ZMod 210) + a' := by rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
          have h2 : (((y + a'.val) % 210 : Nat) : ZMod 210) = (y : ZMod 210) + a' := by rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
          rw [← h1, ← h2, hxy]
        have hEq := add_right_cancel hcast
        have := congrArg ZMod.val hEq
        rwa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at this
      have hsh_odd : ∀ z ∈ sh, z % 2 = 1 := fun z hz => by
        rw [List.mem_map] at hz; rcases hz with ⟨t, ht, rfl⟩
        have hm6 : t % 6 = 0 := by
          have := hsrow_ok.1.2 t ht; simp only [decide_eq_true_eq] at this; exact this.2
        omega
      have hsh_lt : ∀ z ∈ sh, z < 210 := fun z hz => by
        rw [List.mem_map] at hz; rcases hz with ⟨t, _, rfl⟩; exact Nat.mod_lt _ (by decide)
      have hsh_B1 : ∀ z ∈ sh, (z : ZMod 210) ∈ B1 := fun z hz => by
        rw [List.mem_map] at hz; rcases hz with ⟨t, ht, rfl⟩
        rcases Finset.mem_image.mp (hS1_eq t ht) with ⟨s, hsS, hs_eq⟩
        rw [← hs_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (hSO hsS))
      split_ifs at hcode with hodd_code
      · -- Direct Coll2 on 0 :: sh in B1!
        have hnd0 : (0 :: sh).Nodup := List.nodup_cons.mpr ⟨fun h0 => by have := hsh_odd 0 h0; omega, hsh_nd⟩
        have hlt0 : ∀ z ∈ 0 :: sh, z < 210 := fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'; omega; exact hsh_lt z hz'
        have hm0 : ∀ z ∈ 0 :: sh, (z : ZMod 210) ∈ B1 := fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Finset.mem_image.mpr ⟨0, h0B0, mul_zero _⟩
          · exact hsh_B1 z hz'
        exact H3R1H1R1H1R1H1.checkColl210_sound B1 hnc1 (0 :: sh) _ hnd0 hlt0 hm0 hcode
      · -- Unit u2 maps sh to one of the 7 canonical 5-sets in extRows!
        cases hu2g : H3R1H1R1H1R1H1.units210[code / 2]? with
        | none => rw [hu2g] at hcode; dsimp only at hcode; exact absurd hcode (by simp)
        | some u2N =>
          rw [hu2g] at hcode; dsimp only at hcode
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcode
          have hu2_unit : IsUnit (u2N : ZMod 210) := (ZMod.isUnit_iff_coprime u2N 210).mpr hcode.1
          let u2 : (ZMod 210)ˣ := hu2_unit.unit
          have hu2_coe : (u2 : ZMod 210) = (u2N : ZMod 210) := IsUnit.unit_spec hu2_unit
          rcases unit_inv u2 with ⟨hu2_inj, hu2_mod2, _, hu2_gcd⟩
          let B2 := B1.image (fun x => (u2 : ZMod 210) * x)
          have hnc2 : ¬ H3R1H1R1H1R1H1.Coll2 B2 := fun hc =>
            hnc1 (H3R1H1R1H1R1H1.coll2_of_affine u2 0 (by simpa only [B2, sub_zero] using hc))
          let Simg := H3R1H1R1H1R1H1.sortList (sh.map (fun x => (u2N * x) % 210))
          have hSimg_in : Simg ∈ H3R1H1R1H1R1H1.extKeys := hcode.2
          dsimp only [H3R1H1R1H1R1H1.extKeys] at hSimg_in
          rw [List.mem_map] at hSimg_in
          rcases hSimg_in with ⟨erow, herow_in, herow_eq⟩
          have herow_ok := H3R1H1R1H1R1H1.checkExtList_mem H3R1H1R1H1R1H1.extRows H3R1H1R1H1R1H1.extRows_ok erow herow_in
          rcases erow with ⟨eS, ews⟩
          dsimp only at herow_eq; subst eS
          dsimp only [H3R1H1R1H1R1H1.checkExtOne] at herow_ok
          -- Show Simg elements are exactly (S1.image (u2 * .)).image ZMod.val!
          have hSimg_nd : Simg.Nodup := by
            refine H3R1H1R1H1R1H1.nodup_sortList _ (List.Nodup.map_on (fun x hx y hy hxy => ?_) hsh_nd)
            have h1 : (((u2N * x) % 210 : Nat) : ZMod 210) = (u2 : ZMod 210) * (x : ZMod 210) := by
              rw [ZMod.natCast_mod, Nat.cast_mul, hu2_coe]
            have h2 : (((u2N * y) % 210 : Nat) : ZMod 210) = (u2 : ZMod 210) * (y : ZMod 210) := by
              rw [ZMod.natCast_mod, Nat.cast_mul, hu2_coe]
            have heq : (x : ZMod 210) = (y : ZMod 210) := hu2_inj (h1.symm.trans (by rw [hxy]; exact h2))
            have := congrArg ZMod.val heq
            rwa [ZMod.val_natCast_of_lt (hsh_lt x hx), ZMod.val_natCast_of_lt (hsh_lt y hy)] at this
          have hSimg_lt : ∀ z ∈ Simg, z < 210 := fun z hz => by
            rw [H3R1H1R1H1R1H1.mem_sortList, List.mem_map] at hz; rcases hz with ⟨x, _, rfl⟩; exact Nat.mod_lt _ (by decide)
          have hSimg_odd : ∀ z ∈ Simg, z % 2 = 1 := fun z hz => by
            rw [H3R1H1R1H1R1H1.mem_sortList, List.mem_map] at hz; rcases hz with ⟨x, hx, rfl⟩
            have hcast : (((u2N * x) % 210 : Nat) : ZMod 210) = (u2 : ZMod 210) * (x : ZMod 210) := by
              rw [ZMod.natCast_mod, Nat.cast_mul, hu2_coe]
            have hval : ((u2N * x) % 210) = ((u2 : ZMod 210) * (x : ZMod 210)).val := by
              rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]
            rw [hval, hu2_mod2, ZMod.val_natCast_of_lt (hsh_lt x hx)]; exact hsh_odd x hx
          have hSimg_in_S2 : ∀ z ∈ Simg, (z : ZMod 210) ∈ S1.image (fun x => (u2 : ZMod 210) * x) := fun z hz => by
            rw [H3R1H1R1H1R1H1.mem_sortList, List.mem_map] at hz; rcases hz with ⟨x, hx, rfl⟩
            rw [List.mem_map] at hx; rcases hx with ⟨t, ht, rfl⟩
            have hcast : (((u2N * ((t + a'.val) % 210)) % 210 : Nat) : ZMod 210) = (u2 : ZMod 210) * (((t + a'.val) % 210 : Nat) : ZMod 210) := by
              rw [ZMod.natCast_mod, Nat.cast_mul, hu2_coe]
            rw [hcast]; exact Finset.mem_image_of_mem _ (hS1_eq t ht)
          have hSimg_B2 : ∀ z ∈ 0 :: Simg, (z : ZMod 210) ∈ B2 := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨0, h0B0, mul_zero _⟩, mul_zero _⟩
            · rcases Finset.mem_image.mp (hSimg_in_S2 z hz') with ⟨w, hwS1, hw_eq⟩
              rcases Finset.mem_image.mp hwS1 with ⟨s, hsS, hs_eq⟩
              rw [← hw_eq, ← hs_eq]
              exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (hSO hsS)))
          -- Remaining 2 elements O \ S map into allOdds \ Simg!
          let Orem := (O \ S).image (fun x => (u2 : ZMod 210) * ((u : ZMod 210) * x))
          have hrem_inj : Function.Injective (fun x : ZMod 210 => (u2 : ZMod 210) * ((u : ZMod 210) * x)) := fun x y h => hu_inj (hu2_inj h)
          have hOrem_card : Orem.card = 2 := by
            rw [Finset.card_image_of_injective _ hrem_inj, Finset.card_sdiff, Finset.inter_eq_left.mpr hSO, hO7, hScard]
          let X2 := (Orem.image ZMod.val).toList
          have hX2nd : X2.Nodup := Finset.nodup_toList _
          have hX2len : X2.length = 2 := by
            rw [Finset.length_toList, Finset.card_image_of_injective Orem (ZMod.val_injective 210), hOrem_card]
          have hX2prop : ∀ x ∈ X2, x ∈ H3R1H1R1H1R1H1.allOdds.filter (fun y => !Simg.contains y) ∧ x ∉ 0 :: Simg ∧ x < 210 ∧ (x : ZMod 210) ∈ B2 := by
            intro x hx; rw [Finset.mem_toList, Finset.mem_image] at hx; rcases hx with ⟨y, hyOrem, rfl⟩
            rcases Finset.mem_image.mp hyOrem with ⟨w, hw, rfl⟩
            rw [Finset.mem_sdiff] at hw
            have hy_odd : ((u2 : ZMod 210) * ((u : ZMod 210) * w)).val % 2 = 1 := by rw [hu2_mod2, hu_mod2]; exact (hOprop w hw.1).1
            have hy_gcd : ((u2 : ZMod 210) * ((u : ZMod 210) * w)).val.gcd 105 ≠ 1 := hu2_gcd _ (hu_gcd w (hOprop w hw.1).2)
            have hy_notS : ((u2 : ZMod 210) * ((u : ZMod 210) * w)).val ∉ Simg := fun hmem => by
              have hS2 := hSimg_in_S2 _ hmem
              rw [ZMod.natCast_zmod_val] at hS2
              rcases Finset.mem_image.mp hS2 with ⟨z1, hz1, hz1eq⟩
              rcases Finset.mem_image.mp hz1 with ⟨s, hsS, hseq⟩
              rw [← hseq] at hz1eq
              exact hw.2 ((hrem_inj hz1eq) ▸ hsS)
            have hy_in_f : ((u2 : ZMod 210) * ((u : ZMod 210) * w)).val ∈ H3R1H1R1H1R1H1.allOdds.filter (fun y => !Simg.contains y) := by
              rw [List.mem_filter]
              refine ⟨H3R1H1R1H1R1H1.mem_allOdds _ (ZMod.val_lt _) hy_odd (H3R1H1R1H1R1H1.nonUnit105_of_gcd105 hy_gcd), ?_⟩
              simp [hy_notS]
            have hy_not0S : ((u2 : ZMod 210) * ((u : ZMod 210) * w)).val ∉ 0 :: Simg := by
              simp only [List.mem_cons, not_or]; exact ⟨by omega, hy_notS⟩
            have hyB2 : (u2 : ZMod 210) * ((u : ZMod 210) * w) ∈ B2 :=
              Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hw.1))
            exact ⟨hy_in_f, hy_not0S, ZMod.val_lt _, by simpa only [ZMod.natCast_zmod_val] using hyB2⟩
          exact H3R1H1R1H1R1H1.checkRoot_sound B2 hnc2 (0 :: Simg) 2 _ ews herow_ok
            (List.nodup_cons.mpr ⟨fun h0 => by have := hSimg_odd 0 h0; omega, hSimg_nd⟩)
            (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; omega; exact hSimg_lt z hz')
            hSimg_B2 X2 hX2nd hX2len hX2prop
  · -- Case 2: |Oout| = 3 (|O0| = 4)
    have hO0_4 : O0.card = 4 := by omega
    obtain ⟨x1, x2, x3, hx12, hx13, hx23, hOout_eq⟩ := Finset.card_eq_three.mp hout3
    have hx1_in : x1 ∈ Oout := by rw [hOout_eq]; simp
    have hx2_in : x2 ∈ Oout := by rw [hOout_eq]; simp
    have hx3_in : x3 ∈ Oout := by rw [hOout_eq]; simp
    have hx1O := (Finset.mem_filter.mp hx1_in).1; have hx1m3 := (Finset.mem_filter.mp hx1_in).2
    have hx2O := (Finset.mem_filter.mp hx2_in).1; have hx2m3 := (Finset.mem_filter.mp hx2_in).2
    have hx3O := (Finset.mem_filter.mp hx3_in).1; have hx3m3 := (Finset.mem_filter.mp hx3_in).2
    obtain ⟨u0, d, hd_mem, hu0x1⟩ := H3R1H1R1H1R1H1.unit_scale_odd_out x1 (hOprop x1 hx1O).1 hx1m3 (hOprop x1 hx1O).2
    rcases unit_inv u0 with ⟨hu0_inj, hu0_mod2, hu0_mod3, hu0_gcd⟩
    let B1 := B0.image (fun x => (u0 : ZMod 210) * x)
    have hnc1 : ¬ H3R1H1R1H1R1H1.Coll2 B1 := fun hc =>
      hnc0 (H3R1H1R1H1R1H1.coll2_of_affine u0 0 (by simpa only [B1, sub_zero] using hc))
    have hd_lt : d < 210 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
    have hd_odd : d % 2 = 1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
    have h0B1 : (0 : ZMod 210) ∈ B1 := Finset.mem_image.mpr ⟨0, h0B0, mul_zero _⟩
    have hdB1 : (d : ZMod 210) ∈ B1 := Finset.mem_image.mpr ⟨x1, Finset.mem_insert_of_mem hx1O, hu0x1⟩
    let y0 : ZMod 210 := (u0 : ZMod 210) * x2
    let z0 : ZMod 210 := (u0 : ZMod 210) * x3
    have hyz_ord : ∃ y z : ZMod 210, y.val < z.val ∧ y ∈ B1 ∧ z ∈ B1 ∧
        y.val ∈ H3R1H1R1H1R1H1.outList ∧ z.val ∈ H3R1H1R1H1R1H1.outList ∧ y.val ≠ d ∧ z.val ≠ d := by
      have hyB1 : y0 ∈ B1 := Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx2O)
      have hzB1 : z0 ∈ B1 := Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx3O)
      have hy_out : y0.val ∈ H3R1H1R1H1R1H1.outList :=
        H3R1H1R1H1R1H1.mem_outList y0.val y0.val_lt (by rw [hu0_mod2]; exact (hOprop x2 hx2O).1)
          (fun h => hx2m3 ((hu0_mod3 x2).mp h)) (hu0_gcd x2 (hOprop x2 hx2O).2)
      have hz_out : z0.val ∈ H3R1H1R1H1R1H1.outList :=
        H3R1H1R1H1R1H1.mem_outList z0.val z0.val_lt (by rw [hu0_mod2]; exact (hOprop x3 hx3O).1)
          (fun h => hx3m3 ((hu0_mod3 x3).mp h)) (hu0_gcd x3 (hOprop x3 hx3O).2)
      have hyd : y0.val ≠ d := fun h => hx12 (hu0_inj (hu0x1.trans (ZMod.val_injective 210 (by rw [ZMod.val_natCast_of_lt hd_lt]; exact h.symm))))
      have hzd : z0.val ≠ d := fun h => hx13 (hu0_inj (hu0x1.trans (ZMod.val_injective 210 (by rw [ZMod.val_natCast_of_lt hd_lt]; exact h.symm))))
      have hyz_ne : y0.val ≠ z0.val := fun h => hx23 (hu0_inj (ZMod.val_injective 210 h))
      by_cases hlt : y0.val < z0.val
      · exact ⟨y0, z0, hlt, hyB1, hzB1, hy_out, hz_out, hyd, hzd⟩
      · exact ⟨z0, y0, by omega, hzB1, hyB1, hz_out, hy_out, hzd, hyd⟩
    rcases hyz_ord with ⟨y, z, hyz_lt, hyB1, hzB1, hy_out, hz_out, hyd, hzd⟩
    have hd_in_o3 : ∃ ws, (d, ws) ∈ H3R1H1R1H1R1H1.out3Rows := by
      have hkeys : d ∈ H3R1H1R1H1R1H1.out3Rows.map Prod.fst := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
        rcases hd_mem with rfl | rfl | rfl <;> decide
      rcases List.mem_map.mp hkeys with ⟨⟨k, ws⟩, hmem, hk⟩
      dsimp only at hk; subst hk; exact ⟨ws, hmem⟩
    rcases hd_in_o3 with ⟨o3ws, ho3ws_in⟩
    have ho3_ok := (List.all_eq_true.mp H3R1H1R1H1R1H1.out3_ok) (d, o3ws) ho3ws_in
    dsimp only at ho3_ok
    rw [Option.isSome_iff_exists] at ho3_ok
    rcases ho3_ok with ⟨st', hst'⟩
    obtain ⟨code, hcode⟩ := H3R1H1R1H1R1H1.checkOut3Outer_mem d H3R1H1R1H1R1H1.outList H3R1H1R1H1R1H1.outList_sorted (0, 0, o3ws) st' hst' y.val hy_out z.val hz_out hyz_lt hyd hzd
    dsimp only [H3R1H1R1H1R1H1.checkOut3One] at hcode
    have hy_odd : y.val % 2 = 1 := by
      have := (List.mem_filter.mp hy_out).1; dsimp only [H3R1H1R1H1R1H1.allOdds] at this
      rw [List.mem_filter] at this; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2.1
    have hz_odd : z.val % 2 = 1 := by
      have := (List.mem_filter.mp hz_out).1; dsimp only [H3R1H1R1H1R1H1.allOdds] at this
      rw [List.mem_filter] at this; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2.1
    split_ifs at hcode with hodd_code
    · have hnd4 : [0, d, y.val, z.val].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨by omega, by omega, by omega⟩, ⟨hyd.symm, hzd.symm⟩, by omega, by simp⟩
      have hlt4 : ∀ v ∈ [0, d, y.val, z.val], v < 210 := by
        intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl; omega; exact hd_lt; exact y.val_lt; exact z.val_lt
      have hm4 : ∀ v ∈ [0, d, y.val, z.val], (v : ZMod 210) ∈ B1 := by
        intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · simpa using h0B1
        · exact hdB1
        · simpa only [ZMod.natCast_zmod_val] using hyB1
        · simpa only [ZMod.natCast_zmod_val] using hzB1
      exact H3R1H1R1H1R1H1.checkColl210_sound B1 hnc1 _ _ hnd4 hlt4 hm4 hcode
    · cases hu1g : H3R1H1R1H1R1H1.units210[code / 2]? with
      | none => rw [hu1g] at hcode; dsimp only at hcode; exact absurd hcode (by simp)
      | some u1N =>
        rw [hu1g] at hcode; dsimp only at hcode
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcode
        have hu1_unit : IsUnit (u1N : ZMod 210) := (ZMod.isUnit_iff_coprime u1N 210).mpr hcode.1
        let u1 : (ZMod 210)ˣ := hu1_unit.unit
        have hu1_coe : (u1 : ZMod 210) = (u1N : ZMod 210) := IsUnit.unit_spec hu1_unit
        rcases unit_inv u1 with ⟨hu1_inj, hu1_mod2, hu1_mod3, _⟩
        let B2 := B1.image (fun x => (u1 : ZMod 210) * x)
        have hnc2 : ¬ H3R1H1R1H1R1H1.Coll2 B2 := fun hc =>
          hnc1 (H3R1H1R1H1R1H1.coll2_of_affine u1 0 (by simpa only [B2, sub_zero] using hc))
        let imgL := H3R1H1R1H1R1H1.sortList [(u1N * d) % 210, (u1N * y.val) % 210, (u1N * z.val) % 210]
        have himgL_len : imgL.length = 3 := by rw [H3R1H1R1H1R1H1.length_sortList]; rfl
        rcases List.length_eq_three.mp himgL_len with ⟨k1, k2, k3, hk_eq⟩
        have hsort3_eq : H3R1H1R1H1R1H1.sort3 ((u1N * d) % 210) ((u1N * y.val) % 210) ((u1N * z.val) % 210) = (k1, k2, k3) := by
          dsimp only [H3R1H1R1H1R1H1.sort3]
          rw [show H3R1H1R1H1R1H1.sortList [(u1N * d) % 210, (u1N * y.val) % 210, (u1N * z.val) % 210] = imgL from rfl, hk_eq]
        have hk_in : (k1, k2, k3) ∈ H3R1H1R1H1R1H1.c2Keys := by rw [← hsort3_eq]; exact hcode.2
        dsimp only [H3R1H1R1H1R1H1.c2Keys] at hk_in
        rw [List.mem_flatMap] at hk_in; rcases hk_in with ⟨ch, hch_in, hmap_in⟩
        rw [List.mem_map] at hmap_in; rcases hmap_in with ⟨r, hr_in, hr_eq⟩
        have hr_ok := H3R1H1R1H1R1H1.checkC2List_mem ch (H3R1H1R1H1R1H1.allC2Chunks_ok ch hch_in) r hr_in
        rcases r with ⟨rk1, rk2, rk3, rws⟩
        dsimp only at hr_eq
        have hr1 : rk1 = k1 := congrArg Prod.fst hr_eq
        have hr2 : rk2 = k2 := congrArg (fun p => p.2.1) hr_eq
        have hr3 : rk3 = k3 := congrArg (fun p => p.2.2) hr_eq
        subst rk1; subst rk2; subst rk3
        dsimp only [H3R1H1R1H1R1H1.checkC2One] at hr_ok
        have hnd3_raw : [(u1N * d) % 210, (u1N * y.val) % 210, (u1N * z.val) % 210].Nodup := by
          have hnd_src : [d, y.val, z.val].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨⟨hyd.symm, hzd.symm⟩, by omega, by simp⟩
          change ([d, y.val, z.val].map (fun v => (u1N * v) % 210)).Nodup
          refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd_src
          have halt : a < 210 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl; exact hd_lt; exact y.val_lt; exact z.val_lt
          have hblt : b < 210 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl; exact hd_lt; exact y.val_lt; exact z.val_lt
          have h1 : (((u1N * a) % 210 : Nat) : ZMod 210) = (u1 : ZMod 210) * (a : ZMod 210) := by rw [ZMod.natCast_mod, Nat.cast_mul, hu1_coe]
          have h2 : (((u1N * b) % 210 : Nat) : ZMod 210) = (u1 : ZMod 210) * (b : ZMod 210) := by rw [ZMod.natCast_mod, Nat.cast_mul, hu1_coe]
          have := congrArg ZMod.val (hu1_inj (h1.symm.trans (by rw [hab]; exact h2)))
          rwa [ZMod.val_natCast_of_lt halt, ZMod.val_natCast_of_lt hblt] at this
        have hk_nd : [k1, k2, k3].Nodup := by rw [← hk_eq]; exact H3R1H1R1H1R1H1.nodup_sortList _ hnd3_raw
        have hk_prop : ∀ v ∈ [k1, k2, k3], v < 210 ∧ v % 2 = 1 ∧ v % 3 ≠ 0 ∧ (v : ZMod 210) ∈ B2 := by
          intro v hv; rw [← hk_eq, H3R1H1R1H1R1H1.mem_sortList] at hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · have hcast : (((u1N * d) % 210 : Nat) : ZMod 210) = (u1 : ZMod 210) * (d : ZMod 210) := by rw [ZMod.natCast_mod, Nat.cast_mul, hu1_coe]
            have hval : (u1N * d) % 210 = ((u1 : ZMod 210) * (d : ZMod 210)).val := by rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]
            have hdm3 : d % 3 ≠ 0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
            refine ⟨Nat.mod_lt _ (by decide), by rw [hval, hu1_mod2, ZMod.val_natCast_of_lt hd_lt]; exact hd_odd,
              by rw [hval]; intro h0; exact hdm3 (by rw [← ZMod.val_natCast_of_lt hd_lt]; exact (hu1_mod3 _).mp h0),
              by rw [hcast]; exact Finset.mem_image_of_mem _ hdB1⟩
          · have hcast : (((u1N * y.val) % 210 : Nat) : ZMod 210) = (u1 : ZMod 210) * y := by rw [ZMod.natCast_mod, Nat.cast_mul, hu1_coe, ZMod.natCast_zmod_val]
            have hval : (u1N * y.val) % 210 = ((u1 : ZMod 210) * y).val := by rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]
            have hym3 : y.val % 3 ≠ 0 := by have := (List.mem_filter.mp hy_out).2; simpa using this
            refine ⟨Nat.mod_lt _ (by decide), by rw [hval, hu1_mod2]; exact hy_odd,
              by rw [hval]; intro h0; exact hym3 ((hu1_mod3 y).mp h0),
              by rw [hcast]; exact Finset.mem_image_of_mem _ hyB1⟩
          · have hcast : (((u1N * z.val) % 210 : Nat) : ZMod 210) = (u1 : ZMod 210) * z := by rw [ZMod.natCast_mod, Nat.cast_mul, hu1_coe, ZMod.natCast_zmod_val]
            have hval : (u1N * z.val) % 210 = ((u1 : ZMod 210) * z).val := by rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]
            have hzm3 : z.val % 3 ≠ 0 := by have := (List.mem_filter.mp hz_out).2; simpa using this
            refine ⟨Nat.mod_lt _ (by decide), by rw [hval, hu1_mod2]; exact hz_odd,
              by rw [hval]; intro h0; exact hzm3 ((hu1_mod3 z).mp h0),
              by rw [hcast]; exact Finset.mem_image_of_mem _ hzB1⟩
        let O0_img := O0.image (fun x => (u1 : ZMod 210) * ((u0 : ZMod 210) * x))
        have hcomp_inj : Function.Injective (fun x : ZMod 210 => (u1 : ZMod 210) * ((u0 : ZMod 210) * x)) := fun a b h => hu0_inj (hu1_inj h)
        have hO0i_card : O0_img.card = 4 := (Finset.card_image_of_injective O0 hcomp_inj).trans hO0_4
        let X := (O0_img.image ZMod.val).toList
        have hXnd : X.Nodup := Finset.nodup_toList _
        have hXlen : X.length = 4 := by rw [Finset.length_toList, Finset.card_image_of_injective O0_img (ZMod.val_injective 210), hO0i_card]
        have hXprop : ∀ x ∈ X, x ∈ H3R1H1R1H1R1H1.o3List ∧ x ∉ [0, k1, k2, k3] ∧ x < 210 ∧ (x : ZMod 210) ∈ B2 := by
          intro x hx; rw [Finset.mem_toList, Finset.mem_image] at hx; rcases hx with ⟨w, hw, rfl⟩
          rcases Finset.mem_image.mp hw with ⟨w0, hw0, rfl⟩
          have hw0O := (Finset.mem_filter.mp hw0).1; have hw0m3 := (Finset.mem_filter.mp hw0).2
          have hw_odd : ((u1 : ZMod 210) * ((u0 : ZMod 210) * w0)).val % 2 = 1 := by rw [hu1_mod2, hu0_mod2]; exact (hOprop w0 hw0O).1
          have hw_m3 : ((u1 : ZMod 210) * ((u0 : ZMod 210) * w0)).val % 3 = 0 := (hu1_mod3 _).mpr ((hu0_mod3 _).mpr hw0m3)
          have hnot : ((u1 : ZMod 210) * ((u0 : ZMod 210) * w0)).val ∉ [0, k1, k2, k3] := by
            intro hm; rcases List.mem_cons.mp hm with h0 | hk'
            · omega
            · exact (hk_prop _ hk').2.2.1 hw_m3
          refine ⟨H3R1H1R1H1R1H1.mem_o3List _ (ZMod.val_lt _) hw_odd hw_m3, hnot, ZMod.val_lt _, ?_⟩
          rw [ZMod.natCast_zmod_val]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hw0O))
        have hBnd : [0, k1, k2, k3].Nodup := List.nodup_cons.mpr ⟨fun h0 => by have := (hk_prop 0 h0).2.1; omega, hk_nd⟩
        have hBlt : ∀ v ∈ [0, k1, k2, k3], v < 210 := fun v hv => by rcases List.mem_cons.mp hv with rfl | hv'; omega; exact (hk_prop v hv').1
        have hBmem : ∀ v ∈ [0, k1, k2, k3], (v : ZMod 210) ∈ B2 := fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact Finset.mem_image.mpr ⟨0, h0B1, mul_zero _⟩
          · exact (hk_prop v hv').2.2.2
        exact H3R1H1R1H1R1H1.checkRoot_sound B2 hnc2 [0, k1, k2, k3] 4 H3R1H1R1H1R1H1.o3List rws hr_ok hBnd hBlt hBmem X hXnd hXlen hXprop
  · -- Case 3: 4 <= |Oout|
    obtain ⟨S4, hS4sub, hS4card⟩ := Finset.exists_subset_card_eq hout4
    have hS4O : S4 ⊆ O := fun x hx => (Finset.mem_filter.mp (hS4sub hx)).1
    obtain ⟨x4, hx4S4⟩ := Finset.card_pos.mp (by omega : 0 < S4.card)
    have hS3card : (S4.erase x4).card = 3 := by rw [Finset.card_erase_of_mem hx4S4, hS4card]
    obtain ⟨x1, x2, x3, hx12, hx13, hx23, hS3eq⟩ := Finset.card_eq_three.mp hS3card
    have hx1_er : x1 ∈ S4.erase x4 := by rw [hS3eq]; simp
    have hx2_er : x2 ∈ S4.erase x4 := by rw [hS3eq]; simp
    have hx3_er : x3 ∈ S4.erase x4 := by rw [hS3eq]; simp
    have hx14 : x1 ≠ x4 := (Finset.mem_erase.mp hx1_er).1
    have hx24 : x2 ≠ x4 := (Finset.mem_erase.mp hx2_er).1
    have hx34 : x3 ≠ x4 := (Finset.mem_erase.mp hx3_er).1
    have hx1_in := hS4sub (Finset.mem_erase.mp hx1_er).2
    have hx2_in := hS4sub (Finset.mem_erase.mp hx2_er).2
    have hx3_in := hS4sub (Finset.mem_erase.mp hx3_er).2
    have hx4_in := hS4sub hx4S4
    have hx1O := (Finset.mem_filter.mp hx1_in).1; have hx1m3 := (Finset.mem_filter.mp hx1_in).2
    have hx2O := (Finset.mem_filter.mp hx2_in).1; have hx2m3 := (Finset.mem_filter.mp hx2_in).2
    have hx3O := (Finset.mem_filter.mp hx3_in).1; have hx3m3 := (Finset.mem_filter.mp hx3_in).2
    have hx4O := (Finset.mem_filter.mp hx4_in).1; have hx4m3 := (Finset.mem_filter.mp hx4_in).2
    obtain ⟨u0, d, hd_mem, hu0x1⟩ := H3R1H1R1H1R1H1.unit_scale_odd_out x1 (hOprop x1 hx1O).1 hx1m3 (hOprop x1 hx1O).2
    rcases unit_inv u0 with ⟨hu0_inj, hu0_mod2, hu0_mod3, hu0_gcd⟩
    let B1 := B0.image (fun x => (u0 : ZMod 210) * x)
    have hnc1 : ¬ H3R1H1R1H1R1H1.Coll2 B1 := fun hc =>
      hnc0 (H3R1H1R1H1R1H1.coll2_of_affine u0 0 (by simpa only [B1, sub_zero] using hc))
    have hd_lt : d < 210 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
    have hd_odd : d % 2 = 1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
    have h0B1 : (0 : ZMod 210) ∈ B1 := Finset.mem_image.mpr ⟨0, h0B0, mul_zero _⟩
    have hdB1 : (d : ZMod 210) ∈ B1 := Finset.mem_image.mpr ⟨x1, Finset.mem_insert_of_mem hx1O, hu0x1⟩
    let y0 : ZMod 210 := (u0 : ZMod 210) * x2
    let z0 : ZMod 210 := (u0 : ZMod 210) * x3
    let w0 : ZMod 210 := (u0 : ZMod 210) * x4
    have hyz_ord : ∃ y z : ZMod 210, y.val < z.val ∧ (y = y0 ∧ z = z0 ∨ y = z0 ∧ z = y0) ∧
        y ∈ B1 ∧ z ∈ B1 ∧ y.val ∈ H3R1H1R1H1R1H1.outList ∧ z.val ∈ H3R1H1R1H1R1H1.outList ∧ y.val ≠ d ∧ z.val ≠ d := by
      have hyB1 : y0 ∈ B1 := Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx2O)
      have hzB1 : z0 ∈ B1 := Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx3O)
      have hy_out : y0.val ∈ H3R1H1R1H1R1H1.outList :=
        H3R1H1R1H1R1H1.mem_outList y0.val y0.val_lt (by rw [hu0_mod2]; exact (hOprop x2 hx2O).1)
          (fun h => hx2m3 ((hu0_mod3 x2).mp h)) (hu0_gcd x2 (hOprop x2 hx2O).2)
      have hz_out : z0.val ∈ H3R1H1R1H1R1H1.outList :=
        H3R1H1R1H1R1H1.mem_outList z0.val z0.val_lt (by rw [hu0_mod2]; exact (hOprop x3 hx3O).1)
          (fun h => hx3m3 ((hu0_mod3 x3).mp h)) (hu0_gcd x3 (hOprop x3 hx3O).2)
      have hyd : y0.val ≠ d := fun h => hx12 (hu0_inj (hu0x1.trans (ZMod.val_injective 210 (by rw [ZMod.val_natCast_of_lt hd_lt]; exact h.symm))))
      have hzd : z0.val ≠ d := fun h => hx13 (hu0_inj (hu0x1.trans (ZMod.val_injective 210 (by rw [ZMod.val_natCast_of_lt hd_lt]; exact h.symm))))
      have hyz_ne : y0.val ≠ z0.val := fun h => hx23 (hu0_inj (ZMod.val_injective 210 h))
      by_cases hlt : y0.val < z0.val
      · exact ⟨y0, z0, hlt, Or.inl ⟨rfl, rfl⟩, hyB1, hzB1, hy_out, hz_out, hyd, hzd⟩
      · exact ⟨z0, y0, by omega, Or.inr ⟨rfl, rfl⟩, hzB1, hyB1, hz_out, hy_out, hzd, hyd⟩
    rcases hyz_ord with ⟨y, z, hyz_lt, hyz_id, hyB1, hzB1, hy_out, hz_out, hyd, hzd⟩
    have hw0_ned : w0 ≠ (d : ZMod 210) := fun h => hx14 (hu0_inj (hu0x1.trans h.symm))
    have hw0_ney : w0 ≠ y := fun h => by rcases hyz_id with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hx24 (hu0_inj h.symm); exact hx34 (hu0_inj h.symm)
    have hw0_nez : w0 ≠ z := fun h => by rcases hyz_id with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hx34 (hu0_inj h.symm); exact hx24 (hu0_inj h.symm)
    have hd_in_o3 : ∃ ws, (d, ws) ∈ H3R1H1R1H1R1H1.out3Rows := by
      have hkeys : d ∈ H3R1H1R1H1R1H1.out3Rows.map Prod.fst := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
        rcases hd_mem with rfl | rfl | rfl <;> decide
      rcases List.mem_map.mp hkeys with ⟨⟨k, ws⟩, hmem, hk⟩
      dsimp only at hk; subst hk; exact ⟨ws, hmem⟩
    rcases hd_in_o3 with ⟨o3ws, ho3ws_in⟩
    have ho3_ok := (List.all_eq_true.mp H3R1H1R1H1R1H1.out3_ok) (d, o3ws) ho3ws_in
    dsimp only at ho3_ok; rw [Option.isSome_iff_exists] at ho3_ok; rcases ho3_ok with ⟨st', hst'⟩
    obtain ⟨code, hcode⟩ := H3R1H1R1H1R1H1.checkOut3Outer_mem d H3R1H1R1H1R1H1.outList H3R1H1R1H1R1H1.outList_sorted (0, 0, o3ws) st' hst' y.val hy_out z.val hz_out hyz_lt hyd hzd
    dsimp only [H3R1H1R1H1R1H1.checkOut3One] at hcode
    have hy_odd : y.val % 2 = 1 := by
      have := (List.mem_filter.mp hy_out).1; dsimp only [H3R1H1R1H1R1H1.allOdds] at this
      rw [List.mem_filter] at this; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2.1
    have hz_odd : z.val % 2 = 1 := by
      have := (List.mem_filter.mp hz_out).1; dsimp only [H3R1H1R1H1R1H1.allOdds] at this
      rw [List.mem_filter] at this; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2.1
    split_ifs at hcode with hodd_code
    · have hnd4 : [0, d, y.val, z.val].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨by omega, by omega, by omega⟩, ⟨hyd.symm, hzd.symm⟩, by omega, by simp⟩
      have hlt4 : ∀ v ∈ [0, d, y.val, z.val], v < 210 := by
        intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl; omega; exact hd_lt; exact y.val_lt; exact z.val_lt
      have hm4 : ∀ v ∈ [0, d, y.val, z.val], (v : ZMod 210) ∈ B1 := by
        intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · simpa using h0B1
        · exact hdB1
        · simpa only [ZMod.natCast_zmod_val] using hyB1
        · simpa only [ZMod.natCast_zmod_val] using hzB1
      exact H3R1H1R1H1R1H1.checkColl210_sound B1 hnc1 _ _ hnd4 hlt4 hm4 hcode
    · cases hu1g : H3R1H1R1H1R1H1.units210[code / 2]? with
      | none => rw [hu1g] at hcode; dsimp only at hcode; exact absurd hcode (by simp)
      | some u1N =>
        rw [hu1g] at hcode; dsimp only at hcode
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcode
        have hu1_unit : IsUnit (u1N : ZMod 210) := (ZMod.isUnit_iff_coprime u1N 210).mpr hcode.1
        let u1 : (ZMod 210)ˣ := hu1_unit.unit
        have hu1_coe : (u1 : ZMod 210) = (u1N : ZMod 210) := IsUnit.unit_spec hu1_unit
        rcases unit_inv u1 with ⟨hu1_inj, hu1_mod2, hu1_mod3, hu1_gcd⟩
        let B2 := B1.image (fun x => (u1 : ZMod 210) * x)
        have hnc2 : ¬ H3R1H1R1H1R1H1.Coll2 B2 := fun hc =>
          hnc1 (H3R1H1R1H1R1H1.coll2_of_affine u1 0 (by simpa only [B2, sub_zero] using hc))
        let imgL := H3R1H1R1H1R1H1.sortList [(u1N * d) % 210, (u1N * y.val) % 210, (u1N * z.val) % 210]
        have himgL_len : imgL.length = 3 := by rw [H3R1H1R1H1R1H1.length_sortList]; rfl
        rcases List.length_eq_three.mp himgL_len with ⟨k1, k2, k3, hk_eq⟩
        have hsort3_eq : H3R1H1R1H1R1H1.sort3 ((u1N * d) % 210) ((u1N * y.val) % 210) ((u1N * z.val) % 210) = (k1, k2, k3) := by
          dsimp only [H3R1H1R1H1R1H1.sort3]
          rw [show H3R1H1R1H1R1H1.sortList [(u1N * d) % 210, (u1N * y.val) % 210, (u1N * z.val) % 210] = imgL from rfl, hk_eq]
        have hk_in : (k1, k2, k3) ∈ H3R1H1R1H1R1H1.c2Keys := by rw [← hsort3_eq]; exact hcode.2
        -- Step 3: map {k1, k2, k3, u1 * w0} using out4Rows!
        rw [H3R1H1R1H1R1H1.c2Keys_eq_out4, List.mem_map] at hk_in
        rcases hk_in with ⟨r4, hr4_in, hr4_eq⟩
        have hr4_ok := (List.all_eq_true.mp H3R1H1R1H1R1H1.out4_ok) r4 hr4_in
        rcases r4 with ⟨rk1, rk2, rk3, rw4⟩
        dsimp only at hr4_eq
        have hr1 : rk1 = k1 := congrArg Prod.fst hr4_eq
        have hr2 : rk2 = k2 := congrArg (fun p => p.2.1) hr4_eq
        have hr3 : rk3 = k3 := congrArg (fun p => p.2.2) hr4_eq
        subst rk1; subst rk2; subst rk3
        dsimp only at hr4_ok
        let w1 : ZMod 210 := (u1 : ZMod 210) * w0
        have hw1_out : w1.val ∈ H3R1H1R1H1R1H1.outList :=
          H3R1H1R1H1R1H1.mem_outList w1.val w1.val_lt (by rw [hu1_mod2, hu0_mod2]; exact (hOprop x4 hx4O).1)
            (fun h => hx4m3 ((hu0_mod3 x4).mp ((hu1_mod3 w0).mp h))) (hu1_gcd w0 (hu0_gcd x4 (hOprop x4 hx4O).2))
        have hw1B2 : w1 ∈ B2 := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx4O))
        have hnd3_raw : [(u1N * d) % 210, (u1N * y.val) % 210, (u1N * z.val) % 210].Nodup := by
          have hnd_src : [d, y.val, z.val].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨⟨hyd.symm, hzd.symm⟩, by omega, by simp⟩
          change ([d, y.val, z.val].map (fun v => (u1N * v) % 210)).Nodup
          refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd_src
          have halt : a < 210 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl; exact hd_lt; exact y.val_lt; exact z.val_lt
          have hblt : b < 210 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl; exact hd_lt; exact y.val_lt; exact z.val_lt
          have h1 : (((u1N * a) % 210 : Nat) : ZMod 210) = (u1 : ZMod 210) * (a : ZMod 210) := by rw [ZMod.natCast_mod, Nat.cast_mul, hu1_coe]
          have h2 : (((u1N * b) % 210 : Nat) : ZMod 210) = (u1 : ZMod 210) * (b : ZMod 210) := by rw [ZMod.natCast_mod, Nat.cast_mul, hu1_coe]
          have := congrArg ZMod.val (hu1_inj (h1.symm.trans (by rw [hab]; exact h2)))
          rwa [ZMod.val_natCast_of_lt halt, ZMod.val_natCast_of_lt hblt] at this
        have hk_nd : [k1, k2, k3].Nodup := by rw [← hk_eq]; exact H3R1H1R1H1R1H1.nodup_sortList _ hnd3_raw
        have hk_prop : ∀ v ∈ [k1, k2, k3], v < 210 ∧ v % 2 = 1 ∧ (v : ZMod 210) ∈ B2 ∧
            ((v : ZMod 210) = (u1 : ZMod 210) * (d : ZMod 210) ∨ (v : ZMod 210) = (u1 : ZMod 210) * y ∨ (v : ZMod 210) = (u1 : ZMod 210) * z) := by
          intro v hv; rw [← hk_eq, H3R1H1R1H1R1H1.mem_sortList] at hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · have hcast : (((u1N * d) % 210 : Nat) : ZMod 210) = (u1 : ZMod 210) * (d : ZMod 210) := by rw [ZMod.natCast_mod, Nat.cast_mul, hu1_coe]
            have hval : (u1N * d) % 210 = ((u1 : ZMod 210) * (d : ZMod 210)).val := by rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]
            exact ⟨Nat.mod_lt _ (by decide), by rw [hval, hu1_mod2, ZMod.val_natCast_of_lt hd_lt]; exact hd_odd,
              by rw [hcast]; exact Finset.mem_image_of_mem _ hdB1, Or.inl hcast⟩
          · have hcast : (((u1N * y.val) % 210 : Nat) : ZMod 210) = (u1 : ZMod 210) * y := by rw [ZMod.natCast_mod, Nat.cast_mul, hu1_coe, ZMod.natCast_zmod_val]
            have hval : (u1N * y.val) % 210 = ((u1 : ZMod 210) * y).val := by rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]
            exact ⟨Nat.mod_lt _ (by decide), by rw [hval, hu1_mod2]; exact hy_odd,
              by rw [hcast]; exact Finset.mem_image_of_mem _ hyB1, Or.inr (Or.inl hcast)⟩
          · have hcast : (((u1N * z.val) % 210 : Nat) : ZMod 210) = (u1 : ZMod 210) * z := by rw [ZMod.natCast_mod, Nat.cast_mul, hu1_coe, ZMod.natCast_zmod_val]
            have hval : (u1N * z.val) % 210 = ((u1 : ZMod 210) * z).val := by rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]
            exact ⟨Nat.mod_lt _ (by decide), by rw [hval, hu1_mod2]; exact hz_odd,
              by rw [hcast]; exact Finset.mem_image_of_mem _ hzB1, Or.inr (Or.inr hcast)⟩
        have hw1_notk : ∀ v ∈ [k1, k2, k3], w1.val ≠ v := fun v hv heq => by
          have hvlt := (hk_prop v hv).1
          have hcast : w1 = (v : ZMod 210) := ZMod.val_injective 210 (by rw [ZMod.val_natCast_of_lt hvlt]; exact heq)
          rcases (hk_prop v hv).2.2.2 with h | h | h
          · exact hw0_ned (hu1_inj (hcast.trans h))
          · exact hw0_ney (hu1_inj (hcast.trans h))
          · exact hw0_nez (hu1_inj (hcast.trans h))
        obtain ⟨code4, hcode4⟩ := H3R1H1R1H1R1H1.checkOut4Loop_mem k1 k2 k3 H3R1H1R1H1R1H1.outList rw4 hr4_ok w1.val hw1_out
          (hw1_notk k1 (by simp)) (hw1_notk k2 (by simp)) (hw1_notk k3 (by simp))
        dsimp only [H3R1H1R1H1R1H1.checkOut4One] at hcode4
        have hw1_odd : w1.val % 2 = 1 := by rw [hu1_mod2, hu0_mod2]; exact (hOprop x4 hx4O).1
        split_ifs at hcode4 with hodd_c4
        · have hnd5 : [0, k1, k2, k3, w1.val].Nodup := by
            have hnd4 : [k1, k2, k3, w1.val].Nodup := by
              change ([k1, k2, k3] ++ [w1.val]).Nodup
              rw [List.nodup_append]
              exact ⟨hk_nd, List.nodup_singleton _, fun a ha b hb hab => by rw [List.mem_singleton] at hb; subst hb; exact hw1_notk a ha hab.symm⟩
            exact List.nodup_cons.mpr ⟨fun h0 => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
              rcases h0 with h | h | h | h
              · have := (hk_prop k1 (by simp)).2.1; omega
              · have := (hk_prop k2 (by simp)).2.1; omega
              · have := (hk_prop k3 (by simp)).2.1; omega
              · omega, hnd4⟩
          have hlt5 : ∀ v ∈ [0, k1, k2, k3, w1.val], v < 210 := fun v hv => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · omega
            · exact (hk_prop _ (by simp)).1
            · exact (hk_prop _ (by simp)).1
            · exact (hk_prop _ (by simp)).1
            · exact w1.val_lt
          have hm5 : ∀ v ∈ [0, k1, k2, k3, w1.val], (v : ZMod 210) ∈ B2 := fun v hv => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_image.mpr ⟨0, h0B1, mul_zero _⟩
            · exact (hk_prop _ (by simp)).2.2.1
            · exact (hk_prop _ (by simp)).2.2.1
            · exact (hk_prop _ (by simp)).2.2.1
            · simpa only [ZMod.natCast_zmod_val] using hw1B2
          exact H3R1H1R1H1R1H1.checkColl210_sound B2 hnc2 _ _ hnd5 hlt5 hm5 hcode4
        · cases hu2g : H3R1H1R1H1R1H1.units210[code4 / 2]? with
          | none => rw [hu2g] at hcode4; dsimp only at hcode4; exact absurd hcode4 (by simp)
          | some u2N =>
            rw [hu2g] at hcode4; dsimp only at hcode4
            simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcode4
            have hu2_unit : IsUnit (u2N : ZMod 210) := (ZMod.isUnit_iff_coprime u2N 210).mpr hcode4.1
            let u2 : (ZMod 210)ˣ := hu2_unit.unit
            have hu2_coe : (u2 : ZMod 210) = (u2N : ZMod 210) := IsUnit.unit_spec hu2_unit
            rcases unit_inv u2 with ⟨hu2_inj, hu2_mod2, _, hu2_gcd⟩
            let B3 := B2.image (fun x => (u2 : ZMod 210) * x)
            have hnc3 : ¬ H3R1H1R1H1R1H1.Coll2 B3 := fun hc =>
              hnc2 (H3R1H1R1H1R1H1.coll2_of_affine u2 0 (by simpa only [B3, sub_zero] using hc))
            let img4 := H3R1H1R1H1R1H1.sortList [(u2N * k1) % 210, (u2N * k2) % 210, (u2N * k3) % 210, (u2N * w1.val) % 210]
            have himg4_len : img4.length = 4 := by rw [H3R1H1R1H1R1H1.length_sortList]; rfl
            rcases List.length_eq_four.mp himg4_len with ⟨m1, m2, m3, m4, hm_eq⟩
            have hsort4_eq : H3R1H1R1H1R1H1.sort4 ((u2N * k1) % 210) ((u2N * k2) % 210) ((u2N * k3) % 210) ((u2N * w1.val) % 210) = (m1, m2, m3, m4) := by
              dsimp only [H3R1H1R1H1R1H1.sort4]
              rw [show H3R1H1R1H1R1H1.sortList [(u2N * k1) % 210, (u2N * k2) % 210, (u2N * k3) % 210, (u2N * w1.val) % 210] = img4 from rfl, hm_eq]
            have hm_in : (m1, m2, m3, m4) ∈ H3R1H1R1H1R1H1.c3Keys := by rw [← hsort4_eq]; exact hcode4.2
            dsimp only [H3R1H1R1H1R1H1.c3Keys] at hm_in
            rw [List.mem_flatMap] at hm_in; rcases hm_in with ⟨ch, hch_in, hmap_in⟩
            rw [List.mem_map] at hmap_in; rcases hmap_in with ⟨r, hr_in, hr_eq⟩
            have hr_ok := H3R1H1R1H1R1H1.checkC3List_mem ch (H3R1H1R1H1R1H1.allC3Chunks_ok ch hch_in) r hr_in
            rcases r with ⟨rm1, rm2, rm3, rm4, rws⟩
            dsimp only at hr_eq
            have hrm1 : rm1 = m1 := congrArg Prod.fst hr_eq
            have hrm2 : rm2 = m2 := congrArg (fun p => p.2.1) hr_eq
            have hrm3 : rm3 = m3 := congrArg (fun p => p.2.2.1) hr_eq
            have hrm4 : rm4 = m4 := congrArg (fun p => p.2.2.2) hr_eq
            subst rm1; subst rm2; subst rm3; subst rm4
            dsimp only [H3R1H1R1H1R1H1.checkC3One] at hr_ok
            let gmap : ZMod 210 → ZMod 210 := fun x => (u2 : ZMod 210) * ((u1 : ZMod 210) * ((u0 : ZMod 210) * x))
            have hg_inj : Function.Injective gmap := fun a b h => hu0_inj (hu1_inj (hu2_inj h))
            have hS4_mem : ∀ x, x ∈ S4 ↔ x = x1 ∨ x = x2 ∨ x = x3 ∨ x = x4 := fun x => by
              have h1 := Finset.insert_erase hx4S4
              rw [hS3eq] at h1
              rw [← h1]; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
            have hnd4_src : [k1, k2, k3, w1.val].Nodup := by
              change ([k1, k2, k3] ++ [w1.val]).Nodup; rw [List.nodup_append]
              exact ⟨hk_nd, List.nodup_singleton _, fun a ha b hb hab => by rw [List.mem_singleton] at hb; subst hb; exact hw1_notk a ha hab.symm⟩
            have hnd4_raw : [(u2N * k1) % 210, (u2N * k2) % 210, (u2N * k3) % 210, (u2N * w1.val) % 210].Nodup := by
              change ([k1, k2, k3, w1.val].map (fun v => (u2N * v) % 210)).Nodup
              refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd4_src
              have halt : a < 210 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl | rfl | rfl; exact (hk_prop _ (by simp)).1; exact (hk_prop _ (by simp)).1; exact (hk_prop _ (by simp)).1; exact w1.val_lt
              have hblt : b < 210 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl | rfl | rfl; exact (hk_prop _ (by simp)).1; exact (hk_prop _ (by simp)).1; exact (hk_prop _ (by simp)).1; exact w1.val_lt
              have h1 : (((u2N * a) % 210 : Nat) : ZMod 210) = (u2 : ZMod 210) * (a : ZMod 210) := by rw [ZMod.natCast_mod, Nat.cast_mul, hu2_coe]
              have h2 : (((u2N * b) % 210 : Nat) : ZMod 210) = (u2 : ZMod 210) * (b : ZMod 210) := by rw [ZMod.natCast_mod, Nat.cast_mul, hu2_coe]
              have := congrArg ZMod.val (hu2_inj (h1.symm.trans (by rw [hab]; exact h2)))
              rwa [ZMod.val_natCast_of_lt halt, ZMod.val_natCast_of_lt hblt] at this
            have hm_nd : [m1, m2, m3, m4].Nodup := by rw [← hm_eq]; exact H3R1H1R1H1R1H1.nodup_sortList _ hnd4_raw
            have hm_prop : ∀ v ∈ [m1, m2, m3, m4], v < 210 ∧ v % 2 = 1 ∧ (v : ZMod 210) ∈ S4.image gmap := by
              intro v hv; rw [← hm_eq, H3R1H1R1H1R1H1.mem_sortList] at hv
              have hfrom_k : ∀ k ∈ [k1, k2, k3], ((u2N * k) % 210) < 210 ∧ ((u2N * k) % 210) % 2 = 1 ∧ ((((u2N * k) % 210 : Nat) : ZMod 210) ∈ S4.image gmap) := by
                intro k hk
                have hcast : (((u2N * k) % 210 : Nat) : ZMod 210) = (u2 : ZMod 210) * (k : ZMod 210) := by rw [ZMod.natCast_mod, Nat.cast_mul, hu2_coe]
                have hval : (u2N * k) % 210 = ((u2 : ZMod 210) * (k : ZMod 210)).val := by rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]
                refine ⟨Nat.mod_lt _ (by decide), by rw [hval, hu2_mod2, ZMod.val_natCast_of_lt (hk_prop k hk).1]; exact (hk_prop k hk).2.1, ?_⟩
                rw [hcast]
                rcases (hk_prop k hk).2.2.2 with h | h | h
                · rw [h, ← hu0x1]; exact Finset.mem_image.mpr ⟨x1, (hS4_mem x1).mpr (Or.inl rfl), rfl⟩
                · rw [h]; rcases hyz_id with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact Finset.mem_image.mpr ⟨x2, (hS4_mem x2).mpr (Or.inr (Or.inl rfl)), rfl⟩
                  · exact Finset.mem_image.mpr ⟨x3, (hS4_mem x3).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
                · rw [h]; rcases hyz_id with ⟨_, rfl⟩ | ⟨_, rfl⟩
                  · exact Finset.mem_image.mpr ⟨x3, (hS4_mem x3).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
                  · exact Finset.mem_image.mpr ⟨x2, (hS4_mem x2).mpr (Or.inr (Or.inl rfl)), rfl⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact hfrom_k k1 (by simp)
              · exact hfrom_k k2 (by simp)
              · exact hfrom_k k3 (by simp)
              · have hcast : (((u2N * w1.val) % 210 : Nat) : ZMod 210) = gmap x4 := by
                  rw [ZMod.natCast_mod, Nat.cast_mul, ← hu2_coe, ZMod.natCast_zmod_val]
                have hval : (u2N * w1.val) % 210 = (gmap x4).val := by rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]
                exact ⟨Nat.mod_lt _ (by decide), by rw [hval]; dsimp [gmap]; rw [hu2_mod2, hu1_mod2, hu0_mod2]; exact (hOprop x4 hx4O).1,
                  by rw [hcast]; exact Finset.mem_image_of_mem gmap hx4S4⟩
            let Orem := (O \ S4).image gmap
            have hOrem_card : Orem.card = 3 := by
              rw [Finset.card_image_of_injective _ hg_inj, Finset.card_sdiff, Finset.inter_eq_left.mpr hS4O, hO7, hS4card]
            let X := (Orem.image ZMod.val).toList
            have hXnd : X.Nodup := Finset.nodup_toList _
            have hXlen : X.length = 3 := by rw [Finset.length_toList, Finset.card_image_of_injective Orem (ZMod.val_injective 210), hOrem_card]
            have hXprop : ∀ x ∈ X, x ∈ H3R1H1R1H1R1H1.allOdds.filter (fun y => y != m1 && y != m2 && y != m3 && y != m4) ∧
                x ∉ [0, m1, m2, m3, m4] ∧ x < 210 ∧ (x : ZMod 210) ∈ B3 := by
              intro x hx; rw [Finset.mem_toList, Finset.mem_image] at hx; rcases hx with ⟨y, hy, rfl⟩
              rcases Finset.mem_image.mp hy with ⟨v0, hv0, rfl⟩
              rw [Finset.mem_sdiff] at hv0
              have hg_odd : (gmap v0).val % 2 = 1 := by dsimp [gmap]; rw [hu2_mod2, hu1_mod2, hu0_mod2]; exact (hOprop v0 hv0.1).1
              have hg_gcd : (gmap v0).val.gcd 105 ≠ 1 := hu2_gcd _ (hu1_gcd _ (hu0_gcd v0 (hOprop v0 hv0.1).2))
              have hg_notm : ∀ m ∈ [m1, m2, m3, m4], (gmap v0).val ≠ m := fun m hm heq => by
                have hcast : gmap v0 = (m : ZMod 210) := ZMod.val_injective 210 (by rw [ZMod.val_natCast_of_lt (hm_prop m hm).1]; exact heq)
                have hmS4 := (hm_prop m hm).2.2
                rw [← hcast] at hmS4
                rcases Finset.mem_image.mp hmS4 with ⟨s, hs, hseq⟩
                exact hv0.2 ((hg_inj hseq) ▸ hs)
              have hin_f : (gmap v0).val ∈ H3R1H1R1H1R1H1.allOdds.filter (fun y => y != m1 && y != m2 && y != m3 && y != m4) := by
                rw [List.mem_filter]
                refine ⟨H3R1H1R1H1R1H1.mem_allOdds _ (ZMod.val_lt _) hg_odd (H3R1H1R1H1R1H1.nonUnit105_of_gcd105 hg_gcd), ?_⟩
                simp [hg_notm m1 (by simp), hg_notm m2 (by simp), hg_notm m3 (by simp), hg_notm m4 (by simp)]
              have hnot5 : (gmap v0).val ∉ [0, m1, m2, m3, m4] := by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨by omega, hg_notm m1 (by simp), hg_notm m2 (by simp), hg_notm m3 (by simp), hg_notm m4 (by simp)⟩
              have hgB3 : gmap v0 ∈ B3 := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hv0.1)))
              exact ⟨hin_f, hnot5, ZMod.val_lt _, by simpa only [ZMod.natCast_zmod_val] using hgB3⟩
            have hBnd : [0, m1, m2, m3, m4].Nodup := List.nodup_cons.mpr ⟨fun h0 => by have := (hm_prop 0 h0).2.1; omega, hm_nd⟩
            have hBlt : ∀ v ∈ [0, m1, m2, m3, m4], v < 210 := fun v hv => by rcases List.mem_cons.mp hv with rfl | hv'; omega; exact (hm_prop v hv').1
            have hBmem : ∀ v ∈ [0, m1, m2, m3, m4], (v : ZMod 210) ∈ B3 := fun v hv => by
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨0, h0B1, mul_zero _⟩, mul_zero _⟩
              · rcases Finset.mem_image.mp (hm_prop v hv').2.2 with ⟨s, hs, hgs⟩
                rw [← hgs]
                exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (hS4O hs))))
            exact H3R1H1R1H1R1H1.checkRoot_sound B3 hnc3 [0, m1, m2, m3, m4] 3 _ rws hr_ok hBnd hBlt hBmem X hXnd hXlen hXprop
