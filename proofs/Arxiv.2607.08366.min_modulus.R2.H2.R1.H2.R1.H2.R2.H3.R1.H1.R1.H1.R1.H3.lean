import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-
Pure-GMP witness-tree proof of
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H3.R1.H1.R1.H1.R1.H3
(|B| = 8, |E(B)| = 3 in ZMod 210).

Scales the first nonzero even element to 2d (d in {1,3,5,7,15,21,35}) via
(ZMod 210)*, maps {0, 2d, b} to one of 60 canonical triples [0, k1, k2] using
a precomputed 7x104 affine witness table, and refutes every 5-element odd
extension via 64-entry word-chunked 15-bit collision witnesses in pure GMP.
-/

open Finset

namespace H3R1H1R1H1R1H3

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

private def checkRec3 (r : Nat × Nat × List Nat) : Bool :=
  match r with
  | (e1, e2, words) => checkRoot [0, e1, e2] 5 (pool3 e1 e2) words

private def checkRecList : List (Nat × Nat × List Nat) → Bool
  | [] => true
  | r :: rs => checkRec3 r && checkRecList rs

private def rChunk_0 : List (Nat × Nat × List Nat) := [
  (2, 4, [0x1a]),
  (2, 6, [0x23aa4ad49651157000014a429a858c00001454000000023803ee828f85170b0c13b0000000009d6000024091bb1f404ad48ab917c0a6a12ec00000000000145825800000a2a161c0bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x90e1228275851f0a52144425d00000a26145c29a84810a5214d4000048a0a2c155828a048b09d4145000000000a2c12c02ab8000030e05d40000000000000000000000000000002760000095c0000000048c0942000029a00000892121c27580000ab0147c29485110a2a000028b05130a2e14d424091c0, 0xb1a13a80000000000005dc0c380000000000000000000000112424380000a3e14a428880000a26145c29a848121423e8028200000000000029a0532275446e49b9109a1f744b608af1325262e00002520000000000002ca0000000000000b7017d000000000000000000000002a20000094212ec28b0449, 0x4ae0000000000000000000000028b058e00000000000000002b412c000004ea000000000000000030e05a400005040b2400000000000000005b80be81640aac1450000000000000000000016b02ea05dc0a9051f0a52144428985170a6a12042c600000a2a000028b12e61f7412bc0000000]),
  (2, 8, [0xa281690245117c2380118428985290b2400002310000000047388ea92f5262e46c800005230a2e000029f8000000012c024093c622ae14a428a05920000145823080000a2a00002570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000320000, 0x8c2122c28a000002f005ac000000000000000000015f000012e828900000960145c23a85040a6e140c000000023644674291851700001618000000002fa00000c5800000000000000018a00000000231057008c212ec28b0000091a000028200000a5214482c3858d0000148c28b84750000145429b8535, 0x4a40a8000000000000000000000c58000031400000a30516000012bc0000000000000000b7016a00000000000018702f005f40af818a02dc05f40c48000000000000c585230a2e11d429a85160a0600002b78515]),
  (2, 10, [0xb70178000000000c3817d02d605680000502000000000bb0178000000000bb80000a0412f0000000002f005dc000000002ec05dc00005880a26148c00005290a2e123429185350b0c112825d015002ea000000000000000000000001760000000000000000000000000000000000000002a0000, 0x2ee05d80af8000]),
  (2, 12, [0x95c161c00000000a22145428985230a6c000025e05290a2e1648000048d0a2614d82c305150894000025d11bb264a000029a858c095e161c2758000000005b80a5816b000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000, 0x5b80bc00000000000000004a1000005d80000187031005f40b580000000056800005160a22144c2918536000014a428b85a50000123429a851500001450257848b0aac14500000516095c122828a84a20a04000025e048c00001514294800000000620000016b000000000000000, 0xa5200000000000000000000af8000000012bc257848b0a2c147c00000000978128429480000000000000001760000000025d80000960112827600000a3e00002460000094214a40000000000000000000000031005a400005160b18161c25784ec0000000028a84ea0a28147c00005450a6414082508529, 0x94214a40000000000000000000000094200000bb00000000000025700000a3e00002ca04a1]),
  (2, 14, [0x48100004c9897a8000000012e800004620a2c12f025700000b26169429b80000974144800005130a08148c29b0535000014dc29480000a2e164c2c904ba091a05540a8016b000000000000000000000000000000000000000000000000000000000000000000000000000000001500000000, 0x312000000000000a6e140c2891149262e000000004a20000140c00004ba0b24148c0000000030e05f40b58000000000000ad00000976145824584ba0a6e122800005130000148c29b056e25b0460429a80000000145028a80000000145023100000a2c118829b8000032200000c48000000006280000000, 0x960128428185150a2c14dc291800000000000000018800000000000058c00000000000055709420628000000002dc05e000000000000148c29b05350a2e00002d2048d09141454281056e0a2842a09f111c0263e4c0800000000000161800004a109160000000056f0a2a14dc2918000000000000000000, 0x3140000000015f000000002508462000014dc2918000000000000000000097814dc291800000000000000018702d441fc8dd0000000000002a28000]),
  (2, 16, [0xc5818802fa00000b7017800000000000017d02d606280c5815a0a4614d825d016e031200000000000000006280000000000000000000000000001900000000]),
  (2, 18, [0x28f84810b260000294851708941634291851108ea147c28b05560a2812282c605230a6c161800000000894161c8b291ab256a4bec8a805140000000028b00000b1a00002570000000005d400000000000000000000000000064800000000000000000000000000000000000000000000002a0000, 0x14502450000000005e0000017502ec000000001770000141028f8481000000002948517094614d0291851108ea47547d6051f0a06000000000000a8845cc98800000a0814d4000044a0000140c8ab93d422924e788e005230a6c1124000000009460000000017d000000000000000000000000000000, 0x17600000000000000002ec00000a31309256a0000000000000000000000000002d205b80000177030e00000bc017d02b4000000004eb0a6a11282c600000aae122c27505160a2800000c400000000000000001750000145428b044a]),
  (2, 20, [0x2f000000c48000000000000000000000000000af8000095c000029a00000910118424605130a4612b828905330a52145c2990536091a14d829a858c0b1a14d02ab853302d205f4000017500000000000000000000000000015a028c00000000000000000000000000000000000000000000000000000000, 0x5160b1c1650000048808c212f02898523000014482c985290a2e000029b048d0a6c14d425785140b2814542c9818702dc00000b580000000000000000000000000025d04bc0a8c145825d048808c2140c28985230000144828a85290a2e140c29b048d0a6c14d424585a40a2c15bc28a8173, 0x2dc05e00b280000944000025080000000145424380000000061c000017d02d60000000015a0976122023085130a46000028905290a2e169029b048d239c45e828100000a6a000000005a522e84ec47ec915e1f58000000004ba000014082b78000000006440c40000000000000000000, 0x5030a26121c0000000000000000000513090e000000000000000057c0000513090e00000000000000006200b500000a80000028a85930a26121c00000000000061c000000003160000250853209d6161c2898487]),
  (2, 22, [0x31600000be84eb00001234000000002dc05e00000000000000000be816b031400000ad053f000014a4289852309460000294851708c213ac246816e02f00000000000000000000000016a02fa00000c58000031600000c50146000000000000000000001900000000000000000000000, 0x18a]),
  (2, 24, [0x902061c000000002f005d800000000000000028200000a06164c29185340000148c22485360000128c0c9016e02fa000000000000326000000000000ab012e82c305360976161c257017402f005ac000000000000000000017702ec057c000000000000000000000000a800000000000000000000000000, 0x9d612b828b00000000000000000000000112822484810b26000025200000000000000000000000059000005880894122c28a858c0b0c000000001870310000000000000976161c24091741f740000000058600000000000000002ee05e0000000002ea162028b0487000014d4245051409d4000025d0586, 0xbb0000000011282248481]),
  (2, 30, [0xa0614a400004810a2e14a42ab00000a2e120429d85170a28000029d85860974120429904ec0a6c16482c60000095c00000b70174029605f40000000030800000ba8000000000000000000000005680c60146000000000000000000000000000000000000000000000000000000000000000000000000000, 0x910052c000016e000000000be800003080000000000000000000000015a000014c400005290a52000028b84810a2e000029d853f090247a88e011c023aa3eb0000053600001518000000002d205a80a80178000000000b58000031205d4000000000000548000015f030e120429884490a6212040000529, 0xa2211d429485170000155829d8481091a3eb07c811c0235647548ea91bb23bc3eb000000000a6c14fc29a00000000000028b853b0b1a145025d0586094212040000fac1f2047a88dc91c022e83ee87d611d524a04ee08f0108c235847008e711d51f584c5c8d58536000000000000000000000000000513, 0xc2015a0000000029880000a5214a400005170902145c000053b0aac12048ea8fac000014d8000058e000013b029d8000097414502c30481089206300c4000002dc0000000017d000005ac0c20000000000000ad0000091414c422485030902000029485310a5213ac24085170a26148c0000487, 0xb2414a40000000000000000c60000000005b8000017802fa05680c200000a46000023a851709d412042468fac210a151029b00000000000029d858c0aac128424080001f9647808e011d5249e000000000000a6400002898488097413ac28a053e0b0c00002408000000000000c60000000005b8000017d, 0xb2612bc2508000090200007d991e323d43eb08dc80000b2800000000000090214c400005330a2a16202c984ec09100000000058e0a8a14cc2c68531090214a40000000000000000000188000000000000000000000000bb85360b1816380000556090211248430fac09d600000000513000000002510531, 0xad018c028c120422485310000144c24400000a620000240852900000000000000000000000000018c02b405a40b704a20a8814c40000513091000002ab0570090214a40000000000000000000000031800000b7016402b405f4240853b0a6a14ec240848d000047a88dc80000a6800002408000, 0x28980000a620000294800000000000000015a0000000024504490a62000028984880000140c00004810a520000000000000000000000015a000012c028980000a6200002948000000000000000152000000000af81870902112429880000a26122000005310a8012042948000000000000000000, 0x5ac0bb8000030800000ad0000]),
  (2, 32, [0x148c2b705170902123429e000009d814fc000053e0a8812e82c305a40000000028b85140a7815042c904ae091a140c0b7016a02aa05e0000018e0000000000000000000000000000000000057c0c68000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x4f888ab91a41f6647009d891c01f66455c28b85140a78000028b00000000000028a848d000005cc0b48150000000000000000000000000000000000000000c500000000061c000055809140000000048d0a7a13ac0000513091014a400005340a7a123429184750000161c2758523091a144828b8000, 0x91a148c23a853d0000148c24685120a2e00002c400000a2e1204246853c08c4145400004ba0a2814f8000058626e8455c291856e0a2e000029b053c091a00000000fb3231e46209e691c0234849988c40fb322ca46c88a491892620436484411a425a23ecc8cb00000000000029e0541000000002468000, 0x15f0000000024505a40a7a13ac000048d0a4614f42d28523091a145c29f84ba0b0e000000005030a46118428b856e0a78123425e05170a0414f028a04ae0b2400002468155029605b80000178000000000c7000000000624000000002be00000000000097814f42458516091014a40000540, 0x1f2047008e711d50b4c15180000000000012f000005920a7a123429184750000000000000000000062c00000000000000000000000000000000005130a52000029e852308ea000029185170902123400005170a7815042b7048d000014f025705320a281648246818d031000000b7000002f00628000018e, 0x1f6647008e00fb3239c46908690fb325a2140800000000a2c00000000000234842bc86c91ce1f66145c000053c0a820000000048d0000169029e04bb0a2a14fc00005870a28163881793cd0a7800002c680000aac15002990000091a14f48de91570912000000005430944155c29b80000a2612202948fac, 0xa6e14502898529094414f829e852308ea00000000000031a00000b70000000005e00af8165031c145c24685040a7815b825e048d095c14500000592091a00000b3018d000005b8000000002f000000c7016b02be000028984880a5214f4246852308ea12f0291848d0a24145c29180000a2e1204246853c, 0x57c000018d0a08123429e85930a26122029485880a7a1234291847500000000000000000000634000015f02dc169424685230000064c000000003220620000015a02d405182a004a20a7a00002ab04880a5212f02b7048d0a4611d40000000000000000c68000000005b80af817802fa15b8281048d, 0x31c05ac0af80000a7a148c23a8000000000000af80000000123429e848a0a26122029480000a7a12342918475000000000000000000000002d2048a0a7a0000275848d0a4600000c480000000057c00000000b10123429e84eb0a26122029485040a7a12342918475000000000000000]),
  (2, 34, [0x64c000017802dc05a80aa8000000000000000000000000000000000]),
  (2, 36, [0x90e000000000000a52155825705110a52000028b04eb0a2814d800005170a28112429a84810000145c29905880000161825704810a3e11282a105350b1814582ab80000a2a00000ba00000000000000000000000000000000000000061c0000000000000000000000000000000000000000000000000000, 0x121c28b058c091414a400005160a2214a424500000b1a000029b04ba0a2e145422485350902145028b84ba0000145422485140902147c25d85420a6a13a828a04b00a2a00002c3848b0894000028a04ea0a2c155c00005150a46000000000000000000000000000000000000000000000000028984ba, 0x29a84810000112400004810a3e155c00004b009d400000000187000000000000000000005ac2a20000090205d80c9000002dc00000be81640000000000004a30a2200002248535090245248af12d8265a4cd800004a400000000000000002ec05b8000017d0000000000000000312000025d8513, 0xad000000000000000015a031000000000177030e00000b484490a2c12042578587000013a827585150aac14502918000000000000bb8000])
]

private def rChunk_1 : List (Nat × Nat × List Nat) := [
  (2, 42, [0xa2812bc2a105360000164c2948517095e000029d85350902000027591c01f5847549938fac0000000029b05860000145822504ba0a2600000b50174000005440000000000005ac0000000000000000000000031000000000000000000000000000000000000000000000000000000000000000000000000, 0x2380460400005420a6c00000000fb3264a3eb08a10f900b28000000000000000144c0b4816e0000052c0be8000000000000c20000000000000bb015a0318000029880000000120400005290000121c000052308ea14c429485870902145c2888ddc1f58000000000000a2e1204246853b21c03eb00000000, 0x14d829900000a2600000c3818c000000000b70000000000000be816402b4061000011d5233a000000000000000145400005141d96469028b80000902000000000000a6c112828a851309d805540a5800002dc0000000017d000000000b5818402b4000000011ce23aa000000000000a2e12042468000, 0xb0e150829b0000000012ec9f511c0000014ec29a8481095e0000000053b095e12842c98000090212302988fac23aa0000000051f00001128298858d090214a4244851f0a6e000023105130a08121c2918475000000000c400000000000000000000000000000000001f9643640000000000016300000481, 0xa4611d4000000002ec00000ad0000031800000c48175000005480c3818802be00000b4844a0a5200000ba8000000000000c6019202b400000b701460b0e144c2c6044a000012042750166000000000c60000000005b8000015a02f005f424085170a223eb085780000000145800005170902123429d8000, 0x16402b400000c204870a4611d4000000002d60000000016b030800000ad00000000120400005310976144c258048b031405d8000000000000000000044a000014a42310000]),
  (2, 44, [0x165029f84ba0976140c0b9816e02aa05e00000000031c05ac0000000000000000af818d00001184000053222f445600000000000012280b4816a02a205f4000000002d606100a90000031200000ad0188000005180000000000000000000000000000000000000000000000000000000000000000000, 0xa78120424685860a2e12ec29e05140b4a14dc29f80000a7a4c787d984990a780000275058809420000000048d0a4645d07d9848b0a6a000029b85020a2c000000004870a2a12bc000000000000000000018b000000000000000000006240000000097400002a305030000148c23104610000145c000048d, 0x2be00000c700000a52128c00005230000000023a851700000000240848d0a6a000029b85860000121c000015502dc00000c50178000000000c7000002be0000000048a0000000029e848d0a46118800005290910000028900000a461234000051708ea118825d00000a2c000028a053e0000145c000053f, 0x256a3ecc7dd917a000000002810000000015b881790d90000162029e0481091a0000000053c0a2a169029b8000091a145029e91742284000029b85030a2814f80000515090e000000001910000000000000000000000000000000000000000004bb000000002468504030e0634000016e000000000bc017d, 0xc6800002be05b80b5051600000000240848d0a8a000029b8546091a000029e84a1000014f4000048d0a46062400000000000000000000000000062800005a4091a14dc000048700000000000018d000000000b7015f02ca05e000004880a2c144824685400a2e11d428b8000091a14d829e10af, 0x2438516000000000000000000000000c7015f000000008ce92bc000000000000000000000000af8000031a00000a9018902b400000c401460adc00000000000]),
  (2, 46, [0x2dc05e00c7015f02d405f40b5815a028c00000000000000000000000000]),
  (2, 48, [0xc90000000014a400000000aac122800004ec09d6000028884890a2a120428b85140b1a460496505290000000000005150b18147c25d85140a6a000028f8558000014540ba000002f000000000000000000000000175000000000000000000000000000000000000000000000000000000000000, 0x9d4145425d85360a3e161c0001387256a000029a848b0a3e163428a8000000013ac28f84890b10145828984810a2a00000000000000000000000000000000000000000000000002b70593000015c028885320948000029b051f26e4450828205350000147c000000002dc0000000017d02cc00000000000, 0x2ec14d828f855602ea061c000000002b40000000017d0a2e14582ac0594000013a828f80000a6c147c27500000000147c2c605160a28000024484eb0960144c240858d0b0c00000000000000000000000000000005dc28b00000894163028b00000a2200002408517000013ac28a8556091414582ac051f, 0x5ac000000002ea144c2408558000000000ba8000000000000ba8188000000000b48593094815100b30000000000000b70000]),
  (2, 50, [0x144c0000523233c3eb0000053400000000258048c09d6163428905290a66145c2468000000015580000514095c000029a848a09d4000000005350a6812b8299851302d200000be8000000000000000000000005680000000028c00000000000000000000000000000000000000000000000000000000, 0xa6c14d42ca05130000121c28a800000000000000017d000000000b5815a0000000028980000a4612e828b048a0adc12f025d00000b4a144829485150a2e123428a0503263e4c082b780000a7e12ec0000535000012ec28a048b0a6a14582d205150a2605cc0000178000000000000000000000000af8000, 0xa24164c28b848d0a2c16908e0117a234c42d89210000000014080000535000042bc8c4051700000000275000009601514000048a0a6a145428105140a2600000c400000000000000000000000000000000000000000028900000a2a000029a80000a2e1184000048c21b24bd42820000000014542898000, 0x144c28b04870000061c000000002be000000004610a68140800005870a26000000005130b18121c2c3800000000000000016e000000000bc00000a2c144828b848d000000002c38000000014d425d84af0a6a165028b05930a26061c000016e000000000000000000000002c9048b0ade14080000000, 0xb28121c281800000000000000016b000000000c380000a06000000000000000062c000000002d411842510000]),
  (2, 56, [0x93214d82a080000978145800005230a2a11d4000000000000000000018a00000000000000000000000282056e0a064c808af04620000000000000000a0814d8000051302e605a4000015002fa0000000016b000005680000187000000000000000000000000000000000000000000000000000000000000, 0x2aa052c000016e0000000000000000000000000000000a2c122c00005030a4615c02c980000910000028900000a2a145c28b048d0a6c145c27500000a7e1500230800021c047009c392b52302470087013a422bc000000000000a6c14d428a8000000045cc97d84930a8414d400000000aae121c2948000, 0x169828105a50a2e000024685360b483ecc7ec90a821a442302a20000000013a80000000091414d829a85160a2614500000188032400000000000000000000000000000012f029180000b2812200000512273c42d800005870000145800000000a2e164c24685360978000025785360a6a00002898593, 0x2d2800008ea0000000000003160620000056e0a4611d40000000030e00000af800002d4123429b05a5000011842a284b0249e428400000000000121c29480000a2a140c28b052308ea00000000188000000000000000000014d828985320322061c000000002dc00000b281780000122028b0512, 0x1640000000025e052308ea0000000016b]),
  (2, 58, [0x6280c581880000062c0c5000002fa05a40b7014b02f00000000016e02d405540be8000031205180000000000001900000000000000000000000]),
  (2, 60, [0x8ea14a42ab05140914147c2d3044a095c16482c3058c0926145c29d8481091a14c4000051709261618298851309021634294816e02e800000000000029605f40000000000000000c2015a0318000000001460000000000000000000000002a0000000000000000000000000000000000000000000000000, 0x1f5847540000000000012200000523092614c42c304810a5200000000000000005b80a58000000000000be8166000000000ad018400000630291851108ea145c29d8481091a124c2b785310a2614a40b4816a000000000a8815002f005480000000000005ac0af8187000005d425185290a2e12242918511, 0x238014d800000000910148c0000000029600000000000000005b8000000002c805680be80000000145c240853b0aac122828a05310a76140c28104810a5200000bb814b02dc05d80000000000005e00be815a000000000c205560914145028b84810a7614c49048fac000014d000000000a883eb08e011c0, 0x18c00000000000015a02dc00000000000090214ec29a858e000015582c6053b0902123428105320aac14c4289851409d414a40c6018800000000000000002dc05680000000000005f428b84810a76151000005a4000012282ab05310a280000281853b090214082c985291f584c5c8f510da, 0x32405d400004880a4612e8240854000000000000018402b400000c600000000051824084ba0b1c00002440523000006100000000031800000ad0000000005a40b704810a7614d42ca00000892000029d8481091a12e82b80fac23d447a87d611c00000000022500000a46000029885560adc14a40000514, 0x178000000002918000000005f40000000000000000ad01650000000000001840a5200000000000000005680c2000000000630000017602d6057c0bb8187]),
  (2, 62, [0x28200000976161c28180000932145c2a2053c091a14f400010a12160000028b84990000164829e848d0000148c0b7016a000000000aa817800000000000000002cc06380af818d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x14f02c984990a2e000029b053c091a14f428a8000263c42bc8d2138321ea145c24c80000a82000029e848d00000000291817302d200000000150000000000000000000000000c50000030e062000000000a6c16302ab8000095c123429a00000946148c00005170000148c2b700000a2812288f21150, 0xa7a1648000048d0a4611d4000000002dc05540000000000005e000000000000057c0c70000000006342c9848800000000246800008ea000029180000a24145c8c40fb30a4600002468587000000009589359239c436c8c780000000000028a053e097800008e70fb321264f888ab80000000145c29b8000, 0x15b824505140a0814f4230853c09d613a82c3048d0a4600000c4815502dc00000000000000005e00af8165000000000c700000000148c23a85a4091a144828b85940000164c2c384bb0a0415b829b848a0a28141000005170902123429e05870a7a000024985310a26122400004880a52118424c8513, 0xb4814d829e048d0a7a14502d305871f664fa82a285560a781504000053d091a13a800000000a464bb483f0fb32630494024985360aae14c42898489000000002440529000000000c580000000000000000000000000000000000000000000000000000123428b84a40b48161c25d858c0a2e123429e053e, 0xb70000000000000af817802fa000000005290000140c2918000000011d424680000000144828b90a81f20162024685170000000000013d425a2000000005020a2c11882b700000000145c24685370b0e169029e0000276247008d20fb3239c145c00000000902123429e0000000014f425d8000, 0xa46145023a800000000634000000002be00000b7000000000000000046200001204246853c0a0414d829e048d000013a82a0856e0a7a169028a0523031a06200000000000005b8000015f0000000000001780b0e00000000517091a14f025e048a0adc14f4282051409d614f0246800009d4148c0aa814b, 0x2c4052308ea0000000015f031c00000c68000095c12f0246800002cc06380af818d00000000000018e02d600000c6815f00000628000016e02d606100c8818802b40624000000002d405182d2846200001204246853c000014d829e048d097812b82988513091213ac29485320a2614f42b70504, 0x17802fa0000000015f02ca0000000018e0b0c12f029184880a5200002d2048d0a4600000000475000000000000000]),
  (2, 68, [0xbe84610ade14a40000000031605680af817802fa00000000000031400000bc017d02b4057c000018b02d614a423105170a46161c2888475237247002310461000000000000173000005f40000000000006280000188031600000000000000000000000000000000000000000000001900000000, 0xc50000000005180000000000005a40b70000000006280b7016a028c0000245853f0000062c0c480000314000000005170a2211d42310540000000002c985870a0412bc29a818b000000000000000]),
  (2, 70, [0x93214d4257048708ea00000000176000005e00b28000000000000bb800002e605a40a80178000005d8000015f030e06480bb80000910148c000052309100000289016902dc052c0be8000000005d80ad018c00000000000014600000000000000000000000000000000000000000000000a800000000000, 0x29605b80ad0000000000000be85920000144824085170894000028b8481000013a829d84930a76122829904810a5205dc00000000000000000001780000000000004810892112429a80000a4600000bb800002ee05940bc0000000005dc00000000916155c22484810a2e000022484930a7612f02408000, 0xbb0000000000000000000000005d80b50000090e11d4000000002ee00000bb0000030e06300ad016e000000000bb0155]),
  (2, 72, [0xa6a00007ec91ac000014d8000053f000005b80b50000000000000aa81780000062c000015f031a000000005150a6c12bc00005350000145029b00000a2a13b00b5017400000000000015102fa00000bb800002b406200000146000000000000000000000000000000000000000000000000000000000000, 0x25cc439c9ed93721cc24d6c98310a81f664508844931e256a47007d98f5021ce000000005360000145400000000000000024985360b1c145800004880a5213b028a844a093214f02818540000012342918504000012ec23a80000000000000000000000000000000000000000000000000a7e14d82810546, 0x14d825785360a6a000029b00000a2c14502ac015502960000000000002dc057c0000000000005e02c385160a2245e895a80000b0e0000000048d0a2e164c00004bc0a2e12340000593000014f028a84af0a2c000029b0593091612bc28a80000a6c14d42458593000043d48460e2a, 0x91014a4000044a00001234291800008c411d400000000000062000000000000000029b04bb000014d400000000aae15582440529095c00002b7048d0a4612e82520475000000000c4000000000000000000002d2161c25785360b1c14d829a85580a6c00002760587000006340c40000000000000af816e, 0x56f08ea00000000000000005e00be8000000000000af816500000000000018d091014a42ab048d0a4615b823a8000000000000c381880000000029b0000000042849810586000000000000588]),
  (2, 78, [0x9144ad497d84ba000000000000000095c00002c705110a521454000051f0a2813ac000051f0a2e145028a84490000425089d92bc27c4452400004ea0a64000025800000a6c00000ba01750000000000000000000061c0000000000000000000000000000000000000000000000000000000000000000000, 0xa2a148c289851409d614582408515095e0000000000002ea00000000000000000000bb80000adc112825180000000144428f85170902000022491c0216046ac8a490f5000000002520000094600009e7117a0a06000000000000b241410291816e00000000000017d000000000000192000000002a10516, 0x273843480000000000013a82ab05150b1a1450291816b00000000000017500000000000051f094600002a200000a0814d825200000b480000291931021b2144c0000532090200000000000000000000b70000000000000be800000001458288851f0aac00002c680000a2a13a828a05360000000028a04ea, 0xad000003100000240851600000000000000002ee000000000000a461204275858d000000000000000000000000b484b00000148c28a84810a2812b8000000000000568000000002ec12040000449]),
  (2, 80, [0x1870310000028b056e000014dc24685140b4a12e825d84620a0805cc0c48000000005e00c5800002be06440000000000000002ab000009d40000257046202d205d4000015002fa05dc000015a030e00000000000028c00000000000000000000000000000000000000000000000000000000, 0xa26124c29a84bc0000121c0000502000000000000189000000000000000000000002c380000a2414d028b8587000047009ce85170000000025e0000095e145823105130000164c6fc131f2150450887b00000a26000029a8489000000002498535000014582438529000014540000000000000000000000, 0x8c4144c25d0513000014d4244858702960000000016e0000000000000000a2e0000000000008c4144c0000513000014d4244851402d60000000015f00000000000000002f015bc24585920000000028105120b0c151028b84ea00004cb08e70000000015b82310513000015b824505130a2a14d42448502, 0x2c8059800000000000061c0b580000000121c2948000000000000c50000000005a823105130976061c0b58000000005b800000000a2e155c0000586]),
  (2, 82, [0x2f005f4000018802b4057c000018b02d6123429485370902148c251047500000000000018a00000000291858608ea0000000018a000000000c5817d09d61500294816902dc0000000014b02f00000000016e02d4062c000015502fa06280000146000000000000064000000000000000000000000000000])
]

private def rChunk_2 : List (Nat × Nat × List Nat) := [
  (2, 84, [0x6102408529000014a424080000a2e47549df800009d4000029980002578475400004930a2e14c400000000000145c24984810a761694294816a02e805dc0000000000005440bc000002ec00000c400000000000000000000000000002a0000000000000000000000000000000000000000000000000, 0x449000014d0299052302d60610000014b02dc00000ad000000000598000017d092614a400004990a46000023a8000000005d80b7014b000000000bb815a02f005f4000018c0a2e000000004930000000029480000b24148c2ca000002d205b80000000000000000a5800002fa05900ad018c, 0x9164dc88ea852900000000000016500000000000000002ee00002c385230b1805900ad0000031800000000184000006440c3800002be05ac0bb0000000005a428180000a46061c0c6000002b406100000000000005b80a300000000155800004ec0000148c0aa814b000006100ad000002dc00000000175, 0x2cc0000000017d0912147c23a8000000005e0000000002f005f40000000031806480000557]),
  (2, 98, [0x9d800002c384990a4614dc2810475000000000c50000000000000c5800002fa00000000461000000000000515095e1698000048d0a2e11842ca04620a26124c00005350a5205cc0b48000000000000a80000030e0620000000000000000000000000c800000000000000000000000000000000000000000, 0x92614c0294851f08c2126429485230a6e11d40000000029605b800000000000000000000000a2e11d400005130000122400004930a6014a428f8461093214a4291853708ea0000000016b02be00000000000000000000bc00000b4c145c00000000a2612242468517000014f82b800000000124c294851f, 0xc48175030e00000bc017d000000000b3017d030600000c58000028c05540a58000000005ac0b7016a0a2600002448592097412b829a84930a6014a428f853203160000000018a0000000000000000b4a145c23a80000a2600002448594]),
  (2, 100, [0x3160000000017d08c414a400000000a46140823a848b0a5e13a80000475000000000000176000000000bb8178030e000029180000000162024c85130894161c28b84810000148c0b4816e02d40000000015502960000000000000000000000000000a800000000000000000000320000000000000000000, 0xbc018202f005f4000018b02f005f40c1800002ee05182980529000014a4291853208ea05dc0000000000005d80000000000000000c5815a02d606280bb00000892148c23a8000000006280b70155]),
  (2, 102, [0x2be00000bb8000000005e00c404490000112828a8516095e162024680000a2e00002ca10a821ce4ad497a10e70000144c00000000000165028980000926000029b05290a2a05a80ba000000000000000000002a206200000000000000000000000000000000000000000000000000054000000000000000, 0xb0e12642918537000000000bb814b000005b8000017600000000225051108ea161c28984890000145c2c904ae000012f024985150916000029b05290892124c29485230a3e14c8257048a0932148c29785370a2812e823a8000000000000b58000000000000000000000014580000514031405d80b58000, 0x17d000006240ba81880000000029b05290b0c06080bc000000000000000017802fa0000000000002cc05180aa814b00000000000016b02d205b82760534]),
  (6, 12, [0x1a]),
  (6, 18, [0x30605ac0c2018902ea00000c98177000000000000000000000000000000000004ec0c5800000000000000015202c805680af8146000000000000000000000000000000000000000000000000000000000064000000000000000000000000000000000000000000000000000000000000000001500120000, 0xa3e14dc2980487090211d4281851f0a6e14c42948523090e123423a851f0a6e14c428985230a5e145c240848d08ea14dc29885130a6014bc28b8511090e120424684750a62144c29805290a2e144428e8535090e120424684750a52148c29785170a7614d42a085a4097612bc25084870902052c0a8017d, 0xa22147429a84870902123423a8150030405e00be818302d606100c481750276064c0000000000000000000000000000000000000000000000c5017602a405900ad015f028c120424684750976128424384810802122c250848708ea129028b04bc0942123423a84ec0a86145828f8487090212342a184b0, 0x2ec000009d015202c805680af81460902123423a84870902123423a84a1090e120424684750a3e14dc25084870902123429b85310a2614c0243848108ea14c428985300a52148c243848d08ea144c29805290a4614bc28b8481091a11d429805290a4614bc28b8511090e120424684750a52148c2978517, 0x28c128424684750a3e121c240848d0a6e14c0243848108ea14c42948523090e123423a85130a4614bc28b8481091a11d4298052f0a2e14442438481091a11d429185110a3a14ec2a084a1090e1204246816902dc06080bc017d030605ac0c2018902ea00000c9800000000000000000000000000000018a, 0x2d606100c481750000064c000018a02ec04e80000000000000000a9016402b4057c0a305370a6211d42988513091a11d428985300902123423a85290a4614d42438481091a05cc0b4816e030405e00be818302d606100c481750000064c0000000000000000c50176027604e8000000002a405900ad015f, 0x2d606100c481750000064c00000000276062c0a9016402b4057c0a304a1090212340c3818c02e605a40b7018202f005f40c1816b030806240ba8176032604e80000000000005dc000015202c805680af81460902123423a85130a6014a429185290a4614bc28b848d031805cc0b4816e030405e00be8183, 0x28c12282ab0475000000000c88187031805cc0b4816e030405e00be818302d606100c48175000000000a9016402b4057c0a304ba095c14500000191030e06300b9816902dc06080bc017d030605ac0c2018902ea00000c98000000005480b2015a02be05180c88187031805cc0b4816e030405e00be8183, 0x91a11d40000000000000000000191030e06300b9816902dc06080bc017d030605ac0a9015a02be051809d0000000000000c88187031805cc0b4816e030405e00be818302d606100c4816402b4057c0a3018a02ec00000c88187031805cc0b4816e030405e00be818302d606100c4817502a405900ad015f, 0x2c805680af8481091a11d42438481091a11d4000000000000000000013b031606440c3818c02e605a40b7018202f005900ad01460902123423a84870902123423a84a1090e12042468475000000000000000000000000c88187031805cc0b4816e030405e00be818302c8057c0a30481091a11d42438481, 0x91a11d428205160960150c240848d08ea00000000000000004ec0c58000000000000000191030e05900ad015f028c12042468475090e120424684750942121c240848d08ea100425084870902123423a848c0a8612842438481091a11d40000000000000000000000000000000c88187031805cc0b4816e, 0x902123423a85160942121c240848d08ea12bc22484a1090e120424684750916145820084a1090e1204246847509d8129025e05430942121c240848d08ea0000000000000000000000000000000000000015202c805680af81460902123423a84bb0942121c240851609161284243847509d8129020084a1, 0x27400000a9016402b4057c0a304ae091a11d40000000000004ec0c5818a02ec00000a9016402b4057c0a30487090212342508487090211d425d04a1090e123423a85160a861284240848d08ea00000000000000005dc0000000000006280a9016402b4057c0a30481091a11d42438481091a11d42508487, 0x2be05180c9815202c805680af8146000004ec0a9016402b4057c0a30000000005dc0a9016402b4057c0a30481091a11d40000000000000000a9016402b4057c0a30000000004ec0c5800002a405900ad015f028c05d8000013a02ee0000000015202c805680af81460a86121c23a8000000006280bb0000, 0x5900ad015f028c05480b2015a]),
  (6, 20, [0x257048a0a2a0000000000002d205d809d000002ea000000000000000000000004bc0000000029b8000091a147c2460000090211d428880000a2812bc245851502d205a8000016b031205d40000000000000000000152000000000000000000000000000000000000000000000000000000000000, 0x31005a80ba0000031200000000593000000007af0fb3000000002ab000026f24284000056e0000147c0000000000000000b7017802fa0000000000002c8059400000000960000029b848c091a14a428f05110000000084610a223ca422083f10b0210c3ee88d9000000000000000000008024ad498184bb, 0xa08118400013a31f664e907d60f9000000000000051f00000000000000000000000000015a02be3eb07d98000000000009618f9021603eb07d980000000000000004af0916145428f800000000000000018702e605a40000000000012880000000000012ec24584a409140000251051f000000000000000, 0xaf8000027600000ad01460a2c15142c684010948118400013731f20000000004b00a3e000000000000000000000000000948000000004010a2c118424613721f664de47d60f9000000000000051f00000000000000000000000000014609d800002578401]),
  (6, 24, [0x2fa060c0c7016b030800000c48175000000000c98000000000000000000000004ec0bb8000000005480c5016402b4057c0c6014600000000000000000000000000000000000000000000000000000000005400000000000000000000000000000000000000000000000000000000000000c800000120000, 0x31606280a9000002c805680af8191028c121c24084750a3e121c24404750a2c1284240848d0a4614c428984870902123423a85130a7a148c24384810a2211d429805290a24145c2888481091a14d429485230a2e144428e84870902123423a85120a2e14f029d85350b18128425d0481091a05b80a58150, 0x31405d80000152027405900ad015f02ca051828b048808ea1284246848808ea14dc2438481091a148c2580530090e120424684750a26148c2978512090e1234244053d0a5e144828b85110902123423a815502a006080bc017d030606380b58184027606240ba80000000064c0000000000000000000000, 0x8ea148c2888481091a05400b4816e02d406080bc017d030606380b58184000006240ba80000000064c0bb0000027604e80a9000002c805680af8165028c144c24685230a60121c24085110a521448243848d08ea052c0b7016a030405e00be8183031c05ac0c2018b031205d40000000032600000000000, 0xa2412340c3818d02e605a40b7016a030405e00be8183031c05ac0c20000031205d4000019300000548000016402b4057c0b281460a26120424685230a24145c240818c02e605a40b7016a030405e00be8183031c05ac0c20000031205d40bb0000027400000000152000005900ad015f02ca051829e8487, 0x30405e00be8183031c05ac0c2000002ea05900ad015f02ca05180000187031806340b9816902dc05a80c1017802fa060c0c7016b030800000c48152000005900ad015f02ca05180c8818c031a05cc0b4816e02d406080bc017d030606380b58184000006240ba800002a405dc0b2015a02be05940a30523, 0x2e605a40b7016a030405e00be818302c8057c0b28146000000000000191030e06300c6817302d205b80b5018202f005f40c1815202d605680af8165028c06280000191030e06300c6817302d205b80b5018202f005f40c1818e02d605480b2015a02be05940a300000322061c0c6018d02e605a40b7016a, 0x2be05e0246848808ea121c240848d0a52000000000000000000009d8191030e06300c6817302d205b80b5016402b4057c0a3048d091011d42438481091a14a40000000000000000000191030e06300c6817302d205b80b5018202f005900ad0165028c120424685290000000000000000322061c0c6018d, 0x2be05940a30487090212342a18487090211d42508401090e122023a851f0a6e1284240848d0a5200000000000000004ec0bb8000000000000c8818702c805680af8169028c123424404750902123424404750a62121c240848d0a520000000000000000000000018b0322061c0c6018d02e605a40b2015a, 0x91011d42438481091a122023a84a10a62121c240848d0a520000000000000000000000000002a405d80b2015a02be061c0a30487091a122025d8481091a11d425084870902122023a85430802121c246848808ea13b029b84a1090e120424685290000000000000000000062c000000002a400000b2015a, 0x28c00000c98152031605900ad015f02ca051809d000002760548000016402b4057c0b281460326000009d000002a400000b2015a02be05940a30000031405d8000018b02a400000b2015a02be05940a30537091a14a40000000000004ec0c5017602a400000b2015a02be05940a3048d091011d4240848d, 0x16402be05940a3018402b4057c0b2814602a405900ad015f02ca05180c4813b02c805680af8165028c05d40a9019302c805680af8165]),
  (6, 30, [0x6380b581840000062c0c4817500000000000019300000000000013b00000548000018a02c805680af818c031a0518000000000000000000000000000000000000000000000000000000000190000000000000000000000000000000000000000000000000000000000000000000000a800000120000, 0x2c805680af8191030e0518240848808ea1004000044908c2144c243848d0a46000025085300902123400004750a0614a424384810000144423a852f0a24144428e8000090e12042468fac1f203ee88dc8f90237447548ee8fba0802000022484610a6a00000000000000005b80aa814b02a005f40c18166, 0xa7600002a084a1095c12042468fac1f2040447d98fbb1f403eb07d98f9023e23ee87d611ba1f2047908dd11c81f743eb07d98401000011242308535000000000000000000000000b4814b02a006080bc017d03060000000018e02d606100000000031205d40000000000000000000000000005480bb0000, 0x3080000000018902ea00000000000032605d80a9018b000005900ad015f02ca00000a304810a2611d4200800008921184298848d091014a4000051309021234291800008ea12842438481091a000028904750a52147828905170000120424684880a46144828b85110000121c240848d08ea145c29b053c, 0x90e000029b853d000011d429885290000123428e85130a460000240848d08ea14a428b80000a6a1504240848d1f583e408f88fb3238e478c7d60fb31f2047008e711d523d83ee88ea91bb23bc47948e48fac0000000029a800000000000000000002aa05400b50174030405e00be8000030600000c7016b, 0x11842988529090200002898523090e000023a85290a2e14d80000481091a3eb07c811c0239c47548ea91bb23bc3eb0000000008c214d400000000000052c0b4816e02d405d00c10178000005f40c18000031c05ac0c20000000006240ba8176000000000a9013a000005900ad015f02ca00000a3051f, 0x30405e00be818302ec06380b58184027400000c48000000000000b2015a02be059400001460a62120400005290a22000024091d523bc00002248535000000000a8017302d205b80b50174030400000bc017d030600000c7016b030805d8000018902ea00000a90000032605900ad015f02ca00000a30000, 0x2fa060c000018e02d60548000000002c805680af81650000051820085350000061c0c6818802e605a40b7016a000005d00c1017802fa060c09d018e02d606100000152000005d40b2015a02be059400001460000112423084a1091a148c00000000892118429a8000031806200b9816902dc05a80ba0000, 0x2e600000b4816e02d405d00c1017802fa060c000018e02c800000af8165031205180000187031806340c4017302d204ec0b7016a02e806080bc017d030600000a9016b030804ec0ad015f02ca00000a30529000012348ea8fba000014d40000000032206300c6818802e605a40b7000002d405d00c10178, 0x11d400000000a52148c0000000000006440c3818c031a00000c4017302d205b80b50174030405e00b2015a02be00000b58146095e0000000048b000000002918000000006440c3818c031a0620000017302d205b80b50174030405e00be818302c805680000165000005180bb0191030e06300c68188, 0x30e00000000000000000000000000000000000000000091014f423a8481091a14a429180000000000000000000322061c0c5818c031a06200b9816902dc05900ad015f02f005f40c5848d0a52148c0000000000000000c88187031805dc0c6818802e605a40b7016a02e805900ad015f02ca05dc0a30000, 0x8ea3ecc7c80fac23723e407dd11c023743e400000000000000002a1844a0000128428f8537090e120424684880a7a11d47d98f901f5847a87c811e31f66471c8dc91ea1f583ecc8e00f90000000002a180000000000028f8537000012842988513090e120424685290a4600000000000000000000000000, 0x89211842438481091a122028f84751f403ecc7d10fac1f204e7c7dd11b91f204c848f591c023743e4000000000000000020084a10a8600002438481091a122000004751f583e407dd11e41f20478c8e391b91f2047a87d991c023743e400000000000000000000543094210040000487090212342440531, 0x11d429d8535090e12042468488000011d429a85410000121c240848d0910000023a854109420000225048709021234244000008ea118400004a108c400002438481091a12202a184751f40471c8f88fb31f200000000044909420000201048709021234244000008ea47008dd00000802000000004a1, 0x2b4057c0b98169028c000025d047500001220298847500001234244053d08ea00002438481091a14a429180000000000000000000000062c0000191030e06300c6816402b4057c0b7016a028c145c2888475091a147429b047509021234244053b08ea121c240848d0a6a150423a853c090e12042468488, 0x91a12200000481091a000023a84870902000029884750a6e121c00004880a7a11d40c9800000000000000017702a40000000000002c805680af81650310051800004880b4c0000246848808ea0000240848d0a7a11d40000513090e1234294852300000000000000002760000000000002a406440c38164, 0x2ca00000a3000002ec064c0a9017702740590000015a02be059400001460000123424400000a26121c2948000032600000c5015200000000000016402b4057c0b28191028c000029884750000122029e84750000120424685290a4600000000000000000000a9018a000005d80b2015a02be061c0c60146, 0x8ea144c2438481091a14a42918000000000000000000000000000c2016402b4057c0b28000028c00000a9018902c805680af8165032600000a30531000014a40000175000005900ad015f02ca000000001460312054809d800002c805680af800002ca00000a30175000005480c9818b02c80568000015f, 0xad0165030805180b2015f02ca00000a3016b02b4057c0b28175028c12200000475091a1220298847509021234244053d]),
  (6, 36, [0x5980c7016b030800000000000000006240ba8000000000000a9000003160628000016402b4057c0c6018d031005180000000000000000000000000000000000000000000000000000000001500000000000000000000000000000000000000000000000000000000000000000064000000000120000, 0x28c000029e84750000123429485230000148c240848d0a2e000029784870902144423a91b923803eb07d991ce1f743eb08ea8f9023b847387d991ec237614a40000000000000000000000000015b82890487091a14f023a80000804147429b053c0a6a121c2408402091a05b80b50155029605400be8183, 0xa6012200000529091a11d400005230902150823a91f21f203eb07d98fbb239c47548ee8fbb0a52000000000000000000000005170a6c121c240848d000005a40b7014b02a006080bc017d0306000009d818e02d606100000000000000000c48175000005480c5019300000590000015a02be06440c3818c, 0x14a400005170a22120424685350000148c00005110a3a121c240848d000011d428b80000a7614d425d04a10a860000240848d02e605540a80174000006080bc017d03060000000018e02d600000c20000000000000c48152000000000bb816402b400000af8165000006440a30000, 0x2aa052c0b7016a02e805980c1017802fa060c0bb8000031c00000b58184031405d80000175027604e80b2015a02be00000b2800000000518243800008ea1284000048d0a46144c0000481091a11d429e8000090e1204288847523723e407d60fb3239c3ee87d60fb31f2047b08dd8fa01f743eb00000529, 0x5900ad015f02ca00000000000028c000029480000a52000024680000a2400002450000091a052c0a8016902dc05a80ba0000030405e00be818300000628000018e02d606100000152031205d40b2015a02be05940000193000005182d20531000049907c80000000014a400005300a5200002408000, 0xa30481000012342898000090e148c29800000a5212042888fac239c47547dd0fb323ba46ec7d60f90000014a400000000000000029480000a46121c24684750000144820105170a7814d42408402091a05400c4017302d205b80b50174000006080bc017d030600000000000031c05ac0a90000, 0x27406080bc017d0000060c0a90000031c05ac0ad015f02ca06240ba8146000000002980529000014a42918475239c47548ea91dd1f2014a400000000000000000005120a2e12042468000031806340c9017302d205b80b50174000006080bc017d03060000000000002a405ac0c2016402b4057c0b28000, 0x1f663eec7c811c81f743eb07d991bb1f2015042448000000000002a180000000000028f853708c4000025085310a26121c240848d0a5211d4000000002ec00000000000000004e8000000000000000000017d000000000000000000000000000000000000000000187031806200c9017302d205b80b50174, 0x1f583ecc7c80fba1f5846e47c811eb1f7447008dd0f9023e4471c7d98fbb23b847388e391b91f583ecc8e711d51f2046e48e00fba1f583ecc7dd90881f2014d42a0840200000000000000000000000000051f0a6e128400000000a62120424684880a603ecc7c80fac23743e408e00fb3239c47548dd0fac, 0x90e120424684880a3e11d47dd0f9023e23ecc8dc85420a6c14f029d85350a82000020084a10a860000000048709021234244000008ea3eb07c80fa21f663eec8f88fac1f663e408f511b91f7447708e705360a7814ec29a8541000000000000543094210040000000090e120424680000a6211d47d991e3, 0x902123429a8541000011d428f05120a2e144428e85420a78121c240848d0910000000004750a24145c288851d0a8414d829d8535090e120424684880000150c23a8fba1f58144428e85420a6c14f029d854108c200002250487090212342440000000014742a105360a7814ec29a8000094200002248543, 0x121c240848d0a4614bc23a80000a60121c240848d0910144823a85300a52148c2438481091a145c28884750a52148c2978000090e1204288851d0a8411d4291852f000014782890487091a122029b053c08ea14bc000051e0a24145c2888481091a122029d853508ea000028f05120a2e144428e8487, 0x2b405940c20000028c121c24084751f583ecc7dd0fac1f20000000000000000144828b8481091a00000c88187031a06200c9017302d205b80b50174000006080bc000002fa060c000000002c8057c0b2800000000518000000008ea1220298851308ea1234244053d089211d42438481091a12202948523, 0xa6e000023a8000000006440c3818c031a06200c9017302d205b80b50174000000000b2015a02be05940bb8146000004e80c3818c031a06200c9017302d205b80b50174000000000c1017802c805680af818e02d605180b30191031806340c4019202e605a40b7016a02e800000c1000002f005f40c18164, 0x8ea00000000000000000000000191030e06300c6816402b4057c000016902dc05a80a300000a6014a40c98000000000000c88187031806340c4019202e605a40b2000002b4057c0b2818202f000002918475000000000000191030e06300c68188032405cc0b4816e02d400000b2015a02be05e00be8146, 0x121c240848d0a52000029e84870902148c23a8000000000000c9815200000000000016402b4057c0b28188000006480a300000a5211d400000000326000009d8152031606440c3816402b4057c0b2800002e605a40a300000a6211d422505130a7a11d4000048d091014c02948000090212342948523, 0xa62120424684880a60118800004a10a62144c2438481091a14a423a8000000005d800000000000000009d0000000000000000000031205d40a901760000064c0b2015a02be05940c88187028c00000ba8000000005480c9818a02ec05900ad015f030e06300c68000028c000029b8475089412342440513, 0x2b4057c0b2800000000518243848108ea14dc243853d08ea06280c48000000000000b2015a02be05940000000028c00000000475091000002a184750902123424400000000121c240848d0910147c23a8000090e12042468488000011d47d60f90000000002438481091a000029884750a6e12840000000, 0x15f02ca06380a3015a02be05ac0c2014602c805680b28000000005180c7016402be05940000189028c05ac0c2015a02be05940ba8000028c0610000016402b4057c0b28000000005180a90000031205900ad015f02ca00000c981460a62144c294800002a405d40000164]),
  (6, 42, [0x30600000000166031c05ac00001840000000000000000312000009d800003140590000015a02be06300c6818803240518000000000000000000000000000000000000000000000000000000c800000000000000000000000000000000000000000000000000000000000000000000054000000000120000, 0x28c0000244052300001234297847500001204244051208ea0000243848d0a2e144423a91b91f2047008dd0f901f663eec8ee11ce1f743eb07d98fbb1f7a148c00000000000000000000000000145c28e84870902123429a80000000144429f053c090e1204246800008ea05b80b5015102aa052c0a8017d, 0x2ea05900ad015f000005940000191030e0518000048d08ea0000240851208ea46e87c80fac1f663eec29180000000000000000000a2412042468488000005a40b70155029605400c1017802fa060c0b3000002ee0638000016b03080000000000002a405d40bb000002c80568000015f0322061c0c6018d, 0x18e02d605480000000027605900ad015f02ca00000000000000005180000523000014a40000503000014bc000048d0000150428b80000916000024084880a2200002570000090e123423a817302d2052c0a80000000006080bc017d030600000c58000000006380b58184000005480bb0189, 0x1f743e4080891bb23bc493c7c800000000000029180000000000029805290a460000246851d08ea000029485230a5e0000240848d0a76000023a851e0a24145c000053b0a6a1204000048d0910144828b8511000014d42a0848700001204246847502a205540a8016a02e80000000018202f005f40c18000, 0x147828904020a2e1204246840202aa052c0b4816e02d405d00b30000030405e00be818302ec0000000000002a405ac0c2013a02c805680af8165000000000000000028c493c7c8000000000000298848709020000289853d090e000023a84ae0a6014a400005170a2247007c811d51f743eb08ee91ec, 0x31200000a300000a4600002890402091a10080a5815002e605a40b7016a02e800000c5018202f005f40c180000000054809d018e02d606100ad015f02ca06240ba80000000051829b84750000163029800000a5214c029480000a4611d48e711d523aa47747c811dd249047947c800000000148c0000000, 0x8ea46e47c80fba1f583ecc8e70fba1f583e4029180000000000000000000000144828b8481091a14d400000000a2e14442438481091a000023a80000a7814ec24504a10a3e0000240848d02a00620000017302d205b80b50174000000000c1017802fa00000c18000000000000c7016402be05940000000, 0x12042468000090e120423a8fac1f663ee87d60f900a46000000000000000000028f0512091a1220000018c031a06480b3017302d205b80b50174027400000c10178000005f40c18000000005900ad016503160000000014600000000240848d0000121c24084750000148c2438511, 0x89211d47d98f901f5842207c811e4238046e88e412651f583ecc7dd91d523724c147dd0fac26b2422029a85410000122400000000a3e14dc00000000000128429885130a7a0000240848d0a52148c29780000314000000000000000000009d000000000000000000002f000000000000000000000000000, 0xa821284200800008c400002438481091a1220000053108ea47008dd11ba23903e402a105360a7814ec29a80000000128400000000a3e14dc2438481091a1220289853d08ea3f007ee11f1238e3e408f18fb3234e3e4029b053c0a7614d42a0800000000000250851f0a6e000020104870902123429e8000, 0xa3a000029b053c090e120424684880000000000004750a22147420085420a6c14ec29a854108c2121c240848d0910147c29b80001f583ecc7dd0fac1f2047008dd0fba1f58147400005420a6c14f029a8541000000002250487090212342440000000011d47d613c9237447388ee80000a8414d829e053b, 0xa22147400004751f583e40297800000001478243848d0a3a00002a1053608ea1284000051e0a24145c240848d091014d829e053b08ea000028f05120a2e14442438481091a122029d85350a8211d428f05120a2e144428e8542090e120424685350a820000000047523e23e408dc91c01f74144828b8511, 0x2d405d00000152030400000bc017d030605900ad015f02d6061000001460a62144c23a85130a7a118423a848d0910000029805290902123424405290a4611d42438481091a148c297846208ea14c02438481091a122028f051208ea14a429184870902123428905170a2211d4291852f0000121c2408517, 0x13ac2a28000094200000c8818c031a06200c9013b02e605a40b7016a02e80000000000002c805680af81650000062c0a30000090212340c88187031a06200c9000002e605a40b7016a02e800000000000030405e00b2015a02be05940c7016b028c14d8000048d030e06300c40192000005cc0b4816e, 0x191030e06300c68188032405900ad015f000005b80b501740314051800004a208ea00000000191030e06300c68188032400000b9816902dc0590000015a02be05940c1017802fa05980000187031806340c40192000005cc0b4816e02d405d0000016402b4057c0bc017d030605182468475, 0x312054800000000000062c0b2015a02be05940c40192000000000a300000a0812300c481750000054809d80000322061c0b2015a02be0594000000002e605a40a304620a52148c0ba8000000000000a90191030e06300c6816402b4057c0b9800002d205b80b5014608c414a429180000a4614bc23a8000, 0x120424685290a4614bc000018a000000000000000000004e8000000000000000000000002a406240ba800002c805680af81650322061c0c60146000000002918475000000000ba8000031405d80b2015a02be061c0c6018d031000000a304ec000011d428f80000a7a11d42458000091a14a42918000, 0x28c144c243852302a40000000018902c805680af8165000000000c881460000000023a91f11f200000000000008ea1234244051f0a6e0000240848d091000000000475090e12042468488000014c423a8537090e120424684880a2614f423a80000804121c240848d0a7a00002248475094214c4289853d, 0x30605dc0a3015f02ca00000c7014602b4057c0c7016b030805180b2015a02ca06100000000028c12042468529000005900af8165000000000000146031c05ac0ad015f02ca00000c48175028c05ac0c2016402b4057c0b28175000000000a30513090e12040c20000027405900ad015f02ca00000000000, 0x17d]),
  (6, 48, [0x5f40c18000000000000b3018e02d60610000015200000000000018902ea05900ad015f031806340c40192027405180000000000000000000000000000000000000000000000000054000000000000000000000000000000000000000000000000000000000000000000000320000000000000120000, 0x2fa060c0000166000000000c7016b02a40000000000002ec00000b2015a02be06440c3818c031a06200a3056e08c412282438000091a151028880000902122023a851d0000121c246848a08ea3ef47c80fba1f583ecc8e391b91f7447380000536000011840000000000005b80b5017402a205540a58150, 0x2fa060c0bb8000000000000a9016b03080000000000002c805680af8165000006440c3818c028c148c22504750902000028b8511090e0000288851d08ea145c0000481091a14ec29a91ea1f203eb08dc91c023803ee87d611d5000014d8000044900000000000016902dc05a80aa814b02a006080000178, 0x14a424400000a24148c24680000a2e11d42978481000014442a1047523e43e408dc91c023743eb07d98fbb239c47708e711d51f6647b000000000a6c000000000000000145c2a100000a78120424684880000144429b00000a76121c240848d000011d40b9816902dc052c0a80000000000000c10178, 0x2ea0518291800009d6147800004810a3e3eb09ad11c8239c394c00005360000000000005120000121c24404750000145c000048b091a14c4000047502ee05cc0aa815002e800000000000000006080bc017d030600000c50152000006380b58184000005900ad015f02ca06240ba8000032205182468523, 0x91a11882438481000011d429184870000144423a85170a2200002438481091a3eb07c811b91f743eb020080000a6c118400000000000144428e80000a6a121c2408475000005440aa814b02dc05a80ba0000000000000b3018202f005f40c1815200000000000018e02d600000ad015f02ca00000000189, 0x9021234244044a090e1204246846208ea14a429184870000145c28884ea0a3c14480000481091a14ec8dd0fba1f96475476500000802000029b044908c200000000155029605400b4816e02d405d0000016602ec00000c1017802fa060c000013a000000000b2000002be05940c58000000000000a30481, 0x910144828b85110000120424684751f663eec8dc91c01f6647008dd0fac1f20100400000000a6c11840000000000014d829e053b000012842450481091a00000a58150000005cc0b4816e02d400000ba00000000062c0c1017802fa060c000000002c805680000165030800000000000028c00002008000, 0x18202f005900ad015f02ca04ec000018e02d605180000536000015080000481000005400c40192000005cc0b4816e000005a80ba013a02a400000c1017802fa060c0b2015a02be00000c7016b030800000a3040100000000240848d0a4611882438481091a000023a851e0a24145c000048d, 0x1f20000000005360000000000005420a6c0000240848d0910000029b053c0000121c240848d000011d40c3818c031a0648000000002e600000b4816e02d405d00000000000005900ad015f02ca04ec000000000000518288853508ea14ec2438481091a06300c68188000005980b98169027605b80b50174, 0x31006480a90000000005cc0b4816e02d405900ad015f02ca06080bc017d00000518000048d000006440c3818c03100648000013b000005cc0b4816e02d405d0000016402b4057c0bc017d030600000bb81460902123400004870902000023a8512090e000029e047523d63e407dd0fac1f6646e87dd0fac, 0x121c240848d0a52148c297840108ea00000000000000000000000000031000000000000000000000000000000000000c501760000000024384810a6c1184000000002ea05980c8818c031a06200c900000000062c0b9816902c805680af8165000000000c10178000000002408000000006440c3818d, 0xa62144c29e84750a8214dc2310401090e120424684880a2614f4224846108ea3ecc7dd8fba1f5847c89ac8fba27063e4028f8000000011280000531090e120424684880000000029805290a6e128400004620a62144c29e84870902123424405300a52148c23a8fba2390000000004a10a62144c29e8402, 0x8ea121c244053b0a6a150400004750a84123429a85410000147c29b84750a6c120424684880a3e14dc000000008ea47947c811c924143e4029e048709021234244000000000000000047523ca3e407d98fbb23c814ec00004870902123424400000000000029884750a6a147c29b8487090212342440449, 0x31605900ad015f02ca0000000017302d205180000000031200000c88187031805dc0c6816402b4057c0b2817302d205b80b50146000006240ba8191030e06300c68000031006480b2015a02be05a40b7016a02e805d80a30517000011d428880000a8411d424685420a6c14f023a84810a6c14f029d8535, 0x27605900ad015f000005940c88187031806340a30152000000000c5018902c80568000015f030e06300c6818803240518240848d0000140c2760000091814c428980000a5210040000152000006240ba800002c800000ad015f02ca06200c9000000000518289853d08ea0000000015202ea04ec0c88187, 0x30800000000000028c14c40000475090200002468529000005900ad016502ee0000000000000000518298800008ea04e80c7016402be05940000000000000000c48146031c05ac0c2015a02be05940000000031205d4000014602d60610000016402b4057c0b2800002ea00000c88187028c06100c50176, 0x2f005f40c1814602fa060c000018b028c057c0b2800002ee06380a3044908c211d400000000a6014a424405300a52148c23a848d0a52148c297840108ea0000000000000000000000000002b4057c0b2818e02d606100a3000002c805680af816b]),
  (6, 66, [0x2aa052c0a8017d030600000bb818b00000000000000002cc06380b2015f031806340bb8188032400000000000031205180000000000000000000000000000000000000000000000320000000000000000000000000000000000000000000000000000000000000000000001500000000000000000120000, 0x31006480000000028c121c240848d0974121c2408475091214c0243851208ea14c029485230a2e144423a85230a5e15b828e851f0a6e1228249849f0a24121c240848d0a6a144c24c8493093e14f02438481091a14f423a85170a22126429a85410a26121c24685290a4605b80b50174000000000000151, 0x2fa00000c1817600000598000016402b4057c0b58191030e00000c6018d031006480a304890a60147829805290a2411d429485230a2e147c23a8499092614d8240848d091005a40b7016a02e800000a88155029605400c1017802fa060c0c58000000000000c50166000005900ad0191030e06300c5818d, 0x5e00be818302c805680af8165000000000c7016b000006440c3814608041220201017502e605a40b70155029605400000152032606280c10178000005f40c18166000005900ad015f02ca06380b581910000061c0c6018d028c128c000000002e605a40b7016a02a205540a58150032605480c10178, 0x91a14a42918000031205440aa815002d405d00000000000000000c98000000006080bc016402b4057c0b28000000000000c5818e000005ac0a310d226f2000000000000000120428b80000000145c24080000a76000028f84890000144c251818902ea05cc0b4814b02a000000a901760000064c0000182, 0x2be0594000013b00000000000000000000518000052308ea47388ea938021c042d8000000000000000000048d0a24145c0000000090e123428e80000a6c000028b8481091a000029e0475000014442438481000014ec2a084750804147429b8487080414d4289853d08ea000024f85350a8200002750481, 0x23e63eec8ee11d51f6647388ee8f901f58475473093681f20164c00000000000000000000000000122428f0487091a147c2a100000000147828905170902122029b000008ea000028905170a22121c246853c0000150423a817702a205540a5816902dc05a80ba0000000000000c58166000000000b2015a, 0xa5211d48ea91dd0b0e000000000000000120428905170000000028f048d0a3a000029b015102aa052c0a8017302d205b80b50174027400000b30000000005900ad015f02f005f40c18000000005dc00001460000000025d84750000140c2980529000014a4291852f0a860000240848d0910147828b91c8, 0x8ea42309f491e32316439c7d991e521ea3e407d611c9235646e47c804990926127c29a85410a2614f40000000000012240000000090e120424685290a5e00002a18462080211d40000000000000000000000000004e80000000000000000000000000000000000000000000000000000000000000000000, 0x128400005360a7814ec29a85410a26121c2408532091a12202008000000014c02948523238046e824f80000a8414f029d85350a82144c244844a090e1450240848d0910000000005290a4614bc23a8493093e14d829d85350a82144c29e80000912000029f04870902123424405300a4614bc200844a, 0x28e851f0a6e00002448542090e120424685350a8213a8289853d00001124230847523e23e408f191ea1f2045788a8108c20fc3ee87d60fb323804cb08dc91c01f743eb086911d50a3e14dc00000000a8414d829e04870902123424400000a7a000000000000000112423a91b9238046e88e4139f, 0x9121478243848d0a3a147c29b8000000000002a100000a6c11d486c8f900a3c144828b8481091a122023100000000150829b00000a7814ec23a85120a2e14442438481091a122000005420a6c14f0000053b0a6a150423a8fac1f66144428e851f091200002438481091a122029d85350a041504289853d, 0xa3c144828b85110a3a147c23a91b91f20460485b10a8231045e88c091d5256a46208bd10af1f20162000000000000150029a0546000000000000558090e120424685120a2e144428e851f0a6e000023a85561f583eec00004870902145c288851d0a3e14dc0000402000015b823a90d91f2043488dc8f90, 0x2dc05a80ba016600000590000015a02be05940c1017802fa060c000018b028c000029805290a6014a429184750a52148c297854308ea148c29780000802000023a91ce23ba14bc00005430000112800004750910150c000000008c414782890475091a122000000000a3c144828b851108ea12042468488, 0xa78120424680000a6a144c24380000a4605400c40192000000000c4817502e605a40b7016402b4057c0000165000000000c98000030405e00be814b02a000000a9018902ea05cc0b4816e02d405d00b2015a0000057c0b28193000006080bc017d0306051829b0000091005540a58150000005d40b98169, 0x2d405d000001460322061c0c6018d03240598000016402b4057c0b9816902dc00000b50174031405d8000014623723e4000000000000120424685350000121c240848d000011d40c3818c031a0620000000002cc06240b2015a02be05b80b5000002e8000000000000276064c0a311c0237400000000000, 0x189000005d40a300000a8211d40000481091a14a4000018e02d606440b2015a02be05940000000000006240ba800002e605a40a3018e02d606440c3818d02c805680af8165031406240ba8173000005a40b7016a028c05ac0c88187031806200c9016402b4057c0b2817502e605a4000016e, 0x4e80000000000000000000166000005900ad01650322061c0c6018d031006480000146000000002570481000005980bb016402be061c0c6018d03100648000013a000000000a300000a7611d40000481091a122000004870902123423a8000000005980b5815a02be05940c40192, 0x8ea1504289853d00000000289853d00001124230847523e23e408f191ea1f2014f40000000000000002248475091a12202008000000014c02948523090212342440000000014a4291852f08ea121c240848d091014c0291852f0802112823a8000090e120424685290a5e00002a18462080211d40000000, 0x518294852f08ea05f40c18000000000000c58000028c14a4297847502be05940000000000005dc000018e028c05680af816502760000000018e02d606440a3016402b4057c0b28000031c05ac0c8818703180518000016402b4057c0c7016b0322061c0c6018d0310051829e053b08ea14ec29a8541, 0x32604ec0c10178000006080bc017d028c06080bc017d030605dc0a3017802fa060c0000000]),
  (6, 90, [0x6240ba800002a205540a5815002fa060c0b2015a02be00000c6018d03100648000000002cc06380b58184027405180000000000000000000000000000000000064000000000000000000000000000000000000000000000000000000000000000000000000054000000000000000000000000120000, 0x2d205b80b50174000000000000000000006240a88155029605400c1017802c805680af81910000061c0c6018d031000000b30000027406380b58146090e120423100000802144c230849f0a22000029a80000932124c000058c0000148c2a204a0000014a4000056e091405b80b50174000005480000000, 0xa220000246853c0a7614a4000052302e605a40b7016a02e800000000000000005440aa814b02a00000000016402b4057c0b28000000006440c3818c031a06480bb8000000000000a3049f0a2e000000004010a2600002498511000011d400005110926000029480000a46147424c80000a4600002978475, 0x5290a4614bc0000481091a12200000517090e120424680000a2211d424c8493093e000028984890a843ef07c811bb237247007cf0fb31f7647707cb8fac1f6647387c80fa51f743eb08ea91f21f20000000000000a26000000000000000128024c8493000014f42a1053608ea00002890517, 0x6440c3818d031006480a311d51f20000000000000902123428b80001f6647387d611d51f20000000000000a2600002988513092600002948000000005cc0b4816e02d405d00c5000002a205540a5815002ea00000b2015a02be05e00be8183000000000c88187031806200c90000000005188f90f90, 0x8c4144c23a8513000011242308184031405d80b9816902dc0554000014b02a00000000016402b4057c0b2813a000006080bc000002fa060c0b30191031806340a300000a26112424980000a4600000a9000002e605a40b7016a02a200000aa814b02a000000c4816402b4057c0b2818202f005f40000183, 0xa2614f4275047523d83e408dd91ba1f203ecc7e58fbc23ca0000289800000000000230800009260000240848d091014a42918000093200002438481091a148c297800008ea05ac0c20000000005cc0b4814b00000540000000002c805680af816502ea00000000000030400000bc017d030600000c38146, 0x2fa00002a204750000145c288851d23723e408e011f41f20144c00000000000000000004870902123429a8000031c05ac0c2000002a205540a8000002d405d00b2015a02be0594000018902ea00000000000000006080bc017d03060518244800008ea13a8000051208ea145c23105310a2612242468000, 0x2ee05440aa814b02a006100b2000002b4057c0b7016a02e800000000000000005980c48175000000000c501460a24144423a85170a3a14c423a84930a7612042468529000006380b5815102aa052c0b4813b02dc05900ad015f02ca00000000000031205d40000166027600000c10178, 0x2d405d00b30176000004ec0000000028c000028e8475238e46e42898000000000000a88155029605400c7016b02b400000af817302d205b80b50174000000000b30000031406240000175028c147800004750a24000025d04750a2e0000251853108ea47787c80e46205a3e408e011ba23904d680000513, 0xa460000000048709021234291852f000011d40a58150000000000b2015a02ca00000c20000000005cc0b4816e02d405d000000000000051800000000a6214f48ef12640a260000000000000001204244052900000000243848d0a46000023a815502960540000000002c8057c0000165000005cc0b4816e, 0x93e14ec29a84870902123429485230000000028f800008940000200847500000000000000000000000000016b000000000c501760000000000000000000000000000000000144823a84620a62144c24480000a2614f4257047523d83e408dd91ba1f20144c0000000000011840000000090212342440529, 0x902123424405360a7814ec29a85410a52148c2978475090e120424684880a7614d42a084020a4614bc000044a08ea15082438481091a14d42a080000a6014bc24480000a3e14dc23a91dc239c47388ea8f900a6c14f02438481091a122029805290000000024485370000000023a91dc23aa47388ee8f90, 0xa24145c28884750a2e144428e800008ea144428e8000000014c423a851d0912000029885130a7a11d429885130a7a00002448461000015088dc8f900a2614f40000000000012242a1053608ea46e47c8053d0894000000000000a8414d829e054108ea123424404010a8414d829e053b0a6a14c02948523, 0x5360a7811d4000018702c805680af8165027600000000000031c05ac0b30000000005cc0b48146031806340b2015a02be05940bb0000031c05ac0c2000002cc05cc0b4816e02d405180a80188032405900ad015f031c00000b5818402ec00000b9816902dc05a80ba0000028c14782890475, 0x30e06300c681920000059809d0000000006380a3053508ea00000ad015f030e06300c68188000000000000166000006380b58184028c12242a1047523e44e107de118c1f20000000000000000150829b054108ea00000b2015a02be05940c4019200000000000000002cc05ac0c20000000005188f90f90, 0x6080bc017d030606440000146000006080bc017d030600000c3818b031805180c1017802fa060c0000191031805dc0c68188028c05e00be8183027406440c3818d000006200c90000028c112423080000a52148c297800002fa060c0000191030e06300c40000032400000000000028c057c0b28191, 0x176000006240a30000031205d40bb014602ea05980000000030405e0000044a08ea000028f853708ea122429b8000000011d428f8000089400002008475000000000000000000000000000000000005980c1017802fa05180000000]),
  (10, 20, [0x1a])
]

private def rChunk_3 : List (Nat × Nat × List Nat) := [
  (10, 30, [0x90200007dd0f900a080000000050300003ee87c805030000000028200000a3e00000a5815002fa060c0b58184031200000ba800003260000000000002a40590000015a02be0518000000000000000000000000000000000000000c80000000000000000000000000000000000000000000a800900000000, 0x5ac0c20189000005900ad015f028c000000000000a3e00000b4816e030405e00be818302d600000c2018902ea00000a9016402b4057c000014609d813ac00004eb09d8000028f800002a006080bc017d030605ac0c20000031205d4000000002ec05480b2015a0000057c0a3051f000000000000487, 0xb24150c25084870902123423a91c01f6647707d60f90239c3ee87d98f9023aa3e807d60fb31f20000000000000000000027505020a3e00002ab856f0a66145429f859300000000000000000000000000000000000000000000002ea000000000000000128c252051f000005cc0b4816e030405e00be8183, 0xa22121c240848d0aac11d429785170a22147429a8487090215b824684750a2e144428e853b0a82128424385320902123423a85110a3a14ec29a80000892128428a04870902123423a851d0a7614d42a080000000100429f04a1090e120424684751f663e407dd0fac1f6614ec29a8541000000000000000, 0x57c0a30000031805cc0b4816e030405e00be8000030605ac0a9000002b4057c0a30481091a11d42508487090212342898530090e120423a85300a52148c243848d08ea3eb07c80fba1f663e407d00fac1f663e4000000000000000000004eb0a0614a4291852f0a2e120424684750000148c2978517, 0x9d6140c28f80000aac15b829905140a7c1648000000000000000000000000000000000000000000000000051f000000000000191030e06300b9816902dc00000b2015a02be00000000191030e06300b9816902dc0608000017802c8056800001460000061c0c6017302d205b80c10178000005f40c18164, 0xc8818702c80568000015f028c000027505020902123423a8000090e1204246855808ea14d424384810ae0123423a85410942121c29a0481091a11d40000449094214582438481091a11d400000000802150025084870902123423a8fb31f20000000000000b28150c25084870902123423a8000, 0x2a405900ad015f028c12042468475090e120424684750942121c240848d08ea150c25084870902123423a8175000000000000000000000000000000000006280a9016402b4057c0a300000a3e00000000000000000000bb815202c805680af8000028c000024684751f663e4028f8000000000000000000, 0x2b4057c0a3000002c805680af8146000005480b2015a02be05180000193]),
  (10, 40, [0x2d606100c5000002ea05900ad015f032205182b780000b48169000005700ade00000b7014b02a000000be8183031c05ac0000184000006240000152031405900ad015f031805180000000000000000000000000000000000054000000000000000000000000000000000000000000064000000000120000, 0x5f40c181640000057c0b281460a28145828a800002a005a40b7000002d406080bc017d0000060c0a9016b000005680af8165028c000029a05330000052c0b7016a000006080bc017d030600000c7016b02a400000b2015a02be05940a3054400000000000015502a00608000017802fa060c0c70000, 0xb0e00000c98187031800000c6817302d20590000015a02be05e000000000b28164c000019103180634000017302d205b80b5000002c805680af8000028c155800000000000061c0c68173000005a40b7016a030400000bc016402b400000b281460000150029f8000031805cc0b4800002dc05a80c10178, 0xa82150c24384a20902123424404750918150c25084010000121c240848d0910000023a9305231c000028f8537000012842988487090200002468529232c41f8857908c1f20000000005440a2a16502a0058c0b4814502c70000000000000000000000000000000000000000000000000000000000000588, 0x30e0518000000002ea05480c9800002c805680af816500000518844917c0000000000000000000064c0c88000030e05900ad015f000005a40a300000000128c246848808ea1408240848d0a6a13a823a848709021234276048808ea14d424384810a0812342440475000000002510516097612bc2750502, 0x6100ad015f000005940a3000002a405900ad000002be05940a3048d091011d42ca05400b181690240848d091011d42c6848709021234244000008ea12842988487090200002468529097412b827585030a2c12280000000000000000000000000000000000000000000000c4817602c800000ad015f, 0x2458000000000000000000000000000ad0165028c0000000016402be05940000146]),
  (10, 50, [0x2fa060c000018e02c8057c0b28189028c05a40a58150030405e00be8183000005480b5818402b4057c0c88187028c05b80aa814b02a005f40c18166031c05ac0a9000002c805680af818c031a0518000000000000000000000000000190000000000000000000000000000000000000000a800000120000, 0x31806340b2015a02be05b80b50146030e06340c4017302d205b80b2015a02be05e00be818c031005cc0b4816e02d405d00b2015a02be05940a3015002e605a40b7016a02e806080bc016402b4057c0b58146029605a40b7016a02e806080bc017d030605900ad0165000005180aa815002d405d00c10178, 0x15a02ca06100a3016402be0594000014602d605680af8165032205180c2016402b4057c0c3818c028c05480c4816402b4057c0b28188028c00000c8818702c805680af817302d205180c48187]),
  (10, 70, [0x2c80568000015f030e06300c681460000000029a90121f9c14d40000000000000000b7016a02a200000aa814b02a005f40000183000006280b2000002b406300c6818803240518000000000000000000000000c8000000000000000000000000000000000000000000000000002a0000000000000120000, 0x14d428b00000a2a00000a8815502a000000b501740000062c000016402b4057c0b280000000062c0a305330a6a000029a8534000014cc000017302d2052c000015002ec00000c1000002f005900ad015f000005940c88187028c14d40000000000005a40b701550000052c0a8018202f000000be8183, 0xa6a00000000000031806340c9000002c805680af816e000005a80ba018a028c000029a8000000000000a5815002e600000b4816e02c80568000015f02ca06080bc000002fa14d42a0053f000005540a58169000005b80b5017402c800000ad015f02f005f40000183028c123400000000000145429a8000, 0x23d43e407d60fb3238e46e400004bb095e128829a80000000000000004870902123429a84a20a8200002248475091814ec29a8487090215b824684880a6014a425d05231ca8404429a85410000121c0000481091a14a429180000a5e11d40c38000000000000000000000000000000000000000000000000, 0xa08000028180000322061c0ad000002be05940000173000005a40a30000030e06300b2000002b4057c0b98169000005b80b501460a2e144423a8000097412b825185110a3a000023a80000a3a00002a10536000011d424684880a6c14f0000053b08ea120424684880a76000029a854108ea47c47c811e3, 0x91a122029805290a46120424685290a4614bc23a91d51f203ecc8f88f901f58478c8f50f90000000000000000091415b80000000000000000000187000000000000000000005900ad0187000006300c68188028c00000000481000013b000004eb00000000000016402be00000b28188032400000000146, 0x9161408000000000000000000000002f005f40a30000000005f40c1817700000518000015f02ca00000000191028c00000ad015f032200000c3818c028c14d42a084750a8200002248475]),
  (10, 80, [0x2a00608000017802c805680af8000032206300c680000310051823104610a5200000b7016a02e805440aa814b02a000000be818302c80568000015f031a06200000192027405180000000000000000000000000001500000000000000000000000000000000000000000001900000000000000900000000, 0xa520000000018a02e605540a8017400000590000015a02be05e00be8000030606440a300001eba4754000000000003d748ea80000000000023a859308c214a40000000000005cc0b4816e029605400000000000005900ad015f02ca000009d8187031800000a3046208c214a4000016902dc05a80aa814b, 0xa7814ec29a84750926127c2a104870902123429a8541000014c02948499092614d829e04870902123424405300a52148c23a84a00932127c29d8535090e120424685290a4614bc2008475031400000000000000000000000000031600000000000000005f40000000000039148ea8000000000002518461, 0x5440aa814b02dc05a80b2015a0000057c0b2818202f000000be81460a4614bc23a852f0000112823a8488000014782890475091a122028905170a2211d4240848d0a2e144428e800008ea121c24085110a3a0000000054208ea1448243848d091011242a105360a7811d428b8511090212342440536, 0x91014c0294852308ea14ec29a84870902123429485230a5e100423a818b00000000000000000000000000018a000000000000000000005400c4019202b4057c0b4816e000005a80ba0176028c000023100000000118400000000a5200000aa814b02a005a40b2015a02be00000b28000000006080000178, 0x1460000061c0b2015a02ca05dc0000173000005a40a30000031806340b2015f02ca05cc0b4800002dc05a80a305170a2211d4288851d000011d428e80000000150823a84880892150829b053c08ea123424405360a7814ec29a8475090e120424685350a82000029805290a78121c240848d, 0x2f005f4000017802fa060c0a3000002fa060c0000187028c00000af8165032206300c681460a7614d423a8541000014c029484880a6014a42918475091a14a4291852f080211d40be800000000000000000000000000000015a02be061c0c6818803240518000052900000000000016402b4057c0c40192, 0x182]),
  (10, 90, [0x2960540000016402b4057c0c88000030e06300c400000324051822504490a4600000b7016a02e806240a88155029600000a8016402b4057c000018c031a0648000018e02d60518000000000000000000000000c800000000000000000000000000000000000000000000001500000000000000900000000, 0x17700000000000000002f000000000000094611242918000030805cc0b4814b02a005900ad000002be05940c10178000005f40c88146000011282248523000005cc0b4816e02aa052c0a80164000005680af817802fa00000c88187031a00000a3044a0892148c000016902dc05a80a88155, 0x912144c29e8475090e123428e85310a2612242a1053608ea127c240848d091014f42a105360a7814ec23a8499093e121c240848d091014ec29a85410a52148c2500493093e121c240848d0a6a150429485230a5e11d428984990926127c2438481091a14a4291852f091214dc23a8176000000000000000, 0xaa814b02a005680af816e02d400000ba0166031205d4000014608920000291800002d605440aa815002c805680af800002ca05d40000182000005e00be852f0a3e11d40000537000011d428f84890a3c144823a84880a3c144828b851108ea123428905170a22147429884750902145c288851d, 0x8ea122029e85420a6c14f029d847509021234244053b0a6a15042948523090e120424685350a8214a4291852f08ea127c2438481091a14a4291852f091214dc23a8177000000000000000000000000000176000000000000000089200002918000029605400b2015f02e605a40b7000002d405d00000146, 0xaf8187031806200c9018e028c0000000015a02be05940c9016602d606100000146000005900ad015f031c05ac0b30173000005a40a3000002a005900ad0165030805cc0b4800002dc05a80a305170a2211d4288851d0a6211d428e84890a2614f423a85310a2612242a10536, 0xb3018202f000000c1017802fa0518000017802fa06440c60146000005f40c88187031a06200a3053c0a7611d429a85410a52148c2a085290a4614bc23a85290a4614bc244853708ea05e00000000]),
  (14, 28, [0x1a]),
  (14, 42, [0x30405e0000017d030600000b5815200000568000015f028c14cc29a0535000014d429980000a6a000029a00000a6600000a5800002a005f4000018302d600000c2018900000590000015a02be0518000000000000000000000000c80000000000000000000000000000000000000000000a800000120000, 0xa6a164c0000535000016500000593000005cc000016902dc00000c10178000005900ad0000028c000029f85400a6a000029a853f000014d40000540000014fc0000169000005b80c1000002f005f4000018302c800000af8000028c145428b0535000014d428a80000a6a000028b00000a2a00000a80000, 0x90e1204000048d08ea12c09df90af0a3a000029a848700001204246800008ea3ecc7c811e31f743eb08e391b923803ecc0000535000013a828b05020000145000000000a7612882a084a10000121c240848c091a11d400001870000000000000000000000000000000000000000000000b26165029a8000, 0xa2a140c00005160000000000000000000061c00000000000000000000000000000029a8587000000002c400000b0e00000c6000002e605a4000016e02c800000ad015f000012042c704750000145800004eb090e169824684750a08145c2810481091a000023a8587000000002c605350b4812ec28884ea, 0x2b400000af814600004e548f180000000000000001910000061c0b2000002b4057c0000146091a11d425d0481091a000023a80000b1a14d42d284ba090e1204000048d08ea13a829a848700001204246800008ea15042508000090e1204251048d08ea3ecc7c80fac1f663e408f891e31f743eb000004eb, 0x57c0000146091a11d40000fb31f200000000051600000000000000000000000000015a0000057c0a3000000000590000015a02be00000a30481091a11d42d204bb095e00002438481091a11d424605a5097412b80000000091400000000000000000000c3800000001634258058e000005480000164]),
  (14, 56, [0x30400000bc017d0000060c0b2000002be00000c88146000014a42c9846208c4165023085930b2611842ca04620a5200000b7014b02a000000be8183000005480b5800002b400000af818c000005180000000000000000000000000001500000000000000000000000000000000000064000000900000000, 0x93e14ec27505410a62121c240848d0a523eb07c811b91f6647388e00fac1f663e408dd0fba1f583eec7c800000000000025d0000000015102b780000b1812bc0000000000000000c50000000005f40000000000000000c58000000014a4251846208c4129023084a30946118425204620a5200000aa8150, 0x118400004620a5200000a5816e02d400000c10178000005900ad000002ca00000a30fbb1f2000000000000090212342918000090e1204246800008ea148c24384810aac144423a852f0a24121c2b7048d091011d428905170a220000240848d0a6a11d428b85110a3a14c82438481091a122023a8493, 0x5020aac15b82888481091a000029a84750000147424384810b181234244053208ea14ec2a085310960121c24084ea091a14a40c5800000000000000000000000000000000002fa000000004610000118400004620a5200000a8016902dc00000b50164000005680af8000028c00000000461, 0x902123429a8475090e1204246848808ea15042988487090212342948fac1f20000000005560adc000029904ae00000000000000003160000000018a0000000000004620a5200000c6017302d200000b2015a0000057c0bc00001f66473800000000000120428884750a88121c24684880ae011d47d991ce, 0xbe800000000000000015a02ca0518000000002c8057c0c38000028c14d423a8000091a12202c60475090e1204258048d0a5206280000000000000000000000000006100ad015f000005940a30000000006440b2015a0000057c0b48000028c12342440475]),
  (14, 70, [0x2a000000c10178000005900ad000002be00000c381460000148c000044a08940000224800000001124000044a0a4600000b70155029600000a8017d0000060c0b2000002b400000c6018d00000518000000000000000000000000c800000000000000000000000000000000000000054000000900000000, 0x91a14d42a084750932124c29d853e0a6a121c240848d0a52148c7d991c71f583ecc7c811c01f7447388ea85870000000025700000aae15100000000097616900000000000000000bb0000000005e00000000000000000bb80000000148c251844a0894129022484a309461124252044a0a4600000b4814b, 0x2be05e0000017d000016202248587089216202250523000005540a8016a000005d00b2000002b4057c0000165000005182c300000000123429184750000120424685120aac11d424384810a2e15b828884750a3c121c24680000a3a14d823a85120a2e1204000048d091014ec23a849f0a22121c2810481, 0x91a147429b000008ea3ecc7c8000000001558275056e000012042468488000014ec23a8000090e120424684bc0a6a150428104750a7614d424385a40902123429f05290a4605dc00000000000000000000000000000000001780000000022480000892000022505230000052c0b4816e000005900ad0000, 0x2be00000b981690000051828e853608ea1234244053b08ea120424685350a8211d429a84870902123429485231f66471c00005560adc000000004ba0a7c00000000000000005dc000000002ec000000000000894148c000018c02c80568000015f02dc00000b501460000000000005570a2e144423a8544, 0x17800000000000000002be06440a30000000005680c3818c0000051829d8475000014d42a084bc08ea120424685a40a52148c0bb0000000000000000000000000000b2015f02ca00000c40146000000000c3815a]),
  (14, 84, [0x52c000015002c800000ad015f00000644000018c028c14cc29a0536000014d829980000a6c000029a00000a6600000b7016a00000554000014b02a000000b2015a0000057c000018d031005180000000000000000000054000000000000000000000000000000000001900000000000000000120000, 0x23c84c948d58536000000000000000000005540a5800002c800000ad015f000005940c1000002f0000029f85400a6c000029b053f000014d80000540000014fc000017302aa00000a8000002c80568000015f02f000000be8000028c145428b0536000014d828a80000a6c000028b00000a2a00000b4816e, 0x23e43e408e391b91f20128829b00000000145800000000a2813a824384a20902123400005350a821230294800026e441f88f2131e20fc127c00004870902000024685290000148c0000475031000000000000000000000000000000000000000000000000000000536264a46ac0000536000000009c011ab, 0xc400000000000000000000000000029b05460916122c2a2848c0a8c00000a801640000057c000016902dc00000b501460000144827504750946145800000000a2e0000288847500001444000051d0a84000023a90af270c151000004bb095e14d80000000091a1558244053609d814f023a858c, 0x594000017302d200000a3051108ea000028e8542000011d425d04ae0a6c000000004880a6c12b829e04750aac120424680000a6a15042510529090e1204000048d0a520000291847523aa47c47d991e31f203eb07d991f21f203ee87d611c723723e4000000000a2a0000000051609d600000000000, 0x17d032200000a300000000057c0c38000031a00000a300000000163029a85410a52123024685290a46000023a91d5233a3ecc9c28f90000000002ab000009140000000000000000000000018800000000276000009d600000ad015f000006200000192028c000028200000a0600000b2015a, 0x17802fa0000291800008ea13a828b0000000000000000000]),
  (30, 60, [0x1a]),
  (30, 90, [0x57c0c60000000004e8000014602e60000000000000000000000000000000000000000000000000000000000c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a800000000000000000000000024000000000000000, 0x1f123e948ee102d23aa3ecc8f511c70a220000200800008f6147400004990a7600002248000090e14a423084810a460000000048d0a5e000023a8517000005a4000013b000000000a0816e0000062c000000002aa0608000000000000628000014b02f000000bb800002ec00000a8017d000000000000000, 0x23d43e248e00fa523b83e5c8e70f9e23aa3ecc8f50f90238e000023d84a20a220000000051d0000000024384ea0a76000000005020000000025d85230000000023a8000000047388ea8e621df8493c8f511c71f6646f07cb8f9e23723b288ee11c723723e787ec8f90239c46e48e00f971f963ecc8ea8f90, 0x1f2047388e70f9023aa3ecc8ea8f9023d447547d991ea1f20471c7cf11ea1f66471c7c811b923d43e788e38fb323723e408e00f97238e3e788dc8fb323803e408ee11c71f2e46e47cf11c01f6647707c811ce1f4a46e47cb91c01f3c47707d991ce1f2047548dc8fa523803e5c8ee0f9e239c3ecc8ea8f90, 0x1f7a3e408e38fb32378477c7ec91bc1f663e409128f9e23723b287de91dc1e6646e47cf0fd9244a3e4090491ce23803e5c7e58fd91f6649048ea8f901f4a4770816901123aa39847d991ea238e11ec00004490000144424c80000a3a121c0000000000014ec24080000a52123400000000a4611d4000052f, 0xa7e14a400000001d963ef48e38fb323be3f648de0f90244a3e788dc8fbd23b83ccc8dc8f9e244a3e4090491ce23803e5c7ec8fb3248247547c80fa523b840448ea8e611f6647a88e385170000118400004990a220000243851d0000000000004810a76000024685290802000023a852300003bf09278ecb, 0x1f2046e48e38fb323723e408e00f9e23723ecc8e00f9023b846e47cf11c01f6647707c811ce1f2e47007cf11dc1f6647387c811d523803e5c8ee0f9e239c3ecc8ea8f9023d43e948ee0f97239c3e788ea8fb323d43e408e38000093212bc28b80000000144400000000902140828e8000000014540000000, 0x48d0a3a112423a853b08c200007d991df23723ef48ee0f9e244a3e408e70f971fb23ecc8ea8f90205a3e789208f501f7a47b48ee101123aa3ecc8f511c71d94126400000000000145c24380000a22120400004010000147424680000a7611d422480000a523e408f511ea1f20471c7d991c7, 0x1f2047a87cb91ce1f3c47547d991ea1f20471c000052f0974121c00000000902000000005110a2812340000000091400000000592237848948dc91dc1e663e787c81209239c3e5c7d9924123aa3e4081692411f663d407de91ed23b847547308fb323d4471c765052f0000000000004870a2e00002408511, 0x91a000023080000a2211d4000051d1f2046e47d991c01f2047007d991dc239c47707cf11ce23aa3e4023104ba090e13a800004020a0400000000516091a1450225000008ea00000000f90237246e47c811c01f6647007c811dc23803ecc8ee0f90239c3e788ee0fb3239c3e408ea91dc1f3c47387d991d5, 0x8043e409128fbd23b83ccc9128f90241247387ec8fb3248247547c8101123aa39847d991ea238e148c0000449000012042978000091a145c0000000000011d428880001f7a47709128f90239c3f647d991d51f203e789208f501f7a47b480891d51f6647a88e38eca090e000000000000a5e12040000517, 0x1f6647a88e38eca0a5200000000000091a148c00004750a5e0000200800023b83ccc7c81209239c3ecc92091d51f2049047d98f501f7a47b48ea8e611f6647a88e38eca0902000000000000a461234000052f08ea000000000000a2e47388ea844a095c12042810402000015b80000462091411d42990000, 0xa5211d400005231f2047548ea8f9023d43ecc8f50f90238e000024685870a5200000000523000000007c811c7000012f02468586000000002ab0462089415c07c811d523aa3e408f50fb323d43e408e380000a5216182468000000011d400000000a5e15b87c811ce1f6647547c812411ea03ef48f691d5, 0x2f000000bb000002a00000000017d00000000000015f000000000c6000000000518000000002e6000000000000000147429f11c71d9414740000000000011d40000461000014ec7c811c7000014ec2450475000000007de91ed23d4471c765053b0000000000004750a5200008f511c7091a00002008000, 0x237a49108f00fcc1f6649087e711b91f1247007d291dc24843ecc8f511ee00000000200847b0a3a112800004990a7600000000449090e14a423104610902148c2010000091a14bc000000008ea145c0000000000005a4000000002820000000016e000000000aa800000000608000018a0000052c0000000, 0x237c3e907e611e01fb440b88090fb31fb81444000047b08c4000028e84990804112429d8000090e00002308529090200000000523091a0000000052f08ea112800005171f2047708ee0f90239c3ecc8e70f9023aa3f308170fda202446fc8f50f97238e3e788dc92261f4a471c7cb91b91f3c3ef88e70fa2, 0x1f3c46e48e011dc1f4447b88de8fda23c447c07d9901208f6000028884490894126428e84610000121c000053b0000118824085290000100824685230000000023a852f080200008e711d51f663e408f511d523d43e408e391ea238e3ecc8dc8f901fb43e908090fce237a3ef87d28f9723803e788ee11ce, 0x1f2046e47d991b91f20470081711bf20243e888de91b91f6647007c811dc241646f47ee11e0237e40b87d98fa408920000231051109321184201051d090e000000000000a76120400000000a52123400000000a4611d4200844a0a5e47388ea91d523d43e408f511c71f663e40921102e1f483f387d10f97, 0x1f4449108e38fb3238047708de8f9723803ecc7c81012239c46e47cf11dc239c3e887c811d51fb446f48f111f01f6640b87d1101223803e5c8e711d5244c3ecc8f50f90248400000000461093214440000000090e147400000000000120429d844a000012342948000080211d4291846200003e408e391c7, 0xa76000000004750a5211242310fb3238e48a09210fdc1f3c46e47c8101223723e788ee11bd239c3e5c8e00fb3205c3e408ea924423dc46fc7d98fa2205c3f3828b8000093211280000511090e0000000051d0000120423100000a76123420104010a5211d400000000a463ecc8e38f9e23723e40906102e, 0x205c0000000044a0a2e121c00000000a221204200800008c414742468000080414ec23a8449000014a492111bf1f6647007e611c01f6640b88e70f9e23b846f47c811d523b83e787d191d51f2047a88f70fdc1f6647807d2102e1f98126400005170000000024385110000000024080000a3a1004225048d, 0xa3a11d400004610a7646e48e0120a24843f687d98f9023b83f688ee11ce1f663e8c8ea8fbe23dc46fc7d991bd1fb411880000000090e145c20104010902144400000000000123428e8000089211d429d800008c248287e60f9e23b83f308e00fb3244e47547df0fa21f6647807e611dc1f3c46f88f50f90, 0x244c3f689050fb323803e4092111dc1f3c473891391d524843f387df0fb323dc491024380000a5e000020104810a2e1124000048d00001444230800008ea147400000002380490c7d98fda239c3e787e611d51f203ef87d98fcc237a47802978000090e00002008517090200000000511000012342250449, 0x1f483f388ee11ce24843f307ed0fb323dc11280000449090214bc0000461091a145c2310000000011d42888402000048988df8fb323b849087cf11ce1fb43e409210fcc1f6647b88de91ce1f3c3ef88f511c71f9a000000000000a5e120422480000a2e123423080000894144423a8000000014747c811b9, 0x14bc23a80000000000028b8f901f7c473890511d51f66482c7c811ea1fb83ecc8df8fbe1f481204000052300000000246852f0000118823a80000a2e000020111bf244c3e408ee0fdb23b83e4090511ce1fb449087d991bf1f7c148c000048108041184297848d0000000028b800008ea00000000511, 0x248414a4000048d00000000291847508c410042978000244c47548090f9023d43ecc8df92421f4448288f50f90238e3e880000000000012342918000000011d4297844a000010048ee0fbe1f2048988e711ce24863e408ea90121f66478892111f023aa40487d991ea1f203ef800000000804148c2468000, 0x8ea000023105231f44404824680000a52100400004750a4600002251013239c47387ed90131f2040bc8df91d51f803e408ea902f2028490c8ea8f90237e40bc8f511d51f80490c7c811ea202840bc7d9920b1b1047a87c812431f46471c000048d000000000000000000000000000000244c47a87d98fa2, 0x30400000a58000000005d80000178000005400000000000000000be800002be000009d813a000006300a300000316000000001730000471c8f00000000000002308000000014ec23a80000a761184000053b000011d400004490a5240b87e604020000000023a8529000011248df9012080200000000529, 0x1f6647707c811ce238e3e948dc8f9723803e788ee0fb3239c3e408ea8f8923723e948e00f9723b83e788e70fb323aa3e408f5053f000011ec00000000000161c00004870a52000027500000a46000028100000a5e0000000047500000000000000002d205040000177000000000b70155000000000c50000, 0x2948461090200002918000091a000029784750000145c7c811dc23b83e408e70fb3239c3e408ea91ce1f6647547c811ea1f3c47547d991ea1f20471c8ea8f9e23d43ecc8e38f9023723e5c8f50f9e238e3ecc8dc8f90238047a87cb91c71f3c46e47d991c01f2047707d291c71f2e46e47cf11c0, 0x1f9646f07d98fbd1f20489478c0fa5238040448ee0f5d239c3ecc7de84490a22000024c851d090e000029d8000000012040000529000012340000523000011d429780001d96493c8ea8f9023da47a87d991bc1f203e788e38fbd237247007d291c0202247708e70fb3080211ec000051d093214ec2248487, 0x23803ecc8ee0f90239c46e47cb91c01f3c47707d991ce1f2047547d291c01f2e47707cf11ce1f6647547c811ea0944000024c8000000000002750000090214ec0000502000014a400005150000148c00000001d96493c8ea8f9023da3f647de8f90237847a87d991bc1f20477c7cf11c71f7a46e479991c0, 0x238e46e479991c023783ef47c812251e3047008ee0f5d239c3ecc7de84610932000028884870a3a00002408000000014ec000048d000014a420084750000148c7c811d523aa3e408f50fb323d43e408e391ea1f66471c7c811b91f3c471c7d991b91f2047008e38f9e23723ecc8e00f9023b83e5c8dc8f9e, 0x1f6647547c811ea0974000028b80000000000028a00000a3a1234000048a000011d4000059200003ef48de0fb31f20477c8e391b91e6647008e011dc1eba47387d9902d20223e789208fd91ddc000028b8000090e144424084010a3a0000000048d000014ec0000475089214a40000fbd23783ecc7c811df, 0x14f800011b923803ef49128f1823b847387d98fbd202249047ec8fb31ddc000024380000a2e12042888000091a0000000051d089211d4000053b08c23e408e391c71f2046e47d991b91f2047008dc8fb323803e408ee0f9e23803ecc8ee0f90239c47007cf11dc1f6647387c811d51f2e47707cf11ce, 0x48a0000144423a80000a2800007c811df23723ccc8e011dc1eba47387d990111f3c49047ec8eee000014bc00004810a2e123423085110000000023a80000a3a00007c811b91f6647007c811c01f6647708e711dc1f3c47388ea8f90090e0000257040200000000246844a091414500000475, 0x91a14bc23a80000a2e000000011ce23aa12042010594000000002310475000015c029904021e6647007c812251e303d748e70fb31f7a112424080000a5e123428b800008ea0000000051100003e408e011c01f2047707d991dc1f2047388ee0fb3239c3e408ea8f9e239c3ecc8ea8f9023d412b8000052f, 0xa52000023a8523091a0000245000008c41128000048d0000148c23a852f08023e408e711ce1f2047547d991d51f2047a82810000091a000000000000aae00007c811ce239c3e408ea8fb323aa3e408f505860000148c0000000000015b80000517244a3c608e70fb31f7a49047ec8fb31ddc00002918000, 0xa46000028184af0000123429780000a66162023a85170a2a122c000013b000000000bb80000000062c00000000000000000000000000052c0000000000000000bb800002a00000000000000000000000015f000004ec000000000000000000018b00000000000000008c214ec000000008ea00002948401, 0x93200002c384490a76121c00004eb08c2000029484810a0612ec0000523091a000029984af000014bc23a85150948145c7c811ea1f66471c7c811c71f6646e48e011b91f3c47008ee0f9023803e5c8ee11ce1f663e40200800008f6147425184ec0000126429d8587089200002438529000013ac25d8481, 0x238047707c811c01f2e47708e70fb31f201444000048b0b0e126428e800008c213ac243853b000015002818000090214a429a05330000123429180000976145400004750a5e12bc29f8f9023d43ecc8e38f90238e3ecc8dc91c023723e788e011dc1f2047007cb91dc239c3ecc7c8047b0000128c282051d, 0xa46000029f84bb1f2047a87d991c71f20471c7d991b9238046e47cf11c023b83e408e00f9723b847387d98f900b0e00002888499091613ac000051d090e129028180000a76120400005160a6614a424680000a081454000052308ea000025d853f0a5e3e408f50fb3238e3e408e38fb3237247008dc8f9e, 0xa06122c28e8481000014cc28b00000a76123428a8401000014a423a80000a7e162000005231f2047a87d991c71f20471c7d991b9238046e47cf11c023b83e408e00f9723b847387d98f9008c2000024c851109d6122c00004870a3a140c2a00000090214ec00005330a68123429480000a2a10040000475, 0x23723e788e011dc1f2047007cb91dc239c3ecc7c80517000012bc28184870a220000252053309021474000048b0a2a0000246853b0a0814fc00004750a52000022484a300003e408f50fb3238e3e408e38fb3237247008dc8f9e238047707c811c01f2e47708e70fb31f20126400004eb09d814442438000, 0x1f3c362072291ce1f66394c77d91d51f20398476511ea1c523a647cb91dc1d963d3c7cf11ce1ca639147d991d51cc23bec7c811ea1ddc3b2800005170000000000000000a2200000000000000014740000000091a00000000000000011d400000000a5200000000f9023d43ecc8e38f90238e3ecc8dc91c0, 0x1c5246e47cf0ecb1df647007d98e461d9447707c80e291dda47387770e451f3c470077e0efb1f6647707148eca1f2047386fc0eed1e9e36208e00f9e1c8a38a48ee0fb31df63d408e70f901d94394c8ea8f9723803d3c7148f9e23b839147230fb3239c3bec7298f9023aa3b2873091c01f2e38a47a791dc, 0x1d32471c6c40eb51f20471c7298e991dda394c8e38f901d6a39848dc8fb3238e3bb47308f9023723ad46c411c71f66398477691b91f203d4075a91c01cc23b287d991b91bb83bb47c811c01d343ad477d8ecb23723ecc7650df823803e407768ddc23b83e788dc8efb1df83ecc8e00eca1bf03e408ee0eed, 0xa2a1458000048d0a3a000029f848b08ea14ec00004a308c200008e38f901f6646e48e00f9e238047707c80f9723b847387d98f900a06000028b8487095e14cc00005110902100428a80000a3a1234000048b0a7e14ec23a80000892128c00005291c8c3d3c74c8e2923d43e408f50e991ea047a87c80e46, 0x1cc23b288f50f9723b83b2c7a78f9e239c394c7228fb323aa398477d8f9023d43bb87650000090e000000000000000120400000000000000024680000000147400000000000000029d80000000471c7c80fb3237247007cf11c023b83e407cb91dc239c3ecc7c804bb0000121c28b8533095e00002408511, 0x1dda38a47658efb23803ecc7230eca23b83e407148eed239c3e788e00efc1df63ecc8ee0e291d943e408e70df81dda47007cf0e451c5247707d98efb1ea047387c80eca1ca647547a78e291f3c47707228e461f66473877d8e531f2047547650e611c523d3c8ee0f9e1b1039148e70fb31ca63bec8ea8f90, 0xa221234000053f0892000028e84750946122c000053b1d323d407230e99238e3e408e38e531d32471c7c80eb51cc246e47768e611f2046e475a8d881cc23bb48dc8f901ea03ad48e00fb3237237707768f9023803a6875a91b91f663b286fc11c01f203bb46ee11dc1df63bf07d991c01d9437e07c811dc, 0xa2e0000000000000001444000000008ea00000000000000046e48e011c023b83e408ee11ce1f663e4029780000b1014542408517000012ec29f848d0a22000025784a3000011d428e84ec0b0e00008dc91c0238047707c811dc239c3ecc7c80487000014cc25d85170902000028a84af, 0x1dda473877e0efb1f6647707148eca1f2047386fc0eed1c8a38a48ee0fb31df63d408e70f901d94394c8ea8f9e23b839147230fb3239c3bec7298f9023aa3b2873091dc1f3c362072291ce1f66394c77d91d51f20398476511ea1d963d3c7cf11ce1ca639147d991d51cc23bec7c811ea1ddc3b28000052f, 0x1f2047387d98f900a2a00002978481089214fc0000517091a12ec25180000a2211d400004af0b0e14747298e991d6a39848dc8f9023723ad46c411b91f203d4075a91c01bb83bb47c811c01d343ad47650df823803e407768ddc23b83ecc8e00eca1bf03e408ee0eed1c5247007d98e461d9447707c80e29, 0x23b83e408e70fb31f20148c00004a40946123429780000a2c161c23a851700001410275800023b83e408e70fb31f201204000053f08c214bc24680000946145828b84750000161c25d80000a2247707c811ce1f663e402248000090214bc29f84610000123428b84a30976000023a85110000161c25791dc, 0x23b83e408ee0eed1c5247707c80e291dda47387148eca1f2047386fc0eed1df63d408e70f901d94394c8ea8fb3239c3bec7298f9023aa3b2873091ce1f66394c77d91d51f20398476511ea1ca639147d991d51cc23bec7c811ea1ddc3b2800005230000000000000000a5e000000000000000145c0000000, 0x1ca63e408ea8eca1cc2394c77d91d51f20398476511ea1f6647547308efb1f2047a87770eca0000123400000000000000023a8000000000000000fb31f20122c000048d0a46161c28b000008ea14bc275840100003ecc7c804a30000148c24685400b0e000029784750a6813ac00005171d343ad47768ddc, 0x1d9439847308eca23d43e408f50eee1d94000023a80000000000000004af000011d429485030892000027580000a5211d428b05030000148c2948000080213ac23a85230000122c281848d0000161c245852308ea000027584010a5e3bb47148e291dda47387c811ce1bf03bb48e70f901d94394c8ea8efb, 0xa52118424080000a46000024680000a5e11d428b813b000005040b480000314062c000015502dc00000bb00000000052c0000182000000000bb800002a000000bc000002740000000015f000005f40000000000000000a3018c0000000000000000a66000029d853b000012ec29984750000140c2578529, 0x1f663f648ea8f9023d414440000000093214740000000090e000029d8000090200002948000091a0000291800008ea14bc8f50f171f663f648dc91b91f7a3ecc8ee0f9e1f9647007c811ce238038a47cf11ce1f2047547cb920923b83ecc8ea8f9023d411ec00000000a3a126400000000a7611242438000, 0x1f663f648ea8f9023d4126400000000a22121c00000000a3a000024080000a76000024680000a52100423a80000a4647a878b91bc1f2039507d98fd9237248947de8fb31fb23e4090491b91f7a3ecc76511dc1c523e787e591c01fb23e4092091ce238038a47cf0fbd239c394c7c811d51f2e48248ee0fcb, 0x1f2047388e00f9e1f7a47387c811d51f2e47707e58fb323aa3e408f505170000000024385110000000024084010a3a000024680000a76000023a84490a5200008de0e541f6646e49128fbd1fb23e4090491b91f663b288ee0e291f3c47007ec8f90248247388e00f9e1f7a47387298f9023aa3e5c8ee0fcb, 0x238e471c7c811b91f6646e47c811c023723ecc8e00f9023b83e788e00fb323b83e408e711c01f3c47707d991ce1f2047547cb91dc1f3c47387d991d51f2047a800004870a2e000000004810a2200002450000091a000028a00000a76000029f0000237839507d991b9244a46e47d98eca23b83e788e00fd9, 0x1f2047007d991dc239c47707cf11ce23aa3e4000005560918100800004ea09140000246844a0a04000023a80000ab000007ec92091f66477071491c01f2049048e70f9e239c394c7c811d523b83ecc7ec91d51f2047a824380000000145c240800000001444000048d000014742248475000014ec2308f90, 0x23b83ecc8e70f9023aa3e788e70fb323aa3e408f500000a5e120400000000a2e123400005020000144400004af000046e49128fb31d9447708e00fd91f2047387cf0fbd239c3e408ea91dc1f963ecc8ea8f9023d414bc00000000902145c0000000091a1184288800008ea000028e80001f2046e47d991c0, 0x91a14bc000000008ea000028b8000239c475420104ea0914000000005020a2c118823a80000adc10087c812091d9447707148fd91f2049048e70fbd239c394c7c811d51f963ecc7ec91d51f2047a82408000000014bc24680000000145c0000475000014440000f90238047007c811dc1f6647707c811ce, 0x23a8523000000000000502096000002310586091811287c811d523aa3e408f5048d0000000029184750000000029784011f2047388e70f9023aa3ecc8ea8f9023d4000024685230000000023a852f0000155800011dc1c523e4092091ce239c394c7c811d51f663f648ea8f9023d4148c0000000, 0x2d200000000155000000000b700000000052c000000000000608000000002a0000009d000002f00000000015f00000000000017d000000000a300000000063000000000a7600000000475000000002948f9023d4000023a8529000000007c811ea000014a423a80000000148c7c811d523aa3e408f50529, 0x23b847707c811ce1f6647387c811d51f9c48288df8fbe24a43f308170fda202446fc7d991ea1f2e471c7cf11b9237a48987d291c71f2e46e47cf10121f7c473823d851d0894000024c853b0000000022484870a52118823084810a4610080000000091a14bc000000008ea145c0000000000005040000000, 0xa5e100400011ce23aa3f708f80fbe1f663e408f50fbe23aa47a87c81250238e47a88e38fb323dc46e47c80fda1f4840487d98fce237a3ef87d28f97238040b87cf11dc239c46f823100000a3a126420104490a760000243800008c214a424080000000148c000048d0000000029784750894000028b8f90, 0x29d848100000000294848d00000000000052308ea1004225052f239c4754809120a1f4447548f50f901f4647a88e38fb320243e40921102e1f483ecc7e70fa21f2e3e788dc91ee238047707d104490894126428e84610000121c000053b0000118824085290000100824680000a4600000000475, 0x237247b87cf11dc239c3e887c811d5093214440000000090e147400000000000120429d844a0000123429480000000100423a852308c400008f512511f203e888e391c720243e408dc8fb324a046e47c811c0205c3ecc8df90121f4446f48dc902e1f6647007c811dc2416144424c8461080414742438000, 0x1fb63e4080911b91f3c49408ee11bd239c3e5c8e011ef1f6640b87c811d50894000028884870000000028e800009021188000053b091a10082008529000011d400000000a4647549050fb32024471c7cf102e23723e409060fb3205c3e8892211c724a03ecc8e011dc237a3e5c8df11c01f663e4080911ce, 0xa7611d42248000000014a481711c71f6649088df8fa21f6647007e60fdb23803ecc81711ce24a03e788ee11bd1f2047548f791dc1f3c3e8c8ea8f9023d4000000004870a220000000048100001474200844a091a14ec000000008ea0000294844908c446fc8090fb3238e40b891412421f663f707cf11b9, 0x8ea0000230853b00003f307c8120b237247007d9920a24843f689050fb31f2047707ed04870a2e100820084810a2200000000000091a1474000044908ea14ec000000008c2471c7d1920a1f663f307cf0fa223b83f308e011be1f66489c8ea8517090e000000005110902100400004620a3a12340000402, 0x1f66473880991f01f2047549058fa3237c47707cf0d88205e47387d991bf202647547c80fa3241647a80000000000000000000000000012340000000000000000000000000000007d9920a1f9a4700921920a1f663f688e70fa21f3c3f308ea8f900000100428b8481000000002888000091a1128224851d, 0x24a247008dc8ddc1f7e3e408e00fcd24a23ecc9058fcd23803e407df8fdb23b83f347d991c024163f6c7c811dc1f7e377080991c01f663f6c90591dc1f2037e07df91ce23803f6c8098fb323b846fc9058f90239c37e07df8f9e205e40508ee0fb3202646fc8e70f90241649488ea8d881f3c47708179030, 0x1f664770921052f090211240000517091a1184000044a0a2211d400000000a3a3e408dc92261fb448287d991c01f2049088ee0f9e239c489c8ea80000804120428b844900001234000051108c2000023a851d000000008f791c7238e46fc8f78f9024a23e8c8dc8fa31f2046e49288d881f7e46e47c811bf, 0x28b8f901f7c473890511d51f66482c7c811ea00000000246852f0000118823a80000a2e000020111bf244c3e408ee0fdb23b83e4090511ce08041184297848d0000000028b800008ea000000005111f483f388ee11ce24841204297800008c2123428b84620000000023a85110804000091311bf, 0x202647388e70fdb20263e4081791bf23aa3f007c811d5205e405092191d51f2046fc81791ea00000000000000000000000000122623d40000000052308ea1188200852f000048988ea848d0a46000000004750a5e1128000040123b83ef87c81226239c47389218f9023aa148c2468000000014bc23a8000, 0x246852f000011d428b8141000006280bb800002d205540000176000000000b7014b000000000000000000006080a8000002740000000000002f0057c0000000000004ec000017d028c0000000018b0000063000004490a5211d42948000089214a423a800008c4148c200800008ea148c000044a, 0x244a3e409048f3423723e787de91c01c5247707c80eca0932000028e84870000000029d848100000000294848d00000000000052308ea000029791ed1c543e408f511bc1f66471c7ec8f90238e3ecc76511b9238046e47cf0fbd238047707c8051d0000126429d84490000121c294800008c212042918000, 0x23be3ecc8e38f90244a471c7d991b91dda47007de8fcb244a3e409048f3423723e788e00e2923b83e4076505110000121c28e80000000120429d80000000123429480000802000023a8523000047b47150f9023d446f08de0fd91f20477c7d991c71fb23e4091291c71f663b288dc8eed23803ef47e58fb3, 0x29d84750000112400005291f2047a88f50f90238e3ecc8e38f902372471c7d991b91f2047007cf11b91f6647007c811dc23723e788e00fb323b83e408e70f9723803e788ee0fb3239c3e408ea80000a220000000048a0a3a0000000048d0a28000000004750a7c14a400000001f2047a88de0fd9, 0x902000000004ea091a0000000051d0a040000000053b0916471c7c80fb3237247007e5922524123cd07cf11c023b83e4076505170000120428880000000123428e8000089211d429d800008c200007ec91df238e3e409128fb323723bb48e00f9e238038a48ee0f90090e000028884810802000028e848d, 0x23b83e408e70f9e23b83ecc8e70f9023aa000028b8000000015b82888000000011d4299000000003e408dc8fb323803e408e00fb323b84738201048a0000000024685160894000028104750000000028a0f90237246e47c811c01f6647007c811dc23803ecc8ee0f90239c3e788ee0fb3239c3e408ea8000, 0xa5e000000005560a2e000000011ce23aa0000246000008c411d429a0000080415b877691c01f20482479a0e2923b83e40765052f0000123428b8000000011d4288800000003bb48e00e2923b83e4024080000a2e123423080000a2211d400000000a3a3e408dc91b91f2047007d991c01f2047708e00fb3, 0x4ec000013a000005400c1000003160000000000002be05e0000000000000000000014602fa00000bb8000000011d4000052300001458231044a1f2047540000475000000002b78523000011d4297840100003e40765048d000014bc23a80000000145c7c811dc23b83e408e70fb3239c3e408ea8000, 0x8ea000000011dc239c493c8f68fd923aa47a87d98e611f2e3e788e38fcb238047a88e38f9e1df63e408ee11c723723e5c7de8fb3239c3e4028e8000093214ec00004490000121c294800008c212042918000091a14bc000000008ea145c0000173000000000bb000002aa05a40000000000000000a5816e, 0x1f2047a88ea8fb323d43e408e38f9e23d43ecc8e38f90237247a87cf11c71f6646e47c811c01f2e471c7cf11b91f6647007c811dc238e3e5c8dc8f9e23803ecc8ee0f90239c3e948dc8f9723803e788ee0fb3239c3e408ea80000a3a0000000053b0a28121c00000000a52122800000000b240000000052f, 0xa46000000011ed1fb246f07e58f9023d43ecc7308f331f3c471c7e58fd923803ef47658fb31f203f6492091c71f3c3bec7650f9023b838a48dc8f971f7a3d747d991ce1ca63e4024c80000a3a121c0000000000014ec2408000000014a424680000a4611d400000000a5e3e408e711ce1f2047547d991d5, 0x23b83ecc8e70f9023aa000028880000000147424504810000000029d85140000000029f00000000148c8de0fcb23d43ecc7998f9e238e3f648e00fbd1d963e407ec9241238e3e787650f9023b838a48dc8f971eba3ecc8e70e531f20144400004870a3a00000000000090214ec0000000091a14a42008475, 0x23803e408ee11b91f3c47007d991dc1f2047387cb91c01f3c47707d991ce1f20475400004870000000024085150a3a0000000048d09d400000000502000000007c811ea23d43e408e38fb3238e3e408dc91c71f6646e47c811c01f3c46e47d991c01f2047708dc8f9e23803ecc8ee0f90239c3e5c8e00f9e, 0x1fb249047c811dc1c523ecc8e70e531f20145c00004810a2200000000000091a1474000044908ea14ec2308fd923803b287c811dc1eba3ecc8e70f90090e0000288848100001004000051d091a0000000053b08ea11242948f9023d447a87c811c71f66471c7c811b9238e3ecc8dc8f9023803e788dc8fb3, 0x24823b287c811dc1c523d747d991ce1ca63e402978000091a145c0000000000011d4288800000003f648e00eca1f2047707ae8fb3239c3e4024080000a2e123400004610000144423a8000000014747c811b91f6647007c811c01f6647708e70402091400000000540091a13a82250000097811d40000000, 0x1f2047540000523000000002978586239c3e40291800008ea14bc00004010000477071491ce1ca63e4024680000a5e11d400000000000145c7c811dc23b83e408e70fb3239c3e408ea8000091a000000004750a04145c0000000239c475400005940000118828b04750a04000020105701fb247007c80fd9, 0x8c212042918402000012342978000000011d428b8000000000000b9800000000554000000002d20000000014b000000000b70000027400000a800000000060800000000000057c000000002f000000000000028c0000000017d0000000023a80000a463e408ea800008ea0000000000009601188225048c, 0x121c00004610a52000024080000000148c2468000000014bc23a844a0000145c7c811dc23b83e408e70fb3239c3e408ea8fda202447889280fa41f9840b87ed1012237e3e408f50f97238e3e788dc91e0244c3e948e38f9723723e788df0fbe239c112800004990a7600000000449090e14a42310000, 0x1f9c3e407d10f971f3c46e48e011bd23b83e8824c851d08c2000024380000a7600002310481000014a40000402091a148c000000008ea14bc2008000239c47547d98f9023d447548f50f90238e48a08df925024a43ef88f511c71f6646e47c811bd1fb43e908090fce237a3e407df051d09321008224853b, 0x238e40487d11250238e3e408dc8fcd1f6646e47c80fa2238040b88df90121f203e888de91b91f6647008090f9023b8482c23084020a3a121c0000000000014ec240800000000000294848d0000000029184750802112829791ce23aa47548f50f90205c40488df8fa223d4471c7d98f901fb649088170fa4, 0x91a1008200852908ea000000005231f66471c914101224a43e788dc8f90202448308170fa21f2049108e38fb323803e888ee11bd1f2e47007d9902e1f2040488e711b91f3c47708de91ce1f443e408ea80000000121c28e800000000000240853b08940000000048d0a52000020084750a4611880000f90, 0xa5240b87e61242237e3e407d991c024a03f308e00fb3244e40b88e704870a220000000048100001474200844a091a000029d8000000011d4294844908c43e888170fb3238e404891412421f203f707cf11b9205c3e4080911b91f3c3e888ee11bd239c1444243800000001474000048108c4000029d8000, 0x8ea0000230853b1f203f688dc8fcd238048287c812421fb43ecc7e60f9023b83f6820104010902144400000000000123428e80000000112423a853b000011848e3902e24143e407e60f9e24a047707e611c023c23ecc91391d500000000288848108020000231051d091a000000004020a7611d42248000, 0x1fb4477092104490000145c246846100001128288847500000000000051d23c046fc7c811b9244c48987ed0f9024143ecc8e00fda1f20490824085170892000024680000a221184000047500001474000000024143e408e00fdb24863ecc7e60fda239c145c240800000001444000048d0894112428e8000, 0x1f804754000000000000000000047500000000000000023c047007c811bf244c3ef87c811dc1fb648988ee0f9024144738297848d0000000028b800008ea0000000051100003e409288fa41f203f388ee0fda239c49080000461091a145c2310000000011d42888402000000008dc8fa3244c3e408df8fb3, 0x894000020091dc1f7c3e4091311ce239c490c7c811d50000000029784750000000000005171f203ef8246852f0000118823a80000a2e00002010fbf238047008df8fbf1f2049447e691dc1f9a3e408ee12511fb6404c8ee0f901fb649448e711dc1fb6404c7c811ce1bf049447d9902f23c447387c81013, 0x3160000000016902960000000013a000005b80000150000005dc0000000030400000af8000000000000000178000005180000000000000000be800008c4148c23a85230000112880991ce239c3f6c8098f90205e46fc8ea80000000000000000000a4611d423104010a5e000091311d50000000023a852f, 0x12040000529000012340000523000011d429780001f9646f07d991ea1ca647a87d98fcb23723e788e38eca1f2047008e38f9e241247007c811dc1f2e46e47ae8fb323b83e408e704990000000029d8449090e0000000052908c21204000052300001234000052f08ea000028b8176000005cc0aa8000, 0x120429d80000a2a0000246800009d40000291800000003f2c8de0fb323d4394c76591df1f203f648f50fb31f9646e47ec8f9e238e3b287c80eed23803e849128fb31f963e409208fd9238e3e7890491c01f963e408ee0fd91f2e46e47ae8fb31c5247707c80eca239c14740000000090e000029d8000, 0x23723ecc71491dc1f203b288e704870000000028e800009020000000053b000012340000529080211d400005231f2047548ea8f9023d43ecc8f50f90238e47a87d991c71f2046e47cf11c71f6646e47c811c0238e3e788dc8fb323803e408ee0f9723723e788e00fb323b83e408e70000090e147400004a2, 0x91a000029900000a76000028a000023be3f647d991b91fb2471c7c80eed23803e788e00fcb1f2047708dc8fb31c5247707c811ce0a2200000000481080214740000000091a000029d800008ea1124294800023be3f647d991b91fb2471c7c80eed238048947e58f9024823f647cf11c01f963e408ee0fd9, 0x91a112828b04ea000011d400004b000003e408e00fcb24823f648e00f9023b83f647d991dc1f203b288e70481000000002888000091a0000000051d089211d4000053b08c23e408e391c71f2046e47d991b91f2047008dc8fb323803e408ee0f9e23803ecc8ee0f90239c00002888481000015b8000051d, 0x8ea0000000051100003e408e011c01f2047707d991dc1f204738000048d0a2e0000275000008ea14440000502000046e47ec8f901dda47008e00fcb1f2047707d98e2923b83e408e705170000000024684610a2200000000475000014740000f9023723ecc8e00f9023803ecc8ee11ce000016502ab0000, 0xa5e10047c811ce000011d429780000a0400007c811ce000014bc23a80000b0c000028b92411fb23e408ee0fd923b83e4076511ce0a5e000000004750000145c000000000001230275046208ea000029a050208043bb48e00f9024823f647e58f9023b83f6471491dc1f203b288e7048d0000000028b8000, 0x2450000090e14a400005140000148c000053e000014bc000000008ea00000000000000005540b9800002740000000014b02d20000000013b00000540000016e000000000c5800002be00000c10000000000000000146000005e0000018a02ee000029180000000118828b0502089411d40000000, 0x90200002918000091a000029784750000145c7c811dc23b83e408e70fb3239c3e408ea91ce1f6647547c811ea1f3c47547d991ea1f20471c8ea8f9e23d43ecc8e38f9023723e5c8f50f9e238e3ecc8dc8f90238047a87cb91c71f3c46e47d991c01f2047707d291c71f2e46e47cf11c01f6647707c811ce, 0x23aa3e4081691df1ebc3e407e591ea1f663b287c8102d1f3c471c90491b91f9647009128fa11f663d407c80fcb205a147424380000a7600000000481000014a4000048d0000148c00004750a5e00008de0fcb23aa3e4081691ea1f663b287c80f9e238e48248dc91c0093214ec2248487000000002948461, 0x29d8000091a0000294840108ea00002918f9023aa47547c811ea1f6647a87c811c723d43ecc8e38f9023723e788e38fb323723e408e011c71f3c46e47d991c01f2047707cb91b91f3c47007d991dc1f20473800000000adc0000240853b000014c80000529000014500000523000000008de0fcb, 0x1f6647007c811dc1f3c47007d991dc1f20473800000000944000028e848d0000164c0000475000013a80000f5e1f963ecc7c8102d238e46e47e591c00a221204200851d0000000024680000a76000023a84490a5200007af0fcb1f663e4081691c723723f2c8e00fa11ea03e407e5902d090e14740000481, 0x9d400007c8102d23723f2c8e00517091a11842888000000011d4000051d00003e408dc8fb323803e408e00fb323b847380000000091a11282ab0516000011d400004ba000046e48e00f501f9640b424085110000123400000000a3a112423a80000a7611847c811c7238e3e408dc8fb323723e408e011b9, 0x5e0000000008ea14bc2008f90239c000000004ba00003e408e70000000013a800005171f9640b429784750000145c00000000000118823a800009d412e82010fcb23803e407e5902d091a145c00004750000000028880001f2047008e00f9023b83ecc8ee0f90239c000000005870000144423a8000, 0x202447889280fa41f2047a87cb91c71f3c46e48de91e0093214ec0000449090e14a4231000008c21204291840200000000246852f0000000023a8517000000000000155000000000b980000000052c000000002d20000000015000000000000016e000000000af8000000000000c1000000000518000018a, 0x47388ea8fdc23e03ef87d98f9023d43ef88ea91ea1f2049408e39228237e49407c812521f7c47a88e38fb323dc46e47c811bd0804112429d84870000118429480000902000000005230000123400000000a5e11d422500000a2e3e408ee11dc1f2047387d991ce1f2047547e7120a237e3ef89290fda, 0x90e0000000053b0902000000000000a52123400000000000148c23a8401089414bc8e711d5202448287d111d523d43e407d1902e202446fc7c80fa223d4471c7d990121f203f6c7cb8f9e237247b88e011bd23b8118400004870a7600002310481000014a40000402091a00002918000000011d42978401, 0x1f6640488e392281f2040489290f9e205c46e47c81012238e49407d991c01f444770243851d00000000240853b08940000000048d0a520000000040108ea148c231000023d449447c80fa2238e40487c80fa224a0471c8090f9023723f347d9925023723e407d111c0237240b87d991c020243e408ee051d, 0x1f443ecc8e012501fb647007d99227239c000000004810a3a1004225048d000014ec000000008ea0000294844908c446fc8090fa2205c3e407d991c7205c40487cf11b91fb640b87c811b91f3c49407d111dc239c0000000051d09021188000053b0000123420104010a52000023a80000000148c8ea920a, 0xa22123422504490a3a000023a800008c214ec0000f90244c3f307c80fda241646e47e691c024143ecc7e60f9023b8120428880000000123428e80000000112423a853b0000000023092261f20471c7d1902e0a22120420084620a3a12340000000080414ec23a844900000000294902e238e3e408170fcc, 0x1b103efc8dc8f90237e49448e011b91bb83efc7c811c01f9a49447d9920b1f9a47007c80fbf1fb647707e68fb32380482c7ed8f9023b83efc6ee101323803ecc7ed920b23b83e406fc0fbf239c0000000000000000000000000008ea0000000000000003e409130fcd23803f6c9050fb31f9847380000000, 0x28b84750000000028880001f204944246851708c4000023a85110804000000011b91f46145c24684610894144423a80000000000028e91e0237e3e408dc92261f6647007ed0f9008920000246851108c2000023a80000a3a000000011ef238e471c8df91ef1f2049447d191b91f463e408dc9251, 0xc10146000006280000000000005e023104010a5e11d4297844a080214bc23a80000000145c000046208ea145c00004021f7e47008e011bf1f7e3e409288fcd23b83f347c811dc24a23f6c80991dc1f203f6c92891ce0000000000000000000000000011e023803ef87c811dc244c47707c811ce, 0x2978f9023aa3d788168fcb1f6647a87c8102d23d43ecc8e392092372471c7cf11b91f4247007c8053b0000112424385290000118400004810a460000000048d0a5e000000004750a2e0554000013a031600000b9814b00000000000000002d205400000000000005dc000016e02be00000000000, 0x240853b00000000000048d0a52100400004750a4600000000f9023aa3d788168fcb1f6647a87c8102d1f42489472a0f901f9647a87d991c7241246e47e58ecb24123e847d98f181f2040b48e38f9e23723e848e0124f1f203f2c2438000000014ec240800000000000294848d000000002918475, 0x3e408f511ea1f20471c7d991c71f2046e48e38fb323723e408e00f9e23723ecc8e00f9023b8000028e85150000000029d84a2091a0000000059308ea000000005231f2047547d991ea1f203e849128e541f9647a87d991c723723f2c76592091f423c607c8102d238e3e788dc91c0249e3e407e5851d, 0x91a14740000449000011d429d8461000039507e591c723723f2c8dc91c0249e3e4024080000802147424680000000000029d8475089200002948f9023d447a87c811c71f66471c7c811b9238e3ecc8dc8f9023803e788dc8fb323803e408ee0000090215580000000091a15b829d8000000012e82948000, 0x11b91f9647009278f90091a0000230851108ea000000000000a3a3e408dc8fb323803e4000004a2091a1128000055608ea12e800000001f2046e48dc8f9023803ecc8e00f9023b8000028884a20000000028e84af08ea000000004ea238e46e47d08f18205a46e48e00f901f9614440000000, 0x2a005a4000000000000000000015f02dc00000000000031400000a30182000004ec0000176000014bc000040108ea000000005171f20477000004750974000000004620b2411d4000040209d43e408ee00000a2e155c00000000a2213a88dc8fcb1e303e4081691c0249e3e407e585170000000023a8511, 0x28a85290000000024684a20a46000000004750a5e00000000f90239c47387c811d51f4240b471510111f6647547c811ea202247547d991ea1f2048248e3853b0892121c294846100001204291800000000000246852f0000000023a8517000006300000177000000000a58173000000000000000, 0x205a3e407311011241239509208fb31f4240b47c80487000014ec2408000000014a42468000000000002918475000000002978f90239c47387c811d51f6647547c811ea23aa3ecc8f50f90238e3e788f50fb3238e3e408dc91ea1f3c471c7d991b91f2047007cb91c71f3c46e47d991c01f204770000048b, 0xaac0000000056e091a00000000529097411d400000000a463e408ea91d51f2047a87d991ea1f20471c9128fa1205a398880892091ca849047d0902d1f20147400004810a760000000048d0a520000200800008ea148c00000001f2047548168e2a202247547c811ea20223ecc8f50f902412471c9128fa1, 0xa3a123400000000a7611d40000449000014a47c811ea23d43e408e38fb3238e3e408dc91c71f6646e47c811c01f3c46e47d991c01f20477000004af00000000251053b0000000023a848b0a5200000000f9023d447a87c811c71f66471c7c811b9238e3ecc8dc8f9023803e788dc8fb323803e408ee0000, 0x128800000000976147400000001f2046e47d991c01f200000246844a000011d42ab0000000012b87c811b923723e408e00fb323803e408ee00000b0c000000004ba08ea0000000053b095c3e408e392411f4240b42888000091a1474224800008ea14ec000046100003e408e3902d1cc440442408401, 0xb9800000000540000000002d20000000000002be0000000016e000006280000146000000000c1000002ec000023a80000a2e118823a800008043e408ee00000974000000004ae205a3e4028b800008ea14440000000091a118428884750000000028e8f90237246e47c811c01f6647007c811dc, 0x23723e4029d8487000011842948481000000002918000091a0000000052f08ea112800005171f2047708ee0f90239c3ecc8e70f9023aa3f3890511bf1f7c49488f50f97238e3e788dc91bd00001124243852908c41184240852308040000000048d0a5e000000004750a2e0000000000003180000000014b, 0x14ec2408000000014a424680000000000029184750802112829791ce23aa40489050fa223aa47a87c80fa323d4471c7d990121f20121c29d800008c4120429480000804123400005230000000023a852f080200008e711d51fb847c07df0fb31f2047a87df11d523d43e4092811c723d4471c7d991ee, 0xa3a120423100000a76123420104010a52000023a80000000148c8ea920a1f6640488e38f9e205c46e47c811c724a03ecc8e011dc00000000240853b0894000024685290000000020084750a46118800011ea24a23e407d111c7238e40487c811b91f6649408dc8f90238046e48170fb323803e408ee0000, 0xa22123422504490a3a11d400004610a7600007e60f90241646e48e0120a1f663e408ee00000000123428e8000089211d429d8000000011848e38fa30802118828e848d0000100829d8475089200000000529205c471c240851d08021128246853b0000000023a80000a52112423111bf20243ecc8e3902e, 0xa22100800004610894144423a8000000014747c811b9091a1444230800008ea1474000000023de471c8e391bf23de3e409288fa323723e8c7c811b924a236207df91b91f2046fc92891c0237237707df8f9023803f349288fb324163f348e00f901f7e3f6c8ee0000000000000000000000000000000000, 0x23723e408e0056f000014a400005330000000028a8000091a000000004750a2e00000000000000006300a5800000000000000017302a0000009d8000000005a4000015f0000062c0c5000002dc00000a30000000005d8000018200000000000051708ea145c00004020a2e11d400000000a2211880000475, 0x91a0000291800008ea14bc0000000239c3e408168fa11e303e788f511c71f42112424380000a521184240852300001234000052f08ea000000005171f2047708ee0f90239c3ecc8e70f9023aa47387d991d51f2047a87cf11d51f6647a87c811c723aa3e788f50fb3238e3e408dc8f9723d43e788e38fb3, 0x944000023a800000003e408ea91d51f2047a87d991ea1f20471c8f50fb3238e3e408dc8f9e238e3ecc8dc8f90238015580000481000015b80000000097400002918000000014bc8e70f90205a3e8478c12251c543e847c80f9e23d4471c7d0924f24123b2c7310fb31f204044000053b000012040000529, 0x976000028e80000944000000005570000471c92784010a3a000024680000a7611d422485290000471c9278e621f2040440000481000014ec000048d0a52100423a80000a463e408ea91d51f2047a87d991ea1f20471c8f50fb3238e3e408dc8f9e238e3ecc8dc8f9023801454000053b0000122c0000000, 0x2be00000c58000000000000000146000000000000000027600000000517000011d4000059208043e40808800008ea0000288800008c214440000475000014747c811b9091a1128251000008ea00000000000091a000028e844908ea14ec2308f90238e471c7c811b91f6646e47c811c0, 0x2372121c2518461000014a424080000a2a13b0291848d000013ac252052f08ea000028184bb0000145c8e70f9023aa3ecc7c80f9e23d4471c8dc8449090e14a400004a308c2000024085230a2a1458000048d0a5e13ac25d800008ea145c0000503095e00000bb800000000000000000000000000000013b, 0x1f6646e46ee0e991f2047007148eca0000000000004810000000029480000000000000005230000000000000000a5e000000011ce1f2047547d98f901f3c47a88e391b90a76122c28a8000090214a400004ec09d6123429180000948140c23a852f000010042c38000239c3e408ea8fb31f203e788f511c7, 0x23d4391473091d51f66394c76511ea1f20398472291c71ca63a647d991ea1cc23b287c811c71e68391475a8e6123d43ecc74c8f50238e3e407650d8823723e788f50eb51bb83ecc8e38e991e303e408dc8eca1b1047a87cf0df81d6a471c7d98ddc1d3246e47c80f341d9447007658f4f1f3c471c6fc0eb5, 0xa52140c200800008ea148c2c3855800003ecc7c811ea238e46e428a853b0902000024584eb000014a424685160a06000029184750802161c000052f1bb83c5c7998df8239c3e408e70f331c5247387c80e291e6647547148e451f20475478c0f331d943ad88ea8f901c8a394c8f50fb323aa3b287298f90, 0x1b1046e475a8ddc1f66471c74c8f181f2046e47650d881bf03ad48e38fb31bb83a648dc8f901e683b288e00f9e238e37e075a8fb32372377074c8f90238038a476500000000000029d80000000123400000000000000023a8000000000000000fb31f2047a88e391b90b10120429d800009d6122c000048d, 0x8ea14a4000048b0aae471c8dc848109d61410000053b091a0000281848b0a5211d400005870ae0148c7998e291c523ccc8ea8f9023aa3c6079991d51f20391472991ea1d94394c7c811ea1c8a39847298eca23d43e407308e45238e3ecc8f50e611d943e408e38f341c8a47a87d98e991ea0471c7c80eca, 0x23723e4079a0eca23803ecc8dc8ddc1d323e408e00e291d94000000000000a3a00000000475000000000000000238e46e425d848d0a3a00002c384af000011d429d855708c200008e391b90a0614742468000095e161c000053b08ea11242ab80000a52471c8dc851d095e140c000048d0a76000028b0587, 0x1c523b28000000000001444000000009d811d428880000ade129000005570a2211d400005160ade000028e851108c2155c00004750a3a000025d856f091a161c25d80000a3a11d40000557095e14ec7228e611cc239148e38f90238e3cd072291c71f203b286c411b91d323c607c811b91d9436206ee0e99, 0x90e00002948461090200002918000091a000029784750000000028b81770000052c0c6000000000000000015002e600000c500000000057c0000169000005d80000000028c00000b70000000004ec0000e291d94000000000000a2e1458251800008ea15bc28b00000a223b286c40f341d9447007c811c0, 0x23723e408e000000902000024580000a5200002c980000a460000000052f239c3e407af1011241247547d98f901f4238a881690111f20493c7cf11ea238e40448dc8eca0a76000024080000a52000024680000a46000023a852f000000008e70f901ebc404490491d51f663e407d08f9e23d4471c80891b9, 0x249e471c8dc8eca0902000029d8000091a0000294840108ea00002918f9023aa47547c811ea1f6647a87c811c723d43ecc8e38f9023723e788e38fb323723e408e000000a76000025d0000091a0000257000008ea00000000f9023aa47547c811ea1f6647a87c811c723d43ecc8e38f9023723e788e38fb3, 0x14440000592000046e47650511000011d4000051d00003e408dc844a095c000023a80000944000024680000a3a112423a80000a7611847c811c7238e3e408dc8fb323723e408e000000a3a0000257000008ea00002ab00002022493c8e391b91d941474000048d000014ec0000475089214a40001011, 0x1f2047387d991ce1f2047547ed101223c449407d204870a52118800004610902148c2010000091a14bc000000008ea145c00000000000052c0000000031800000000150000000000b980000000057c0000176000005a40000000028c0000000000002dc000000000000a2c100823a80000a2200007c811c0, 0x1f2040b880911bf1f4447a88e38fb31f203f6c0000462090200002948000080412342918000000011d42978401000047388ea8fb31f2047a88ea91ea1f20471c91411bf24a049487df11ea238e3ecc8dc8f90237a000023085290000120400000000a46123400000000a5e11d422500000a2e3e408ee11dc, 0x89211887d1102e1f66471c8090462000014ec000048d080410042948475000000002918fb3238e48a08091252090214ec2250000000012342948000080211d4291846200003e408e390121f4449408e38f9023723f3429d8481000000000000529091a0000000052308ea1004225052f239c47548ea91ea, 0x8dc8fa30a2211d40000000000014748f011bf1f2046e49130461000011d4000051d0000000022504490a3a000023a800008c214ec7c80fda091a14740000000089211d429d800008c2471c817051d091a000000004020a7611d422480000a5240b87e6040108941234000053b0000000023a8529, 0x145c77e10111f3c475476511d51f3c493c8dc85290000118400004810a460000246852f08ea145c0000000029600000000000000006300a80000031404ec000017302be00000bb0000031600000b48146000000000000000000005b87df91c00000000000011e0238000000000511000011d42888402, 0xa4611d42978f90239c47387c811d51f6647547c811ea23aa3ecc8f50f90238e3e788f50fb3238e3e408dc8000090212e82948000000012b80000000000000007c811ce239c3e408ea8fb323aa3e408f511d51f6647a87c811c71f3c47a87d991c71f2046e400005290a2a120400000000a7e00000000000, 0x144425111b91f4214440000000000046e47d0847500000000000051d1f2046e4000059208ea145800000000a3a0000224800008ea14ec23091b91f4212340000000000014ec23a84490a5246e47d0853b00000000000048d0a52100423a85231f203e8492791b91f4212040000000000014a42468000, 0xa4600008ea8fbd1f66493c8e390111f203cd07de848100000000294848d000000002918475000014bc8ea8fbd1f66493c8e3852908c20000240852300000000246852f000011d428b817d0000062c0c5000002a00630000000002ec00000af8173000005dc0000000000005180b480000000000009d0000, 0xa3a3e408dc80000ade147400000001f2046e400004750b240000000048a0a3a112400004750a7600002308f341f7a123400000000a7611d400004490a523e408f511ea1f20471c7d991c71f2046e400004ae091a000000005290aac00000000fb3238e404479a0fbd0a760000000048d0a5200002008475, 0xa5e11d422500000a2e3e408ee11dc1f2047387d991ce1f2047547e7120a237e3ef8929046208c21204291840200000000246852f0000000023a851700000000000017d000000000a8000000000630000000002be00000000173000000000000146000000000b48000027400002888000000011d40000000, 0x1f203e888e391c720243e408dc8000000014a424680000000000029184750802112829791ce23aa40489050fa223aa47a87c80fa3090214a40000402091a00002918000000011d42978401000047388ea8fdc23e03ef87d98f9023d43ef88ea91ea1f2049408e38529090200000000523000012340000000, 0x118429d80001f983e40000044908ea14ec000000008c2471c7d18000080414ec23a844900000000294902e238e123429d8000000011d40000529089211888df90120a76123420104010a52000023a80000000148c8ea920a1f6640488e3844a0000123429480000000100423a852308c400008f51251, 0x1f7a39507d98f9023d4493c23084810000148c000048d0000000029784750000145c0c5000002fa0540000000002ec00000c6015f00000000000000002e600000a30000000004e8000016900000000000051d08ea1474000000023de471c8e391bf23de3e409288fa32372000000000000000000028e8475, 0xa5200000000f9023d4493c7310fbd000012340000529080211d400000000a463e408ea91d51f2047a87d991ea1f20471c2570000091a00002ab00000a4611d40000000239c47549048fbd1ca83ecc7c811ea249e40449278e621f203ef400005290000123400005230000000023a852f000047388ea9209, 0x13ac25d800003160000000000000000000000000000000000000000002ee00000a300000000000000000000000000028e800008ea00002c90000089211d4000053b08c23e408e384bb000014ec00004af00003e408e38592000011d4000048a000014a47c811ea249e39887de80000a76000023a8449, 0x916164c000048d0a461458275800008ea14bc00004010a0600007c811ce1f6647547c811d51f6647a88e384810000128c2ca00000a4612342c98516000014bc23a800009d615c000005171f2047387d991d51f2047547d991ea238e118400004810a46000025184a4091a14bc00005930a68000023a8517, 0x1f2047547298eed1c8a394c8ea8f901d9439848f50fb323aa39147308f9023d43b2877711d51f66398472291ea1f203cd076511c71cc23d747d991ea1b1039147c811c71ddc3b28000052900000000246800000000000000047500000000297800000003e408e70fb323aa3e408ea8fb323d4471c2948000, 0x91a000000005290000000000000000a46000000011d51f203ecc8f511c70b2800002468529000013ac24584750a4600002818570000047547c80fb323d4471c2c980000a521234000048b09d6148c23a80000802140c000052f1bb83ccc7768e29239c3e408e70eed1bf047387c80eb61dda475474d0eca, 0x11ea238e14ec00004af0a06000023a8529089215bc00011ea238e123400004eb0802000029484750a06122c00005231dda37e075b0eed23aa3e408ea8e531dda47547c80eca1cc247a87228e611f2047a87650eee1cc239148f50f901e683b288e38fb323d436207228f90238e3bb87650000, 0x533000014747770eca0000147400000000a3a000028b0533000011d4000056f0976000029d84bb000011d429d80000ade12bc28180000a7611d400004af0ade14a47298eed1d9439848f50f9023d43b2877711ea1f203cd076511c71b1039147c811c71ddc3b28000053b0000000023a8000, 0x91a00002458000000000002978e2a1f7a3ecc8ea8eca23aa3ecc8f691c70a520000000048d0000148c23a852f000000007150fbd1f66475476511d51f6647b48e38481000000002918000091a14bc23a80000000145c0c5800002a005f40000000000000000af818c000004e80bb8000028c00000b98000, 0x6300000000028c0000000000002e60000000051d00000000000053e0a2c000023a8000000014ec230853b0000000023a84490a52123400000000a52100423a85231f2047548ea8f9023d43ecc8f50f90238e0000246852900001228000000000003e408ea91d51f2047a87d991ea1f20471c0000529, 0x80200008e711d51fb847c07df0fb31f2047a87df11d523d43e4092811c7000000002918000091a0000000052f08ea112800005171f2047708ee0f90239c3ecc8e70f9023aa3f3890511bf1f7c4948240852308040000000048d0a5e000000004750a2e0000000000002a00000000017d000000000af8000, 0x89200000000529205c471c000000008ea0000294844908c446fc8090402080214a400004750000000029191d52414123429480000000100423a852308c400008f512510a52123400000000000148c23a8401089414bc8e711d5202448287d111d523d43e407d180000804123400005230000000023a852f, 0xa5e0000000051723b83e407d991ce23aa3f647de924f1cc447387d98f9023d447b4291800000000000246852f000011d428b8000000005400000000000000000be815f000004e8000000003180518000000000000000000017323de471c000000000000000230853b000011d429d80000000118429d8475, 0xa523e408f5000008ea1648294800000003e408f505290000100400004750a4600009278e621f2047a88f6848d00000000000052308ea00002978f90239c47387c811d51f6647547c811ea0000123424505230000000023a800000003e408e711ce1f2047547d991d51f2047a800005230a0412340000000, 0xa4611d4000052f1f2047388e70f9023aa3ecc8ea8f9023d40000291848a00000000297800000003ef472a11ce1f203b28291800000001234297800008ea145c00001780000000009d000002be05f4000013b000000000a3018c0000062c00000000000000029d84bb0a760000230800008ea00002248000, 0x1f2047387d991ce1f2047547e7120a237e3ef8929040200000000246852f0000000023a8517000000000000178000000000af8000000005f40000000028c0000000018c00000000000053b0000118423a8000089214a47c811ea000011d42578000000014a4000040108ea148c0000f901d9412340000000, 0x8ea0000294844908c446fc8090529000011d400000000a46475490500000000100423a852308c400008f5125100000000000052308ea1004225052f239c4754809120a1f44123400005230000000023a852f080200008e711d51fb847c07df05230000123400000000a5e11d422500000a2e3e408ee11dc, 0xa463e408ea8502000011d400000001f2047542c900000a460000000052f239c3e409278fd91cc40000291800008ea14bc0000000239c3e409278fd91cc4000024680000a5e11d400000000a2e04e8000017802be00000000000000005f40a3000002ee0000000018c000000000000461089200000000529, 0x239c3bec78c0f90239c3b287298e461df647387c80e531d9447547d991ce1ca63bec7c811d51cc23b2800000000000000000000000000145c00000000b28123429784a30a2c11d428b80000aae13b000000000000000000000000000000009d8000000005dc00000000316000022485290000100423a8000, 0x916155c2918475091613ac2978e291d6a3b286fc11ce1f2047387650e53239c3e407298eca23aa394c77d8f9023aa3984765000000000000000000000000000291848b0aae11d4297840109d6000024684a30a8014bc23a85570a08000028b8eb51d34377075a91dc1f2047707148eb523b83e407650df8, 0x2fa000000004750000148c7c811d5000011d400000000a46000023a852f00001234000052f08ea000028b8f9023b847707c811ce1f6647387c811d5000014bc00000000a2e000000000000000057c0bc0000000004ec000014602fa0000000018b000014a4257850308ea13ac28b0523080211d429184eb, 0x2be00000000000000005e00a30000000005dc000017d0000000029184750a461188000052308ea1004225052f239c4754000000008ea14bc2008000239c475400000000a5e11d422500000a2e3e408ee11dc1f204738246852f0000000023a851700000000000015f000000000bc0000000005180000000, 0xbc0000000011d4000052f1f204738000052f000000007c811ce000011d400000000a2e3e408ee052f000011d428b8000000006080000000000000000a30178000000000c5000008ea00002978f90239c0000297800000003e408e7000008ea000000005171f204770297800008ea145c0000000, 0xc10000000011d400005171f2047700000475000000000000000028c06080000176000000007c811dc000000000000000000006080a300000276062800001780802112829784750a5e1004000052f08ea112800005171f2047708ee0f90239c000000004750a2e00000000000030400000000146, 0xb700000000145c000000002dc00000000000000005180000176027600000c1044a0000145c23a8517000000000000146]),
  (42, 84, [0x1a]),
  (70, 140, [0x19])
]

private def allChunks : List (List (Nat × Nat × List Nat)) := [rChunk_0, rChunk_1, rChunk_2, rChunk_3]

private theorem rChunk_0_ok : checkRecList rChunk_0 = true := by decide +kernel
private theorem rChunk_1_ok : checkRecList rChunk_1 = true := by decide +kernel
private theorem rChunk_2_ok : checkRecList rChunk_2 = true := by decide +kernel
private theorem rChunk_3_ok : checkRecList rChunk_3 = true := by decide +kernel

private lemma allChunks_ok : ∀ c ∈ allChunks, checkRecList c = true := by
  intro c hc; dsimp only [allChunks] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact rChunk_0_ok
  · exact rChunk_1_ok
  · exact rChunk_2_ok
  · exact rChunk_3_ok

private def allKeys3 : List (Nat × Nat) :=
  allChunks.flatMap (fun c => c.map (fun r => (r.1, r.2.1)))

private def dsList : List Nat := [1, 3, 5, 7, 15, 21, 35]

private def evens210 : List Nat :=
  (List.range 104).map (fun k => 2 * (k + 1))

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
      if b != e1 && (5 <= (pool3 e1 b).length) then
        let (t, u) := getAff3 d b
        let (k1, k2) := mapKey3 e1 b t u
        (Nat.gcd u 210 == 1) && (t == 0 || t == e1 || t == b) &&
        let img := [((u * sub210 0 t) % 210), ((u * sub210 e1 t) % 210), ((u * sub210 b t) % 210)]
        img.contains 0 && img.contains k1 && img.contains k2 &&
        (0 < k1) && (k1 < k2) && (k2 < 210) && allKeys3.contains (k1, k2)
      else true))

private theorem checkAff3_ok : checkAff3 = true := by decide +kernel

private lemma checkRecList_mem (L : List (Nat × Nat × List Nat)) (h : checkRecList L = true) :
    ∀ r ∈ L, checkRec3 r = true := by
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

end H3R1H1R1H1R1H3

theorem OMA.solution :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1.H3 := by
  classical
  intro B0 hB08 h0B0 hE03 hnB0
  by_contra hnc0
  let E0 := B0.filter (fun x : ZMod 210 => x.val % 2 = 0)
  have h0E0 : (0 : ZMod 210) ∈ E0 := Finset.mem_filter.mpr ⟨h0B0, by decide⟩
  have hE0e_card : (E0.erase 0).card = 2 := by rw [Finset.card_erase_of_mem h0E0, hE03]
  obtain ⟨e1, e2, he12, hE0er⟩ := Finset.card_eq_two.mp hE0e_card
  have he1_er : e1 ∈ E0.erase 0 := by rw [hE0er]; simp
  have he2_er : e2 ∈ E0.erase 0 := by rw [hE0er]; simp
  have he1_ne0 : e1 ≠ 0 := (Finset.mem_erase.mp he1_er).1
  have he2_ne0 : e2 ≠ 0 := (Finset.mem_erase.mp he2_er).1
  have he1E0 : e1 ∈ E0 := (Finset.mem_erase.mp he1_er).2
  have he2E0 : e2 ∈ E0 := (Finset.mem_erase.mp he2_er).2
  have he1B0 : e1 ∈ B0 := (Finset.mem_filter.mp he1E0).1
  have he2B0 : e2 ∈ B0 := (Finset.mem_filter.mp he2E0).1
  have he1_ev : e1.val % 2 = 0 := (Finset.mem_filter.mp he1E0).2
  have he2_ev : e2.val % 2 = 0 := (Finset.mem_filter.mp he2E0).2
  -- Step 1: scale e1 to 2*d via unit_scale_even210
  obtain ⟨u0, d, hd_mem, hu0e1⟩ := H3R1H1R1H1R1H3.unit_scale_even210 e1 he1_ne0 he1_ev
  have hd_in : d ∈ H3R1H1R1H1R1H3.dsList := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
    dsimp only [H3R1H1R1H1R1H3.dsList]
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hd_lt : 2 * d < 210 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
  have hu0_inj : Function.Injective (fun x : ZMod 210 => (u0 : ZMod 210) * x) := fun x y hxy => by
    have := congrArg (fun z : ZMod 210 => ((u0⁻¹ : (ZMod 210)ˣ) : ZMod 210) * z) hxy
    simpa [← mul_assoc] using this
  have hu0_odd : (u0 : ZMod 210).val % 2 = 1 := by
    have hcop2 : Nat.Coprime (u0 : ZMod 210).val 2 :=
      (ZMod.val_coe_unit_coprime u0).coprime_dvd_right (by decide : 2 ∣ 210)
    have hndvd : ¬ 2 ∣ (u0 : ZMod 210).val := fun hd => by
      have := Nat.dvd_gcd hd (dvd_refl 2); rw [hcop2] at this; omega
    omega
  have hu0_mod2 : ∀ x : ZMod 210, ((u0 : ZMod 210) * x).val % 2 = x.val % 2 := fun x => by
    rw [ZMod.val_mul]
    have h1 : ((u0 : ZMod 210).val * x.val % 210) % 2 = ((u0 : ZMod 210).val * x.val) % 2 := by omega
    rw [h1, Nat.mul_mod, hu0_odd, one_mul, Nat.mod_mod]
  let B := B0.image (fun x => (u0 : ZMod 210) * x)
  have hnc : ¬ H3R1H1R1H1R1H3.Coll2 B := fun hc =>
    hnc0 (H3R1H1R1H1R1H3.coll2_of_affine u0 0 (by simpa [sub_zero] using hc))
  have hB8 : B.card = 8 := (Finset.card_image_of_injective B0 hu0_inj).trans hB08
  have h0B : (0 : ZMod 210) ∈ B := Finset.mem_image.mpr ⟨0, h0B0, mul_zero _⟩
  let a : ZMod 210 := ((2 * d : ℕ) : ZMod 210)
  have ha_val : a.val = 2 * d := ZMod.val_natCast_of_lt hd_lt
  have haB : a ∈ B := Finset.mem_image.mpr ⟨e1, he1B0, hu0e1⟩
  have ha_ev : a.val % 2 = 0 := by rw [ha_val]; omega
  let b : ZMod 210 := (u0 : ZMod 210) * e2
  have hbB : b ∈ B := Finset.mem_image_of_mem _ he2B0
  have hb_ev : b.val % 2 = 0 := by dsimp [b]; rw [hu0_mod2]; exact he2_ev
  have hb_ne0 : b ≠ 0 := fun h => he2_ne0 (hu0_inj (by simpa [b] using h))
  have hb_nea : b ≠ a := fun h => he12 (hu0_inj (by dsimp only; rw [hu0e1]; exact h.symm))
  have hb_val_ne : b.val ≠ 2 * d := fun h => hb_nea (ZMod.val_injective 210 (by rw [h, ha_val]))
  have hb_pos : 0 < b.val := by
    by_contra h0; apply hb_ne0; exact ZMod.val_injective 210 (by simpa using (show b.val = 0 by omega))
  have hnB : ∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x) := by
    intro x hx y hy hunit
    rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
    apply hnB0 x0 hx0 y0 hy0
    have hmul : (u0 : ZMod 210) * (y0 - x0) = (u0 : ZMod 210) * y0 - (u0 : ZMod 210) * x0 := by ring
    rw [← hmul] at hunit
    have := (u0⁻¹).isUnit.mul hunit
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using this
  let O := B.filter (fun x : ZMod 210 => x.val % 2 ≠ 0)
  have hEcard : (B.filter (fun x : ZMod 210 => x.val % 2 = 0)).card = 3 := by
    have hEq : B.filter (fun x : ZMod 210 => x.val % 2 = 0) = E0.image (fun x => (u0 : ZMod 210) * x) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_image, B, E0]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩; exact ⟨x, ⟨hx, by rwa [hu0_mod2] at hz⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxv⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rw [hu0_mod2]; exact hxv⟩
    rw [hEq, Finset.card_image_of_injective E0 hu0_inj, hE03]
  have hOcard : O.card = 5 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := B) (p := fun x : ZMod 210 => x.val % 2 = 0)
    have hOeq : O = B.filter (fun x : ZMod 210 => ¬ x.val % 2 = 0) := rfl
    rw [← hOeq, hEcard] at hadd; omega
  have hO_in_pool : ∀ x ∈ O, x.val ∈ H3R1H1R1H1R1H3.pool3 (2 * d) b.val := by
    intro x hx
    have hxB : x ∈ B := (Finset.mem_filter.mp hx).1
    have hxodd : x.val % 2 = 1 := by have := (Finset.mem_filter.mp hx).2; omega
    dsimp only [H3R1H1R1H1R1H3.pool3]
    rw [List.mem_filter]
    refine ⟨H3R1H1R1H1R1H3.mem_allOdds x.val x.val_lt hxodd
      (H3R1H1R1H1R1H3.nonUnit105_of_not_isUnit hxodd (by simpa only [sub_zero] using hnB 0 h0B x hxB)), ?_⟩
    simp only [Bool.and_eq_true]
    have hodd_sub : ∀ e : ZMod 210, e.val % 2 = 0 → (x - e).val % 2 = 1 := fun e he => by
      rw [← H3R1H1R1H1R1H3.sub210_eq_val]; dsimp only [H3R1H1R1H1R1H3.sub210]; have := x.val_lt; have := e.val_lt; omega
    constructor
    · rw [← ha_val, H3R1H1R1H1R1H3.sub210_eq_val]
      exact H3R1H1R1H1R1H3.nonUnit105_of_not_isUnit (hodd_sub a ha_ev) (hnB a haB x hxB)
    · rw [H3R1H1R1H1R1H3.sub210_eq_val]
      exact H3R1H1R1H1R1H3.nonUnit105_of_not_isUnit (hodd_sub b hb_ev) (hnB b hbB x hxB)
  have hpool_ge5 : 5 ≤ (H3R1H1R1H1R1H3.pool3 (2 * d) b.val).length := by
    let Xvals := (O.image ZMod.val).toList
    have hXlen : Xvals.length = 5 := by
      rw [Finset.length_toList, Finset.card_image_of_injective O (ZMod.val_injective 210), hOcard]
    have hXnd : Xvals.Nodup := Finset.nodup_toList _
    have hXsub : ∀ z ∈ Xvals, z ∈ H3R1H1R1H1R1H3.pool3 (2 * d) b.val := by
      intro z hz; rw [Finset.mem_toList, Finset.mem_image] at hz
      rcases hz with ⟨x, hx, rfl⟩; exact hO_in_pool x hx
    have hle := H3R1H1R1H1R1H3.list_card_le_of_nodup_sub Xvals _ hXnd hXsub
    omega
  -- Step 2: lookup affine map (tN, uN) from checkAff3_ok
  have haff := H3R1H1R1H1R1H3.checkAff3_ok
  dsimp only [H3R1H1R1H1R1H3.checkAff3] at haff
  rw [List.all_eq_true] at haff
  have haff1 := haff d hd_in
  rw [List.all_eq_true] at haff1
  have haff2 := haff1 b.val (H3R1H1R1H1R1H3.mem_evens210 b.val hb_pos b.val_lt hb_ev)
  have hcond : (b.val != 2 * d && decide (5 ≤ (H3R1H1R1H1R1H3.pool3 (2 * d) b.val).length)) = true := by
    simp [hb_val_ne, hpool_ge5]
  rw [if_pos hcond] at haff2
  let tu := H3R1H1R1H1R1H3.getAff3 d b.val
  let kk := H3R1H1R1H1R1H3.mapKey3 (2 * d) b.val tu.1 tu.2
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at haff2
  rcases haff2 with ⟨⟨hucop', htmem0⟩, ⟨⟨⟨⟨⟨⟨himg0', himgk1'⟩, himgk2'⟩, hk1pos'⟩, hk12'⟩, hk2lt'⟩, hkey_in'⟩⟩
  have hucop : Nat.gcd tu.2 210 = 1 := hucop'
  have htmem : tu.1 = 0 ∨ tu.1 = 2 * d ∨ tu.1 = b.val := by
    rcases htmem0 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have himg0 : 0 ∈ [tu.2 * H3R1H1R1H1R1H3.sub210 0 tu.1 % 210,
      tu.2 * H3R1H1R1H1R1H3.sub210 (2 * d) tu.1 % 210,
      tu.2 * H3R1H1R1H1R1H3.sub210 b.val tu.1 % 210] := himg0'
  have himgk1 : kk.1 ∈ [tu.2 * H3R1H1R1H1R1H3.sub210 0 tu.1 % 210,
      tu.2 * H3R1H1R1H1R1H3.sub210 (2 * d) tu.1 % 210,
      tu.2 * H3R1H1R1H1R1H3.sub210 b.val tu.1 % 210] := himgk1'
  have himgk2 : kk.2 ∈ [tu.2 * H3R1H1R1H1R1H3.sub210 0 tu.1 % 210,
      tu.2 * H3R1H1R1H1R1H3.sub210 (2 * d) tu.1 % 210,
      tu.2 * H3R1H1R1H1R1H3.sub210 b.val tu.1 % 210] := himgk2'
  have hk1pos : 0 < kk.1 := hk1pos'
  have hk12 : kk.1 < kk.2 := hk12'
  have hk2lt : kk.2 < 210 := hk2lt'
  have hkey_in : kk ∈ H3R1H1R1H1R1H3.allKeys3 := hkey_in'
  -- Construct unit u and shift t
  have hu_unit : IsUnit (tu.2 : ZMod 210) := (ZMod.isUnit_iff_coprime tu.2 210).mpr hucop
  let u : (ZMod 210)ˣ := hu_unit.unit
  have hu_coe : (u : ZMod 210) = (tu.2 : ZMod 210) := IsUnit.unit_spec hu_unit
  let t : ZMod 210 := (tu.1 : ZMod 210)
  have ht_lt : tu.1 < 210 := by
    rcases htmem with h | h | h
    · omega
    · omega
    · rw [h]; exact b.val_lt
  have ht_val : t.val = tu.1 := ZMod.val_natCast_of_lt ht_lt
  have ht_ev : t.val % 2 = 0 := by
    rw [ht_val]; rcases htmem with h | h | h
    · omega
    · omega
    · rw [h]; exact hb_ev
  have hu_odd : (u : ZMod 210).val % 2 = 1 := by
    have hcop2 : Nat.Coprime (u : ZMod 210).val 2 :=
      (ZMod.val_coe_unit_coprime u).coprime_dvd_right (by decide : 2 ∣ 210)
    have hndvd : ¬ 2 ∣ (u : ZMod 210).val := fun hd => by
      have := Nat.dvd_gcd hd (dvd_refl 2); rw [hcop2] at this; omega
    omega
  let f : ZMod 210 → ZMod 210 := fun x => (u : ZMod 210) * (x - t)
  have hfinj : Function.Injective f := fun x y hxy => by
    dsimp [f] at hxy
    have h1 := congrArg (fun z : ZMod 210 => ((u⁻¹ : (ZMod 210)ˣ) : ZMod 210) * z) hxy
    simp only [← mul_assoc, Units.inv_mul, one_mul] at h1
    exact sub_left_inj.mp h1
  let B' := B.image f
  have hnc' : ¬ H3R1H1R1H1R1H3.Coll2 B' := fun hc => hnc (H3R1H1R1H1R1H3.coll2_of_affine u t hc)
  have hf_val : ∀ x : ZMod 210, (f x).val = (tu.2 * H3R1H1R1H1R1H3.sub210 x.val tu.1) % 210 := by
    intro x; dsimp only [f]
    rw [hu_coe, ZMod.val_mul, ZMod.val_natCast, ← ht_val, H3R1H1R1H1R1H3.sub210_eq_val]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hf_in_B' : ∀ z : Nat, z ∈ [tu.2 * H3R1H1R1H1R1H3.sub210 0 tu.1 % 210,
      tu.2 * H3R1H1R1H1R1H3.sub210 (2 * d) tu.1 % 210,
      tu.2 * H3R1H1R1H1R1H3.sub210 b.val tu.1 % 210] → (z : ZMod 210) ∈ B' := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · have h0v : (0 : ZMod 210).val = 0 := by decide
      have heq : ((tu.2 * H3R1H1R1H1R1H3.sub210 0 tu.1 % 210 : Nat) : ZMod 210) = f 0 := by
        rw [← h0v, ← hf_val 0, ZMod.natCast_zmod_val]
      rw [heq]; exact Finset.mem_image_of_mem f h0B
    · have heq : ((tu.2 * H3R1H1R1H1R1H3.sub210 (2 * d) tu.1 % 210 : Nat) : ZMod 210) = f a := by
        rw [← ha_val, ← hf_val a, ZMod.natCast_zmod_val]
      rw [heq]; exact Finset.mem_image_of_mem f haB
    · have heq : ((tu.2 * H3R1H1R1H1R1H3.sub210 b.val tu.1 % 210 : Nat) : ZMod 210) = f b := by
        rw [← hf_val b, ZMod.natCast_zmod_val]
      rw [heq]; exact Finset.mem_image_of_mem f hbB
  have h0B' : (0 : ZMod 210) ∈ B' := by simpa using hf_in_B' 0 himg0
  have hk1B' : (kk.1 : ZMod 210) ∈ B' := hf_in_B' kk.1 himgk1
  have hk2B' : (kk.2 : ZMod 210) ∈ B' := hf_in_B' kk.2 himgk2
  have hnB' : ∀ x ∈ B', ∀ y ∈ B', ¬ IsUnit (y - x) := by
    intro x hx y hy hunit
    rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
    apply hnB x0 hx0 y0 hy0
    have hmul : (u : ZMod 210) * (y0 - x0) = f y0 - f x0 := by dsimp [f]; ring
    rw [← hmul] at hunit
    have := (u⁻¹).isUnit.mul hunit
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using this
  have hf_mod2 : ∀ x : ZMod 210, (f x).val % 2 = x.val % 2 := by
    intro x; dsimp only [f]; rw [ZMod.val_mul]
    have h1 : ((u : ZMod 210).val * (x - t).val % 210) % 2 = ((u : ZMod 210).val * (x - t).val) % 2 := by omega
    rw [h1, Nat.mul_mod, hu_odd, one_mul, Nat.mod_mod, ← H3R1H1R1H1R1H3.sub210_eq_val]
    dsimp only [H3R1H1R1H1R1H3.sub210]
    have := x.val_lt; have := t.val_lt; omega
  have hk_ev : ∀ k : Nat, k < 210 → k ∈ [tu.2 * H3R1H1R1H1R1H3.sub210 0 tu.1 % 210,
      tu.2 * H3R1H1R1H1R1H3.sub210 (2 * d) tu.1 % 210,
      tu.2 * H3R1H1R1H1R1H3.sub210 b.val tu.1 % 210] → k % 2 = 0 := by
    intro k hklt hkmem
    have hm : k % 2 = ((k : ZMod 210)).val % 2 := by rw [ZMod.val_natCast_of_lt hklt]
    rw [hm]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hkmem
    rcases hkmem with h | h | h
    · have h0v : (0 : ZMod 210).val = 0 := by decide
      have : ((k : ZMod 210)) = f 0 := by rw [h, ← h0v, ← hf_val 0, ZMod.natCast_zmod_val]
      rw [this, hf_mod2]; decide
    · have : ((k : ZMod 210)) = f a := by rw [h, ← ha_val, ← hf_val a, ZMod.natCast_zmod_val]
      rw [this, hf_mod2]; exact ha_ev
    · have : ((k : ZMod 210)) = f b := by rw [h, ← hf_val b, ZMod.natCast_zmod_val]
      rw [this, hf_mod2]; exact hb_ev
  have hk1_ev : kk.1 % 2 = 0 := hk_ev kk.1 (by omega) himgk1
  have hk2_ev : kk.2 % 2 = 0 := hk_ev kk.2 hk2lt himgk2
  -- Extract verified record for kk
  dsimp only [H3R1H1R1H1R1H3.allKeys3] at hkey_in
  rw [List.mem_flatMap] at hkey_in
  rcases hkey_in with ⟨chunk, hchunk_in, hmap_in⟩
  rw [List.mem_map] at hmap_in
  rcases hmap_in with ⟨r, hr_in, hr_eq⟩
  have hr_ok : H3R1H1R1H1R1H3.checkRec3 r = true :=
    H3R1H1R1H1R1H3.checkRecList_mem chunk (H3R1H1R1H1R1H3.allChunks_ok chunk hchunk_in) r hr_in
  rcases r with ⟨r1, r2, rws⟩
  dsimp only at hr_eq
  have hr1 : r1 = kk.1 := congrArg Prod.fst hr_eq
  have hr2 : r2 = kk.2 := congrArg Prod.snd hr_eq
  subst hr1; subst hr2
  dsimp only [H3R1H1R1H1R1H3.checkRec3] at hr_ok
  let O' := O.image f
  have hO'card : O'.card = 5 := (Finset.card_image_of_injective O hfinj).trans hOcard
  let X := (O'.image ZMod.val).toList
  have hXnd : X.Nodup := Finset.nodup_toList _
  have hXlen : X.length = 5 := by
    rw [Finset.length_toList, Finset.card_image_of_injective O' (ZMod.val_injective 210), hO'card]
  have hBnd : [0, kk.1, kk.2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨by omega, by omega⟩, by omega, by simp⟩
  have hBlt : ∀ z ∈ [0, kk.1, kk.2], z < 210 := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> omega
  have hBmem : ∀ z ∈ [0, kk.1, kk.2], (z : ZMod 210) ∈ B' := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · simpa using h0B'
    · exact hk1B'
    · exact hk2B'
  have hXprop : ∀ x ∈ X, x ∈ H3R1H1R1H1R1H3.pool3 kk.1 kk.2 ∧ x ∉ [0, kk.1, kk.2] ∧ x < 210 ∧ (x : ZMod 210) ∈ B' := by
    intro x hx
    rw [Finset.mem_toList, Finset.mem_image] at hx
    rcases hx with ⟨y, hyO', rfl⟩
    rcases Finset.mem_image.mp hyO' with ⟨y0, hy0O, rfl⟩
    have hy0B : y0 ∈ B := (Finset.mem_filter.mp hy0O).1
    have hy0odd : y0.val % 2 = 1 := by have := (Finset.mem_filter.mp hy0O).2; omega
    have hyB' : f y0 ∈ B' := Finset.mem_image_of_mem f hy0B
    have hyodd : (f y0).val % 2 = 1 := by rw [hf_mod2]; exact hy0odd
    have hnot : (f y0).val ∉ [0, kk.1, kk.2] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨by omega, by omega, by omega⟩
    have hinp : (f y0).val ∈ H3R1H1R1H1R1H3.pool3 kk.1 kk.2 := by
      dsimp only [H3R1H1R1H1R1H3.pool3]
      rw [List.mem_filter]
      refine ⟨H3R1H1R1H1R1H3.mem_allOdds (f y0).val (f y0).val_lt hyodd
        (H3R1H1R1H1R1H3.nonUnit105_of_not_isUnit hyodd (by simpa only [sub_zero] using hnB' 0 h0B' (f y0) hyB')), ?_⟩
      simp only [Bool.and_eq_true]
      have hsub_ok : ∀ (k : Nat), k < 210 → k % 2 = 0 → (k : ZMod 210) ∈ B' →
          H3R1H1R1H1R1H3.nonUnit105 (H3R1H1R1H1R1H3.sub210 (f y0).val k) = true := fun k hklt hkev hkB' => by
        have hkv : ((k : ZMod 210)).val = k := ZMod.val_natCast_of_lt hklt
        rw [← hkv, H3R1H1R1H1R1H3.sub210_eq_val]
        have hodd_sub : (f y0 - (k : ZMod 210)).val % 2 = 1 := by
          rw [← H3R1H1R1H1R1H3.sub210_eq_val]; dsimp only [H3R1H1R1H1R1H3.sub210]
          have := (f y0).val_lt; omega
        exact H3R1H1R1H1R1H3.nonUnit105_of_not_isUnit hodd_sub (hnB' (k : ZMod 210) hkB' (f y0) hyB')
      exact ⟨hsub_ok kk.1 (by omega) hk1_ev hk1B', hsub_ok kk.2 hk2lt hk2_ev hk2B'⟩
    exact ⟨hinp, hnot, (f y0).val_lt, by simpa only [ZMod.natCast_zmod_val] using hyB'⟩
  exact H3R1H1R1H1R1H3.checkRoot_sound B' hnc' [0, kk.1, kk.2] 5 (H3R1H1R1H1R1H3.pool3 kk.1 kk.2) rws
    hr_ok hBnd hBlt hBmem X hXnd hXlen hXprop
