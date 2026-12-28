import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-
Zero-certificate-data algebraic proof of
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3
(modulus-390 |E| = 2, divisor d = 3, e = 6).

For e = 6, the odd elements x in ZMod 390 with 3 not dividing x and both x and
x - 6 non-coprime to 195 form the 4-element set {91, 175, 221, 305}, which
splits into two forbidden pairs 91 + 305 = 6 and 175 + 221 = 6. Hence every
collision-free 7-element set O has either:
- Branch A: at least 6 elements in 3 + 6Z (refuted modulo x |-> 6 - x by S4
  bad0..bad4 tables on Table80 / ZMod 65), or
- Branch B: exactly 2 outsiders from {(91,175), (91,221), (175,305), (221,305)}
  and 5 elements in 3 + 6Z (refuted by the exact same S4 bad0..bad4 tables on
  Table80 / ZMod 65).
(0 stored witnesses, 0 bitwise kernel ops).
-/

open Finset

namespace Mod390H2R1H2R1H3

private abbrev V390 := ZMod 390

private def sub390 (a b : Nat) : Nat := (a + 390 - b) % 390

/- Table80 (5 x 4 x 4 = 80 booleans) for ZMod 65 lookups -/

private structure Row4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool

private def Row4.empty : Row4 := ⟨false, false, false, false⟩

private def Row4.get (r : Row4) (i : Nat) : Bool :=
  match i with | 0 => r.b0 | 1 => r.b1 | 2 => r.b2 | _ => r.b3

private def Row4.set (r : Row4) (i : Nat) : Row4 :=
  match i with
  | 0 => ⟨true, r.b1, r.b2, r.b3⟩
  | 1 => ⟨r.b0, true, r.b2, r.b3⟩
  | 2 => ⟨r.b0, r.b1, true, r.b3⟩
  | _ => ⟨r.b0, r.b1, r.b2, true⟩

private lemma Row4.get_empty (i : Nat) : Row4.empty.get i = false := by
  unfold Row4.get Row4.empty
  cases i with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl

private lemma Row4.get_set_iff (r : Row4) (i j : Nat) (hi : i < 4) (hj : j < 4) :
    (r.set i).get j = true ↔ j = i ∨ r.get j = true := by
  interval_cases i <;> interval_cases j <;> simp [Row4.set, Row4.get]

private structure Row16 where
  r0 : Row4
  r1 : Row4
  r2 : Row4
  r3 : Row4

private def Row16.empty : Row16 := ⟨Row4.empty, Row4.empty, Row4.empty, Row4.empty⟩

private def Row16.get (r : Row16) (i : Nat) : Bool :=
  (match i / 4 with | 0 => r.r0 | 1 => r.r1 | 2 => r.r2 | _ => r.r3).get (i % 4)

private def Row16.set (r : Row16) (i : Nat) : Row16 :=
  let q := i / 4; let m := i % 4
  match q with
  | 0 => ⟨r.r0.set m, r.r1, r.r2, r.r3⟩
  | 1 => ⟨r.r0, r.r1.set m, r.r2, r.r3⟩
  | 2 => ⟨r.r0, r.r1, r.r2.set m, r.r3⟩
  | _ => ⟨r.r0, r.r1, r.r2, r.r3.set m⟩

private lemma Row16.get_empty (i : Nat) : Row16.empty.get i = false := by
  unfold Row16.get Row16.empty
  cases h : i / 4 with
  | zero => exact Row4.get_empty _
  | succ k => cases k with | zero => exact Row4.get_empty _ | succ k => cases k <;> exact Row4.get_empty _

private lemma Row16.get_set_iff (r : Row16) (i j : Nat) (hi : i < 16) (hj : j < 16) :
    (r.set i).get j = true ↔ j = i ∨ r.get j = true := by
  have hiq : i / 4 < 4 := by omega
  have hjq : j / 4 < 4 := by omega
  have him : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have hjm : j % 4 < 4 := Nat.mod_lt _ (by decide)
  have hdiv : j = i ↔ j / 4 = i / 4 ∧ j % 4 = i % 4 := by omega
  unfold Row16.set Row16.get
  generalize hqi : i / 4 = qi at hiq hdiv ⊢
  generalize hqj : j / 4 = qj at hjq hdiv ⊢
  interval_cases qi <;> interval_cases qj <;> simp [Row4.get_set_iff _ _ _ him hjm, hdiv]

private structure Table80 where
  r0 : Row16
  r1 : Row16
  r2 : Row16
  r3 : Row16
  r4 : Row16

private def Table80.empty : Table80 := ⟨Row16.empty, Row16.empty, Row16.empty, Row16.empty, Row16.empty⟩

private def Table80.get (t : Table80) (i : Nat) : Bool :=
  (match i / 16 with | 0 => t.r0 | 1 => t.r1 | 2 => t.r2 | 3 => t.r3 | _ => t.r4).get (i % 16)

private def Table80.set (t : Table80) (i : Nat) : Table80 :=
  let q := i / 16; let m := i % 16
  match q with
  | 0 => ⟨t.r0.set m, t.r1, t.r2, t.r3, t.r4⟩
  | 1 => ⟨t.r0, t.r1.set m, t.r2, t.r3, t.r4⟩
  | 2 => ⟨t.r0, t.r1, t.r2.set m, t.r3, t.r4⟩
  | 3 => ⟨t.r0, t.r1, t.r2, t.r3.set m, t.r4⟩
  | _ => ⟨t.r0, t.r1, t.r2, t.r3, t.r4.set m⟩

private lemma Table80.get_empty (i : Nat) : Table80.empty.get i = false := by
  unfold Table80.get Table80.empty
  cases h : i / 16 with
  | zero => exact Row16.get_empty _
  | succ k => cases k with
    | zero => exact Row16.get_empty _
    | succ k => cases k with
      | zero => exact Row16.get_empty _
      | succ k => cases k <;> exact Row16.get_empty _

private lemma Table80.get_set_iff (t : Table80) (i j : Nat) (hi : i < 80) (hj : j < 80) :
    (t.set i).get j = true ↔ j = i ∨ t.get j = true := by
  have hiq : i / 16 < 5 := by omega
  have hjq : j / 16 < 5 := by omega
  have him : i % 16 < 16 := Nat.mod_lt _ (by decide)
  have hjm : j % 16 < 16 := Nat.mod_lt _ (by decide)
  have hdiv : j = i ↔ j / 16 = i / 16 ∧ j % 16 = i % 16 := by omega
  unfold Table80.set Table80.get
  generalize hqi : i / 16 = qi at hiq hdiv ⊢
  generalize hqj : j / 16 = qj at hjq hdiv ⊢
  interval_cases qi <;> interval_cases qj <;> simp [Row16.get_set_iff _ _ _ him hjm, hdiv]

/- S4-level bad0..bad4 tables on ZMod 65 (for 3 + 6Z elements in ZMod 390) -/

private structure Bad5 where
  b0 : Table80
  b1 : Table80
  b2 : Table80
  b3 : Table80
  b4 : Table80

private def addTern5 (anc : Nat) : List Nat → Nat → Bad5 → Bad5
  | [], acc, st =>
    let s0 := acc
    let s1 := (acc + anc) % 390
    let s2 := (acc + 2 * anc) % 390
    let s3 := (acc + 3 * anc) % 390
    let s4 := (acc + 4 * anc) % 390
    ⟨if s0 % 6 == 0 then st.b0.set (s0 / 6) else st.b0,
     if s1 % 6 == 3 then st.b1.set (s1 / 6) else st.b1,
     if s2 % 6 == 0 then st.b2.set (s2 / 6) else st.b2,
     if s3 % 6 == 3 then st.b3.set (s3 / 6) else st.b3,
     if s4 % 6 == 0 then st.b4.set (s4 / 6) else st.b4⟩
  | y :: ys, acc, st =>
    let d := sub390 y anc
    let st1 := addTern5 anc ys acc st
    let st2 := addTern5 anc ys ((acc + d) % 390) st1
    addTern5 anc ys ((acc + 390 - d) % 390) st2

private def buildBad5 (e o1 o2 : Nat) : Bad5 :=
  let st0 : Bad5 := ⟨Table80.empty, Table80.empty, Table80.empty, Table80.empty, Table80.empty⟩
  let st1 := addTern5 0 [e, o1, o2] 0 st0
  let st2 := addTern5 e [0, o1, o2] 0 st1
  let st3 := addTern5 o1 [0, e, o2] 0 st2
  addTern5 o2 [0, e, o1] 0 st3

private def coll4 (e o1 o2 : Nat) : Bool :=
  (2 * o1) % 390 == e || (2 * o2) % 390 == e ||
  (o1 + o2) % 390 == 0 || (o1 + o2) % 390 == e || (o1 + o2) % 390 == (2 * e) % 390 ||
  sub390 o2 o1 == e || (2 * o1 + 390 - o2) % 390 == 0 || (2 * o2 + 390 - o1) % 390 == 0 ||
  (2 * o1 + 390 - o2) % 390 == e || (2 * o2 + 390 - o1) % 390 == e

private def checkPair2 (st : Bad5) (k1 k2 : Nat) : Bool :=
  !st.b0.get ((k2 + 65 - k1) % 65) && !st.b2.get ((k1 + k2 + 1) % 65)

private def checkTriple3 (st : Bad5) (k1 k2 k3 : Nat) : Bool :=
  !st.b1.get ((k1 + k2 + 65 - k3) % 65) &&
  !st.b1.get ((k1 + k3 + 65 - k2) % 65) &&
  !st.b1.get ((k2 + k3 + 65 - k1) % 65) &&
  !st.b3.get ((k1 + k2 + k3 + 1) % 65)

private def checkQuad4 (st : Bad5) (k1 k2 k3 k4 : Nat) : Bool :=
  !st.b0.get ((k1 + k2 + 130 - k3 - k4) % 65) &&
  !st.b0.get ((k1 + k3 + 130 - k2 - k4) % 65) &&
  !st.b0.get ((k1 + k4 + 130 - k2 - k3) % 65) &&
  !st.b2.get ((k1 + k2 + k3 + 66 - k4) % 65) &&
  !st.b2.get ((k1 + k2 + k4 + 66 - k3) % 65) &&
  !st.b2.get ((k1 + k3 + k4 + 66 - k2) % 65) &&
  !st.b2.get ((k2 + k3 + k4 + 66 - k1) % 65) &&
  !st.b4.get ((k1 + k2 + k3 + k4 + 2) % 65)

/- 4-element completion checker (for Branch A: |A0| >= 6) -/

private def checkPairs34 (st : Bad5) (k1 k2 : Nat) : List Nat → Bool
  | [] => true
  | k3 :: ks =>
    ks.all (fun k4 =>
      !(checkPair2 st k3 k4 && checkTriple3 st k1 k3 k4 && checkTriple3 st k2 k3 k4 &&
        checkQuad4 st k1 k2 k3 k4)) &&
    checkPairs34 st k1 k2 ks

private def checkLoop2A (st : Bad5) (k1 : Nat) : List Nat → Bool
  | [] => true
  | k2 :: ks1 =>
    let ks2 := ks1.filter (fun k3 => checkPair2 st k2 k3 && checkTriple3 st k1 k2 k3)
    checkPairs34 st k1 k2 ks2 && checkLoop2A st k1 ks1

private def checkLoop1A (st : Bad5) : List Nat → Bool
  | [] => true
  | k1 :: ks =>
    let ks1 := ks.filter (fun k2 => checkPair2 st k1 k2)
    checkLoop2A st k1 ks1 && checkLoop1A st ks

private def checkBranchA_pair (k1 k2 : Nat) : Bool :=
  let o1 := 6 * k1 + 3
  let o2 := 6 * k2 + 3
  if coll4 6 o1 o2 then true
  else
    let st := buildBad5 6 o1 o2
    let cs := (List.range 65).filter (fun k => k2 < k && !st.b1.get k)
    checkLoop1A st cs

private def checkBranchA_k1 (k1 : Nat) : Bool :=
  ((List.range 65).filter (fun k2 => k1 < k2)).all (fun k2 => checkBranchA_pair k1 k2)

/- 5-element completion checker (for Branch B: |O ∩ pn3| = 2, |A0| = 5) -/

private def checkPairs45 (st : Bad5) (k1 k2 k3 : Nat) : List Nat → Bool
  | [] => true
  | k4 :: ks =>
    ks.all (fun k5 =>
      !(checkPair2 st k4 k5 &&
        checkTriple3 st k1 k4 k5 && checkTriple3 st k2 k4 k5 && checkTriple3 st k3 k4 k5 &&
        checkQuad4 st k1 k2 k4 k5 && checkQuad4 st k1 k3 k4 k5 && checkQuad4 st k2 k3 k4 k5)) &&
    checkPairs45 st k1 k2 k3 ks

private def checkLoop3B (st : Bad5) (k1 k2 : Nat) : List Nat → Bool
  | [] => true
  | k3 :: ks2 =>
    let ks3 := ks2.filter (fun k4 =>
      checkPair2 st k3 k4 && checkTriple3 st k1 k3 k4 && checkTriple3 st k2 k3 k4 &&
      checkQuad4 st k1 k2 k3 k4)
    checkPairs45 st k1 k2 k3 ks3 && checkLoop3B st k1 k2 ks2

private def checkLoop2B (st : Bad5) (k1 : Nat) : List Nat → Bool
  | [] => true
  | k2 :: ks1 =>
    let ks2 := ks1.filter (fun k3 => checkPair2 st k2 k3 && checkTriple3 st k1 k2 k3)
    checkLoop3B st k1 k2 ks2 && checkLoop2B st k1 ks1

private def checkLoop1B (st : Bad5) : List Nat → Bool
  | [] => true
  | k1 :: ks =>
    let ks1 := ks.filter (fun k2 => checkPair2 st k1 k2)
    checkLoop2B st k1 ks1 && checkLoop1B st ks

private def checkBranchB_pair (o1 o2 : Nat) : Bool :=
  let st := buildBad5 6 o1 o2
  let cs := (List.range 65).filter (fun k => !st.b1.get k)
  checkLoop1B st cs

/- Decidable kernel checks (10 tiny chunks total) -/

private theorem branchA_0_ok : ([0, 1, 2, 3, 4, 5]).all checkBranchA_k1 = true := by decide +kernel
private theorem branchA_1_ok : ([6, 7, 8, 9, 10, 11]).all checkBranchA_k1 = true := by decide +kernel
private theorem branchA_2_ok : ([12, 13, 14, 15, 16, 17]).all checkBranchA_k1 = true := by decide +kernel
private theorem branchA_3_ok : ([18, 19, 20, 21, 22, 23]).all checkBranchA_k1 = true := by decide +kernel
private theorem branchA_4_ok : ([24, 25, 26, 27, 28, 29]).all checkBranchA_k1 = true := by decide +kernel
private theorem branchA_5_ok : ([30, 31, 32]).all checkBranchA_k1 = true := by decide +kernel

private theorem branchB_91_175_ok : checkBranchB_pair 91 175 = true := by decide +kernel
private theorem branchB_91_221_ok : checkBranchB_pair 91 221 = true := by decide +kernel
private theorem branchB_175_305_ok : checkBranchB_pair 175 305 = true := by decide +kernel
private theorem branchB_221_305_ok : checkBranchB_pair 221 305 = true := by decide +kernel

private lemma range65_pw : (List.range 65).Pairwise (· < ·) := by decide +kernel

private lemma branchA_all_ok (k1 : Nat) (hk1 : k1 ≤ 32) : checkBranchA_k1 k1 = true := by
  have hmem : k1 ∈ [0, 1, 2, 3, 4, 5] ++ [6, 7, 8, 9, 10, 11] ++ [12, 13, 14, 15, 16, 17] ++
      [18, 19, 20, 21, 22, 23] ++ [24, 25, 26, 27, 28, 29] ++ [30, 31, 32] := by
    interval_cases k1 <;> decide
  simp only [List.mem_append] at hmem
  rcases hmem with ((((h | h) | h) | h) | h) | h
  · exact List.all_eq_true.mp branchA_0_ok k1 h
  · exact List.all_eq_true.mp branchA_1_ok k1 h
  · exact List.all_eq_true.mp branchA_2_ok k1 h
  · exact List.all_eq_true.mp branchA_3_ok k1 h
  · exact List.all_eq_true.mp branchA_4_ok k1 h
  · exact List.all_eq_true.mp branchA_5_ok k1 h

/- Soundness proofs -/

private lemma sub390_cast (a b : Nat) (ha : a < 390) (hb : b < 390) :
    (sub390 a b : V390) = (a : V390) - (b : V390) := by
  dsimp only [sub390]
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
    show ((390 : Nat) : V390) = 0 by decide, add_zero]

private def IsTernSum (anc : Nat) : List Nat → V390 → Prop
  | [], s => s = 0
  | y :: ys, s =>
    IsTernSum anc ys s ∨
    IsTernSum anc ys (s - ((y : V390) - (anc : V390))) ∨
    IsTernSum anc ys (s + ((y : V390) - (anc : V390)))

private lemma isTernSum_to_finsets {anc : Nat} :
    ∀ {R : List Nat} {s : V390}, R.Nodup → (∀ z ∈ R, z < 390) →
      IsTernSum anc R s →
      ∃ Ap Am : Finset V390,
        (∀ x ∈ Ap, ∃ z ∈ R, x = (z : V390)) ∧
        (∀ x ∈ Am, ∃ z ∈ R, x = (z : V390)) ∧
        Disjoint Ap Am ∧
        (∑ x ∈ Ap, (x - (anc : V390))) - (∑ x ∈ Am, (x - (anc : V390))) = s := by
  intro R; induction R with
  | nil =>
    intro s _ _ hs; subst hs
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp⟩
  | cons y ys ih =>
    intro s hnd hlt hs
    rcases List.nodup_cons.mp hnd with ⟨hynot, hysnd⟩
    have hylt : y < 390 := hlt y (List.mem_cons_self ..)
    have hyslt : ∀ z ∈ ys, z < 390 := fun z hz => hlt z (List.mem_cons_of_mem _ hz)
    have hy_not_in : ∀ (U : Finset V390), (∀ x ∈ U, ∃ z ∈ ys, x = (z : V390)) → (y : V390) ∉ U := by
      intro U hU hmem; rcases hU _ hmem with ⟨z, hzys, heq⟩
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hylt, ZMod.val_natCast_of_lt (hyslt z hzys)] at hv
      exact hynot (hv ▸ hzys)
    rcases hs with h0 | h1 | h2
    · obtain ⟨Ap, Am, hAp, hAm, hdisj, hsum⟩ := ih hysnd hyslt h0
      exact ⟨Ap, Am, fun x hx => let ⟨z, hz, he⟩ := hAp x hx; ⟨z, List.mem_cons_of_mem _ hz, he⟩,
        fun x hx => let ⟨z, hz, he⟩ := hAm x hx; ⟨z, List.mem_cons_of_mem _ hz, he⟩, hdisj, hsum⟩
    · obtain ⟨Ap, Am, hAp, hAm, hdisj, hsum⟩ := ih hysnd hyslt h1
      have hnotP := hy_not_in Ap hAp; have hnotM := hy_not_in Am hAm
      refine ⟨insert (y : V390) Ap, Am, ?_, ?_, Finset.disjoint_insert_left.mpr ⟨hnotM, hdisj⟩, ?_⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨y, List.mem_cons_self .., rfl⟩
        · let ⟨z, hz, he⟩ := hAp x hx'; exact ⟨z, List.mem_cons_of_mem _ hz, he⟩
      · intro x hx; let ⟨z, hz, he⟩ := hAm x hx; exact ⟨z, List.mem_cons_of_mem _ hz, he⟩
      · rw [Finset.sum_insert hnotP]; linear_combination hsum
    · obtain ⟨Ap, Am, hAp, hAm, hdisj, hsum⟩ := ih hysnd hyslt h2
      have hnotP := hy_not_in Ap hAp; have hnotM := hy_not_in Am hAm
      refine ⟨Ap, insert (y : V390) Am, ?_, ?_, Finset.disjoint_insert_right.mpr ⟨hnotP, hdisj⟩, ?_⟩
      · intro x hx; let ⟨z, hz, he⟩ := hAp x hx; exact ⟨z, List.mem_cons_of_mem _ hz, he⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨y, List.mem_cons_self .., rfl⟩
        · let ⟨z, hz, he⟩ := hAm x hx'; exact ⟨z, List.mem_cons_of_mem _ hz, he⟩
      · rw [Finset.sum_insert hnotM]; linear_combination hsum

private lemma coll_of_isTernSum {B : Finset V390}
    (hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {Slist : List Nat} (hSlt : ∀ z ∈ Slist, z < 390) (_hSnd : Slist.Nodup)
    (hSB : ∀ z ∈ Slist, (z : V390) ∈ B)
    {anc : Nat} {R : List Nat} (hancS : anc ∈ Slist)
    (hRsub : ∀ z ∈ R, z ∈ Slist ∧ z ≠ anc) (hRnd : R.Nodup)
    {Xp Xm : Finset V390} (hXpB : Xp ⊆ B) (hXmB : Xm ⊆ B)
    (hdisjPM : Disjoint Xp Xm)
    (hdisjPS : ∀ x ∈ Xp, ∀ z ∈ Slist, x ≠ (z : V390))
    (hdisjMS : ∀ x ∈ Xm, ∀ z ∈ Slist, x ≠ (z : V390))
    (hXpNE : Xp.Nonempty)
    {w : Nat} (hw : Xp.card = Xm.card + w)
    {s : V390} (ht : IsTernSum anc R s)
    (heq : s + (w : V390) * (anc : V390) = (∑ x ∈ Xp, x) - (∑ x ∈ Xm, x)) :
    False := by
  classical
  have hanc_lt : anc < 390 := hSlt anc hancS
  have hRlt : ∀ z ∈ R, z < 390 := fun z hz => hSlt z (hRsub z hz).1
  obtain ⟨Ap, Am, hApR, hAmR, hdisjAM, hsumA⟩ := isTernSum_to_finsets hRnd hRlt ht
  have hAp_er : Ap ⊆ B.erase (anc : V390) := fun x hx => by
    obtain ⟨z, hzR, rfl⟩ := hApR x hx
    refine Finset.mem_erase.mpr ⟨fun h => (hRsub z hzR).2 ?_, hSB z (hRsub z hzR).1⟩
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (hRlt z hzR), ZMod.val_natCast_of_lt hanc_lt] at hv
  have hAm_er : Am ⊆ B.erase (anc : V390) := fun x hx => by
    obtain ⟨z, hzR, rfl⟩ := hAmR x hx
    refine Finset.mem_erase.mpr ⟨fun h => (hRsub z hzR).2 ?_, hSB z (hRsub z hzR).1⟩
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (hRlt z hzR), ZMod.val_natCast_of_lt hanc_lt] at hv
  have hXp_er : Xp ⊆ B.erase (anc : V390) := fun x hx =>
    Finset.mem_erase.mpr ⟨hdisjPS x hx anc hancS, hXpB hx⟩
  have hXm_er : Xm ⊆ B.erase (anc : V390) := fun x hx =>
    Finset.mem_erase.mpr ⟨hdisjMS x hx anc hancS, hXmB hx⟩
  have hdisj_PA : Disjoint Xp Ap := Finset.disjoint_left.mpr fun x hxP hxA => by
    obtain ⟨z, hzR, rfl⟩ := hApR x hxA; exact hdisjPS _ hxP z (hRsub z hzR).1 rfl
  have hdisj_PM2 : Disjoint Xp Am := Finset.disjoint_left.mpr fun x hxP hxA => by
    obtain ⟨z, hzR, rfl⟩ := hAmR x hxA; exact hdisjPS _ hxP z (hRsub z hzR).1 rfl
  have hdisj_MA : Disjoint Xm Ap := Finset.disjoint_left.mpr fun x hxM hxA => by
    obtain ⟨z, hzR, rfl⟩ := hApR x hxA; exact hdisjMS _ hxM z (hRsub z hzR).1 rfl
  let S := Xp ∪ Am
  let T := Xm ∪ Ap
  have hSsub : S ⊆ B.erase (anc : V390) := Finset.union_subset hXp_er hAm_er
  have hTsub : T ⊆ B.erase (anc : V390) := Finset.union_subset hXm_er hAp_er
  have hne : S ≠ T := by
    intro hST
    obtain ⟨x0, hx0⟩ := hXpNE
    have hx0T : x0 ∈ T := hST ▸ Finset.mem_union_left Am hx0
    rcases Finset.mem_union.mp hx0T with hM | hA
    · exact Finset.disjoint_left.mp hdisjPM hx0 hM
    · exact Finset.disjoint_left.mp hdisj_PA hx0 hA
  have hsumS : (∑ x ∈ S, (x - (anc : V390))) =
      ((∑ x ∈ Xp, x) - (Xp.card : V390) * (anc : V390)) + ∑ x ∈ Am, (x - (anc : V390)) := by
    rw [Finset.sum_union hdisj_PM2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsumT : (∑ x ∈ T, (x - (anc : V390))) =
      ((∑ x ∈ Xm, x) - (Xm.card : V390) * (anc : V390)) + ∑ x ∈ Ap, (x - (anc : V390)) := by
    rw [Finset.sum_union hdisj_MA, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hwcast : (Xp.card : V390) = (Xm.card : V390) + (w : V390) := by rw [hw, Nat.cast_add]
  have hsumEq : (∑ x ∈ S, (x - (anc : V390))) = ∑ x ∈ T, (x - (anc : V390)) := by
    rw [hsumS, hsumT, hwcast]
    linear_combination -hsumA - heq
  exact hnc (anc : V390) (hSB anc hancS) S hSsub T hTsub hne hsumEq

private def HasTern4 (e o1 o2 : Nat) (w : Nat) (v : V390) : Prop :=
  IsTernSum 0 [e, o1, o2] (v - (w : V390) * (0 : V390)) ∨
  IsTernSum e [0, o1, o2] (v - (w : V390) * (e : V390)) ∨
  IsTernSum o1 [0, e, o2] (v - (w : V390) * (o1 : V390)) ∨
  IsTernSum o2 [0, e, o1] (v - (w : V390) * (o2 : V390))

private def Bad5Inv (e o1 o2 : Nat) (st : Bad5) : Prop :=
  (∀ k < 65, st.b0.get k = true → HasTern4 e o1 o2 0 ((6 * k : Nat) : V390)) ∧
  (∀ k < 65, st.b1.get k = true → HasTern4 e o1 o2 1 ((6 * k + 3 : Nat) : V390)) ∧
  (∀ k < 65, st.b2.get k = true → HasTern4 e o1 o2 2 ((6 * k : Nat) : V390)) ∧
  (∀ k < 65, st.b3.get k = true → HasTern4 e o1 o2 3 ((6 * k + 3 : Nat) : V390)) ∧
  (∀ k < 65, st.b4.get k = true → HasTern4 e o1 o2 4 ((6 * k : Nat) : V390))

private lemma addTern5_get {anc : Nat} (hanc : anc < 390) :
    ∀ (R : List Nat), (∀ z ∈ R, z < 390) →
      ∀ (acc : Nat) (st : Bad5), acc < 390 →
        let st' := addTern5 anc R acc st
        (∀ k < 65, st'.b0.get k = true → st.b0.get k = true ∨ ∃ s, IsTernSum anc R s ∧ (acc : V390) + s = ((6 * k : Nat) : V390) - 0 * (anc : V390)) ∧
        (∀ k < 65, st'.b1.get k = true → st.b1.get k = true ∨ ∃ s, IsTernSum anc R s ∧ (acc : V390) + s = ((6 * k + 3 : Nat) : V390) - 1 * (anc : V390)) ∧
        (∀ k < 65, st'.b2.get k = true → st.b2.get k = true ∨ ∃ s, IsTernSum anc R s ∧ (acc : V390) + s = ((6 * k : Nat) : V390) - 2 * (anc : V390)) ∧
        (∀ k < 65, st'.b3.get k = true → st.b3.get k = true ∨ ∃ s, IsTernSum anc R s ∧ (acc : V390) + s = ((6 * k + 3 : Nat) : V390) - 3 * (anc : V390)) ∧
        (∀ k < 65, st'.b4.get k = true → st.b4.get k = true ∨ ∃ s, IsTernSum anc R s ∧ (acc : V390) + s = ((6 * k : Nat) : V390) - 4 * (anc : V390)) := by
  intro R; induction R with
  | nil =>
    intro _ acc st hacc; dsimp only [addTern5]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk hget; split_ifs at hget with hm
      · rw [beq_iff_eq] at hm; rw [Table80.get_set_iff _ _ _ (by omega) (by omega)] at hget
        rcases hget with hkeq | hold
        · right; refine ⟨0, rfl, ?_⟩; have : acc = 6 * k := by omega
          rw [this]; ring
        · exact Or.inl hold
      · exact Or.inl hget
    · intro k hk hget; split_ifs at hget with hm
      · rw [beq_iff_eq] at hm; rw [Table80.get_set_iff _ _ _ (by omega) (by omega)] at hget
        rcases hget with hkeq | hold
        · right; refine ⟨0, rfl, ?_⟩
          have hs : (acc + anc) % 390 = 6 * k + 3 := by omega
          have hc : (((acc + anc) % 390 : Nat) : V390) = ((6 * k + 3 : Nat) : V390) := by rw [hs]
          rw [ZMod.natCast_mod, Nat.cast_add] at hc; linear_combination hc
        · exact Or.inl hold
      · exact Or.inl hget
    · intro k hk hget; split_ifs at hget with hm
      · rw [beq_iff_eq] at hm; rw [Table80.get_set_iff _ _ _ (by omega) (by omega)] at hget
        rcases hget with hkeq | hold
        · right; refine ⟨0, rfl, ?_⟩
          have hs : (acc + 2 * anc) % 390 = 6 * k := by omega
          have hc : (((acc + 2 * anc) % 390 : Nat) : V390) = ((6 * k : Nat) : V390) := by rw [hs]
          rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc; linear_combination hc
        · exact Or.inl hold
      · exact Or.inl hget
    · intro k hk hget; split_ifs at hget with hm
      · rw [beq_iff_eq] at hm; rw [Table80.get_set_iff _ _ _ (by omega) (by omega)] at hget
        rcases hget with hkeq | hold
        · right; refine ⟨0, rfl, ?_⟩
          have hs : (acc + 3 * anc) % 390 = 6 * k + 3 := by omega
          have hc : (((acc + 3 * anc) % 390 : Nat) : V390) = ((6 * k + 3 : Nat) : V390) := by rw [hs]
          rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc; linear_combination hc
        · exact Or.inl hold
      · exact Or.inl hget
    · intro k hk hget; split_ifs at hget with hm
      · rw [beq_iff_eq] at hm; rw [Table80.get_set_iff _ _ _ (by omega) (by omega)] at hget
        rcases hget with hkeq | hold
        · right; refine ⟨0, rfl, ?_⟩
          have hs : (acc + 4 * anc) % 390 = 6 * k := by omega
          have hc : (((acc + 4 * anc) % 390 : Nat) : V390) = ((6 * k : Nat) : V390) := by rw [hs]
          rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc; linear_combination hc
        · exact Or.inl hold
      · exact Or.inl hget
  | cons y ys ih =>
    intro hlt acc st hacc
    have hylt : y < 390 := hlt y (List.mem_cons_self ..)
    have hyslt : ∀ z ∈ ys, z < 390 := fun z hz => hlt z (List.mem_cons_of_mem _ hz)
    let d := sub390 y anc
    have hdlt : d < 390 := Nat.mod_lt _ (by decide)
    have hdcast : (d : V390) = (y : V390) - (anc : V390) := sub390_cast y anc hylt hanc
    have h1 := ih hyslt acc st hacc
    have h2 := ih hyslt ((acc + d) % 390) (addTern5 anc ys acc st) (Nat.mod_lt _ (by decide))
    have h3 := ih hyslt ((acc + 390 - d) % 390) (addTern5 anc ys ((acc + d) % 390) (addTern5 anc ys acc st)) (Nat.mod_lt _ (by decide))
    have hplus : (((acc + d) % 390 : Nat) : V390) = (acc : V390) + ((y : V390) - (anc : V390)) := by
      rw [ZMod.natCast_mod, Nat.cast_add, hdcast]
    have hminus : (((acc + 390 - d) % 390 : Nat) : V390) = (acc : V390) - ((y : V390) - (anc : V390)) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
        show ((390 : Nat) : V390) = 0 by decide, add_zero, hdcast]
    have lift : ∀ {P : V390} {t0 t1 t2 t3 : Table80} {k : Nat},
        (t3.get k = true → t2.get k = true ∨ ∃ s, IsTernSum anc ys s ∧ (((acc + 390 - d) % 390 : Nat) : V390) + s = P) →
        (t2.get k = true → t1.get k = true ∨ ∃ s, IsTernSum anc ys s ∧ (((acc + d) % 390 : Nat) : V390) + s = P) →
        (t1.get k = true → t0.get k = true ∨ ∃ s, IsTernSum anc ys s ∧ (acc : V390) + s = P) →
        t3.get k = true →
        t0.get k = true ∨ ∃ s, IsTernSum anc (y :: ys) s ∧ (acc : V390) + s = P := by
      intro P t0 t1 t2 t3 k g3 g2 g1 hk
      rcases g3 hk with h2' | ⟨s, hs, he⟩
      · rcases g2 h2' with h1' | ⟨s, hs, he⟩
        · rcases g1 h1' with h0' | ⟨s, hs, he⟩
          · exact Or.inl h0'
          · exact Or.inr ⟨s, Or.inl hs, he⟩
        · refine Or.inr ⟨s + ((y : V390) - (anc : V390)), Or.inr (Or.inl ?_), ?_⟩
          · simpa using hs
          · rw [hplus] at he; linear_combination he
      · refine Or.inr ⟨s - ((y : V390) - (anc : V390)), Or.inr (Or.inr ?_), ?_⟩
        · simpa using hs
        · rw [hminus] at he; linear_combination he
    dsimp only [addTern5]
    exact ⟨fun k hk => lift (h3.1 k hk) (h2.1 k hk) (h1.1 k hk),
           fun k hk => lift (h3.2.1 k hk) (h2.2.1 k hk) (h1.2.1 k hk),
           fun k hk => lift (h3.2.2.1 k hk) (h2.2.2.1 k hk) (h1.2.2.1 k hk),
           fun k hk => lift (h3.2.2.2.1 k hk) (h2.2.2.2.1 k hk) (h1.2.2.2.1 k hk),
           fun k hk => lift (h3.2.2.2.2 k hk) (h2.2.2.2.2 k hk) (h1.2.2.2.2 k hk)⟩

private lemma buildBad5_sound {e o1 o2 : Nat}
    (he : e < 390) (ho1 : o1 < 390) (ho2 : o2 < 390) :
    Bad5Inv e o1 o2 (buildBad5 e o1 o2) := by
  have step : ∀ {anc : Nat} {R : List Nat} {st : Bad5},
      anc < 390 → (∀ z ∈ R, z < 390) →
      (∀ (w : Nat) (v : V390), IsTernSum anc R (v - (w : V390) * (anc : V390)) → HasTern4 e o1 o2 w v) →
      Bad5Inv e o1 o2 st → Bad5Inv e o1 o2 (addTern5 anc R 0 st) := by
    intro anc R st hanc hR hlift hinv
    have hg := addTern5_get hanc R hR 0 st (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk hg0; rcases hg.1 k hk hg0 with h0 | ⟨s, hs, he⟩
      · exact hinv.1 k hk h0
      · apply hlift 0; simp only [Nat.cast_zero, zero_add] at he ⊢; rwa [← he]
    · intro k hk hg1; rcases hg.2.1 k hk hg1 with h0 | ⟨s, hs, he⟩
      · exact hinv.2.1 k hk h0
      · apply hlift 1; simp only [Nat.cast_zero, zero_add, Nat.cast_one] at he ⊢; rwa [← he]
    · intro k hk hg2; rcases hg.2.2.1 k hk hg2 with h0 | ⟨s, hs, he⟩
      · exact hinv.2.2.1 k hk h0
      · apply hlift 2; simp only [Nat.cast_zero, zero_add, Nat.cast_ofNat] at he ⊢; rwa [← he]
    · intro k hk hg3; rcases hg.2.2.2.1 k hk hg3 with h0 | ⟨s, hs, he⟩
      · exact hinv.2.2.2.1 k hk h0
      · apply hlift 3; simp only [Nat.cast_zero, zero_add, Nat.cast_ofNat] at he ⊢; rwa [← he]
    · intro k hk hg4; rcases hg.2.2.2.2 k hk hg4 with h0 | ⟨s, hs, he⟩
      · exact hinv.2.2.2.2 k hk h0
      · apply hlift 4; simp only [Nat.cast_zero, zero_add, Nat.cast_ofNat] at he ⊢; rwa [← he]
  have h0 : Bad5Inv e o1 o2 ⟨Table80.empty, Table80.empty, Table80.empty, Table80.empty, Table80.empty⟩ :=
    ⟨fun k _ hg => by rw [Table80.get_empty] at hg; exact Bool.noConfusion hg,
     fun k _ hg => by rw [Table80.get_empty] at hg; exact Bool.noConfusion hg,
     fun k _ hg => by rw [Table80.get_empty] at hg; exact Bool.noConfusion hg,
     fun k _ hg => by rw [Table80.get_empty] at hg; exact Bool.noConfusion hg,
     fun k _ hg => by rw [Table80.get_empty] at hg; exact Bool.noConfusion hg⟩
  unfold buildBad5
  apply step ho2 (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> omega) (fun _ _ h => Or.inr (Or.inr (Or.inr h)))
  apply step ho1 (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> omega) (fun _ _ h => Or.inr (Or.inr (Or.inl h)))
  apply step he (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> omega) (fun _ _ h => Or.inr (Or.inl h))
  apply step (by decide) (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> omega) (fun _ _ h => Or.inl h)
  exact h0

private lemma coll_of_hasTern4 {B : Finset V390}
    (hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {e o1 o2 : Nat}
    (hSlt : ∀ z ∈ ([0, e, o1, o2] : List Nat), z < 390)
    (hSnd : ([0, e, o1, o2] : List Nat).Nodup)
    (hSB : ∀ z ∈ ([0, e, o1, o2] : List Nat), (z : V390) ∈ B)
    {Xp Xm : Finset V390} (hXpB : Xp ⊆ B) (hXmB : Xm ⊆ B)
    (hdisjPM : Disjoint Xp Xm)
    (hdisjPS : ∀ x ∈ Xp, ∀ z ∈ ([0, e, o1, o2] : List Nat), x ≠ (z : V390))
    (hdisjMS : ∀ x ∈ Xm, ∀ z ∈ ([0, e, o1, o2] : List Nat), x ≠ (z : V390))
    (hXpNE : Xp.Nonempty)
    {w : Nat} (hw : Xp.card = Xm.card + w)
    (ht : HasTern4 e o1 o2 w ((∑ x ∈ Xp, x) - (∑ x ∈ Xm, x))) :
    False := by
  have hne : e ≠ 0 ∧ o1 ≠ 0 ∧ o2 ≠ 0 ∧ e ≠ o1 ∧ e ≠ o2 ∧ o1 ≠ o2 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hSnd; tauto
  rcases ht with h0 | h1 | h2 | h3
  · exact coll_of_isTernSum hnc hSlt hSnd hSB (by simp)
      (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega)
      (by simp; omega) hXpB hXmB hdisjPM hdisjPS hdisjMS hXpNE hw h0 (by ring)
  · exact coll_of_isTernSum hnc hSlt hSnd hSB (by simp)
      (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega)
      (by simp; omega) hXpB hXmB hdisjPM hdisjPS hdisjMS hXpNE hw h1 (by ring)
  · exact coll_of_isTernSum hnc hSlt hSnd hSB (by simp)
      (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega)
      (by simp; omega) hXpB hXmB hdisjPM hdisjPS hdisjMS hXpNE hw h2 (by ring)
  · exact coll_of_isTernSum hnc hSlt hSnd hSB (by simp)
      (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega)
      (by simp; omega) hXpB hXmB hdisjPM hdisjPS hdisjMS hXpNE hw h3 (by ring)

private lemma mul6_mod65 (n : Nat) : (((6 * (n % 65) : Nat) : V390)) = ((6 * n : Nat) : V390) := by
  have h1 : 6 * (n % 65) = (6 * n) % 390 := by omega
  rw [h1, ZMod.natCast_mod]

private lemma coll4_false {B : Finset V390}
    (hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {e o1 o2 : Nat} (he0 : 0 < e) (helt : e < 390) (ho1lt : o1 < 390) (ho2lt : o2 < 390)
    (he_ev : e % 2 = 0) (ho1_od : o1 % 2 = 1) (ho2_od : o2 % 2 = 1) (ho12 : o1 < o2)
    (h0B : (0 : V390) ∈ B) (heB : (e : V390) ∈ B) (ho1B : (o1 : V390) ∈ B) (ho2B : (o2 : V390) ∈ B) :
    coll4 e o1 o2 = false := by
  have hne : ∀ a b : Nat, a < 390 → b < 390 → a ≠ b → (a : V390) ≠ (b : V390) := fun a b ha hb hab heq => by
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv; exact hab hv
  have h0e : (0 : V390) ≠ (e : V390) := by simpa using hne 0 e (by decide) helt (by omega)
  have h0o1 : (0 : V390) ≠ (o1 : V390) := by simpa using hne 0 o1 (by decide) ho1lt (by omega)
  have h0o2 : (0 : V390) ≠ (o2 : V390) := by simpa using hne 0 o2 (by decide) ho2lt (by omega)
  have heo1 : (e : V390) ≠ (o1 : V390) := hne e o1 helt ho1lt (by omega)
  have heo2 : (e : V390) ≠ (o2 : V390) := hne e o2 helt ho2lt (by omega)
  have ho1o2 : (o1 : V390) ≠ (o2 : V390) := hne o1 o2 ho1lt ho2lt (by omega)
  have pair2_empty : ∀ {a x y : V390}, a ∈ B → x ∈ B → y ∈ B → x ≠ a → y ≠ a → x ≠ y →
      (x - a) + (y - a) ≠ 0 := by
    intro a x y haB hxB hyB hxa hya hxy hsum
    have hS : ({x, y} : Finset V390) ⊆ B.erase a := by
      intro z hz; simp at hz; rcases hz with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨hxa, hxB⟩
      · exact Finset.mem_erase.mpr ⟨hya, hyB⟩
    exact hnc a haB {x, y} hS ∅ (Finset.empty_subset _) (by simp)
      (by rw [Finset.sum_pair hxy, Finset.sum_empty]; exact hsum)
  have pair2_single : ∀ {a x y z : V390}, a ∈ B → x ∈ B → y ∈ B → z ∈ B →
      x ≠ a → y ≠ a → z ≠ a → x ≠ y → x ≠ z → y ≠ z →
      (x - a) + (y - a) ≠ z - a := by
    intro a x y z haB hxB hyB hzB hxa hya hza hxy hxz hyz hsum
    have hS : ({x, y} : Finset V390) ⊆ B.erase a := by
      intro w hw; simp at hw; rcases hw with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨hxa, hxB⟩
      · exact Finset.mem_erase.mpr ⟨hya, hyB⟩
    have hT : ({z} : Finset V390) ⊆ B.erase a := by
      intro w hw; simp at hw; subst hw; exact Finset.mem_erase.mpr ⟨hza, hzB⟩
    have hneST : ({x, y} : Finset V390) ≠ {z} := by
      intro heq; have : x ∈ ({z} : Finset V390) := heq ▸ by simp
      simp at this; exact hxz this
    exact hnc a haB {x, y} hS {z} hT hneST (by rw [Finset.sum_pair hxy, Finset.sum_singleton]; exact hsum)
  unfold coll4
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro h
    have hc : (((2 * o1) % 390 : Nat) : V390) = (e : V390) := by rw [h]
    rw [ZMod.natCast_mod] at hc; push_cast at hc
    exact pair2_empty ho1B h0B heB h0o1 heo1 h0e (by linear_combination -hc)
  · intro h
    have hc : (((2 * o2) % 390 : Nat) : V390) = (e : V390) := by rw [h]
    rw [ZMod.natCast_mod] at hc; push_cast at hc
    exact pair2_empty ho2B h0B heB h0o2 heo2 h0e (by linear_combination -hc)
  · intro h
    have hc : (((o1 + o2) % 390 : Nat) : V390) = 0 := by rw [h]; rfl
    rw [ZMod.natCast_mod] at hc; push_cast at hc
    exact pair2_empty h0B ho1B ho2B h0o1.symm h0o2.symm ho1o2 (by linear_combination hc)
  · intro h
    have hc : (((o1 + o2) % 390 : Nat) : V390) = (e : V390) := by rw [h]
    rw [ZMod.natCast_mod] at hc; push_cast at hc
    exact pair2_single h0B ho1B ho2B heB h0o1.symm h0o2.symm h0e.symm ho1o2 heo1.symm heo2.symm (by linear_combination hc)
  · intro h
    have hc : (((o1 + o2) % 390 : Nat) : V390) = (((2 * e) % 390 : Nat) : V390) := by rw [h]
    rw [ZMod.natCast_mod, ZMod.natCast_mod] at hc; push_cast at hc
    exact pair2_empty heB ho1B ho2B heo1.symm heo2.symm ho1o2 (by linear_combination hc)
  · intro h
    have hc : (sub390 o2 o1 : V390) = (e : V390) := by rw [h]
    rw [sub390_cast o2 o1 ho2lt ho1lt] at hc
    exact pair2_single h0B heB ho1B ho2B h0e.symm h0o1.symm h0o2.symm heo1 heo2 ho1o2 (by linear_combination -hc)
  · intro h
    have hc : (((2 * o1 + 390 - o2) % 390 : Nat) : V390) = 0 := by rw [h]; rfl
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
      show ((390 : Nat) : V390) = 0 by decide, add_zero] at hc; push_cast at hc
    exact pair2_empty ho1B h0B ho2B h0o1 ho1o2.symm h0o2 (by linear_combination -hc)
  · intro h
    have hc : (((2 * o2 + 390 - o1) % 390 : Nat) : V390) = 0 := by rw [h]; rfl
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
      show ((390 : Nat) : V390) = 0 by decide, add_zero] at hc; push_cast at hc
    exact pair2_empty ho2B h0B ho1B h0o2 ho1o2 h0o1 (by linear_combination -hc)
  · intro h
    have hc : (((2 * o1 + 390 - o2) % 390 : Nat) : V390) = (e : V390) := by rw [h]
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
      show ((390 : Nat) : V390) = 0 by decide, add_zero] at hc; push_cast at hc
    exact pair2_empty ho1B heB ho2B heo1 ho1o2.symm heo2 (by linear_combination -hc)
  · intro h
    have hc : (((2 * o2 + 390 - o1) % 390 : Nat) : V390) = (e : V390) := by rw [h]
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
      show ((390 : Nat) : V390) = 0 by decide, add_zero] at hc; push_cast at hc
    exact pair2_empty ho2B heB ho1B heo2 ho1o2 heo1 (by linear_combination -hc)

private lemma bad5_ok_helpers {B : Finset V390}
    (hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {e o1 o2 : Nat}
    (hSlt : ∀ z ∈ ([0, e, o1, o2] : List Nat), z < 390)
    (hSnd : ([0, e, o1, o2] : List Nat).Nodup)
    (hSB : ∀ z ∈ ([0, e, o1, o2] : List Nat), (z : V390) ∈ B)
    (Ks : Finset Nat)
    (hKlt : ∀ k ∈ Ks, k < 65)
    (hKB : ∀ k ∈ Ks, ((6 * k + 3 : Nat) : V390) ∈ B)
    (hKdisj : ∀ k ∈ Ks, ∀ z ∈ ([0, e, o1, o2] : List Nat), ((6 * k + 3 : Nat) : V390) ≠ (z : V390)) :
    let st := buildBad5 e o1 o2
    (∀ k ∈ Ks, st.b1.get k = false) ∧
    (∀ a ∈ Ks, ∀ b ∈ Ks, a < b → checkPair2 st a b = true) ∧
    (∀ a ∈ Ks, ∀ b ∈ Ks, ∀ c ∈ Ks, a < b → b < c → checkTriple3 st a b c = true) ∧
    (∀ a ∈ Ks, ∀ b ∈ Ks, ∀ c ∈ Ks, ∀ d ∈ Ks, a < b → b < c → c < d → checkQuad4 st a b c d = true) := by
  let st := buildBad5 e o1 o2
  have hinv : Bad5Inv e o1 o2 st := buildBad5_sound (hSlt e (by simp)) (hSlt o1 (by simp)) (hSlt o2 (by simp))
  let x : Nat → V390 := fun k => ((6 * k + 3 : Nat) : V390)
  have hx_inj : ∀ i j, i < 65 → j < 65 → x i = x j → i = j := fun i j hi hj h => by
    have hv := congrArg ZMod.val h
    simp only [x] at hv
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
  have no_b1 : ∀ k ∈ Ks, st.b1.get k = false := by
    intro k hk; cases hg : st.b1.get k with
    | false => rfl
    | true =>
      exfalso; have ht := hinv.2.1 k (hKlt k hk) hg
      exact coll_of_hasTern4 hnc hSlt hSnd hSB (Xp := {x k}) (Xm := ∅) (w := 1)
        (Finset.singleton_subset_iff.mpr (hKB k hk)) (by simp) (by simp)
        (fun y hy z hz => by simp at hy; rw [hy]; exact hKdisj k hk z hz)
        (by simp) (by simp) (by simp) (by simpa [x] using ht)
  have no_b0_2 : ∀ i ∈ Ks, ∀ j ∈ Ks, i < j → st.b0.get ((j + 65 - i) % 65) = false := by
    intro i hi j hj hij; cases hg : st.b0.get ((j + 65 - i) % 65) with
    | false => rfl
    | true =>
      exfalso; have ht := hinv.1 _ (Nat.mod_lt _ (by decide)) hg
      have hil := hKlt i hi; have hjl := hKlt j hj
      have heq : ((6 * ((j + 65 - i) % 65) : Nat) : V390) = x j - x i := by
        rw [mul6_mod65]
        have h1 : 6 * (j + 65 - i) = (6 * j + 3) + 390 - (6 * i + 3) := by omega
        rw [h1, Nat.cast_sub (by omega), Nat.cast_add, show ((390 : Nat) : V390) = 0 by decide, add_zero]
      have hneij : x j ≠ x i := fun h => by have := hx_inj j i hjl hil h; omega
      rw [heq] at ht
      exact coll_of_hasTern4 hnc hSlt hSnd hSB (Xp := {x j}) (Xm := {x i}) (w := 0)
        (Finset.singleton_subset_iff.mpr (hKB j hj)) (Finset.singleton_subset_iff.mpr (hKB i hi))
        (Finset.disjoint_singleton.mpr hneij)
        (fun y hy z hz => by simp at hy; rw [hy]; exact hKdisj j hj z hz)
        (fun y hy z hz => by simp at hy; rw [hy]; exact hKdisj i hi z hz)
        (by simp) (by simp) (by simpa using ht)
  have no_b2_2 : ∀ i ∈ Ks, ∀ j ∈ Ks, i < j → st.b2.get ((i + j + 1) % 65) = false := by
    intro i hi j hj hij; cases hg : st.b2.get ((i + j + 1) % 65) with
    | false => rfl
    | true =>
      exfalso; have ht := hinv.2.2.1 _ (Nat.mod_lt _ (by decide)) hg
      have hil := hKlt i hi; have hjl := hKlt j hj
      have heq : ((6 * ((i + j + 1) % 65) : Nat) : V390) = x i + x j := by
        rw [mul6_mod65]; simp only [x]; push_cast; ring
      have hneij : x i ≠ x j := fun h => by have := hx_inj i j hil hjl h; omega
      rw [heq] at ht
      exact coll_of_hasTern4 hnc hSlt hSnd hSB (Xp := {x i, x j}) (Xm := ∅) (w := 2)
        (by intro y hy; simp at hy; rcases hy with rfl | rfl; exact hKB i hi; exact hKB j hj)
        (by simp) (by simp)
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl; exact hKdisj i hi z hz; exact hKdisj j hj z hz)
        (by simp) (by simp) (by simp [Finset.card_pair hneij])
        (by simpa [Finset.sum_pair hneij] using ht)
  have no_b1_3 : ∀ a ∈ Ks, ∀ b ∈ Ks, ∀ c ∈ Ks, a ≠ b → a ≠ c → b ≠ c →
      st.b1.get ((a + b + 65 - c) % 65) = false := by
    intro a ha b hb c hc hab hac hbc; cases hg : st.b1.get ((a + b + 65 - c) % 65) with
    | false => rfl
    | true =>
      exfalso; have ht := hinv.2.1 _ (Nat.mod_lt _ (by decide)) hg
      have hal := hKlt a ha; have hbl := hKlt b hb; have hcl := hKlt c hc
      have heq : ((6 * ((a + b + 65 - c) % 65) + 3 : Nat) : V390) = (x a + x b) - x c := by
        rw [Nat.cast_add, mul6_mod65]
        have h1 : 6 * (a + b + 65 - c) + 3 = (6 * a + 3) + (6 * b + 3) + 390 - (6 * c + 3) := by omega
        have h2 : ((6 * (a + b + 65 - c) : Nat) : V390) + (3 : Nat) = ((6 * (a + b + 65 - c) + 3 : Nat) : V390) := by push_cast; ring
        rw [h2, h1, Nat.cast_sub (by omega)]; simp only [x]; push_cast
        have h390 : ((390 : Nat) : V390) = 0 := by decide
        rw [Nat.cast_ofNat] at h390; rw [h390]; ring
      have hneab : x a ≠ x b := fun h => hab (hx_inj a b hal hbl h)
      have hneac : x a ≠ x c := fun h => hac (hx_inj a c hal hcl h)
      have hnebc : x b ≠ x c := fun h => hbc (hx_inj b c hbl hcl h)
      rw [heq] at ht
      exact coll_of_hasTern4 hnc hSlt hSnd hSB (Xp := {x a, x b}) (Xm := {x c}) (w := 1)
        (by intro y hy; simp at hy; rcases hy with rfl | rfl; exact hKB a ha; exact hKB b hb)
        (Finset.singleton_subset_iff.mpr (hKB c hc))
        (Finset.disjoint_left.mpr fun y hy1 hy2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
          rcases hy1 with rfl | rfl <;> [exact hneac hy2; exact hnebc hy2])
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl; exact hKdisj a ha z hz; exact hKdisj b hb z hz)
        (fun y hy z hz => by simp at hy; rw [hy]; exact hKdisj c hc z hz)
        (by simp) (by simp [Finset.card_pair hneab])
        (by simpa [Finset.sum_pair hneab] using ht)
  have no_b3_3 : ∀ a ∈ Ks, ∀ b ∈ Ks, ∀ c ∈ Ks, a < b → b < c →
      st.b3.get ((a + b + c + 1) % 65) = false := by
    intro a ha b hb c hc hab hbc; cases hg : st.b3.get ((a + b + c + 1) % 65) with
    | false => rfl
    | true =>
      exfalso; have ht := hinv.2.2.2.1 _ (Nat.mod_lt _ (by decide)) hg
      have hal := hKlt a ha; have hbl := hKlt b hb; have hcl := hKlt c hc
      have heq : ((6 * ((a + b + c + 1) % 65) + 3 : Nat) : V390) = x a + (x b + x c) := by
        rw [Nat.cast_add, mul6_mod65]; simp only [x]; push_cast; ring
      have hneab : x a ≠ x b := fun h => by have := hx_inj a b hal hbl h; omega
      have hneac : x a ≠ x c := fun h => by have := hx_inj a c hal hcl h; omega
      have hnebc : x b ≠ x c := fun h => by have := hx_inj b c hbl hcl h; omega
      have ha_not : x a ∉ ({x b, x c} : Finset V390) := by simp [hneab, hneac]
      rw [heq] at ht
      exact coll_of_hasTern4 hnc hSlt hSnd hSB (Xp := insert (x a) {x b, x c}) (Xm := ∅) (w := 3)
        (by intro y hy; simp at hy; rcases hy with rfl | rfl | rfl; exact hKB a ha; exact hKB b hb; exact hKB c hc)
        (by simp) (by simp)
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl | rfl; exact hKdisj a ha z hz; exact hKdisj b hb z hz; exact hKdisj c hc z hz)
        (by simp) (by simp) (by simp [Finset.card_insert_of_notMem ha_not, Finset.card_pair hnebc])
        (by simpa [Finset.sum_insert ha_not, Finset.sum_pair hnebc] using ht)
  have no_b0_4 : ∀ a ∈ Ks, ∀ b ∈ Ks, ∀ c ∈ Ks, ∀ d ∈ Ks,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      st.b0.get ((a + b + 130 - c - d) % 65) = false := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd; cases hg : st.b0.get ((a + b + 130 - c - d) % 65) with
    | false => rfl
    | true =>
      exfalso; have ht := hinv.1 _ (Nat.mod_lt _ (by decide)) hg
      have hal := hKlt a ha; have hbl := hKlt b hb; have hcl := hKlt c hc; have hdl := hKlt d hd
      have heq : ((6 * ((a + b + 130 - c - d) % 65) : Nat) : V390) = (x a + x b) - (x c + x d) := by
        rw [mul6_mod65]
        have h1 : 6 * (a + b + 130 - c - d) = (6 * a + 3) + (6 * b + 3) + 780 - ((6 * c + 3) + (6 * d + 3)) := by omega
        rw [h1, Nat.cast_sub (by omega)]; simp only [x]; push_cast
        have h780 : ((780 : Nat) : V390) = 0 := by decide
        rw [Nat.cast_ofNat] at h780; rw [h780]; ring
      have hneab : x a ≠ x b := fun h => hab (hx_inj a b hal hbl h)
      have hneac : x a ≠ x c := fun h => hac (hx_inj a c hal hcl h)
      have hnead : x a ≠ x d := fun h => had (hx_inj a d hal hdl h)
      have hnebc : x b ≠ x c := fun h => hbc (hx_inj b c hbl hcl h)
      have hnebd : x b ≠ x d := fun h => hbd (hx_inj b d hbl hdl h)
      have hnecd : x c ≠ x d := fun h => hcd (hx_inj c d hcl hdl h)
      rw [heq] at ht
      exact coll_of_hasTern4 hnc hSlt hSnd hSB (Xp := {x a, x b}) (Xm := {x c, x d}) (w := 0)
        (by intro y hy; simp at hy; rcases hy with rfl | rfl; exact hKB a ha; exact hKB b hb)
        (by intro y hy; simp at hy; rcases hy with rfl | rfl; exact hKB c hc; exact hKB d hd)
        (Finset.disjoint_left.mpr fun y hy1 hy2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
          rcases hy1 with h1 | h1 <;> rcases hy2 with h2 | h2 <;> rw [h1] at h2 <;>
            first | exact hneac h2 | exact hnead h2 | exact hnebc h2 | exact hnebd h2)
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl; exact hKdisj a ha z hz; exact hKdisj b hb z hz)
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl; exact hKdisj c hc z hz; exact hKdisj d hd z hz)
        (by simp) (by simp [Finset.card_pair hneab, Finset.card_pair hnecd])
        (by simpa [Finset.sum_pair hneab, Finset.sum_pair hnecd] using ht)
  have no_b2_4 : ∀ a ∈ Ks, ∀ b ∈ Ks, ∀ c ∈ Ks, ∀ d ∈ Ks,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      st.b2.get ((a + b + c + 66 - d) % 65) = false := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd; cases hg : st.b2.get ((a + b + c + 66 - d) % 65) with
    | false => rfl
    | true =>
      exfalso; have ht := hinv.2.2.1 _ (Nat.mod_lt _ (by decide)) hg
      have hal := hKlt a ha; have hbl := hKlt b hb; have hcl := hKlt c hc; have hdl := hKlt d hd
      have heq : ((6 * ((a + b + c + 66 - d) % 65) : Nat) : V390) = (x a + (x b + x c)) - x d := by
        rw [mul6_mod65]
        have h1 : 6 * (a + b + c + 66 - d) = (6 * a + 3) + ((6 * b + 3) + (6 * c + 3)) + 390 - (6 * d + 3) := by omega
        rw [h1, Nat.cast_sub (by omega)]
        simp only [x]; push_cast
        have h390 : ((390 : Nat) : V390) = 0 := by decide
        rw [Nat.cast_ofNat] at h390; rw [h390]; ring
      have hneab : x a ≠ x b := fun h => hab (hx_inj a b hal hbl h)
      have hneac : x a ≠ x c := fun h => hac (hx_inj a c hal hcl h)
      have hnead : x a ≠ x d := fun h => had (hx_inj a d hal hdl h)
      have hnebc : x b ≠ x c := fun h => hbc (hx_inj b c hbl hcl h)
      have hnebd : x b ≠ x d := fun h => hbd (hx_inj b d hbl hdl h)
      have hnecd : x c ≠ x d := fun h => hcd (hx_inj c d hcl hdl h)
      have ha_not : x a ∉ ({x b, x c} : Finset V390) := by simp [hneab, hneac]
      rw [heq] at ht
      exact coll_of_hasTern4 hnc hSlt hSnd hSB (Xp := insert (x a) {x b, x c}) (Xm := {x d}) (w := 2)
        (by intro y hy; simp at hy; rcases hy with rfl | rfl | rfl; exact hKB a ha; exact hKB b hb; exact hKB c hc)
        (Finset.singleton_subset_iff.mpr (hKB d hd))
        (Finset.disjoint_left.mpr fun y hy1 hy2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
          rcases hy1 with rfl | rfl | rfl <;> [exact hnead hy2; exact hnebd hy2; exact hnecd hy2])
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl | rfl; exact hKdisj a ha z hz; exact hKdisj b hb z hz; exact hKdisj c hc z hz)
        (fun y hy z hz => by simp at hy; rw [hy]; exact hKdisj d hd z hz)
        (by simp) (by rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hnebc]; simp)
        (by simpa [Finset.sum_insert ha_not, Finset.sum_pair hnebc] using ht)
  have no_b4_4 : ∀ a ∈ Ks, ∀ b ∈ Ks, ∀ c ∈ Ks, ∀ d ∈ Ks, a < b → b < c → c < d →
      st.b4.get ((a + b + c + d + 2) % 65) = false := by
    intro a ha b hb c hc d hd hab hbc hcd; cases hg : st.b4.get ((a + b + c + d + 2) % 65) with
    | false => rfl
    | true =>
      exfalso; have ht := hinv.2.2.2.2 _ (Nat.mod_lt _ (by decide)) hg
      have hal := hKlt a ha; have hbl := hKlt b hb; have hcl := hKlt c hc; have hdl := hKlt d hd
      have heq : ((6 * ((a + b + c + d + 2) % 65) : Nat) : V390) = x a + (x b + (x c + x d)) := by
        rw [mul6_mod65]; simp only [x]; push_cast; ring
      have hneab : x a ≠ x b := fun h => by have := hx_inj a b hal hbl h; omega
      have hneac : x a ≠ x c := fun h => by have := hx_inj a c hal hcl h; omega
      have hnead : x a ≠ x d := fun h => by have := hx_inj a d hal hdl h; omega
      have hnebc : x b ≠ x c := fun h => by have := hx_inj b c hbl hcl h; omega
      have hnebd : x b ≠ x d := fun h => by have := hx_inj b d hbl hdl h; omega
      have hnecd : x c ≠ x d := fun h => by have := hx_inj c d hcl hdl h; omega
      have hb_not : x b ∉ ({x c, x d} : Finset V390) := by simp [hnebc, hnebd]
      have ha_not : x a ∉ insert (x b) ({x c, x d} : Finset V390) := by simp [hneab, hneac, hnead]
      rw [heq] at ht
      exact coll_of_hasTern4 hnc hSlt hSnd hSB (Xp := insert (x a) (insert (x b) {x c, x d})) (Xm := ∅) (w := 4)
        (by intro y hy; simp at hy; rcases hy with rfl | rfl | rfl | rfl; exact hKB a ha; exact hKB b hb; exact hKB c hc; exact hKB d hd)
        (by simp) (by simp)
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl | rfl | rfl; exact hKdisj a ha z hz; exact hKdisj b hb z hz; exact hKdisj c hc z hz; exact hKdisj d hd z hz)
        (by simp) (by simp)
        (by simp [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not, Finset.card_pair hnecd])
        (by simpa [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_pair hnecd] using ht)
  refine ⟨no_b1, ?_, ?_, ?_⟩
  · intro a ha b hb hab; simp only [checkPair2, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨no_b0_2 a ha b hb hab, no_b2_2 a ha b hb hab⟩
  · intro a ha b hb c hc hab hbc; simp only [checkTriple3, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨⟨no_b1_3 a ha b hb c hc (by omega) (by omega) (by omega),
             no_b1_3 a ha c hc b hb (by omega) (by omega) (by omega)⟩,
             no_b1_3 b hb c hc a ha (by omega) (by omega) (by omega)⟩,
             no_b3_3 a ha b hb c hc hab hbc⟩
  · intro a ha b hb c hc d hd hab hbc hcd; simp only [checkQuad4, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact no_b0_4 a ha b hb c hc d hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact no_b0_4 a ha c hc b hb d hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact no_b0_4 a ha d hd b hb c hc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact no_b2_4 a ha b hb c hc d hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact no_b2_4 a ha b hb d hd c hc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact no_b2_4 a ha c hc d hd b hb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact no_b2_4 b hb c hc d hd a ha (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact no_b4_4 a ha b hb c hc d hd hab hbc hcd

private lemma checkLoop1A_sound (st : Bad5) {k1 k2 k3 k4 : Nat}
    (h12 : k1 < k2) (h23 : k2 < k3) (h34 : k3 < k4)
    (ok2 : ∀ a ∈ ({k1, k2, k3, k4} : Finset Nat), ∀ b ∈ ({k1, k2, k3, k4} : Finset Nat), a < b → checkPair2 st a b = true)
    (ok3 : ∀ a ∈ ({k1, k2, k3, k4} : Finset Nat), ∀ b ∈ ({k1, k2, k3, k4} : Finset Nat), ∀ c ∈ ({k1, k2, k3, k4} : Finset Nat), a < b → b < c → checkTriple3 st a b c = true)
    (ok4 : ∀ a ∈ ({k1, k2, k3, k4} : Finset Nat), ∀ b ∈ ({k1, k2, k3, k4} : Finset Nat), ∀ c ∈ ({k1, k2, k3, k4} : Finset Nat), ∀ d ∈ ({k1, k2, k3, k4} : Finset Nat), a < b → b < c → c < d → checkQuad4 st a b c d = true)
    (L : List Nat) (hpw : L.Pairwise (· < ·)) (hc : checkLoop1A st L = true)
    (hm1 : k1 ∈ L) (hm2 : k2 ∈ L) (hm3 : k3 ∈ L) (hm4 : k4 ∈ L) : False := by
  have hp34 : ∀ M : List Nat, M.Pairwise (· < ·) → checkPairs34 st k1 k2 M = true → k3 ∈ M → k4 ∈ M → False := by
    intro M; induction M with
    | nil => intro _ _ h3 _; simp at h3
    | cons a as ih =>
      intro hpw' hc' h3 h4; rw [List.pairwise_cons] at hpw'; simp only [checkPairs34, Bool.and_eq_true] at hc'
      rcases List.mem_cons.mp h3 with rfl | h3t
      · rcases List.mem_cons.mp h4 with heq | h4t
        · omega
        · have hall := List.all_eq_true.mp hc'.1 k4 h4t
          rw [ok2 k3 (by simp) k4 (by simp) h34,
              ok3 k1 (by simp) k3 (by simp) k4 (by simp) (by omega) h34,
              ok3 k2 (by simp) k3 (by simp) k4 (by simp) h23 h34,
              ok4 k1 (by simp) k2 (by simp) k3 (by simp) k4 (by simp) h12 h23 h34] at hall
          exact Bool.noConfusion hall
      · rcases List.mem_cons.mp h4 with rfl | h4t
        · have := hpw'.1 k3 h3t; omega
        · exact ih hpw'.2 hc'.2 h3t h4t
  have hl2 : ∀ M : List Nat, M.Pairwise (· < ·) → checkLoop2A st k1 M = true → k2 ∈ M → k3 ∈ M → k4 ∈ M → False := by
    intro M; induction M with
    | nil => intro _ _ h2 _ _; simp at h2
    | cons a as ih =>
      intro hpw' hc' h2 h3 h4; rw [List.pairwise_cons] at hpw'; simp only [checkLoop2A, Bool.and_eq_true] at hc'
      rcases List.mem_cons.mp h2 with rfl | h2t
      · have h3t : k3 ∈ as := (List.mem_cons.mp h3).resolve_left (by omega)
        have h4t : k4 ∈ as := (List.mem_cons.mp h4).resolve_left (by omega)
        refine hp34 _ (hpw'.2.filter _) hc'.1 ?_ ?_
        · rw [List.mem_filter]; refine ⟨h3t, ?_⟩
          rw [ok2 k2 (by simp) k3 (by simp) h23, ok3 k1 (by simp) k2 (by simp) k3 (by simp) h12 h23]; rfl
        · rw [List.mem_filter]; refine ⟨h4t, ?_⟩
          rw [ok2 k2 (by simp) k4 (by simp) (by omega), ok3 k1 (by simp) k2 (by simp) k4 (by simp) h12 (by omega)]; rfl
      · have hlt := hpw'.1 k2 h2t
        exact ih hpw'.2 hc'.2 h2t ((List.mem_cons.mp h3).resolve_left (by omega)) ((List.mem_cons.mp h4).resolve_left (by omega))
  have hl1 : ∀ M : List Nat, M.Pairwise (· < ·) → checkLoop1A st M = true → k1 ∈ M → k2 ∈ M → k3 ∈ M → k4 ∈ M → False := by
    intro M; induction M with
    | nil => intro _ _ h1 _ _ _; simp at h1
    | cons a as ih =>
      intro hpw' hc' h1 h2 h3 h4; rw [List.pairwise_cons] at hpw'; simp only [checkLoop1A, Bool.and_eq_true] at hc'
      rcases List.mem_cons.mp h1 with rfl | h1t
      · have h2t : k2 ∈ as := (List.mem_cons.mp h2).resolve_left (by omega)
        have h3t : k3 ∈ as := (List.mem_cons.mp h3).resolve_left (by omega)
        have h4t : k4 ∈ as := (List.mem_cons.mp h4).resolve_left (by omega)
        refine hl2 _ (hpw'.2.filter _) hc'.1 ?_ ?_ ?_
        · rw [List.mem_filter]; exact ⟨h2t, ok2 k1 (by simp) k2 (by simp) h12⟩
        · rw [List.mem_filter]; exact ⟨h3t, ok2 k1 (by simp) k3 (by simp) (by omega)⟩
        · rw [List.mem_filter]; exact ⟨h4t, ok2 k1 (by simp) k4 (by simp) (by omega)⟩
      · have hlt := hpw'.1 k1 h1t
        exact ih hpw'.2 hc'.2 h1t ((List.mem_cons.mp h2).resolve_left (by omega))
          ((List.mem_cons.mp h3).resolve_left (by omega)) ((List.mem_cons.mp h4).resolve_left (by omega))
  exact hl1 L hpw hc hm1 hm2 hm3 hm4

private lemma checkLoop1B_sound (st : Bad5) {k1 k2 k3 k4 k5 : Nat}
    (h12 : k1 < k2) (h23 : k2 < k3) (h34 : k3 < k4) (h45 : k4 < k5)
    (ok2 : ∀ a ∈ ({k1, k2, k3, k4, k5} : Finset Nat), ∀ b ∈ ({k1, k2, k3, k4, k5} : Finset Nat), a < b → checkPair2 st a b = true)
    (ok3 : ∀ a ∈ ({k1, k2, k3, k4, k5} : Finset Nat), ∀ b ∈ ({k1, k2, k3, k4, k5} : Finset Nat), ∀ c ∈ ({k1, k2, k3, k4, k5} : Finset Nat), a < b → b < c → checkTriple3 st a b c = true)
    (ok4 : ∀ a ∈ ({k1, k2, k3, k4, k5} : Finset Nat), ∀ b ∈ ({k1, k2, k3, k4, k5} : Finset Nat), ∀ c ∈ ({k1, k2, k3, k4, k5} : Finset Nat), ∀ d ∈ ({k1, k2, k3, k4, k5} : Finset Nat), a < b → b < c → c < d → checkQuad4 st a b c d = true)
    (L : List Nat) (hpw : L.Pairwise (· < ·)) (hc : checkLoop1B st L = true)
    (hm1 : k1 ∈ L) (hm2 : k2 ∈ L) (hm3 : k3 ∈ L) (hm4 : k4 ∈ L) (hm5 : k5 ∈ L) : False := by
  have hp45 : ∀ M : List Nat, M.Pairwise (· < ·) → checkPairs45 st k1 k2 k3 M = true → k4 ∈ M → k5 ∈ M → False := by
    intro M; induction M with
    | nil => intro _ _ h4 _; simp at h4
    | cons a as ih =>
      intro hpw' hc' h4 h5; rw [List.pairwise_cons] at hpw'; simp only [checkPairs45, Bool.and_eq_true] at hc'
      rcases List.mem_cons.mp h4 with rfl | h4t
      · rcases List.mem_cons.mp h5 with heq | h5t
        · omega
        · have hall := List.all_eq_true.mp hc'.1 k5 h5t
          rw [ok2 k4 (by simp) k5 (by simp) h45,
              ok3 k1 (by simp) k4 (by simp) k5 (by simp) (by omega) h45,
              ok3 k2 (by simp) k4 (by simp) k5 (by simp) (by omega) h45,
              ok3 k3 (by simp) k4 (by simp) k5 (by simp) h34 h45,
              ok4 k1 (by simp) k2 (by simp) k4 (by simp) k5 (by simp) h12 (by omega) h45,
              ok4 k1 (by simp) k3 (by simp) k4 (by simp) k5 (by simp) (by omega) h34 h45,
              ok4 k2 (by simp) k3 (by simp) k4 (by simp) k5 (by simp) h23 h34 h45] at hall
          exact Bool.noConfusion hall
      · rcases List.mem_cons.mp h5 with rfl | h5t
        · have := hpw'.1 k4 h4t; omega
        · exact ih hpw'.2 hc'.2 h4t h5t
  have hl3 : ∀ M : List Nat, M.Pairwise (· < ·) → checkLoop3B st k1 k2 M = true → k3 ∈ M → k4 ∈ M → k5 ∈ M → False := by
    intro M; induction M with
    | nil => intro _ _ h3 _ _; simp at h3
    | cons a as ih =>
      intro hpw' hc' h3 h4 h5; rw [List.pairwise_cons] at hpw'; simp only [checkLoop3B, Bool.and_eq_true] at hc'
      rcases List.mem_cons.mp h3 with rfl | h3t
      · have h4t : k4 ∈ as := (List.mem_cons.mp h4).resolve_left (by omega)
        have h5t : k5 ∈ as := (List.mem_cons.mp h5).resolve_left (by omega)
        refine hp45 _ (hpw'.2.filter _) hc'.1 ?_ ?_
        · rw [List.mem_filter]; refine ⟨h4t, ?_⟩
          rw [ok2 k3 (by simp) k4 (by simp) h34, ok3 k1 (by simp) k3 (by simp) k4 (by simp) (by omega) h34,
              ok3 k2 (by simp) k3 (by simp) k4 (by simp) h23 h34, ok4 k1 (by simp) k2 (by simp) k3 (by simp) k4 (by simp) h12 h23 h34]; rfl
        · rw [List.mem_filter]; refine ⟨h5t, ?_⟩
          rw [ok2 k3 (by simp) k5 (by simp) (by omega), ok3 k1 (by simp) k3 (by simp) k5 (by simp) (by omega) (by omega),
              ok3 k2 (by simp) k3 (by simp) k5 (by simp) h23 (by omega), ok4 k1 (by simp) k2 (by simp) k3 (by simp) k5 (by simp) h12 h23 (by omega)]; rfl
      · have hlt := hpw'.1 k3 h3t
        exact ih hpw'.2 hc'.2 h3t ((List.mem_cons.mp h4).resolve_left (by omega)) ((List.mem_cons.mp h5).resolve_left (by omega))
  have hl2 : ∀ M : List Nat, M.Pairwise (· < ·) → checkLoop2B st k1 M = true → k2 ∈ M → k3 ∈ M → k4 ∈ M → k5 ∈ M → False := by
    intro M; induction M with
    | nil => intro _ _ h2 _ _ _; simp at h2
    | cons a as ih =>
      intro hpw' hc' h2 h3 h4 h5; rw [List.pairwise_cons] at hpw'; simp only [checkLoop2B, Bool.and_eq_true] at hc'
      rcases List.mem_cons.mp h2 with rfl | h2t
      · have h3t : k3 ∈ as := (List.mem_cons.mp h3).resolve_left (by omega)
        have h4t : k4 ∈ as := (List.mem_cons.mp h4).resolve_left (by omega)
        have h5t : k5 ∈ as := (List.mem_cons.mp h5).resolve_left (by omega)
        refine hl3 _ (hpw'.2.filter _) hc'.1 ?_ ?_ ?_
        · rw [List.mem_filter]; refine ⟨h3t, ?_⟩
          rw [ok2 k2 (by simp) k3 (by simp) h23, ok3 k1 (by simp) k2 (by simp) k3 (by simp) h12 h23]; rfl
        · rw [List.mem_filter]; refine ⟨h4t, ?_⟩
          rw [ok2 k2 (by simp) k4 (by simp) (by omega), ok3 k1 (by simp) k2 (by simp) k4 (by simp) h12 (by omega)]; rfl
        · rw [List.mem_filter]; refine ⟨h5t, ?_⟩
          rw [ok2 k2 (by simp) k5 (by simp) (by omega), ok3 k1 (by simp) k2 (by simp) k5 (by simp) h12 (by omega)]; rfl
      · have hlt := hpw'.1 k2 h2t
        exact ih hpw'.2 hc'.2 h2t ((List.mem_cons.mp h3).resolve_left (by omega))
          ((List.mem_cons.mp h4).resolve_left (by omega)) ((List.mem_cons.mp h5).resolve_left (by omega))
  have hl1 : ∀ M : List Nat, M.Pairwise (· < ·) → checkLoop1B st M = true → k1 ∈ M → k2 ∈ M → k3 ∈ M → k4 ∈ M → k5 ∈ M → False := by
    intro M; induction M with
    | nil => intro _ _ h1 _ _ _ _; simp at h1
    | cons a as ih =>
      intro hpw' hc' h1 h2 h3 h4 h5; rw [List.pairwise_cons] at hpw'; simp only [checkLoop1B, Bool.and_eq_true] at hc'
      rcases List.mem_cons.mp h1 with rfl | h1t
      · have h2t : k2 ∈ as := (List.mem_cons.mp h2).resolve_left (by omega)
        have h3t : k3 ∈ as := (List.mem_cons.mp h3).resolve_left (by omega)
        have h4t : k4 ∈ as := (List.mem_cons.mp h4).resolve_left (by omega)
        have h5t : k5 ∈ as := (List.mem_cons.mp h5).resolve_left (by omega)
        refine hl2 _ (hpw'.2.filter _) hc'.1 ?_ ?_ ?_ ?_
        · rw [List.mem_filter]; exact ⟨h2t, ok2 k1 (by simp) k2 (by simp) h12⟩
        · rw [List.mem_filter]; exact ⟨h3t, ok2 k1 (by simp) k3 (by simp) (by omega)⟩
        · rw [List.mem_filter]; exact ⟨h4t, ok2 k1 (by simp) k4 (by simp) (by omega)⟩
        · rw [List.mem_filter]; exact ⟨h5t, ok2 k1 (by simp) k5 (by simp) (by omega)⟩
      · have hlt := hpw'.1 k1 h1t
        exact ih hpw'.2 hc'.2 h1t ((List.mem_cons.mp h2).resolve_left (by omega))
          ((List.mem_cons.mp h3).resolve_left (by omega)) ((List.mem_cons.mp h4).resolve_left (by omega))
          ((List.mem_cons.mp h5).resolve_left (by omega))
  exact hl1 L hpw hc hm1 hm2 hm3 hm4 hm5

private theorem main_proof :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3 := by
  classical
  intro O hcard hprop
  by_contra hcoll
  let B := insert (0 : V390) (insert ((6 : Nat) : V390) O)
  have hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a) :=
    fun a ha S hS T hT hne hsum => hcoll ⟨a, ha, S, hS, T, hT, hne, hsum⟩
  let A0 := O.filter (fun x => x.val % 3 = 0)
  let Aout := O.filter (fun x => x.val % 3 ≠ 0)
  have hpart : A0.card + Aout.card = 7 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := O) (p := fun x : V390 => x.val % 3 = 0)
    have h1 : A0 = O.filter (fun x => x.val % 3 = 0) := by ext x; simp [A0]
    have h2 : Aout = O.filter (fun x => ¬ x.val % 3 = 0) := by ext x; simp [Aout]
    rw [h1, h2, hadd, hcard]
  by_cases hA0_ge6 : 6 ≤ A0.card
  · -- Branch A: at least 6 elements in 3 + 6Z!
    have hA0_mod6 : ∀ x ∈ A0, x.val % 6 = 3 := by
      intro x hx; obtain ⟨hxO, hx3⟩ := Finset.mem_filter.mp hx
      have hx2 := (hprop x hxO).1; omega
    -- Either A0 itself has min k <= 32, or flipping B via x |-> 6 - x has min k <= 32!
    let flip : V390 → V390 := fun x => ((6 : Nat) : V390) - x
    have hflip_inj : Function.Injective flip := fun a b h => by dsimp [flip] at h; linear_combination -h
    have hflip_inv : ∀ x, flip (flip x) = x := fun x => by dsimp [flip]; ring
    have hflip_nc : ∀ a ∈ B.image flip, ∀ S ⊆ (B.image flip).erase a, ∀ T ⊆ (B.image flip).erase a,
        S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a) := by
      intro a' ha' S' hS' T' hT' hne hsum
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      have hsub : ∀ U' ⊆ (B.image flip).erase (flip a), U'.image flip ⊆ B.erase a := fun U' hU' x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hyne, hyB⟩ := Finset.mem_erase.mp (hU' hy)
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyB
        rw [hflip_inv]; exact Finset.mem_erase.mpr ⟨fun h => hyne (by rw [h]), hz⟩
      have hne' : S'.image flip ≠ T'.image flip := fun heq => hne (by
        ext y; constructor <;> intro hy
        · have : flip y ∈ T'.image flip := heq ▸ Finset.mem_image_of_mem flip hy
          obtain ⟨z, hz, hgz⟩ := Finset.mem_image.mp this; rwa [hflip_inj hgz] at hz
        · have : flip y ∈ S'.image flip := heq.symm ▸ Finset.mem_image_of_mem flip hy
          obtain ⟨z, hz, hgz⟩ := Finset.mem_image.mp this; rwa [hflip_inj hgz] at hz)
      have hsum' : ∀ U' : Finset V390, (∑ x ∈ U'.image flip, (x - a)) = -(∑ y ∈ U', (y - flip a)) := fun U' => by
        rw [Finset.sum_image (fun _ _ _ _ h => hflip_inj h), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_; dsimp [flip]; ring
      exact hnc a ha (S'.image flip) (hsub S' hS') (T'.image flip) (hsub T' hT') hne' (by rw [hsum' S', hsum' T', hsum])
    have hrunA : ∀ (B' A' : Finset V390),
        (∀ a ∈ B', ∀ S ⊆ B'.erase a, ∀ T ⊆ B'.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
        (0 : V390) ∈ B' → ((6 : Nat) : V390) ∈ B' → A' ⊆ B' → 6 ≤ A'.card →
        (∀ x ∈ A', x.val % 6 = 3) → (∃ x ∈ A', x.val / 6 ≤ 32) → False := by
      intro B' A' hnc' h0B' h6B' hA'B' hA'c hA'm6 ⟨x0, hx0A', hx0le⟩
      have hdiv_inj : Set.InjOn (fun x : V390 => x.val / 6) (A' : Set V390) := fun a ha b hb hab => by
        dsimp only at hab
        have ha6 := hA'm6 a ha; have hb6 := hA'm6 b hb
        exact ZMod.val_injective 390 (by omega)
      let ks := (A'.image (fun x => x.val / 6)).sort (· ≤ ·)
      have hkslen : 6 ≤ ks.length := by rw [Finset.length_sort, Finset.card_image_of_injOn hdiv_inj]; exact hA'c
      have hkspw : ks.Pairwise (· < ·) := ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
      rcases hkeq : ks with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _⟩⟩⟩⟩⟩⟩ <;> simp [hkeq] at hkslen
      have hkmem : ∀ k ∈ ks, k < 65 ∧ ((6 * k + 3 : Nat) : V390) ∈ B' := by
        intro k hk; simp only [ks, Finset.mem_sort, Finset.mem_image] at hk
        obtain ⟨y, hyA', rfl⟩ := hk
        have hy6 := hA'm6 y hyA'; have hylt := y.val_lt
        refine ⟨by omega, ?_⟩
        have : 6 * (y.val / 6) + 3 = y.val := by omega
        rw [this, ZMod.natCast_zmod_val]; exact hA'B' hyA'
      rw [hkeq] at hkspw
      have h12 := (List.pairwise_cons.mp hkspw).1 k2 (by simp)
      have h23 := (List.pairwise_cons.mp (List.pairwise_cons.mp hkspw).2).1 k3 (by simp)
      have h34 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hkspw).2).2).1 k4 (by simp)
      have h45 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hkspw).2).2).2).1 k5 (by simp)
      have h56 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hkspw).2).2).2).2).1 k6 (by simp)
      have hk1i := hkmem k1 (by rw [hkeq]; simp)
      have hk2i := hkmem k2 (by rw [hkeq]; simp)
      have hk3i := hkmem k3 (by rw [hkeq]; simp)
      have hk4i := hkmem k4 (by rw [hkeq]; simp)
      have hk5i := hkmem k5 (by rw [hkeq]; simp)
      have hk6i := hkmem k6 (by rw [hkeq]; simp)
      have hk1_le32 : k1 ≤ 32 := by
        have hm0 : x0.val / 6 ∈ ks := by simp only [ks, Finset.mem_sort]; exact Finset.mem_image_of_mem _ hx0A'
        rw [hkeq] at hm0
        rcases List.mem_cons.mp hm0 with h | ht
        · omega
        · have := (List.pairwise_cons.mp hkspw).1 _ ht; omega
      have hchk1 := branchA_all_ok k1 hk1_le32
      have hchkp : checkBranchA_pair k1 k2 = true := by
        rw [checkBranchA_k1, List.all_eq_true] at hchk1
        exact hchk1 k2 (List.mem_filter.mpr ⟨List.mem_range.mpr hk2i.1, by simp [h12]⟩)
      let o1 := 6 * k1 + 3
      let o2 := 6 * k2 + 3
      have hnc4 : coll4 6 o1 o2 = false :=
        coll4_false hnc' (by decide) (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by omega) h0B' h6B' hk1i.2 hk2i.2
      unfold checkBranchA_pair at hchkp
      change (if coll4 6 o1 o2 then true else _) = true at hchkp
      rw [hnc4] at hchkp; simp only [Bool.false_eq_true, ↓reduceIte] at hchkp
      have hSlt : ∀ z ∈ ([0, 6, o1, o2] : List Nat), z < 390 := fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> omega
      have hSnd : ([0, 6, o1, o2] : List Nat).Nodup := by simp [o1, o2]; omega
      have hSB : ∀ z ∈ ([0, 6, o1, o2] : List Nat), (z : V390) ∈ B' := fun z hz => by
        simp at hz; rcases hz with rfl | rfl | rfl | rfl
        · exact h0B'
        · exact h6B'
        · exact hk1i.2
        · exact hk2i.2
      have hhelps := bad5_ok_helpers hnc' hSlt hSnd hSB ({k3, k4, k5, k6} : Finset Nat)
        (fun k hk => by simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> omega)
        (fun k hk => by simp at hk; rcases hk with rfl | rfl | rfl | rfl; exact hk3i.2; exact hk4i.2; exact hk5i.2; exact hk6i.2)
        (fun k hk z hz heq => by
          have hkgt : k2 < k := by simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> omega
          have hklt : k < 65 := by simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> omega
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (hSlt z hz)] at hv
          simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> omega)
      have hmem_cs : ∀ k ∈ ({k3, k4, k5, k6} : Finset Nat),
          k ∈ (List.range 65).filter (fun m => k2 < m && !(buildBad5 6 o1 o2).b1.get m) := by
        intro k hk; rw [List.mem_filter, List.mem_range]
        have hkgt : k2 < k := by simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> omega
        have hklt : k < 65 := by simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> omega
        refine ⟨hklt, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        exact ⟨hkgt, hhelps.1 k hk⟩
      exact checkLoop1A_sound (buildBad5 6 o1 o2) h34 h45 h56 hhelps.2.1 hhelps.2.2.1 hhelps.2.2.2
        _ (range65_pw.filter _) hchkp
        (hmem_cs k3 (by simp)) (hmem_cs k4 (by simp)) (hmem_cs k5 (by simp)) (hmem_cs k6 (by simp))
    by_cases hex : ∃ x ∈ A0, x.val / 6 ≤ 32
    · exact hrunA B A0 hnc (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mp hx).1))
        hA0_ge6 hA0_mod6 hex
    · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < A0.card)
      have hx0_gt : 33 ≤ x0.val / 6 := by by_contra h; exact hex ⟨x0, hx0, by omega⟩
      have hflip_val : ∀ x ∈ A0, (flip x).val = (396 - x.val) % 390 := by
        intro x hx; have hxlt := x.val_lt
        have h1 : flip x = (((396 - x.val : Nat) : V390)) := by
          dsimp [flip]; rw [Nat.cast_sub (by omega), show ((396 : Nat) : V390) = ((6 : Nat) : V390) by decide, ZMod.natCast_zmod_val]; simp only [Nat.cast_ofNat]
        rw [h1, ZMod.val_natCast]
      refine hrunA (B.image flip) (A0.image flip) hflip_nc
        (Finset.mem_image.mpr ⟨((6 : Nat) : V390), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [flip]⟩)
        (Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, by simp [flip]⟩)
        (Finset.image_subset_image (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mp hx).1)))
        (by rw [Finset.card_image_of_injective _ hflip_inj]; exact hA0_ge6) ?_ ?_
      · intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have hx6 := hA0_mod6 x hx; have hxlt := x.val_lt; rw [hflip_val x hx]; omega
      · refine ⟨flip x0, Finset.mem_image_of_mem _ hx0, ?_⟩
        have hx06 := hA0_mod6 x0 hx0; have hx0lt := x0.val_lt; rw [hflip_val x0 hx0]; omega
  · -- Branch B: |A0| <= 5, so |Aout| >= 2! Every element of Aout is in {91, 175, 221, 305}!
    have hAout_ge2 : 2 ≤ Aout.card := by omega
    have hAout_sub : ∀ x ∈ Aout, x.val = 91 ∨ x.val = 175 ∨ x.val = 221 ∨ x.val = 305 := by
      intro x hx; obtain ⟨hxO, hx3⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxodd, hxg1, hxg2⟩ := hprop x hxO
      have hxlt := x.val_lt
      have hsubv : (x - ((6 : Nat) : V390)).val = (x.val + 390 - 6) % 390 := by
        have : x - ((6 : Nat) : V390) = (((x.val + 390 - 6 : Nat) : V390)) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val,
            show ((390 : Nat) : V390) = 0 by decide, add_zero]
        rw [this, ZMod.val_natCast]
      rw [hsubv] at hxg2
      have hchk : (List.range 390).all (fun n =>
          !(n % 2 == 1 && n % 3 != 0 && Nat.gcd n 195 != 1 && Nat.gcd ((n + 390 - 6) % 390) 195 != 1) ||
          (n == 91 || n == 175 || n == 221 || n == 305)) = true := by decide +kernel
      have hm := List.all_eq_true.mp hchk x.val (List.mem_range.mpr hxlt)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        bne_eq_false_iff_eq, beq_iff_eq] at hm
      have hok := hm.resolve_left (fun h => by
        rcases h with ((h1 | h2) | h3) | h4
        · exact h1 hxodd
        · exact hx3 h2
        · exact hxg1 h3
        · exact hxg2 h4)
      rcases hok with ((h | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    -- Neither {91, 305} nor {175, 221} can both lie in Aout (since 91+305 = 175+221 = 6 mod 390)!
    have hno_pair : ∀ a b : Nat, a < 390 → b < 390 → a < b → a % 2 = 1 → b % 2 = 1 →
        (a + b) % 390 = 6 → (a : V390) ∈ O → (b : V390) ∈ O → False := by
      intro a b ha hb hab hao hbo hsum haO hbO
      have hc := coll4_false hnc (by decide) (by decide) ha hb (by decide) hao hbo hab
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haO))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbO))
      simp [coll4, hsum] at hc
    have hno_91_305 : ¬ (((91 : Nat) : V390) ∈ Aout ∧ ((305 : Nat) : V390) ∈ Aout) := fun ⟨h1, h2⟩ =>
      hno_pair 91 305 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have hno_175_221 : ¬ (((175 : Nat) : V390) ∈ Aout ∧ ((221 : Nat) : V390) ∈ Aout) := fun ⟨h1, h2⟩ =>
      hno_pair 175 221 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have hAout_le2 : Aout.card ≤ 2 := by
      have hsub4 : Aout ⊆ ({((91 : Nat) : V390), ((175 : Nat) : V390), ((221 : Nat) : V390), ((305 : Nat) : V390)} : Finset V390) := by
        intro x hx; rcases hAout_sub x hx with h | h | h | h <;>
        · have hx_eq : x = (x.val : V390) := (ZMod.natCast_zmod_val x).symm
          rw [hx_eq, h]; simp
      have hle1 : (Aout ∩ {((91 : Nat) : V390), ((305 : Nat) : V390)}).card ≤ 1 := by
        by_contra hgt
        have hsub : Aout ∩ {((91 : Nat) : V390), ((305 : Nat) : V390)} ⊆ {((91 : Nat) : V390), ((305 : Nat) : V390)} := Finset.inter_subset_right
        have hc2 : ({((91 : Nat) : V390), ((305 : Nat) : V390)} : Finset V390).card = 2 := by decide
        have heq : Aout ∩ {((91 : Nat) : V390), ((305 : Nat) : V390)} = {((91 : Nat) : V390), ((305 : Nat) : V390)} :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hno_91_305 ⟨(Finset.mem_inter.mp (by rw [heq]; simp)).1, (Finset.mem_inter.mp (by rw [heq]; simp)).1⟩
      have hle2 : (Aout ∩ {((175 : Nat) : V390), ((221 : Nat) : V390)}).card ≤ 1 := by
        by_contra hgt
        have hsub : Aout ∩ {((175 : Nat) : V390), ((221 : Nat) : V390)} ⊆ {((175 : Nat) : V390), ((221 : Nat) : V390)} := Finset.inter_subset_right
        have hc2 : ({((175 : Nat) : V390), ((221 : Nat) : V390)} : Finset V390).card = 2 := by decide
        have heq : Aout ∩ {((175 : Nat) : V390), ((221 : Nat) : V390)} = {((175 : Nat) : V390), ((221 : Nat) : V390)} :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hno_175_221 ⟨(Finset.mem_inter.mp (by rw [heq]; simp)).1, (Finset.mem_inter.mp (by rw [heq]; simp)).1⟩
      have hunion : Aout ⊆ (Aout ∩ {((91 : Nat) : V390), ((305 : Nat) : V390)}) ∪ (Aout ∩ {((175 : Nat) : V390), ((221 : Nat) : V390)}) := by
        intro x hx; have := hsub4 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        rcases this with rfl | rfl | rfl | rfl <;> simp only [hx, true_and, true_or, or_true]
      have := (Finset.card_le_card hunion).trans (Finset.card_union_le _ _); omega
    have hA0_eq5 : A0.card = 5 := by omega
    have hAout_eq2 : Aout.card = 2 := by omega
    obtain ⟨u, v, huv, hAout_eq⟩ := Finset.card_eq_two.mp hAout_eq2
    have hu_in : u ∈ Aout := by rw [hAout_eq]; simp
    have hv_in : v ∈ Aout := by rw [hAout_eq]; simp
    -- Extract the 5 elements k1 < k2 < k3 < k4 < k5 of A0
    have hA0_mod6 : ∀ x ∈ A0, x.val % 6 = 3 := by
      intro x hx; obtain ⟨hxO, hx3⟩ := Finset.mem_filter.mp hx
      have hx2 := (hprop x hxO).1; omega
    have hdiv_inj : Set.InjOn (fun x : V390 => x.val / 6) (A0 : Set V390) := fun a ha b hb hab => by
      dsimp only at hab
      have ha6 := hA0_mod6 a ha; have hb6 := hA0_mod6 b hb
      exact ZMod.val_injective 390 (by omega)
    let ks := (A0.image (fun x => x.val / 6)).sort (· ≤ ·)
    have hkslen : ks.length = 5 := by rw [Finset.length_sort, Finset.card_image_of_injOn hdiv_inj]; exact hA0_eq5
    have hkspw : ks.Pairwise (· < ·) := ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
    rcases hkeq : ks with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | _⟩⟩⟩⟩⟩ <;> simp [hkeq] at hkslen
    have hkmem : ∀ k ∈ ks, k < 65 ∧ ((6 * k + 3 : Nat) : V390) ∈ B := by
      intro k hk; simp only [ks, Finset.mem_sort, Finset.mem_image] at hk
      obtain ⟨y, hyA0, rfl⟩ := hk
      have hy6 := hA0_mod6 y hyA0; have hylt := y.val_lt
      refine ⟨by omega, ?_⟩
      have : 6 * (y.val / 6) + 3 = y.val := by omega
      rw [this, ZMod.natCast_zmod_val]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mp hyA0).1)
    rw [hkeq] at hkspw
    have h12 := (List.pairwise_cons.mp hkspw).1 k2 (by simp)
    have h23 := (List.pairwise_cons.mp (List.pairwise_cons.mp hkspw).2).1 k3 (by simp)
    have h34 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hkspw).2).2).1 k4 (by simp)
    have h45 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hkspw).2).2).2).1 k5 (by simp)
    have hk1i := hkmem k1 (by rw [hkeq]; simp)
    have hk2i := hkmem k2 (by rw [hkeq]; simp)
    have hk3i := hkmem k3 (by rw [hkeq]; simp)
    have hk4i := hkmem k4 (by rw [hkeq]; simp)
    have hk5i := hkmem k5 (by rw [hkeq]; simp)
    have hrunB : ∀ (o1 o2 : Nat), o1 < 390 → o2 < 390 → o1 < o2 → o1 % 3 ≠ 0 → o2 % 3 ≠ 0 →
        (o1 : V390) ∈ B → (o2 : V390) ∈ B → checkBranchB_pair o1 o2 = true → False := by
      intro o1 o2 ho1lt ho2lt ho12 ho1m3 ho2m3 ho1B ho2B hchkb
      have hSlt : ∀ z ∈ ([0, 6, o1, o2] : List Nat), z < 390 := fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> omega
      have hSnd : ([0, 6, o1, o2] : List Nat).Nodup := by simp; omega
      have hSB : ∀ z ∈ ([0, 6, o1, o2] : List Nat), (z : V390) ∈ B := fun z hz => by
        simp at hz; rcases hz with rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact ho1B
        · exact ho2B
      have hhelps := bad5_ok_helpers hnc hSlt hSnd hSB ({k1, k2, k3, k4, k5} : Finset Nat)
        (fun k hk => by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)
        (fun k hk => by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl; exact hk1i.2; exact hk2i.2; exact hk3i.2; exact hk4i.2; exact hk5i.2)
        (fun k hk z hz heq => by
          have hklt : k < 65 := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (hSlt z hz)] at hv
          simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> omega)
      have hmem_cs : ∀ k ∈ ({k1, k2, k3, k4, k5} : Finset Nat),
          k ∈ (List.range 65).filter (fun m => !(buildBad5 6 o1 o2).b1.get m) := by
        intro k hk; rw [List.mem_filter, List.mem_range]
        have hklt : k < 65 := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
        exact ⟨hklt, by simp [hhelps.1 k hk]⟩
      exact checkLoop1B_sound (buildBad5 6 o1 o2) h12 h23 h34 h45 hhelps.2.1 hhelps.2.2.1 hhelps.2.2.2
        _ (range65_pw.filter _) hchkb
        (hmem_cs k1 (by simp)) (hmem_cs k2 (by simp)) (hmem_cs k3 (by simp)) (hmem_cs k4 (by simp)) (hmem_cs k5 (by simp))
    have hu_eq : u = (u.val : V390) := (ZMod.natCast_zmod_val u).symm
    have hv_eq : v = (v.val : V390) := (ZMod.natCast_zmod_val v).symm
    have huB : u ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mp hu_in).1)
    have hvB : v ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mp hv_in).1)
    have huv_val : u.val ≠ v.val := fun h => huv (ZMod.val_injective 390 h)
    rcases hAout_sub u hu_in with hu91 | hu175 | hu221 | hu305 <;>
    rcases hAout_sub v hv_in with hv91 | hv175 | hv221 | hv305
    · exact huv_val (by omega)
    · exact hrunB 91 175 (by decide) (by decide) (by decide) (by decide) (by decide) (hu91 ▸ hu_eq ▸ huB) (hv175 ▸ hv_eq ▸ hvB) branchB_91_175_ok
    · exact hrunB 91 221 (by decide) (by decide) (by decide) (by decide) (by decide) (hu91 ▸ hu_eq ▸ huB) (hv221 ▸ hv_eq ▸ hvB) branchB_91_221_ok
    · exact hno_91_305 ⟨hu91 ▸ hu_eq ▸ hu_in, hv305 ▸ hv_eq ▸ hv_in⟩
    · exact hrunB 91 175 (by decide) (by decide) (by decide) (by decide) (by decide) (hv91 ▸ hv_eq ▸ hvB) (hu175 ▸ hu_eq ▸ huB) branchB_91_175_ok
    · exact huv_val (by omega)
    · exact hno_175_221 ⟨hu175 ▸ hu_eq ▸ hu_in, hv221 ▸ hv_eq ▸ hv_in⟩
    · exact hrunB 175 305 (by decide) (by decide) (by decide) (by decide) (by decide) (hu175 ▸ hu_eq ▸ huB) (hv305 ▸ hv_eq ▸ hvB) branchB_175_305_ok
    · exact hrunB 91 221 (by decide) (by decide) (by decide) (by decide) (by decide) (hv91 ▸ hv_eq ▸ hvB) (hu221 ▸ hu_eq ▸ huB) branchB_91_221_ok
    · exact hno_175_221 ⟨hv175 ▸ hv_eq ▸ hv_in, hu221 ▸ hu_eq ▸ hu_in⟩
    · exact huv_val (by omega)
    · exact hrunB 221 305 (by decide) (by decide) (by decide) (by decide) (by decide) (hu221 ▸ hu_eq ▸ huB) (hv305 ▸ hv_eq ▸ hvB) branchB_221_305_ok
    · exact hno_91_305 ⟨hv91 ▸ hv_eq ▸ hv_in, hu305 ▸ hu_eq ▸ hu_in⟩
    · exact hrunB 175 305 (by decide) (by decide) (by decide) (by decide) (by decide) (hv175 ▸ hv_eq ▸ hvB) (hu305 ▸ hu_eq ▸ huB) branchB_175_305_ok
    · exact hrunB 221 305 (by decide) (by decide) (by decide) (by decide) (by decide) (hv221 ▸ hv_eq ▸ hvB) (hu305 ▸ hu_eq ▸ huB) branchB_221_305_ok
    · exact huv_val (by omega)

end Mod390H2R1H2R1H3

theorem OMA.solution :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3 :=
  Mod390H2R1H2R1H3.main_proof
