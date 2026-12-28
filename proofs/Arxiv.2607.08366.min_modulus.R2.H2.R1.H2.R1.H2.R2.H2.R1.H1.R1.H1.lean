import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-
Zero-data proof of
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1
(Modulus 390 |E| = 1, at most 2 mod-3 outsiders => at least 6 elements in 3 + 6Z).

Translating one element of A0 = O \cap (3 + 6Z) to 0 projects A0 injectively
into a 6-element subset V of ZMod 65 with 0 in V. Scaling by (ZMod 65)* forces
either 1 in V or (when all elements are nonunits mod 65) 5 in V with all
remaining elements in the 15 nonzero nonunits > 5. Both cases are refuted with
zero stored witness tables via S4-level bad0..bad2 exclusion tables + 32-subset
collision detection in Table80 (0 bitwise kernel ops).
-/

open Finset

namespace Mod390H2R1H1R1H1

private abbrev V390 := ZMod 390
private abbrev V65 := ZMod 65

private def sub65 (a b : Nat) : Nat := (a + 65 - b) % 65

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
  | 0 => ⟨true, r.b1, r.b2, r.b3⟩ | 1 => ⟨r.b0, true, r.b2, r.b3⟩
  | 2 => ⟨r.b0, r.b1, true, r.b3⟩ | _ => ⟨r.b0, r.b1, r.b2, true⟩
private lemma Row4.get_empty (i : Nat) : Row4.empty.get i = false := by
  cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl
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
  | 0 => ⟨r.r0.set m, r.r1, r.r2, r.r3⟩ | 1 => ⟨r.r0, r.r1.set m, r.r2, r.r3⟩
  | 2 => ⟨r.r0, r.r1, r.r2.set m, r.r3⟩ | _ => ⟨r.r0, r.r1, r.r2, r.r3.set m⟩
private lemma Row16.get_empty (i : Nat) : Row16.empty.get i = false := by
  unfold Row16.get Row16.empty
  cases h : i / 4 with | zero => exact Row4.get_empty _ | succ k => cases k with | zero => exact Row4.get_empty _ | succ k => cases k <;> exact Row4.get_empty _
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
  | 0 => ⟨t.r0.set m, t.r1, t.r2, t.r3, t.r4⟩ | 1 => ⟨t.r0, t.r1.set m, t.r2, t.r3, t.r4⟩
  | 2 => ⟨t.r0, t.r1, t.r2.set m, t.r3, t.r4⟩ | 3 => ⟨t.r0, t.r1, t.r2, t.r3.set m, t.r4⟩
  | _ => ⟨t.r0, t.r1, t.r2, t.r3, t.r4.set m⟩
private lemma Table80.get_empty (i : Nat) : Table80.empty.get i = false := by
  unfold Table80.get Table80.empty
  cases h : i / 16 with | zero => exact Row16.get_empty _ | succ k => cases k with | zero => exact Row16.get_empty _ | succ k => cases k with | zero => exact Row16.get_empty _ | succ k => cases k <;> exact Row16.get_empty _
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

/- 32-subset collision checker at a single anchor in ZMod 65 -/

private def checkDupSub65 (anc : Nat) : List Nat → Nat → Table80 → Bool × Table80
  | [], acc, seen => if seen.get acc then (true, seen) else (false, seen.set acc)
  | y :: ys, acc, seen =>
    let r1 := checkDupSub65 anc ys acc seen
    if r1.1 then r1
    else checkDupSub65 anc ys ((acc + sub65 y anc) % 65) r1.2

private def hasColl65 (a0 a1 a2 a3 a4 a5 : Nat) : Bool :=
  (checkDupSub65 a0 [a1, a2, a3, a4, a5] 0 Table80.empty).1 ||
  (checkDupSub65 a1 [a0, a2, a3, a4, a5] 0 Table80.empty).1 ||
  (checkDupSub65 a2 [a0, a1, a3, a4, a5] 0 Table80.empty).1 ||
  (checkDupSub65 a3 [a0, a1, a2, a4, a5] 0 Table80.empty).1 ||
  (checkDupSub65 a4 [a0, a1, a2, a3, a5] 0 Table80.empty).1 ||
  (checkDupSub65 a5 [a0, a1, a2, a3, a4] 0 Table80.empty).1

/- S3/S4 bad0..bad2 filter in ZMod 65 -/

private def addTern1 (anc : Nat) : List Nat → Nat → Table80 → Table80
  | [], acc, t => t.set ((acc + anc) % 65)
  | y :: ys, acc, t =>
    let d := sub65 y anc
    let t1 := addTern1 anc ys acc t
    let t2 := addTern1 anc ys ((acc + d) % 65) t1
    addTern1 anc ys ((acc + 65 - d) % 65) t2

private def buildBad1S3 (d v2 : Nat) : Table80 :=
  let t1 := addTern1 0 [d, v2] 0 Table80.empty
  let t2 := addTern1 d [0, v2] 0 t1
  addTern1 v2 [0, d] 0 t2

private structure Bad3 where
  b0 : Table80
  b1 : Table80
  b2 : Table80

private def addTern3 (anc : Nat) : List Nat → Nat → Bad3 → Bad3
  | [], acc, st =>
    ⟨st.b0.set acc, st.b1.set ((acc + anc) % 65), st.b2.set ((acc + 2 * anc) % 65)⟩
  | y :: ys, acc, st =>
    let d := sub65 y anc
    let st1 := addTern3 anc ys acc st
    let st2 := addTern3 anc ys ((acc + d) % 65) st1
    addTern3 anc ys ((acc + 65 - d) % 65) st2

private def buildBad3S4 (d v2 v3 : Nat) : Bad3 :=
  let st0 : Bad3 := ⟨Table80.empty, Table80.empty, Table80.empty⟩
  let st1 := addTern3 0 [d, v2, v3] 0 st0
  let st2 := addTern3 d [0, v2, v3] 0 st1
  let st3 := addTern3 v2 [0, d, v3] 0 st2
  addTern3 v3 [0, d, v2] 0 st3

private def checkPairs65 (d v2 v3 : Nat) (st : Bad3) : List Nat → Bool
  | [] => true
  | v4 :: vs =>
    vs.all (fun v5 =>
      st.b0.get (sub65 v5 v4) ||
      st.b2.get ((v4 + v5) % 65) ||
      hasColl65 0 d v2 v3 v4 v5) &&
    checkPairs65 d v2 v3 st vs

private def checkV3Loop (d v2 : Nat) : List Nat → Bool
  | [] => true
  | v3 :: vs =>
    let st := buildBad3S4 d v2 v3
    let cs := vs.filter (fun x => !st.b1.get x)
    checkPairs65 d v2 v3 st cs && checkV3Loop d v2 vs

private def checkV2Loop (d : Nat) : List Nat → Bool
  | [] => true
  | v2 :: vs =>
    let ok :=
      if v2 == (2 * d) % 65 || (v2 + d) % 65 == 0 || (2 * v2) % 65 == d then true
      else
        let f1 := buildBad1S3 d v2
        let p3 := vs.filter (fun x => !f1.get x)
        checkV3Loop d v2 p3
    ok && checkV2Loop d vs

private def checkV2Prefix (d : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | _, [] => true
  | n + 1, v2 :: vs =>
    let ok :=
      if v2 == (2 * d) % 65 || (v2 + d) % 65 == 0 || (2 * v2) % 65 == d then true
      else
        let f1 := buildBad1S3 d v2
        let p3 := vs.filter (fun x => !f1.get x)
        checkV3Loop d v2 p3
    ok && checkV2Prefix d n vs

private lemma checkV2Loop_of_split (d n : Nat) (L : List Nat)
    (h1 : checkV2Prefix d n L = true) (h2 : checkV2Loop d (L.drop n) = true) :
    checkV2Loop d L = true := by
  induction n generalizing L with
  | zero => simpa using h2
  | succ k ih =>
    cases L with
    | nil => rfl
    | cons v2 vs =>
      simp only [checkV2Prefix, Bool.and_eq_true] at h1
      simp only [checkV2Loop, Bool.and_eq_true]
      exact ⟨h1.1, ih vs h1.2 (by simpa using h2)⟩

private def pool1 : List Nat := (List.range 63).map (· + 2)
private def pool5 : List Nat := [10, 13, 15, 20, 25, 26, 30, 35, 39, 40, 45, 50, 52, 55, 60]

private theorem z65_d1_c0 : checkV2Prefix 1 4 (pool1.drop 0) = true := by decide +kernel
private theorem z65_d1_c1 : checkV2Prefix 1 4 (pool1.drop 4) = true := by decide +kernel
private theorem z65_d1_c2 : checkV2Prefix 1 4 (pool1.drop 8) = true := by decide +kernel
private theorem z65_d1_c3 : checkV2Prefix 1 4 (pool1.drop 12) = true := by decide +kernel
private theorem z65_d1_c4 : checkV2Prefix 1 4 (pool1.drop 16) = true := by decide +kernel
private theorem z65_d1_c5 : checkV2Prefix 1 4 (pool1.drop 20) = true := by decide +kernel
private theorem z65_d1_c6 : checkV2Prefix 1 4 (pool1.drop 24) = true := by decide +kernel
private theorem z65_d1_c7 : checkV2Prefix 1 4 (pool1.drop 28) = true := by decide +kernel
private theorem z65_d1_c8 : checkV2Prefix 1 4 (pool1.drop 32) = true := by decide +kernel
private theorem z65_d1_c9 : checkV2Prefix 1 4 (pool1.drop 36) = true := by decide +kernel
private theorem z65_d1_c10 : checkV2Prefix 1 4 (pool1.drop 40) = true := by decide +kernel
private theorem z65_d1_c11 : checkV2Prefix 1 4 (pool1.drop 44) = true := by decide +kernel
private theorem z65_d1_c12 : checkV2Prefix 1 4 (pool1.drop 48) = true := by decide +kernel
private theorem z65_d1_c13 : checkV2Prefix 1 4 (pool1.drop 52) = true := by decide +kernel
private theorem z65_d1_c14 : checkV2Prefix 1 4 (pool1.drop 56) = true := by decide +kernel
private theorem z65_d1_c15 : checkV2Loop 1 (pool1.drop 60) = true := by decide +kernel

private theorem z65_d1_ok : checkV2Loop 1 pool1 = true := by
  have h14 := checkV2Loop_of_split 1 4 (pool1.drop 56) z65_d1_c14 (by simpa [List.drop_drop] using z65_d1_c15)
  have h13 := checkV2Loop_of_split 1 4 (pool1.drop 52) z65_d1_c13 (by simpa [List.drop_drop] using h14)
  have h12 := checkV2Loop_of_split 1 4 (pool1.drop 48) z65_d1_c12 (by simpa [List.drop_drop] using h13)
  have h11 := checkV2Loop_of_split 1 4 (pool1.drop 44) z65_d1_c11 (by simpa [List.drop_drop] using h12)
  have h10 := checkV2Loop_of_split 1 4 (pool1.drop 40) z65_d1_c10 (by simpa [List.drop_drop] using h11)
  have h9 := checkV2Loop_of_split 1 4 (pool1.drop 36) z65_d1_c9 (by simpa [List.drop_drop] using h10)
  have h8 := checkV2Loop_of_split 1 4 (pool1.drop 32) z65_d1_c8 (by simpa [List.drop_drop] using h9)
  have h7 := checkV2Loop_of_split 1 4 (pool1.drop 28) z65_d1_c7 (by simpa [List.drop_drop] using h8)
  have h6 := checkV2Loop_of_split 1 4 (pool1.drop 24) z65_d1_c6 (by simpa [List.drop_drop] using h7)
  have h5 := checkV2Loop_of_split 1 4 (pool1.drop 20) z65_d1_c5 (by simpa [List.drop_drop] using h6)
  have h4 := checkV2Loop_of_split 1 4 (pool1.drop 16) z65_d1_c4 (by simpa [List.drop_drop] using h5)
  have h3 := checkV2Loop_of_split 1 4 (pool1.drop 12) z65_d1_c3 (by simpa [List.drop_drop] using h4)
  have h2 := checkV2Loop_of_split 1 4 (pool1.drop 8) z65_d1_c2 (by simpa [List.drop_drop] using h3)
  have h1 := checkV2Loop_of_split 1 4 (pool1.drop 4) z65_d1_c1 (by simpa [List.drop_drop] using h2)
  exact checkV2Loop_of_split 1 4 pool1 z65_d1_c0 h1

private theorem z65_d5_ok : checkV2Loop 5 pool5 = true := by decide +kernel

/- Soundness proofs in ZMod 65 -/

private lemma sub65_cast (x anc : Nat) (hx : x < 65) (hanc : anc < 65) :
    ((sub65 x anc : Nat) : V65) = (x : V65) - (anc : V65) := by
  have hle : anc ≤ x + 65 := by omega
  simp only [sub65, ZMod.natCast_mod]
  rw [Nat.cast_sub hle, Nat.cast_add, show ((65 : Nat) : V65) = 0 by decide, add_zero]

/- Clean direct subset-sum collision lemma using a Finset predicate! -/

private lemma checkDupSub65_false_of_nc {V : Finset V65}
    (hnc : ∀ a ∈ V, ∀ S ⊆ V.erase a, ∀ T ⊆ V.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {anc : Nat} (hanc : anc < 65) (hancV : (anc : V65) ∈ V)
    {R : List Nat} (hRlt : ∀ z ∈ R, z < 65) (hRnd : R.Nodup)
    (hRV : ∀ z ∈ R, (z : V65) ∈ V.erase (anc : V65)) :
    (checkDupSub65 anc R 0 Table80.empty).1 = false := by
  have haux : ∀ (L : List Nat) (acc : Nat) (seen : Table80) (P : Finset V65) (Inv : Finset V65 → Prop),
      (∀ z ∈ L, z ∈ R) → L.Nodup → acc < 65 →
      (∀ x ∈ P, x ∈ V.erase (anc : V65)) →
      (∀ z ∈ L, (z : V65) ∉ P) →
      (∑ x ∈ P, (x - (anc : V65))) = (acc : V65) →
      (∀ r < 65, seen.get r = true → ∃ S ⊆ V.erase (anc : V65), Inv S ∧ (∑ x ∈ S, (x - (anc : V65))) = (r : V65)) →
      (∀ S, Inv S → ∀ U : Finset V65, (∀ x ∈ U, ∃ z ∈ L, (z : V65) = x) → S ≠ P ∪ U) →
      (checkDupSub65 anc L acc seen).1 = false ∧
      (∀ r < 65, (checkDupSub65 anc L acc seen).2.get r = true →
        seen.get r = true ∨ ∃ U : Finset V65, (∀ x ∈ U, ∃ z ∈ L, (z : V65) = x) ∧
          (∑ x ∈ P ∪ U, (x - (anc : V65))) = (r : V65)) := by
    intro L; induction L with
    | nil =>
      intro acc seen P Inv _ _ hacc hPV _ hPsum hseen hdisj
      dsimp only [checkDupSub65]
      cases hg : seen.get acc with
      | true =>
        obtain ⟨S, hSV, hInvS, hSsum⟩ := hseen acc hacc hg
        have hne : S ≠ P := by simpa using hdisj S hInvS ∅ (by simp)
        exact (hnc (anc : V65) hancV S hSV P hPV hne (hSsum.trans hPsum.symm)).elim
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, fun r hr hget => ?_⟩
        rw [Table80.get_set_iff _ _ _ (by omega) (by omega)] at hget
        rcases hget with rfl | hold
        · exact Or.inr ⟨∅, by simp, by simpa using hPsum⟩
        · exact Or.inl hold
    | cons y ys ih =>
      intro acc seen P Inv hsub hnd hacc hPV hnotP hPsum hseen hdisj
      rw [List.nodup_cons] at hnd
      have hyR : y ∈ R := hsub y (List.mem_cons_self ..)
      have hysR : ∀ z ∈ ys, z ∈ R := fun z hz => hsub z (List.mem_cons_of_mem _ hz)
      have hylt : y < 65 := hRlt y hyR
      have hy_notP : (y : V65) ∉ P := hnotP y (List.mem_cons_self ..)
      have hys_notP : ∀ z ∈ ys, (z : V65) ∉ P := fun z hz => hnotP z (List.mem_cons_of_mem _ hz)
      have hdisj1 : ∀ S, Inv S → ∀ U : Finset V65, (∀ x ∈ U, ∃ z ∈ ys, (z : V65) = x) → S ≠ P ∪ U :=
        fun S hS U hU => hdisj S hS U (fun x hx => let ⟨z, hz, he⟩ := hU x hx; ⟨z, List.mem_cons_of_mem _ hz, he⟩)
      have hr1 := ih acc seen P Inv hysR hnd.2 hacc hPV hys_notP hPsum hseen hdisj1
      dsimp only [checkDupSub65]
      rw [hr1.1]; simp only [Bool.false_eq_true, ↓reduceIte]
      let P' := insert (y : V65) P
      have hP'V : ∀ x ∈ P', x ∈ V.erase (anc : V65) := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hxP; exact hRV y hyR; exact hPV x hxP
      have hys_notP' : ∀ z ∈ ys, (z : V65) ∉ P' := fun z hz hm => by
        rcases Finset.mem_insert.mp hm with hzy | hzP
        · have hv := congrArg ZMod.val hzy
          rw [ZMod.val_natCast_of_lt (hRlt z (hysR z hz)), ZMod.val_natCast_of_lt hylt] at hv
          exact hnd.1 (hv ▸ hz)
        · exact hys_notP z hz hzP
      have hP'sum : (∑ x ∈ P', (x - (anc : V65))) = (((acc + sub65 y anc) % 65 : Nat) : V65) := by
        rw [Finset.sum_insert hy_notP, hPsum, ZMod.natCast_mod, Nat.cast_add, sub65_cast y anc hylt hanc]; ring
      let Inv2 (S : Finset V65) : Prop := Inv S ∨ (∃ U : Finset V65, (∀ x ∈ U, ∃ z ∈ ys, (z : V65) = x) ∧ S = P ∪ U)
      have hseen2 : ∀ r < 65, (checkDupSub65 anc ys acc seen).2.get r = true →
          ∃ S ⊆ V.erase (anc : V65), Inv2 S ∧ (∑ x ∈ S, (x - (anc : V65))) = (r : V65) := fun r hr hg => by
        rcases hr1.2 r hr hg with hold | ⟨U, hU, hUs⟩
        · obtain ⟨S, hSV, hIS, hSs⟩ := hseen r hr hold
          exact ⟨S, hSV, Or.inl hIS, hSs⟩
        · refine ⟨P ∪ U, Finset.union_subset hPV (fun x hx => let ⟨z, hz, he⟩ := hU x hx; he ▸ hRV z (hysR z hz)),
            Or.inr ⟨U, hU, rfl⟩, hUs⟩
      have hdisj2 : ∀ S, Inv2 S → ∀ U : Finset V65, (∀ x ∈ U, ∃ z ∈ ys, (z : V65) = x) → S ≠ P' ∪ U := by
        intro S hS U hU heq
        rcases hS with hIS | ⟨U0, hU0, rfl⟩
        · have hsub' : ∀ x ∈ insert (y : V65) U, ∃ z ∈ y :: ys, (z : V65) = x := fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hxU
            · exact ⟨y, List.mem_cons_self .., rfl⟩
            · let ⟨z, hz, he⟩ := hU x hxU; exact ⟨z, List.mem_cons_of_mem _ hz, he⟩
          have hPu : P' ∪ U = P ∪ insert (y : V65) U := by ext x; simp [P', or_left_comm]
          exact hdisj S hIS (insert (y : V65) U) hsub' (heq.trans hPu)
        · have hyIn : (y : V65) ∈ P ∪ U0 := by rw [heq]; simp [P']
          rcases Finset.mem_union.mp hyIn with hyP | hyU0
          · exact hy_notP hyP
          · obtain ⟨z, hz, hzy⟩ := hU0 _ hyU0
            have hv := congrArg ZMod.val hzy
            rw [ZMod.val_natCast_of_lt (hRlt z (hysR z hz)), ZMod.val_natCast_of_lt hylt] at hv
            exact hnd.1 (hv ▸ hz)
      have hr2 := ih ((acc + sub65 y anc) % 65) (checkDupSub65 anc ys acc seen).2 P' Inv2
        hysR hnd.2 (Nat.mod_lt _ (by decide)) hP'V hys_notP' hP'sum hseen2 hdisj2
      refine ⟨hr2.1, fun r hr hget => ?_⟩
      rcases hr2.2 r hr hget with h1 | ⟨U, hU, hUs⟩
      · rcases hr1.2 r hr h1 with h0 | ⟨U, hU, hUs⟩
        · exact Or.inl h0
        · exact Or.inr ⟨U, fun x hx => let ⟨z, hz, he⟩ := hU x hx; ⟨z, List.mem_cons_of_mem _ hz, he⟩, hUs⟩
      · refine Or.inr ⟨insert (y : V65) U, fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hxU
          · exact ⟨y, List.mem_cons_self .., rfl⟩
          · let ⟨z, hz, he⟩ := hU x hxU; exact ⟨z, List.mem_cons_of_mem _ hz, he⟩, ?_⟩
        have hPu : P ∪ insert (y : V65) U = P' ∪ U := by ext x; simp [P', or_left_comm]
        rwa [hPu]
  exact (haux R 0 Table80.empty ∅ (fun _ => False) (fun _ h => h) hRnd (by decide)
    (by simp) (by simp) (by simp) (fun r _ h => by rw [Table80.get_empty] at h; exact Bool.noConfusion h)
    (fun _ h => h.elim)).1

private lemma hasColl65_false_of_nc {V : Finset V65}
    (hnc : ∀ a ∈ V, ∀ S ⊆ V.erase a, ∀ T ⊆ V.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {a0 a1 a2 a3 a4 a5 : Nat}
    (hLlt : ∀ z ∈ ([a0, a1, a2, a3, a4, a5] : List Nat), z < 65)
    (hLnd : ([a0, a1, a2, a3, a4, a5] : List Nat).Nodup)
    (hLV : ∀ z ∈ ([a0, a1, a2, a3, a4, a5] : List Nat), (z : V65) ∈ V) :
    hasColl65 a0 a1 a2 a3 a4 a5 = false := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hLnd
  rcases hLnd with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, _⟩
  have hne : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧ a0 ≠ a5 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a1 ≠ a5 ∧
      a2 ≠ a3 ∧ a2 ≠ a4 ∧ a2 ≠ a5 ∧ a3 ≠ a4 ∧ a3 ≠ a5 ∧ a4 ≠ a5 :=
    ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  have hmemE : ∀ {x y : Nat}, x < 65 → y < 65 → x ≠ y → (x : V65) ∈ V → (x : V65) ∈ V.erase (y : V65) := by
    intro x y hx hy hxy hxV
    refine Finset.mem_erase.mpr ⟨fun heq => hxy ?_, hxV⟩
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv
  have h0 := checkDupSub65_false_of_nc hnc (hLlt a0 (by simp)) (hLV a0 (by simp))
    (R := [a1, a2, a3, a4, a5])
    (fun z hz => hLlt z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp))
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, ⟨not_false, List.nodup_nil⟩⟩)
    (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> (apply hmemE; exact hLlt _ (by simp); exact hLlt _ (by simp); omega; exact hLV _ (by simp)))
  have h1 := checkDupSub65_false_of_nc hnc (hLlt a1 (by simp)) (hLV a1 (by simp))
    (R := [a0, a2, a3, a4, a5])
    (fun z hz => hLlt z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp))
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨⟨h02, h03, h04, h05⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, ⟨not_false, List.nodup_nil⟩⟩)
    (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> (apply hmemE; exact hLlt _ (by simp); exact hLlt _ (by simp); omega; exact hLV _ (by simp)))
  have h2 := checkDupSub65_false_of_nc hnc (hLlt a2 (by simp)) (hLV a2 (by simp))
    (R := [a0, a1, a3, a4, a5])
    (fun z hz => hLlt z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp))
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨⟨h01, h03, h04, h05⟩, ⟨h13, h14, h15⟩, ⟨h34, h35⟩, h45, ⟨not_false, List.nodup_nil⟩⟩)
    (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> (apply hmemE; exact hLlt _ (by simp); exact hLlt _ (by simp); omega; exact hLV _ (by simp)))
  have h3 := checkDupSub65_false_of_nc hnc (hLlt a3 (by simp)) (hLV a3 (by simp))
    (R := [a0, a1, a2, a4, a5])
    (fun z hz => hLlt z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp))
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨⟨h01, h02, h04, h05⟩, ⟨h12, h14, h15⟩, ⟨h24, h25⟩, h45, ⟨not_false, List.nodup_nil⟩⟩)
    (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> (apply hmemE; exact hLlt _ (by simp); exact hLlt _ (by simp); omega; exact hLV _ (by simp)))
  have h4 := checkDupSub65_false_of_nc hnc (hLlt a4 (by simp)) (hLV a4 (by simp))
    (R := [a0, a1, a2, a3, a5])
    (fun z hz => hLlt z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp))
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨⟨h01, h02, h03, h05⟩, ⟨h12, h13, h15⟩, ⟨h23, h25⟩, h35, ⟨not_false, List.nodup_nil⟩⟩)
    (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> (apply hmemE; exact hLlt _ (by simp); exact hLlt _ (by simp); omega; exact hLV _ (by simp)))
  have h5 := checkDupSub65_false_of_nc hnc (hLlt a5 (by simp)) (hLV a5 (by simp))
    (R := [a0, a1, a2, a3, a4])
    (fun z hz => hLlt z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp))
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, ⟨not_false, List.nodup_nil⟩⟩)
    (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> (apply hmemE; exact hLlt _ (by simp); exact hLlt _ (by simp); omega; exact hLV _ (by simp)))
  dsimp only [hasColl65]; rw [h0, h1, h2, h3, h4, h5]; rfl

private def IsTern65 (anc : Nat) : List Nat → V65 → Prop
  | [], s => s = 0
  | y :: ys, s =>
    IsTern65 anc ys s ∨
    IsTern65 anc ys (s - ((y : V65) - (anc : V65))) ∨
    IsTern65 anc ys (s + ((y : V65) - (anc : V65)))

private lemma isTern65_to_finsets {anc : Nat} :
    ∀ {R : List Nat} {s : V65},
      (∀ z ∈ R, z < 65) → R.Nodup → IsTern65 anc R s →
      ∃ P Q : Finset V65, Disjoint P Q ∧
        (∀ x ∈ P, ∃ r ∈ R, (r : V65) = x) ∧
        (∀ x ∈ Q, ∃ r ∈ R, (r : V65) = x) ∧
        (∑ x ∈ P, (x - (anc : V65))) - (∑ x ∈ Q, (x - (anc : V65))) = s := by
  intro R; induction R with
  | nil => intro s _ _ hs; exact ⟨∅, ∅, Finset.disjoint_empty_left _, by simp, by simp, by simp [IsTern65] at hs; simp [hs]⟩
  | cons y ys ih =>
    intro s hlt hnd hs; rw [List.nodup_cons] at hnd
    have hlt_y := hlt y (List.mem_cons_self ..)
    have hlt_ys : ∀ z ∈ ys, z < 65 := fun z hz => hlt z (List.mem_cons_of_mem _ hz)
    have hnotmem : ∀ {A : Finset V65}, (∀ x ∈ A, ∃ r ∈ ys, (r : V65) = x) → (y : V65) ∉ A := by
      intro A hA hyA; obtain ⟨r, hr, hry⟩ := hA _ hyA
      have hrv := congrArg ZMod.val hry
      rw [ZMod.val_natCast_of_lt (hlt_ys r hr), ZMod.val_natCast_of_lt hlt_y] at hrv; subst hrv; exact hnd.1 hr
    rcases hs with h0 | h1 | h2
    · obtain ⟨P, Q, hd, hP, hQ, hsum⟩ := ih hlt_ys hnd.2 h0
      exact ⟨P, Q, hd, fun x hx => let ⟨r, hr, he⟩ := hP x hx; ⟨r, List.mem_cons_of_mem _ hr, he⟩,
        fun x hx => let ⟨r, hr, he⟩ := hQ x hx; ⟨r, List.mem_cons_of_mem _ hr, he⟩, hsum⟩
    · obtain ⟨P, Q, hd, hP, hQ, hsum⟩ := ih hlt_ys hnd.2 h1
      have hyP := hnotmem hP; have hyQ := hnotmem hQ
      refine ⟨insert (y : V65) P, Q, Finset.disjoint_insert_left.mpr ⟨hyQ, hd⟩, ?_, ?_, ?_⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxP; exact ⟨y, List.mem_cons_self .., rfl⟩; let ⟨r, hr, he⟩ := hP x hxP; exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · intro x hx; let ⟨r, hr, he⟩ := hQ x hx; exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · rw [Finset.sum_insert hyP]; linear_combination hsum
    · obtain ⟨P, Q, hd, hP, hQ, hsum⟩ := ih hlt_ys hnd.2 h2
      have hyP := hnotmem hP; have hyQ := hnotmem hQ
      refine ⟨P, insert (y : V65) Q, Finset.disjoint_insert_right.mpr ⟨hyP, hd⟩, ?_, ?_, ?_⟩
      · intro x hx; let ⟨r, hr, he⟩ := hP x hx; exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxQ; exact ⟨y, List.mem_cons_self .., rfl⟩; let ⟨r, hr, he⟩ := hQ x hxQ; exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · rw [Finset.sum_insert hyQ]; linear_combination hsum

private lemma coll65_of_isTern {V : Finset V65}
    (hnc : ∀ a ∈ V, ∀ S ⊆ V.erase a, ∀ T ⊆ V.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {Slist : List Nat} (hSlt : ∀ z ∈ Slist, z < 65) (_hSnd : Slist.Nodup) (hSV : ∀ z ∈ Slist, (z : V65) ∈ V)
    {anc : Nat} {R : List Nat} (hancS : anc ∈ Slist)
    (hRsub : ∀ z ∈ R, z ∈ Slist ∧ z ≠ anc) (hRnd : R.Nodup)
    {Xp Xm : Finset V65} (hXpV : Xp ⊆ V) (hXmV : Xm ⊆ V) (hdisjPM : Disjoint Xp Xm)
    (hdisjPS : ∀ x ∈ Xp, ∀ z ∈ Slist, x ≠ (z : V65))
    (hdisjMS : ∀ x ∈ Xm, ∀ z ∈ Slist, x ≠ (z : V65))
    (hXpNE : Xp.Nonempty) {w : Nat} (hw : Xp.card = Xm.card + w)
    {s : V65} (hts : IsTern65 anc R s)
    (heq : (∑ x ∈ Xp, x) - (∑ x ∈ Xm, x) = s + (w : V65) * (anc : V65)) : False := by
  have hRlt : ∀ z ∈ R, z < 65 := fun z hz => hSlt z (hRsub z hz).1
  obtain ⟨P, Q, hPQ, hPR, hQR, hPQsum⟩ := isTern65_to_finsets hRlt hRnd hts
  have hPsub : P ⊆ V.erase (anc : V65) := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := hPR x hx
    refine Finset.mem_erase.mpr ⟨fun heq' => ?_, hSV r (hRsub r hr).1⟩
    have hv := congrArg ZMod.val heq'
    rw [ZMod.val_natCast_of_lt (hRlt r hr), ZMod.val_natCast_of_lt (hSlt anc hancS)] at hv
    exact (hRsub r hr).2 hv
  have hQsub : Q ⊆ V.erase (anc : V65) := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := hQR x hx
    refine Finset.mem_erase.mpr ⟨fun heq' => ?_, hSV r (hRsub r hr).1⟩
    have hv := congrArg ZMod.val heq'
    rw [ZMod.val_natCast_of_lt (hRlt r hr), ZMod.val_natCast_of_lt (hSlt anc hancS)] at hv
    exact (hRsub r hr).2 hv
  have hXpsub : Xp ⊆ V.erase (anc : V65) := fun x hx => Finset.mem_erase.mpr ⟨hdisjPS x hx anc hancS, hXpV hx⟩
  have hXmsub : Xm ⊆ V.erase (anc : V65) := fun x hx => Finset.mem_erase.mpr ⟨hdisjMS x hx anc hancS, hXmV hx⟩
  have hdisjXpQ : Disjoint Xp Q := Finset.disjoint_left.mpr fun x hxP hxQ => by
    obtain ⟨r, hr, rfl⟩ := hQR x hxQ; exact hdisjPS _ hxP r (hRsub r hr).1 rfl
  have hdisjXmP : Disjoint Xm P := Finset.disjoint_left.mpr fun x hxM hxP => by
    obtain ⟨r, hr, rfl⟩ := hPR x hxP; exact hdisjMS _ hxM r (hRsub r hr).1 rfl
  have hne : Xp ∪ Q ≠ Xm ∪ P := by
    obtain ⟨x0, hx0⟩ := hXpNE
    intro hequ; have hx0in : x0 ∈ Xm ∪ P := by rw [← hequ]; exact Finset.mem_union_left _ hx0
    rcases Finset.mem_union.mp hx0in with hxM | hxP
    · exact Finset.disjoint_left.mp hdisjPM hx0 hxM
    · obtain ⟨r, hr, rfl⟩ := hPR x0 hxP; exact hdisjPS _ hx0 r (hRsub r hr).1 rfl
  have hsumEq : (∑ x ∈ Xp ∪ Q, (x - (anc : V65))) = ∑ x ∈ Xm ∪ P, (x - (anc : V65)) := by
    have hsumXp : (∑ x ∈ Xp, (x - (anc : V65))) = (∑ x ∈ Xp, x) - (Xp.card : V65) * (anc : V65) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsumXm : (∑ x ∈ Xm, (x - (anc : V65))) = (∑ x ∈ Xm, x) - (Xm.card : V65) * (anc : V65) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_union hdisjXpQ, Finset.sum_union hdisjXmP, hsumXp, hsumXm, hw, Nat.cast_add]
    linear_combination heq - hPQsum
  exact hnc (anc : V65) (hSV anc hancS) (Xp ∪ Q) (Finset.union_subset hXpsub hQsub)
    (Xm ∪ P) (Finset.union_subset hXmsub hPsub) hne hsumEq

private lemma addTern1_get {anc : Nat} (hanc : anc < 65) :
    ∀ (R : List Nat), (∀ z ∈ R, z < 65) → ∀ (acc : Nat) (t : Table80), acc < 65 →
      ∀ r < 65, (addTern1 anc R acc t).get r = true →
        t.get r = true ∨ ∃ s, IsTern65 anc R s ∧ (acc : V65) + s = (r : V65) - (anc : V65) := by
  intro R; induction R with
  | nil =>
    intro _ acc t hacc r hr hget; dsimp only [addTern1] at hget
    rw [Table80.get_set_iff _ _ _ (by omega) (by omega)] at hget
    rcases hget with hreq | hold
    · right; refine ⟨0, rfl, ?_⟩
      have hc : (((acc + anc) % 65 : Nat) : V65) = (r : V65) := by rw [← hreq]
      rw [ZMod.natCast_mod, Nat.cast_add] at hc; linear_combination hc
    · exact Or.inl hold
  | cons y ys ih =>
    intro hlt acc t hacc r hr hget
    have hylt := hlt y (List.mem_cons_self ..)
    have hyslt : ∀ z ∈ ys, z < 65 := fun z hz => hlt z (List.mem_cons_of_mem _ hz)
    let d := sub65 y anc; have hdlt : d < 65 := Nat.mod_lt _ (by decide)
    have hdcast : (d : V65) = (y : V65) - (anc : V65) := sub65_cast y anc hylt hanc
    have hplus : (((acc + d) % 65 : Nat) : V65) = (acc : V65) + ((y : V65) - (anc : V65)) := by
      rw [ZMod.natCast_mod, Nat.cast_add, hdcast]
    have hminus : (((acc + 65 - d) % 65 : Nat) : V65) = (acc : V65) - ((y : V65) - (anc : V65)) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, show ((65 : Nat) : V65) = 0 by decide, add_zero, hdcast]
    dsimp only [addTern1] at hget
    rcases ih hyslt ((acc + 65 - d) % 65) _ (Nat.mod_lt _ (by decide)) r hr hget with h2 | ⟨s, hs, he⟩
    · rcases ih hyslt ((acc + d) % 65) _ (Nat.mod_lt _ (by decide)) r hr h2 with h1 | ⟨s, hs, he⟩
      · rcases ih hyslt acc t hacc r hr h1 with h0 | ⟨s, hs, he⟩
        · exact Or.inl h0
        · exact Or.inr ⟨s, Or.inl hs, he⟩
      · exact Or.inr ⟨s + ((y : V65) - (anc : V65)), Or.inr (Or.inl (by simpa using hs)), by rw [hplus] at he; linear_combination he⟩
    · exact Or.inr ⟨s - ((y : V65) - (anc : V65)), Or.inr (Or.inr (by simpa using hs)), by rw [hminus] at he; linear_combination he⟩

private lemma addTern3_get {anc : Nat} (hanc : anc < 65) :
    ∀ (R : List Nat), (∀ z ∈ R, z < 65) → ∀ (acc : Nat) (st : Bad3), acc < 65 →
      let st' := addTern3 anc R acc st
      (∀ r < 65, st'.b0.get r = true → st.b0.get r = true ∨ ∃ s, IsTern65 anc R s ∧ (acc : V65) + s = (r : V65) - 0 * (anc : V65)) ∧
      (∀ r < 65, st'.b1.get r = true → st.b1.get r = true ∨ ∃ s, IsTern65 anc R s ∧ (acc : V65) + s = (r : V65) - 1 * (anc : V65)) ∧
      (∀ r < 65, st'.b2.get r = true → st.b2.get r = true ∨ ∃ s, IsTern65 anc R s ∧ (acc : V65) + s = (r : V65) - 2 * (anc : V65)) := by
  intro R; induction R with
  | nil =>
    intro _ acc st hacc; dsimp only [addTern3]; refine ⟨?_, ?_, ?_⟩
    · intro r hr hget; rw [Table80.get_set_iff _ _ _ (by omega) (by omega)] at hget
      rcases hget with rfl | hold
      · exact Or.inr ⟨0, rfl, by ring⟩
      · exact Or.inl hold
    · intro r hr hget; rw [Table80.get_set_iff _ _ _ (by omega) (by omega)] at hget
      rcases hget with hreq | hold
      · right; refine ⟨0, rfl, ?_⟩
        have hc : (((acc + anc) % 65 : Nat) : V65) = (r : V65) := by rw [← hreq]
        rw [ZMod.natCast_mod, Nat.cast_add] at hc; linear_combination hc
      · exact Or.inl hold
    · intro r hr hget; rw [Table80.get_set_iff _ _ _ (by omega) (by omega)] at hget
      rcases hget with hreq | hold
      · right; refine ⟨0, rfl, ?_⟩
        have hc : (((acc + 2 * anc) % 65 : Nat) : V65) = (r : V65) := by rw [← hreq]
        rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc; linear_combination hc
      · exact Or.inl hold
  | cons y ys ih =>
    intro hlt acc st hacc
    have hylt := hlt y (List.mem_cons_self ..)
    have hyslt : ∀ z ∈ ys, z < 65 := fun z hz => hlt z (List.mem_cons_of_mem _ hz)
    let d := sub65 y anc; have hdlt : d < 65 := Nat.mod_lt _ (by decide)
    have hdcast : (d : V65) = (y : V65) - (anc : V65) := sub65_cast y anc hylt hanc
    have h1 := ih hyslt acc st hacc
    have h2 := ih hyslt ((acc + d) % 65) (addTern3 anc ys acc st) (Nat.mod_lt _ (by decide))
    have h3 := ih hyslt ((acc + 65 - d) % 65) (addTern3 anc ys ((acc + d) % 65) (addTern3 anc ys acc st)) (Nat.mod_lt _ (by decide))
    have hplus : (((acc + d) % 65 : Nat) : V65) = (acc : V65) + ((y : V65) - (anc : V65)) := by
      rw [ZMod.natCast_mod, Nat.cast_add, hdcast]
    have hminus : (((acc + 65 - d) % 65 : Nat) : V65) = (acc : V65) - ((y : V65) - (anc : V65)) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, show ((65 : Nat) : V65) = 0 by decide, add_zero, hdcast]
    have lift : ∀ {P : V65} {t0 t1 t2 t3 : Table80} {r : Nat},
        (t3.get r = true → t2.get r = true ∨ ∃ s, IsTern65 anc ys s ∧ (((acc + 65 - d) % 65 : Nat) : V65) + s = P) →
        (t2.get r = true → t1.get r = true ∨ ∃ s, IsTern65 anc ys s ∧ (((acc + d) % 65 : Nat) : V65) + s = P) →
        (t1.get r = true → t0.get r = true ∨ ∃ s, IsTern65 anc ys s ∧ (acc : V65) + s = P) →
        t3.get r = true → t0.get r = true ∨ ∃ s, IsTern65 anc (y :: ys) s ∧ (acc : V65) + s = P := by
      intro P t0 t1 t2 t3 r g3 g2 g1 hr
      rcases g3 hr with h2' | ⟨s, hs, he⟩
      · rcases g2 h2' with h1' | ⟨s, hs, he⟩
        · rcases g1 h1' with h0' | ⟨s, hs, he⟩
          · exact Or.inl h0'
          · exact Or.inr ⟨s, Or.inl hs, he⟩
        · exact Or.inr ⟨s + ((y : V65) - (anc : V65)), Or.inr (Or.inl (by simpa using hs)), by rw [hplus] at he; linear_combination he⟩
      · exact Or.inr ⟨s - ((y : V65) - (anc : V65)), Or.inr (Or.inr (by simpa using hs)), by rw [hminus] at he; linear_combination he⟩
    dsimp only [addTern3]
    exact ⟨fun r hr => lift (h3.1 r hr) (h2.1 r hr) (h1.1 r hr),
           fun r hr => lift (h3.2.1 r hr) (h2.2.1 r hr) (h1.2.1 r hr),
           fun r hr => lift (h3.2.2 r hr) (h2.2.2 r hr) (h1.2.2 r hr)⟩

private lemma checkV2Loop_sound {V : Finset V65}
    (hnc : ∀ a ∈ V, ∀ S ⊆ V.erase a, ∀ T ⊆ V.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {d v2 v3 v4 v5 : Nat}
    (hd0 : 0 < d) (hd2 : d < v2) (h23 : v2 < v3) (h34 : v3 < v4) (h45 : v4 < v5) (h5 : v5 < 65)
    (h0V : (0 : V65) ∈ V) (hdV : (d : V65) ∈ V) (hv2V : (v2 : V65) ∈ V)
    (hv3V : (v3 : V65) ∈ V) (hv4V : (v4 : V65) ∈ V) (hv5V : (v5 : V65) ∈ V)
    {P : List Nat} (hPpw : P.Pairwise (· < ·)) (hchk : checkV2Loop d P = true)
    (hm2 : v2 ∈ P) (hm3 : v3 ∈ P) (hm4 : v4 ∈ P) (hm5 : v5 ∈ P) : False := by
  have hdlt : d < 65 := by omega
  have hcast_ne : ∀ a b : Nat, a < 65 → b < 65 → a ≠ b → (a : V65) ≠ (b : V65) := fun a b ha hb h he => by
    have hv := congrArg ZMod.val he; rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv; exact h hv
  -- Refute S3-level bad1 on {v3, v4, v5}
  have no_f1 : ∀ x, (x = v3 ∨ x = v4 ∨ x = v5) → (buildBad1S3 d v2).get x = false := by
    intro x hx; cases hg : (buildBad1S3 d v2).get x with
    | false => rfl
    | true =>
      exfalso
      have hxlt : x < 65 := by rcases hx with rfl | rfl | rfl <;> omega
      have hxV : (x : V65) ∈ V := by rcases hx with rfl | rfl | rfl <;> assumption
      have hxne : x ≠ 0 ∧ x ≠ d ∧ x ≠ v2 := by rcases hx with rfl | rfl | rfl <;> omega
      unfold buildBad1S3 at hg
      have hSlt : ∀ z ∈ ([0, d, v2] : List Nat), z < 65 := fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> omega
      have hSnd : ([0, d, v2] : List Nat).Nodup := by simp; omega
      have hSV : ∀ z ∈ ([0, d, v2] : List Nat), (z : V65) ∈ V := fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have hdisj : ∀ y ∈ ({(x : V65)} : Finset V65), ∀ z ∈ ([0, d, v2] : List Nat), y ≠ (z : V65) := by
        intro y hy z hz; simp at hy; rw [hy]; exact hcast_ne x z hxlt (hSlt z hz) (by simp at hz; rcases hz with rfl | rfl | rfl <;> omega)
      rcases addTern1_get (anc := v2) (by omega) [0, d] (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega) 0 _ (by decide) x hxlt hg with h2 | ⟨s, hs, he⟩
      · rcases addTern1_get (anc := d) hdlt [0, v2] (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega) 0 _ (by decide) x hxlt h2 with h1 | ⟨s, hs, he⟩
        · rcases addTern1_get (anc := 0) (by decide) [d, v2] (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega) 0 _ (by decide) x hxlt h1 with h0 | ⟨s, hs, he⟩
          · rw [Table80.get_empty] at h0; exact Bool.noConfusion h0
          · exact coll65_of_isTern hnc hSlt hSnd hSV (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> omega) (by simp; omega)
              (Xp := {(x : V65)}) (Xm := ∅) (w := 1) (by simp [hxV]) (by simp) (by simp) hdisj (by simp) (by simp) (by simp) hs (by simp at he ⊢; linear_combination -he)
        · exact coll65_of_isTern hnc hSlt hSnd hSV (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> omega) (by simp; omega)
            (Xp := {(x : V65)}) (Xm := ∅) (w := 1) (by simp [hxV]) (by simp) (by simp) hdisj (by simp) (by simp) (by simp) hs (by simp at he ⊢; linear_combination -he)
      · exact coll65_of_isTern hnc hSlt hSnd hSV (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl <;> omega) (by simp; omega)
          (Xp := {(x : V65)}) (Xm := ∅) (w := 1) (by simp [hxV]) (by simp) (by simp) hdisj (by simp) (by simp) (by simp) hs (by simp at he ⊢; linear_combination -he)
  -- Refute S4-level bad0, bad1, bad2 on {v4, v5}
  let st := buildBad3S4 d v2 v3
  have hS4lt : ∀ z ∈ ([0, d, v2, v3] : List Nat), z < 65 := fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> omega
  have hS4nd : ([0, d, v2, v3] : List Nat).Nodup := by simp; omega
  have hS4V : ∀ z ∈ ([0, d, v2, v3] : List Nat), (z : V65) ∈ V := fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hst_elim : ∀ {w r : Nat} {Xp Xm : Finset V65}, r < 65 →
      Xp ⊆ V → Xm ⊆ V → Disjoint Xp Xm →
      (∀ y ∈ Xp, ∀ z ∈ ([0, d, v2, v3] : List Nat), y ≠ (z : V65)) →
      (∀ y ∈ Xm, ∀ z ∈ ([0, d, v2, v3] : List Nat), y ≠ (z : V65)) →
      Xp.Nonempty → Xp.card = Xm.card + w →
      (∑ y ∈ Xp, y) - (∑ y ∈ Xm, y) = (r : V65) →
      (w = 0 ∧ st.b0.get r = true ∨ w = 1 ∧ st.b1.get r = true ∨ w = 2 ∧ st.b2.get r = true) → False := by
    intro w r Xp Xm hr hXpV hXmV hdPM hdPS hdMS hNE hcard hsum hbad
    have hrun : ∀ (anc : Nat) (R : List Nat), anc ∈ ([0, d, v2, v3] : List Nat) →
        (∀ z ∈ R, z ∈ ([0, d, v2, v3] : List Nat) ∧ z ≠ anc) → R.Nodup →
        (∃ s, IsTern65 anc R s ∧ (0 : V65) + s = (r : V65) - (w : V65) * (anc : V65)) → False := by
      intro anc R hanc hR hRnd ⟨s, hs, he⟩
      exact coll65_of_isTern hnc hS4lt hS4nd hS4V hanc hR hRnd hXpV hXmV hdPM hdPS hdMS hNE hcard hs
        (by rw [hsum]; linear_combination -he)
    have g3 := addTern3_get (anc := v3) (by omega) [0, d, v2] (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> omega) 0 (addTern3 v2 [0, d, v3] 0 (addTern3 d [0, v2, v3] 0 (addTern3 0 [d, v2, v3] 0 ⟨Table80.empty, Table80.empty, Table80.empty⟩))) (by decide)
    have g2 := addTern3_get (anc := v2) (by omega) [0, d, v3] (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> omega) 0 (addTern3 d [0, v2, v3] 0 (addTern3 0 [d, v2, v3] 0 ⟨Table80.empty, Table80.empty, Table80.empty⟩)) (by decide)
    have g1 := addTern3_get (anc := d) hdlt [0, v2, v3] (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> omega) 0 (addTern3 0 [d, v2, v3] 0 ⟨Table80.empty, Table80.empty, Table80.empty⟩) (by decide)
    have g0 := addTern3_get (anc := 0) (by decide) [d, v2, v3] (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> omega) 0 ⟨Table80.empty, Table80.empty, Table80.empty⟩ (by decide)
    rcases hbad with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩
    · rcases g3.1 r hr hg with h2 | hhit
      · rcases g2.1 r hr h2 with h1 | hhit
        · rcases g1.1 r hr h1 with h0 | hhit
          · rcases g0.1 r hr h0 with he | hhit
            · rw [Table80.get_empty] at he; exact Bool.noConfusion he
            · exact hrun 0 [d, v2, v3] (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega) (by simp; omega) (by simpa using hhit)
          · exact hrun d [0, v2, v3] (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega) (by simp; omega) (by simpa using hhit)
        · exact hrun v2 [0, d, v3] (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega) (by simp; omega) (by simpa using hhit)
      · exact hrun v3 [0, d, v2] (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega) (by simp; omega) (by simpa using hhit)
    · rcases g3.2.1 r hr hg with h2 | hhit
      · rcases g2.2.1 r hr h2 with h1 | hhit
        · rcases g1.2.1 r hr h1 with h0 | hhit
          · rcases g0.2.1 r hr h0 with he | hhit
            · rw [Table80.get_empty] at he; exact Bool.noConfusion he
            · exact hrun 0 [d, v2, v3] (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega) (by simp; omega) (by simpa using hhit)
          · exact hrun d [0, v2, v3] (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega) (by simp; omega) (by simpa using hhit)
        · exact hrun v2 [0, d, v3] (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega) (by simp; omega) (by simpa using hhit)
      · exact hrun v3 [0, d, v2] (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega) (by simp; omega) (by simpa using hhit)
    · rcases g3.2.2 r hr hg with h2 | hhit
      · rcases g2.2.2 r hr h2 with h1 | hhit
        · rcases g1.2.2 r hr h1 with h0 | hhit
          · rcases g0.2.2 r hr h0 with he | hhit
            · rw [Table80.get_empty] at he; exact Bool.noConfusion he
            · exact hrun 0 [d, v2, v3] (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega) (by simp; omega) (by simpa using hhit)
          · exact hrun d [0, v2, v3] (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega) (by simp; omega) (by simpa using hhit)
        · exact hrun v2 [0, d, v3] (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega) (by simp; omega) (by simpa using hhit)
      · exact hrun v3 [0, d, v2] (by simp) (fun z hz => by simp at hz ⊢; rcases hz with rfl | rfl | rfl <;> omega) (by simp; omega) (by simpa using hhit)
  have no_b1 : ∀ x, (x = v4 ∨ x = v5) → st.b1.get x = false := by
    intro x hx; cases hg : st.b1.get x with
    | false => rfl
    | true =>
      exfalso
      have hxlt : x < 65 := by rcases hx with rfl | rfl <;> omega
      have hxV : (x : V65) ∈ V := by rcases hx with rfl | rfl <;> assumption
      exact hst_elim (w := 1) (r := x) (Xp := {(x : V65)}) (Xm := ∅) hxlt (by simp [hxV]) (by simp) (by simp)
        (fun y hy z hz => by simp at hy; rw [hy]; exact hcast_ne x z hxlt (hS4lt z hz) (by simp at hz; rcases hx with rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;> omega))
        (by simp) (by simp) (by simp) (by simp) (Or.inr (Or.inl ⟨rfl, hg⟩))
  have no_b0 : st.b0.get (sub65 v5 v4) = false := by
    cases hg : st.b0.get (sub65 v5 v4) with
    | false => rfl
    | true =>
      exfalso
      exact hst_elim (w := 0) (r := sub65 v5 v4) (Xp := {(v5 : V65)}) (Xm := {(v4 : V65)})
        (Nat.mod_lt _ (by decide)) (by simp [hv5V]) (by simp [hv4V])
        (by simp [hcast_ne v5 v4 h5 (by omega) (by omega)])
        (fun y hy z hz => by simp at hy; rw [hy]; exact hcast_ne v5 z h5 (hS4lt z hz) (by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> omega))
        (fun y hy z hz => by simp at hy; rw [hy]; exact hcast_ne v4 z (by omega) (hS4lt z hz) (by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> omega))
        (by simp) (by simp) (by simp [sub65_cast v5 v4 h5 (by omega)]) (Or.inl ⟨rfl, hg⟩)
  have no_b2 : st.b2.get ((v4 + v5) % 65) = false := by
    cases hg : st.b2.get ((v4 + v5) % 65) with
    | false => rfl
    | true =>
      exfalso
      have hne45 : (v4 : V65) ≠ (v5 : V65) := hcast_ne v4 v5 (by omega) h5 (by omega)
      exact hst_elim (w := 2) (r := (v4 + v5) % 65) (Xp := {(v4 : V65), (v5 : V65)}) (Xm := ∅)
        (Nat.mod_lt _ (by decide))
        (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> assumption) (by simp) (by simp)
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl; exact hcast_ne v4 z (by omega) (hS4lt z hz) (by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> omega); exact hcast_ne v5 z h5 (hS4lt z hz) (by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> omega))
        (by simp) (by simp) (by simp [Finset.card_pair hne45])
        (by simp [Finset.sum_pair hne45, ZMod.natCast_mod]) (Or.inr (Or.inr ⟨rfl, hg⟩))
  have no_c6 : hasColl65 0 d v2 v3 v4 v5 = false :=
    hasColl65_false_of_nc hnc
      (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by simp; omega)
      (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  -- Refute the 3 direct 3-set collisions on {0, d, v2}
  have no_tri : (v2 == (2 * d) % 65 || (v2 + d) % 65 == 0 || (2 * v2) % 65 == d) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h
      have heq : (v2 : V65) = (d : V65) + (d : V65) := by
        have hc : (v2 : V65) = (((2 * d) % 65 : Nat) : V65) := by rw [h]
        rw [ZMod.natCast_mod] at hc; push_cast at hc; linear_combination hc
      have hne0 : (0 : V65) ≠ (d : V65) := hcast_ne 0 d (by decide) hdlt (by omega)
      have hnev : (v2 : V65) ≠ (d : V65) := hcast_ne v2 d (by omega) hdlt (by omega)
      have hS : ({(0 : V65), (v2 : V65)} : Finset V65) ⊆ V.erase (d : V65) := by
        intro x hx; simp at hx; rcases hx with rfl | rfl; exact Finset.mem_erase.mpr ⟨hne0, h0V⟩; exact Finset.mem_erase.mpr ⟨hnev, hv2V⟩
      exact hnc (d : V65) hdV {0, (v2 : V65)} hS ∅ (Finset.empty_subset _) (by simp)
        (by rw [Finset.sum_pair (by simpa using hcast_ne 0 v2 (by decide) (by omega) (by omega)), Finset.sum_empty]; linear_combination heq)
    · intro h
      have heq : (v2 : V65) + (d : V65) = 0 := by
        have hc : (((v2 + d) % 65 : Nat) : V65) = 0 := by rw [h]; rfl
        rw [ZMod.natCast_mod] at hc; push_cast at hc; exact hc
      have hS : ({(d : V65), (v2 : V65)} : Finset V65) ⊆ V.erase 0 := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hcast_ne d 0 hdlt (by decide) (by omega), hdV⟩
        · exact Finset.mem_erase.mpr ⟨hcast_ne v2 0 (by omega) (by decide) (by omega), hv2V⟩
      exact hnc 0 h0V {(d : V65), (v2 : V65)} hS ∅ (Finset.empty_subset _) (by simp)
        (by rw [Finset.sum_pair (hcast_ne d v2 hdlt (by omega) (by omega)), Finset.sum_empty]; linear_combination heq)
    · intro h
      have heq : (v2 : V65) + (v2 : V65) = (d : V65) := by
        have hc : (((2 * v2) % 65 : Nat) : V65) = (d : V65) := by rw [h]
        rw [ZMod.natCast_mod] at hc; push_cast at hc; linear_combination hc
      have hS : ({(0 : V65), (d : V65)} : Finset V65) ⊆ V.erase (v2 : V65) := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hcast_ne 0 v2 (by decide) (by omega) (by omega), h0V⟩
        · exact Finset.mem_erase.mpr ⟨hcast_ne d v2 hdlt (by omega) (by omega), hdV⟩
      exact hnc (v2 : V65) hv2V {0, (d : V65)} hS ∅ (Finset.empty_subset _) (by simp)
        (by rw [Finset.sum_pair (by simpa using hcast_ne 0 d (by decide) hdlt (by omega)), Finset.sum_empty]; linear_combination -heq)
  -- Trace v2 < v3 < v4 < v5 through checkV2Loop -> checkV3Loop -> checkPairs65
  have hpairs : ∀ L : List Nat, L.Pairwise (· < ·) → checkPairs65 d v2 v3 st L = true → v4 ∈ L → v5 ∈ L → False := by
    intro L; induction L with
    | nil => intro _ _ h4 _; simp at h4
    | cons a as ih =>
      intro hpw hc h4 h5; rw [List.pairwise_cons] at hpw; simp only [checkPairs65, Bool.and_eq_true] at hc
      rcases List.mem_cons.mp h4 with rfl | h4t
      · rcases List.mem_cons.mp h5 with heq | h5t
        · omega
        · have hall := List.all_eq_true.mp hc.1 v5 h5t
          rw [no_b0, no_b2, no_c6] at hall; exact Bool.noConfusion hall
      · rcases List.mem_cons.mp h5 with rfl | h5t
        · have := hpw.1 v4 h4t; omega
        · exact ih hpw.2 hc.2 h4t h5t
  have hv3loop : ∀ L : List Nat, L.Pairwise (· < ·) → checkV3Loop d v2 L = true → v3 ∈ L → v4 ∈ L → v5 ∈ L → False := by
    intro L; induction L with
    | nil => intro _ _ h3 _ _; simp at h3
    | cons a as ih =>
      intro hpw hc h3 h4 h5; rw [List.pairwise_cons] at hpw; simp only [checkV3Loop, Bool.and_eq_true] at hc
      rcases List.mem_cons.mp h3 with rfl | h3t
      · have h4t : v4 ∈ as := (List.mem_cons.mp h4).resolve_left (by omega)
        have h5t : v5 ∈ as := (List.mem_cons.mp h5).resolve_left (by omega)
        refine hpairs _ (hpw.2.filter _) hc.1 ?_ ?_
        · rw [List.mem_filter]; exact ⟨h4t, by rw [show (buildBad3S4 d v2 v3).b1.get v4 = false from no_b1 v4 (Or.inl rfl)]; rfl⟩
        · rw [List.mem_filter]; exact ⟨h5t, by rw [show (buildBad3S4 d v2 v3).b1.get v5 = false from no_b1 v5 (Or.inr rfl)]; rfl⟩
      · have hlt := hpw.1 v3 h3t
        exact ih hpw.2 hc.2 h3t ((List.mem_cons.mp h4).resolve_left (by omega)) ((List.mem_cons.mp h5).resolve_left (by omega))
  have hv2loop : ∀ L : List Nat, L.Pairwise (· < ·) → checkV2Loop d L = true → v2 ∈ L → v3 ∈ L → v4 ∈ L → v5 ∈ L → False := by
    intro L; induction L with
    | nil => intro _ _ h2 _ _ _; simp at h2
    | cons a as ih =>
      intro hpw hc h2 h3 h4 h5; rw [List.pairwise_cons] at hpw; simp only [checkV2Loop, Bool.and_eq_true] at hc
      rcases List.mem_cons.mp h2 with rfl | h2t
      · have h3t : v3 ∈ as := (List.mem_cons.mp h3).resolve_left (by omega)
        have h4t : v4 ∈ as := (List.mem_cons.mp h4).resolve_left (by omega)
        have h5t : v5 ∈ as := (List.mem_cons.mp h5).resolve_left (by omega)
        have hok := hc.1
        rw [no_tri] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
        refine hv3loop _ (hpw.2.filter _) hok ?_ ?_ ?_
        · rw [List.mem_filter]; exact ⟨h3t, by rw [show (buildBad1S3 d v2).get v3 = false from no_f1 v3 (Or.inl rfl)]; rfl⟩
        · rw [List.mem_filter]; exact ⟨h4t, by rw [show (buildBad1S3 d v2).get v4 = false from no_f1 v4 (Or.inr (Or.inl rfl))]; rfl⟩
        · rw [List.mem_filter]; exact ⟨h5t, by rw [show (buildBad1S3 d v2).get v5 = false from no_f1 v5 (Or.inr (Or.inr rfl))]; rfl⟩
      · have hlt := hpw.1 v2 h2t
        exact ih hpw.2 hc.2 h2t ((List.mem_cons.mp h3).resolve_left (by omega))
          ((List.mem_cons.mp h4).resolve_left (by omega)) ((List.mem_cons.mp h5).resolve_left (by omega))
  exact hv2loop P hPpw hchk hm2 hm3 hm4 hm5

private lemma no_six_zmod65 (V : Finset V65) (hcard : 6 ≤ V.card) (h0 : (0 : V65) ∈ V)
    (hnc : ∀ a ∈ V, ∀ S ⊆ V.erase a, ∀ T ⊆ V.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) : False := by
  classical
  have scale_nc : ∀ (u : V65ˣ), ∀ a ∈ V.image (fun x => (u : V65) * x),
      ∀ S ⊆ (V.image (fun x => (u : V65) * x)).erase a,
      ∀ T ⊆ (V.image (fun x => (u : V65) * x)).erase a, S ≠ T →
      (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a) := by
    intro u a' ha' S' hS' T' hT' hne hsum
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    let g : V65 → V65 := fun y => ((u⁻¹ : V65ˣ) : V65) * y
    have hginj : Function.Injective g := fun x y h => by
      have := congrArg (fun z => (u : V65) * z) h; simpa [g, ← mul_assoc] using this
    have hgf : ∀ x, g ((u : V65) * x) = x := fun x => by simp [g, ← mul_assoc]
    have hsub : ∀ U' : Finset V65, U' ⊆ (V.image (fun x => (u : V65) * x)).erase ((u : V65) * a) → U'.image g ⊆ V.erase a := by
      intro U' hU' x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyE := Finset.mem_erase.mp (hU' hy)
      rcases Finset.mem_image.mp hyE.2 with ⟨z, hz, rfl⟩
      rw [hgf]; exact Finset.mem_erase.mpr ⟨fun hza => hyE.1 (by rw [hza]), hz⟩
    have hne' : S'.image g ≠ T'.image g := fun heq => hne (by
      ext y; constructor <;> intro hy
      · have : g y ∈ T'.image g := by rw [← heq]; exact Finset.mem_image_of_mem g hy
        rcases Finset.mem_image.mp this with ⟨z, hz, hgz⟩; rwa [hginj hgz] at hz
      · have : g y ∈ S'.image g := by rw [heq]; exact Finset.mem_image_of_mem g hy
        rcases Finset.mem_image.mp this with ⟨z, hz, hgz⟩; rwa [hginj hgz] at hz)
    have hsum_eq : ∀ U' : Finset V65, (∑ x ∈ U'.image g, (x - a)) = ((u⁻¹ : V65ˣ) : V65) * ∑ y ∈ U', (y - (u : V65) * a) := fun U' => by
      rw [Finset.sum_image (fun _ _ _ _ h => hginj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_; dsimp [g]; rw [mul_sub, ← mul_assoc]; simp
    exact hnc a ha (S'.image g) (hsub S' hS') (T'.image g) (hsub T' hT') hne' (by rw [hsum_eq S', hsum_eq T', hsum])
  by_cases hunit : ∃ x ∈ V.erase 0, IsUnit x
  · rcases hunit with ⟨x, hxE, ⟨u, rfl⟩⟩
    let v : V65ˣ := u⁻¹
    let V' := V.image (fun y => (v : V65) * y)
    have hvinj : Function.Injective (fun y : V65 => (v : V65) * y) := fun a b h => by
      have := congrArg (fun z => (u : V65) * z) h; simpa [v, ← mul_assoc] using this
    have hV'c : 6 ≤ V'.card := by rw [Finset.card_image_of_injective _ hvinj]; exact hcard
    have h0V' : (0 : V65) ∈ V' := Finset.mem_image.mpr ⟨0, h0, mul_zero _⟩
    have h1V' : (1 : V65) ∈ V' := Finset.mem_image.mpr ⟨(u : V65), (Finset.mem_erase.mp hxE).2, by simp [v]⟩
    let R := (V'.erase 0).erase 1
    have hRc : 4 ≤ R.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, h1V'⟩), Finset.card_erase_of_mem h0V']; omega
    let rs := (R.image ZMod.val).sort (· ≤ ·)
    have hrlen : 4 ≤ rs.length := by rw [Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective 65)]; exact hRc
    have hrpw : rs.Pairwise (· < ·) := ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
    rcases hreq : rs with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _⟩⟩⟩⟩ <;> simp [hreq] at hrlen
    have hrmem : ∀ z ∈ rs, 2 ≤ z ∧ z < 65 ∧ (z : V65) ∈ V' ∧ z ∈ pool1 := by
      intro z hz; simp only [rs, Finset.mem_sort, Finset.mem_image] at hz
      obtain ⟨y, hyR, rfl⟩ := hz
      have hy1 : y ≠ 1 := (Finset.mem_erase.mp hyR).1
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hyR)).1
      have hylt := y.val_lt
      have hge2 : 2 ≤ y.val := by
        by_contra hlt
        have : y.val = 0 ∨ y.val = 1 := by omega
        rcases this with h | h
        · exact hy0 (ZMod.val_injective 65 (by rw [h, ZMod.val_zero]))
        · exact hy1 (ZMod.val_injective 65 (by rw [h]; decide))
      refine ⟨hge2, hylt, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (by rwa [ZMod.natCast_zmod_val])), ?_⟩
      simp only [pool1, List.mem_map, List.mem_range]; exact ⟨y.val - 2, by omega, by omega⟩
    rw [hreq] at hrpw
    have h23 := (List.pairwise_cons.mp hrpw).1 v3 (by simp)
    have h34 := (List.pairwise_cons.mp (List.pairwise_cons.mp hrpw).2).1 v4 (by simp)
    have h45 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hrpw).2).2).1 v5 (by simp)
    have hv2i := hrmem v2 (by rw [hreq]; simp)
    have hv3i := hrmem v3 (by rw [hreq]; simp)
    have hv4i := hrmem v4 (by rw [hreq]; simp)
    have hv5i := hrmem v5 (by rw [hreq]; simp)
    exact checkV2Loop_sound (scale_nc v) (by decide) (by omega) h23 h34 h45 hv5i.2.1
      h0V' (by simpa only [Nat.cast_one] using h1V') hv2i.2.2.1 hv3i.2.2.1 hv4i.2.2.1 hv5i.2.2.1
      (by decide : pool1.Pairwise (· < ·)) z65_d1_ok hv2i.2.2.2 hv3i.2.2.2 hv4i.2.2.2 hv5i.2.2.2
  · have hall_nu : ∀ x ∈ V.erase 0, ¬ IsUnit x := fun x hx hu => hunit ⟨x, hx, hu⟩
    have hmult : ∀ x ∈ V.erase 0, x.val % 5 = 0 ∨ x.val % 13 = 0 := by
      intro x hx
      have hncop : Nat.gcd x.val 65 ≠ 1 := fun hc => hall_nu x hx (by
        simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val 65).mpr hc)
      have hlt := x.val_lt
      have hchk : (List.range 65).all (fun n => !(Nat.gcd n 65 != 1) || (n % 5 == 0 || n % 13 == 0)) = true := by decide +kernel
      have hm := List.all_eq_true.mp hchk x.val (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_eq_false_iff_eq, beq_iff_eq] at hm
      exact hm.resolve_left (fun h => hncop h)
    -- At least 5 elements in V.erase 0; at most 4 nonzero multiples of 13, so some x has 5 ∣ x.val and 13 ∤ x.val!
    have hex5 : ∃ x ∈ V.erase 0, x.val % 5 = 0 ∧ x.val % 13 ≠ 0 := by
      by_contra hnone
      have hsub : V.erase 0 ⊆ ({(13 : V65), 26, 39, 52} : Finset V65) := by
        intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have h13 : x.val % 13 = 0 := by
          rcases hmult x hx with h5 | h13
          · by_contra hne13; exact hnone ⟨x, hx, h5, hne13⟩
          · exact h13
        have hxpos : 0 < x.val := by by_contra h0'; exact hx0 (ZMod.val_injective 65 (by rw [ZMod.val_zero]; omega))
        have hxlt := x.val_lt
        have hcases : x.val = 13 ∨ x.val = 26 ∨ x.val = 39 ∨ x.val = 52 := by omega
        have hx_eq : x = (x.val : V65) := (ZMod.natCast_zmod_val x).symm
        rcases hcases with h | h | h | h <;> rw [hx_eq, h] <;> simp
      have hle4 : (V.erase 0).card ≤ 4 := (Finset.card_le_card hsub).trans (by decide)
      rw [Finset.card_erase_of_mem h0] at hle4; omega
    obtain ⟨x5, hx5E, hx5_5, hx5_13⟩ := hex5
    -- Scale x5 to 5 using a unit v : V65ˣ!
    have hexv : ∃ v : V65ˣ, (v : V65) * x5 = (5 : V65) := by
      have hlt := x5.val_lt
      have hchk : (List.range 65).all (fun n => !(n % 5 == 0 && n % 13 != 0) ||
          (List.range 65).any (fun u => Nat.gcd u 65 == 1 && (u * n) % 65 == 5)) = true := by decide +kernel
      have hm := List.all_eq_true.mp hchk x5.val (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hm
      have hany := hm.resolve_left (fun h => by rcases h with h1 | h2; exact h1 hx5_5; exact hx5_13 h2)
      obtain ⟨u, _, hucond⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq] at hucond
      have hisu : IsUnit (u : V65) := (ZMod.isUnit_iff_coprime u 65).mpr hucond.1
      refine ⟨hisu.unit, ?_⟩
      rw [hisu.unit_spec, ← ZMod.natCast_zmod_val x5, ← Nat.cast_mul, ← ZMod.natCast_mod, hucond.2]; rfl
    obtain ⟨v, hv5⟩ := hexv
    let V' := V.image (fun y => (v : V65) * y)
    have hvinj : Function.Injective (fun y : V65 => (v : V65) * y) := fun a b h => by
      have := congrArg (fun z => ((v⁻¹ : V65ˣ) : V65) * z) h; simpa [← mul_assoc] using this
    have hV'c : 6 ≤ V'.card := by rw [Finset.card_image_of_injective _ hvinj]; exact hcard
    have h0V' : (0 : V65) ∈ V' := Finset.mem_image.mpr ⟨0, h0, mul_zero _⟩
    have h5V' : (5 : V65) ∈ V' := Finset.mem_image.mpr ⟨x5, (Finset.mem_erase.mp hx5E).2, hv5⟩
    let R := (V'.erase 0).erase 5
    have hRc : 4 ≤ R.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, h5V'⟩), Finset.card_erase_of_mem h0V']; omega
    let rs := (R.image ZMod.val).sort (· ≤ ·)
    have hrlen : 4 ≤ rs.length := by rw [Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective 65)]; exact hRc
    have hrpw : rs.Pairwise (· < ·) := ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
    rcases hreq : rs with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _⟩⟩⟩⟩ <;> simp [hreq] at hrlen
    have hrmem : ∀ z ∈ rs, 5 < z ∧ z < 65 ∧ (z : V65) ∈ V' ∧ z ∈ pool5 := by
      intro z hz; simp only [rs, Finset.mem_sort, Finset.mem_image] at hz
      obtain ⟨y, hyR, rfl⟩ := hz
      have hy5 : y ≠ 5 := (Finset.mem_erase.mp hyR).1
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hyR)).1
      have hyV' : y ∈ V' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyR)
      obtain ⟨y0, hy0V, rfl⟩ := Finset.mem_image.mp hyV'
      have hy0ne0 : y0 ≠ 0 := fun h => hy0 (by rw [h, mul_zero])
      have hnu_y : ¬ IsUnit ((v : V65) * y0) := fun hu => hall_nu y0 (Finset.mem_erase.mpr ⟨hy0ne0, hy0V⟩) (by
        simpa [← mul_assoc] using (v⁻¹).isUnit.mul hu)
      have hncop : Nat.gcd ((v : V65) * y0).val 65 ≠ 1 := fun hc => hnu_y (by
        simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ 65).mpr hc)
      have hlt := ((v : V65) * y0).val_lt
      have hne0v : ((v : V65) * y0).val ≠ 0 := fun h => hy0 (ZMod.val_injective 65 (by rw [h, ZMod.val_zero]))
      have hne5v : ((v : V65) * y0).val ≠ 5 := fun h => hy5 (ZMod.val_injective 65 (by rw [h]; decide))
      have hchk : (List.range 65).all (fun n => !(n != 0 && n != 5 && Nat.gcd n 65 != 1) || (5 < n && pool5.contains n)) = true := by decide +kernel
      have hm := List.all_eq_true.mp hchk ((v : V65) * y0).val (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
        bne_eq_false_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hm
      have hok := hm.resolve_left (fun h => by rcases h with (h1 | h2) | h3; exact hne0v h1; exact hne5v h2; exact hncop h3)
      refine ⟨hok.1, hlt, ?_, hok.2⟩
      rw [ZMod.natCast_zmod_val]; exact Finset.mem_image_of_mem _ hy0V
    rw [hreq] at hrpw
    have h23 := (List.pairwise_cons.mp hrpw).1 v3 (by simp)
    have h34 := (List.pairwise_cons.mp (List.pairwise_cons.mp hrpw).2).1 v4 (by simp)
    have h45 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hrpw).2).2).1 v5 (by simp)
    have hv2i := hrmem v2 (by rw [hreq]; simp)
    have hv3i := hrmem v3 (by rw [hreq]; simp)
    have hv4i := hrmem v4 (by rw [hreq]; simp)
    have hv5i := hrmem v5 (by rw [hreq]; simp)
    exact checkV2Loop_sound (scale_nc v) (by decide) hv2i.1 h23 h34 h45 hv5i.2.1
      h0V' (by simpa only [Nat.cast_ofNat] using h5V') hv2i.2.2.1 hv3i.2.2.1 hv4i.2.2.1 hv5i.2.2.1
      (by decide : pool5.Pairwise (· < ·)) z65_d5_ok hv2i.2.2.2 hv3i.2.2.2 hv4i.2.2.2 hv5i.2.2.2

private theorem main_proof :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  classical
  intro O hcard hprop houts
  by_contra hcoll
  let B := insert (0 : V390) O
  have hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a) :=
    fun a ha S hS T hT hne hsum => hcoll ⟨a, ha, S, hS, T, hT, hne, hsum⟩
  let A0 := O.filter (fun x => x.val % 3 = 0)
  have hA0c : 6 ≤ A0.card := by
    have hdisj : Disjoint A0 (O.filter (fun x => x.val % 3 ≠ 0)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : A0 ∪ (O.filter (fun x => x.val % 3 ≠ 0)) = O := by
      ext x; simp only [A0, Finset.mem_union, Finset.mem_filter]; tauto
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard] at hadd; omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < A0.card)
  have hA0_mod6 : ∀ x ∈ A0, x.val % 6 = 3 := by
    intro x hx; obtain ⟨hxO, hx3⟩ := Finset.mem_filter.mp hx
    have hx2 := (hprop x hxO).1; omega
  let phi : V65 →+ V390 :=
    { toFun := fun k => ((6 * k.val : Nat) : V390)
      map_zero' := by simp
      map_add' := fun a b => by
        have h1 : 6 * ((a + b).val) = (6 * a.val + 6 * b.val) % 390 := by
          rw [ZMod.val_add]; omega
        rw [h1, ZMod.natCast_mod, Nat.cast_add] }
  have hphi_inj : Function.Injective phi := fun a b hab => by
    have hv := congrArg ZMod.val hab
    dsimp only [phi, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hv
    have ha := a.val_lt; have hb := b.val_lt
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact ZMod.val_injective 65 (by omega)
  let V : Finset V65 := A0.image (fun x => (((x - x0).val / 6 : Nat) : V65))
  have hsub_div6 : ∀ x ∈ A0, phi (((x - x0).val / 6 : Nat) : V65) = x - x0 := by
    intro x hx
    have hx6 := hA0_mod6 x hx; have hx06 := hA0_mod6 x0 hx0
    have hxlt := x.val_lt; have hx0lt := x0.val_lt
    have hsubv : (x - x0).val = (x.val + 390 - x0.val) % 390 := by
      have : x - x0 = (((x.val + 390 - x0.val : Nat) : V390)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          show ((390 : Nat) : V390) = 0 by decide, add_zero]
      rw [this, ZMod.val_natCast]
    have hdiv6 : (x - x0).val % 6 = 0 := by rw [hsubv]; omega
    have hlt65 : (x - x0).val / 6 < 65 := by have := (x - x0).val_lt; omega
    dsimp only [phi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [ZMod.val_natCast_of_lt hlt65, show 6 * ((x - x0).val / 6) = (x - x0).val by omega, ZMod.natCast_zmod_val]
  have hproj_inj : Set.InjOn (fun x : V390 => (((x - x0).val / 6 : Nat) : V65)) (A0 : Set V390) := by
    intro x hx y hy hxy
    have h1 := congrArg phi hxy
    rw [hsub_div6 x hx, hsub_div6 y hy] at h1
    exact sub_left_inj.mp h1
  have hVc : 6 ≤ V.card := by rw [Finset.card_image_of_injOn hproj_inj]; exact hA0c
  have h0V : (0 : V65) ∈ V := Finset.mem_image.mpr ⟨x0, hx0, by simp⟩
  have hlift_inB : ∀ k ∈ V, x0 + phi k ∈ B := by
    intro k hk; obtain ⟨x, hxA0, rfl⟩ := Finset.mem_image.mp hk
    rw [hsub_div6 x hxA0, add_sub_cancel]
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hxA0).1
  have hncV : ∀ a ∈ V, ∀ S ⊆ V.erase a, ∀ T ⊆ V.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a) := by
    intro a ha S hS T hT hne hsum
    let f : V65 → V390 := fun k => x0 + phi k
    have hfinj : Function.Injective f := fun u v h => hphi_inj (add_left_cancel h)
    have hsubB : ∀ U ⊆ V.erase a, U.image f ⊆ B.erase (f a) := fun U hU y hy => by
      obtain ⟨k, hkU, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hkne, hkV⟩ := Finset.mem_erase.mp (hU hkU)
      exact Finset.mem_erase.mpr ⟨fun h => hkne (hfinj h), hlift_inB k hkV⟩
    have hne' : S.image f ≠ T.image f := fun heq => hne (by
      ext k; constructor <;> intro hk
      · have : f k ∈ T.image f := by rw [← heq]; exact Finset.mem_image_of_mem f hk
        obtain ⟨k', hk', hkk'⟩ := Finset.mem_image.mp this; rwa [hfinj hkk'] at hk'
      · have : f k ∈ S.image f := by rw [heq]; exact Finset.mem_image_of_mem f hk
        obtain ⟨k', hk', hkk'⟩ := Finset.mem_image.mp this; rwa [hfinj hkk'] at hk')
    have hsum' : ∀ U : Finset V65, (∑ y ∈ U.image f, (y - f a)) = phi (∑ k ∈ U, (k - a)) := fun U => by
      rw [Finset.sum_image (fun _ _ _ _ h => hfinj h), map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [f]; rw [map_sub]; ring
    exact hnc (f a) (hlift_inB a ha) (S.image f) (hsubB S hS) (T.image f) (hsubB T hT) hne'
      (by rw [hsum' S, hsum' T, hsum])
  exact no_six_zmod65 V hVc h0V hncV

end Mod390H2R1H1R1H1

theorem OMA.solution :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 :=
  Mod390H2R1H1R1H1.main_proof
