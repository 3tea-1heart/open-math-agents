import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-
Zero-B9-witness algebraic proof of
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1
(Modulus 390: |E(B)| = 4 even elements and 5 odd elements in ZMod 390).

Affine-canonicalizes E(B) to 1,852 representatives via verified aff3/aff4 tables
(with compatibility-pool cardinality pruning), then refutes all 5-subsets of
compatible odd residues using E4-level ternary-sum exclusion tables bad0/bad2/bad4
on ZMod 195 (0 stored B9 witnesses, 0 bitwise kernel ops).
-/

open Finset

namespace Mod390H2R1H4R1H1

private abbrev V390 := ZMod 390

private def sub390 (a b : Nat) : Nat := (a + 390 - b) % 390

private def nu195 (d : Nat) : Bool := (d % 3 == 0) || (d % 5 == 0) || (d % 13 == 0)

private def units390 : List Nat := [1, 7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59, 61, 67, 71, 73, 77, 79, 83, 89, 97, 101, 103, 107, 109, 113, 119, 121, 127, 131, 133, 137, 139, 149, 151, 157, 161, 163, 167, 173, 179, 181, 187, 191, 193, 197, 199, 203, 209, 211, 217, 223, 227, 229, 233, 239, 241, 251, 253, 257, 259, 263, 269, 271, 277, 281, 283, 287, 289, 293, 301, 307, 311, 313, 317, 319, 323, 329, 331, 337, 341, 343, 347, 349, 353, 359, 361, 367, 371, 373, 379, 383, 389]

private def odsH : List Nat := [1, 2, 4, 6, 7, 10, 12, 13, 16, 17, 19, 22, 25, 27, 28, 31, 32, 34, 37, 40, 42, 43, 45, 46, 47, 49, 52, 55, 57, 58, 61, 62, 64, 67, 70, 71, 72, 73, 76, 77, 79, 82, 84, 85, 87, 88, 91, 92, 94, 97, 100, 102, 103, 106, 107, 109, 110, 112, 115, 117, 118, 121, 122, 123, 124, 127, 130, 132, 133, 136, 137, 139, 142, 145, 147, 148, 149, 151, 152, 154, 157, 160, 162, 163, 166, 167, 169, 172, 175, 177, 178, 181, 182, 184, 187, 188, 190, 192, 193]

private def evens390 : List Nat := [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300, 302, 304, 306, 308, 310, 312, 314, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 358, 360, 362, 364, 366, 368, 370, 372, 374, 376, 378, 380, 382, 384, 386, 388]

private def getUnit (ui : Nat) : Nat := units390.getD ui 1

private def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private def affSort (u t : Nat) (L : List Nat) : List Nat :=
  sortNat (L.map (fun x => (u * sub390 x t) % 390))

private def cmpListNat : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a < b then .lt else if b < a then .gt else cmpListNat as bs

private inductive KTree (α : Type) where
  | leaf : KTree α
  | node (k : List Nat) (v : α) (l r : KTree α) : KTree α

private def KTree.get? {α : Type} : KTree α → List Nat → Option α
  | .leaf, _ => none
  | .node k v l r, x =>
    match cmpListNat x k with
    | .eq => some v
    | .lt => l.get? x
    | .gt => r.get? x

private def KTree.all {α : Type} (p : List Nat → α → Bool) : KTree α → Bool
  | .leaf => true
  | .node k v l r => p k v && l.all p && r.all p

private lemma cmpListNat_eq_iff : ∀ a b : List Nat, cmpListNat a b = .eq ↔ a = b := by
  intro a; induction a with
  | nil => intro b; cases b <;> simp [cmpListNat]
  | cons x xs ih =>
    intro b; cases b with
    | nil => simp [cmpListNat]
    | cons y ys =>
      simp only [cmpListNat]
      by_cases h1 : x < y
      · simp [h1]; omega
      · by_cases h2 : y < x
        · simp [h1, h2]; omega
        · have hxy : x = y := by omega
          subst hxy; simp [ih ys]

private lemma KTree.get?_sound {α : Type} {p : List Nat → α → Bool} :
    ∀ (t : KTree α), t.all p = true → ∀ k v, t.get? k = some v → p k v = true := by
  intro t; induction t with
  | leaf => intro _ _ _ h; simp [KTree.get?] at h
  | node k0 v0 l r ihl ihr =>
    intro hall k v hget
    simp only [KTree.all, Bool.and_eq_true] at hall
    simp only [KTree.get?] at hget
    cases hcmp : cmpListNat k k0 with
    | eq =>
      rw [hcmp] at hget
      have hk := (cmpListNat_eq_iff k k0).mp hcmp
      have hv : v0 = v := Option.some.inj hget
      subst hk; subst hv; exact hall.1.1
    | lt => rw [hcmp] at hget; exact ihl hall.1.2 k v hget
    | gt => rw [hcmp] at hget; exact ihr hall.2 k v hget

private def evalTernaryAux (anc : Nat) : List Nat → Nat → Nat → Nat → Bool → Bool
  | [], _, s1, s2, hasD => hasD && (s1 % 390 == s2 % 390)
  | x :: xs, t, s1, s2, hasD =>
    let d := sub390 x anc
    let dg := t % 3
    let t' := t / 3
    if dg == 1 then evalTernaryAux anc xs t' (s1 + d) s2 true
    else if dg == 2 then evalTernaryAux anc xs t' s1 (s2 + d) true
    else evalTernaryAux anc xs t' s1 s2 hasD

private def checkColl390 (L : List Nat) (w : Nat) : Bool :=
  let m := L.length
  if m == 0 then false
  else
    let ai := w % m
    let t := w / m
    match L[ai]? with
    | none => false
    | some anc => evalTernaryAux anc (L.eraseIdx ai) t 0 0 false

private def pool3H (e1 e2 : Nat) : List Nat :=
  odsH.filter (fun h => let x := 2 * h + 1; nu195 (sub390 x e1) && nu195 (sub390 x e2))

private def pool4H (e1 e2 e3 : Nat) : List Nat :=
  odsH.filter (fun h => let x := 2 * h + 1; nu195 (sub390 x e1) && nu195 (sub390 x e2) && nu195 (sub390 x e3))

/- Non-recursive Table256 (4 x 4 x 4 x 4) for ZMod 195 lookups -/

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

private structure Row64 where
  r0 : Row16
  r1 : Row16
  r2 : Row16
  r3 : Row16
private def Row64.empty : Row64 := ⟨Row16.empty, Row16.empty, Row16.empty, Row16.empty⟩
private def Row64.get (r : Row64) (i : Nat) : Bool :=
  (match i / 16 with | 0 => r.r0 | 1 => r.r1 | 2 => r.r2 | _ => r.r3).get (i % 16)
private def Row64.set (r : Row64) (i : Nat) : Row64 :=
  let q := i / 16; let m := i % 16
  match q with
  | 0 => ⟨r.r0.set m, r.r1, r.r2, r.r3⟩ | 1 => ⟨r.r0, r.r1.set m, r.r2, r.r3⟩
  | 2 => ⟨r.r0, r.r1, r.r2.set m, r.r3⟩ | _ => ⟨r.r0, r.r1, r.r2, r.r3.set m⟩
private lemma Row64.get_empty (i : Nat) : Row64.empty.get i = false := by
  unfold Row64.get Row64.empty
  cases h : i / 16 with | zero => exact Row16.get_empty _ | succ k => cases k with | zero => exact Row16.get_empty _ | succ k => cases k <;> exact Row16.get_empty _
private lemma Row64.get_set_iff (r : Row64) (i j : Nat) (hi : i < 64) (hj : j < 64) :
    (r.set i).get j = true ↔ j = i ∨ r.get j = true := by
  have hiq : i / 16 < 4 := by omega
  have hjq : j / 16 < 4 := by omega
  have him : i % 16 < 16 := Nat.mod_lt _ (by decide)
  have hjm : j % 16 < 16 := Nat.mod_lt _ (by decide)
  have hdiv : j = i ↔ j / 16 = i / 16 ∧ j % 16 = i % 16 := by omega
  unfold Row64.set Row64.get
  generalize hqi : i / 16 = qi at hiq hdiv ⊢
  generalize hqj : j / 16 = qj at hjq hdiv ⊢
  interval_cases qi <;> interval_cases qj <;> simp [Row16.get_set_iff _ _ _ him hjm, hdiv]

private structure Table256 where
  r0 : Row64
  r1 : Row64
  r2 : Row64
  r3 : Row64
private def Table256.empty : Table256 := ⟨Row64.empty, Row64.empty, Row64.empty, Row64.empty⟩
private def Table256.get (t : Table256) (i : Nat) : Bool :=
  (match i / 64 with | 0 => t.r0 | 1 => t.r1 | 2 => t.r2 | _ => t.r3).get (i % 64)
private def Table256.set (t : Table256) (i : Nat) : Table256 :=
  let q := i / 64; let m := i % 64
  match q with
  | 0 => ⟨t.r0.set m, t.r1, t.r2, t.r3⟩ | 1 => ⟨t.r0, t.r1.set m, t.r2, t.r3⟩
  | 2 => ⟨t.r0, t.r1, t.r2.set m, t.r3⟩ | _ => ⟨t.r0, t.r1, t.r2, t.r3.set m⟩
private lemma Table256.get_empty (i : Nat) : Table256.empty.get i = false := by
  unfold Table256.get Table256.empty
  cases h : i / 64 with | zero => exact Row64.get_empty _ | succ k => cases k with | zero => exact Row64.get_empty _ | succ k => cases k <;> exact Row64.get_empty _
private lemma Table256.get_set_iff (t : Table256) (i j : Nat) (hi : i < 256) (hj : j < 256) :
    (t.set i).get j = true ↔ j = i ∨ t.get j = true := by
  have hiq : i / 64 < 4 := by omega
  have hjq : j / 64 < 4 := by omega
  have him : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have hjm : j % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv : j = i ↔ j / 64 = i / 64 ∧ j % 64 = i % 64 := by omega
  unfold Table256.set Table256.get
  generalize hqi : i / 64 = qi at hiq hdiv ⊢
  generalize hqj : j / 64 = qj at hjq hdiv ⊢
  interval_cases qi <;> interval_cases qj <;> simp [Row64.get_set_iff _ _ _ him hjm, hdiv]

/- E4-level bad0/bad2/bad4 tables on ZMod 195 -/

private structure BadEven3 where
  b0 : Table256
  b2 : Table256
  b4 : Table256

private def addTernE4 (anc : Nat) : List Nat → Nat → BadEven3 → BadEven3
  | [], acc, st =>
    let s0 := acc
    let s2 := (acc + 2 * anc) % 390
    let s4 := (acc + 4 * anc) % 390
    ⟨if s0 % 2 == 0 then st.b0.set (s0 / 2) else st.b0,
     if s2 % 2 == 0 then st.b2.set (s2 / 2) else st.b2,
     if s4 % 2 == 0 then st.b4.set (s4 / 2) else st.b4⟩
  | y :: ys, acc, st =>
    let d := sub390 y anc
    let st1 := addTernE4 anc ys acc st
    let st2 := addTernE4 anc ys ((acc + d) % 390) st1
    addTernE4 anc ys ((acc + 390 - d) % 390) st2

private def buildBadE4 (a1 a2 a3 : Nat) : BadEven3 :=
  let st0 : BadEven3 := ⟨Table256.empty, Table256.empty, Table256.empty⟩
  let st1 := addTernE4 0 [a1, a2, a3] 0 st0
  let st2 := addTernE4 a1 [0, a2, a3] 0 st1
  let st3 := addTernE4 a2 [0, a1, a3] 0 st2
  addTernE4 a3 [0, a1, a2] 0 st3

private def badQuad (st : BadEven3) (a b c d : Nat) : Bool :=
  st.b0.get ((a + b + 390 - c - d) % 195) ||
  st.b0.get ((a + c + 390 - b - d) % 195) ||
  st.b0.get ((a + d + 390 - b - c) % 195) ||
  st.b2.get ((a + b + c + 196 - d) % 195) ||
  st.b2.get ((a + b + d + 196 - c) % 195) ||
  st.b2.get ((a + c + d + 196 - b) % 195) ||
  st.b2.get ((b + c + d + 196 - a) % 195) ||
  st.b4.get ((a + b + c + d + 2) % 195)

private def checkE4Loop4 (st : BadEven3) (k1 k2 k3 : Nat) : List Nat → Bool
  | [] => true
  | k4 :: ks3 =>
    ks3.all (fun k5 =>
      st.b0.get ((k5 + 195 - k4) % 195) ||
      st.b2.get ((k4 + k5 + 1) % 195) ||
      badQuad st k1 k2 k4 k5 ||
      badQuad st k1 k3 k4 k5 ||
      badQuad st k2 k3 k4 k5) &&
    checkE4Loop4 st k1 k2 k3 ks3

private def checkE4Loop3 (st : BadEven3) (k1 k2 : Nat) : List Nat → Bool
  | [] => true
  | k3 :: ks2 =>
    let cs3 := ks2.filter (fun k4 =>
      !st.b0.get ((k4 + 195 - k3) % 195) &&
      !st.b2.get ((k3 + k4 + 1) % 195) &&
      !badQuad st k1 k2 k3 k4)
    checkE4Loop4 st k1 k2 k3 cs3 && checkE4Loop3 st k1 k2 ks2

private def checkE4Loop2 (st : BadEven3) (k1 : Nat) : List Nat → Bool
  | [] => true
  | k2 :: ks1 =>
    let cs2 := ks1.filter (fun k3 =>
      !st.b0.get ((k3 + 195 - k2) % 195) &&
      !st.b2.get ((k2 + k3 + 1) % 195))
    checkE4Loop3 st k1 k2 cs2 && checkE4Loop2 st k1 ks1

private def checkE4Loop1 (st : BadEven3) : List Nat → Bool
  | [] => true
  | k1 :: ks =>
    let cs1 := ks.filter (fun k2 =>
      !st.b0.get ((k2 + 195 - k1) % 195) &&
      !st.b2.get ((k1 + k2 + 1) % 195))
    checkE4Loop2 st k1 cs1 && checkE4Loop1 st ks

private def checkE4Node (k : List Nat) (_ : Unit) : Bool :=
  match k with
  | [0, a1, a2, a3] =>
    let st := buildBadE4 a1 a2 a3
    checkE4Loop1 st (pool4H a1 a2 a3)
  | _ => false

private def hasMod3 (r a1 a2 a3 : Nat) : Bool :=
  (0 == r) || (a1 % 3 == r) || (a2 % 3 == r) || (a3 % 3 == r)

private def cardMod3 (a1 a2 a3 : Nat) : Nat :=
  (if hasMod3 0 a1 a2 a3 then 1 else 0) +
  (if hasMod3 1 a1 a2 a3 then 1 else 0) +
  (if hasMod3 2 a1 a2 a3 then 1 else 0)

private def fibMod3 (r a1 a2 a3 : Nat) : Nat :=
  (if 0 == r then 1 else 0) +
  (if a1 % 3 == r then 1 else 0) +
  (if a2 % 3 == r then 1 else 0) +
  (if a3 % 3 == r then 1 else 0)

private def hasFib3 (a1 a2 a3 : Nat) : Bool :=
  (fibMod3 0 a1 a2 a3 == 3) || (fibMod3 1 a1 a2 a3 == 3) || (fibMod3 2 a1 a2 a3 == 3)

private def hasMod5 (r a1 a2 a3 : Nat) : Bool :=
  (0 == r) || (a1 % 5 == r) || (a2 % 5 == r) || (a3 % 5 == r)

private def cardMod5 (a1 a2 a3 : Nat) : Nat :=
  (if hasMod5 0 a1 a2 a3 then 1 else 0) +
  (if hasMod5 1 a1 a2 a3 then 1 else 0) +
  (if hasMod5 2 a1 a2 a3 then 1 else 0) +
  (if hasMod5 3 a1 a2 a3 then 1 else 0) +
  (if hasMod5 4 a1 a2 a3 then 1 else 0)

private def matchHi (a1 a2 a3 : Nat) : Bool := cardMod3 a1 a2 a3 == 3

private def checkE4NodeHi (k : List Nat) (_ : Unit) : Bool :=
  match k with
  | [0, a1, a2, a3] => !matchHi a1 a2 a3 || checkE4Node [0, a1, a2, a3] ()
  | _ => false

/- aff3 and aff4 checkers -/

private def popCode (w rem : Nat) (ws : List Nat) : Nat × Nat × Nat × List Nat :=
  if rem == 0 then
    match ws with
    | [] => (0, 0, 0, [])
    | w' :: ws' => (w' % 65536, w' / 65536, 63, ws')
  else (w % 65536, w / 65536, rem - 1, ws)

private def checkAff3Loop (e1 : Nat) (canE3 : KTree (List Nat)) :
    List Nat → Nat → Nat → List Nat → Bool
  | [], _, _, _ => true
  | e2 :: es, w, rem, ws =>
    let (code, w', rem', ws') := popCode w rem ws
    if e2 == e1 then checkAff3Loop e1 canE3 es w' rem' ws'
    else if code == 0 then
      ((pool3H e1 e2).length < 5) && checkAff3Loop e1 canE3 es w' rem' ws'
    else if code % 2 == 1 then
      checkColl390 [0, e1, e2] (code / 2 - 1) && checkAff3Loop e1 canE3 es w' rem' ws'
    else
      let idx := code / 2 - 1
      let ti := idx % 3
      let ui := idx / 3
      let t := match ti with | 0 => 0 | 1 => e1 | _ => e2
      let u := getUnit ui
      match canE3.get? (affSort u t [0, e1, e2]) with
      | some _ => checkAff3Loop e1 canE3 es w' rem' ws'
      | none => false

private def checkAff3ForD (d : Nat) (canE3 : KTree (List Nat)) (ws : List Nat) : Bool :=
  checkAff3Loop (2 * d) canE3 evens390 0 0 ws

private def checkAff4Loop (a1 a2 : Nat) (canE4 : KTree Unit) :
    List Nat → Nat → Nat → List Nat → Bool
  | [], _, _, _ => true
  | e4 :: es, w, rem, ws =>
    let (code, w', rem', ws') := popCode w rem ws
    if e4 == a1 || e4 == a2 || !matchHi a1 a2 e4 then checkAff4Loop a1 a2 canE4 es w' rem' ws'
    else if code == 0 then
      ((pool4H a1 a2 e4).length < 5) && checkAff4Loop a1 a2 canE4 es w' rem' ws'
    else if code % 2 == 1 then
      checkColl390 [0, a1, a2, e4] (code / 2 - 1) && checkAff4Loop a1 a2 canE4 es w' rem' ws'
    else
      let idx := code / 2 - 1
      let ti := idx % 4
      let ui := idx / 4
      let t := match ti with | 0 => 0 | 1 => a1 | 2 => a2 | _ => e4
      let u := getUnit ui
      match canE4.get? (affSort u t [0, a1, a2, e4]) with
      | some _ => checkAff4Loop a1 a2 canE4 es w' rem' ws'
      | none => false

private def checkAff4Node (canE4 : KTree Unit) (k : List Nat) (ws : List Nat) : Bool :=
  match k with
  | [0, a1, a2] => checkAff4Loop a1 a2 canE4 evens390 0 0 ws
  | _ => false

/- Certificate data -/

private def e4Sub_0 : KTree Unit :=
  (KTree.node [0,2,6,240] () (KTree.node [0,2,6,122] () (KTree.node [0,2,6,72] () (KTree.node [0,2,6,42] () (KTree.node [0,2,6,28] () (KTree.node [0,2,6,22] () (KTree.node [0,2,6,18] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,24] () KTree.leaf KTree.leaf)) (KTree.node [0,2,6,32] () (KTree.node [0,2,6,30] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,36] () KTree.leaf KTree.leaf))) (KTree.node [0,2,6,60] () (KTree.node [0,2,6,52] () (KTree.node [0,2,6,48] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,54] () KTree.leaf KTree.leaf)) (KTree.node [0,2,6,66] () (KTree.node [0,2,6,62] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,6,96] () (KTree.node [0,2,6,84] () (KTree.node [0,2,6,80] () (KTree.node [0,2,6,78] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,82] () KTree.leaf KTree.leaf)) (KTree.node [0,2,6,92] () (KTree.node [0,2,6,90] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,6,112] () (KTree.node [0,2,6,106] () (KTree.node [0,2,6,102] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,108] () KTree.leaf KTree.leaf)) (KTree.node [0,2,6,120] () (KTree.node [0,2,6,114] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,6,182] () (KTree.node [0,2,6,156] () (KTree.node [0,2,6,142] () (KTree.node [0,2,6,132] () (KTree.node [0,2,6,126] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,138] () KTree.leaf KTree.leaf)) (KTree.node [0,2,6,150] () (KTree.node [0,2,6,144] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,152] () KTree.leaf KTree.leaf))) (KTree.node [0,2,6,172] () (KTree.node [0,2,6,162] () (KTree.node [0,2,6,158] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,168] () KTree.leaf KTree.leaf)) (KTree.node [0,2,6,180] () (KTree.node [0,2,6,174] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,6,212] () (KTree.node [0,2,6,202] () (KTree.node [0,2,6,186] () (KTree.node [0,2,6,184] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,192] () KTree.leaf KTree.leaf)) (KTree.node [0,2,6,210] () (KTree.node [0,2,6,204] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,6,232] () (KTree.node [0,2,6,222] () (KTree.node [0,2,6,216] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,228] () KTree.leaf KTree.leaf)) (KTree.node [0,2,6,236] () (KTree.node [0,2,6,234] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,6,354] () (KTree.node [0,2,6,302] () (KTree.node [0,2,6,272] () (KTree.node [0,2,6,258] () (KTree.node [0,2,6,246] () (KTree.node [0,2,6,242] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,252] () KTree.leaf KTree.leaf)) (KTree.node [0,2,6,264] () (KTree.node [0,2,6,262] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,270] () KTree.leaf KTree.leaf))) (KTree.node [0,2,6,292] () (KTree.node [0,2,6,282] () (KTree.node [0,2,6,276] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,288] () KTree.leaf KTree.leaf)) (KTree.node [0,2,6,300] () (KTree.node [0,2,6,294] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,6,330] () (KTree.node [0,2,6,318] () (KTree.node [0,2,6,312] () (KTree.node [0,2,6,306] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,314] () KTree.leaf KTree.leaf)) (KTree.node [0,2,6,324] () (KTree.node [0,2,6,322] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,6,342] () (KTree.node [0,2,6,336] () (KTree.node [0,2,6,332] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,340] () KTree.leaf KTree.leaf)) (KTree.node [0,2,6,352] () (KTree.node [0,2,6,348] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,8,56] () (KTree.node [0,2,8,30] () (KTree.node [0,2,6,372] () (KTree.node [0,2,6,362] () (KTree.node [0,2,6,360] () KTree.leaf KTree.leaf) (KTree.node [0,2,6,366] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,20] () (KTree.node [0,2,6,378] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,26] () KTree.leaf KTree.leaf))) (KTree.node [0,2,8,44] () (KTree.node [0,2,8,38] () (KTree.node [0,2,8,32] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,40] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,52] () (KTree.node [0,2,8,50] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,8,80] () (KTree.node [0,2,8,70] () (KTree.node [0,2,8,62] () (KTree.node [0,2,8,60] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,68] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,78] () (KTree.node [0,2,8,74] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,8,100] () (KTree.node [0,2,8,90] () (KTree.node [0,2,8,86] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,92] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,110] () (KTree.node [0,2,8,104] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_1 : KTree Unit :=
  (KTree.node [0,2,8,350] () (KTree.node [0,2,8,236] () (KTree.node [0,2,8,176] () (KTree.node [0,2,8,150] () (KTree.node [0,2,8,130] () (KTree.node [0,2,8,122] () (KTree.node [0,2,8,120] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,128] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,140] () (KTree.node [0,2,8,134] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,146] () KTree.leaf KTree.leaf))) (KTree.node [0,2,8,160] () (KTree.node [0,2,8,156] () (KTree.node [0,2,8,152] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,158] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,170] () (KTree.node [0,2,8,164] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,8,210] () (KTree.node [0,2,8,190] () (KTree.node [0,2,8,182] () (KTree.node [0,2,8,180] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,188] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,208] () (KTree.node [0,2,8,206] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,8,224] () (KTree.node [0,2,8,218] () (KTree.node [0,2,8,212] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,220] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,234] () (KTree.node [0,2,8,230] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,8,296] () (KTree.node [0,2,8,270] () (KTree.node [0,2,8,250] () (KTree.node [0,2,8,242] () (KTree.node [0,2,8,240] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,248] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,260] () (KTree.node [0,2,8,254] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,266] () KTree.leaf KTree.leaf))) (KTree.node [0,2,8,284] () (KTree.node [0,2,8,278] () (KTree.node [0,2,8,272] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,280] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,290] () (KTree.node [0,2,8,286] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,8,320] () (KTree.node [0,2,8,310] () (KTree.node [0,2,8,302] () (KTree.node [0,2,8,300] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,308] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,314] () (KTree.node [0,2,8,312] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,8,338] () (KTree.node [0,2,8,330] () (KTree.node [0,2,8,326] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,332] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,344] () (KTree.node [0,2,8,340] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,10,128] () (KTree.node [0,2,10,62] () (KTree.node [0,2,10,32] () (KTree.node [0,2,8,364] () (KTree.node [0,2,8,360] () (KTree.node [0,2,8,356] () KTree.leaf KTree.leaf) (KTree.node [0,2,8,362] () KTree.leaf KTree.leaf)) (KTree.node [0,2,8,370] () (KTree.node [0,2,8,368] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,30] () KTree.leaf KTree.leaf))) (KTree.node [0,2,10,50] () (KTree.node [0,2,10,40] () (KTree.node [0,2,10,38] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,44] () KTree.leaf KTree.leaf)) (KTree.node [0,2,10,60] () (KTree.node [0,2,10,56] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,10,92] () (KTree.node [0,2,10,80] () (KTree.node [0,2,10,70] () (KTree.node [0,2,10,68] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,74] () KTree.leaf KTree.leaf)) (KTree.node [0,2,10,90] () (KTree.node [0,2,10,86] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,10,116] () (KTree.node [0,2,10,104] () (KTree.node [0,2,10,100] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,110] () KTree.leaf KTree.leaf)) (KTree.node [0,2,10,122] () (KTree.node [0,2,10,120] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,10,206] () (KTree.node [0,2,10,160] () (KTree.node [0,2,10,146] () (KTree.node [0,2,10,132] () (KTree.node [0,2,10,130] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,140] () KTree.leaf KTree.leaf)) (KTree.node [0,2,10,152] () (KTree.node [0,2,10,150] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,158] () KTree.leaf KTree.leaf))) (KTree.node [0,2,10,182] () (KTree.node [0,2,10,176] () (KTree.node [0,2,10,170] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,180] () KTree.leaf KTree.leaf)) (KTree.node [0,2,10,190] () (KTree.node [0,2,10,188] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,10,236] () (KTree.node [0,2,10,220] () (KTree.node [0,2,10,212] () (KTree.node [0,2,10,210] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,218] () KTree.leaf KTree.leaf)) (KTree.node [0,2,10,230] () (KTree.node [0,2,10,224] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,10,250] () (KTree.node [0,2,10,242] () (KTree.node [0,2,10,240] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,248] () KTree.leaf KTree.leaf)) (KTree.node [0,2,10,260] () (KTree.node [0,2,10,254] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_2 : KTree Unit :=
  (KTree.node [0,2,12,142] () (KTree.node [0,2,12,32] () (KTree.node [0,2,10,330] () (KTree.node [0,2,10,296] () (KTree.node [0,2,10,278] () (KTree.node [0,2,10,270] () (KTree.node [0,2,10,266] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,272] () KTree.leaf KTree.leaf)) (KTree.node [0,2,10,284] () (KTree.node [0,2,10,280] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,290] () KTree.leaf KTree.leaf))) (KTree.node [0,2,10,310] () (KTree.node [0,2,10,302] () (KTree.node [0,2,10,300] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,308] () KTree.leaf KTree.leaf)) (KTree.node [0,2,10,326] () (KTree.node [0,2,10,320] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,10,362] () (KTree.node [0,2,10,344] () (KTree.node [0,2,10,338] () (KTree.node [0,2,10,332] () KTree.leaf KTree.leaf) (KTree.node [0,2,10,340] () KTree.leaf KTree.leaf)) (KTree.node [0,2,10,356] () (KTree.node [0,2,10,350] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,12,26] () (KTree.node [0,2,10,374] () (KTree.node [0,2,10,370] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,18] () KTree.leaf KTree.leaf)) (KTree.node [0,2,12,30] () (KTree.node [0,2,12,28] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,12,92] () (KTree.node [0,2,12,66] () (KTree.node [0,2,12,52] () (KTree.node [0,2,12,42] () (KTree.node [0,2,12,36] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,48] () KTree.leaf KTree.leaf)) (KTree.node [0,2,12,60] () (KTree.node [0,2,12,54] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,62] () KTree.leaf KTree.leaf))) (KTree.node [0,2,12,82] () (KTree.node [0,2,12,78] () (KTree.node [0,2,12,72] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,80] () KTree.leaf KTree.leaf)) (KTree.node [0,2,12,90] () (KTree.node [0,2,12,84] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,12,114] () (KTree.node [0,2,12,106] () (KTree.node [0,2,12,102] () (KTree.node [0,2,12,96] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,104] () KTree.leaf KTree.leaf)) (KTree.node [0,2,12,112] () (KTree.node [0,2,12,108] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,12,130] () (KTree.node [0,2,12,122] () (KTree.node [0,2,12,120] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,126] () KTree.leaf KTree.leaf)) (KTree.node [0,2,12,138] () (KTree.node [0,2,12,132] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,12,262] () (KTree.node [0,2,12,210] () (KTree.node [0,2,12,174] () (KTree.node [0,2,12,158] () (KTree.node [0,2,12,150] () (KTree.node [0,2,12,144] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,152] () KTree.leaf KTree.leaf)) (KTree.node [0,2,12,168] () (KTree.node [0,2,12,162] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,172] () KTree.leaf KTree.leaf))) (KTree.node [0,2,12,186] () (KTree.node [0,2,12,182] () (KTree.node [0,2,12,180] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,184] () KTree.leaf KTree.leaf)) (KTree.node [0,2,12,204] () (KTree.node [0,2,12,192] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,12,236] () (KTree.node [0,2,12,228] () (KTree.node [0,2,12,216] () (KTree.node [0,2,12,212] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,222] () KTree.leaf KTree.leaf)) (KTree.node [0,2,12,234] () (KTree.node [0,2,12,232] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,12,252] () (KTree.node [0,2,12,242] () (KTree.node [0,2,12,240] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,246] () KTree.leaf KTree.leaf)) (KTree.node [0,2,12,260] () (KTree.node [0,2,12,258] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,12,330] () (KTree.node [0,2,12,302] () (KTree.node [0,2,12,276] () (KTree.node [0,2,12,270] () (KTree.node [0,2,12,264] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,272] () KTree.leaf KTree.leaf)) (KTree.node [0,2,12,288] () (KTree.node [0,2,12,282] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,300] () KTree.leaf KTree.leaf))) (KTree.node [0,2,12,318] () (KTree.node [0,2,12,312] () (KTree.node [0,2,12,306] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,314] () KTree.leaf KTree.leaf)) (KTree.node [0,2,12,324] () (KTree.node [0,2,12,322] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,12,352] () (KTree.node [0,2,12,340] () (KTree.node [0,2,12,336] () (KTree.node [0,2,12,332] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,338] () KTree.leaf KTree.leaf)) (KTree.node [0,2,12,348] () (KTree.node [0,2,12,342] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,12,366] () (KTree.node [0,2,12,360] () (KTree.node [0,2,12,354] () KTree.leaf KTree.leaf) (KTree.node [0,2,12,362] () KTree.leaf KTree.leaf)) (KTree.node [0,2,14,20] () (KTree.node [0,2,12,372] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_3 : KTree Unit :=
  (KTree.node [0,2,14,286] () (KTree.node [0,2,14,160] () (KTree.node [0,2,14,104] () (KTree.node [0,2,14,68] () (KTree.node [0,2,14,50] () (KTree.node [0,2,14,38] () (KTree.node [0,2,14,32] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,44] () KTree.leaf KTree.leaf)) (KTree.node [0,2,14,60] () (KTree.node [0,2,14,52] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,62] () KTree.leaf KTree.leaf))) (KTree.node [0,2,14,86] () (KTree.node [0,2,14,78] () (KTree.node [0,2,14,74] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,80] () KTree.leaf KTree.leaf)) (KTree.node [0,2,14,92] () (KTree.node [0,2,14,90] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,14,134] () (KTree.node [0,2,14,122] () (KTree.node [0,2,14,116] () (KTree.node [0,2,14,110] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,120] () KTree.leaf KTree.leaf)) (KTree.node [0,2,14,130] () (KTree.node [0,2,14,128] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,14,152] () (KTree.node [0,2,14,146] () (KTree.node [0,2,14,140] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,150] () KTree.leaf KTree.leaf)) (KTree.node [0,2,14,158] () (KTree.node [0,2,14,156] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,14,230] () (KTree.node [0,2,14,206] () (KTree.node [0,2,14,180] () (KTree.node [0,2,14,170] () (KTree.node [0,2,14,164] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,176] () KTree.leaf KTree.leaf)) (KTree.node [0,2,14,190] () (KTree.node [0,2,14,182] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,200] () KTree.leaf KTree.leaf))) (KTree.node [0,2,14,218] () (KTree.node [0,2,14,210] () (KTree.node [0,2,14,208] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,212] () KTree.leaf KTree.leaf)) (KTree.node [0,2,14,224] () (KTree.node [0,2,14,220] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,14,254] () (KTree.node [0,2,14,242] () (KTree.node [0,2,14,236] () (KTree.node [0,2,14,234] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,240] () KTree.leaf KTree.leaf)) (KTree.node [0,2,14,250] () (KTree.node [0,2,14,248] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,14,278] () (KTree.node [0,2,14,266] () (KTree.node [0,2,14,260] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,272] () KTree.leaf KTree.leaf)) (KTree.node [0,2,14,284] () (KTree.node [0,2,14,280] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,18,90] () (KTree.node [0,2,14,360] () (KTree.node [0,2,14,330] () (KTree.node [0,2,14,308] () (KTree.node [0,2,14,300] () (KTree.node [0,2,14,290] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,302] () KTree.leaf KTree.leaf)) (KTree.node [0,2,14,314] () (KTree.node [0,2,14,312] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,326] () KTree.leaf KTree.leaf))) (KTree.node [0,2,14,344] () (KTree.node [0,2,14,338] () (KTree.node [0,2,14,332] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,340] () KTree.leaf KTree.leaf)) (KTree.node [0,2,14,356] () (KTree.node [0,2,14,350] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,18,32] () (KTree.node [0,2,18,24] () (KTree.node [0,2,14,368] () (KTree.node [0,2,14,364] () KTree.leaf KTree.leaf) (KTree.node [0,2,14,370] () KTree.leaf KTree.leaf)) (KTree.node [0,2,18,30] () (KTree.node [0,2,18,28] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,18,72] () (KTree.node [0,2,18,48] () (KTree.node [0,2,18,42] () KTree.leaf KTree.leaf) (KTree.node [0,2,18,54] () KTree.leaf KTree.leaf)) (KTree.node [0,2,18,84] () (KTree.node [0,2,18,78] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,18,156] () (KTree.node [0,2,18,122] () (KTree.node [0,2,18,106] () (KTree.node [0,2,18,96] () (KTree.node [0,2,18,92] () KTree.leaf KTree.leaf) (KTree.node [0,2,18,102] () KTree.leaf KTree.leaf)) (KTree.node [0,2,18,112] () (KTree.node [0,2,18,108] () KTree.leaf KTree.leaf) (KTree.node [0,2,18,120] () KTree.leaf KTree.leaf))) (KTree.node [0,2,18,144] () (KTree.node [0,2,18,132] () (KTree.node [0,2,18,126] () KTree.leaf KTree.leaf) (KTree.node [0,2,18,138] () KTree.leaf KTree.leaf)) (KTree.node [0,2,18,152] () (KTree.node [0,2,18,150] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,18,182] () (KTree.node [0,2,18,172] () (KTree.node [0,2,18,162] () (KTree.node [0,2,18,158] () KTree.leaf KTree.leaf) (KTree.node [0,2,18,168] () KTree.leaf KTree.leaf)) (KTree.node [0,2,18,180] () (KTree.node [0,2,18,174] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,18,202] () (KTree.node [0,2,18,186] () (KTree.node [0,2,18,184] () KTree.leaf KTree.leaf) (KTree.node [0,2,18,192] () KTree.leaf KTree.leaf)) (KTree.node [0,2,18,212] () (KTree.node [0,2,18,210] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_4 : KTree Unit :=
  (KTree.node [0,2,20,164] () (KTree.node [0,2,18,366] () (KTree.node [0,2,18,288] () (KTree.node [0,2,18,246] () (KTree.node [0,2,18,234] () (KTree.node [0,2,18,228] () (KTree.node [0,2,18,222] () KTree.leaf KTree.leaf) (KTree.node [0,2,18,232] () KTree.leaf KTree.leaf)) (KTree.node [0,2,18,240] () (KTree.node [0,2,18,236] () KTree.leaf KTree.leaf) (KTree.node [0,2,18,242] () KTree.leaf KTree.leaf))) (KTree.node [0,2,18,270] () (KTree.node [0,2,18,258] () (KTree.node [0,2,18,252] () KTree.leaf KTree.leaf) (KTree.node [0,2,18,262] () KTree.leaf KTree.leaf)) (KTree.node [0,2,18,282] () (KTree.node [0,2,18,276] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,18,330] () (KTree.node [0,2,18,314] () (KTree.node [0,2,18,302] () (KTree.node [0,2,18,300] () KTree.leaf KTree.leaf) (KTree.node [0,2,18,306] () KTree.leaf KTree.leaf)) (KTree.node [0,2,18,324] () (KTree.node [0,2,18,318] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,18,352] () (KTree.node [0,2,18,342] () (KTree.node [0,2,18,332] () KTree.leaf KTree.leaf) (KTree.node [0,2,18,348] () KTree.leaf KTree.leaf)) (KTree.node [0,2,18,362] () (KTree.node [0,2,18,354] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,20,92] () (KTree.node [0,2,20,60] () (KTree.node [0,2,20,44] () (KTree.node [0,2,20,30] () (KTree.node [0,2,20,26] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,32] () KTree.leaf KTree.leaf)) (KTree.node [0,2,20,52] () (KTree.node [0,2,20,50] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,54] () KTree.leaf KTree.leaf))) (KTree.node [0,2,20,80] () (KTree.node [0,2,20,68] () (KTree.node [0,2,20,62] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,78] () KTree.leaf KTree.leaf)) (KTree.node [0,2,20,90] () (KTree.node [0,2,20,86] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,20,130] () (KTree.node [0,2,20,120] () (KTree.node [0,2,20,110] () (KTree.node [0,2,20,104] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,116] () KTree.leaf KTree.leaf)) (KTree.node [0,2,20,128] () (KTree.node [0,2,20,122] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,20,150] () (KTree.node [0,2,20,134] () (KTree.node [0,2,20,132] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,140] () KTree.leaf KTree.leaf)) (KTree.node [0,2,20,160] () (KTree.node [0,2,20,158] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,20,284] () (KTree.node [0,2,20,234] () (KTree.node [0,2,20,208] () (KTree.node [0,2,20,182] () (KTree.node [0,2,20,176] () (KTree.node [0,2,20,170] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,180] () KTree.leaf KTree.leaf)) (KTree.node [0,2,20,190] () (KTree.node [0,2,20,188] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,200] () KTree.leaf KTree.leaf))) (KTree.node [0,2,20,220] () (KTree.node [0,2,20,212] () (KTree.node [0,2,20,210] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,218] () KTree.leaf KTree.leaf)) (KTree.node [0,2,20,230] () (KTree.node [0,2,20,224] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,20,260] () (KTree.node [0,2,20,248] () (KTree.node [0,2,20,240] () (KTree.node [0,2,20,236] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,242] () KTree.leaf KTree.leaf)) (KTree.node [0,2,20,254] () (KTree.node [0,2,20,250] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,20,272] () (KTree.node [0,2,20,266] () (KTree.node [0,2,20,262] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,270] () KTree.leaf KTree.leaf)) (KTree.node [0,2,20,280] () (KTree.node [0,2,20,278] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,20,356] () (KTree.node [0,2,20,320] () (KTree.node [0,2,20,300] () (KTree.node [0,2,20,290] () (KTree.node [0,2,20,288] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,296] () KTree.leaf KTree.leaf)) (KTree.node [0,2,20,310] () (KTree.node [0,2,20,302] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,312] () KTree.leaf KTree.leaf))) (KTree.node [0,2,20,340] () (KTree.node [0,2,20,332] () (KTree.node [0,2,20,326] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,338] () KTree.leaf KTree.leaf)) (KTree.node [0,2,20,350] () (KTree.node [0,2,20,344] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,22,36] () (KTree.node [0,2,20,366] () (KTree.node [0,2,20,362] () (KTree.node [0,2,20,360] () KTree.leaf KTree.leaf) (KTree.node [0,2,20,364] () KTree.leaf KTree.leaf)) (KTree.node [0,2,22,32] () (KTree.node [0,2,22,30] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,22,60] () (KTree.node [0,2,22,52] () (KTree.node [0,2,22,48] () KTree.leaf KTree.leaf) (KTree.node [0,2,22,54] () KTree.leaf KTree.leaf)) (KTree.node [0,2,22,72] () (KTree.node [0,2,22,62] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_5 : KTree Unit :=
  (KTree.node [0,2,24,84] () (KTree.node [0,2,22,264] () (KTree.node [0,2,22,168] () (KTree.node [0,2,22,126] () (KTree.node [0,2,22,108] () (KTree.node [0,2,22,90] () (KTree.node [0,2,22,82] () KTree.leaf KTree.leaf) (KTree.node [0,2,22,102] () KTree.leaf KTree.leaf)) (KTree.node [0,2,22,120] () (KTree.node [0,2,22,112] () KTree.leaf KTree.leaf) (KTree.node [0,2,22,122] () KTree.leaf KTree.leaf))) (KTree.node [0,2,22,150] () (KTree.node [0,2,22,142] () (KTree.node [0,2,22,130] () KTree.leaf KTree.leaf) (KTree.node [0,2,22,144] () KTree.leaf KTree.leaf)) (KTree.node [0,2,22,162] () (KTree.node [0,2,22,152] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,22,212] () (KTree.node [0,2,22,202] () (KTree.node [0,2,22,180] () (KTree.node [0,2,22,172] () KTree.leaf KTree.leaf) (KTree.node [0,2,22,182] () KTree.leaf KTree.leaf)) (KTree.node [0,2,22,210] () (KTree.node [0,2,22,204] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,22,234] () (KTree.node [0,2,22,222] () (KTree.node [0,2,22,216] () KTree.leaf KTree.leaf) (KTree.node [0,2,22,232] () KTree.leaf KTree.leaf)) (KTree.node [0,2,22,262] () (KTree.node [0,2,22,252] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,22,360] () (KTree.node [0,2,22,312] () (KTree.node [0,2,22,282] () (KTree.node [0,2,22,272] () (KTree.node [0,2,22,270] () KTree.leaf KTree.leaf) (KTree.node [0,2,22,276] () KTree.leaf KTree.leaf)) (KTree.node [0,2,22,300] () (KTree.node [0,2,22,288] () KTree.leaf KTree.leaf) (KTree.node [0,2,22,306] () KTree.leaf KTree.leaf))) (KTree.node [0,2,22,348] () (KTree.node [0,2,22,332] () (KTree.node [0,2,22,322] () KTree.leaf KTree.leaf) (KTree.node [0,2,22,342] () KTree.leaf KTree.leaf)) (KTree.node [0,2,22,354] () (KTree.node [0,2,22,352] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,24,60] () (KTree.node [0,2,24,42] () (KTree.node [0,2,24,30] () (KTree.node [0,2,22,362] () KTree.leaf KTree.leaf) (KTree.node [0,2,24,36] () KTree.leaf KTree.leaf)) (KTree.node [0,2,24,54] () (KTree.node [0,2,24,52] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,24,78] () (KTree.node [0,2,24,66] () (KTree.node [0,2,24,62] () KTree.leaf KTree.leaf) (KTree.node [0,2,24,72] () KTree.leaf KTree.leaf)) (KTree.node [0,2,24,82] () (KTree.node [0,2,24,80] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,24,252] () (KTree.node [0,2,24,174] () (KTree.node [0,2,24,126] () (KTree.node [0,2,24,106] () (KTree.node [0,2,24,96] () (KTree.node [0,2,24,92] () KTree.leaf KTree.leaf) (KTree.node [0,2,24,102] () KTree.leaf KTree.leaf)) (KTree.node [0,2,24,114] () (KTree.node [0,2,24,108] () KTree.leaf KTree.leaf) (KTree.node [0,2,24,120] () KTree.leaf KTree.leaf))) (KTree.node [0,2,24,152] () (KTree.node [0,2,24,138] () (KTree.node [0,2,24,132] () KTree.leaf KTree.leaf) (KTree.node [0,2,24,144] () KTree.leaf KTree.leaf)) (KTree.node [0,2,24,168] () (KTree.node [0,2,24,162] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,24,210] () (KTree.node [0,2,24,192] () (KTree.node [0,2,24,182] () (KTree.node [0,2,24,180] () KTree.leaf KTree.leaf) (KTree.node [0,2,24,184] () KTree.leaf KTree.leaf)) (KTree.node [0,2,24,204] () (KTree.node [0,2,24,202] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,24,236] () (KTree.node [0,2,24,232] () (KTree.node [0,2,24,212] () KTree.leaf KTree.leaf) (KTree.node [0,2,24,234] () KTree.leaf KTree.leaf)) (KTree.node [0,2,24,242] () (KTree.node [0,2,24,240] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,24,332] () (KTree.node [0,2,24,302] () (KTree.node [0,2,24,270] () (KTree.node [0,2,24,262] () (KTree.node [0,2,24,258] () KTree.leaf KTree.leaf) (KTree.node [0,2,24,264] () KTree.leaf KTree.leaf)) (KTree.node [0,2,24,276] () (KTree.node [0,2,24,272] () KTree.leaf KTree.leaf) (KTree.node [0,2,24,288] () KTree.leaf KTree.leaf))) (KTree.node [0,2,24,318] () (KTree.node [0,2,24,312] () (KTree.node [0,2,24,306] () KTree.leaf KTree.leaf) (KTree.node [0,2,24,314] () KTree.leaf KTree.leaf)) (KTree.node [0,2,24,330] () (KTree.node [0,2,24,324] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,26,32] () (KTree.node [0,2,24,354] () (KTree.node [0,2,24,342] () (KTree.node [0,2,24,340] () KTree.leaf KTree.leaf) (KTree.node [0,2,24,352] () KTree.leaf KTree.leaf)) (KTree.node [0,2,24,362] () (KTree.node [0,2,24,360] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,26,44] () (KTree.node [0,2,26,40] () (KTree.node [0,2,26,38] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,42] () KTree.leaf KTree.leaf)) (KTree.node [0,2,26,62] () (KTree.node [0,2,26,60] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_6 : KTree Unit :=
  (KTree.node [0,2,26,320] () (KTree.node [0,2,26,190] () (KTree.node [0,2,26,132] () (KTree.node [0,2,26,102] () (KTree.node [0,2,26,80] () (KTree.node [0,2,26,74] () (KTree.node [0,2,26,70] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,78] () KTree.leaf KTree.leaf)) (KTree.node [0,2,26,90] () (KTree.node [0,2,26,86] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,92] () KTree.leaf KTree.leaf))) (KTree.node [0,2,26,120] () (KTree.node [0,2,26,110] () (KTree.node [0,2,26,104] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,116] () KTree.leaf KTree.leaf)) (KTree.node [0,2,26,130] () (KTree.node [0,2,26,128] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,26,162] () (KTree.node [0,2,26,152] () (KTree.node [0,2,26,140] () (KTree.node [0,2,26,134] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,150] () KTree.leaf KTree.leaf)) (KTree.node [0,2,26,158] () (KTree.node [0,2,26,156] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,26,180] () (KTree.node [0,2,26,170] () (KTree.node [0,2,26,164] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,176] () KTree.leaf KTree.leaf)) (KTree.node [0,2,26,188] () (KTree.node [0,2,26,182] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,26,260] () (KTree.node [0,2,26,224] () (KTree.node [0,2,26,210] () (KTree.node [0,2,26,200] () (KTree.node [0,2,26,192] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,206] () KTree.leaf KTree.leaf)) (KTree.node [0,2,26,220] () (KTree.node [0,2,26,218] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,222] () KTree.leaf KTree.leaf))) (KTree.node [0,2,26,242] () (KTree.node [0,2,26,234] () (KTree.node [0,2,26,230] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,236] () KTree.leaf KTree.leaf)) (KTree.node [0,2,26,254] () (KTree.node [0,2,26,252] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,26,290] () (KTree.node [0,2,26,280] () (KTree.node [0,2,26,266] () (KTree.node [0,2,26,262] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,278] () KTree.leaf KTree.leaf)) (KTree.node [0,2,26,286] () (KTree.node [0,2,26,284] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,26,310] () (KTree.node [0,2,26,300] () (KTree.node [0,2,26,296] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,308] () KTree.leaf KTree.leaf)) (KTree.node [0,2,26,314] () (KTree.node [0,2,26,312] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,28,184] () (KTree.node [0,2,28,80] () (KTree.node [0,2,26,356] () (KTree.node [0,2,26,340] () (KTree.node [0,2,26,330] () (KTree.node [0,2,26,326] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,338] () KTree.leaf KTree.leaf)) (KTree.node [0,2,26,344] () (KTree.node [0,2,26,342] () KTree.leaf KTree.leaf) (KTree.node [0,2,26,350] () KTree.leaf KTree.leaf))) (KTree.node [0,2,28,60] () (KTree.node [0,2,28,36] () (KTree.node [0,2,26,360] () KTree.leaf KTree.leaf) (KTree.node [0,2,28,48] () KTree.leaf KTree.leaf)) (KTree.node [0,2,28,78] () (KTree.node [0,2,28,72] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,28,126] () (KTree.node [0,2,28,106] () (KTree.node [0,2,28,96] () (KTree.node [0,2,28,90] () KTree.leaf KTree.leaf) (KTree.node [0,2,28,102] () KTree.leaf KTree.leaf)) (KTree.node [0,2,28,120] () (KTree.node [0,2,28,108] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,28,158] () (KTree.node [0,2,28,132] () (KTree.node [0,2,28,130] () KTree.leaf KTree.leaf) (KTree.node [0,2,28,156] () KTree.leaf KTree.leaf)) (KTree.node [0,2,28,180] () (KTree.node [0,2,28,162] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,30,74] () (KTree.node [0,2,30,50] () (KTree.node [0,2,30,36] () (KTree.node [0,2,28,192] () (KTree.node [0,2,28,186] () KTree.leaf KTree.leaf) (KTree.node [0,2,28,276] () KTree.leaf KTree.leaf)) (KTree.node [0,2,30,42] () (KTree.node [0,2,30,38] () KTree.leaf KTree.leaf) (KTree.node [0,2,30,48] () KTree.leaf KTree.leaf))) (KTree.node [0,2,30,66] () (KTree.node [0,2,30,54] () (KTree.node [0,2,30,52] () KTree.leaf KTree.leaf) (KTree.node [0,2,30,62] () KTree.leaf KTree.leaf)) (KTree.node [0,2,30,72] () (KTree.node [0,2,30,70] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,30,106] () (KTree.node [0,2,30,92] () (KTree.node [0,2,30,80] () (KTree.node [0,2,30,78] () KTree.leaf KTree.leaf) (KTree.node [0,2,30,90] () KTree.leaf KTree.leaf)) (KTree.node [0,2,30,104] () (KTree.node [0,2,30,102] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,30,126] () (KTree.node [0,2,30,120] () (KTree.node [0,2,30,116] () KTree.leaf KTree.leaf) (KTree.node [0,2,30,122] () KTree.leaf KTree.leaf)) (KTree.node [0,2,30,130] () (KTree.node [0,2,30,128] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_7 : KTree Unit :=
  (KTree.node [0,2,32,174] () (KTree.node [0,2,32,60] () (KTree.node [0,2,30,234] () (KTree.node [0,2,30,180] () (KTree.node [0,2,30,158] () (KTree.node [0,2,30,152] () (KTree.node [0,2,30,150] () KTree.leaf KTree.leaf) (KTree.node [0,2,30,156] () KTree.leaf KTree.leaf)) (KTree.node [0,2,30,174] () (KTree.node [0,2,30,172] () KTree.leaf KTree.leaf) (KTree.node [0,2,30,176] () KTree.leaf KTree.leaf))) (KTree.node [0,2,30,206] () (KTree.node [0,2,30,200] () (KTree.node [0,2,30,182] () KTree.leaf KTree.leaf) (KTree.node [0,2,30,202] () KTree.leaf KTree.leaf)) (KTree.node [0,2,30,230] () (KTree.node [0,2,30,228] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,30,312] () (KTree.node [0,2,30,262] () (KTree.node [0,2,30,258] () (KTree.node [0,2,30,236] () KTree.leaf KTree.leaf) (KTree.node [0,2,30,260] () KTree.leaf KTree.leaf)) (KTree.node [0,2,30,288] () (KTree.node [0,2,30,284] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,32,50] () (KTree.node [0,2,32,42] () (KTree.node [0,2,30,340] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,44] () KTree.leaf KTree.leaf)) (KTree.node [0,2,32,54] () (KTree.node [0,2,32,52] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,32,122] () (KTree.node [0,2,32,86] () (KTree.node [0,2,32,78] () (KTree.node [0,2,32,72] () (KTree.node [0,2,32,66] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,74] () KTree.leaf KTree.leaf)) (KTree.node [0,2,32,82] () (KTree.node [0,2,32,80] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,84] () KTree.leaf KTree.leaf))) (KTree.node [0,2,32,112] () (KTree.node [0,2,32,104] () (KTree.node [0,2,32,92] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,110] () KTree.leaf KTree.leaf)) (KTree.node [0,2,32,120] () (KTree.node [0,2,32,114] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,32,152] () (KTree.node [0,2,32,138] () (KTree.node [0,2,32,130] () (KTree.node [0,2,32,126] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,132] () KTree.leaf KTree.leaf)) (KTree.node [0,2,32,150] () (KTree.node [0,2,32,140] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,32,168] () (KTree.node [0,2,32,162] () (KTree.node [0,2,32,158] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,164] () KTree.leaf KTree.leaf)) (KTree.node [0,2,32,172] () (KTree.node [0,2,32,170] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,32,278] () (KTree.node [0,2,32,228] () (KTree.node [0,2,32,204] () (KTree.node [0,2,32,188] () (KTree.node [0,2,32,180] () (KTree.node [0,2,32,176] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,182] () KTree.leaf KTree.leaf)) (KTree.node [0,2,32,200] () (KTree.node [0,2,32,190] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,202] () KTree.leaf KTree.leaf))) (KTree.node [0,2,32,218] () (KTree.node [0,2,32,208] () (KTree.node [0,2,32,206] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,210] () KTree.leaf KTree.leaf)) (KTree.node [0,2,32,222] () (KTree.node [0,2,32,220] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,32,254] () (KTree.node [0,2,32,240] () (KTree.node [0,2,32,234] () (KTree.node [0,2,32,232] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,236] () KTree.leaf KTree.leaf)) (KTree.node [0,2,32,252] () (KTree.node [0,2,32,242] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,32,270] () (KTree.node [0,2,32,260] () (KTree.node [0,2,32,258] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,266] () KTree.leaf KTree.leaf)) (KTree.node [0,2,32,276] () (KTree.node [0,2,32,272] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,32,338] () (KTree.node [0,2,32,308] () (KTree.node [0,2,32,290] () (KTree.node [0,2,32,282] () (KTree.node [0,2,32,280] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,284] () KTree.leaf KTree.leaf)) (KTree.node [0,2,32,302] () (KTree.node [0,2,32,296] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,32,318] () (KTree.node [0,2,32,312] () (KTree.node [0,2,32,310] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,314] () KTree.leaf KTree.leaf)) (KTree.node [0,2,32,330] () (KTree.node [0,2,32,324] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,36,48] () (KTree.node [0,2,32,348] () (KTree.node [0,2,32,342] () (KTree.node [0,2,32,340] () KTree.leaf KTree.leaf) (KTree.node [0,2,32,344] () KTree.leaf KTree.leaf)) (KTree.node [0,2,36,42] () (KTree.node [0,2,32,350] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,36,80] () (KTree.node [0,2,36,66] () (KTree.node [0,2,36,60] () KTree.leaf KTree.leaf) (KTree.node [0,2,36,78] () KTree.leaf KTree.leaf)) (KTree.node [0,2,36,84] () (KTree.node [0,2,36,82] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_8 : KTree Unit :=
  (KTree.node [0,2,38,206] () (KTree.node [0,2,36,276] () (KTree.node [0,2,36,192] () (KTree.node [0,2,36,152] () (KTree.node [0,2,36,112] () (KTree.node [0,2,36,96] () (KTree.node [0,2,36,92] () KTree.leaf KTree.leaf) (KTree.node [0,2,36,102] () KTree.leaf KTree.leaf)) (KTree.node [0,2,36,132] () (KTree.node [0,2,36,114] () KTree.leaf KTree.leaf) (KTree.node [0,2,36,150] () KTree.leaf KTree.leaf))) (KTree.node [0,2,36,182] () (KTree.node [0,2,36,162] () (KTree.node [0,2,36,158] () KTree.leaf KTree.leaf) (KTree.node [0,2,36,168] () KTree.leaf KTree.leaf)) (KTree.node [0,2,36,186] () (KTree.node [0,2,36,184] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,36,234] () (KTree.node [0,2,36,216] () (KTree.node [0,2,36,210] () (KTree.node [0,2,36,202] () KTree.leaf KTree.leaf) (KTree.node [0,2,36,212] () KTree.leaf KTree.leaf)) (KTree.node [0,2,36,232] () (KTree.node [0,2,36,228] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,36,258] () (KTree.node [0,2,36,242] () (KTree.node [0,2,36,236] () KTree.leaf KTree.leaf) (KTree.node [0,2,36,252] () KTree.leaf KTree.leaf)) (KTree.node [0,2,36,264] () (KTree.node [0,2,36,262] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,38,90] () (KTree.node [0,2,36,348] () (KTree.node [0,2,36,312] () (KTree.node [0,2,36,288] () (KTree.node [0,2,36,282] () KTree.leaf KTree.leaf) (KTree.node [0,2,36,300] () KTree.leaf KTree.leaf)) (KTree.node [0,2,36,330] () (KTree.node [0,2,36,314] () KTree.leaf KTree.leaf) (KTree.node [0,2,36,332] () KTree.leaf KTree.leaf))) (KTree.node [0,2,38,68] () (KTree.node [0,2,38,52] () (KTree.node [0,2,38,50] () KTree.leaf KTree.leaf) (KTree.node [0,2,38,62] () KTree.leaf KTree.leaf)) (KTree.node [0,2,38,80] () (KTree.node [0,2,38,78] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,38,150] () (KTree.node [0,2,38,128] () (KTree.node [0,2,38,110] () (KTree.node [0,2,38,92] () KTree.leaf KTree.leaf) (KTree.node [0,2,38,116] () KTree.leaf KTree.leaf)) (KTree.node [0,2,38,140] () (KTree.node [0,2,38,130] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,38,170] () (KTree.node [0,2,38,160] () (KTree.node [0,2,38,158] () KTree.leaf KTree.leaf) (KTree.node [0,2,38,164] () KTree.leaf KTree.leaf)) (KTree.node [0,2,38,188] () (KTree.node [0,2,38,182] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,40,132] () (KTree.node [0,2,38,290] () (KTree.node [0,2,38,240] () (KTree.node [0,2,38,224] () (KTree.node [0,2,38,212] () (KTree.node [0,2,38,208] () KTree.leaf KTree.leaf) (KTree.node [0,2,38,220] () KTree.leaf KTree.leaf)) (KTree.node [0,2,38,234] () (KTree.node [0,2,38,230] () KTree.leaf KTree.leaf) (KTree.node [0,2,38,236] () KTree.leaf KTree.leaf))) (KTree.node [0,2,38,272] () (KTree.node [0,2,38,254] () (KTree.node [0,2,38,242] () KTree.leaf KTree.leaf) (KTree.node [0,2,38,260] () KTree.leaf KTree.leaf)) (KTree.node [0,2,38,280] () (KTree.node [0,2,38,278] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,40,60] () (KTree.node [0,2,38,320] () (KTree.node [0,2,38,308] () (KTree.node [0,2,38,300] () KTree.leaf KTree.leaf) (KTree.node [0,2,38,312] () KTree.leaf KTree.leaf)) (KTree.node [0,2,38,338] () (KTree.node [0,2,38,326] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,40,110] () (KTree.node [0,2,40,92] () (KTree.node [0,2,40,70] () KTree.leaf KTree.leaf) (KTree.node [0,2,40,104] () KTree.leaf KTree.leaf)) (KTree.node [0,2,40,130] () (KTree.node [0,2,40,120] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,40,260] () (KTree.node [0,2,40,190] () (KTree.node [0,2,40,160] () (KTree.node [0,2,40,150] () (KTree.node [0,2,40,140] () KTree.leaf KTree.leaf) (KTree.node [0,2,40,158] () KTree.leaf KTree.leaf)) (KTree.node [0,2,40,176] () (KTree.node [0,2,40,170] () KTree.leaf KTree.leaf) (KTree.node [0,2,40,180] () KTree.leaf KTree.leaf))) (KTree.node [0,2,40,218] () (KTree.node [0,2,40,206] () (KTree.node [0,2,40,200] () KTree.leaf KTree.leaf) (KTree.node [0,2,40,210] () KTree.leaf KTree.leaf)) (KTree.node [0,2,40,236] () (KTree.node [0,2,40,224] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,40,302] () (KTree.node [0,2,40,284] () (KTree.node [0,2,40,272] () (KTree.node [0,2,40,262] () KTree.leaf KTree.leaf) (KTree.node [0,2,40,280] () KTree.leaf KTree.leaf)) (KTree.node [0,2,40,300] () (KTree.node [0,2,40,290] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,40,338] () (KTree.node [0,2,40,330] () (KTree.node [0,2,40,320] () KTree.leaf KTree.leaf) (KTree.node [0,2,40,332] () KTree.leaf KTree.leaf)) (KTree.node [0,2,42,52] () (KTree.node [0,2,40,340] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_9 : KTree Unit :=
  (KTree.node [0,2,44,78] () (KTree.node [0,2,42,192] () (KTree.node [0,2,42,120] () (KTree.node [0,2,42,92] () (KTree.node [0,2,42,72] () (KTree.node [0,2,42,62] () (KTree.node [0,2,42,60] () KTree.leaf KTree.leaf) (KTree.node [0,2,42,66] () KTree.leaf KTree.leaf)) (KTree.node [0,2,42,80] () (KTree.node [0,2,42,78] () KTree.leaf KTree.leaf) (KTree.node [0,2,42,90] () KTree.leaf KTree.leaf))) (KTree.node [0,2,42,108] () (KTree.node [0,2,42,102] () (KTree.node [0,2,42,96] () KTree.leaf KTree.leaf) (KTree.node [0,2,42,104] () KTree.leaf KTree.leaf)) (KTree.node [0,2,42,114] () (KTree.node [0,2,42,112] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,42,168] () (KTree.node [0,2,42,138] () (KTree.node [0,2,42,130] () (KTree.node [0,2,42,126] () KTree.leaf KTree.leaf) (KTree.node [0,2,42,132] () KTree.leaf KTree.leaf)) (KTree.node [0,2,42,162] () (KTree.node [0,2,42,152] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,42,182] () (KTree.node [0,2,42,174] () (KTree.node [0,2,42,172] () KTree.leaf KTree.leaf) (KTree.node [0,2,42,180] () KTree.leaf KTree.leaf)) (KTree.node [0,2,42,186] () (KTree.node [0,2,42,184] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,42,288] () (KTree.node [0,2,42,258] () (KTree.node [0,2,42,232] () (KTree.node [0,2,42,210] () (KTree.node [0,2,42,204] () KTree.leaf KTree.leaf) (KTree.node [0,2,42,222] () KTree.leaf KTree.leaf)) (KTree.node [0,2,42,242] () (KTree.node [0,2,42,234] () KTree.leaf KTree.leaf) (KTree.node [0,2,42,252] () KTree.leaf KTree.leaf))) (KTree.node [0,2,42,272] () (KTree.node [0,2,42,262] () (KTree.node [0,2,42,260] () KTree.leaf KTree.leaf) (KTree.node [0,2,42,264] () KTree.leaf KTree.leaf)) (KTree.node [0,2,42,282] () (KTree.node [0,2,42,276] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,42,330] () (KTree.node [0,2,42,314] () (KTree.node [0,2,42,302] () (KTree.node [0,2,42,300] () KTree.leaf KTree.leaf) (KTree.node [0,2,42,312] () KTree.leaf KTree.leaf)) (KTree.node [0,2,42,324] () (KTree.node [0,2,42,322] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,44,68] () (KTree.node [0,2,42,342] () (KTree.node [0,2,42,340] () KTree.leaf KTree.leaf) (KTree.node [0,2,44,52] () KTree.leaf KTree.leaf)) (KTree.node [0,2,44,74] () (KTree.node [0,2,44,70] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,44,338] () (KTree.node [0,2,44,236] () (KTree.node [0,2,44,152] () (KTree.node [0,2,44,116] () (KTree.node [0,2,44,104] () (KTree.node [0,2,44,80] () KTree.leaf KTree.leaf) (KTree.node [0,2,44,110] () KTree.leaf KTree.leaf)) (KTree.node [0,2,44,134] () (KTree.node [0,2,44,128] () KTree.leaf KTree.leaf) (KTree.node [0,2,44,140] () KTree.leaf KTree.leaf))) (KTree.node [0,2,44,224] () (KTree.node [0,2,44,200] () (KTree.node [0,2,44,188] () KTree.leaf KTree.leaf) (KTree.node [0,2,44,212] () KTree.leaf KTree.leaf)) (KTree.node [0,2,44,234] () (KTree.node [0,2,44,230] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,44,284] () (KTree.node [0,2,44,260] () (KTree.node [0,2,44,242] () (KTree.node [0,2,44,240] () KTree.leaf KTree.leaf) (KTree.node [0,2,44,254] () KTree.leaf KTree.leaf)) (KTree.node [0,2,44,278] () (KTree.node [0,2,44,272] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,44,326] () (KTree.node [0,2,44,312] () (KTree.node [0,2,44,300] () KTree.leaf KTree.leaf) (KTree.node [0,2,44,320] () KTree.leaf KTree.leaf)) (KTree.node [0,2,44,332] () (KTree.node [0,2,44,330] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,50,132] () (KTree.node [0,2,50,92] () (KTree.node [0,2,50,78] () (KTree.node [0,2,50,70] () (KTree.node [0,2,50,62] () KTree.leaf KTree.leaf) (KTree.node [0,2,50,74] () KTree.leaf KTree.leaf)) (KTree.node [0,2,50,86] () (KTree.node [0,2,50,80] () KTree.leaf KTree.leaf) (KTree.node [0,2,50,90] () KTree.leaf KTree.leaf))) (KTree.node [0,2,50,120] () (KTree.node [0,2,50,110] () (KTree.node [0,2,50,104] () KTree.leaf KTree.leaf) (KTree.node [0,2,50,116] () KTree.leaf KTree.leaf)) (KTree.node [0,2,50,130] () (KTree.node [0,2,50,128] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,50,164] () (KTree.node [0,2,50,156] () (KTree.node [0,2,50,150] () (KTree.node [0,2,50,140] () KTree.leaf KTree.leaf) (KTree.node [0,2,50,152] () KTree.leaf KTree.leaf)) (KTree.node [0,2,50,160] () (KTree.node [0,2,50,158] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,50,182] () (KTree.node [0,2,50,176] () (KTree.node [0,2,50,170] () KTree.leaf KTree.leaf) (KTree.node [0,2,50,180] () KTree.leaf KTree.leaf)) (KTree.node [0,2,50,200] () (KTree.node [0,2,50,188] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_10 : KTree Unit :=
  (KTree.node [0,2,52,262] () (KTree.node [0,2,52,80] () (KTree.node [0,2,50,288] () (KTree.node [0,2,50,242] () (KTree.node [0,2,50,230] () (KTree.node [0,2,50,210] () (KTree.node [0,2,50,208] () KTree.leaf KTree.leaf) (KTree.node [0,2,50,218] () KTree.leaf KTree.leaf)) (KTree.node [0,2,50,236] () (KTree.node [0,2,50,234] () KTree.leaf KTree.leaf) (KTree.node [0,2,50,240] () KTree.leaf KTree.leaf))) (KTree.node [0,2,50,280] () (KTree.node [0,2,50,260] () (KTree.node [0,2,50,254] () KTree.leaf KTree.leaf) (KTree.node [0,2,50,272] () KTree.leaf KTree.leaf)) (KTree.node [0,2,50,286] () (KTree.node [0,2,50,284] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,50,332] () (KTree.node [0,2,50,320] () (KTree.node [0,2,50,296] () (KTree.node [0,2,50,290] () KTree.leaf KTree.leaf) (KTree.node [0,2,50,312] () KTree.leaf KTree.leaf)) (KTree.node [0,2,50,330] () (KTree.node [0,2,50,326] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,52,68] () (KTree.node [0,2,52,62] () (KTree.node [0,2,52,60] () KTree.leaf KTree.leaf) (KTree.node [0,2,52,66] () KTree.leaf KTree.leaf)) (KTree.node [0,2,52,78] () (KTree.node [0,2,52,72] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,52,192] () (KTree.node [0,2,52,152] () (KTree.node [0,2,52,130] () (KTree.node [0,2,52,110] () (KTree.node [0,2,52,92] () KTree.leaf KTree.leaf) (KTree.node [0,2,52,112] () KTree.leaf KTree.leaf)) (KTree.node [0,2,52,134] () (KTree.node [0,2,52,132] () KTree.leaf KTree.leaf) (KTree.node [0,2,52,150] () KTree.leaf KTree.leaf))) (KTree.node [0,2,52,172] () (KTree.node [0,2,52,162] () (KTree.node [0,2,52,158] () KTree.leaf KTree.leaf) (KTree.node [0,2,52,170] () KTree.leaf KTree.leaf)) (KTree.node [0,2,52,188] () (KTree.node [0,2,52,182] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,52,232] () (KTree.node [0,2,52,210] () (KTree.node [0,2,52,204] () (KTree.node [0,2,52,202] () KTree.leaf KTree.leaf) (KTree.node [0,2,52,208] () KTree.leaf KTree.leaf)) (KTree.node [0,2,52,224] () (KTree.node [0,2,52,216] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,52,252] () (KTree.node [0,2,52,240] () (KTree.node [0,2,52,234] () KTree.leaf KTree.leaf) (KTree.node [0,2,52,242] () KTree.leaf KTree.leaf)) (KTree.node [0,2,52,260] () (KTree.node [0,2,52,254] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,54,210] () (KTree.node [0,2,54,114] () (KTree.node [0,2,54,60] () (KTree.node [0,2,52,306] () (KTree.node [0,2,52,286] () (KTree.node [0,2,52,282] () KTree.leaf KTree.leaf) (KTree.node [0,2,52,300] () KTree.leaf KTree.leaf)) (KTree.node [0,2,52,314] () (KTree.node [0,2,52,312] () KTree.leaf KTree.leaf) (KTree.node [0,2,52,322] () KTree.leaf KTree.leaf))) (KTree.node [0,2,54,90] () (KTree.node [0,2,54,78] () (KTree.node [0,2,54,72] () KTree.leaf KTree.leaf) (KTree.node [0,2,54,80] () KTree.leaf KTree.leaf)) (KTree.node [0,2,54,102] () (KTree.node [0,2,54,92] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,54,168] () (KTree.node [0,2,54,138] () (KTree.node [0,2,54,130] () (KTree.node [0,2,54,120] () KTree.leaf KTree.leaf) (KTree.node [0,2,54,132] () KTree.leaf KTree.leaf)) (KTree.node [0,2,54,162] () (KTree.node [0,2,54,152] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,54,184] () (KTree.node [0,2,54,180] () (KTree.node [0,2,54,174] () KTree.leaf KTree.leaf) (KTree.node [0,2,54,182] () KTree.leaf KTree.leaf)) (KTree.node [0,2,54,204] () (KTree.node [0,2,54,192] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,54,324] () (KTree.node [0,2,54,272] () (KTree.node [0,2,54,252] () (KTree.node [0,2,54,234] () (KTree.node [0,2,54,228] () KTree.leaf KTree.leaf) (KTree.node [0,2,54,236] () KTree.leaf KTree.leaf)) (KTree.node [0,2,54,262] () (KTree.node [0,2,54,258] () KTree.leaf KTree.leaf) (KTree.node [0,2,54,264] () KTree.leaf KTree.leaf))) (KTree.node [0,2,54,312] () (KTree.node [0,2,54,288] () (KTree.node [0,2,54,282] () KTree.leaf KTree.leaf) (KTree.node [0,2,54,302] () KTree.leaf KTree.leaf)) (KTree.node [0,2,54,318] () (KTree.node [0,2,54,314] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,60,104] () (KTree.node [0,2,60,80] () (KTree.node [0,2,60,72] () (KTree.node [0,2,60,68] () KTree.leaf KTree.leaf) (KTree.node [0,2,60,78] () KTree.leaf KTree.leaf)) (KTree.node [0,2,60,96] () (KTree.node [0,2,60,90] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,60,132] () (KTree.node [0,2,60,110] () (KTree.node [0,2,60,106] () KTree.leaf KTree.leaf) (KTree.node [0,2,60,130] () KTree.leaf KTree.leaf)) (KTree.node [0,2,60,140] () (KTree.node [0,2,60,138] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_11 : KTree Unit :=
  (KTree.node [0,2,62,234] () (KTree.node [0,2,60,326] () (KTree.node [0,2,60,236] () (KTree.node [0,2,60,200] () (KTree.node [0,2,60,180] () (KTree.node [0,2,60,162] () (KTree.node [0,2,60,158] () KTree.leaf KTree.leaf) (KTree.node [0,2,60,164] () KTree.leaf KTree.leaf)) (KTree.node [0,2,60,188] () (KTree.node [0,2,60,182] () KTree.leaf KTree.leaf) (KTree.node [0,2,60,190] () KTree.leaf KTree.leaf))) (KTree.node [0,2,60,216] () (KTree.node [0,2,60,206] () (KTree.node [0,2,60,204] () KTree.leaf KTree.leaf) (KTree.node [0,2,60,210] () KTree.leaf KTree.leaf)) (KTree.node [0,2,60,230] () (KTree.node [0,2,60,222] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,60,288] () (KTree.node [0,2,60,258] () (KTree.node [0,2,60,252] () (KTree.node [0,2,60,240] () KTree.leaf KTree.leaf) (KTree.node [0,2,60,254] () KTree.leaf KTree.leaf)) (KTree.node [0,2,60,264] () (KTree.node [0,2,60,262] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,60,312] () (KTree.node [0,2,60,296] () (KTree.node [0,2,60,290] () KTree.leaf KTree.leaf) (KTree.node [0,2,60,300] () KTree.leaf KTree.leaf)) (KTree.node [0,2,60,322] () (KTree.node [0,2,60,320] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,62,162] () (KTree.node [0,2,62,104] () (KTree.node [0,2,62,86] () (KTree.node [0,2,62,74] () (KTree.node [0,2,62,68] () KTree.leaf KTree.leaf) (KTree.node [0,2,62,78] () KTree.leaf KTree.leaf)) (KTree.node [0,2,62,96] () (KTree.node [0,2,62,90] () KTree.leaf KTree.leaf) (KTree.node [0,2,62,102] () KTree.leaf KTree.leaf))) (KTree.node [0,2,62,130] () (KTree.node [0,2,62,120] () (KTree.node [0,2,62,110] () KTree.leaf KTree.leaf) (KTree.node [0,2,62,128] () KTree.leaf KTree.leaf)) (KTree.node [0,2,62,158] () (KTree.node [0,2,62,140] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,62,208] () (KTree.node [0,2,62,192] () (KTree.node [0,2,62,172] () (KTree.node [0,2,62,170] () KTree.leaf KTree.leaf) (KTree.node [0,2,62,182] () KTree.leaf KTree.leaf)) (KTree.node [0,2,62,206] () (KTree.node [0,2,62,200] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,62,224] () (KTree.node [0,2,62,218] () (KTree.node [0,2,62,210] () KTree.leaf KTree.leaf) (KTree.node [0,2,62,220] () KTree.leaf KTree.leaf)) (KTree.node [0,2,62,232] () (KTree.node [0,2,62,228] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,66,236] () (KTree.node [0,2,66,102] () (KTree.node [0,2,62,296] () (KTree.node [0,2,62,262] () (KTree.node [0,2,62,254] () (KTree.node [0,2,62,252] () KTree.leaf KTree.leaf) (KTree.node [0,2,62,260] () KTree.leaf KTree.leaf)) (KTree.node [0,2,62,282] () (KTree.node [0,2,62,280] () KTree.leaf KTree.leaf) (KTree.node [0,2,62,290] () KTree.leaf KTree.leaf))) (KTree.node [0,2,62,322] () (KTree.node [0,2,62,312] () (KTree.node [0,2,62,306] () KTree.leaf KTree.leaf) (KTree.node [0,2,62,314] () KTree.leaf KTree.leaf)) (KTree.node [0,2,66,80] () (KTree.node [0,2,62,324] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,66,180] () (KTree.node [0,2,66,162] () (KTree.node [0,2,66,120] () (KTree.node [0,2,66,114] () KTree.leaf KTree.leaf) (KTree.node [0,2,66,156] () KTree.leaf KTree.leaf)) (KTree.node [0,2,66,174] () (KTree.node [0,2,66,168] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,66,210] () (KTree.node [0,2,66,192] () (KTree.node [0,2,66,186] () KTree.leaf KTree.leaf) (KTree.node [0,2,66,204] () KTree.leaf KTree.leaf)) (KTree.node [0,2,66,222] () (KTree.node [0,2,66,216] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,68,188] () (KTree.node [0,2,68,110] () (KTree.node [0,2,66,318] () (KTree.node [0,2,66,300] () (KTree.node [0,2,66,262] () KTree.leaf KTree.leaf) (KTree.node [0,2,66,312] () KTree.leaf KTree.leaf)) (KTree.node [0,2,68,92] () (KTree.node [0,2,68,80] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,68,156] () (KTree.node [0,2,68,130] () (KTree.node [0,2,68,116] () KTree.leaf KTree.leaf) (KTree.node [0,2,68,152] () KTree.leaf KTree.leaf)) (KTree.node [0,2,68,176] () (KTree.node [0,2,68,170] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,68,314] () (KTree.node [0,2,68,278] () (KTree.node [0,2,68,224] () (KTree.node [0,2,68,206] () KTree.leaf KTree.leaf) (KTree.node [0,2,68,260] () KTree.leaf KTree.leaf)) (KTree.node [0,2,68,312] () (KTree.node [0,2,68,296] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,70,190] () (KTree.node [0,2,70,110] () (KTree.node [0,2,70,80] () KTree.leaf KTree.leaf) (KTree.node [0,2,70,158] () KTree.leaf KTree.leaf)) (KTree.node [0,2,70,236] () (KTree.node [0,2,70,200] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_12 : KTree Unit :=
  (KTree.node [0,2,78,130] () (KTree.node [0,2,72,240] () (KTree.node [0,2,72,158] () (KTree.node [0,2,72,102] () (KTree.node [0,2,70,290] () (KTree.node [0,2,70,262] () (KTree.node [0,2,70,254] () KTree.leaf KTree.leaf) (KTree.node [0,2,70,280] () KTree.leaf KTree.leaf)) (KTree.node [0,2,72,78] () (KTree.node [0,2,70,300] () KTree.leaf KTree.leaf) (KTree.node [0,2,72,92] () KTree.leaf KTree.leaf))) (KTree.node [0,2,72,130] () (KTree.node [0,2,72,112] () (KTree.node [0,2,72,108] () KTree.leaf KTree.leaf) (KTree.node [0,2,72,120] () KTree.leaf KTree.leaf)) (KTree.node [0,2,72,138] () (KTree.node [0,2,72,132] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,72,202] () (KTree.node [0,2,72,182] () (KTree.node [0,2,72,168] () (KTree.node [0,2,72,162] () KTree.leaf KTree.leaf) (KTree.node [0,2,72,180] () KTree.leaf KTree.leaf)) (KTree.node [0,2,72,192] () (KTree.node [0,2,72,186] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,72,222] () (KTree.node [0,2,72,212] () (KTree.node [0,2,72,210] () KTree.leaf KTree.leaf) (KTree.node [0,2,72,216] () KTree.leaf KTree.leaf)) (KTree.node [0,2,72,234] () (KTree.node [0,2,72,228] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,74,170] () (KTree.node [0,2,72,312] () (KTree.node [0,2,72,276] () (KTree.node [0,2,72,262] () (KTree.node [0,2,72,252] () KTree.leaf KTree.leaf) (KTree.node [0,2,72,264] () KTree.leaf KTree.leaf)) (KTree.node [0,2,72,288] () (KTree.node [0,2,72,282] () KTree.leaf KTree.leaf) (KTree.node [0,2,72,306] () KTree.leaf KTree.leaf))) (KTree.node [0,2,74,130] () (KTree.node [0,2,74,104] () (KTree.node [0,2,72,314] () KTree.leaf KTree.leaf) (KTree.node [0,2,74,110] () KTree.leaf KTree.leaf)) (KTree.node [0,2,74,164] () (KTree.node [0,2,74,152] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,74,284] () (KTree.node [0,2,74,234] () (KTree.node [0,2,74,212] () (KTree.node [0,2,74,200] () KTree.leaf KTree.leaf) (KTree.node [0,2,74,230] () KTree.leaf KTree.leaf)) (KTree.node [0,2,74,272] () (KTree.node [0,2,74,260] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,78,102] () (KTree.node [0,2,78,86] () (KTree.node [0,2,74,300] () KTree.leaf KTree.leaf) (KTree.node [0,2,78,92] () KTree.leaf KTree.leaf)) (KTree.node [0,2,78,112] () (KTree.node [0,2,78,106] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,80,170] () (KTree.node [0,2,78,262] () (KTree.node [0,2,78,188] () (KTree.node [0,2,78,158] () (KTree.node [0,2,78,140] () (KTree.node [0,2,78,132] () KTree.leaf KTree.leaf) (KTree.node [0,2,78,152] () KTree.leaf KTree.leaf)) (KTree.node [0,2,78,182] () (KTree.node [0,2,78,162] () KTree.leaf KTree.leaf) (KTree.node [0,2,78,186] () KTree.leaf KTree.leaf))) (KTree.node [0,2,78,222] () (KTree.node [0,2,78,206] () (KTree.node [0,2,78,192] () KTree.leaf KTree.leaf) (KTree.node [0,2,78,208] () KTree.leaf KTree.leaf)) (KTree.node [0,2,78,252] () (KTree.node [0,2,78,236] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,80,102] () (KTree.node [0,2,78,284] () (KTree.node [0,2,78,278] () (KTree.node [0,2,78,264] () KTree.leaf KTree.leaf) (KTree.node [0,2,78,282] () KTree.leaf KTree.leaf)) (KTree.node [0,2,80,92] () (KTree.node [0,2,78,288] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,80,130] () (KTree.node [0,2,80,110] () (KTree.node [0,2,80,104] () KTree.leaf KTree.leaf) (KTree.node [0,2,80,120] () KTree.leaf KTree.leaf)) (KTree.node [0,2,80,140] () (KTree.node [0,2,80,132] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,80,290] () (KTree.node [0,2,80,212] () (KTree.node [0,2,80,190] () (KTree.node [0,2,80,182] () (KTree.node [0,2,80,180] () KTree.leaf KTree.leaf) (KTree.node [0,2,80,188] () KTree.leaf KTree.leaf)) (KTree.node [0,2,80,200] () (KTree.node [0,2,80,192] () KTree.leaf KTree.leaf) (KTree.node [0,2,80,210] () KTree.leaf KTree.leaf))) (KTree.node [0,2,80,272] () (KTree.node [0,2,80,230] () (KTree.node [0,2,80,224] () KTree.leaf KTree.leaf) (KTree.node [0,2,80,260] () KTree.leaf KTree.leaf)) (KTree.node [0,2,80,288] () (KTree.node [0,2,80,278] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,86,208] () (KTree.node [0,2,86,164] () (KTree.node [0,2,86,140] () (KTree.node [0,2,86,130] () KTree.leaf KTree.leaf) (KTree.node [0,2,86,158] () KTree.leaf KTree.leaf)) (KTree.node [0,2,86,188] () (KTree.node [0,2,86,182] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,86,284] () (KTree.node [0,2,86,272] () (KTree.node [0,2,86,260] () KTree.leaf KTree.leaf) (KTree.node [0,2,86,278] () KTree.leaf KTree.leaf)) (KTree.node [0,2,86,296] () (KTree.node [0,2,86,290] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_13 : KTree Unit :=
  (KTree.node [0,2,108,186] () (KTree.node [0,2,102,186] () (KTree.node [0,2,96,132] () (KTree.node [0,2,92,230] () (KTree.node [0,2,92,164] () (KTree.node [0,2,92,120] () (KTree.node [0,2,92,104] () KTree.leaf KTree.leaf) (KTree.node [0,2,92,130] () KTree.leaf KTree.leaf)) (KTree.node [0,2,92,208] () (KTree.node [0,2,92,200] () KTree.leaf KTree.leaf) (KTree.node [0,2,92,222] () KTree.leaf KTree.leaf))) (KTree.node [0,2,92,282] () (KTree.node [0,2,92,252] () (KTree.node [0,2,92,234] () KTree.leaf KTree.leaf) (KTree.node [0,2,92,260] () KTree.leaf KTree.leaf)) (KTree.node [0,2,96,102] () (KTree.node [0,2,92,288] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,102,112] () (KTree.node [0,2,96,262] () (KTree.node [0,2,96,182] () (KTree.node [0,2,96,168] () KTree.leaf KTree.leaf) (KTree.node [0,2,96,210] () KTree.leaf KTree.leaf)) (KTree.node [0,2,102,108] () (KTree.node [0,2,96,282] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,102,152] () (KTree.node [0,2,102,130] () (KTree.node [0,2,102,120] () KTree.leaf KTree.leaf) (KTree.node [0,2,102,132] () KTree.leaf KTree.leaf)) (KTree.node [0,2,102,182] () (KTree.node [0,2,102,162] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,104,140] () (KTree.node [0,2,102,260] () (KTree.node [0,2,102,228] () (KTree.node [0,2,102,210] () (KTree.node [0,2,102,192] () KTree.leaf KTree.leaf) (KTree.node [0,2,102,222] () KTree.leaf KTree.leaf)) (KTree.node [0,2,102,234] () (KTree.node [0,2,102,232] () KTree.leaf KTree.leaf) (KTree.node [0,2,102,252] () KTree.leaf KTree.leaf))) (KTree.node [0,2,104,110] () (KTree.node [0,2,102,264] () (KTree.node [0,2,102,262] () KTree.leaf KTree.leaf) (KTree.node [0,2,102,282] () KTree.leaf KTree.leaf)) (KTree.node [0,2,104,132] () (KTree.node [0,2,104,130] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,104,230] () (KTree.node [0,2,104,170] () (KTree.node [0,2,104,162] () (KTree.node [0,2,104,152] () KTree.leaf KTree.leaf) (KTree.node [0,2,104,164] () KTree.leaf KTree.leaf)) (KTree.node [0,2,104,200] () (KTree.node [0,2,104,182] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,106,158] () (KTree.node [0,2,104,260] () (KTree.node [0,2,104,234] () KTree.leaf KTree.leaf) (KTree.node [0,2,106,120] () KTree.leaf KTree.leaf)) (KTree.node [0,2,108,132] () (KTree.node [0,2,108,114] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,2,130,170] () (KTree.node [0,2,112,234] () (KTree.node [0,2,110,190] () (KTree.node [0,2,110,152] () (KTree.node [0,2,110,130] () (KTree.node [0,2,108,262] () KTree.leaf KTree.leaf) (KTree.node [0,2,110,140] () KTree.leaf KTree.leaf)) (KTree.node [0,2,110,170] () (KTree.node [0,2,110,158] () KTree.leaf KTree.leaf) (KTree.node [0,2,110,182] () KTree.leaf KTree.leaf))) (KTree.node [0,2,110,240] () (KTree.node [0,2,110,210] () (KTree.node [0,2,110,200] () KTree.leaf KTree.leaf) (KTree.node [0,2,110,230] () KTree.leaf KTree.leaf)) (KTree.node [0,2,110,272] () (KTree.node [0,2,110,260] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,120,200] () (KTree.node [0,2,114,262] () (KTree.node [0,2,114,162] () (KTree.node [0,2,114,132] () KTree.leaf KTree.leaf) (KTree.node [0,2,114,216] () KTree.leaf KTree.leaf)) (KTree.node [0,2,120,158] () (KTree.node [0,2,120,132] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,130,140] () (KTree.node [0,2,120,230] () (KTree.node [0,2,120,210] () KTree.leaf KTree.leaf) (KTree.node [0,2,120,262] () KTree.leaf KTree.leaf)) (KTree.node [0,2,130,164] () (KTree.node [0,2,130,158] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,2,140,170] () (KTree.node [0,2,132,210] () (KTree.node [0,2,132,140] () (KTree.node [0,2,130,200] () (KTree.node [0,2,130,182] () KTree.leaf KTree.leaf) (KTree.node [0,2,130,230] () KTree.leaf KTree.leaf)) (KTree.node [0,2,132,182] () (KTree.node [0,2,132,162] () KTree.leaf KTree.leaf) (KTree.node [0,2,132,192] () KTree.leaf KTree.leaf))) (KTree.node [0,2,132,252] () (KTree.node [0,2,132,222] () (KTree.node [0,2,132,216] () KTree.leaf KTree.leaf) (KTree.node [0,2,132,234] () KTree.leaf KTree.leaf)) (KTree.node [0,2,140,164] () (KTree.node [0,2,140,158] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,158,200] () (KTree.node [0,2,140,210] () (KTree.node [0,2,140,182] () (KTree.node [0,2,140,176] () KTree.leaf KTree.leaf) (KTree.node [0,2,140,200] () KTree.leaf KTree.leaf)) (KTree.node [0,2,158,170] () (KTree.node [0,2,140,230] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,162,210] () (KTree.node [0,2,162,182] () (KTree.node [0,2,158,210] () KTree.leaf KTree.leaf) (KTree.node [0,2,162,192] () KTree.leaf KTree.leaf)) (KTree.node [0,2,170,182] () (KTree.node [0,2,162,222] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_14 : KTree Unit :=
  (KTree.node [0,6,24,126] () (KTree.node [0,6,18,234] () (KTree.node [0,6,18,114] () (KTree.node [0,6,18,72] () (KTree.node [0,6,18,42] () (KTree.node [0,2,182,192] () (KTree.node [0,2,170,210] () KTree.leaf KTree.leaf) (KTree.node [0,2,182,200] () KTree.leaf KTree.leaf)) (KTree.node [0,6,18,60] () (KTree.node [0,6,18,54] () KTree.leaf KTree.leaf) (KTree.node [0,6,18,66] () KTree.leaf KTree.leaf))) (KTree.node [0,6,18,96] () (KTree.node [0,6,18,84] () (KTree.node [0,6,18,78] () KTree.leaf KTree.leaf) (KTree.node [0,6,18,90] () KTree.leaf KTree.leaf)) (KTree.node [0,6,18,108] () (KTree.node [0,6,18,102] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,6,18,168] () (KTree.node [0,6,18,150] () (KTree.node [0,6,18,126] () (KTree.node [0,6,18,120] () KTree.leaf KTree.leaf) (KTree.node [0,6,18,144] () KTree.leaf KTree.leaf)) (KTree.node [0,6,18,162] () (KTree.node [0,6,18,156] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,6,18,210] () (KTree.node [0,6,18,180] () (KTree.node [0,6,18,174] () KTree.leaf KTree.leaf) (KTree.node [0,6,18,186] () KTree.leaf KTree.leaf)) (KTree.node [0,6,18,228] () (KTree.node [0,6,18,216] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,6,18,330] () (KTree.node [0,6,18,288] () (KTree.node [0,6,18,258] () (KTree.node [0,6,18,246] () (KTree.node [0,6,18,240] () KTree.leaf KTree.leaf) (KTree.node [0,6,18,252] () KTree.leaf KTree.leaf)) (KTree.node [0,6,18,276] () (KTree.node [0,6,18,264] () KTree.leaf KTree.leaf) (KTree.node [0,6,18,282] () KTree.leaf KTree.leaf))) (KTree.node [0,6,18,312] () (KTree.node [0,6,18,300] () (KTree.node [0,6,18,294] () KTree.leaf KTree.leaf) (KTree.node [0,6,18,306] () KTree.leaf KTree.leaf)) (KTree.node [0,6,18,324] () (KTree.node [0,6,18,318] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,6,24,84] () (KTree.node [0,6,18,360] () (KTree.node [0,6,18,342] () (KTree.node [0,6,18,336] () KTree.leaf KTree.leaf) (KTree.node [0,6,18,348] () KTree.leaf KTree.leaf)) (KTree.node [0,6,24,78] () (KTree.node [0,6,24,54] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,6,24,108] () (KTree.node [0,6,24,96] () (KTree.node [0,6,24,90] () KTree.leaf KTree.leaf) (KTree.node [0,6,24,102] () KTree.leaf KTree.leaf)) (KTree.node [0,6,24,120] () (KTree.node [0,6,24,114] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,6,26,246] () (KTree.node [0,6,24,288] () (KTree.node [0,6,24,186] () (KTree.node [0,6,24,162] () (KTree.node [0,6,24,150] () (KTree.node [0,6,24,144] () KTree.leaf KTree.leaf) (KTree.node [0,6,24,156] () KTree.leaf KTree.leaf)) (KTree.node [0,6,24,174] () (KTree.node [0,6,24,168] () KTree.leaf KTree.leaf) (KTree.node [0,6,24,180] () KTree.leaf KTree.leaf))) (KTree.node [0,6,24,240] () (KTree.node [0,6,24,222] () (KTree.node [0,6,24,216] () KTree.leaf KTree.leaf) (KTree.node [0,6,24,234] () KTree.leaf KTree.leaf)) (KTree.node [0,6,24,282] () (KTree.node [0,6,24,246] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,6,24,354] () (KTree.node [0,6,24,330] () (KTree.node [0,6,24,306] () (KTree.node [0,6,24,300] () KTree.leaf KTree.leaf) (KTree.node [0,6,24,324] () KTree.leaf KTree.leaf)) (KTree.node [0,6,24,348] () (KTree.node [0,6,24,336] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,6,26,126] () (KTree.node [0,6,26,78] () (KTree.node [0,6,26,36] () KTree.leaf KTree.leaf) (KTree.node [0,6,26,96] () KTree.leaf KTree.leaf)) (KTree.node [0,6,26,216] () (KTree.node [0,6,26,156] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,6,30,174] () (KTree.node [0,6,30,96] () (KTree.node [0,6,30,48] () (KTree.node [0,6,26,306] () (KTree.node [0,6,26,286] () KTree.leaf KTree.leaf) (KTree.node [0,6,26,312] () KTree.leaf KTree.leaf)) (KTree.node [0,6,30,72] () (KTree.node [0,6,30,66] () KTree.leaf KTree.leaf) (KTree.node [0,6,30,90] () KTree.leaf KTree.leaf))) (KTree.node [0,6,30,150] () (KTree.node [0,6,30,114] () (KTree.node [0,6,30,108] () KTree.leaf KTree.leaf) (KTree.node [0,6,30,120] () KTree.leaf KTree.leaf)) (KTree.node [0,6,30,162] () (KTree.node [0,6,30,156] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,6,30,240] () (KTree.node [0,6,30,222] () (KTree.node [0,6,30,186] () (KTree.node [0,6,30,180] () KTree.leaf KTree.leaf) (KTree.node [0,6,30,216] () KTree.leaf KTree.leaf)) (KTree.node [0,6,30,234] () (KTree.node [0,6,30,228] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,6,30,276] () (KTree.node [0,6,30,252] () (KTree.node [0,6,30,246] () KTree.leaf KTree.leaf) (KTree.node [0,6,30,270] () KTree.leaf KTree.leaf)) (KTree.node [0,6,30,300] () (KTree.node [0,6,30,288] () KTree.leaf KTree.leaf) KTree.leaf))))))
private def e4Sub_15 : KTree Unit :=
  (KTree.node [0,6,126,210] () (KTree.node [0,6,42,270] () (KTree.node [0,6,36,210] () (KTree.node [0,6,36,114] () (KTree.node [0,6,30,342] () (KTree.node [0,6,30,330] () (KTree.node [0,6,30,312] () KTree.leaf KTree.leaf) (KTree.node [0,6,30,336] () KTree.leaf KTree.leaf)) (KTree.node [0,6,36,78] () (KTree.node [0,6,36,60] () KTree.leaf KTree.leaf) (KTree.node [0,6,36,84] () KTree.leaf KTree.leaf))) (KTree.node [0,6,36,156] () (KTree.node [0,6,36,126] () (KTree.node [0,6,36,120] () KTree.leaf KTree.leaf) (KTree.node [0,6,36,150] () KTree.leaf KTree.leaf)) (KTree.node [0,6,36,174] () (KTree.node [0,6,36,162] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,6,36,312] () (KTree.node [0,6,36,276] () (KTree.node [0,6,36,252] () (KTree.node [0,6,36,228] () KTree.leaf KTree.leaf) (KTree.node [0,6,36,270] () KTree.leaf KTree.leaf)) (KTree.node [0,6,36,306] () (KTree.node [0,6,36,288] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,6,42,162] () (KTree.node [0,6,42,90] () (KTree.node [0,6,36,336] () KTree.leaf KTree.leaf) (KTree.node [0,6,42,156] () KTree.leaf KTree.leaf)) (KTree.node [0,6,42,240] () (KTree.node [0,6,42,234] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,6,60,186] () (KTree.node [0,6,48,282] () (KTree.node [0,6,48,108] () (KTree.node [0,6,42,336] () (KTree.node [0,6,42,312] () KTree.leaf KTree.leaf) (KTree.node [0,6,48,84] () KTree.leaf KTree.leaf)) (KTree.node [0,6,48,210] () (KTree.node [0,6,48,126] () KTree.leaf KTree.leaf) (KTree.node [0,6,48,234] () KTree.leaf KTree.leaf))) (KTree.node [0,6,60,150] () (KTree.node [0,6,48,318] () (KTree.node [0,6,48,306] () KTree.leaf KTree.leaf) (KTree.node [0,6,60,84] () KTree.leaf KTree.leaf)) (KTree.node [0,6,60,162] () (KTree.node [0,6,60,156] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,6,78,246] () (KTree.node [0,6,78,126] () (KTree.node [0,6,60,252] () (KTree.node [0,6,60,240] () KTree.leaf KTree.leaf) (KTree.node [0,6,60,270] () KTree.leaf KTree.leaf)) (KTree.node [0,6,78,240] () (KTree.node [0,6,78,162] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,6,90,156] () (KTree.node [0,6,84,120] () (KTree.node [0,6,78,270] () KTree.leaf KTree.leaf) (KTree.node [0,6,84,210] () KTree.leaf KTree.leaf)) (KTree.node [0,6,126,156] () (KTree.node [0,6,90,210] () KTree.leaf KTree.leaf) KTree.leaf))))) (KTree.node [0,10,40,170] () (KTree.node [0,10,30,250] () (KTree.node [0,10,30,150] () (KTree.node [0,10,30,110] () (KTree.node [0,10,30,90] () (KTree.node [0,10,30,70] () KTree.leaf KTree.leaf) (KTree.node [0,10,30,100] () KTree.leaf KTree.leaf)) (KTree.node [0,10,30,130] () (KTree.node [0,10,30,120] () KTree.leaf KTree.leaf) (KTree.node [0,10,30,140] () KTree.leaf KTree.leaf))) (KTree.node [0,10,30,220] () (KTree.node [0,10,30,170] () (KTree.node [0,10,30,160] () KTree.leaf KTree.leaf) (KTree.node [0,10,30,180] () KTree.leaf KTree.leaf)) (KTree.node [0,10,30,240] () (KTree.node [0,10,30,230] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,10,30,320] () (KTree.node [0,10,30,290] () (KTree.node [0,10,30,270] () (KTree.node [0,10,30,260] () KTree.leaf KTree.leaf) (KTree.node [0,10,30,280] () KTree.leaf KTree.leaf)) (KTree.node [0,10,30,310] () (KTree.node [0,10,30,300] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,10,40,100] () (KTree.node [0,10,30,340] () (KTree.node [0,10,30,330] () KTree.leaf KTree.leaf) (KTree.node [0,10,40,90] () KTree.leaf KTree.leaf)) (KTree.node [0,10,40,140] () (KTree.node [0,10,40,130] () KTree.leaf KTree.leaf) KTree.leaf)))) (KTree.node [0,10,50,260] () (KTree.node [0,10,40,280] () (KTree.node [0,10,40,250] () (KTree.node [0,10,40,230] () (KTree.node [0,10,40,180] () KTree.leaf KTree.leaf) (KTree.node [0,10,40,240] () KTree.leaf KTree.leaf)) (KTree.node [0,10,40,270] () (KTree.node [0,10,40,260] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,10,50,120] () (KTree.node [0,10,40,330] () (KTree.node [0,10,40,320] () KTree.leaf KTree.leaf) (KTree.node [0,10,50,80] () KTree.leaf KTree.leaf)) (KTree.node [0,10,50,230] () (KTree.node [0,10,50,180] () KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,10,60,270] () (KTree.node [0,10,60,140] () (KTree.node [0,10,60,90] () (KTree.node [0,10,50,310] () KTree.leaf KTree.leaf) (KTree.node [0,10,60,130] () KTree.leaf KTree.leaf)) (KTree.node [0,10,60,240] () (KTree.node [0,10,60,220] () KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,10,130,160] () (KTree.node [0,10,70,260] () (KTree.node [0,10,60,310] () KTree.leaf KTree.leaf) (KTree.node [0,10,70,270] () KTree.leaf KTree.leaf)) (KTree.node [0,26,78,260] () (KTree.node [0,26,78,182] () KTree.leaf KTree.leaf) KTree.leaf))))))

private def canE4Tree : KTree Unit :=
  (KTree.node [0,2,36,90] () (KTree.node [0,2,18,216] () (KTree.node [0,2,10,262] () (KTree.node [0,2,8,116] () e4Sub_0 e4Sub_1) (KTree.node [0,2,14,30] () e4Sub_2 e4Sub_3)) (KTree.node [0,2,26,68] () (KTree.node [0,2,22,78] () e4Sub_4 e4Sub_5) (KTree.node [0,2,30,132] () e4Sub_6 e4Sub_7))) (KTree.node [0,2,70,240] () (KTree.node [0,2,50,206] () (KTree.node [0,2,42,54] () e4Sub_8 e4Sub_9) (KTree.node [0,2,60,156] () e4Sub_10 e4Sub_11)) (KTree.node [0,2,170,200] () (KTree.node [0,2,92,102] () e4Sub_12 e4Sub_13) (KTree.node [0,6,30,306] () e4Sub_14 e4Sub_15))))

private def canE3Tree : KTree (List Nat) :=
  (KTree.node [0,2,114] [0xc4000002a000ec00000000000000bb00000002029e0000023e000000000258000000b802c40000000002dc002800c4009c0000000000c40000000000020000012a00c4000000000002023e000002e800000000000200000000000200000002019c019a0000000202500000026c00000000000200000000000200000000, 0xa9000000000170000000c40290000001d000c400a8000000a700000000023e00000000000200000178023e0000000001e402c6000001800000000000c400000000006c00c400de00c400000000013c00c40000023e000000000002000000a201380000005002d00000000002f00168000000c40000000000020000, 0x2fc02fc000002fc0000000002fc0000000002fc000001a002fc0000000002fc02b8000002fc0000000000c400d700000010000001c6023e0000000002fc023e0000023e000002fc02fc0000000002fc0000003a00c40000000001740190000000c40000000000d50000000000c30000023e015c00000000023e000200000148, 0x0] (KTree.node [0,2,54] [0x154000001a200020000000000020240000e00a700c7000000020000000000ac0000000200020000000002dc019e0002000200000000000200000000027c000001d8000200000000000000bb00be02e800000000000200000000002c00000002000200c90000000200020002000200000000000200000000000200000000, 0x2000000000170000000380290000000020002025a021e00020000000000a90000000000e4000000a6000200000000000202d0016e018000000000000200000000006c00020002000200000000000200ee004600020000000000020000026001cc0000000202d00000000002f0001200fe00020000000000020002, 0x2fc02fc02fc02fc0000000002fc0000000002fc0000016202fc0000000002fc02fc025602fc0000000000d500c5000000c3000000c8013000000000000200e0015800020000000200020000000002040000000202500000000001740190013600020000000000020000000002bc00000002015c000000000002000202960002, 0x0] (KTree.node [0,2,28] [0x200000000000200000000019a00000000000200020000000200000000000200000000000200000000019a0000000200020000000000020000000000500000000000020000000000c70000000000020000000001500000000000020000000000b30000000000be00000000000200000000000200000000000200000000, 0x19a0000000001700000000001280000019a019a00000000019a00000000016600000000011e0000000000c900000000019a00000000018000000000000200000000000200020000000200000000019a00000000019a0000000000020000000200020000000001600000000002f00000000001660000000000020002, 0x2fc0000000002fc0000000002fc0000000000c50000000000d300000000019a00000000019a00000000019a019a000002f40000000001300000000000b000000000019a0000019a019a0000000001660000000000f000000000017400000000019a00000000019a0000000000020000000000d900000000019a019a019a019a, 0x0] (KTree.node [0,2,16] [0x0, 0x0, 0x0, 0x0] (KTree.node [0,2,10] [0x200000000000200020000000200000000000200000000000200000002018a0000000000020002000000020000000000020000000000020000000200020000000000020002000000020000000000020000000000020000000200020000000000020002000000640000000000a70000000000c00000000000bb000000000000, 0x20000000200020000000000020002000000020000000000020000000000020000000200020000000000020002000000020000000000a90000000001880000000200020000000000020002000000020000000000020000000001ce0000000200020000000000020002000000020000000000020000000000d900020002, 0xc300000000000200000002029e000000000002029e000000020000000000020000000000020000000200020000000000020002000000020000000000020000000002620000000200020000000000020002000000020000000000020000000000020000000200020000000000020002000000020000000200020000, 0xd5] (KTree.node [0,2,8] [0x200000000000200020000000200000000000200000000000200000002018a0000000000020002000000020000000000020002000000020000000200020000000000020002000000020000000200020000000000020000000200020000000000020002000000020000000000020000000000c7000000b30000000000000000, 0x20000000200020000000000020002000000020002000000020000000000020000000200020000000000020002000200020000000000c900000000018800000002000200000000000200020000000200000000000200000000000200000002000200020000000200020000000200000000000200000000000200000002, 0xd300000000029e0000000200020000000200020002000000020000000000020000000000020000000200020000000000020002000000020000000000020000000000020002000200020000000000020002000000020000000000020000000200020000000200020000000000020002000000020000000000020000, 0xc5] (KTree.node [0,2,6] [0x20000000200020000000000020002000000020002000000020000000000020000000200020000000000020002000200020000000000020000000000020000000200020000000000020002000000020000000000020000000000020000000200020002000000020002000000020000000000a700000000000000000000, 0x20000000000020000000200020000000200020002000000020000000000020000000000020000000200020000000000020002000000a90000000000020000000000020002000200020000000000020002000000020000000000020000000200020000000200020000000000020002000000020000000000020000, 0xc300d300000002000000000002000000000002000000020002000000000002000200000002000000000002000200000002000000020002000000000002000200000002000000020002000000000002000000020002000000000002000200000002000000000002000000000002000000020002000000000002000200000002, 0x0] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,2,14] [0x200000000000200020000000200000000000200000000000200000178018a000000000002000200000002000000000002000200000002000001b200020000000000020002000001b2000000020002000000000002000000d700020000000000020002000000c7000000000002000000000000000000be00c9000000000000, 0x20000000200020000000000020002000000020002000000020000000000020000000200020000000000020002000200020000000000020000000001880000000201e800000000000200020000000200000000000200000000000200000002000200020000000200020000000200000000000200000000000200000002, 0xc50000000000d300000002000200000002014e00020000000200000000000200000000000200000002000200000000000200020000000200000000014e000000000002000200b0000200000000000200020000025200000000000200000002000200000002000200000000000201be000000020000000000020000, 0x2fc] (KTree.node [0,2,12] [0x20000000200020000000000020002000000020002000200020000000000020000000200020000000000020002000200020000000000020000000000020000000200020000000000020002000000020000000000020000000000020000000200020002000200a700c7000000020000000000000000000000a900000000, 0x200000000000200000002000200000002000200020000000200000000000200000000000200000002000200000000000200c9000001800000000000020000000000020002000200020000000000020002000000020000000000020000000201380000000200020000000000020002000000020000000000020002, 0xd500c5000000c3000000000002000000000002000000020002000000000002000200000002000000000002000200020002000000020002000000000002000200000002000000020002000000000002000000020002000000000174019000000002000000000002000000000002000000020002000000000002000200020002, 0x0] KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,22] [0x200000002000200000000024e0002000000020000000000020000000001ee000000b800020000000002dc00020000000200000000000200000000008a0000000200020000000000020002000000020000000000c70000000000020000000200020000000000b30000000000be0000000000c900000000000200000000, 0x20000000001700000008a007400000000000200020000007000000000000200000000000200000002000200000000000200020000018000000000027600000000022e00000002000200000000028e0002000000020000000000020000000001380000000200020000000000020002000000d900000000008a0002, 0x2fc02fc000002fc0000000000c50000000000d30000000200020000000000020002000000020000000000020000000002f4000000020026000000000276000200000114000000000002000000000002000002760002000000000174019000000002000000000002000000000002000000020002000000000002000202900276, 0x0] (KTree.node [0,2,20] [0x200000000000200020000000200000000000200000000000200000178018a000000000002000200000002000000000002000200000118000000dc000200000000000200020000000a000200020002000000000002000000a700c7000000000002000200000002000000000000000000000002000000a90002000000000000, 0x20000000200020000000000020002000000020002000000020000000000020000000200020000000000020002000200c900000000000200000000018800000002000200000000000200020000000200000000000200000000000200000002000200580000007800020000019800000000000200000000000200020002, 0x2fc0000000000c5000000c300d300020002000200020000000200000000000200000000000200000002000200000000000201d4000000020000000000020000000002620002000202e00000000000020002000000020000000000020002015800020000000200020000000000020002000000020000000200020000, 0x2fc] (KTree.node [0,2,18] [0x200000002000200000000026c000200000002000200000002000000000002000000020002000000000002026c012e000200000000000200000000026c000001d8020c00000000000200d7000000020000000000020000000000a700000002000200020000000200c00000000000000000000200000000000200000000, 0x20000000000020000000200020000000200020002000000020000000000020000000000020000000200020000000000a90002000001800000000000020000000000020002000200020000000000020002000000020000000000020000000200020000000200020000000000020156000000020000000000020000, 0x6802fc000000d50000000000c30000000000020000000200960000000000020002000000020000000000020226000002f400000002000200000000000200e000000002000000020096000000000002000000020002000000000174019000000002000000000002000000000002000000560002000000000096000200000002, 0x0] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,2,26] [0x20000000001a200020000000200000000000200000000000200020178018a00000000000200020000000200000000000200020000000202e80002000200000000000200020000000a000000a700c700000000000200020002000200000000000200c0000000000000000000020000000000c9000200640002000000000000, 0x2000202ec001800000000000200e6000000020002000000020000000000020002000200020000000001da000200a90002000000000002000000000188000200020002000000000002000200000002000000000002000000000002000201c0000200020000000200020000019800000000000200000000000200020002, 0x2fc0000000002fc02fc00d500c5000000c300d30002000000020000000000020000000000020002000200020000000000f200020000000200000000000200000000000200020002000200000000003a00020000000200000000000200000002000201be00020002000000000212015c000000020000000200020000, 0x2fc] (KTree.node [0,2,24] [0x2000001600002000000000002008c0000000200020000000200000000000200000002008c0000000000020002000200020000000000020000000000020000000200020000000000020002000000a7000000000002000000000002000002a0000200c00000000000bb000000020000000000a900000000000200000000, 0x20000000001700000000200020000000200020002000000d400000000008c000000000276000000020002000000000002000200000180000000000002000000000298000200020002000000000002027600000002000000000002000001c0008c0000000202760000000000020012000000020000000000020000, 0x2fc0068000002fc0000000000d50000000000c30000000200020000000000020002000002760000000000020002000002f40000000200020000000000020250000000020000000200020000000000020000000200b400000000017401a800000002000000000276000000000002000000020002000000000002000200000002, 0x0] KTree.leaf KTree.leaf) KTree.leaf))) (KTree.node [0,2,40] [0x2c60000000000280002000002b400000000000200000000000200000178018a0000000000020040000000fa0000000000a70000000001180000000202b400000000008e00020000000a00000000004e0000000000c00000000000bb00000000029e02b4000000020000000000a90000000000d9000000020002000000000000, 0x220000002ec00180000000002ca004e000000020000000002b4000000000002000002b4000200000000004e0002000000020000000000020000000001880000000200360000000002f000020000000200000000000200000000022a00000002000200000000007800020000023600000000000200000000025800020002, 0x2fc0000000002fc000002fc02fc0000000001a00284000000d50000000000c300000000020600000002000200000000000200020000004e000000000002000000000262000002e002e00000000000020002000002b400000000000200000000000200000002004e000000000002015c000000d60000000200020000, 0x2fc] (KTree.node [0,2,34] [0x0, 0x0, 0x0, 0x0] (KTree.node [0,2,32] [0x7a00020000000200020000004200020002000202340000000202860178018a007a00000002007a000000020002000200020002000000020002028602280002000000c700020000000a000200020002009800000002000202a0028600c00000000000bb00000002029e00020002000200000002000200020002000200000000, 0x2000202ec001801700000000200020000000200020002028600020000007a0002000200020298000000c9000200020002000200020002018000000188007a00020002006c000000020002000000020002000200020002000000020002007a000201380000000200020000019802f00012000200020000028600020002, 0x2fc006802fc02fc0000027002fc02fc02fc02fc00d500c500cb000000d300e0007a000200020000000200020002000202f40000021000020000028600020222007a00020000000200020002000202be00000002028600000002017401900002007a023800020002000200020002000000020002000000020104028600020002, 0x2fc] (KTree.node [0,2,30] [0x2000200000002000200000002019c0166016601660002000200020178018a02580000000200020000019c01660166000200020000000200020002005000020000000200a70000000a000200020002000200000150000202b400020002000000b3000000bb00be000200020002000200000002000200020002000200000000, 0x19c016602ec001801700000016601660000000200020120000200020000016601660166011e01660000016600a90000000201e400020002018000000188016601e801660166006a000200020000000200020002019c01660000016601660166000200020000000200020000019802f0019c016601660000016600020002, 0x2fc02fc02fc01b8000002fc02fc02fc02fc00d5000000cb00c30000016602b80166016601660000016601660002019c0166000001660166000000b00166016601660166000002620002019c0166016600000166016600000166017401900166000200000002019c016601660166000001660166000001660166000200020002, 0x2fc] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,2,38] [0x20000000001a20218000000020000000000020000000002b200000178018a00000000000200020000004e0000000000020002000000c70000007e0002000000000002008e0000000a0000000200020000000001f8000000b300000000000002880002000000020000000000c9000000000002000000020002000000000000, 0x20000001800180000000000020002000000020002000000020000000000020000000202b2000000000002004e0002000200000000004e000000000188000002b2000200000000000202f0000000e800000000000200000000000200000002000200ee000002b200020000019800000000000200000000004e00000002, 0x2fc0000000002fc000002fc02fc00000164004e0226000000c50000000000d3000000000020000002c800020000000002b201d40000000200000000000200000000004e000200f0000200000000003a0002000000b0000000000002000002ee00ca000000020002000000000002015c000002b20000000000020000, 0x2fc] (KTree.node [0,2,36] [0x1540000020802d600000000000200020000023400d7000000020000000000020000000200020000000000020002000200020000000000a7000000000002000001d8000200000000002c02d600000002000000000002000000000000000000be00020002000000020002000000a900000000000200000000000200000000, 0x200000000017000000002002c0000000200020002000000020000000002d60000000000020000000200020000000002d60002000001800000000000020000000000020002000201e000000000013c002c0000000200000000000200000002002c0000000200020000000002f000120000002c0000000000020000, 0x2fc02fc000002fc0000000002fc0000000002fc000001a000d50000000000c300d30000000200000000002c02d6000002f40000000200020000000002d600e0000001f00000000200020000000002d600000158000200000000017401900000000200000000000200000000000200000212015c000000000002000200000002, 0x0] KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,50] [0x20000000001a2000200000002000000000002000000000002000000a700c7000000000002000200000002000000000002000200000002000000020228000000000002020c0000000a00c000b3000000000000010a0000005000020000000000020002000000c9000000000002000000000002000000020002000000000000, 0x2000002ec0018000000000002000200000002000200000002000000000060000000a900020000000001280002000200020000000000020000000001880000011c00020000000000020002000000020000000000020000000000020000000200020002000000020002000001980000000000020000000001c000020002, 0x2fc0000000002fc000002fc02fc02fc016401a002fc000002d20000000002fc0000000000c5000000c300d3000000000002000200000002000000000002000000000262000202e000220000000002c802500000000200000000000200020002000200000002023a000000000002015c000001aa000001de00020000, 0x2fc] (KTree.node [0,2,44] [0x20000000001a201f60000000200000000000200000000000200000178018a0000000000b8001e000000c700000000000200020000000200000002000200000000012a00f80000000a00000002010a000000000000000000be01f6000000000002014e00000002000000000002000000000002000000020002000000000000, 0x20000007000180000000000020002000000020002000000020000000000020000010a00c900000000000202a801f60292000000000002000000000188000001e8000200000000010a01240000010a0000000001f60000000001f600000046026001cc00000002023600000198000000000002000000000002000000d7, 0x2fc0000000002fc000002fc00900000016401a002fc000002fc0000000000c50000000000d3000001f6000200000000000200020000000200000000000200000000010a00020024010a0000000001f60002000001f60000000001f6000000cc00020000013600020000000000020230000001aa0000000000020000, 0x2fc] (KTree.node [0,2,42] [0x2000001a2000200000000000200020000000200d0000200020000000000020000000200020000000000a700c7000200020000000000020000000000020000000200020000000000020002000002e8000000000000000000000002000000020002014e0002000200c90000000200000000000200000000000200000000, 0x2000000000170000000020074000001d000020002000002300000000000020000000000a900000128000200000000000201e2000001800000000000020000000000020002000200020000000000020002000000020000000000020000004601380000000202d00000000002f00012000000020000000000020002, 0x2fc02fc000002fc0000000002fc0000000002fc000001a002fc0000000000d500c5000000c3000000000002000200b002f4000000f2000200000000000200020000011400000002000200000000010000000002000200000000017401900000000200000000000200000000000200000002015c000000000002000200020002, 0x0] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,2,52] [0x9e0154000001a200de00000088024000020002000e000000a700c70000018a01f80000000202c40000002e02dc0028000200020000027800020000000200020000000200020000000a00b3000000bb00be0000000200020000000202d8000000020002000000a900020002000200d900000002000200000002000200000000, 0x20002000000180194000000020002000001d00002000201e0021e0000000200c9000002a80002000001da0002000200700002000200360180000001880002000000020146000000020124000001b0016000020002005c000000c600020000000201380000000200020000019802f00012004000fe0000000200020002, 0x2fc02fc02fc02fc000000e002fc000002fc02fc016402fc02fc00000030003e02fc02fc0110000000d500c5000000c300d3000000f200c80000004802240002015e01ae0000000200020000002200020000003a00020000017001740190007601360002025e0002000000d902a60000021201a80000022001de000200020296, 0x2fc] KTree.leaf KTree.leaf)))) (KTree.node [0,2,80] [0x1fa0154000001a200020000004200c400000002019e00d0000200020178018a00980000000202c4000000fa02dc0000000000bb00000118029e000200020002000001d800020000000a00020002000202e800000002000200a90002000200000002000200020002000200000002013000000002000200020002000200000000, 0x2b001c802ec00180170000002ca0290000000c9025c0000000200360000000202f00140014000580000000200020108029201e4000000020180000001880002000200020236029800020002000000e802580000000202c60000022a002800a700c701380000007802d00000019802f00000000200f8000001c000020002, 0x2fc000002fc02fc0000027002fc02fc02fc02fc016402fc02fc000002fc02fc000002fc02fc0000002002fc02fc02fc02f4000002fc02fc000002fc02fc000002fc0290000000c500cb00c300d300d60000003a0250000000b00174000000020002007000ca012000c8000202bc00000002015c000001aa006e020000020148, 0x2fc] (KTree.node [0,2,70] [0x20e0000000001a202260000001e0000000000020000000002d800000178018a00000000024a02c40000026e0000000000020000000000c00000000000bb00000000012a00f80000014e0000000000020000000000020000000200800000000002880002000000020000000000dc0000000001b2000000020002000000000000, 0x2000002ec01260000000000dc0002000000020000000000a90000000000dc0000014002d000000000001600dc000000dc00000000000200000000018800000002022600000000024001e0000000d00000000002260000000000ae000000dc00020000000002260034000001980000000000a700000000027e01d801fc, 0x2fc000000000226000002fc00b60000000001a000dc000002260000000002fc000000000020000002fc02260000000002fc02fc000000d50000000000c3000000000262000000dc002200000000003a0002000002520000000000020000000000d90000000200c8000000000120015c000001580000000200dc0000, 0x2fc] (KTree.node [0,2,64] [0x0, 0x0, 0x0, 0x0] (KTree.node [0,2,62] [0x20154000000c70002000001d6012a00c2000202340000000200020178018a0002000000b800020000000202dc002801d600020000000201d6012a000200c00000000000bb0000000a01d60002000202e80000012a00020090000201d6000000c900020000000200020002000201d600000002000200020002000200000000, 0x2000202ec012a0170000000380126000001d000020002012a00020000000201d60002000201380000012a00020002000201d601200002018000000188000201fe011a012a0000000200ee0000021a024000020002012a000000d8000201d600020138000001d600400000019802de01d60002009e000001c0012a0002, 0x2fc02fc02fc02fc000002fc012a02e002fc02fc003e01a002fc000002fc012a02fc02fc02fc0000002002fc023e01d602f4000000c500cb000000d30002000201d60114000000020002012a00220002000001d60290000000020174019000020230023801d60002000200c800e600000212015c000001d601e6000200020148, 0x2fc] (KTree.node [0,2,60] [0xf60154000001a200a7000002f800c400f60002020c0002000200f60178018a0002000002880002000000f602dc008e0002000200000118000200f60002027c000000b300000000000a00020002020c02e8000000f600020002009000020000000200a900020002000200020002020c00000002000200020002000200000000, 0x2000202ec0018017000000038000200000002020c013e00020230000000d8000201c400f60002000001da000200000002000200f60002018000000188020c0002000200f6006a000200020000020c01c8024000f602a800000002000200f60002000200000078020c0000019802f00012000200020000020c00020002, 0x2fc02fc02fc02fc000002fc02fc02fc02fc020c000001a000f6000002fc004c02fc020c02fc0000002002fc020c023e00d5000000cb00c300000002020c0002000200f600000262000202e0020c0204000000f60002000000020174020c0002000200000060020c00c8014000f600000128015c0000020c0002000200f60002, 0x2fc] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,2,68] [0x1fa0000000001a200ec000000020000000000020000000000da00000178018a0000000000020278000000da000000000002009c000001ea000000b3000000000000000200020000000a000000020226000000000002000002b40002000000000226004e00000002000000000002000000000002000000020002000000000000, 0x226000002ec0018000000000038029000000226005e000000c90000000000020000007802260000000001da001602940002000000000226000000000188000000da00020000000002260240000000020000000000020000000002260000024e00da0002000000020226000001980000000000da0000000000c700000002, 0x2fc0000000002fc0000009002fc0000025601a002fc000000300000000002fc0000000002e2000000da02fc0000000000f202fc000000c50000000000d3000000000002000202ce00da00000000003a00b4000000020000000000da000001c602380000012800020000000000da015c000001aa0000000000020000, 0x2fc] (KTree.node [0,2,66] [0x154000001a2000200000000000200c200000234027c00000002000000000086000000b80040000000000086009800020086000000000086000000000000000000be027c00000000027c0002000002e8000000000002000000000002000000020002004e00000002008a0000026c00000000000200000000000200000000, 0x27c000000000170000002ca027c00000002025c005e000000a900000000000200000000000200000086000200000000000202ae00000180000000000002000000000002029802c0000200000000000200d0000000020000000000020000024e00020000028a02d00000000002f00268000000580000000000a70000, 0x2fc02fc000002fc0000000002fc0000000002fc0000025600800000000002fc02b8000002fc0000000002fc02be000002f4000002fc00d50000000000c300d300000002000000a000020000000002040000003a000200000000017401900000008600000000008600000000008600000070008600000000008600020000027c, 0x0] KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,76] [0x0, 0x0, 0x0, 0x0] (KTree.node [0,2,74] [0x1ea0000000001a202180000004200000000000200000000000200000178018a00000000024a0098000000fa00000000011600c000000000000000be01ea00000000000201160000000a0000027600020000000000020000011600c9000000000002000200000002000000000116000000000002000000020002000000000000, 0x52000000180018000000000116005e000001ea0002000000020000000002a2000000d701c2000000000002005801160070000000000002000000000188000002c001160000000001ea0236000001ea00000000000200000000000200000208026001cc0000000202d0000000c70000000001160000000001c000000002, 0x2fc0000000002fc000001ea02fc0000016401a002fc000001160000000001ea0000000000200000015802fc00000000021001ea000002fc0000000000c50000000000d30076013600220000000001160002000001ea0000000001ea000000cc00020000029600c8000000000002015c000001aa0000000000020000, 0x2fc] (KTree.node [0,2,72] [0x1540000016000020000000000c400020000000200d0007e00020000000002580000000202c40000000002dc002802a00002000000000000000000000088000001d8000200000000000200020000001c0000000000020000000000a9000000020002000202e6000200020000000200000000000200000000000200000000, 0x2000000000170000000380002000001d0000200c9000000020000000000020000000000020000000200020000000001e40002000001800000000000020000000000020240000200020000000001c801c8000000020000000000020000000201380000028a02d00000000000a700c7000000020000000000020002, 0x2fc02fc000001b80000000002fc0000000002fc000001a002840000000002fc02fc000002fc0000000002fc01a801ae02f4000002fc01300000000000d500c5000000c30000000200020000000000020000003a025000000000017401900000000200000000000200000000000200000212015c0000000000020002011e0148, 0x0] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,2,78] [0x2660154000001a200ec00000050009c0002007e02660002009c00020000018a00ac0000000200400000000202dc00c000b30000000000be00020000009c00880000000200020000000a000200020002009c00000002000200000002000200000002000200020002000200020002000200000002000200000002000200000000, 0x21e0002000000180170000000d802660000000200a900d7009c0230000002660002000001c200e4000001da009c00020002012001e2009c01800000018800020000000200020266000201240000018e02660258009c005c0000026600020000000200a70000000202d000000198009c0012000202660000009c00020002, 0x2fc009c02fc02fc000002fc009c000002fc02fc0164009c02fc000002fc02b8009c02fc01f400000020009c02fc02fc02f40000009c02fc0000026602fc009c02fc00d5000000cb00c300000022009c0000003a02660000009c0174022001de000200cc0002000200000002009c00000212015c000001e80002000202660148, 0x2fc] KTree.leaf KTree.leaf))) (KTree.node [0,2,104] [0x1fa0000000001a2026e000002c000000000000200000000000000bb0178018a000000000002004000000208000000000002009c00000002008002d600da00000000000200020000000a000000a900020000000000020002000202b2000000000002000200000002000000000002000000000002000200020002000000000000, 0x52003602ec00c900000000003802ae000001d00002000000020000000000600218014001c20000000001da00d000a700c700000000000200000000018802c600fe011a00000000000201e0000000e80000000000020000000000020002000e00a201380000000202d0000001980000000000020000000001c000020002, 0x2fc0000000002fc02fc02fc02fc0000016402fc0284000002fc0000000002fc00000000002002fc01d002fc0000000002fc00d6000002800000000002fc0000000002fc02fc00d7002200000000003a02fc000000b00000000000c5000000c300d30126021e023a000000000212015c000001aa0000020000020000, 0x2fc] (KTree.node [0,2,94] [0x0, 0x0, 0x0, 0x0] (KTree.node [0,2,92] [0x1fa01b0000001a200020000004200b6024000b600980000000200020178018a024a0000000000bb0000020802dc0028000200020000024a0002024a000200b6000000b602860000000a000200020002024a000000b6000200020002000200000002000200000002000200b60002000200000002000200020002000200000000, 0x24a000202ec001801ce000000c90036000001320002024a000200b6000000600002010801c20156000001280218000200b6012000b60002018000000188024a018e024a0258000000c700b6000000b6013c01c8024a02a800000002024a022800b601380000028a00f80000019802f00012024a02e8000001c000b60002, 0x2fc02fc02fc02fc000002fc02fc02fc024a02fc00b601a00080000002fc02fc02fc02fc02fc0000002000b602fc00b602f4000002fc0076000002fc024a02fc00b602fc000000a000b6014000220220000000c500cb000000d30174019000b600020238024a000201e8023a024a000000b6015c000001aa013e0200000202a8, 0x2fc] (KTree.node [0,2,86] [0x1fa0000000001a2002e0000004200000000020600000000020600000178018a00000000020600c0000000000000000000fa0002000000fa0000027000da00000000000200f80000000a0000003000020000000000c9000000fa0050000000000002019c00000002000000000002000000000002000000020002000000000000, 0x520000022e001800000000003800fa0000020600a8000002060000000002060000014602060000000000fa01b0000200fa0000000000fa000000000188000001e8000200000000000201240000021a0000000000c7000000000002000000a4000201cc0000007802d0000001980000000000020000000001c000000002, 0x2fc0000000002fc000002fc02fc000001a001a00048000000300000000002060000000000fa000002fc00fa0000000000fa02fc000000fa0000000002fc000000000262023000d500c50000000000d300e600000002000000000002000000fa0002000000fa00020000000000020206000001aa0000000000020000, 0x2fc] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,2,102] [0x154000001a20002000000000240000200000002023200b300000000000000020000000202c40000000002dc02da000200020000000000020000000000020000000200f800000000000200c9000002e800000000000200000000000200000288000200020002000200020000000200000000000200000000000200000000, 0x20000000000a9000000380074000001320002000200000002000000000002000000000220000001da00020000000000a700c70000018000000000000200000000000200280002012400000000013c013a0000005c0000000000020000000e01380000000202d00000000002f00012000000580000000000020002, 0x2fc02fc000002fc0000000002fc0000000002fc000001a002fc0000000002fc02fc000001100000000002fc029001d002f4000002fc02fc00000000022402fc000001140000012802fc0000000002fc0000003a02500000000000d500c5000000c30000000000020000000002bc000000f0015c000000000002000200020148, 0x0] (KTree.node [0,2,96] [0x1540000016000ac00000000025600980000023400ac000000020000000000000000024a02c40000000002dc00ac009600ac0000000002560000000000880000000200020000000000ac01f6000000a90000000000020000000000020000007a025600020000000201f00000000200000000000200000000000200000000, 0xac000000000170000001980074000001d000a80256000000ac0000000002560000000000e400000046000200000000025600d0000001800000000000a70000000000ac006a000201e000000000013c009e000000020000000000ac000001d801cc0000025602d00000000002f00012000002560000000000020000, 0x2fc02fc000000ac0000000002fc0000000002fc000001a002fc000000000256004a000001100000000002fc0196000002f4000002fc02fc0000000002fc00ac000001140000026202560000000002fc0000029600d50000000000c300d3000002560000000000020000000002bc000000e800ac000000000256000200000148, 0x0] KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,110] [0x1fa0000000001a202180000004200000000000000000000000200000178018a0000000000b802c4000002080000000000020080000000020000000200020000000000020002000000c9001000020002000000000002000000020002000000000002016800000002000000000002000000000002000000020002000000000000, 0x52000000a900180000000000380002000001d0015600000002000000000060000000a700c700000000012800020178029200000000000200000000018800000002011a00000000000201240000021a0000000000020000000000d80000026000020138000000020034000001980000000000020000000001c002780002, 0x2fc0000000002fc000002fc009001480164016202fc000002fc0000000002fc000000000020000002fc02fc0000000000f202fc000002800000000002fc0000000002fc01e602e0002200000000003a02fc000002fc0000000002fc01e000d500c5000000c300d3000000000002015c000001aa0000020000020000, 0x2fc] (KTree.node [0,2,108] [0x154000001a200ce00000000000202400000000000bb000000020000000002340000009602c40000000002dc002801a0026800000000000200000000023400000234020c0000000000a90010000002e800000000000200000000023400000234016800020000000200020000000200000000000200000000000200000000, 0xce0000000001700000003800740000023400ce01b0000000d40000000000ce0000000000a7000001da02340000000001e400ae000001800000000000ce00000000000200ce011800ce00000000013c0234000002340000000000ce000002600138000001f800ce0000000002f00234000002340000000000020000, 0x2fc02fc000002fc0000000002fc0000000002fc000002fc02fc00000000023402fc000002fc0000000002fc00a8000002f4000002a601300000000000ce00d7000002fc000002fc02340000000002fc0000003a00b40000000001740190000000d50000000000c300000000004800000212015c0000000000ce000200000148, 0x0] (KTree.node [0,2,106] [0x1540000000000020000000002a00000000000b30000000002320000000000ac000000000096000000000090000000ce00020000000000ce00000000027c0000000000020000000000c90000000002e80000000000ce0000000000d900000000000200020000000200000000000200000000000200000000000200000000, 0x16e000000000232000000000290000001d001080000000000ce0000000002c00000000000ce0000000000c70000000001780000000001800000000000fe0000000000ce006a000001ee0000000002320000000001d800000000000e0000000201cc0000000002d00000000000ce0000000002ac00000000023201fc, 0x2fc0000000002fc0000000001ae0000000002fc0000000000ce0000000000180000000002320000000002fc02fc000002f40000000000ce0000000001400000000002320000023202960000000002040000000000ce0000000001740000000000c50000000000d300000000023200000000022e00000000026000ce0138028e, 0x0] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,2,112] [0x150000001a200c20000000000b300000000023e0000000000020000000000960000023e02760000000001660028000000020000000000020000000000c2000000c200f800000000023e0002000002e800000000000200000000000200000002016800000000008c00020000000200000000000200000000000200000000, 0xc900000000014600000038010800000000000200c2000000c20000000000c700000000023e0000023e017800000000024e01e20000018000000000023e000000000298000000c201240000000000c201c8000000d900000000023e0000000001380000028a02d00000000002f00012000000580000000000c201fc, 0x2fc02fc000002fc0000000002fc0000000002fc000001a002fc0000000002fc02fc000001d00000000002fc0000000000c20000023e02fc0000000001de02fc0000007000000000023e000000000204000002c8011e0000000001740190000000e80000000000c50000000000d3000000f0015c000000000200023e02d001bc, 0x0] KTree.leaf KTree.leaf))))) (KTree.node [0,6,84] [0x108004800ec00500002002e02c000a2016801fc005a00d00178007c009801500190025800fc00b300c002080000002801ec00bb009a011800be027c012c008a008802f8000200f801660166028600300002004e010a00a90110007c000202d8028800d9019a02100002008a01500002009801b200a500c00300000002fc0002, 0x14802ec00a20170022e00d70074026000c9029001d0007000a8006001ec00d20060016600e401c000f202200128000201e4029201800180017c0049018201880088006c01e8002e0298018e00f80122024e00f802c600d800a702de00d800c700d900a2013801ca028a007802f001980022020e01c00100005801fc010a0154, 0xa3025000b001fc01b80274003002fc009001fc008001a001fc004802d201fc01f402e401b801100020009202f400f400a20010028000740224008200d501f0026400c5025e00a000cb0100002200c3020201c600d3017401de018a019000d900d2012000ca00a2004800f0016602ba011e00400200015800fc01020054011e, 0x80248] (KTree.node [0,2,182] [0x1080154000001a202180000004200e000c2000201160000000200020178018a0002000000c902500000000202dc002800020002000001ea0002023e022802be0000000200020000000a00020002000201be0000010a000202ee0002000200000002000200000002000200020002000200000002000200020002000200000000, 0x5202fc02ec001801700000003800f8000001d0025c025a02fc001e000002a202fc0050014000e4000000c500cb00c300d3027801e200020180000001880002006601e800c00000000000bb0000021a0068013a0002014e0000022a00020276026001380000007802860000019802f00012000201f60000014200020002, 0x2fc02fc02fc02fc000002fc02fc02fc02fc02fc00a700c702fc000002fc02b802fc02fc005e000002e202fc02fc02fc02f4000002fc02fc000002fc02f0022202fc02ae0000026202fc02e0002201560000003a00ee000002fc0174019002fc023600a900ca02fc018e00c80048000002fc015c000001aa0028010202fc009e, 0x2fc] (KTree.node [0,2,158] [0x25e0154000001a20002000002c000a200000002025e000200a200100178018a01d6000000b802c40000000200a2000000c900020000025e0002000200da02500000000200020000000a025e0002000202e80000025e00480002000200020000000200020002000201be00000002000200000002000200020002000200000000, 0x5200a202ec00180170000000a20028000000c500cb000000d300a200000060025e014000a2020e0000025e000200a20070001e00000002018000000188025e011c00a2006c00a2025e01240000021a013c0000000200a2000000a2025e00b3000000bb0000028a00680000019802f000000002025e00000142025e0002, 0x2fc000002fc02fc000002fc02fc02fc02fc02fc016402fc02fc000002fc02fc000002fc02fc0000002002fc02fc02fc02f4000000f202fc000000a202a8000002fc02fc000000c700a200780022025e0000003a02fc0000025e0174000002fc02fc01fe023801b002fc023a025e000000a2015c00000158023600a202fc0148, 0x2fc] (KTree.node [0,2,130] [0xbb0000000001a200ec00000042000001fc0002000001fc000200020178018a00000000000202c400000002000000280002000200000002000201fc000200000000000200020000000a0002000200020000000000d9000200020002000000000002000200020002000000020002000000000002000200020002000000000000, 0x5201fc02ec001800000000003801fc000000d0025c0106000200000000006001fc01c401c20000000001da01fc0106007000000106000200000000008801fc010600f800000106000201e00000021a00000106000200000000000202880106000201380000007802d0000000980000010600020000000000c000b30000, 0x2fc01fc0000000001fc02fc02fc01fc02fc016401fc0080000001fc000002fc01fc000000000020012802fc01fc0000000001fc02fc000001fc000002fc01fc0000000001fc010602e0002200000000003a0106000001fc0000019001fc0106023801fc010600c801fc0000000001fc0106000000d5000000cb00c30000, 0x1fc] (KTree.node [0,2,128] [0x1fa029e000001fa0000000001fa0000000001fa00000178018a0000000001fa0040000001fa0000000001fa0268000001ea0000021001fa00000000000200f80000000a000000a00002000000000002000002c8000200000000007a000200000002000000000002000000000002000000020002000000000000, 0xc7000001fa00180000000000380074000001d000d0000001060000000000600000014001c20000000001da02de00700106000000000106000000000188000001e801060000000001060124000000e8000000000106000000000106000002880260013800000106008e00000198000000000106000000000106000000b3, 0x2fc000000000270000002fc02fc0000016401a001fa000002fc0000000002fc0000000000200000012802fc0000000002fc0120000002800000000002fc0000000002fc029802e0002200000000003a01c8000000b00000000002fc000000a602380000010600c80000000000f0015c000000c50000000000d30000, 0x2fc] (KTree.node [0,2,120] [0x2a00154000000b30000000000be00ec00c2021600d00002027000020178018a00ac0000000202160000003000ec0028000200ec000002160002022800ec00020000000200a90000000a000200e0000200ec000001f800020002021602d800000002000200020002000200020002000200000002000200020002000200000000, 0x21600ec02ec00ec0170000001a600a7000002c0025c0240000202160000006000ec0140021600e4000000ec000200000208012000ec00020180000001880216011c00de006c006a02160124000000ec013c021600ec005c0000022a02160260000202160000007802d00000019802f0001200ec005800000142000200ec, 0x2fc02fc02fc02fc000002b002fc02fc02fc00ec000001a002fc000000ec02fc02fc02fc02fc0000002002fc00ec02fc02f4000001de00ec00000296022401e600ec02fc000000ec02fc021601e802fc0000003a02500000021e01740190021600ec000000ec02fc021600c800d5000000cb00c3000001aa02160002021600ec, 0x2fc] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,2,140] [0x1080000000001a200ec0000004200000000000200000000000200000178018a00000000024a02c400000002000000000002000200000118000000a900da00000000000200020000000a0100003e0002000000000002000000020002000000000002016800000002000000000002000000000002000000020002000000000000, 0xc5000000c300d30000000000380290000001d0025c000000020000000002a2000001c401c20000000001da0002022800700000000000020000000001880000011c01e800000000000201240000000200000000000200000000000200000260000200980000007802d0000001980000000000000000000001c000020002, 0x2fc0000000002fc000002fc02fc02fc016401a002fc000002fc0000000002fc000000000020000002fc02fc0000000002fc02fc000000820000000002fc0000000002fc013e02e0002200000000003a02fc000002520000000002fc02d001980238000000a700c7000000000212015c000000c90000010202fc0000, 0x2fc] (KTree.node [0,2,132] [0x154000001a2000200000000000200c202760002023200020002017800000002000000b802c40000000002dc00280002000200000000000201d6000000a90000012a00020000000000020002000202e8000000000002000200000002000000020002000200020002008a0002000200000000000200020000000200000000, 0x202ec00000170000000380290000001320002025a01780230000000000002014000000002000001da0002026800000120012000de018000000000000200f80000029802980002012400000000013c01c8005002a8000000000002019e026001380000028a02d00000000002f00012000202ac00000000000000bb, 0x2fc02fc02fc02fc0000000002fc0076000002fc016402fc02fc0000000002fc02fc02fc02fc0000000002fc02fc007002f40000021002fc0000000002fc022201e802fc000000a002fc02e0000002fc0000003a02fc000000000174019002fc02fc01ce000002fc0036000002bc000000f0015c0000000000d500c500cb00c3, 0x0] KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,2,164] [0x1080000000001a2022a0000022a0000000000d6000000000002000000d7018a00000000000201160000000200000000022a026800000002000000b002280000000000d600020000000a000000c800020000000001f80000022a0002000000000002016800000002000000000002000000000002000001d00002000000000000, 0x52000002ec00d6000000000038009e00000132025c000000c50000000000d30000000e01c20000000000d602e80070007000000000022a000000000188000000d601e800000000022a01e0000000d600000000022a0000000000000000022a00a201380000028a0034000001980000000000020000000001c000000002, 0x2fc0000000002fc00000296022a0000016402fc02fc000002fc0000000000d6000000000020000000e802fc0000000000d602fc000000c70000000002fc0000000000d602d000d602e000000000003a0250000002520000000002fc00000238022a0000023c00c90000000000f0015c0000022a0000000000d60000, 0x2fc] (KTree.node [0,2,162] [0x1b0000001a202180000000000020240000000d00010000200020000000000ac0000024a02c40000000002dc00c9002600020000000000020000000000020000000200020000000000020002000002e800000000000200000000000200000002016800020002000200020000000200000000000200000000000200000000, 0x2fc0000000001700000003800740000011800d500c5000000c30000000000020000000000e4000001da000200000000012001e200000180000000000002000000000298006a0002012400000000013c01c8000002a80000000000000000026001380000007802d00000000002f00012000002ac0000000000020286, 0x2fc02fc000002fc0000000002fc0000000002fc000002fc00800000000002fc004a000002fc0000000002fc012600e802f4000002fc01d40000000000a700c7000002fc0000026202fc000000000100000002c802fc0000000001740190000002fc0000000002fc0000000000a9000002fc015c00000000020002fc018e01bc, 0x0] (KTree.node [0,2,160] [0x2860000000001a2025e000000a400000000025e00000000001000000178018a00000000022602c4000000a40000000000a9000000000206000000dc02500000000001d800f80000000a00000000000200000000004800000002000200000000007a0168000001be000000000002000000000002000000020002000000000000, 0xa4000002ec00180000000002ca0290000000d50000000000c300000000025e000000a4020e00000000012800a40000001e0000000000a4000000000188000000a4011a00000000027800a4000000980000000000a400000000022a0000000000bb00000000029e025e0000019800000000025e0000000001c001a00108, 0x2fc0000000002fc000002fc02fc0000000001e602fc000002fc0000000002fc0000000002e2000002fc00a40000000001c802fc000002a80000000000a70000000000d9000002e0025e00000000003a00b4000000b00000000002fc0000000001560000023c025e0000000000c6015c000001aa0000020000a40000, 0x2fc] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,2,170] [0x10800000000016000ec0000004200000000000200000000000200000178018a00000000024a02c4000000c9000000000002009c0000000200000228000200000000000200f80000000a0048000200020000000001f8000000020002000000000002019c00000002000000000002000000000002000000020002000000000000, 0x52000002ec00180000000000380290000001d000a8000002fc0000000000c5000000c300d30000000001da000200500070000000000002000000000188000001e801e80000000000020124000000e800000000000000000000022a000000a40002014e0000028a02d000000198000000000002000000000142004e0002, 0x2fc0000000002fc000002fc027202fc01a001a002fc000000300000000002fc000000000020000000a700c70000000002fc0130000002fc0000000002fc0000000002fc001602e0002200000000003a02fc000000b00000000002fc00ee00460238000000a900c8000000000212015c000001aa0000010202fc0000, 0x2fc] KTree.leaf KTree.leaf))) (KTree.node [0,6,36] [0x108000201b002c000020218004200020234011800120232022800d7027e018a0190020e00fc00a402c202080002026801ec0002009a011800a7027c00da00c7008801d80002020a000a0058009801f800c0001a010a00b300c0007c000002fe00be00bb0278000200be008a01b400a9009800d900a500c00300000002fc0002, 0x14802b000020170001800ee00740134013000a8013200700180017e00020230011e012e029801c200c901260070000201e4029201800180017c0049018201880088006c011a00e002980198001202f0021a0002005801c0006c02a801fe000201560078000200ee028a000202f0019800d9001201c0010002aa01fc010a0154, 0xa301b8027001fc014a027400d5001001a000c50130028000cb0282003000c301f400a000d301100026016602f400f4000200100280007401d20082013400e0026400ee011200a00002010000f00002020201580080017400b0018a01be00560002010202ee00ee02bc00f0000200d902120002020001aa00fc010200540110, 0x80248] (KTree.node [0,6,24] [0x108000200ec016000020258024e0002004000fe00020028017800020258018a000200aa02280002027e012e0002002801ec0002009a00dc0062027c01d800d70088005001ac02d8000a0002019e01f800a7001a010a00c7002c007c00c0016802a000b300c00300000002fe00be00bb029e006400a500d90062000002fc0002, 0x14802ec002000d60060000200740140000200e601280002023000600130023002a200020180017e00020220012800c901e4029201800180017c0049018201880088005e00d8000201e000a600020122021a000201c8022c000202a802600002005801c00002003401fe0002015601a6000202ac00d9001a024001fc010a01b0, 0xa3006802d600c5004e027400cb01f602e600c30080003000d30282003000020130028000020226002001a602f400f4000201d40280000200e0008200020250025601a6011202e000d6010000220002020202c80002017400b0018a01a8015800020200023c000201be005600e6015c01ac00d9015a003800fc010202b00110, 0x80248] (KTree.node [0,6,18] [0x108000201b00044000200c40178000200ae024e00020040017800020028018a000202c400fc000202dc02280002027e012e0002009a01180002027c00da0002008801d80002020a000a000202d801f800d702e8010a00020278007c00a7002a028800c7027802a000b300c00300000002fe00be00bb024400d9000002fc0002, 0x7602b00002017002cc000200d602a60002029001400002022001280002023001c4013000e401dc00020180017e000201e4029200a90180017c0049018201880088013e011a000202a800d8000201c800e800020138007800020036022a000201cc00780002005801c0000202f001fe00020156014400d902aa01fc010a0240, 0xa3014c027000cb008002d600c3004e009000d300800020000202820030005601f402e40002013002800002022600f4000200100280000201d20082000200e0003e0002011200b00002010002c800020202023800020174023e0002019000cc000201a801580002020000f0000201be005601c400d901aa0002010200380002, 0x80276] (KTree.node [0,2,192] [0x154000001a202180000000000c40240000000d0010002c800020000000000a90000024a00400000000002dc00280002000200000000000200000000000200000002020c0000000000020002000002e80000000000020000000000020000007a016800020002000202780000000200000000000200000000000200000000, 0x2fc000000000170000000380290000001d0025c025a000000d40000000002fc0000000000e4000001da02fc0000000000d500c5000000c300000000000000000000029800d70002012400000000013c01c8000002a80000000000020000026001380000007800340000000002f00012000002ac00000000000201fc, 0xa700c7000002fc0000000002fc0000000002fc000002fc02fc0000000002b802fc000002fc0000000002fc02d0019802f4000002fc02fc0000000000e002fc000002fc0000026202fc0000000002040000003a02fc00000000017400c9000002fc0000000002fc000000000048000002fc015c00000000020002fc02280148, 0x0] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,6,30] [0x1080064025800b80002004002c0000202de00640002009e0178006400ac018a000202c400fc00020028020800d7026801ec006402e801180002027c02b60002008802f800a70168000a00c7001c01f80002001a010a00c002d802a000b300c00300000002fe00be00bb029e015000c90098006400a502440300000002fc0002, 0x2300060000201700140000200e601de000202900296000200a802a40002018001c400020220012800020298007000a901e400e801800180017c0049018201880088006c0260000201ce021c000201c8021a000202a800d800e802a801c0000201cc01fe0002013801a6000202180198001c00d90144010000d001fc010a0154, 0xa302b8027000d501b802e600c5015c009000cb008001a000c30282028000d301f4002001a6011000a0000202f400f4000200100280000200b6008201a601f002640132011200ce0002010002c80002020200b0000201a800b0018a020000cc000201be023800e6004800180002015c00d90002020001d000fc010200540110, 0x80030] (KTree.node [0,6,26] [0x2000000000258000002c002c600000000002802320178009e00000000000200000000027e00000208020e000000000002009a000000d700000000028a0000000002d80000000a019e00a70000008e00c7000000980000000000020000000000c00000000002fe00000000029e00c9000000a500000000000000000000, 0x1ba000002300000000000020000000000e60000013202680000000001e600d20000018000000000000200000000006e00a9029201260000000000490182000002a800000000012a0000021c01ce0000021a0036000000000016005a000000580000000000020000000001560000019800ee00000000024002aa000000d001b0, 0xa30000000002b800c5000001100000000001a200c3000002f60000003001d60000000002260110000001f0000000f402ca0000000002060000008200b6000000000176011200000002000000000002000000000048000000b0015e00000000010600020000014800000000024a000000000170000001aa029000000054025e, 0xba] KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,6,60] [0x108008e00ec012e00a70240000e00c700d0023c016e02320178007c0258018a019002d800fc0168019e02080002008e01ec0058026e011800c0027c01d800b3008802f8000002fe000a00bb006801f800be01b8010a0056002c007c00020168028800a9027802d601ac00d901500002009802a000a500c00300000002fc0002, 0x14802ec00020194003801da007401d00002025c013200c600a8006000c902a800d8003400e400a6012001ce028e00dc02d0016e01800180017c0049018201880088006c01fe00020156016000c601e002c000d700c6022c003400d00260000201cc00780002003400d9000202f0019800a602ac01c00100009e01fc010a01b0, 0xa30226009401fc0116027401fc0034016401fc008001a001fc028200b001fc01f402e400d5011000ce00c502f400c800cb0010028000c300e0008200d301f002640132011200560164010002e00028020202ce0080017401d0018a019000cc00c600d6023c00d9004800f0003401a801ac00020200029600fc010202b00110, 0x80248] (KTree.node [0,6,48] [0x108000200ec02c00138024000de005c00d001d80002020e0178007c0258018a00a702e8024a00c7002802b60002002e01ec00cc009a011801a8027c012c008a0098015000c0020a02a000b300c001f80000001a010a00bb029e005000be014e009600020278009000a9008a01b400d9026a003000a502b80300000002fc0002, 0x14802ec0028012000380096017001d0016a0290011e000200a80060004601e000e800c900e4012801b402a8022e000201e4029201800180017c0049018201980088006c011a0046012401c000f80122021a01b4005c01a6000a00ee004600b601cc007800b00236028a002400d9016a016a00ae00b800d7004001fc010a02de, 0xa301b8021001fc01d6027001fc00e000900068008001a000d5028202e000c5004a02e400cb00b600b000c302f400f400d30010028000ae0224008200b800480264000201a800240046010000220002020202540080025002ee0096019600cc006002900136000202bc00d9004a023002a600460200014000fc010201de0110, 0x80248] (KTree.node [0,6,42] [0x10801b2021801a200d7026802c0001402400228005a00d0012e007c020e018a0190025800fc0002001e020800a7002801ec00c702d800dc00ca027c01d8008a008802f8005800f8015000c002e801f800b300c0010a000002fe00be00bb0168028800be014e009600c9008a0090000200d901b200a502440300000002fc0002, 0x220001800ee017000700028012000380002029001d000020230011e012e006e0060004601e0021e00a9013e012800dc02a800d8018001e2017c0049018201880088029801e801e002f000e80046005801c000f8005c01fe01b201560260000200ee0046000201ca028a0014001400d9002202ac0144010000ae01fc010a01b0, 0xa3029a027001b001b8021001fc0130009000d50226003000c50282026600cb01f402e000c30110003e00d302f400b0000201d400f2007400e0008200ee01f000a000d0004800f0000201000158004602020254008001be0056018a019002ee01de019600ca00600290021400d902ba01ac0002020002a600fc010202b00120, 0x80020] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,6,78] [0x1080002021802c000cc021802b600f000d002880136019e0178007c0278018a005802c400fc00c00040020800b300c001ec000002fe00be00bb027c01d8008a008802f80056020a027601a6001c01f800cc0286010a00c902b8007c000201680288006400d900020002008a01b400020098006400a502440300000002fc0002, 0x12600180136017000180002007401d00002029000a600a90138007800d7003601c400cc02f0014000e8005801c000dc01e401fe01800180017c004900ee01880088006c011a012a0236021c013601e0018e01f0013a00b8000a02c60260000201cc00d900a70268028a00c700140198007802ac01440100020e01fc010a01b0, 0xa301b8027001fc00b6027400680190009000cc0080023800180282023e013601f400f001fc01100158009202f400f400cc01be028000d500e002ee00c501f0026400cb0076013600c3010002e000d30202003a0080017401c600cc019000cc00d901020070013602bc0214004a015c01ac00020200011e00fc010202b00110, 0x80026] KTree.leaf KTree.leaf)))) (KTree.node [0,10,130] [0x218004401b0029e00bb00ea02c00270024000e8017800d00258024c0052018a02d600aa02dc003602c2009c0118002800aa00dc026802f6012c00c9020c000c027a01d8000200f801f001f80048006402b402e8020602880002005000b002d8027800020168009801b4027800a5023e026a02440300000002fc024800c00002, 0x148005201a600d3007401d00192025c008e0290013202a400a8003001c4023000e401dc010a0140020802200028004801800180017c0120004901e80182018801d8005001e000e8029801c8002c01e0021a010e013a00380260005a01cc0078000200a2016c0138008e002802d002ac0144001200b302a0005800c001600000, 0x94006800a30274014a02700038009c02900030021802b8009c008000d60020004a010e0140011000100210009c01300084001000f2009c01d2011400a00222009402e001f00262003c00b00126025401000174011000b200b000d8019000d500c802b80048021400c50036015802ba00f000cb01a8014802b0020000c302ec, 0x801be] (KTree.node [0,10,30] [0x2180044025800b8000200ea02c00260002800020178009e01ee024c0002018a020800aa02dc0002020e009c0118002800d700dc0268010e012c000202b602f8008801d800a7016802e801f8008e00c702b400980150007c00b30050030000c00300000002fe00be01b4027800bb02a0026a02440300000002fc024800c00002, 0x148005200380002007401d000e6025c00020290013202a400a8000201c40180017e01280002014002940298012000a901260180017c01c80049011c0182018800a00050026000e801ce028e000201e0021a00d8013a0002026002ae01cc0078000200a2016c013801a600020218004601c002f0000201fc00d001b001600002, 0x9402b800a3009001b80270016400cb0080003002f602b800c30130028002e4004a00d301d001f000a00210000200260084001000f2000201d2011400a00176000202e001f00262003c0002023e0254004802160002025000b000cc0200000200c801be004802140002001801ac02ba00f00002029001d002b0025e000202ec, 0x802d6] (KTree.node [0,6,120] [0x10800b300c001600000021800be00bb029e02b400be014e0178007c00ac00b80190004000fc00a4008002080002004e011800cc0110002000b4027c012c00380088000c00a901d6000a004e02e801f8013601f002b400d902d8007c0002020602880002025002560002008a01b400020098023800a500c00300000002fc0002, 0x14801c0010e0170001801c8007401a600a700a8004600c7024002a400100230014000d800e40178004e0220024e013002c6020801800180017c0049018201880088006c00de00b4029800e800f8013c02f8000c00d900d8004e001e010e004801cc005000f002d8028a004e02d0019800e8008e01c00100005801fc010a0154, 0xa30068027001fc01be0274002000b401a001fc0080003801fc02b8003000d701f402e400b40110002001ee001001c600c202200280004e0224008200900114026400b4011200a000a80100003c00e000b400d900800174021e018a019000cc00d5005e00d800c502bc00c800cb0138028e00c30200015800d30102005400c9, 0x80248] (KTree.node [0,6,108] [0x108002c026e01a200c00218006600b302400300000002fe018c00bb0068018a0190025800fc00d602dc0208005a009c01ec0138008002d600ee027c00da00ae008802f80170020a02f800a9001001f800020130010a005a002c00d90012011602880002027800260002008a02c80002009800b000a501760300000002fc0002, 0x2d0016e00c902f00018002c0074003800ae029001fe01c802300160002c00ee006001ea00c601dc00a700d0029400c701e40178007e00ae017c00490182018800d60028011a00e001e0011800ce013c022800ae005c022c00d9005a000e00c801380078016e001e028a01e00032019800f002d8007e010002aa01fc010a0154, 0xa3029a00f001fc015e027401fc0200009001fc0284003001fc028202ee002801f402ce00ae011001d0009202f400f4003800d602a6001001d20082005a01f0012800d701f002e0002c0100003c01620202025400d500d9025200c50190023800cb0126021e00c301c8023a00d302a800d80040020001aa00fc010200540110, 0x800c8] (KTree.node [0,6,90] [0x108003a002e02c000a4016802c0005c00d000a400d800980150007c0258018a00b300c000fc00000028020800bb026801ec00be014e01180056027c00da008a008801660166020a0030016c004e01f800c902e8010a000202d8007c00a4019c00d90002027802800002008a01b40002009800a000a502440300000002fc0002, 0x2a8022e00e2017002600166007401d000a900a8019801e000d400600166005801c000f400e40128012000e20070000201e4004601800180017c0049018201880088006c011a01900124024e00a702c600e800c702de00d8000a02a800a400d901cc007800020138028a0024020e0198016600120144010002aa01fc00480154, 0xa301b8027001fc01b8027401fc019c01a001fc004802d401fc0282015801b801f402e401fc011002e200a402f400f401de00100280007401d200820090025e026400d50230002400c5010001c600cb020201de00c3017400b000d300d900cc00a401800238016602bc011e012e029802120166020001aa00d70102005400a4, 0x800b0] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,6,156] [0x108000200ec003000ee024002c0005c01f60020017000d00178007c0258018a019001d600fc000200e002080136026801ec00a9009a022800d7027c003e008a008800b00002020a000a00d902e801f800ae02e8010a000202d8007c0002015e02880002027800020002009802b00002009802a000a501700300000002fc0002, 0x14802ec00d500ae003800c5004000fe00cb029001d000c300d4006000d3023000de0010008801d8012000e20070013001e4029201800180017c0049018201880088002e011a012a00d900e8006601c800e801f0026e00d8000a02a8006600b300c0007800000034019800bb0068019800be001202700100005801fc010a0154, 0xa3023002a601fc01b8014001fc0220009001fc008002d400de0282003001fc01f401880094011002e200e002f400f401fc013002800074013e0082009002a8022e01fc011200d900a7010002c800c70202016e0080017400b0018a019001c000600102023c003e01b0016000c901a8021201c40200015800fc010200540110, 0x80248] (KTree.node [0,6,126] [0x108000001b000be00bb00c402c0003a014e0096002c00d00090007c0258018a0190025800fc003a004000fa0046011001ec0002026801180038027c021000c9008802f8009000f8000a016c01f001f80002001a00d901b2020602c80002016802880064027800020002027802380002009801b200a500480300000002fc0002, 0x1ba02b000a7015602cc00c700740046003a007201d000700230006000d802300060001000ae014000f202c60208000201e4007001800180017c0049018201880088006c01e801c6020e02f800360122021a00d9013a010e0048005a0260006a02d80078000202d0007801c6008e019800580012015001c602aa01fc00b300c0, 0xa301be0056003a01b8027400d70196027201fc0290003001fc0282003001fc01f402a601b801f201c600c402f400f401fc00100280007401200082007201f0026401fc0112011e012e0100002200a800d9003a008001c80252018a019000d801c6010200c800d50138028e00c502ba021200cb020001aa00c3010201c000d3, 0x800ba] KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,10,60] [0xde0044027e024000a700ea02c00050024000c70178023201f8024c005202c40208002e007e00020168009c01ec02da0028022802680118012c00b3020c02f800c00300000000f8000a010c029e00bb02b4014e02d802880026005000f002d8008c00a9019a003001b4027800a502a001f602e60300000002fc00bc02420002, 0x14801940038003e011e01d00298025c000200720132006000a800c901c402a800e40128000202600294022001da00480036016e017c0016004901e80182018801880050012400e8006a0160011001e0005c00d800c600d7026000d001cc028c005c00a2019801380078003e004002ac01c00028000201fc0058014201a40002, 0x9400e000a3009001f000a00164009c027202d40206003e00d500b601100020004a00c502c0011002f4021000cb00c800840010022400c3015e01ae00a0020000d300240112026202c8000202e0025401700174003e029001d000cc01900090023c00d602a60214000a01a8015802ba00f0000201a801bc02b00102005c02ec, 0x80248] (KTree.node [0,10,50] [0x218004401ee01a2000200de02c000880240008a0178000e025800b800a7018a00fc01f802dc00c702c2009c002e007e000200dc0268027c02780028022802f801b601d800b302a002f800c00300000002b400be010a029e00bb005001b802d8008c00c9027600980150008a00a50064003002440300000002fc01f602e60002, 0x1ba005202cc005a007401d00192025c003e011e013202a400a8000201e002300060012800a9014002a800d80128004802600180017c028e00490036016e018802f00050012400e8014601c800020122021a022c016001100260005a01cc00c6001000a2016c0138001400d902d0019801c0024e00d70040020801c000280064, 0x10006800a300900086027000e000d5009001f000a002b800c5002602d20206003e00cb0250011002f4021000c30130028002f200f200d300c8011400a002220036015e01ae0262003c000200b40148010002c800e402ee00b001700038003e029001d00048021400d9023a00d602a600f0003001a801bc02b001de00020018, 0x8014c] (KTree.node [0,10,40] [0x218020801b00028006200ea02c001ee00c200d7017802320258024c0002018a020800aa00b80002004000fa01f802da00a702b602680118012c00c7016802f8027a01d8002800f8000a01b600c000b302a002e800c003000000005000be002a029e00bb019a009801b4027800a502a0026a0150030000000062003002420002, 0x148005200380002001801d0017002ca000200720132017e00a8000201c402300298012800c901400070022001da004801f0018000d801200049026001820188028e0050003600e8006a01c8000201e0021a00d8013a0002026002a8022a0160006200a2004601380078006c02d000d001c000120002010800580142024e0002, 0x94006800a30090014a027001a000c502720086029002b800cb008001f000a0004a00c3002601f20206021000d301300084001000f2000201d2028000a000e0000200c8011202620216003602e002540100020000e400b200b00238019000ce02ee0028004800380002029001d002ba00f00002015a00d602b00102000202ec, 0x80248] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,10,70] [0x218004401520160001000ea02c0010e00c20016017802320258007e0052018a02080258024a002802c2009c0150002800b30066026800c0012c0000020c00be0088012a00bb00f8014e027001b0002602b4001a01f8016600c9005002d6002a02880002019a009802e6027800a502a0009801b20300000002fc028000c00002, 0x14800520038001602ea01d00192025c011002900132022e00a800a901c400d200e4028e003001c2007002200016008202e80180017c01e200d701fe0182018801a6005001e800e8006a01c8008e01e0021a00d801c8002a0260005a01cc00b8002000a200fe0138002800ae003202ac01ee02f000a701080058027e01d800c7, 0x94029a00a3002601b8009201a0009c00b600b0008002b8009c0282003000ce004a00d5023e01f20020021000c5013001ae001000f200cb0130008200a0022200c3001801f0026202ce00d3029002540202017400800250025202380190000c0140012000480214008200c8029602ba00f00002015a015802b001020002011e, 0x801f0] KTree.leaf KTree.leaf))) (KTree.node [0,26,104] [0x1fa008e015201a20098021802c002c40240019c00c002320000026801ec018a029e00aa024a008800400208020c0028003400bb009a011802e8010c00da004e027a012a011000f802f8019c00a5015c0010001a01f8009801b402b20226002a007a00c00168000002fc027802fc0100026a015001b800940062017602420002, 0x1ba02b0023002a402ea0016019202ca0058029001d0005800a801d401b000d200600180017c01c200c600e201da00d000a7007001240120020c02580182018802a8022c011a02de006a00c7013801e000e8003401c801240088005a00d80058014400a2001001ca028a01b002d0019800ec02f000b402d802aa01c000d000b3, 0x284006800ec0048014a0270011002e40272010600a3016200100080003001d402b80074017001f2002001f0026400c5025e02f200f201000130028000b400e002840220011200a000cb00cc002201e60202003a0048025000b0015c019002c4029800c3023801480054023a013e02ba0212017001a801580074020000d30138, 0x80248] (KTree.node [0,10,160] [0x286004401b00240003600ea02c000200240003e017800d0025800b800520130020800aa00e0007a02c2009c01ec02da00d7022802680206012c001e020c0256027a01d8005c00f802f8010c0048000e02b402e802d800f000620050015802d8007a0002016800980150008a00a502a0026a01700300000002fc00bc02420002, 0x1ba0258003800c5004001d00192025c00cb00720132006000a800c301c4023000e4012e00d30140000e0220012800480180001e017c0120004900500182018802880050011a00e8029801c8007a0122009800d8013a00b30260005a01cc028c000000a201980138029e00bb02d002ac00960012001e0276005801c001a40002, 0x94006800a301c6014a027001de009c009002d4021801e6009c008001100188004a006001e8011002e20210009c0130028002f201c8002e01d202a800a0022200a700240112026202c800c7003602540100017400e400b200b0014601900058023c02b80156021400c901a802c002ba00f0001001a801aa02b0020000d50018, 0x800d6] (KTree.node [0,10,150] [0x21800440152016600ce00ea02340018024000e8017801f602e6024c003e018a0208025802dc009802c2009c011800e000c900dc02680088012c00b0022802f80100012a004000b600b001f8017600d702b4001a00ce0288006c019c00b802d8008c0002015e01ae01b4020000a502a0009802440300000002fc024801700002, 0xd00052003800cb007401d00192025c00c30040013202a400a800d301c400d200600128001801c20070027e01d80048020e0180017c01e2004901e80182006c01500050012400e8002e007e006c0168021a00d801c800200260005a01cc007800b300a2016c013802f000000032019801c0006800bb0108014e027001600026, 0x94029a00a300900230009201a0009c0140003000e602b8009c028202960020004a003c0280011002f402100060011e0084029800f200880130011400a00222009402e002a80262003c009202500254020202c800a702d002520238001600c700c802ae00480214000a01fe015802ba010400d501a801bc02b000c600c502ec, 0x801b8] (KTree.node [0,10,140] [0x108004401520160008c00ea02c00050016600ce008002320258024c0052018a011002e6024a00600040009c01ec02da00aa00dc02680118012c00a9020c01f0008801d8000200f8000a010c02c800d902b4001a01f8007c0002005000f000ce02880002019a009801b4027800a501a801ae01b20200000002fc00bc02420002, 0x1480052003800c302ea00d00170025c00d30072013202a400a8001a01c4023000e4002800ce01400294022001da001802280070017c01e20049011c018201880088005001e800e8006a01c800d901e0021a00d8007e006a016802a801cc028c002000a2016c0138007800b302d002ac00c002f0000001fc0058014201a400bb, 0x94006800a3009001b802700164009c027202d4006001a0009c0282003002e4004a009c01b8029600200120003a01300084001000f2009c011e008200a000e00088002401120262003c00d902e002540100017400e4025000b000cc01900058023c01980238021400d500c801ac02ba00f000c501fe015801b0010200cb02ec, 0x80248] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,26,78] [0x108003a02e801a200ac021802b602c40208028802dc019e00b3026801ec0178007a0098024a027c00400066020c02f80300000002fe00be02e8010c0228028a01b8012a002c00f80276019c00bb01a0008c028602d6009801b4005002120110007a02440168000002fc02480210029c01d6008601b8009402a0000201f00002, 0x126021e023002a4001801da02a802ca00e4029000a600a90070007801e40036016e0180017c014000f2005801da006c00d701fe012400e80160013c00ee004602a8022c01e8012a00d0000201cc01e0018e0034019800b8001402c600fe00580144026000a70268028a015402d000de00ec02c001d800c4020e000e00d000c7, 0x284003002c8004c00b60256011002e4009001a200a3016202f40080023e01d4028000f00224015e01ae01f0026400cb02ca014800f20204013002ee00b400b0003801740076013600c300cc02e001620230003a02bc025001c6015c01580128010400d302960148005400c8024a01800212019401a8011e007401d00002025c, 0x80026] (KTree.node [0,10,170] [0x218011000200160002a00ea02c002f600c200d70130023200ac024c007c018a00fc00aa02dc00c902c2009c0206003e001e00b6026801ea01d8002a020c02f800ce01d800d9023e02e802be00f0010e01a8015801f8007c0002005001be002a008c0002019a026c01b4027800a50064026a02440300000002fc00d602a60002, 0x148005202cc00d5007401d00192025c00c500de0132027e00a800cb014002f800e4012800c30140001e010e012000d30050018002d802880049011c01820188008e00d901240098006a013c00b301e0021a022c013a00000260005a01cc029e00bb00a2014e0138028a001e009002ac01c00166006a028602d601b0004e0036, 0x270012800a300900296027001e6009c00800186018802b8009c01e8003002e4004a009c012601f202f401c800a701d40084001000f200c701d2011400a0022200d90036016e02620016001e002200b001c0017400e401fe00b0015601a6002a00ee02c00048024000a900c801ac02ba00f0010e015a01bc02580102007c02ec, 0x800ba] KTree.leaf KTree.leaf) KTree.leaf)) (KTree.node [0,30,90] [0x108003a01b0028800b300ea02c0016802dc002800580232011800cc00e80178007a00c0024a000002fe000c00a2029e009e00be0268009600560026009000140088016600bb028602d6006402780074016a02e80020014400d900500200024400f60000019a024801fc0226009c01aa01f001b201b000020274000202060002, 0x5e02b000e2007002ea012001ce01dc00d700360132002600a80080001e005801c0017c004401fe0120015601a6004901e0007000da0120008e000c0182018800a00056018e0190006a007800a702c600e8011a002800d900e8009e0144006a007a00a2008e0138012e00c700f802f800b402f0006a00e8001e010e002c00e8, 0x18e01900008004401b800ce01b00090023e00c4001001a000a3008001580074004a001400d001140056002000ce02e001640196021000cb029000820080025e001e013200d6026201ee000c01c600f60220012800c302500296008001e600e200fc0148023800aa00cc01e801dc02ba00f000d30074021e00f801020080009c, 0x80256] (KTree.node [0,26,156] [0x1fa003a015201a20258021802c002c401f6002002dc0232000e026801ec018a007a00aa024a008800400208020c011600a000a9009a011802e8010c00da028a027a012a02d800f802f8019c00a50238008c001a01f8009801b402b20212002a007a00c00168000002fc01be02b0029c026a015001b800940062000202420002, 0x1ba02b0023002a402ea01da019202ca0220029001d000c3009e011801e400d200600180017c01c200f200e201da029800d300700124001e01f8013c0182018802a8022c011a012a006a00b3013801e000e80034026e01500014005a00d80058014400a2000001ca028a01b002d0019800ec014e027000c402aa01c000d000bb, 0x28400d60060004c014a0270011002e4027201a200a3016200100080003001d401860188022401f2002001f00264003402ca02f200f201000130028000b4005e00d80174011200a000d500cc002201620202003a0048025000b0015c02ae01c0010400c5023801480054023a024a02ba0212017001a801580074023600cb025c, 0x80248] (KTree.node [0,26,130] [0x1fa00be018c01a200ac0218004202c4020800a40090023200bb026801ec018a02d600dc024a027c004000fa020c02f8003400c9009a001002e8010c00da008602b4012a002c00f8000a019c00a5006402e0001a0100009801b402b202560064007a02440168000002fc024801fc00c8026a004801b80094006201ae02740002, 0x1ba01b0023002a402ea004601c402ca00e40290013200d3007000dc017800d200600180017c01c200fe011c01da006c00490292012400e8011c02280182008802a8022c011a000e00a400d901cc01e0021a0034019800240050005a00d80058014400a200b301fc028a015402d0016a00ec02c000b402a002aa00c000d00000, 0x284003000ec0018014a0170011002e40272013600a3016202f4008002d201d402800074014001f2002001f0026400d50296002400f202040130008200b400b0018c01e8011200a000c500cc0022021e023c003a02bc02500252015c015801c4026000cb013801480054023a016e02ec0212019401a801aa007401d000c30108, 0x800ba] KTree.leaf KTree.leaf) KTree.leaf) (KTree.node [0,30,120] [0x108007c00ac0160000000ea00be0168029e00ac00be02320096002a002600dc01a6027c024a00bb020c02d600a202da0036016c011000200138008202b4003802f6007c00a50168000a00c8022600d901ac026c01f801b2006200260200020603000000019a025600620190009c00d6014c01b201b00002023e000202420002, 0x5802a4010e007002ea012000e401a600d30072013200dc00a8008e00700230017c00d80056011c0190029801da00c702c60070011c013c004a0082018201ee00a0007c0260008e006a012e00d900f8016c00360014002a00e802ac010e006a003800a2003c0138028800b302d0004401a8008e006a005800d00142010000e8, 0x800680008011001be02e40020003c027200680196003800a301d4003000ea004a001e00d000d600a001ee010e01c600c20220003c00c500b400820080017400e401320112026200ac00d901e800a80100021400cb012601ac00f8020001100030005e00d800e400cc00c8004a02ba028e00c3003601d000260102008000fa, 0x80158] KTree.leaf KTree.leaf))))))

private def aff3Words_1 : List Nat := [0x201000108013a0002021000320002000200020002000200020002011a01280002000200020214003000020226001e00020002000200020002000200020002000200020002023a0008000200020002022e00140002000200020002000200020002000200020002000200020002000200020002000200020002000200350000, 0x14c003e023e023200120114012e002a01ec00e8015c01c6023e023e023e01fc0048023e00f0015200ac00de0164023e01f0005400d8016a023e012000370126000200d6016e01f20050000200dc0168019400ee0156000201fe0044000200020002000200ea0158005a021c011201320234000e0002020200f4015000020002, 0x23e023e023e023e023e023e023e023e023e023e010c023e023e023e023e023e023e023e023e022c0018023e023e023e0238000c023e023e023e023e023e023e023e023e023e023e023e0228001a023e0216002c023e023e023e0118012c023e023e023e023e023e023e023e020e0036023e0106013e014000c4023e023e00f6, 0x33023e]
private def aff3Words_3 : List Nat := [0xc6000200b2013a0002019202100046009c017e000201a6011a005e01c20128012c008000be000202260186000201ce01720002007400d2005a01de016200680066023a0002018800080112022e017a0002001400c800020222005e0002010e01e6000201da00020002006800fc00020072004c003501b402400000023e0002, 0x14c0232001801140012001e0058015c017e01ec00e60054007e0048017201a401fa000c00ac016600d80198005400a6016c01ee01200120011e0037012201260066005200d400e001f200ae00ba00da01940174004600a2000801fe01c80078015a005a000200ea01e801680234013200ae000e00f400c00200017e00c80100, 0x3301f401d4017e014a01d8017e023e006c017e00600138017e01e20024017e0178022c017e00cc0018006e023800b8017e000c01e0005800a80062006c017401cc017e00ce0078010c00c0001a017e018201c00060011800840128012c009a017e00c201aa0080003600b4017e0106018e017e0180014000be00c2004000cc, 0x6008c]
private def aff3Words_5 : List Nat := [0x192003400fe013a006a00b00210003c01b000ae011a01a601c201ba003e012801860080008a00720212007600d2001e008000a601ce006600e20002018a023a01dc0162000200ba0008017a003600020208001400c8005e0002003c00b40222006a000201340072014801da003501f801d000fc02400000023e01b600900002, 0xf6003e002a00760012015c012e01c6007601ec00e601fc007e0014015401a400ac00de00c800f001f001980164003601200120011e016a003700d6012201260126003c00dc00ae0050015600220168019400a200ec000201c80044015a005a0002007a011200ea02340002021c02020150000e0002017e004200f201080002, 0x70004e0033006c00f801d4010c007601d600240192020a007601e2021e022c00380076021000cc0238018c007600e40064000c00b60076015e01e00078019a00700228017401ca002e008401bc01c000c0011800ac00860084009a012c00420096020a00360190000801ac0142020c00b40076013e014e020400c200760232, 0x6014a]
private def aff3Words_13 : List Nat := [0x17c002c011a013a0082008a0032021401b00136022601a6000201ce01720128005c019e01b801de003000bc018a001e00280002007400d2022e00ca00a401e8003c00e0002200ba0008013600350106006a0014017a007201480206018e01f8005c01b4010e0000023e01da023e01f601d000fc014a0070004a0002006c0002, 0x14c020401a401fc0230016400f0021800ac00de00e60042007e0160016c009e00480120011e015200b6016e01640052003701ee00dc00d8018a00ee0122012601fe01a200d400e001c80018015a005a01940028015600dc0010004400a2004200f4007a000200c601e801000108011000b202340088009402000150009c0002, 0x1e4004e00b2003a00f801d400cc022c01d6013a0033010a02380060021e0160020a0058019c01760018017401cc00280218022800b6018400e40062008800a801e4011800ce00780010009a001a010a0096002c020e00b401be0106012c021400c4002801aa00f6004001ac01b80012018e0130002a014000580180002801c6, 0x6008c]
private def aff3Words_15 : List Nat := [0xc6005e00fe008a000200b00210010e01b00072008401a600d2009a00120128012c01de01b80002018a0186007a001e0080007201ce017a00ea0062020800100066005e0035010e023a002601da00300142001400fc01460078003c0180022202400000013401b6017e004e0076004200fa01460144000201f8000200900002, 0x1a4003e00180054023000d800ac002a001201ec00e600e4007e003600540120011e011e003400d600b601f200de00370168005400d6016a00380062012201260078003c01c800a80050005a003c021c019400ba0010009c00ae020200a200500018007a015600ea01080022019200340088023400500014009c015000c800ae, 0x6020a00060034014a022c003e0048006c013a000c0138003301e201e000b000380010009c00cc00780114002c0228010c00c000b600760088006200600118006600e6017401ca004800840096007e00360190001401bc0142012801800042009e00f601aa00ac009a00120038020c00b40026013e015c003000c200600076, 0x60024]
private def aff3Words_39 : List Nat := [0xc6002c0144013a014801920208003c009201e6004401360012004c01da011a005c007201b800f40030004c010e022402400000023e00d2017e004e019e0068006600e0004000ba01d8004e00280138011001e4002400b2020a003c000e00cc005c0070010e0002002a0068018c0140016000fc005800a801f8000200900002, 0xdc00ae00d601560012016401140218005201ec007c003701c4005a007400280048001c023400f000b60042016400ca0014017e00e4016a0108006200b20126008801b0016e00e0009c001c00220168012a00ba00ec008a0008021400a2007c001e01c8003500ea01e8009a021c00a6005a000e01620014018a015000280022, 0x601f40216008c00880084012a012c006c013a0006010a0082006001ae0012003800b40032010600180154018000080092000c00b600ac00e40232001e019a002a00e6005800780033007e0228010a00c0002c017201bc01540060011600de009e000e005400a600d8009600380036018e011e013e00d6003000c2004000bc, 0x6001c]
private def aff3Words_65 : List Nat := [0x17c01b60144013a00760192003201d401b0000c006c009c001a0138003e0128002401c201b80028003000bc0018001e0048002401ce0170018c006200a401e0006600e0001000ba00080078000c00300228022e00c80216004a020600840222005c00ac010e000201aa01da001e00960072014600b40002004a010200900002, 0xf6003e010800980230021001140218006a01ec00e60012007e0060011a01a401fa008a00c801520186019801640082004201ee00d200d80012019e0120011c0162003200d4023a01f2003e004601680194017a0156002a003c01fe01a001e6005c007a002a00ea01e80058021c011000fc0234007801f8004200f202400000, 0x204004e00060012014a006e002a001a01d6015c0006010a00160060021e0048020a002400f000cc022a00de002c00080054000c00b6003a00e40062012600a8003c016e017401ca0018006e001a00ae00c0002c002201bc01be00a2012c001801c8001e0098005a000801ac01320036018e0052013e014001500180003300c6, 0x6008c]

private theorem e4Sub_0_ok : e4Sub_0.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_1_ok : e4Sub_1.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_2_ok : e4Sub_2.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_3_ok : e4Sub_3.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_4_ok : e4Sub_4.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_5_ok : e4Sub_5.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_6_ok : e4Sub_6.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_7_ok : e4Sub_7.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_8_ok : e4Sub_8.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_9_ok : e4Sub_9.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_10_ok : e4Sub_10.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_11_ok : e4Sub_11.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_12_ok : e4Sub_12.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_13_ok : e4Sub_13.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_14_ok : e4Sub_14.all checkE4NodeHi = true := by decide +kernel
private theorem e4Sub_15_ok : e4Sub_15.all checkE4NodeHi = true := by decide +kernel

private theorem canE4_ok : canE4Tree.all checkE4NodeHi = true := by
  have h0 : e4Sub_0.all checkE4NodeHi = true := e4Sub_0_ok
  have h1 : e4Sub_1.all checkE4NodeHi = true := e4Sub_1_ok
  have h2 : e4Sub_2.all checkE4NodeHi = true := e4Sub_2_ok
  have h3 : e4Sub_3.all checkE4NodeHi = true := e4Sub_3_ok
  have h4 : e4Sub_4.all checkE4NodeHi = true := e4Sub_4_ok
  have h5 : e4Sub_5.all checkE4NodeHi = true := e4Sub_5_ok
  have h6 : e4Sub_6.all checkE4NodeHi = true := e4Sub_6_ok
  have h7 : e4Sub_7.all checkE4NodeHi = true := e4Sub_7_ok
  have h8 : e4Sub_8.all checkE4NodeHi = true := e4Sub_8_ok
  have h9 : e4Sub_9.all checkE4NodeHi = true := e4Sub_9_ok
  have h10 : e4Sub_10.all checkE4NodeHi = true := e4Sub_10_ok
  have h11 : e4Sub_11.all checkE4NodeHi = true := e4Sub_11_ok
  have h12 : e4Sub_12.all checkE4NodeHi = true := e4Sub_12_ok
  have h13 : e4Sub_13.all checkE4NodeHi = true := e4Sub_13_ok
  have h14 : e4Sub_14.all checkE4NodeHi = true := e4Sub_14_ok
  have h15 : e4Sub_15.all checkE4NodeHi = true := e4Sub_15_ok
  have htop : canE4Tree.all checkE4NodeHi = true := by
    simp only [canE4Tree, KTree.all, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    decide +kernel
  exact htop

private def KTree.left {α : Type} : KTree α → KTree α
  | .leaf => .leaf
  | .node _ _ l _ => l

private def KTree.right {α : Type} : KTree α → KTree α
  | .leaf => .leaf
  | .node _ _ _ r => r

private theorem canE3_ll_ok : canE3Tree.left.left.all (checkAff4Node canE4Tree) = true := by decide +kernel
private theorem canE3_lr_ok : canE3Tree.left.right.all (checkAff4Node canE4Tree) = true := by decide +kernel
private theorem canE3_rl_ok : canE3Tree.right.left.all (checkAff4Node canE4Tree) = true := by decide +kernel
private theorem canE3_rr_ok : canE3Tree.right.right.all (checkAff4Node canE4Tree) = true := by decide +kernel

private theorem canE3_ok : canE3Tree.all (checkAff4Node canE4Tree) = true := by
  have hll := canE3_ll_ok
  have hlr := canE3_lr_ok
  have hrl := canE3_rl_ok
  have hrr := canE3_rr_ok
  have htop :
      (match canE3Tree with
       | .leaf => true
       | .node k v l r =>
         checkAff4Node canE4Tree k v &&
         (match l with | .leaf => true | .node kl vl _ _ => checkAff4Node canE4Tree kl vl) &&
         (match r with | .leaf => true | .node kr vr _ _ => checkAff4Node canE4Tree kr vr)) = true := by
    decide +kernel
  cases h : canE3Tree with
  | leaf => rfl
  | node k v l r =>
    rw [h] at hll hlr hrl hrr htop
    simp only [KTree.left, KTree.right] at hll hlr hrl hrr
    simp only [KTree.all, Bool.and_eq_true] at htop ⊢
    refine ⟨⟨htop.1.1, ?_⟩, ?_⟩
    · cases hl : l with
      | leaf => rfl
      | node kl vl ll lr =>
        rw [hl] at hll hlr htop
        simp only [KTree.left, KTree.right] at hll hlr
        simp only [KTree.all, Bool.and_eq_true]
        exact ⟨⟨htop.1.2, hll⟩, hlr⟩
    · cases hr : r with
      | leaf => rfl
      | node kr vr rl rr =>
        rw [hr] at hrl hrr htop
        simp only [KTree.left, KTree.right] at hrl hrr
        simp only [KTree.all, Bool.and_eq_true]
        exact ⟨⟨htop.2, hrl⟩, hrr⟩

private theorem aff3_all_ok :
    (checkAff3ForD 1 canE3Tree aff3Words_1 &&
     checkAff3ForD 3 canE3Tree aff3Words_3 &&
     checkAff3ForD 5 canE3Tree aff3Words_5 &&
     checkAff3ForD 13 canE3Tree aff3Words_13 &&
     checkAff3ForD 15 canE3Tree aff3Words_15 &&
     checkAff3ForD 39 canE3Tree aff3Words_39 &&
     checkAff3ForD 65 canE3Tree aff3Words_65) = true := by decide +kernel

private lemma aff3_1_ok : checkAff3ForD 1 canE3Tree aff3Words_1 = true := by
  have h := aff3_all_ok; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1
private lemma aff3_3_ok : checkAff3ForD 3 canE3Tree aff3Words_3 = true := by
  have h := aff3_all_ok; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.2
private lemma aff3_5_ok : checkAff3ForD 5 canE3Tree aff3Words_5 = true := by
  have h := aff3_all_ok; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.2
private lemma aff3_13_ok : checkAff3ForD 13 canE3Tree aff3Words_13 = true := by
  have h := aff3_all_ok; simp only [Bool.and_eq_true] at h; exact h.1.1.1.2
private lemma aff3_15_ok : checkAff3ForD 15 canE3Tree aff3Words_15 = true := by
  have h := aff3_all_ok; simp only [Bool.and_eq_true] at h; exact h.1.1.2
private lemma aff3_39_ok : checkAff3ForD 39 canE3Tree aff3Words_39 = true := by
  have h := aff3_all_ok; simp only [Bool.and_eq_true] at h; exact h.1.2
private lemma aff3_65_ok : checkAff3ForD 65 canE3Tree aff3Words_65 = true := by
  have h := aff3_all_ok; simp only [Bool.and_eq_true] at h; exact h.2

/- Soundness proofs -/

private lemma sub390_cast (x anc : Nat) (hx : x < 390) (hanc : anc < 390) :
    ((sub390 x anc : Nat) : V390) = (x : V390) - (anc : V390) := by
  have hle : anc ≤ x + 390 := by omega
  simp only [sub390, ZMod.natCast_mod]
  rw [Nat.cast_sub hle, Nat.cast_add, show ((390 : Nat) : V390) = 0 by decide, add_zero]

private def IsTernSum (anc : Nat) : List Nat → V390 → Prop
  | [], s => s = 0
  | y :: ys, s =>
    IsTernSum anc ys s ∨
    IsTernSum anc ys (s - ((y : V390) - (anc : V390))) ∨
    IsTernSum anc ys (s + ((y : V390) - (anc : V390)))

private lemma isTernSum_to_finsets {anc : Nat} :
    ∀ {R : List Nat} {s : V390},
      (∀ z ∈ R, z < 390) → R.Nodup → IsTernSum anc R s →
      ∃ P Q : Finset V390, Disjoint P Q ∧
        (∀ x ∈ P, ∃ r ∈ R, (r : V390) = x) ∧
        (∀ x ∈ Q, ∃ r ∈ R, (r : V390) = x) ∧
        (∑ x ∈ P, (x - (anc : V390))) - (∑ x ∈ Q, (x - (anc : V390))) = s := by
  intro R; induction R with
  | nil =>
    intro s _ _ hs
    exact ⟨∅, ∅, Finset.disjoint_empty_left _, by simp, by simp, by simp [IsTernSum] at hs; simp [hs]⟩
  | cons y ys ih =>
    intro s hlt hnd hs
    rw [List.nodup_cons] at hnd
    have hlt_y : y < 390 := hlt y (List.mem_cons_self ..)
    have hlt_ys : ∀ z ∈ ys, z < 390 := fun z hz => hlt z (List.mem_cons_of_mem _ hz)
    have hnotmem : ∀ {A : Finset V390}, (∀ x ∈ A, ∃ r ∈ ys, (r : V390) = x) → (y : V390) ∉ A := by
      intro A hA hyA
      obtain ⟨r, hr, hry⟩ := hA _ hyA
      have hrv := congrArg ZMod.val hry
      rw [ZMod.val_natCast_of_lt (hlt_ys r hr), ZMod.val_natCast_of_lt hlt_y] at hrv
      subst hrv; exact hnd.1 hr
    rcases hs with h0 | h1 | h2
    · obtain ⟨P, Q, hd, hP, hQ, hsum⟩ := ih hlt_ys hnd.2 h0
      exact ⟨P, Q, hd, fun x hx => let ⟨r, hr, he⟩ := hP x hx; ⟨r, List.mem_cons_of_mem _ hr, he⟩,
        fun x hx => let ⟨r, hr, he⟩ := hQ x hx; ⟨r, List.mem_cons_of_mem _ hr, he⟩, hsum⟩
    · obtain ⟨P, Q, hd, hP, hQ, hsum⟩ := ih hlt_ys hnd.2 h1
      have hyP := hnotmem hP; have hyQ := hnotmem hQ
      refine ⟨insert (y : V390) P, Q, Finset.disjoint_insert_left.mpr ⟨hyQ, hd⟩, ?_, ?_, ?_⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxP
        · exact ⟨y, List.mem_cons_self .., rfl⟩
        · let ⟨r, hr, he⟩ := hP x hxP; exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · intro x hx; let ⟨r, hr, he⟩ := hQ x hx; exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · rw [Finset.sum_insert hyP]; linear_combination hsum
    · obtain ⟨P, Q, hd, hP, hQ, hsum⟩ := ih hlt_ys hnd.2 h2
      have hyP := hnotmem hP; have hyQ := hnotmem hQ
      refine ⟨P, insert (y : V390) Q, Finset.disjoint_insert_right.mpr ⟨hyP, hd⟩, ?_, ?_, ?_⟩
      · intro x hx; let ⟨r, hr, he⟩ := hP x hx; exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxQ
        · exact ⟨y, List.mem_cons_self .., rfl⟩
        · let ⟨r, hr, he⟩ := hQ x hxQ; exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · rw [Finset.sum_insert hyQ]; linear_combination hsum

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
    {s : V390} (hts : IsTernSum anc R s)
    (heq : (∑ x ∈ Xp, x) - (∑ x ∈ Xm, x) = s + (w : V390) * (anc : V390)) :
    False := by
  have hRlt : ∀ z ∈ R, z < 390 := fun z hz => hSlt z (hRsub z hz).1
  obtain ⟨P, Q, hPQ, hPR, hQR, hPQsum⟩ := isTernSum_to_finsets hRlt hRnd hts
  have hPsub : P ⊆ B.erase (anc : V390) := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := hPR x hx
    refine Finset.mem_erase.mpr ⟨fun heq' => ?_, hSB r (hRsub r hr).1⟩
    have hv := congrArg ZMod.val heq'
    rw [ZMod.val_natCast_of_lt (hRlt r hr), ZMod.val_natCast_of_lt (hSlt anc hancS)] at hv
    exact (hRsub r hr).2 hv
  have hQsub : Q ⊆ B.erase (anc : V390) := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := hQR x hx
    refine Finset.mem_erase.mpr ⟨fun heq' => ?_, hSB r (hRsub r hr).1⟩
    have hv := congrArg ZMod.val heq'
    rw [ZMod.val_natCast_of_lt (hRlt r hr), ZMod.val_natCast_of_lt (hSlt anc hancS)] at hv
    exact (hRsub r hr).2 hv
  have hXpsub : Xp ⊆ B.erase (anc : V390) := fun x hx =>
    Finset.mem_erase.mpr ⟨hdisjPS x hx anc hancS, hXpB hx⟩
  have hXmsub : Xm ⊆ B.erase (anc : V390) := fun x hx =>
    Finset.mem_erase.mpr ⟨hdisjMS x hx anc hancS, hXmB hx⟩
  have hdisjXpQ : Disjoint Xp Q := Finset.disjoint_left.mpr fun x hxP hxQ => by
    obtain ⟨r, hr, rfl⟩ := hQR x hxQ; exact hdisjPS _ hxP r (hRsub r hr).1 rfl
  have hdisjXmP : Disjoint Xm P := Finset.disjoint_left.mpr fun x hxM hxP => by
    obtain ⟨r, hr, rfl⟩ := hPR x hxP; exact hdisjMS _ hxM r (hRsub r hr).1 rfl
  have hne : Xp ∪ Q ≠ Xm ∪ P := by
    obtain ⟨x0, hx0⟩ := hXpNE
    intro hequ
    have hx0in : x0 ∈ Xm ∪ P := by rw [← hequ]; exact Finset.mem_union_left _ hx0
    rcases Finset.mem_union.mp hx0in with hxM | hxP
    · exact Finset.disjoint_left.mp hdisjPM hx0 hxM
    · obtain ⟨r, hr, rfl⟩ := hPR x0 hxP; exact hdisjPS _ hx0 r (hRsub r hr).1 rfl
  have hsumEq : (∑ x ∈ Xp ∪ Q, (x - (anc : V390))) = ∑ x ∈ Xm ∪ P, (x - (anc : V390)) := by
    have hXp : (∑ x ∈ Xp, (x - (anc : V390))) = (∑ x ∈ Xp, x) - (Xp.card : V390) * (anc : V390) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hXm : (∑ x ∈ Xm, (x - (anc : V390))) = (∑ x ∈ Xm, x) - (Xm.card : V390) * (anc : V390) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_union hdisjXpQ, Finset.sum_union hdisjXmP, hXp, hXm, hw, Nat.cast_add]
    linear_combination heq - hPQsum
  exact hnc (anc : V390) (hSB anc hancS) (Xp ∪ Q) (Finset.union_subset hXpsub hQsub)
    (Xm ∪ P) (Finset.union_subset hXmsub hPsub) hne hsumEq

private lemma evalTernaryAux_sound {anc : Nat} (hanc : anc < 390) :
    ∀ (R : List Nat) (t s1 s2 : Nat) (hasD : Bool),
      (∀ z ∈ R, z < 390) → R.Nodup →
      evalTernaryAux anc R t s1 s2 hasD = true →
      ∃ P Q : Finset V390, Disjoint P Q ∧
        (∀ x ∈ P, ∃ r ∈ R, (r : V390) = x) ∧
        (∀ x ∈ Q, ∃ r ∈ R, (r : V390) = x) ∧
        (hasD = true ∨ P.Nonempty ∨ Q.Nonempty) ∧
        ((s1 : V390) + ∑ x ∈ P, (x - (anc : V390))) = (s2 : V390) + ∑ x ∈ Q, (x - (anc : V390)) := by
  intro R; induction R with
  | nil =>
    intro t s1 s2 hasD _ _ h
    simp only [evalTernaryAux, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨∅, ∅, Finset.disjoint_empty_left _, by simp, by simp, Or.inl h.1, ?_⟩
    simp only [Finset.sum_empty, add_zero]
    have h1 : ((s1 % 390 : Nat) : V390) = ((s2 % 390 : Nat) : V390) := by rw [h.2]
    simpa only [ZMod.natCast_mod] using h1
  | cons y ys ih =>
    intro t s1 s2 hasD hlt hnd h
    rw [List.nodup_cons] at hnd
    have hylt : y < 390 := hlt y (List.mem_cons_self ..)
    have hyslt : ∀ z ∈ ys, z < 390 := fun z hz => hlt z (List.mem_cons_of_mem _ hz)
    have hnotmem : ∀ {A : Finset V390}, (∀ x ∈ A, ∃ r ∈ ys, (r : V390) = x) → (y : V390) ∉ A := by
      intro A hA hyA
      obtain ⟨r, hr, hry⟩ := hA _ hyA
      have hrv := congrArg ZMod.val hry
      rw [ZMod.val_natCast_of_lt (hyslt r hr), ZMod.val_natCast_of_lt hylt] at hrv
      subst hrv; exact hnd.1 hr
    simp only [evalTernaryAux] at h
    split_ifs at h with h1 h2
    · obtain ⟨P, Q, hd, hP, hQ, _, hsum⟩ := ih (t / 3) (s1 + sub390 y anc) s2 true hyslt hnd.2 h
      have hyP := hnotmem hP; have hyQ := hnotmem hQ
      refine ⟨insert (y : V390) P, Q, Finset.disjoint_insert_left.mpr ⟨hyQ, hd⟩, ?_, ?_,
        Or.inr (Or.inl ⟨(y : V390), Finset.mem_insert_self ..⟩), ?_⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxP
        · exact ⟨y, List.mem_cons_self .., rfl⟩
        · let ⟨r, hr, he⟩ := hP x hxP; exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · intro x hx; let ⟨r, hr, he⟩ := hQ x hx; exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · rw [Finset.sum_insert hyP]; push_cast at hsum
        rw [sub390_cast y anc hylt hanc] at hsum; linear_combination hsum
    · obtain ⟨P, Q, hd, hP, hQ, _, hsum⟩ := ih (t / 3) s1 (s2 + sub390 y anc) true hyslt hnd.2 h
      have hyP := hnotmem hP; have hyQ := hnotmem hQ
      refine ⟨P, insert (y : V390) Q, Finset.disjoint_insert_right.mpr ⟨hyP, hd⟩, ?_, ?_,
        Or.inr (Or.inr ⟨(y : V390), Finset.mem_insert_self ..⟩), ?_⟩
      · intro x hx; let ⟨r, hr, he⟩ := hP x hx; exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxQ
        · exact ⟨y, List.mem_cons_self .., rfl⟩
        · let ⟨r, hr, he⟩ := hQ x hxQ; exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · rw [Finset.sum_insert hyQ]; push_cast at hsum
        rw [sub390_cast y anc hylt hanc] at hsum; linear_combination hsum
    · obtain ⟨P, Q, hd, hP, hQ, hne, hsum⟩ := ih (t / 3) s1 s2 hasD hyslt hnd.2 h
      exact ⟨P, Q, hd,
        fun x hx => let ⟨r, hr, he⟩ := hP x hx; ⟨r, List.mem_cons_of_mem _ hr, he⟩,
        fun x hx => let ⟨r, hr, he⟩ := hQ x hx; ⟨r, List.mem_cons_of_mem _ hr, he⟩,
        hne, hsum⟩

private lemma checkColl390_sound {B : Finset V390}
    (hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {L : List Nat} (hLlt : ∀ z ∈ L, z < 390) (hLnd : L.Nodup)
    (hLB : ∀ z ∈ L, (z : V390) ∈ B) {w : Nat} (hw : checkColl390 L w = true) :
    False := by
  simp only [checkColl390] at hw
  cases hm0 : (L.length == 0) with
  | true => rw [hm0] at hw; simp at hw
  | false =>
    rw [hm0] at hw; simp only [Bool.false_eq_true, ↓reduceIte] at hw
    cases hget : L[w % L.length]? with
    | none => rw [hget] at hw; exact Bool.noConfusion hw
    | some anc =>
      rw [hget] at hw
      have hpos : 0 < L.length := by cases L with | nil => simp at hm0 | cons _ _ => simp
      have hilt : w % L.length < L.length := Nat.mod_lt _ hpos
      have hanc_eq : L[w % L.length] = anc := by
        rw [List.getElem?_eq_getElem hilt] at hget; exact Option.some.inj hget
      have hancL : anc ∈ L := hanc_eq ▸ List.getElem_mem hilt
      have hRsub : ∀ z ∈ L.eraseIdx (w % L.length), z ∈ L ∧ z ≠ anc := by
        intro z hz
        obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp hz
        have hkl : k < L.length - 1 := by simpa [List.length_eraseIdx_of_lt hilt] using hk
        rw [List.getElem_eraseIdx] at hzk
        split_ifs at hzk with hlt_k
        · refine ⟨hzk ▸ List.getElem_mem (by omega), fun heq => ?_⟩
          have h1 : L[k]'(by omega) = L[w % L.length]'hilt := hzk.trans (heq.trans hanc_eq.symm)
          have h2 := (List.nodup_iff_injective_getElem.mp hLnd) (a₁ := ⟨k, by omega⟩) (a₂ := ⟨w % L.length, hilt⟩) h1
          exact (Nat.ne_of_lt hlt_k) (congrArg Fin.val h2)
        · refine ⟨hzk ▸ List.getElem_mem (by omega), fun heq => ?_⟩
          have h1 : L[k + 1]'(by omega) = L[w % L.length]'hilt := hzk.trans (heq.trans hanc_eq.symm)
          have h2 := (List.nodup_iff_injective_getElem.mp hLnd) (a₁ := ⟨k + 1, by omega⟩) (a₂ := ⟨w % L.length, hilt⟩) h1
          have := congrArg Fin.val h2; dsimp only at this; omega
      obtain ⟨P, Q, hPQ, hPR, hQR, hne, hsum⟩ :=
        evalTernaryAux_sound (hLlt anc hancL) (L.eraseIdx (w % L.length)) (w / L.length) 0 0 false
          (fun z hz => hLlt z (hRsub z hz).1) (hLnd.eraseIdx _) hw
      have hPsub : P ⊆ B.erase (anc : V390) := fun x hx => by
        obtain ⟨r, hr, rfl⟩ := hPR x hx
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, hLB r (hRsub r hr).1⟩
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (hLlt r (hRsub r hr).1), ZMod.val_natCast_of_lt (hLlt anc hancL)] at hv
        exact (hRsub r hr).2 hv
      have hQsub : Q ⊆ B.erase (anc : V390) := fun x hx => by
        obtain ⟨r, hr, rfl⟩ := hQR x hx
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, hLB r (hRsub r hr).1⟩
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (hLlt r (hRsub r hr).1), ZMod.val_natCast_of_lt (hLlt anc hancL)] at hv
        exact (hRsub r hr).2 hv
      have hPQne : P ≠ Q := by
        intro heq; subst heq
        rcases hne with hfalse | ⟨x, hx⟩ | ⟨x, hx⟩
        · exact Bool.noConfusion hfalse
        · exact Finset.disjoint_left.mp hPQ hx hx
        · exact Finset.disjoint_left.mp hPQ hx hx
      simp only [Nat.cast_zero, zero_add] at hsum
      exact hnc (anc : V390) (hLB anc hancL) P hPsub Q hQsub hPQne hsum

/- Soundness of BadEven3 and checkE4Node -/

private def HasTernE4 (a1 a2 a3 : Nat) (w : Nat) (v : V390) : Prop :=
  IsTernSum 0 [a1, a2, a3] (v - (w : V390) * (0 : V390)) ∨
  IsTernSum a1 [0, a2, a3] (v - (w : V390) * (a1 : V390)) ∨
  IsTernSum a2 [0, a1, a3] (v - (w : V390) * (a2 : V390)) ∨
  IsTernSum a3 [0, a1, a2] (v - (w : V390) * (a3 : V390))

private def BadE4Inv (a1 a2 a3 : Nat) (st : BadEven3) : Prop :=
  (∀ k < 195, st.b0.get k = true → HasTernE4 a1 a2 a3 0 ((2 * k : Nat) : V390)) ∧
  (∀ k < 195, st.b2.get k = true → HasTernE4 a1 a2 a3 2 ((2 * k : Nat) : V390)) ∧
  (∀ k < 195, st.b4.get k = true → HasTernE4 a1 a2 a3 4 ((2 * k : Nat) : V390))

private lemma addTernE4_get {anc : Nat} (hanc : anc < 390) :
    ∀ (R : List Nat), (∀ z ∈ R, z < 390) →
      ∀ (acc : Nat) (st : BadEven3), acc < 390 →
        let st' := addTernE4 anc R acc st
        (∀ k < 195, st'.b0.get k = true → st.b0.get k = true ∨ ∃ s, IsTernSum anc R s ∧ (acc : V390) + s = ((2 * k : Nat) : V390) - 0 * (anc : V390)) ∧
        (∀ k < 195, st'.b2.get k = true → st.b2.get k = true ∨ ∃ s, IsTernSum anc R s ∧ (acc : V390) + s = ((2 * k : Nat) : V390) - 2 * (anc : V390)) ∧
        (∀ k < 195, st'.b4.get k = true → st.b4.get k = true ∨ ∃ s, IsTernSum anc R s ∧ (acc : V390) + s = ((2 * k : Nat) : V390) - 4 * (anc : V390)) := by
  intro R; induction R with
  | nil =>
    intro _ acc st hacc
    dsimp only [addTernE4]
    refine ⟨?_, ?_, ?_⟩
    · intro k hk hget
      split_ifs at hget with hm
      · rw [beq_iff_eq] at hm
        rw [Table256.get_set_iff _ _ _ (by omega) (by omega)] at hget
        rcases hget with hkeq | hold
        · right; refine ⟨0, rfl, ?_⟩
          have ha : acc = 2 * k := by omega
          rw [ha]; ring
        · exact Or.inl hold
      · exact Or.inl hget
    · intro k hk hget
      split_ifs at hget with hm
      · rw [beq_iff_eq] at hm
        rw [Table256.get_set_iff _ _ _ (by omega) (by omega)] at hget
        rcases hget with hkeq | hold
        · right; refine ⟨0, rfl, ?_⟩
          have hs : (acc + 2 * anc) % 390 = 2 * k := by omega
          have hc : (((acc + 2 * anc) % 390 : Nat) : V390) = ((2 * k : Nat) : V390) := by rw [hs]
          rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc
          linear_combination hc
        · exact Or.inl hold
      · exact Or.inl hget
    · intro k hk hget
      split_ifs at hget with hm
      · rw [beq_iff_eq] at hm
        rw [Table256.get_set_iff _ _ _ (by omega) (by omega)] at hget
        rcases hget with hkeq | hold
        · right; refine ⟨0, rfl, ?_⟩
          have hs : (acc + 4 * anc) % 390 = 2 * k := by omega
          have hc : (((acc + 4 * anc) % 390 : Nat) : V390) = ((2 * k : Nat) : V390) := by rw [hs]
          rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc
          linear_combination hc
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
    have h2 := ih hyslt ((acc + d) % 390) (addTernE4 anc ys acc st) (Nat.mod_lt _ (by decide))
    have h3 := ih hyslt ((acc + 390 - d) % 390) (addTernE4 anc ys ((acc + d) % 390) (addTernE4 anc ys acc st)) (Nat.mod_lt _ (by decide))
    have hplus : (((acc + d) % 390 : Nat) : V390) = (acc : V390) + ((y : V390) - (anc : V390)) := by
      rw [ZMod.natCast_mod, Nat.cast_add, hdcast]
    have hminus : (((acc + 390 - d) % 390 : Nat) : V390) = (acc : V390) - ((y : V390) - (anc : V390)) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
        show ((390 : Nat) : V390) = 0 by decide, add_zero, hdcast]
    have lift : ∀ {P : V390} {t0 t1 t2 t3 : Table256} {k : Nat},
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
    dsimp only [addTernE4]
    exact ⟨fun k hk => lift (h3.1 k hk) (h2.1 k hk) (h1.1 k hk),
           fun k hk => lift (h3.2.1 k hk) (h2.2.1 k hk) (h1.2.1 k hk),
           fun k hk => lift (h3.2.2 k hk) (h2.2.2 k hk) (h1.2.2 k hk)⟩

private lemma buildBadE4_sound {a1 a2 a3 : Nat} (ha1 : a1 < 390) (ha2 : a2 < 390) (ha3 : a3 < 390) :
    BadE4Inv a1 a2 a3 (buildBadE4 a1 a2 a3) := by
  have step : ∀ {anc : Nat} {R : List Nat} {st : BadEven3},
      anc < 390 → (∀ z ∈ R, z < 390) →
      (∀ (w : Nat) (v : V390), IsTernSum anc R (v - (w : V390) * (anc : V390)) → HasTernE4 a1 a2 a3 w v) →
      BadE4Inv a1 a2 a3 st → BadE4Inv a1 a2 a3 (addTernE4 anc R 0 st) := by
    intro anc R st hanc hR hlift hinv
    have hg := addTernE4_get hanc R hR 0 st (by decide)
    refine ⟨?_, ?_, ?_⟩
    · intro k hk h; rcases hg.1 k hk h with h0 | ⟨s, hs, he⟩
      · exact hinv.1 k hk h0
      · apply hlift 0; simp only [Nat.cast_zero, zero_add] at he ⊢; rwa [← he]
    · intro k hk h; rcases hg.2.1 k hk h with h0 | ⟨s, hs, he⟩
      · exact hinv.2.1 k hk h0
      · apply hlift 2; simp only [Nat.cast_zero, zero_add, Nat.cast_ofNat] at he ⊢; rwa [← he]
    · intro k hk h; rcases hg.2.2 k hk h with h0 | ⟨s, hs, he⟩
      · exact hinv.2.2 k hk h0
      · apply hlift 4; simp only [Nat.cast_zero, zero_add, Nat.cast_ofNat] at he ⊢; rwa [← he]
  have h0 : BadE4Inv a1 a2 a3 ⟨Table256.empty, Table256.empty, Table256.empty⟩ :=
    ⟨fun k _ h => by rw [Table256.get_empty] at h; exact Bool.noConfusion h,
     fun k _ h => by rw [Table256.get_empty] at h; exact Bool.noConfusion h,
     fun k _ h => by rw [Table256.get_empty] at h; exact Bool.noConfusion h⟩
  unfold buildBadE4
  apply step ha3 (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> omega) (fun _ _ h => Or.inr (Or.inr (Or.inr h)))
  apply step ha2 (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> omega) (fun _ _ h => Or.inr (Or.inr (Or.inl h)))
  apply step ha1 (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> omega) (fun _ _ h => Or.inr (Or.inl h))
  apply step (by decide) (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> omega) (fun _ _ h => Or.inl h)
  exact h0

private lemma coll_of_hasTernE4 {B : Finset V390}
    (hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {a1 a2 a3 : Nat}
    (hSlt : ∀ z ∈ ([0, a1, a2, a3] : List Nat), z < 390)
    (hSnd : ([0, a1, a2, a3] : List Nat).Nodup)
    (hSB : ∀ z ∈ ([0, a1, a2, a3] : List Nat), (z : V390) ∈ B)
    {Xp Xm : Finset V390} (hXpB : Xp ⊆ B) (hXmB : Xm ⊆ B)
    (hdisjPM : Disjoint Xp Xm)
    (hdisjPS : ∀ x ∈ Xp, ∀ z ∈ ([0, a1, a2, a3] : List Nat), x ≠ (z : V390))
    (hdisjMS : ∀ x ∈ Xm, ∀ z ∈ ([0, a1, a2, a3] : List Nat), x ≠ (z : V390))
    (hXpNE : Xp.Nonempty)
    {w : Nat} (hw : Xp.card = Xm.card + w)
    (ht : HasTernE4 a1 a2 a3 w ((∑ x ∈ Xp, x) - (∑ x ∈ Xm, x))) :
    False := by
  have hne : a1 ≠ 0 ∧ a2 ≠ 0 ∧ a3 ≠ 0 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 := by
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

private lemma mul2_mod195 (n : Nat) : (((2 * (n % 195) : Nat) : V390)) = ((2 * n : Nat) : V390) := by
  have h1 : 2 * (n % 195) = (2 * n) % 390 := by omega
  rw [h1, ZMod.natCast_mod]

private lemma odsH_pw : odsH.Pairwise (· < ·) := by decide +kernel

private lemma checkE4Node_sound {B : Finset V390}
    (hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {a1 a2 a3 : Nat}
    (hSlt : ∀ z ∈ ([0, a1, a2, a3] : List Nat), z < 390)
    (hSnd : ([0, a1, a2, a3] : List Nat).Nodup)
    (hSB : ∀ z ∈ ([0, a1, a2, a3] : List Nat), (z : V390) ∈ B)
    (hSev : a1 % 2 = 0 ∧ a2 % 2 = 0 ∧ a3 % 2 = 0)
    {k1 k2 k3 k4 k5 : Nat} (hk12 : k1 < k2) (hk23 : k2 < k3) (hk34 : k3 < k4) (hk45 : k4 < k5) (hk5 : k5 < 195)
    (hm1 : k1 ∈ pool4H a1 a2 a3) (hm2 : k2 ∈ pool4H a1 a2 a3) (hm3 : k3 ∈ pool4H a1 a2 a3)
    (hm4 : k4 ∈ pool4H a1 a2 a3) (hm5 : k5 ∈ pool4H a1 a2 a3)
    (hx1B : ((2 * k1 + 1 : Nat) : V390) ∈ B) (hx2B : ((2 * k2 + 1 : Nat) : V390) ∈ B)
    (hx3B : ((2 * k3 + 1 : Nat) : V390) ∈ B) (hx4B : ((2 * k4 + 1 : Nat) : V390) ∈ B)
    (hx5B : ((2 * k5 + 1 : Nat) : V390) ∈ B)
    (hchk : checkE4Node [0, a1, a2, a3] () = true) :
    False := by
  let st := buildBadE4 a1 a2 a3
  have hinv : BadE4Inv a1 a2 a3 st :=
    buildBadE4_sound (hSlt a1 (by simp)) (hSlt a2 (by simp)) (hSlt a3 (by simp))
  let x : Nat → V390 := fun k => ((2 * k + 1 : Nat) : V390)
  have hx_inj : ∀ i j, i < 195 → j < 195 → x i = x j → i = j := fun i j hi hj h => by
    have hv := congrArg ZMod.val h; simp only [x] at hv
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
  have hx_disjS : ∀ k < 195, ∀ z ∈ ([0, a1, a2, a3] : List Nat), x k ≠ (z : V390) := by
    intro k hk z hz h
    have hv := congrArg ZMod.val h; simp only [x] at hv
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (hSlt z hz)] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> omega
  let InK (k : Nat) : Prop := k = k1 ∨ k = k2 ∨ k = k3 ∨ k = k4 ∨ k = k5
  have hxB : ∀ k, InK k → x k ∈ B := by rintro k (rfl | rfl | rfl | rfl | rfl) <;> assumption
  have hlt_k : ∀ k, InK k → k < 195 := by rintro k (rfl | rfl | rfl | rfl | rfl) <;> omega
  have no_b0_2 : ∀ i j, InK i → InK j → i < j → st.b0.get ((j + 195 - i) % 195) = false := by
    intro i j hi hj hij; cases hg : st.b0.get ((j + 195 - i) % 195) with
    | false => rfl
    | true =>
      exfalso
      have ht := hinv.1 _ (Nat.mod_lt _ (by decide)) hg
      have heq : ((2 * ((j + 195 - i) % 195) : Nat) : V390) = x j - x i := by
        rw [mul2_mod195]
        have h1 : 2 * (j + 195 - i) = (2 * j + 1) + 390 - (2 * i + 1) := by omega
        rw [h1, Nat.cast_sub (by omega), Nat.cast_add, show ((390 : Nat) : V390) = 0 by decide, add_zero]
      have hneij : x j ≠ x i := fun h => by have := hx_inj j i (hlt_k j hj) (hlt_k i hi) h; omega
      rw [heq] at ht
      exact coll_of_hasTernE4 hnc hSlt hSnd hSB
        (Xp := {x j}) (Xm := {x i}) (w := 0) (by simp [hxB j hj]) (by simp [hxB i hi])
        (by simp [hneij])
        (fun y hy z hz => by simp at hy; rw [hy]; exact hx_disjS j (hlt_k j hj) z hz)
        (fun y hy z hz => by simp at hy; rw [hy]; exact hx_disjS i (hlt_k i hi) z hz)
        (by simp) (by simp) (by simpa using ht)
  have no_b2_2 : ∀ i j, InK i → InK j → i < j → st.b2.get ((i + j + 1) % 195) = false := by
    intro i j hi hj hij; cases hg : st.b2.get ((i + j + 1) % 195) with
    | false => rfl
    | true =>
      exfalso
      have ht := hinv.2.1 _ (Nat.mod_lt _ (by decide)) hg
      have heq : ((2 * ((i + j + 1) % 195) : Nat) : V390) = x i + x j := by
        rw [mul2_mod195]; simp only [x]; push_cast; ring
      have hneij : x i ≠ x j := fun h => by have := hx_inj i j (hlt_k i hi) (hlt_k j hj) h; omega
      rw [heq] at ht
      exact coll_of_hasTernE4 hnc hSlt hSnd hSB
        (Xp := {x i, x j}) (Xm := ∅) (w := 2)
        (by intro y hy; simp at hy; rcases hy with rfl | rfl; exact hxB i hi; exact hxB j hj)
        (by simp) (by simp)
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl; exact hx_disjS i (hlt_k i hi) z hz; exact hx_disjS j (hlt_k j hj) z hz)
        (by simp) (by simp) (by simp [Finset.card_pair hneij])
        (by simpa [Finset.sum_pair hneij] using ht)
  have no_b0_4 : ∀ a b c d, InK a → InK b → InK c → InK d →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      st.b0.get ((a + b + 390 - c - d) % 195) = false := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd; cases hg : st.b0.get ((a + b + 390 - c - d) % 195) with
    | false => rfl
    | true =>
      exfalso
      have ht := hinv.1 _ (Nat.mod_lt _ (by decide)) hg
      have hcl := hlt_k c hc; have hdl := hlt_k d hd
      have heq : ((2 * ((a + b + 390 - c - d) % 195) : Nat) : V390) = (x a + x b) - (x c + x d) := by
        rw [mul2_mod195]
        have h1 : 2 * (a + b + 390 - c - d) = (2 * a + 1) + (2 * b + 1) + 2 * 390 - ((2 * c + 1) + (2 * d + 1)) := by omega
        rw [h1, Nat.cast_sub (by omega)]; dsimp only [x]; push_cast; rw [show (780 : V390) = 0 by decide]; ring
      have hneab : x a ≠ x b := fun h => hab (hx_inj a b (hlt_k a ha) (hlt_k b hb) h)
      have hnecd : x c ≠ x d := fun h => hcd (hx_inj c d (hlt_k c hc) (hlt_k d hd) h)
      have hneac : x a ≠ x c := fun h => hac (hx_inj a c (hlt_k a ha) (hlt_k c hc) h)
      have hnead : x a ≠ x d := fun h => had (hx_inj a d (hlt_k a ha) (hlt_k d hd) h)
      have hnebc : x b ≠ x c := fun h => hbc (hx_inj b c (hlt_k b hb) (hlt_k c hc) h)
      have hnebd : x b ≠ x d := fun h => hbd (hx_inj b d (hlt_k b hb) (hlt_k d hd) h)
      rw [heq] at ht
      exact coll_of_hasTernE4 hnc hSlt hSnd hSB
        (Xp := {x a, x b}) (Xm := {x c, x d}) (w := 0)
        (by intro y hy; simp at hy; rcases hy with rfl | rfl; exact hxB a ha; exact hxB b hb)
        (by intro y hy; simp at hy; rcases hy with rfl | rfl; exact hxB c hc; exact hxB d hd)
        (by simp [Finset.disjoint_left, hneac, hnead, hnebc, hnebd])
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl; exact hx_disjS a (hlt_k a ha) z hz; exact hx_disjS b (hlt_k b hb) z hz)
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl; exact hx_disjS c (hlt_k c hc) z hz; exact hx_disjS d (hlt_k d hd) z hz)
        (by simp) (by simp [Finset.card_pair hneab, Finset.card_pair hnecd])
        (by simpa [Finset.sum_pair hneab, Finset.sum_pair hnecd] using ht)
  have no_b2_4 : ∀ a b c d, InK a → InK b → InK c → InK d →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      st.b2.get ((a + b + c + 196 - d) % 195) = false := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd; cases hg : st.b2.get ((a + b + c + 196 - d) % 195) with
    | false => rfl
    | true =>
      exfalso
      have ht := hinv.2.1 _ (Nat.mod_lt _ (by decide)) hg
      have hdl := hlt_k d hd
      have heq : ((2 * ((a + b + c + 196 - d) % 195) : Nat) : V390) = (x a + (x b + x c)) - x d := by
        rw [mul2_mod195]
        have h1 : 2 * (a + b + c + 196 - d) = (2 * a + 1) + ((2 * b + 1) + (2 * c + 1)) + 390 - (2 * d + 1) := by omega
        rw [h1, Nat.cast_sub (by omega)]; dsimp only [x]; push_cast; rw [show (390 : V390) = 0 by decide]; ring
      have hneab : x a ≠ x b := fun h => hab (hx_inj a b (hlt_k a ha) (hlt_k b hb) h)
      have hneac : x a ≠ x c := fun h => hac (hx_inj a c (hlt_k a ha) (hlt_k c hc) h)
      have hnead : x a ≠ x d := fun h => had (hx_inj a d (hlt_k a ha) (hlt_k d hd) h)
      have hnebc : x b ≠ x c := fun h => hbc (hx_inj b c (hlt_k b hb) (hlt_k c hc) h)
      have hnebd : x b ≠ x d := fun h => hbd (hx_inj b d (hlt_k b hb) (hlt_k d hd) h)
      have hnecd : x c ≠ x d := fun h => hcd (hx_inj c d (hlt_k c hc) (hlt_k d hd) h)
      have hna : x a ∉ ({x b, x c} : Finset V390) := by simp [hneab, hneac]
      rw [heq] at ht
      exact coll_of_hasTernE4 hnc hSlt hSnd hSB
        (Xp := insert (x a) {x b, x c}) (Xm := {x d}) (w := 2)
        (by intro y hy; simp at hy; rcases hy with rfl | rfl | rfl; exact hxB a ha; exact hxB b hb; exact hxB c hc)
        (by simp [hxB d hd])
        (by simp [Finset.disjoint_left, hnead, hnebd, hnecd])
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl | rfl; exact hx_disjS a (hlt_k a ha) z hz; exact hx_disjS b (hlt_k b hb) z hz; exact hx_disjS c (hlt_k c hc) z hz)
        (fun y hy z hz => by simp at hy; rw [hy]; exact hx_disjS d (hlt_k d hd) z hz)
        (by simp) (by rw [Finset.card_insert_of_notMem hna, Finset.card_pair hnebc]; simp)
        (by simpa [Finset.sum_insert hna, Finset.sum_pair hnebc] using ht)
  have no_b4_4 : ∀ a b c d, InK a → InK b → InK c → InK d →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      st.b4.get ((a + b + c + d + 2) % 195) = false := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd; cases hg : st.b4.get ((a + b + c + d + 2) % 195) with
    | false => rfl
    | true =>
      exfalso
      have ht := hinv.2.2 _ (Nat.mod_lt _ (by decide)) hg
      have heq : ((2 * ((a + b + c + d + 2) % 195) : Nat) : V390) = x a + (x b + (x c + x d)) := by
        rw [mul2_mod195]; simp only [x]; push_cast; ring
      have hneab : x a ≠ x b := fun h => hab (hx_inj a b (hlt_k a ha) (hlt_k b hb) h)
      have hneac : x a ≠ x c := fun h => hac (hx_inj a c (hlt_k a ha) (hlt_k c hc) h)
      have hnead : x a ≠ x d := fun h => had (hx_inj a d (hlt_k a ha) (hlt_k d hd) h)
      have hnebc : x b ≠ x c := fun h => hbc (hx_inj b c (hlt_k b hb) (hlt_k c hc) h)
      have hnebd : x b ≠ x d := fun h => hbd (hx_inj b d (hlt_k b hb) (hlt_k d hd) h)
      have hnecd : x c ≠ x d := fun h => hcd (hx_inj c d (hlt_k c hc) (hlt_k d hd) h)
      have hnb : x b ∉ ({x c, x d} : Finset V390) := by simp [hnebc, hnebd]
      have hna : x a ∉ insert (x b) ({x c, x d} : Finset V390) := by simp [hneab, hneac, hnead]
      rw [heq] at ht
      exact coll_of_hasTernE4 hnc hSlt hSnd hSB
        (Xp := insert (x a) (insert (x b) {x c, x d})) (Xm := ∅) (w := 4)
        (by intro y hy; simp at hy; rcases hy with rfl | rfl | rfl | rfl; exact hxB a ha; exact hxB b hb; exact hxB c hc; exact hxB d hd)
        (by simp) (by simp)
        (fun y hy z hz => by simp at hy; rcases hy with rfl | rfl | rfl | rfl; exact hx_disjS a (hlt_k a ha) z hz; exact hx_disjS b (hlt_k b hb) z hz; exact hx_disjS c (hlt_k c hc) z hz; exact hx_disjS d (hlt_k d hd) z hz)
        (by simp) (by simp)
        (by rw [Finset.card_insert_of_notMem hna, Finset.card_insert_of_notMem hnb, Finset.card_pair hnecd]; simp)
        (by simpa [Finset.sum_insert hna, Finset.sum_insert hnb, Finset.sum_pair hnecd] using ht)
  have no_quad : ∀ a b c d, InK a → InK b → InK c → InK d →
      a < b → b < c → c < d → badQuad st a b c d = false := by
    intro a b c d ha hb hc hd h1 h2 h3
    simp only [badQuad,
      no_b0_4 a b c d ha hb hc hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      no_b0_4 a c b d ha hc hb hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      no_b0_4 a d b c ha hd hb hc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      no_b2_4 a b c d ha hb hc hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      no_b2_4 a b d c ha hb hd hc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      no_b2_4 a c d b ha hc hd hb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      no_b2_4 b c d a hb hc hd ha (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      no_b4_4 a b c d ha hb hc hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      Bool.or_false]
  have h1m : InK k1 := Or.inl rfl
  have h2m : InK k2 := Or.inr (Or.inl rfl)
  have h3m : InK k3 := Or.inr (Or.inr (Or.inl rfl))
  have h4m : InK k4 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have h5m : InK k5 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hloop4 : ∀ L : List Nat, L.Pairwise (· < ·) → checkE4Loop4 st k1 k2 k3 L = true → k4 ∈ L → k5 ∈ L → False := by
    intro L; induction L with
    | nil => intro _ _ h4 _; simp at h4
    | cons a as ih =>
      intro hpw hchk h4 h5
      rw [List.pairwise_cons] at hpw
      simp only [checkE4Loop4, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp h4 with rfl | h4t
      · rcases List.mem_cons.mp h5 with heq | h5t
        · omega
        · have hall := List.all_eq_true.mp hchk.1 k5 h5t
          rw [no_b0_2 k4 k5 h4m h5m hk45, no_b2_2 k4 k5 h4m h5m hk45,
              no_quad k1 k2 k4 k5 h1m h2m h4m h5m hk12 (by omega) hk45,
              no_quad k1 k3 k4 k5 h1m h3m h4m h5m (by omega) hk34 hk45,
              no_quad k2 k3 k4 k5 h2m h3m h4m h5m hk23 hk34 hk45] at hall
          exact Bool.noConfusion hall
      · rcases List.mem_cons.mp h5 with rfl | h5t
        · have := hpw.1 k4 h4t; omega
        · exact ih hpw.2 hchk.2 h4t h5t
  have hloop3 : ∀ L : List Nat, L.Pairwise (· < ·) → checkE4Loop3 st k1 k2 L = true → k3 ∈ L → k4 ∈ L → k5 ∈ L → False := by
    intro L; induction L with
    | nil => intro _ _ h3 _ _; simp at h3
    | cons a as ih =>
      intro hpw hchk h3 h4 h5
      rw [List.pairwise_cons] at hpw
      simp only [checkE4Loop3, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp h3 with rfl | h3t
      · rcases List.mem_cons.mp h4 with heq | h4t
        · omega
        · rcases List.mem_cons.mp h5 with heq | h5t
          · omega
          · refine hloop4 _ (hpw.2.filter _) hchk.1 ?_ ?_
            · rw [List.mem_filter]; exact ⟨h4t, by simp [no_b0_2 k3 k4 h3m h4m hk34, no_b2_2 k3 k4 h3m h4m hk34, no_quad k1 k2 k3 k4 h1m h2m h3m h4m hk12 hk23 hk34]⟩
            · rw [List.mem_filter]; exact ⟨h5t, by simp [no_b0_2 k3 k5 h3m h5m (by omega), no_b2_2 k3 k5 h3m h5m (by omega), no_quad k1 k2 k3 k5 h1m h2m h3m h5m hk12 hk23 (by omega)]⟩
      · rcases List.mem_cons.mp h4 with rfl | h4t
        · have := hpw.1 k3 h3t; omega
        · rcases List.mem_cons.mp h5 with rfl | h5t
          · have := hpw.1 k3 h3t; omega
          · exact ih hpw.2 hchk.2 h3t h4t h5t
  have hloop2 : ∀ L : List Nat, L.Pairwise (· < ·) → checkE4Loop2 st k1 L = true → k2 ∈ L → k3 ∈ L → k4 ∈ L → k5 ∈ L → False := by
    intro L; induction L with
    | nil => intro _ _ h2 _ _ _; simp at h2
    | cons a as ih =>
      intro hpw hchk h2 h3 h4 h5
      rw [List.pairwise_cons] at hpw
      simp only [checkE4Loop2, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp h2 with rfl | h2t
      · rcases List.mem_cons.mp h3 with heq | h3t
        · omega
        · rcases List.mem_cons.mp h4 with heq | h4t
          · omega
          · rcases List.mem_cons.mp h5 with heq | h5t
            · omega
            · refine hloop3 _ (hpw.2.filter _) hchk.1 ?_ ?_ ?_
              · rw [List.mem_filter]; exact ⟨h3t, by simp [no_b0_2 k2 k3 h2m h3m hk23, no_b2_2 k2 k3 h2m h3m hk23]⟩
              · rw [List.mem_filter]; exact ⟨h4t, by simp [no_b0_2 k2 k4 h2m h4m (by omega), no_b2_2 k2 k4 h2m h4m (by omega)]⟩
              · rw [List.mem_filter]; exact ⟨h5t, by simp [no_b0_2 k2 k5 h2m h5m (by omega), no_b2_2 k2 k5 h2m h5m (by omega)]⟩
      · rcases List.mem_cons.mp h3 with rfl | h3t
        · have := hpw.1 k2 h2t; omega
        · rcases List.mem_cons.mp h4 with rfl | h4t
          · have := hpw.1 k2 h2t; omega
          · rcases List.mem_cons.mp h5 with rfl | h5t
            · have := hpw.1 k2 h2t; omega
            · exact ih hpw.2 hchk.2 h2t h3t h4t h5t
  have hloop1 : ∀ L : List Nat, L.Pairwise (· < ·) → checkE4Loop1 st L = true → k1 ∈ L → k2 ∈ L → k3 ∈ L → k4 ∈ L → k5 ∈ L → False := by
    intro L; induction L with
    | nil => intro _ _ h1 _ _ _ _; simp at h1
    | cons a as ih =>
      intro hpw hchk h1 h2 h3 h4 h5
      rw [List.pairwise_cons] at hpw
      simp only [checkE4Loop1, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp h1 with rfl | h1t
      · rcases List.mem_cons.mp h2 with heq | h2t
        · omega
        · rcases List.mem_cons.mp h3 with heq | h3t
          · omega
          · rcases List.mem_cons.mp h4 with heq | h4t
            · omega
            · rcases List.mem_cons.mp h5 with heq | h5t
              · omega
              · refine hloop2 _ (hpw.2.filter _) hchk.1 ?_ ?_ ?_ ?_
                · rw [List.mem_filter]; exact ⟨h2t, by simp [no_b0_2 k1 k2 h1m h2m hk12, no_b2_2 k1 k2 h1m h2m hk12]⟩
                · rw [List.mem_filter]; exact ⟨h3t, by simp [no_b0_2 k1 k3 h1m h3m (by omega), no_b2_2 k1 k3 h1m h3m (by omega)]⟩
                · rw [List.mem_filter]; exact ⟨h4t, by simp [no_b0_2 k1 k4 h1m h4m (by omega), no_b2_2 k1 k4 h1m h4m (by omega)]⟩
                · rw [List.mem_filter]; exact ⟨h5t, by simp [no_b0_2 k1 k5 h1m h5m (by omega), no_b2_2 k1 k5 h1m h5m (by omega)]⟩
      · rcases List.mem_cons.mp h2 with rfl | h2t
        · have := hpw.1 k1 h1t; omega
        · rcases List.mem_cons.mp h3 with rfl | h3t
          · have := hpw.1 k1 h1t; omega
          · rcases List.mem_cons.mp h4 with rfl | h4t
            · have := hpw.1 k1 h1t; omega
            · rcases List.mem_cons.mp h5 with rfl | h5t
              · have := hpw.1 k1 h1t; omega
              · exact ih hpw.2 hchk.2 h1t h2t h3t h4t h5t
  simp only [checkE4Node] at hchk
  exact hloop1 (pool4H a1 a2 a3) (odsH_pw.filter _) hchk hm1 hm2 hm3 hm4 hm5

/- Affine invariance and sorting helpers -/

private lemma insertNat_mem_iff (x z : Nat) : ∀ L : List Nat, z ∈ insertNat x L ↔ z = x ∨ z ∈ L := by
  intro L; induction L with
  | nil => simp [insertNat]
  | cons y ys ih =>
    simp only [insertNat]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

private lemma sortNat_mem_iff (z : Nat) : ∀ L : List Nat, z ∈ sortNat L ↔ z ∈ L := by
  intro L; induction L with
  | nil => simp [sortNat]
  | cons x xs ih => simp [sortNat, insertNat_mem_iff, ih]

private lemma insertNat_length (x : Nat) : ∀ L : List Nat, (insertNat x L).length = L.length + 1 := by
  intro L; induction L with
  | nil => rfl
  | cons y ys ih => simp only [insertNat]; split_ifs <;> simp [ih]

private lemma sortNat_length : ∀ L : List Nat, (sortNat L).length = L.length := by
  intro L; induction L with
  | nil => rfl
  | cons x xs ih => simp [sortNat, insertNat_length, ih]

private lemma insertNat_nodup {x : Nat} {L : List Nat} (hx : x ∉ L) (hnd : L.Nodup) : (insertNat x L).Nodup := by
  induction L with
  | nil => simp [insertNat]
  | cons y ys ih =>
    simp only [insertNat]; rw [List.nodup_cons] at hnd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self ..)
    have hxys : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    split_ifs
    · exact List.nodup_cons.mpr ⟨hx, List.nodup_cons.mpr hnd⟩
    · exact List.nodup_cons.mpr ⟨fun hy => by rw [insertNat_mem_iff] at hy; rcases hy with rfl | hyys; exact hxy rfl; exact hnd.1 hyys, ih hxys hnd.2⟩

private lemma sortNat_nodup {L : List Nat} (hnd : L.Nodup) : (sortNat L).Nodup := by
  induction L with
  | nil => simp [sortNat]
  | cons x xs ih => rw [List.nodup_cons] at hnd; exact insertNat_nodup (fun hx => hnd.1 ((sortNat_mem_iff x xs).mp hx)) (ih hnd.2)

private lemma units390_coprime : (units390.all (fun u => Nat.gcd u 390 == 1 && (u < 390))) = true := by
  decide +kernel

private lemma unit_of_mem_units390 {u : Nat} (hu : u ∈ units390) :
    ∃ v : V390ˣ, (v : V390) = (u : V390) := by
  have hall := List.all_eq_true.mp units390_coprime u hu
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  have hisu : IsUnit (u : V390) := (ZMod.isUnit_iff_coprime u 390).mpr hall.1
  exact ⟨hisu.unit, hisu.unit_spec⟩

private lemma getUnit_mem (ui : Nat) : getUnit ui ∈ units390 := by
  unfold getUnit
  cases h : units390[ui]? with
  | none => simp only [List.getD_eq_getElem?_getD, h, Option.getD_none]; decide
  | some v => simp only [List.getD_eq_getElem?_getD, h, Option.getD_some]; exact List.mem_of_getElem? h

private lemma val_sub_mod2 (x y : V390) : (x - y).val % 2 = (x.val + y.val) % 2 := by
  have hx := x.val_lt; have hy := y.val_lt
  have hsub : (x - y).val = (x.val + 390 - y.val) % 390 := by
    have : x - y = (((x.val + 390 - y.val : Nat) : V390)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        show ((390 : Nat) : V390) = 0 by decide, add_zero]
    rw [this, ZMod.val_natCast]
  rw [hsub]; omega

private lemma aff_preserves (B : Finset V390) (v : V390ˣ) (t : V390)
    (htB : t ∈ B) (htev : t.val % 2 = 0)
    (hcard : B.card = 9) (hE4 : (B.filter (fun x => x.val % 2 = 0)).card = 4)
    (hnu : ∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a))
    (hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) :
    let f : V390 → V390 := fun x => (v : V390) * (x - t)
    let B' := B.image f
    Function.Injective f ∧ B'.card = 9 ∧ (0 : V390) ∈ B' ∧
    (B'.filter (fun x => x.val % 2 = 0)).card = 4 ∧
    (∀ a ∈ B', ∀ b ∈ B', ¬ IsUnit (b - a)) ∧
    (∀ a ∈ B', ∀ S ⊆ B'.erase a, ∀ T ⊆ B'.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) ∧
    (∀ x : V390, (f x).val % 2 = x.val % 2) := by
  let f : V390 → V390 := fun x => (v : V390) * (x - t)
  let g : V390 → V390 := fun y => ((v⁻¹ : V390ˣ) : V390) * y + t
  have hgf : ∀ x, g (f x) = x := fun x => by dsimp [f, g]; rw [← mul_assoc]; simp
  have hfg : ∀ y, f (g y) = y := fun y => by dsimp [f, g]; rw [add_sub_cancel_right, ← mul_assoc]; simp
  have hfinj : Function.Injective f := fun x y h => by have := congrArg g h; rwa [hgf, hgf] at this
  have hginj : Function.Injective g := fun x y h => by have := congrArg f h; rwa [hfg, hfg] at this
  have hvcop : Nat.Coprime (v : V390).val 390 := ZMod.val_coe_unit_coprime v
  have hv2 : (v : V390).val % 2 = 1 := by
    have h2 := hvcop.coprime_dvd_right (by decide : 2 ∣ 390)
    have hnd : ¬ 2 ∣ (v : V390).val := fun hd => by have := Nat.dvd_gcd hd (dvd_refl 2); rw [h2] at this; omega
    omega
  have hmod2 : ∀ x : V390, (f x).val % 2 = x.val % 2 := fun x => by
    dsimp only [f]; rw [ZMod.val_mul]
    have h1 : ((v : V390).val * (x - t).val % 390) % 2 = ((v : V390).val * (x - t).val) % 2 := by omega
    rw [h1, Nat.mul_mod, hv2, one_mul, Nat.mod_mod, val_sub_mod2]; omega
  refine ⟨hfinj, (Finset.card_image_of_injective B hfinj).trans hcard,
    Finset.mem_image.mpr ⟨t, htB, by simp⟩, ?_, ?_, ?_, hmod2⟩
  · have hfil : (B.image f).filter (fun x => x.val % 2 = 0) = (B.filter (fun x => x.val % 2 = 0)).image f := by
      ext y; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hxB, rfl⟩, hy⟩; exact ⟨x, ⟨hxB, by rwa [hmod2] at hy⟩, rfl⟩
      · rintro ⟨x, ⟨hxB, hx⟩, rfl⟩; exact ⟨⟨x, hxB, rfl⟩, by rwa [hmod2]⟩
    rw [hfil, Finset.card_image_of_injective _ hfinj]; exact hE4
  · intro a ha b hb hunit
    rcases Finset.mem_image.mp ha with ⟨a0, ha0, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b0, hb0, rfl⟩
    apply hnu a0 ha0 b0 hb0
    have hmul : (v : V390) * (b0 - a0) = f b0 - f a0 := by dsimp [f]; ring
    rw [← hmul] at hunit
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using (v⁻¹).isUnit.mul hunit
  · intro a' ha' S' hS' T' hT' hne hsum
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    have hsub : ∀ U' : Finset V390, U' ⊆ (B.image f).erase (f a) → U'.image g ⊆ B.erase a := fun U' hU' x hx => by
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyE := Finset.mem_erase.mp (hU' hy)
      rcases Finset.mem_image.mp hyE.2 with ⟨z, hz, rfl⟩
      rw [hgf]; exact Finset.mem_erase.mpr ⟨fun hza => hyE.1 (by rw [hza]), hz⟩
    have hne' : S'.image g ≠ T'.image g := fun heq => hne (by
      ext y; constructor <;> intro hy
      · have : g y ∈ T'.image g := by rw [← heq]; exact Finset.mem_image_of_mem g hy
        rcases Finset.mem_image.mp this with ⟨z, hz, hgz⟩; rwa [hginj hgz] at hz
      · have : g y ∈ S'.image g := by rw [heq]; exact Finset.mem_image_of_mem g hy
        rcases Finset.mem_image.mp this with ⟨z, hz, hgz⟩; rwa [hginj hgz] at hz)
    have hsum_eq : ∀ U' : Finset V390,
        (∑ x ∈ U'.image g, (x - a)) = ((v⁻¹ : V390ˣ) : V390) * ∑ y ∈ U', (y - f a) := fun U' => by
      rw [Finset.sum_image (fun _ _ _ _ h => hginj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [f, g]; rw [mul_sub, ← mul_assoc]; simp; ring
    exact hnc a ha (S'.image g) (hsub S' hS') (T'.image g) (hsub T' hT') hne'
      (by rw [hsum_eq S', hsum_eq T', hsum])


private lemma aff_preserves_profile (B : Finset V390) (v : V390ˣ) (t : V390)
    (htev : t.val % 2 = 0) :
    let f : V390 → V390 := fun x => (v : V390) * (x - t)
    let E := B.filter (fun x => x.val % 2 = 0)
    let E' := (B.image f).filter (fun x => x.val % 2 = 0)
    (E'.image (fun x => x.val % 3)).card = (E.image (fun x => x.val % 3)).card ∧
    (E'.image (fun x => x.val % 5)).card = (E.image (fun x => x.val % 5)).card ∧
    ((∃ r < 3, (E'.filter (fun x => x.val % 3 = r)).card = 3) ↔
     (∃ r < 3, (E.filter (fun x => x.val % 3 = r)).card = 3)) := by
  intro f E E'
  have hfinj : Function.Injective f := fun x y h => by
    have h1 := congrArg (fun z => ((v⁻¹ : V390ˣ) : V390) * z + t) h
    simpa only [f, ← mul_assoc, Units.inv_mul, one_mul, sub_add_cancel] using h1
  have hvcop : Nat.Coprime (v : V390).val 390 := ZMod.val_coe_unit_coprime v
  have hv2 : (v : V390).val % 2 = 1 := by
    have h2 := hvcop.coprime_dvd_right (by decide : 2 ∣ 390)
    have hnd : ¬ 2 ∣ (v : V390).val := fun hd => by have := Nat.dvd_gcd hd (dvd_refl 2); rw [h2] at this; omega
    omega
  have hv3 : (v : V390).val % 3 ≠ 0 := by
    have h3 := hvcop.coprime_dvd_right (by decide : 3 ∣ 390)
    intro h0
    have hd : 3 ∣ (v : V390).val := Nat.dvd_of_mod_eq_zero h0
    have := Nat.dvd_gcd hd (dvd_refl 3); rw [h3] at this; omega
  have hv5 : (v : V390).val % 5 ≠ 0 := by
    have h5 := hvcop.coprime_dvd_right (by decide : 5 ∣ 390)
    intro h0
    have hd : 5 ∣ (v : V390).val := Nat.dvd_of_mod_eq_zero h0
    have := Nat.dvd_gcd hd (dvd_refl 5); rw [h5] at this; omega
  have hmod2 : ∀ x : V390, (f x).val % 2 = x.val % 2 := fun x => by
    dsimp only [f]; rw [ZMod.val_mul]
    have h1 : ((v : V390).val * (x - t).val % 390) % 2 = ((v : V390).val * (x - t).val) % 2 := by omega
    rw [h1, Nat.mul_mod, hv2, one_mul, Nat.mod_mod, val_sub_mod2]; omega
  have hEeq : E' = E.image f := by
    ext y; simp only [E', E, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hxB, rfl⟩, hy⟩; exact ⟨x, ⟨hxB, by rwa [hmod2] at hy⟩, rfl⟩
    · rintro ⟨x, ⟨hxB, hx⟩, rfl⟩; exact ⟨⟨x, hxB, rfl⟩, by rwa [hmod2]⟩
  have hsubval : ∀ x : V390, (x - t).val = (x.val + 390 - t.val) % 390 := fun x => by
    have hx := x.val_lt; have ht := t.val_lt
    have : x - t = (((x.val + 390 - t.val : Nat) : V390)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        show ((390 : Nat) : V390) = 0 by decide, add_zero]
    rw [this, ZMod.val_natCast]
  have htlt := t.val_lt
  let s3 : Nat → Nat := fun r => ((v : V390).val * (r + 390 - t.val)) % 3
  let s5 : Nat → Nat := fun r => ((v : V390).val * (r + 390 - t.val)) % 5
  have hfx3 : ∀ x : V390, (f x).val % 3 = s3 (x.val % 3) := fun x => by
    have hx := x.val_lt
    dsimp only [f, s3]; rw [ZMod.val_mul, hsubval]
    have h1 : ((v : V390).val * ((x.val + 390 - t.val) % 390) % 390) % 3 =
              ((v : V390).val * ((x.val + 390 - t.val) % 390)) % 3 := by omega
    rw [h1, Nat.mul_mod, show ((x.val + 390 - t.val) % 390) % 3 = (x.val % 3 + 390 - t.val) % 3 by omega, ← Nat.mul_mod]
  have hfx5 : ∀ x : V390, (f x).val % 5 = s5 (x.val % 5) := fun x => by
    have hx := x.val_lt
    dsimp only [f, s5]; rw [ZMod.val_mul, hsubval]
    have h1 : ((v : V390).val * ((x.val + 390 - t.val) % 390) % 390) % 5 =
              ((v : V390).val * ((x.val + 390 - t.val) % 390)) % 5 := by omega
    rw [h1, Nat.mul_mod, show ((x.val + 390 - t.val) % 390) % 5 = (x.val % 5 + 390 - t.val) % 5 by omega, ← Nat.mul_mod]
  have hs3_inj : ∀ a < 3, ∀ b < 3, s3 a = s3 b → a = b := by
    have hdec : ∀ (vm tm a b : Fin 3), vm.val ≠ 0 →
        (vm.val * ((a.val + 3 - tm.val) % 3)) % 3 = (vm.val * ((b.val + 3 - tm.val) % 3)) % 3 →
        a.val = b.val := by decide
    intro a ha b hb h
    dsimp only [s3] at h
    have hta : (a + 390 - t.val) % 3 = (a + 3 - t.val % 3) % 3 := by omega
    have htb : (b + 390 - t.val) % 3 = (b + 3 - t.val % 3) % 3 := by omega
    have h1 : ((v : V390).val % 3 * ((a + 3 - t.val % 3) % 3)) % 3 =
              ((v : V390).val % 3 * ((b + 3 - t.val % 3) % 3)) % 3 := by
      rw [← hta, ← htb, ← Nat.mul_mod, ← Nat.mul_mod]; exact h
    exact hdec ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨a, ha⟩ ⟨b, hb⟩ hv3 h1
  have hs5_inj : ∀ a < 5, ∀ b < 5, s5 a = s5 b → a = b := by
    have hdec : ∀ (vm tm a b : Fin 5), vm.val ≠ 0 →
        (vm.val * ((a.val + 5 - tm.val) % 5)) % 5 = (vm.val * ((b.val + 5 - tm.val) % 5)) % 5 →
        a.val = b.val := by decide
    intro a ha b hb h
    dsimp only [s5] at h
    have hta : (a + 390 - t.val) % 5 = (a + 5 - t.val % 5) % 5 := by omega
    have htb : (b + 390 - t.val) % 5 = (b + 5 - t.val % 5) % 5 := by omega
    have h1 : ((v : V390).val % 5 * ((a + 5 - t.val % 5) % 5)) % 5 =
              ((v : V390).val % 5 * ((b + 5 - t.val % 5) % 5)) % 5 := by
      rw [← hta, ← htb, ← Nat.mul_mod, ← Nat.mul_mod]; exact h
    exact hdec ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨a, ha⟩ ⟨b, hb⟩ hv5 h1
  refine ⟨?_, ?_, ?_⟩
  · have him : E'.image (fun x => x.val % 3) = (E.image (fun x => x.val % 3)).image s3 := by
      rw [hEeq, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun x _ => hfx3 x
    rw [him]
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
    exact hs3_inj _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) hab
  · have him : E'.image (fun x => x.val % 5) = (E.image (fun x => x.val % 5)).image s5 := by
      rw [hEeq, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun x _ => hfx5 x
    rw [him]
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
    exact hs5_inj _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) hab
  · have hfib_eq : ∀ r < 3,
        (E'.filter (fun x => x.val % 3 = s3 r)).card = (E.filter (fun x => x.val % 3 = r)).card := by
      intro r hr
      have hset : E'.filter (fun x => x.val % 3 = s3 r) = (E.filter (fun x => x.val % 3 = r)).image f := by
        rw [hEeq]; ext y; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hxE, rfl⟩, hy⟩
          rw [hfx3] at hy
          exact ⟨x, ⟨hxE, hs3_inj _ (Nat.mod_lt _ (by decide)) r hr hy⟩, rfl⟩
        · rintro ⟨x, ⟨hxE, hxr⟩, rfl⟩
          exact ⟨⟨x, hxE, rfl⟩, by rw [hfx3, hxr]⟩
      rw [hset, Finset.card_image_of_injective _ hfinj]
    have hs3_surj : ∀ r' < 3, ∃ r < 3, s3 r = r' := by
      have him_eq : (Finset.range 3).image s3 = Finset.range 3 := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy; rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
          exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
        · rw [Finset.card_image_of_injOn (fun a ha b hb h =>
            hs3_inj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) h)]
      intro r' hr'
      have hmem : r' ∈ (Finset.range 3).image s3 := by rw [him_eq]; exact Finset.mem_range.mpr hr'
      rcases Finset.mem_image.mp hmem with ⟨r, hr, hsr⟩
      exact ⟨r, Finset.mem_range.mp hr, hsr⟩
    constructor
    · rintro ⟨r', hr', hc⟩
      obtain ⟨r, hr, rfl⟩ := hs3_surj r' hr'
      exact ⟨r, hr, by rwa [← hfib_eq r hr]⟩
    · rintro ⟨r, hr, hc⟩
      exact ⟨s3 r, Nat.mod_lt _ (by decide), by rwa [hfib_eq r hr]⟩

private lemma E4_profile_eval {E : Finset V390} {a1 a2 a3 : Nat}
    (hEcard : E.card = 4)
    (hSlt : ∀ z ∈ ([0, a1, a2, a3] : List Nat), z < 390)
    (hSnd : ([0, a1, a2, a3] : List Nat).Nodup)
    (hSE : ∀ z ∈ ([0, a1, a2, a3] : List Nat), (z : V390) ∈ E) :
    (E.image (fun x => x.val % 3)).card = cardMod3 a1 a2 a3 ∧
    (E.image (fun x => x.val % 5)).card = cardMod5 a1 a2 a3 ∧
    (∀ r < 3, (E.filter (fun x => x.val % 3 = r)).card = fibMod3 r a1 a2 a3) := by
  have ha1lt : a1 < 390 := hSlt a1 (by simp)
  have ha2lt : a2 < 390 := hSlt a2 (by simp)
  have ha3lt : a3 < 390 := hSlt a3 (by simp)
  have hne : a1 ≠ 0 ∧ a2 ≠ 0 ∧ a3 ≠ 0 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hSnd; tauto
  have hne01 : (0 : V390) ≠ (a1 : V390) := fun h => hne.1 (by have := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_natCast_of_lt ha1lt] at this; exact this.symm)
  have hne02 : (0 : V390) ≠ (a2 : V390) := fun h => hne.2.1 (by have := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_natCast_of_lt ha2lt] at this; exact this.symm)
  have hne03 : (0 : V390) ≠ (a3 : V390) := fun h => hne.2.2.1 (by have := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_natCast_of_lt ha3lt] at this; exact this.symm)
  have hne12 : (a1 : V390) ≠ (a2 : V390) := fun h => hne.2.2.2.1 (by have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha1lt, ZMod.val_natCast_of_lt ha2lt] at this)
  have hne13 : (a1 : V390) ≠ (a3 : V390) := fun h => hne.2.2.2.2.1 (by have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha1lt, ZMod.val_natCast_of_lt ha3lt] at this)
  have hne23 : (a2 : V390) ≠ (a3 : V390) := fun h => hne.2.2.2.2.2 (by have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha2lt, ZMod.val_natCast_of_lt ha3lt] at this)
  let S : Finset V390 := {0, (a1 : V390), (a2 : V390), (a3 : V390)}
  have hScard : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
        Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_pair hne23]
  have hES : E = S := (Finset.eq_of_subset_of_card_le (fun x hx => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hSE 0 (by simp)
    · exact hSE a1 (by simp)
    · exact hSE a2 (by simp)
    · exact hSE a3 (by simp)) (by omega)).symm
  rw [hES]
  have hv0 : ((0 : V390).val) = 0 := ZMod.val_zero
  have hv1 : ((a1 : V390).val) = a1 := ZMod.val_natCast_of_lt ha1lt
  have hv2 : ((a2 : V390).val) = a2 := ZMod.val_natCast_of_lt ha2lt
  have hv3 : ((a3 : V390).val) = a3 := ZMod.val_natCast_of_lt ha3lt
  refine ⟨?_, ?_, ?_⟩
  · have hset : S.image (fun x => x.val % 3) = ({0, 1, 2} : Finset Nat).filter (fun r => hasMod3 r a1 a2 a3 = true) := by
      ext r; simp only [S, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        hasMod3, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
        · rw [hv0]; exact ⟨by omega, Or.inl (Or.inl (Or.inl rfl))⟩
        · rw [hv1]; exact ⟨by omega, Or.inl (Or.inl (Or.inr rfl))⟩
        · rw [hv2]; exact ⟨by omega, Or.inl (Or.inr rfl)⟩
        · rw [hv3]; exact ⟨by omega, Or.inr rfl⟩
      · rintro ⟨_, ((h | h) | h) | h⟩
        · exact ⟨0, Or.inl rfl, by rw [hv0]; exact h⟩
        · exact ⟨(a1 : V390), Or.inr (Or.inl rfl), by rw [hv1]; exact h⟩
        · exact ⟨(a2 : V390), Or.inr (Or.inr (Or.inl rfl)), by rw [hv2]; exact h⟩
        · exact ⟨(a3 : V390), Or.inr (Or.inr (Or.inr rfl)), by rw [hv3]; exact h⟩
    rw [hset]; simp only [cardMod3, Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp_all
  · have hset : S.image (fun x => x.val % 5) = ({0, 1, 2, 3, 4} : Finset Nat).filter (fun r => hasMod5 r a1 a2 a3 = true) := by
      ext r; simp only [S, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        hasMod5, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
        · rw [hv0]; exact ⟨by omega, Or.inl (Or.inl (Or.inl rfl))⟩
        · rw [hv1]; exact ⟨by omega, Or.inl (Or.inl (Or.inr rfl))⟩
        · rw [hv2]; exact ⟨by omega, Or.inl (Or.inr rfl)⟩
        · rw [hv3]; exact ⟨by omega, Or.inr rfl⟩
      · rintro ⟨_, ((h | h) | h) | h⟩
        · exact ⟨0, Or.inl rfl, by rw [hv0]; exact h⟩
        · exact ⟨(a1 : V390), Or.inr (Or.inl rfl), by rw [hv1]; exact h⟩
        · exact ⟨(a2 : V390), Or.inr (Or.inr (Or.inl rfl)), by rw [hv2]; exact h⟩
        · exact ⟨(a3 : V390), Or.inr (Or.inr (Or.inr rfl)), by rw [hv3]; exact h⟩
    rw [hset]; simp only [cardMod5, Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp_all
  · intro r _
    dsimp only [S, fibMod3]
    rw [Finset.card_filter,
        Finset.sum_insert (by simp [hne01, hne02, hne03]),
        Finset.sum_insert (by simp [hne12, hne13]),
        Finset.sum_pair hne23]
    simp only [hv0, hv1, hv2, hv3, Nat.zero_mod, beq_iff_eq]
    split_ifs <;> omega

private lemma odd_nonunit_mem_odsH (x : V390) (hodd : x.val % 2 = 1) (hnu : ¬ IsUnit x) :
    x.val / 2 ∈ odsH := by
  have hxlt : x.val < 390 := x.val_lt
  have hncop : ¬ Nat.Coprime x.val 390 := fun hc => hnu (by
    simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val 390).mpr hc)
  have hcheck : (List.range 390).all (fun n =>
      !(n % 2 == 1 && Nat.gcd n 390 != 1) || odsH.contains (n / 2)) = true := by decide +kernel
  have hmem := List.all_eq_true.mp hcheck x.val (List.mem_range.mpr hxlt)
  have hgcd : Nat.gcd x.val 390 ≠ 1 := hncop
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    bne_eq_false_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hmem
  rcases hmem with (h1 | h2) | h3
  · exact (h1 hodd).elim
  · exact (hgcd h2).elim
  · exact h3

private lemma nu195_of_odd_sub_even {x e : V390} (hodd : x.val % 2 = 1) (hev : e.val % 2 = 0)
    (hnu : ¬ IsUnit (x - e)) : nu195 (sub390 x.val e.val) = true := by
  have hxlt := x.val_lt; have helt := e.val_lt
  have hsubv : (x - e).val = sub390 x.val e.val := by
    have h1 : x - e = ((sub390 x.val e.val : Nat) : V390) := by
      rw [sub390_cast x.val e.val hxlt helt, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast_of_lt (show sub390 x.val e.val < 390 from Nat.mod_lt _ (by decide))]
  have hsub_odd : (sub390 x.val e.val) % 2 = 1 := by
    rw [← hsubv, val_sub_mod2]; omega
  have hncop : Nat.gcd (sub390 x.val e.val) 390 ≠ 1 := fun hc => hnu (by
    have := (ZMod.isUnit_iff_coprime (x - e).val 390).mpr (by rwa [hsubv])
    simpa [ZMod.natCast_zmod_val] using this)
  have hcheck : (List.range 390).all (fun d =>
      !(d % 2 == 1 && Nat.gcd d 390 != 1) || nu195 d) = true := by decide +kernel
  have hmem := List.all_eq_true.mp hcheck (sub390 x.val e.val) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    bne_eq_false_iff_eq] at hmem
  rcases hmem with (h1 | h2) | h3
  · exact (h1 hsub_odd).elim
  · exact (hncop h2).elim
  · exact h3

private lemma odd_mem_pool3H {B : Finset V390} (h0B : (0 : V390) ∈ B)
    (hnu : ∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a))
    {e1 e2 : Nat} (he1 : e1 < 390) (he2 : e2 < 390) (he1ev : e1 % 2 = 0) (he2ev : e2 % 2 = 0)
    (he1B : (e1 : V390) ∈ B) (he2B : (e2 : V390) ∈ B)
    {x : V390} (hxB : x ∈ B) (hodd : x.val % 2 = 1) :
    x.val / 2 ∈ pool3H e1 e2 := by
  rw [pool3H, List.mem_filter]
  refine ⟨odd_nonunit_mem_odsH x hodd (by simpa only [sub_zero] using hnu 0 h0B x hxB), ?_⟩
  have h2x : 2 * (x.val / 2) + 1 = x.val := by omega
  have h1 := nu195_of_odd_sub_even hodd (e := (e1 : V390)) (by rw [ZMod.val_natCast_of_lt he1]; exact he1ev) (hnu _ he1B x hxB)
  have h2 := nu195_of_odd_sub_even hodd (e := (e2 : V390)) (by rw [ZMod.val_natCast_of_lt he2]; exact he2ev) (hnu _ he2B x hxB)
  rw [ZMod.val_natCast_of_lt he1] at h1
  rw [ZMod.val_natCast_of_lt he2] at h2
  simp [h2x, h1, h2]

private lemma odd_mem_pool4H {B : Finset V390} (h0B : (0 : V390) ∈ B)
    (hnu : ∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a))
    {e1 e2 e3 : Nat} (he1 : e1 < 390) (he2 : e2 < 390) (he3 : e3 < 390)
    (he1ev : e1 % 2 = 0) (he2ev : e2 % 2 = 0) (he3ev : e3 % 2 = 0)
    (he1B : (e1 : V390) ∈ B) (he2B : (e2 : V390) ∈ B) (he3B : (e3 : V390) ∈ B)
    {x : V390} (hxB : x ∈ B) (hodd : x.val % 2 = 1) :
    x.val / 2 ∈ pool4H e1 e2 e3 := by
  rw [pool4H, List.mem_filter]
  refine ⟨odd_nonunit_mem_odsH x hodd (by simpa only [sub_zero] using hnu 0 h0B x hxB), ?_⟩
  have h2x : 2 * (x.val / 2) + 1 = x.val := by omega
  have h1 := nu195_of_odd_sub_even hodd (e := (e1 : V390)) (by rw [ZMod.val_natCast_of_lt he1]; exact he1ev) (hnu _ he1B x hxB)
  have h2 := nu195_of_odd_sub_even hodd (e := (e2 : V390)) (by rw [ZMod.val_natCast_of_lt he2]; exact he2ev) (hnu _ he2B x hxB)
  have h3 := nu195_of_odd_sub_even hodd (e := (e3 : V390)) (by rw [ZMod.val_natCast_of_lt he3]; exact he3ev) (hnu _ he3B x hxB)
  rw [ZMod.val_natCast_of_lt he1] at h1
  rw [ZMod.val_natCast_of_lt he2] at h2
  rw [ZMod.val_natCast_of_lt he3] at h3
  simp [h2x, h1, h2, h3]

private lemma odd_pool_card_ge {B : Finset V390} (hcard : B.card = 9)
    (hE4 : (B.filter (fun x => x.val % 2 = 0)).card = 4)
    {P : List Nat} (hmem : ∀ x ∈ B, x.val % 2 = 1 → x.val / 2 ∈ P) :
    5 ≤ P.length := by
  let O := B.filter (fun x => ¬ x.val % 2 = 0)
  have hOc : O.card = 5 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := B) (p := fun x : V390 => x.val % 2 = 0)
    dsimp only [O]; omega
  have hinj : Set.InjOn (fun x : V390 => x.val / 2) (O : Set V390) := by
    intro x hx y hy hxy
    have hx1 : x.val % 2 = 1 := by have := (Finset.mem_filter.mp hx).2; omega
    have hy1 : y.val % 2 = 1 := by have := (Finset.mem_filter.mp hy).2; omega
    dsimp only at hxy; apply ZMod.val_injective 390; omega
  have hsub : O.image (fun x : V390 => x.val / 2) ⊆ P.toFinset := by
    intro k hk
    obtain ⟨x, hxO, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hxB, hxne0⟩ := Finset.mem_filter.mp hxO
    exact List.mem_toFinset.mpr (hmem x hxB (by omega))
  calc 5 = O.card := hOc.symm
    _ = (O.image (fun x : V390 => x.val / 2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.length := List.toFinset_card_le P

private lemma checkAff3Loop_sound {B : Finset V390} (hcard : B.card = 9) (h0B : (0 : V390) ∈ B)
    (hE4 : (B.filter (fun x => x.val % 2 = 0)).card = 4)
    (hnu : ∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a))
    (hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {e1 e20 : Nat} (he1 : e1 < 390) (he20 : e20 < 390) (he1ev : e1 % 2 = 0) (he20ev : e20 % 2 = 0)
    (he1ne0 : e1 ≠ 0) (he20ne0 : e20 ≠ 0) (hne12 : e20 ≠ e1)
    (he1B : (e1 : V390) ∈ B) (he20B : (e20 : V390) ∈ B) (canE3 : KTree (List Nat)) :
    ∀ (es : List Nat) (w rem : Nat) (ws : List Nat),
      checkAff3Loop e1 canE3 es w rem ws = true → e20 ∈ es →
      ∃ t ∈ ([0, e1, e20] : List Nat), ∃ u ∈ units390, ∃ ws4,
        canE3.get? (affSort u t [0, e1, e20]) = some ws4 := by
  intro es; induction es with
  | nil => intro _ _ _ _ hm; simp at hm
  | cons e2 es ih =>
    intro w rem ws hchk hm
    simp only [checkAff3Loop] at hchk
    rcases List.mem_cons.mp hm with rfl | htail
    · have hne : (e20 == e1) = false := by simp [hne12]
      rw [hne] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      split_ifs at hchk with hc0 hodd
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hge5 := odd_pool_card_ge hcard hE4 (fun x hxB hodd =>
          odd_mem_pool3H h0B hnu he1 he20 he1ev he20ev he1B he20B hxB hodd)
        omega
      · simp only [Bool.and_eq_true] at hchk
        exact (checkColl390_sound hnc
          (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> omega)
          (by simp; omega)
          (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> assumption) hchk.1).elim
      · let t0 := match ((popCode w rem ws).1 / 2 - 1) % 3 with | 0 => 0 | 1 => e1 | _ => e20
        cases hget : canE3.get? (affSort (getUnit (((popCode w rem ws).1 / 2 - 1) / 3)) t0 [0, e1, e20]) with
        | none => change (match canE3.get? (affSort (getUnit (((popCode w rem ws).1 / 2 - 1) / 3)) t0 [0, e1, e20]) with | some _ => _ | none => false) = true at hchk; rw [hget] at hchk; exact Bool.noConfusion hchk
        | some ws4 =>
          have htmem : t0 ∈ ([0, e1, e20] : List Nat) := by
            dsimp only [t0]
            have hlt3 : ((popCode w rem ws).1 / 2 - 1) % 3 < 3 := Nat.mod_lt _ (by decide)
            generalize ((popCode w rem ws).1 / 2 - 1) % 3 = ti at hlt3 ⊢
            interval_cases ti <;> simp
          exact ⟨t0, htmem, _, getUnit_mem _, ws4, hget⟩
    · split_ifs at hchk with hskip hc0 hodd
      · exact ih _ _ _ hchk htail
      · simp only [Bool.and_eq_true] at hchk; exact ih _ _ _ hchk.2 htail
      · simp only [Bool.and_eq_true] at hchk; exact ih _ _ _ hchk.2 htail
      · let t0 := match ((popCode w rem ws).1 / 2 - 1) % 3 with | 0 => 0 | 1 => e1 | _ => e2
        cases hget : canE3.get? (affSort (getUnit (((popCode w rem ws).1 / 2 - 1) / 3)) t0 [0, e1, e2]) with
        | none => change (match canE3.get? (affSort (getUnit (((popCode w rem ws).1 / 2 - 1) / 3)) t0 [0, e1, e2]) with | some _ => _ | none => false) = true at hchk; rw [hget] at hchk; exact Bool.noConfusion hchk
        | some _ => change (match canE3.get? (affSort (getUnit (((popCode w rem ws).1 / 2 - 1) / 3)) t0 [0, e1, e2]) with | some _ => _ | none => false) = true at hchk; rw [hget] at hchk; exact ih _ _ _ hchk htail

private lemma checkAff4Loop_sound {B : Finset V390} (hcard : B.card = 9) (h0B : (0 : V390) ∈ B)
    (hE4 : (B.filter (fun x => x.val % 2 = 0)).card = 4)
    (hnu : ∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a))
    (hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    {a1 a2 e40 : Nat} (ha1 : a1 < 390) (ha2 : a2 < 390) (he40 : e40 < 390)
    (ha1ev : a1 % 2 = 0) (ha2ev : a2 % 2 = 0) (he40ev : e40 % 2 = 0)
    (hnd4 : ([0, a1, a2, e40] : List Nat).Nodup)
    (ha1B : (a1 : V390) ∈ B) (ha2B : (a2 : V390) ∈ B) (he40B : (e40 : V390) ∈ B)
    (hmatch4 : matchHi a1 a2 e40 = true)
    (canE4 : KTree Unit) :
    ∀ (es : List Nat) (w rem : Nat) (ws : List Nat),
      checkAff4Loop a1 a2 canE4 es w rem ws = true → e40 ∈ es →
      ∃ t ∈ ([0, a1, a2, e40] : List Nat), ∃ u ∈ units390,
        canE4.get? (affSort u t [0, a1, a2, e40]) = some () := by
  intro es; induction es with
  | nil => intro _ _ _ _ hm; simp at hm
  | cons e4 es ih =>
    intro w rem ws hchk hm
    simp only [checkAff4Loop] at hchk
    rcases List.mem_cons.mp hm with rfl | htail
    · have hneq : e40 ≠ a1 ∧ e40 ≠ a2 := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd4; tauto
      have hskip : (e40 == a1 || e40 == a2 || !matchHi a1 a2 e40) = false := by simp [hneq.1, hneq.2, hmatch4]
      rw [hskip] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      split_ifs at hchk with hc0 hodd
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hge5 := odd_pool_card_ge hcard hE4 (fun x hxB hodd =>
          odd_mem_pool4H h0B hnu ha1 ha2 he40 ha1ev ha2ev he40ev ha1B ha2B he40B hxB hodd)
        omega
      · simp only [Bool.and_eq_true] at hchk
        exact (checkColl390_sound hnc
          (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> omega)
          hnd4
          (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption) hchk.1).elim
      · let t0 := match ((popCode w rem ws).1 / 2 - 1) % 4 with | 0 => 0 | 1 => a1 | 2 => a2 | _ => e40
        cases hget : canE4.get? (affSort (getUnit (((popCode w rem ws).1 / 2 - 1) / 4)) t0 [0, a1, a2, e40]) with
        | none => change (match canE4.get? (affSort (getUnit (((popCode w rem ws).1 / 2 - 1) / 4)) t0 [0, a1, a2, e40]) with | some _ => _ | none => false) = true at hchk; rw [hget] at hchk; exact Bool.noConfusion hchk
        | some u =>
          cases u
          have htmem : t0 ∈ ([0, a1, a2, e40] : List Nat) := by
            dsimp only [t0]
            have hlt4 : ((popCode w rem ws).1 / 2 - 1) % 4 < 4 := Nat.mod_lt _ (by decide)
            generalize ((popCode w rem ws).1 / 2 - 1) % 4 = ti at hlt4 ⊢
            interval_cases ti <;> simp
          exact ⟨t0, htmem, _, getUnit_mem _, hget⟩
    · split_ifs at hchk with hskip hc0 hodd
      · exact ih _ _ _ hchk htail
      · simp only [Bool.and_eq_true] at hchk; exact ih _ _ _ hchk.2 htail
      · simp only [Bool.and_eq_true] at hchk; exact ih _ _ _ hchk.2 htail
      · let t0 := match ((popCode w rem ws).1 / 2 - 1) % 4 with | 0 => 0 | 1 => a1 | 2 => a2 | _ => e4
        cases hget : canE4.get? (affSort (getUnit (((popCode w rem ws).1 / 2 - 1) / 4)) t0 [0, a1, a2, e4]) with
        | none => change (match canE4.get? (affSort (getUnit (((popCode w rem ws).1 / 2 - 1) / 4)) t0 [0, a1, a2, e4]) with | some _ => _ | none => false) = true at hchk; rw [hget] at hchk; exact Bool.noConfusion hchk
        | some _ => change (match canE4.get? (affSort (getUnit (((popCode w rem ws).1 / 2 - 1) / 4)) t0 [0, a1, a2, e4]) with | some _ => _ | none => false) = true at hchk; rw [hget] at hchk; exact ih _ _ _ hchk htail

private lemma even_mem_evens390 (e : V390) (hne0 : e ≠ 0) (hev : e.val % 2 = 0) :
    e.val ∈ evens390 := by
  have hlt := e.val_lt
  have hpos : 0 < e.val := by
    by_contra h0; apply hne0; exact ZMod.val_injective 390 (by rw [ZMod.val_zero]; omega)
  have hcheck : (List.range 390).all (fun n => !(0 < n && n % 2 == 0) || evens390.contains n) = true := by
    decide +kernel
  have hm := List.all_eq_true.mp hcheck e.val (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, List.contains_eq_mem, decide_eq_true_eq] at hm
  rcases hm with (h1 | h2) | h3
  · exact (h1 hpos).elim
  · exact (h2 hev).elim
  · exact h3

private lemma scale_even390_to_d (e : V390) (hne0 : e ≠ 0) (hev : e.val % 2 = 0) :
    ∃ u ∈ units390, (u * e.val) % 390 ∈ ([2, 6, 10, 26, 30, 78, 130] : List Nat) := by
  have hemem := even_mem_evens390 e hne0 hev
  have hall : (evens390.all (fun n => units390.any (fun u =>
      ([2, 6, 10, 26, 30, 78, 130] : List Nat).contains ((u * n) % 390)))) = true := by decide +kernel
  have h := List.all_eq_true.mp hall e.val hemem
  obtain ⟨u, hu, hcond⟩ := List.any_eq_true.mp h
  rw [List.contains_eq_mem, decide_eq_true_eq] at hcond
  exact ⟨u, hu, hcond⟩

private lemma affSort_sound {B : Finset V390} {L : List Nat} {u t : Nat} (hu : u ∈ units390)
    (htlt : t < 390) (htev : t % 2 = 0)
    (hLlt : ∀ z ∈ L, z < 390) (hLev : ∀ z ∈ L, z % 2 = 0) (hLnd : L.Nodup)
    (hLB : ∀ z ∈ L, (z : V390) ∈ B) :
    ∃ v : V390ˣ, (v : V390) = (u : V390) ∧
      (∀ z ∈ affSort u t L, z < 390 ∧ z % 2 = 0) ∧
      (affSort u t L).Nodup ∧
      (affSort u t L).length = L.length ∧
      (∀ z ∈ affSort u t L, (z : V390) ∈ B.image (fun x => (v : V390) * (x - (t : V390)))) := by
  obtain ⟨v, hv⟩ := unit_of_mem_units390 hu
  have hfinj : Function.Injective (fun x : V390 => (v : V390) * (x - (t : V390))) := fun x y h => by
    have h1 := congrArg (fun z => ((v⁻¹ : V390ˣ) : V390) * z + (t : V390)) h
    simpa only [← mul_assoc, Units.inv_mul, one_mul, sub_add_cancel] using h1
  have hmap_nd : (L.map (fun x => (u * sub390 x t) % 390)).Nodup := by
    refine List.Nodup.map_on ?_ hLnd
    intro a ha b hb hab
    have h1 : (((u * sub390 a t) % 390 : Nat) : V390) = (((u * sub390 b t) % 390 : Nat) : V390) := by rw [hab]
    simp only [ZMod.natCast_mod, Nat.cast_mul, ← hv, sub390_cast a t (hLlt a ha) htlt,
      sub390_cast b t (hLlt b hb) htlt] at h1
    have h2 := congrArg ZMod.val (hfinj h1)
    rwa [ZMod.val_natCast_of_lt (hLlt a ha), ZMod.val_natCast_of_lt (hLlt b hb)] at h2
  refine ⟨v, hv, ?_, sortNat_nodup hmap_nd, by rw [affSort, sortNat_length, List.length_map], ?_⟩
  · intro z hz
    rw [affSort, sortNat_mem_iff] at hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have hxe := hLev x hx
    have hsub_ev : sub390 x t % 2 = 0 := by simp only [sub390]; omega
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    have : (u * sub390 x t % 390) % 2 = (u * sub390 x t) % 2 := by omega
    rw [this, Nat.mul_mod, hsub_ev, mul_zero]; rfl
  · intro z hz
    rw [affSort, sortNat_mem_iff] at hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    refine Finset.mem_image.mpr ⟨(x : V390), hLB x hx, ?_⟩
    simp only [ZMod.natCast_mod, Nat.cast_mul, ← hv, sub390_cast x t (hLlt x hx) htlt]

private theorem main_proof :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1.H1 := by
  classical
  intro B hcard h0B hE4 hprof hnu
  by_contra hcoll
  have hnc : ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a) :=
    fun a ha S hS T hT hne hsum => hcoll ⟨a, ha, S, hS, T, hT, hne, hsum⟩
  let E0 := B.filter (fun x => x.val % 2 = 0)
  have h0E0 : (0 : V390) ∈ E0 := Finset.mem_filter.mpr ⟨h0B, by decide⟩
  have hE0e : (E0.erase 0).card = 3 := by rw [Finset.card_erase_of_mem h0E0, hE4]
  obtain ⟨e1_0, he1_0⟩ := Finset.card_pos.mp (by omega : 0 < (E0.erase 0).card)
  have he1_0_ne0 : e1_0 ≠ 0 := (Finset.mem_erase.mp he1_0).1
  have he1_0_ev : e1_0.val % 2 = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase he1_0)).2
  obtain ⟨u0, hu0, hu0d⟩ := scale_even390_to_d e1_0 he1_0_ne0 he1_0_ev
  obtain ⟨v0, hv0⟩ := unit_of_mem_units390 hu0
  let B1 := B.image (fun x => (v0 : V390) * (x - 0))
  obtain ⟨hf0inj, hB1c, h0B1, hE4_1, hnu1, hnc1, hmod2_1⟩ :=
    aff_preserves B v0 0 h0B (by decide) hcard hE4 hnu hnc
  let e1 := (u0 * e1_0.val) % 390
  have he1_cast : (e1 : V390) = (v0 : V390) * (e1_0 - 0) := by
    simp only [e1, sub_zero, ZMod.natCast_mod, Nat.cast_mul, hv0, ZMod.natCast_zmod_val]
  have he1B1 : (e1 : V390) ∈ B1 := he1_cast ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase he1_0)).1
  let E1 := B1.filter (fun x => x.val % 2 = 0)
  have h0E1 : (0 : V390) ∈ E1 := Finset.mem_filter.mpr ⟨h0B1, by decide⟩
  have he1E1 : (e1 : V390) ∈ E1 := Finset.mem_filter.mpr ⟨he1B1, by rw [he1_cast, hmod2_1]; exact he1_0_ev⟩
  have he1_ne0_v : (e1 : V390) ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu0d
    rcases hu0d with h | h | h | h | h | h | h <;> rw [show e1 = _ from h] <;> decide
  have hE1rem : ((E1.erase 0).erase (e1 : V390)).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he1_ne0_v, he1E1⟩), Finset.card_erase_of_mem h0E1, hE4_1]
  obtain ⟨e2v, he2v⟩ := Finset.card_pos.mp (by omega : 0 < ((E1.erase 0).erase (e1 : V390)).card)
  have he2v_nee1 : e2v ≠ (e1 : V390) := (Finset.mem_erase.mp he2v).1
  have he2v_ne0 : e2v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he2v)).1
  have he2vE1 : e2v ∈ E1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he2v)
  have he2vB1 : e2v ∈ B1 := (Finset.mem_filter.mp he2vE1).1
  have he2v_ev : e2v.val % 2 = 0 := (Finset.mem_filter.mp he2vE1).2
  have he2_mem : e2v.val ∈ evens390 := even_mem_evens390 e2v he2v_ne0 he2v_ev
  -- Pick the 4th even element e4v_1 in B1 \ {0, e1, e2v}
  have hE1rem3 : (((E1.erase 0).erase (e1 : V390)).erase e2v).card = 1 := by
    rw [Finset.card_erase_of_mem he2v, hE1rem]
  obtain ⟨e4v1, he4v1⟩ := Finset.card_pos.mp (by omega : 0 < (((E1.erase 0).erase (e1 : V390)).erase e2v).card)
  have he4v1_nee2 : e4v1 ≠ e2v := (Finset.mem_erase.mp he4v1).1
  have he4v1_nee1 : e4v1 ≠ (e1 : V390) := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he4v1)).1
  have he4v1_ne0 : e4v1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he4v1))).1
  have he4v1E1 : e4v1 ∈ E1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he4v1))
  have he4v1B1 : e4v1 ∈ B1 := (Finset.mem_filter.mp he4v1E1).1
  have he4v1_ev : e4v1.val % 2 = 0 := (Finset.mem_filter.mp he4v1E1).2
  have he1_lt : e1 < 390 := Nat.mod_lt _ (by decide)
  have he1_ev : e1 % 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu0d
    rcases hu0d with h | h | h | h | h | h | h <;> (dsimp only [e1]; rw [h])
  have he1_ne0 : e1 ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu0d
    rcases hu0d with h | h | h | h | h | h | h <;> dsimp only [e1] <;> rw [h] <;> decide
  have he2_ne0 : e2v.val ≠ 0 := fun h => he2v_ne0 (ZMod.val_injective 390 (by rw [h, ZMod.val_zero]))
  have he2_nee1 : e2v.val ≠ e1 := fun h => he2v_nee1 (ZMod.val_injective 390 (by rw [h, ZMod.val_natCast_of_lt he1_lt]))
  -- Step 1: aff3 -> canE3Tree
  have haff3 : ∃ t ∈ ([0, e1, e2v.val] : List Nat), ∃ u ∈ units390, ∃ ws4,
      canE3Tree.get? (affSort u t [0, e1, e2v.val]) = some ws4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu0d
    rcases hu0d with h | h | h | h | h | h | h
    · exact checkAff3Loop_sound hB1c h0B1 hE4_1 hnu1 hnc1 he1_lt e2v.val_lt he1_ev he2v_ev he1_ne0 he2_ne0 he2_nee1
        he1B1 (by rwa [ZMod.natCast_zmod_val]) canE3Tree evens390 0 0 aff3Words_1 (by simpa [checkAff3ForD, e1, h] using aff3_1_ok) he2_mem
    · exact checkAff3Loop_sound hB1c h0B1 hE4_1 hnu1 hnc1 he1_lt e2v.val_lt he1_ev he2v_ev he1_ne0 he2_ne0 he2_nee1
        he1B1 (by rwa [ZMod.natCast_zmod_val]) canE3Tree evens390 0 0 aff3Words_3 (by simpa [checkAff3ForD, e1, h] using aff3_3_ok) he2_mem
    · exact checkAff3Loop_sound hB1c h0B1 hE4_1 hnu1 hnc1 he1_lt e2v.val_lt he1_ev he2v_ev he1_ne0 he2_ne0 he2_nee1
        he1B1 (by rwa [ZMod.natCast_zmod_val]) canE3Tree evens390 0 0 aff3Words_5 (by simpa [checkAff3ForD, e1, h] using aff3_5_ok) he2_mem
    · exact checkAff3Loop_sound hB1c h0B1 hE4_1 hnu1 hnc1 he1_lt e2v.val_lt he1_ev he2v_ev he1_ne0 he2_ne0 he2_nee1
        he1B1 (by rwa [ZMod.natCast_zmod_val]) canE3Tree evens390 0 0 aff3Words_13 (by simpa [checkAff3ForD, e1, h] using aff3_13_ok) he2_mem
    · exact checkAff3Loop_sound hB1c h0B1 hE4_1 hnu1 hnc1 he1_lt e2v.val_lt he1_ev he2v_ev he1_ne0 he2_ne0 he2_nee1
        he1B1 (by rwa [ZMod.natCast_zmod_val]) canE3Tree evens390 0 0 aff3Words_15 (by simpa [checkAff3ForD, e1, h] using aff3_15_ok) he2_mem
    · exact checkAff3Loop_sound hB1c h0B1 hE4_1 hnu1 hnc1 he1_lt e2v.val_lt he1_ev he2v_ev he1_ne0 he2_ne0 he2_nee1
        he1B1 (by rwa [ZMod.natCast_zmod_val]) canE3Tree evens390 0 0 aff3Words_39 (by simpa [checkAff3ForD, e1, h] using aff3_39_ok) he2_mem
    · exact checkAff3Loop_sound hB1c h0B1 hE4_1 hnu1 hnc1 he1_lt e2v.val_lt he1_ev he2v_ev he1_ne0 he2_ne0 he2_nee1
        he1B1 (by rwa [ZMod.natCast_zmod_val]) canE3Tree evens390 0 0 aff3Words_65 (by simpa [checkAff3ForD, e1, h] using aff3_65_ok) he2_mem
  obtain ⟨t1, ht1, u1, hu1, ws4, hget3⟩ := haff3
  have hchk4node := KTree.get?_sound canE3Tree canE3_ok _ _ hget3
  have ht1_lt : t1 < 390 := by simp at ht1; rcases ht1 with rfl | rfl | rfl <;> [decide; exact he1_lt; exact e2v.val_lt]
  have ht1_ev : t1 % 2 = 0 := by simp at ht1; rcases ht1 with rfl | rfl | rfl <;> [decide; exact he1_ev; exact he2v_ev]
  have ht1B1 : (t1 : V390) ∈ B1 := by simp at ht1; rcases ht1 with rfl | rfl | rfl <;> [exact h0B1; exact he1B1; rwa [ZMod.natCast_zmod_val]]
  obtain ⟨v1, hv1, h3info, h3nd, h3len, h3B2⟩ := affSort_sound (B := B1) (L := [0, e1, e2v.val]) hu1 ht1_lt ht1_ev
    (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> [decide; exact he1_lt; exact e2v.val_lt])
    (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> [decide; exact he1_ev; exact he2v_ev])
    (by simp; omega)
    (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> [exact h0B1; exact he1B1; rwa [ZMod.natCast_zmod_val]])
  let B2 := B1.image (fun x => (v1 : V390) * (x - (t1 : V390)))
  obtain ⟨hf1inj, hB2c, h0B2, hE4_2, hnu2, hnc2, hmod2_2⟩ :=
    aff_preserves B1 v1 (t1 : V390) ht1B1 (by rw [ZMod.val_natCast_of_lt ht1_lt]; exact ht1_ev) hB1c hE4_1 hnu1 hnc1
  rcases h3eq : affSort u1 t1 [0, e1, e2v.val] with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩ <;> simp [h3eq] at h3len
  rw [h3eq] at hchk4node h3info h3nd h3B2
  have hc0_zero : c0 = 0 := by
    cases c0 with | zero => rfl | succ k => simp [checkAff4Node] at hchk4node
  subst hc0_zero
  simp only [checkAff4Node] at hchk4node
  -- Map e4v1 into B2
  let e4v2 : V390 := (v1 : V390) * (e4v1 - (t1 : V390))
  have he4v2B2 : e4v2 ∈ B2 := Finset.mem_image_of_mem _ he4v1B1
  have he4v2_ev : e4v2.val % 2 = 0 := by dsimp only [e4v2]; rw [hmod2_2]; exact he4v1_ev
  have he4v2_not3 : e4v2.val ∉ ([0, c1, c2] : List Nat) := by
    intro hm
    have hm' : e4v2.val ∈ affSort u1 t1 [0, e1, e2v.val] := h3eq ▸ hm
    rw [affSort, sortNat_mem_iff] at hm'
    obtain ⟨x, hx, hux⟩ := List.mem_map.mp hm'
    have hcast : (v1 : V390) * ((x : V390) - (t1 : V390)) = (v1 : V390) * (e4v1 - (t1 : V390)) := by
      have : (((u1 * sub390 x t1) % 390 : Nat) : V390) = e4v2 := by rw [hux, ZMod.natCast_zmod_val]
      have hxlt : x < 390 := by simp at hx; rcases hx with rfl | rfl | rfl <;> [decide; exact he1_lt; exact e2v.val_lt]
      simpa only [e4v2, ZMod.natCast_mod, Nat.cast_mul, hv1, sub390_cast x t1 hxlt ht1_lt] using this
    have hxe := hf1inj hcast
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact he4v1_ne0 (by simpa using hxe.symm)
    · exact he4v1_nee1 hxe.symm
    · rw [ZMod.natCast_zmod_val] at hxe; exact he4v1_nee2 hxe.symm
  have he4v2_ne0 : e4v2 ≠ 0 := fun h => he4v2_not3 (by simp [h])
  have he4v2_mem : e4v2.val ∈ evens390 := even_mem_evens390 e4v2 he4v2_ne0 he4v2_ev
  have h4nd_2 : ([0, c1, c2, e4v2.val] : List Nat).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h3nd he4v2_not3 ⊢
    exact ⟨⟨h3nd.1.1, h3nd.1.2, Ne.symm he4v2_not3.1⟩, ⟨h3nd.2.1, Ne.symm he4v2_not3.2.1⟩, Ne.symm he4v2_not3.2.2, by simp⟩
  obtain ⟨hp1_3, _, _⟩ := aff_preserves_profile B v0 0 (by decide)
  obtain ⟨hp2_3, _, _⟩ := aff_preserves_profile B1 v1 (t1 : V390) (by rw [ZMod.val_natCast_of_lt ht1_lt]; exact ht1_ev)
  have hprof2 : ((B2.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 3)).card = 3 :=
    hp2_3.trans (hp1_3.trans hprof)
  obtain ⟨hcm3_2, _, _⟩ := E4_profile_eval hE4_2
    (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> [decide; exact (h3info _ (by simp)).1; exact (h3info _ (by simp)).1; exact e4v2.val_lt])
    h4nd_2
    (fun z hz => by
      simp at hz; rcases hz with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h0B2, by decide⟩
      · exact Finset.mem_filter.mpr ⟨h3B2 _ (by simp), by rw [ZMod.val_natCast_of_lt (h3info _ (by simp)).1]; exact (h3info _ (by simp)).2⟩
      · exact Finset.mem_filter.mpr ⟨h3B2 _ (by simp), by rw [ZMod.val_natCast_of_lt (h3info _ (by simp)).1]; exact (h3info _ (by simp)).2⟩
      · exact Finset.mem_filter.mpr ⟨by rwa [ZMod.natCast_zmod_val], by rwa [ZMod.natCast_zmod_val]⟩)
  have hmatch2 : matchHi c1 c2 e4v2.val = true := by
    simp only [matchHi, beq_iff_eq]; exact hcm3_2.symm.trans hprof2
  -- Step 2: aff4 -> canE4Tree
  obtain ⟨t2, ht2, u2, hu2, hget4⟩ := checkAff4Loop_sound hB2c h0B2 hE4_2 hnu2 hnc2
    (h3info c1 (by simp)).1 (h3info c2 (by simp)).1 e4v2.val_lt
    (h3info c1 (by simp)).2 (h3info c2 (by simp)).2 he4v2_ev
    h4nd_2 (h3B2 c1 (by simp)) (h3B2 c2 (by simp)) (by rwa [ZMod.natCast_zmod_val])
    hmatch2 canE4Tree evens390 0 0 ws4 hchk4node he4v2_mem
  have hchkE4 := KTree.get?_sound canE4Tree canE4_ok _ _ hget4
  have ht2_lt : t2 < 390 := by
    simp at ht2; rcases ht2 with rfl | rfl | rfl | rfl
    · decide
    · exact (h3info _ (by simp)).1
    · exact (h3info _ (by simp)).1
    · exact e4v2.val_lt
  have ht2_ev : t2 % 2 = 0 := by
    simp at ht2; rcases ht2 with rfl | rfl | rfl | rfl
    · decide
    · exact (h3info _ (by simp)).2
    · exact (h3info _ (by simp)).2
    · exact he4v2_ev
  have ht2B2 : (t2 : V390) ∈ B2 := by
    simp at ht2; rcases ht2 with rfl | rfl | rfl | rfl
    · exact h0B2
    · exact h3B2 _ (by simp)
    · exact h3B2 _ (by simp)
    · rwa [ZMod.natCast_zmod_val]
  obtain ⟨v2, hv2, h4info, h4nd, h4len, h4B3⟩ := affSort_sound (B := B2) (L := [0, c1, c2, e4v2.val]) hu2 ht2_lt ht2_ev
    (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> [decide; exact (h3info _ (by simp)).1; exact (h3info _ (by simp)).1; exact e4v2.val_lt])
    (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> [decide; exact (h3info _ (by simp)).2; exact (h3info _ (by simp)).2; exact he4v2_ev])
    h4nd_2
    (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> [exact h0B2; exact h3B2 _ (by simp); exact h3B2 _ (by simp); rwa [ZMod.natCast_zmod_val]])
  let B3 := B2.image (fun x => (v2 : V390) * (x - (t2 : V390)))
  obtain ⟨_, hB3c, h0B3, hE4_3, hnu3, hnc3, _⟩ :=
    aff_preserves B2 v2 (t2 : V390) ht2B2 (by rw [ZMod.val_natCast_of_lt ht2_lt]; exact ht2_ev) hB2c hE4_2 hnu2 hnc2
  rcases h4eq : affSort u2 t2 [0, c1, c2, e4v2.val] with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp [h4eq] at h4len
  rw [h4eq] at hchkE4 h4info h4nd h4B3
  have ha0_zero : a0 = 0 := by
    cases a0 with | zero => rfl | succ k => simp [checkE4NodeHi] at hchkE4
  subst ha0_zero
  obtain ⟨hp1_3, _, _⟩ := aff_preserves_profile B v0 0 (by decide)
  obtain ⟨hp2_3, _, _⟩ := aff_preserves_profile B1 v1 (t1 : V390) (by rw [ZMod.val_natCast_of_lt ht1_lt]; exact ht1_ev)
  obtain ⟨hp3_3, _, _⟩ := aff_preserves_profile B2 v2 (t2 : V390) (by rw [ZMod.val_natCast_of_lt ht2_lt]; exact ht2_ev)
  have hprof3 : ((B3.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 3)).card = 3 := by
    exact hp3_3.trans (hp2_3.trans (hp1_3.trans hprof))
  obtain ⟨hcm3, _, _⟩ := E4_profile_eval hE4_3 (fun z hz => (h4info z hz).1) h4nd
    (fun z hz => Finset.mem_filter.mpr ⟨h4B3 z hz, by rw [ZMod.val_natCast_of_lt (h4info z hz).1]; exact (h4info z hz).2⟩)
  have hmatch : matchHi a1 a2 a3 = true := by
    simp only [matchHi, beq_iff_eq]; exact hcm3.symm.trans hprof3
  have hchkE4' : checkE4Node [0, a1, a2, a3] () = true := by
    simp only [checkE4NodeHi, hmatch, Bool.not_true, Bool.false_or] at hchkE4
    exact hchkE4
  -- Extract the 5 odd elements of B3
  let O3 := B3.filter (fun x => ¬ x.val % 2 = 0)
  have hO3c : O3.card = 5 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := B3) (p := fun x : V390 => x.val % 2 = 0)
    dsimp only [O3, B3] at hadd ⊢; omega
  have hdiv2_inj : Set.InjOn (fun x : V390 => x.val / 2) (O3 : Set V390) := by
    intro x hx y hy hxy
    have hx1 : x.val % 2 = 1 := by have := (Finset.mem_filter.mp hx).2; omega
    have hy1 : y.val % 2 = 1 := by have := (Finset.mem_filter.mp hy).2; omega
    dsimp only at hxy; apply ZMod.val_injective 390; omega
  let ks := (O3.image (fun x : V390 => x.val / 2)).sort (· ≤ ·)
  have hks_len : ks.length = 5 := by
    rw [Finset.length_sort, Finset.card_image_of_injOn hdiv2_inj]; exact hO3c
  have hks_pw : ks.Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  rcases hkeq : ks with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | _⟩⟩⟩⟩⟩ <;> simp [hkeq] at hks_len
  have hks_mem : ∀ k ∈ ks, k < 195 ∧ k ∈ pool4H a1 a2 a3 ∧ ((2 * k + 1 : Nat) : V390) ∈ B3 := by
    intro k hk
    simp only [ks, Finset.mem_sort, Finset.mem_image] at hk
    obtain ⟨x, hxO3, rfl⟩ := hk
    obtain ⟨hxB3, hxne0⟩ := Finset.mem_filter.mp hxO3
    have hx1 : x.val % 2 = 1 := by omega
    have hxlt := x.val_lt
    refine ⟨by omega,
      odd_mem_pool4H h0B3 hnu3 (h4info a1 (by simp)).1 (h4info a2 (by simp)).1 (h4info a3 (by simp)).1
        (h4info a1 (by simp)).2 (h4info a2 (by simp)).2 (h4info a3 (by simp)).2
        (h4B3 a1 (by simp)) (h4B3 a2 (by simp)) (h4B3 a3 (by simp)) hxB3 hx1, ?_⟩
    have heq : 2 * (x.val / 2) + 1 = x.val := by omega
    rwa [heq, ZMod.natCast_zmod_val]
  rw [hkeq] at hks_pw
  have hk12 : k1 < k2 := (List.pairwise_cons.mp hks_pw).1 k2 (by simp)
  have hk23 : k2 < k3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hks_pw).2).1 k3 (by simp)
  have hk34 : k3 < k4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hks_pw).2).2).1 k4 (by simp)
  have hk45 : k4 < k5 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hks_pw).2).2).2).1 k5 (by simp)
  have hk1i := hks_mem k1 (by rw [hkeq]; simp)
  have hk2i := hks_mem k2 (by rw [hkeq]; simp)
  have hk3i := hks_mem k3 (by rw [hkeq]; simp)
  have hk4i := hks_mem k4 (by rw [hkeq]; simp)
  have hk5i := hks_mem k5 (by rw [hkeq]; simp)
  exact checkE4Node_sound hnc3 (fun z hz => (h4info z hz).1) h4nd h4B3
    ⟨(h4info a1 (by simp)).2, (h4info a2 (by simp)).2, (h4info a3 (by simp)).2⟩
    hk12 hk23 hk34 hk45 hk5i.1 hk1i.2.1 hk2i.2.1 hk3i.2.1 hk4i.2.1 hk5i.2.1
    hk1i.2.2 hk2i.2.2 hk3i.2.2 hk4i.2.2 hk5i.2.2 hchkE4'

end Mod390H2R1H4R1H1

theorem OMA.solution :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1.H1 :=
  Mod390H2R1H4R1H1.main_proof
