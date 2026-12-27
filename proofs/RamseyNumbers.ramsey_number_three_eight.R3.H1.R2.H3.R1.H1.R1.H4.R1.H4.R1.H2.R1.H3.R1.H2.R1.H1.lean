import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

namespace R38Core

def base13 : List Nat := [1, 2, 4, 8, 16, 32, 64, 3, 5, 10, 20, 97, 98]
def dCands : List Nat := [13, 14, 19, 22, 25, 26, 28]
def pairCands : List Nat := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24]

def lexKey (a b c : Nat) : Nat := Nat.add (Nat.add (Nat.mul a 1024) (Nat.mul b 32)) c

def degVec (m : Nat) : Nat :=
  Nat.add (Nat.land m 1) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight m 1) 1) 8)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight m 2) 1) 64)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight m 3) 1) 512)
           (Nat.mul (Nat.land (Nat.shiftRight m 4) 1) 4096))))

def degTarget : Nat := 18642

def degOK (d0 y0 y1 y2 z0 z1 z2 : Nat) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (degVec d0) (degVec y0)) (degVec y1)) (degVec y2)) (degVec z0)) (degVec z1)) (degVec z2)) degTarget

def getL (L i : Nat) : Nat := Nat.land (Nat.shiftRight L (Nat.mul i 7)) 127

def packLabelsAux : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, i => Nat.lor (Nat.shiftLeft (Nat.land x 127) (Nat.mul i 7)) (packLabelsAux xs (Nat.add i 1))

def packLabels (ls : List Nat) : Nat := packLabelsAux ls 0

def setEdge (m u v : Nat) : Nat :=
  Nat.lor (Nat.lor m (Nat.shiftLeft 1 (Nat.add (Nat.mul u 20) v))) (Nat.shiftLeft 1 (Nat.add (Nat.mul v 20) u))

def initNoInner (L u : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | v, fuel + 1 =>
    let rest := initNoInner L u (Nat.add v 1) fuel
    match Nat.beq u v with
    | true => Nat.lor rest (Nat.shiftLeft 1 (Nat.add (Nat.mul u 20) v))
    | false =>
      match Nat.beq (Nat.land (getL L u) (getL L v)) 0 with
      | true => rest
      | false => Nat.lor rest (Nat.shiftLeft 1 (Nat.add (Nat.mul u 20) v))

def initNoOuter (L n : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | u, fuel + 1 => Nat.lor (initNoInner L u 0 n) (initNoOuter L n (Nat.add u 1) fuel)

def initNoBase13 : Nat := 0x1ae2019e1005140128a00d8501b8301840018200041000208005040128200981

def initNoExtraInner (L u : Nat) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | v, fuel + 1, acc =>
    let acc' :=
      match Nat.beq u v with
      | true => Nat.lor acc (Nat.shiftLeft 1 (Nat.add (Nat.mul u 20) v))
      | false =>
        match Nat.beq (Nat.land (getL L u) (getL L v)) 0 with
        | true => acc
        | false => setEdge acc u v
    initNoExtraInner L u (Nat.add v 1) fuel acc'

def initNoExtra (L : Nat) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | u, fuel + 1, acc =>
    initNoExtra L (Nat.add u 1) fuel (initNoExtraInner L u 0 (Nat.add u 1) acc)

def initNoFast (L n : Nat) : Nat :=
  initNoExtra L 13 (Nat.sub n 13) initNoBase13

def pop7 (s : Nat) : Nat :=
  Nat.add (Nat.land s 1) (Nat.add (Nat.land (Nat.shiftRight s 1) 1)
  (Nat.add (Nat.land (Nat.shiftRight s 2) 1) (Nat.add (Nat.land (Nat.shiftRight s 3) 1)
  (Nat.add (Nat.land (Nat.shiftRight s 4) 1) (Nat.add (Nat.land (Nat.shiftRight s 5) 1)
  (Nat.land (Nat.shiftRight s 6) 1))))))

def extractBits : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, c => Nat.land c 31 :: extractBits k (Nat.shiftRight c 5)

def buildMaskBits : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, c, acc => buildMaskBits k (Nat.shiftRight c 5) (Nat.lor acc (Nat.shiftLeft 1 (Nat.land c 31)))

def checkIdxsBits (n L no vs s : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, c => some c
  | k + 1, prev, c =>
    let i := Nat.land c 31
    match Nat.blt prev i with
    | false => none
    | true =>
      match Nat.blt i n with
      | false => none
      | true =>
        let li := getL L i
        match Nat.beq (Nat.land li s) li with
        | false => none
        | true =>
          match Nat.beq (Nat.land (Nat.shiftRight no (Nat.mul i 20)) vs) vs with
          | false => none
          | true => checkIdxsBits n L no vs s k i (Nat.shiftRight c 5)

def checkHallBits (L n no s k c : Nat) : Option Nat :=
  match k with
  | 0 => none
  | k' + 1 =>
    match Nat.blt (pop7 s) (Nat.add k' 1) with
    | false => none
    | true =>
      let i0 := Nat.land c 31
      match Nat.blt i0 n with
      | false => none
      | true =>
        let rest := Nat.shiftRight c 5
        let vs := buildMaskBits k' rest (Nat.shiftLeft 1 i0)
        let li := getL L i0
        match Nat.beq (Nat.land li s) li with
        | false => none
        | true =>
          match Nat.beq (Nat.land (Nat.shiftRight no (Nat.mul i0 20)) vs) vs with
          | false => none
          | true => checkIdxsBits n L no vs s k' i0 rest

def evalStream (L n : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, yes, no, code =>
    match Nat.land code 3 with
    | 0 => checkHallBits L n no (Nat.land (Nat.shiftRight code 2) 127) (Nat.land (Nat.shiftRight code 9) 7) (Nat.shiftRight code 12)
    | 1 =>
      let u := Nat.land (Nat.shiftRight code 2) 31
      let v := Nat.land (Nat.shiftRight code 7) 31
      let w := Nat.land (Nat.shiftRight code 12) 31
      match Nat.blt u n with
      | false => none
      | true =>
        match Nat.blt v n with
        | false => none
        | true =>
          match Nat.blt w n with
          | false => none
          | true =>
            match Nat.beq (Nat.land (Nat.shiftRight yes (Nat.add (Nat.mul u 20) w)) 1) 1 with
            | false => none
            | true =>
              match Nat.beq (Nat.land (Nat.shiftRight yes (Nat.add (Nat.mul v 20) w)) 1) 1 with
              | false => none
              | true => evalStream L n fuel yes (setEdge no u v) (Nat.shiftRight code 17)
    | 2 =>
      let u := Nat.land (Nat.shiftRight code 2) 31
      let v := Nat.land (Nat.shiftRight code 7) 31
      match Nat.blt u v with
      | false => none
      | true =>
        match Nat.blt v n with
        | false => none
        | true =>
          match checkHallBits L n (setEdge no u v) (Nat.land (Nat.shiftRight code 12) 127) (Nat.land (Nat.shiftRight code 19) 7) (Nat.shiftRight code 22) with
          | some rem => evalStream L n fuel (setEdge yes u v) no rem
          | none => none
    | _ =>
      let u := Nat.land (Nat.shiftRight code 2) 31
      let v := Nat.land (Nat.shiftRight code 7) 31
      match Nat.blt u v with
      | false => none
      | true =>
        match Nat.blt v n with
        | false => none
        | true =>
          match evalStream L n fuel (setEdge yes u v) no (Nat.shiftRight code 12) with
          | some rem => evalStream L n fuel yes (setEdge no u v) rem
          | none => none

def checkCert (req : List Nat) (code : Nat) : Bool :=
  let ls := base13 ++ req
  let n := ls.length
  let L := packLabels ls
  let no0 := initNoFast L n
  (evalStream L n 88 0 no0 code).isSome

def checkNodupAux : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => Nat.beq y x)) && checkNodupAux xs

def checkMeta (req : List Nat) : Bool :=
  Nat.ble req.length 7 && req.all (fun m => Nat.blt m 128) && checkNodupAux (base13 ++ req)

inductive TreeArr
  | leaf (req : List Nat) (code : Nat)
  | node (l r : TreeArr)

def lookupTree : TreeArr → Nat → List Nat × Nat
  | TreeArr.leaf req code, _ => (req, code)
  | TreeArr.node l r, k =>
    match Nat.beq (Nat.mod k 2) 0 with
    | true => lookupTree l (Nat.div k 2)
    | false => lookupTree r (Nat.div k 2)

def checkArr : TreeArr → Bool
  | TreeArr.leaf req code => checkMeta req && checkCert req code
  | TreeArr.node l r => checkArr l && checkArr r

def orbitKey (d0 y0 y1 y2 z0 z1 z2 : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul d0 32) y0) 32) y1) 32) y2) 32) z0) 32) z1) 32) z2

inductive OrbitBST
  | empty
  | node (k v : Nat) (l r : OrbitBST)

def lookupOrbit : OrbitBST → Nat → Nat
  | OrbitBST.empty, _ => 0
  | OrbitBST.node k v l r, x =>
    match Nat.beq x k with
    | true => v
    | false =>
      match Nat.blt x k with
      | true => lookupOrbit l x
      | false => lookupOrbit r x

private theorem testBit_pow2_shift (a b : Nat) : (Nat.shiftLeft 1 a).testBit b = (a == b) := by
  change (1 <<< a).testBit b = (a == b)
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ b
  · rw [decide_eq_true h, Bool.true_and]
    cases hb : b - a with
    | zero =>
      have : a = b := by omega
      subst this; simp
    | succ k =>
      have hne : a ≠ b := by omega
      have h1 : Nat.testBit 1 (k + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      simp [h1, hne]
  · rw [decide_eq_false h, Bool.false_and]
    have hne : a ≠ b := by omega
    simp [hne]

private theorem testBit_packLabelsAux (ls : List Nat) :
    ∀ base i, i < ls.length → (packLabelsAux ls base >>> ((base + i) * 7)) &&& 127 = ls[i]! &&& 127 := by
  induction ls with
  | nil => intro _ _ h; simp at h
  | cons x xs ih =>
    intro base i hi
    apply Nat.eq_of_testBit_eq
    intro k
    have h127 : ∀ t, (127 : Nat).testBit t = decide (t < 7) := by
      intro t
      have : (127 : Nat) = 2 ^ 7 - 1 := by rfl
      rw [this]; exact Nat.testBit_two_pow_sub_one 7 t
    rw [Nat.testBit_and, Nat.testBit_and, h127]
    by_cases hk : k < 7
    · rw [decide_eq_true hk, Bool.and_true, Bool.and_true, Nat.testBit_shiftRight]
      unfold packLabelsAux
      change (((x &&& 127) <<< (base * 7)) ||| packLabelsAux xs (base + 1)).testBit ((base + i) * 7 + k) = _
      rw [Nat.testBit_or]
      cases i with
      | zero =>
        simp only [Nat.add_zero, List.getElem!_cons_zero]
        have hright : (packLabelsAux xs (base + 1)).testBit (base * 7 + k) = false := by
          have gen : ∀ ys b j, j < b * 7 → (packLabelsAux ys b).testBit j = false := by
            intro ys
            induction ys with
            | nil => intro _ _ _; simp [packLabelsAux]
            | cons y ys' ih2 =>
              intro b j hj
              unfold packLabelsAux
              change (((y &&& 127) <<< (b * 7)) ||| packLabelsAux ys' (b + 1)).testBit j = false
              rw [Nat.testBit_or, Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and, Bool.false_or]
              exact ih2 (b + 1) j (by omega)
          exact gen xs (base + 1) (base * 7 + k) (by omega)
        rw [hright, Bool.or_false, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
          show base * 7 + k - base * 7 = k by omega, Nat.testBit_and, h127, decide_eq_true hk, Bool.and_true]
      | succ i' =>
        simp only [List.getElem!_cons_succ]
        have hleft : ((x &&& 127) <<< (base * 7)).testBit ((base + (i' + 1)) * 7 + k) = false := by
          rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, Nat.testBit_and, h127,
            decide_eq_false (by omega), Bool.and_false]
        rw [hleft, Bool.false_or]
        have hih := congrArg (fun n => n.testBit k) (ih (base + 1) i' (by simp at hi; omega))
        rw [Nat.testBit_and, Nat.testBit_and, h127, decide_eq_true hk, Bool.and_true, Bool.and_true,
          Nat.testBit_shiftRight] at hih
        rwa [show (base + 1 + i') * 7 + k = (base + (i' + 1)) * 7 + k by omega] at hih
    · rw [decide_eq_false hk, Bool.and_false, Bool.and_false]

theorem getL_packLabels {ls : List Nat} {i : Nat} (hi : i < ls.length) (hlt : ls[i]! < 128) :
    getL (packLabels ls) i = ls[i]! := by
  unfold getL packLabels
  change (packLabelsAux ls 0 >>> (i * 7)) &&& 127 = ls[i]!
  have h := testBit_packLabelsAux ls 0 i hi
  simp only [Nat.zero_add] at h
  rw [h]
  apply Nat.eq_of_testBit_eq
  intro k
  have h127 : (127 : Nat).testBit k = decide (k < 7) := by
    have : (127 : Nat) = 2 ^ 7 - 1 := by rfl
    rw [this]; exact Nat.testBit_two_pow_sub_one 7 k
  rw [Nat.testBit_and, h127]
  by_cases hk : k < 7
  · rw [decide_eq_true hk, Bool.and_true]
  · rw [decide_eq_false hk, Bool.and_false]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)))).symm

private theorem testBit_initNoInner (L u : Nat) :
    ∀ lo fuel j, (initNoInner L u lo fuel).testBit j = true →
      ∃ v, lo ≤ v ∧ v < lo + fuel ∧ j = u * 20 + v ∧ (u = v ∨ (getL L u &&& getL L v) ≠ 0) := by
  intro lo fuel
  induction fuel generalizing lo with
  | zero => intro j h; simp [initNoInner] at h
  | succ fuel ih =>
    intro j h
    unfold initNoInner at h
    cases heq : Nat.beq u lo with
    | true =>
      rw [heq] at h; dsimp only at h
      have hu : u = lo := Nat.eq_of_beq_eq_true heq
      change (initNoInner L u (lo + 1) fuel ||| (1 <<< (u * 20 + lo))).testBit j = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with hL | hR
      · obtain ⟨v, h1, h2, h3, h4⟩ := ih (lo + 1) j hL
        exact ⟨v, by omega, by omega, h3, h4⟩
      · have hR' := testBit_pow2_shift (u * 20 + lo) j
        change (1 <<< (u * 20 + lo)).testBit j = (u * 20 + lo == j) at hR'
        rw [hR'] at hR
        exact ⟨lo, by omega, by omega, (by simpa using hR : u * 20 + lo = j).symm, Or.inl hu⟩
    | false =>
      rw [heq] at h; dsimp only at h
      cases hz : Nat.beq (Nat.land (getL L u) (getL L lo)) 0 with
      | true =>
        rw [hz] at h; dsimp only at h
        obtain ⟨v, h1, h2, h3, h4⟩ := ih (lo + 1) j h
        exact ⟨v, by omega, by omega, h3, h4⟩
      | false =>
        rw [hz] at h; dsimp only at h
        have hnz : (getL L u &&& getL L lo) ≠ 0 := by
          intro h0; have : Nat.beq (Nat.land (getL L u) (getL L lo)) 0 = true := by rw [Nat.beq_eq]; exact h0
          rw [this] at hz; cases hz
        change (initNoInner L u (lo + 1) fuel ||| (1 <<< (u * 20 + lo))).testBit j = true at h
        rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with hL | hR
        · obtain ⟨v, h1, h2, h3, h4⟩ := ih (lo + 1) j hL
          exact ⟨v, by omega, by omega, h3, h4⟩
        · have hR' := testBit_pow2_shift (u * 20 + lo) j
          change (1 <<< (u * 20 + lo)).testBit j = (u * 20 + lo == j) at hR'
          rw [hR'] at hR
          exact ⟨lo, by omega, by omega, (by simpa using hR : u * 20 + lo = j).symm, Or.inr hnz⟩

private theorem testBit_initNoOuter (L n : Nat) (hn : n ≤ 20) :
    ∀ lo fuel u v, u < 20 → v < 20 → (initNoOuter L n lo fuel).testBit (u * 20 + v) = true →
      u = v ∨ (getL L u &&& getL L v) ≠ 0 := by
  intro lo fuel
  induction fuel generalizing lo with
  | zero => intro _ _ _ _ h; simp [initNoOuter] at h
  | succ fuel ih =>
    intro u v hu hv h
    unfold initNoOuter at h
    change (initNoInner L lo 0 n ||| initNoOuter L n (lo + 1) fuel).testBit (u * 20 + v) = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hL | hR
    · obtain ⟨v', _, hv'n, heq, hcond⟩ := testBit_initNoInner L lo 0 n (u * 20 + v) hL
      have huv : u = lo ∧ v = v' := by omega
      rw [huv.1, huv.2]; exact hcond
    · exact ih (lo + 1) u v hu hv hR

private theorem initNoBase13_eq : initNoOuter (packLabels base13) 13 0 13 = initNoBase13 := by rfl

private theorem testBit_initNoBase13_bounds :
    ∀ u v, u < 20 → v < 20 → initNoBase13.testBit (u * 20 + v) = true →
      u < 13 ∧ v < 13 ∧ (u = v ∨ (getL (packLabels base13) u &&& getL (packLabels base13) v) ≠ 0) := by
  intro u v hu hv hb
  rw [← initNoBase13_eq] at hb
  have hcond := testBit_initNoOuter (packLabels base13) 13 (by decide) 0 13 u v hu hv hb
  have hbounds : ∀ lo fuel, (initNoOuter (packLabels base13) 13 lo fuel).testBit (u * 20 + v) = true →
      lo ≤ u ∧ u < lo + fuel ∧ v < 13 := by
    intro lo fuel; induction fuel generalizing lo with
    | zero => intro h; simp [initNoOuter] at h
    | succ fuel ih =>
      intro h; unfold initNoOuter at h
      change (initNoInner (packLabels base13) lo 0 13 ||| initNoOuter (packLabels base13) 13 (lo + 1) fuel).testBit (u * 20 + v) = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with hL | hR
      · obtain ⟨v', _, hv', heq, _⟩ := testBit_initNoInner (packLabels base13) lo 0 13 (u * 20 + v) hL
        have : u = lo ∧ v = v' := by omega
        omega
      · obtain ⟨h1, h2, h3⟩ := ih (lo + 1) hR
        omega
  obtain ⟨_, hu13, hv13⟩ := hbounds 0 13 hb
  exact ⟨hu13, hv13, hcond⟩

private theorem setEdge_sound {n : Nat} {m : Nat} {u0 v0 : Nat} {b : Bool} {adj : Nat → Nat → Bool}
    (hu0 : u0 < n) (hv0 : v0 < n) (hn : n ≤ 20)
    (hsym : ∀ u v, u < n → v < n → adj u v = adj v u)
    (hm : ∀ u v, u < n → v < n → m.testBit (u * 20 + v) = true → adj u v = b)
    (h0 : adj u0 v0 = b) :
    ∀ u v, u < n → v < n → (setEdge m u0 v0).testBit (u * 20 + v) = true → adj u v = b := by
  intro u v hu hv hb
  unfold setEdge at hb
  change ((m ||| (1 <<< (u0 * 20 + v0))) ||| (1 <<< (v0 * 20 + u0))).testBit (u * 20 + v) = true at hb
  simp only [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with (h1 | h2) | h3
  · exact hm u v hu hv h1
  · have h2' := testBit_pow2_shift (u0 * 20 + v0) (u * 20 + v)
    change (1 <<< (u0 * 20 + v0)).testBit (u * 20 + v) = (u0 * 20 + v0 == u * 20 + v) at h2'
    rw [h2', beq_iff_eq] at h2
    have : u = u0 ∧ v = v0 := by omega
    rw [this.1, this.2]; exact h0
  · have h3' := testBit_pow2_shift (v0 * 20 + u0) (u * 20 + v)
    change (1 <<< (v0 * 20 + u0)).testBit (u * 20 + v) = (v0 * 20 + u0 == u * 20 + v) at h3'
    rw [h3', beq_iff_eq] at h3
    have : u = v0 ∧ v = u0 := by omega
    rw [this.1, this.2, hsym v0 u0 hv0 hu0]; exact h0

private theorem initNoExtraInner_sound {L n : Nat} (hn : n ≤ 20) {adj : Nat → Nat → Bool}
    (hsym : ∀ u v, u < n → v < n → adj u v = adj v u)
    (hirr : ∀ u, u < n → adj u u = false)
    (hdisj : ∀ u v, u < n → v < n → adj u v = true → (getL L u &&& getL L v) = 0) :
    ∀ u lo fuel acc, u < n → lo + fuel ≤ n →
      (∀ a b, a < n → b < n → acc.testBit (a * 20 + b) = true → adj a b = false) →
      ∀ a b, a < n → b < n → (initNoExtraInner L u lo fuel acc).testBit (a * 20 + b) = true → adj a b = false := by
  intro u lo fuel
  induction fuel generalizing lo with
  | zero => intro acc _ _ hacc a b ha hb h; exact hacc a b ha hb h
  | succ fuel ih =>
    intro acc hu hle hacc a b ha hb h
    unfold initNoExtraInner at h; dsimp only at h
    apply ih (lo + 1) _ hu (by omega) _ a b ha hb h
    intro x y hx hy hxy
    cases heq : Nat.beq u lo with
    | true =>
      rw [heq] at hxy; dsimp only at hxy
      have hul : u = lo := Nat.eq_of_beq_eq_true heq
      change (acc ||| (1 <<< (u * 20 + lo))).testBit (x * 20 + y) = true at hxy
      rw [Nat.testBit_or, Bool.or_eq_true] at hxy
      rcases hxy with hL | hR
      · exact hacc x y hx hy hL
      · have hR' := testBit_pow2_shift (u * 20 + lo) (x * 20 + y)
        change (1 <<< (u * 20 + lo)).testBit (x * 20 + y) = (u * 20 + lo == x * 20 + y) at hR'
        rw [hR', beq_iff_eq] at hR
        have : x = u ∧ y = u := by omega
        rw [this.1, this.2]; exact hirr u hu
    | false =>
      rw [heq] at hxy; dsimp only at hxy
      cases hz : Nat.beq (Nat.land (getL L u) (getL L lo)) 0 with
      | true => rw [hz] at hxy; exact hacc x y hx hy hxy
      | false =>
        rw [hz] at hxy; dsimp only at hxy
        have hnz : (getL L u &&& getL L lo) ≠ 0 := by
          intro h0; have : Nat.beq (Nat.land (getL L u) (getL L lo)) 0 = true := by rw [Nat.beq_eq]; exact h0
          rw [this] at hz; cases hz
        have hfalse : adj u lo = false := by
          cases ha' : adj u lo
          · rfl
          · exact absurd (hdisj u lo hu (by omega) ha') hnz
        exact setEdge_sound hu (by omega) hn hsym hacc hfalse x y hx hy hxy

private theorem initNoExtra_sound {L n : Nat} (hn : n ≤ 20) {adj : Nat → Nat → Bool}
    (hsym : ∀ u v, u < n → v < n → adj u v = adj v u)
    (hirr : ∀ u, u < n → adj u u = false)
    (hdisj : ∀ u v, u < n → v < n → adj u v = true → (getL L u &&& getL L v) = 0) :
    ∀ u fuel acc, u + fuel ≤ n →
      (∀ a b, a < n → b < n → acc.testBit (a * 20 + b) = true → adj a b = false) →
      ∀ a b, a < n → b < n → (initNoExtra L u fuel acc).testBit (a * 20 + b) = true → adj a b = false := by
  intro u fuel
  induction fuel generalizing u with
  | zero => intro acc _ hacc a b ha hb h; exact hacc a b ha hb h
  | succ fuel ih =>
    intro acc hle hacc a b ha hb h
    unfold initNoExtra at h
    exact ih (u + 1) _ (by omega) (initNoExtraInner_sound hn hsym hirr hdisj u 0 (u + 1) acc (by omega) (by omega) hacc) a b ha hb h

private theorem base13_lt128 : ∀ i < base13.length, base13[i]! < 128 := by decide

theorem initNoFast_sound {req : List Nat} (hr : req.length ≤ 7) {adj : Nat → Nat → Bool}
    (hsym : ∀ u v, u < 13 + req.length → v < 13 + req.length → adj u v = adj v u)
    (hirr : ∀ u, u < 13 + req.length → adj u u = false)
    (hdisj : ∀ u v, u < 13 + req.length → v < 13 + req.length → adj u v = true →
      (getL (packLabels (base13 ++ req)) u &&& getL (packLabels (base13 ++ req)) v) = 0) :
    ∀ u v, u < 13 + req.length → v < 13 + req.length →
      (initNoFast (packLabels (base13 ++ req)) (13 + req.length)).testBit (u * 20 + v) = true → adj u v = false := by
  unfold initNoFast
  apply initNoExtra_sound (by omega) hsym hirr hdisj 13 (13 + req.length - 13) initNoBase13 (by omega)
  intro u v hu hv hb
  obtain ⟨hu13, hv13, hcond⟩ := testBit_initNoBase13_bounds u v (by omega) (by omega) hb
  rcases hcond with rfl | hne
  · exact hirr u hu
  · cases ha : adj u v
    · rfl
    · exfalso
      have hblen : base13.length = 13 := rfl
      have hlen : (base13 ++ req).length = 13 + req.length := by simp [base13]; omega
      have hgu : getL (packLabels (base13 ++ req)) u = getL (packLabels base13) u := by
        have h1 := getL_packLabels (ls := base13) (i := u) (by omega) (base13_lt128 u (by omega))
        have heq : (base13 ++ req)[u]! = base13[u]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
        have h2 := getL_packLabels (ls := base13 ++ req) (i := u) (by omega) (by rw [heq]; exact base13_lt128 u (by omega))
        rw [h1, h2, heq]
      have hgv : getL (packLabels (base13 ++ req)) v = getL (packLabels base13) v := by
        have h1 := getL_packLabels (ls := base13) (i := v) (by omega) (base13_lt128 v (by omega))
        have heq : (base13 ++ req)[v]! = base13[v]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
        have h2 := getL_packLabels (ls := base13 ++ req) (i := v) (by omega) (by rw [heq]; exact base13_lt128 v (by omega))
        rw [h1, h2, heq]
      have h0 := hdisj u v hu hv ha
      rw [hgu, hgv] at h0
      exact hne h0

private theorem extractBits_length : ∀ k c, (extractBits k c).length = k := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih => intro c; unfold extractBits; simp [ih]

private theorem acc_buildMaskBits : ∀ k c acc v, acc.testBit v = true → (buildMaskBits k c acc).testBit v = true := by
  intro k; induction k with
  | zero => intro _ acc v ha; exact ha
  | succ k ih =>
    intro c acc v ha
    unfold buildMaskBits
    exact ih (Nat.shiftRight c 5) _ v (by change (acc ||| (1 <<< (c &&& 31))).testBit v = true; rw [Nat.testBit_or, ha, Bool.true_or])

private theorem mem_buildMaskBits : ∀ k c acc v, v ∈ extractBits k c → (buildMaskBits k c acc).testBit v = true := by
  intro k; induction k with
  | zero => intro _ _ _ h; cases h
  | succ k ih =>
    intro c acc v hv
    unfold extractBits at hv
    unfold buildMaskBits
    cases hv with
    | head =>
      apply acc_buildMaskBits k (Nat.shiftRight c 5) _ (Nat.land c 31)
      change (acc ||| (1 <<< (Nat.land c 31))).testBit (Nat.land c 31) = true
      rw [Nat.testBit_or]
      have hs := testBit_pow2_shift (Nat.land c 31) (Nat.land c 31)
      change (1 <<< (Nat.land c 31)).testBit (Nat.land c 31) = (Nat.land c 31 == Nat.land c 31) at hs
      rw [hs]; simp
    | tail _ hmem => exact ih (Nat.shiftRight c 5) _ v hmem

private theorem checkIdxsBits_sound (n L no vs s : Nat) :
    ∀ k prev c rem, checkIdxsBits n L no vs s k prev c = some rem →
      (∀ u ∈ extractBits k c, prev < u ∧ u < n ∧ (getL L u &&& s) = getL L u ∧
        ∀ v, vs.testBit v = true → no.testBit (u * 20 + v) = true) ∧
      (extractBits k c).Pairwise (· < ·) := by
  intro k; induction k with
  | zero => intro _ _ _ _; exact ⟨(fun _ h => by cases h), List.Pairwise.nil⟩
  | succ k ih =>
    intro prev c rem h
    unfold checkIdxsBits at h; dsimp only at h
    cases h1 : Nat.blt prev (Nat.land c 31) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h; dsimp only at h
      cases h2 : Nat.blt (Nat.land c 31) n with
      | false => rw [h2] at h; cases h
      | true =>
        rw [h2] at h; dsimp only at h
        cases h3 : Nat.beq (Nat.land (getL L (Nat.land c 31)) s) (getL L (Nat.land c 31)) with
        | false => rw [h3] at h; cases h
        | true =>
          rw [h3] at h; dsimp only at h
          cases h4 : Nat.beq (Nat.land (Nat.shiftRight no (Nat.mul (Nat.land c 31) 20)) vs) vs with
          | false => rw [h4] at h; cases h
          | true =>
            rw [h4] at h; dsimp only at h
            have hp1 : prev < Nat.land c 31 := Nat.le_of_ble_eq_true h1
            have hp2 : Nat.land c 31 < n := Nat.le_of_ble_eq_true h2
            have hp3 : (getL L (Nat.land c 31) &&& s) = getL L (Nat.land c 31) := Nat.eq_of_beq_eq_true h3
            have hp4 : ((no >>> (Nat.land c 31 * 20)) &&& vs) = vs := Nat.eq_of_beq_eq_true h4
            obtain ⟨hrest, hpw⟩ := ih (Nat.land c 31) (Nat.shiftRight c 5) rem h
            refine ⟨?_, List.pairwise_cons.mpr ⟨fun u hu => (hrest u hu).1, hpw⟩⟩
            intro u hu
            unfold extractBits at hu
            cases hu with
            | head =>
              refine ⟨hp1, hp2, hp3, fun v hvv => ?_⟩
              have hb := congrArg (fun m => m.testBit v) hp4
              rw [Nat.testBit_and, Nat.testBit_shiftRight, hvv, Bool.and_true] at hb
              exact hb
            | tail _ hmem =>
              obtain ⟨a1, a2, a3, a4⟩ := hrest u hmem
              exact ⟨Nat.lt_trans hp1 a1, a2, a3, a4⟩

private theorem checkHallBits_sound {L n no s k c rem : Nat}
    (h : checkHallBits L n no s k c = some rem) :
    (extractBits k c).Pairwise (· < ·) ∧ (∀ u ∈ extractBits k c, u < n) ∧
    pop7 s < (extractBits k c).length ∧
    (∀ u ∈ extractBits k c, (getL L u &&& s) = getL L u) ∧
    (∀ u ∈ extractBits k c, ∀ v ∈ extractBits k c, no.testBit (u * 20 + v) = true) := by
  cases k with
  | zero => simp [checkHallBits] at h
  | succ k' =>
    unfold checkHallBits at h; dsimp only at h
    cases hpop_b : Nat.blt (pop7 s) (Nat.add k' 1) with
    | false => rw [hpop_b] at h; cases h
    | true =>
      rw [hpop_b] at h; dsimp only at h
      cases hi0_b : Nat.blt (Nat.land c 31) n with
      | false => rw [hi0_b] at h; cases h
      | true =>
        rw [hi0_b] at h; dsimp only at h
        cases hli_b : Nat.beq (Nat.land (getL L (Nat.land c 31)) s) (getL L (Nat.land c 31)) with
        | false => rw [hli_b] at h; cases h
        | true =>
          rw [hli_b] at h; dsimp only at h
          let vs := buildMaskBits k' (Nat.shiftRight c 5) (Nat.shiftLeft 1 (Nat.land c 31))
          cases hno_b : Nat.beq (Nat.land (Nat.shiftRight no (Nat.mul (Nat.land c 31) 20)) vs) vs with
          | false => rw [hno_b] at h; cases h
          | true =>
            rw [hno_b] at h; dsimp only at h
            have hpop : pop7 s < k' + 1 := Nat.le_of_ble_eq_true hpop_b
            have hi0n : Nat.land c 31 < n := Nat.le_of_ble_eq_true hi0_b
            have hli0 : (getL L (Nat.land c 31) &&& s) = getL L (Nat.land c 31) := Nat.eq_of_beq_eq_true hli_b
            have hno0 : ((no >>> (Nat.land c 31 * 20)) &&& vs) = vs := Nat.eq_of_beq_eq_true hno_b
            obtain ⟨hrest, hpw⟩ := checkIdxsBits_sound n L no vs s k' (Nat.land c 31) (Nat.shiftRight c 5) rem h
            have hvs : ∀ v ∈ extractBits (k' + 1) c, vs.testBit v = true := by
              intro v hv
              unfold extractBits at hv
              cases hv with
              | head =>
                apply acc_buildMaskBits k' (Nat.shiftRight c 5) _ (Nat.land c 31)
                rw [testBit_pow2_shift]; simp
              | tail _ hm => exact mem_buildMaskBits k' (Nat.shiftRight c 5) _ v hm
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · unfold extractBits; exact List.pairwise_cons.mpr ⟨fun u hu => (hrest u hu).1, hpw⟩
            · intro u hu; unfold extractBits at hu; cases hu with | head => exact hi0n | tail _ hm => exact (hrest u hm).2.1
            · rw [extractBits_length]; exact hpop
            · intro u hu; unfold extractBits at hu; cases hu with | head => exact hli0 | tail _ hm => exact (hrest u hm).2.2.1
            · intro u hu v hv
              have hvv := hvs v hv
              unfold extractBits at hu
              cases hu with
              | head =>
                have hb := congrArg (fun m => m.testBit v) hno0
                rw [Nat.testBit_and, Nat.testBit_shiftRight, hvv, Bool.and_true] at hb
                exact hb
              | tail _ hm => exact (hrest u hm).2.2.2 v hvv

private theorem testBit_of_land1_eq1 {m k : Nat} (h : Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1 = true) :
    m.testBit k = true := by
  have h1 : ((m >>> k) &&& 1) = 1 := Nat.eq_of_beq_eq_true h
  rw [Nat.testBit]
  have hc : (1 &&& (m >>> k)) = ((m >>> k) &&& 1) := Nat.and_comm 1 (m >>> k)
  rw [hc, h1]; rfl

theorem evalStream_sound {L n : Nat} (hn : n ≤ 20) {adj : Nat → Nat → Bool}
    (hsym : ∀ u v, u < n → v < n → adj u v = adj v u)
    (htri : ∀ u v w, u < n → v < n → w < n → adj u v = true → adj u w = true → adj v w = false)
    (hhall : ∀ (idxs : List Nat) (s : Nat), idxs.Pairwise (· < ·) → (∀ u ∈ idxs, u < n) → pop7 s < idxs.length →
      (∀ u ∈ idxs, (getL L u &&& s) = getL L u) →
      ∃ u ∈ idxs, ∃ v ∈ idxs, adj u v = true) :
    ∀ fuel yes no code rem,
      (∀ u v, u < n → v < n → yes.testBit (u * 20 + v) = true → adj u v = true) →
      (∀ u v, u < n → v < n → no.testBit (u * 20 + v) = true → adj u v = false) →
      evalStream L n fuel yes no code = some rem → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [evalStream] at h
  | succ fuel ih =>
    intro yes no code rem hyes hno heval
    unfold evalStream at heval; dsimp only at heval
    cases htag : Nat.land code 3 with
    | zero =>
      rw [htag] at heval
      obtain ⟨hpw, hlt, hpop, hsub, hno_all⟩ := checkHallBits_sound heval
      obtain ⟨u, hu, v, hv, hadj⟩ := hhall _ _ hpw hlt hpop hsub
      have hf := hno u v (hlt u hu) (hlt v hv) (hno_all u hu v hv)
      rw [hf] at hadj; cases hadj
    | succ t1 =>
      rw [htag] at heval
      cases t1 with
      | zero =>
        let u := Nat.land (Nat.shiftRight code 2) 31
        let v := Nat.land (Nat.shiftRight code 7) 31
        let w := Nat.land (Nat.shiftRight code 12) 31
        cases hu_b : Nat.blt u n with
        | false => rw [hu_b] at heval; cases heval
        | true =>
          rw [hu_b] at heval; dsimp only at heval
          cases hv_b : Nat.blt v n with
          | false => rw [hv_b] at heval; cases heval
          | true =>
            rw [hv_b] at heval; dsimp only at heval
            cases hw_b : Nat.blt w n with
            | false => rw [hw_b] at heval; cases heval
            | true =>
              rw [hw_b] at heval; dsimp only at heval
              cases hy1 : Nat.beq (Nat.land (Nat.shiftRight yes (Nat.add (Nat.mul u 20) w)) 1) 1 with
              | false => rw [hy1] at heval; cases heval
              | true =>
                rw [hy1] at heval; dsimp only at heval
                cases hy2 : Nat.beq (Nat.land (Nat.shiftRight yes (Nat.add (Nat.mul v 20) w)) 1) 1 with
                | false => rw [hy2] at heval; cases heval
                | true =>
                  rw [hy2] at heval; dsimp only at heval
                  have hu : u < n := Nat.le_of_ble_eq_true hu_b
                  have hv : v < n := Nat.le_of_ble_eq_true hv_b
                  have hw : w < n := Nat.le_of_ble_eq_true hw_b
                  have huv : adj u v = false :=
                    htri w u v hw hu hv
                      (by rw [hsym w u hw hu]; exact hyes u w hu hw (testBit_of_land1_eq1 hy1))
                      (by rw [hsym w v hw hv]; exact hyes v w hv hw (testBit_of_land1_eq1 hy2))
                  exact ih yes (setEdge no u v) (Nat.shiftRight code 17) rem hyes (setEdge_sound hu hv hn hsym hno huv) heval
      | succ t2 =>
        cases t2 with
        | zero =>
          let u := Nat.land (Nat.shiftRight code 2) 31
          let v := Nat.land (Nat.shiftRight code 7) 31
          cases huv_b : Nat.blt u v with
          | false => rw [huv_b] at heval; cases heval
          | true =>
            rw [huv_b] at heval; dsimp only at heval
            cases hv_b : Nat.blt v n with
            | false => rw [hv_b] at heval; cases heval
            | true =>
              rw [hv_b] at heval; dsimp only at heval
              have huv_lt : u < v := Nat.le_of_ble_eq_true huv_b
              have hv : v < n := Nat.le_of_ble_eq_true hv_b
              have hu : u < n := Nat.lt_trans huv_lt hv
              cases hch : checkHallBits L n (setEdge no u v) (Nat.land (Nat.shiftRight code 12) 127) (Nat.land (Nat.shiftRight code 19) 7) (Nat.shiftRight code 22) with
              | none => rw [hch] at heval; cases heval
              | some rem1 =>
                rw [hch] at heval; dsimp only at heval
                have hadj : adj u v = true := by
                  cases ha : adj u v
                  · exfalso
                    obtain ⟨hpw, hlt, hpop, hsub, hno_all⟩ := checkHallBits_sound hch
                    have hno' := setEdge_sound hu hv hn hsym hno ha
                    obtain ⟨a, ha_m, b, hb_m, hab⟩ := hhall _ _ hpw hlt hpop hsub
                    have hf := hno' a b (hlt a ha_m) (hlt b hb_m) (hno_all a ha_m b hb_m)
                    rw [hf] at hab; cases hab
                  · rfl
                exact ih (setEdge yes u v) no rem1 rem (setEdge_sound hu hv hn hsym hyes hadj) hno heval
        | succ _ =>
          let u := Nat.land (Nat.shiftRight code 2) 31
          let v := Nat.land (Nat.shiftRight code 7) 31
          cases huv_b : Nat.blt u v with
          | false => rw [huv_b] at heval; cases heval
          | true =>
            rw [huv_b] at heval; dsimp only at heval
            cases hv_b : Nat.blt v n with
            | false => rw [hv_b] at heval; cases heval
            | true =>
              rw [hv_b] at heval; dsimp only at heval
              have huv_lt : u < v := Nat.le_of_ble_eq_true huv_b
              have hv : v < n := Nat.le_of_ble_eq_true hv_b
              have hu : u < n := Nat.lt_trans huv_lt hv
              cases h1 : evalStream L n fuel (setEdge yes u v) no (Nat.shiftRight code 12) with
              | none => rw [h1] at heval; cases heval
              | some rem1 =>
                rw [h1] at heval; dsimp only at heval
                cases ha : adj u v
                · exact ih yes (setEdge no u v) rem1 rem hyes (setEdge_sound hu hv hn hsym hno ha) heval
                · exact ih (setEdge yes u v) no (Nat.shiftRight code 12) rem1 (setEdge_sound hu hv hn hsym hyes ha) hno h1

theorem checkCert_sound {req : List Nat} {code : Nat} (hr : req.length ≤ 7)
    (hc : checkCert req code = true)
    {adj : Nat → Nat → Bool}
    (hsym : ∀ u v, u < 13 + req.length → v < 13 + req.length → adj u v = adj v u)
    (hirr : ∀ u, u < 13 + req.length → adj u u = false)
    (hdisj : ∀ u v, u < 13 + req.length → v < 13 + req.length → adj u v = true →
      (getL (packLabels (base13 ++ req)) u &&& getL (packLabels (base13 ++ req)) v) = 0)
    (htri : ∀ u v w, u < 13 + req.length → v < 13 + req.length → w < 13 + req.length →
      adj u v = true → adj u w = true → adj v w = false)
    (hhall : ∀ (idxs : List Nat) (s : Nat), idxs.Pairwise (· < ·) → (∀ u ∈ idxs, u < 13 + req.length) → pop7 s < idxs.length →
      (∀ u ∈ idxs, (getL (packLabels (base13 ++ req)) u &&& s) = getL (packLabels (base13 ++ req)) u) →
      ∃ u ∈ idxs, ∃ v ∈ idxs, adj u v = true) :
    False := by
  unfold checkCert at hc; dsimp only at hc
  have hlen : (base13 ++ req).length = 13 + req.length := by simp [base13]; omega
  rw [hlen] at hc
  cases he : evalStream (packLabels (base13 ++ req)) (13 + req.length) 88 0 (initNoFast (packLabels (base13 ++ req)) (13 + req.length)) code with
  | none => rw [he] at hc; cases hc
  | some rem =>
    exact evalStream_sound (by omega) hsym htri hhall 88 0
      (initNoFast (packLabels (base13 ++ req)) (13 + req.length)) code rem
      (fun _ _ _ _ hb => by simp at hb) (initNoFast_sound hr hsym hirr hdisj) he

private theorem checkNodupAux_sound : ∀ xs : List Nat, checkNodupAux xs = true → xs.Nodup := by
  intro xs
  induction xs with
  | nil => intro _; exact List.Pairwise.nil
  | cons x rest ih =>
    intro h
    unfold checkNodupAux at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 x hm (Nat.beq_refl x), ih h.2⟩

private theorem checkMeta_sound {req : List Nat} (h : checkMeta req = true) :
    req.length ≤ 7 ∧ (∀ m ∈ req, m < 128) ∧ (base13 ++ req).Nodup := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1.1, fun m hm => Nat.le_of_ble_eq_true (h.1.2 m hm), checkNodupAux_sound _ h.2⟩

private theorem lookupTree_sound (arr : TreeArr) (h : checkArr arr = true) :
    ∀ k, checkMeta (lookupTree arr k).1 = true ∧ checkCert (lookupTree arr k).1 (lookupTree arr k).2 = true := by
  induction arr with
  | leaf req code =>
    intro _; unfold checkArr at h; simp only [Bool.and_eq_true] at h; exact h
  | node l r ihl ihr =>
    intro k; unfold checkArr at h; simp only [Bool.and_eq_true] at h
    unfold lookupTree
    cases Nat.beq (Nat.mod k 2) 0
    · exact ihr h.2 (Nat.div k 2)
    · exact ihl h.1 (Nat.div k 2)

private def tr_0 : List Nat × Nat := ([37,52], 0xe6a902ad4)
private def tr_1 : List Nat × Nat := ([28,84,88], 0xf73544b70)
private def tr_2 : List Nat × Nat := ([35,74], 0x1cd624e1dac)
private def tr_3 : List Nat × Nat := ([28,76,84], 0xf73542b70)
private def tr_4 : List Nat × Nat := ([13,76,84], 0x1ee6a902d74)
private def tr_5 : List Nat × Nat := ([42,74], 0xe6b121ba8)
private def tr_6 : List Nat × Nat := ([28,37,44], 0x1ee6a902cf4)
private def tr_7 : List Nat × Nat := ([35,69], 0x1cd5a0e0d9c)
private def tr_8 : List Nat × Nat := ([37,69], 0xe6ad00b94)
private def tr_9 : List Nat × Nat := ([28,52,56], 0xf73544af0)
private def tr_10 : List Nat × Nat := ([35,42], 0xe6a4e1aac)
private def tr_11 : List Nat × Nat := ([25,76,81,84], 0x20f73548d74)
private def tr_12 : List Nat × Nat := ([35,37], 0xe6a0e0a9c)
private def tr_13 : List Nat × Nat := ([28,44,52], 0xf73542af0)
private def tr_14 : List Nat × Nat := ([41,50,74,81], 0x41ee6b167fec)
private def tr_15 : List Nat × Nat := ([42,56,82,88], 0x20f73589de8)
private def tr_16 : List Nat × Nat := ([50,56,74,88], 0x20f73589de8)
private def tr_17 : List Nat × Nat := ([50,56,82,88], 0x20f73589de8)
private def tr_18 : List Nat × Nat := ([13,44,52], 0x1ee6a902cf4)
private def tr_19 : List Nat × Nat := ([49,50,82], 0x1ee6b167dcc)
private def tr_20 : List Nat × Nat := ([52,56,84,88], 0x20f73544df0)
private def tr_21 : List Nat × Nat := ([14,42,44], 0xf73523ab8)
private def tr_22 : List Nat × Nat := ([49,50,81], 0x1ee6b167dcc)
private def tr_23 : List Nat × Nat := ([44,56,76,84,88], 0x2307b9aadf0)
private def tr_24 : List Nat × Nat := ([22,82,84], 0xf73544b58)
private def tr_25 : List Nat × Nat := ([25,81,84,88], 0x20f73544d74)
private def tr_26 : List Nat × Nat := ([26,82,84,88], 0x20f73544d78)
private def tr_27 : List Nat × Nat := ([26,42,56], 0xf73523ae8)
private def tr_28 : List Nat × Nat := ([26,74,88], 0xf73523b68)
private def tr_29 : List Nat × Nat := ([35,49,82], 0x1ee6b167dcc)
private def tr_30 : List Nat × Nat := ([35,50,81], 0x1ee6b167dcc)
private def tr_31 : List Nat × Nat := ([35,81,82], 0x1ee6b167dcc)
private def tr_32 : List Nat × Nat := ([28,74,76,88], 0x20f73523d78)
private def tr_33 : List Nat × Nat := ([50,81,82], 0x1ee6b167dcc)
private def tr_34 : List Nat × Nat := ([49,81,82], 0x1ee6b167dcc)
private def tr_35 : List Nat × Nat := ([41,73], 0x62ce60dc614e6586286623161982b8c3049261cc59cc1b8c29ccb0c50cc462c030530362ce50dc672cd28c1148128d09409438d615cd58c174ac704605230b1430c708183082)
private def tr_36 : List Nat × Nat := ([38,41,76], 0x1e618a4c0a61a5309598a0984c5986286620662af30c52618700c24060a606518969441898a28650ae28c11494734a20c4c00a24050a506118148c2c50c30041502030a204708183082)
private def tr_37 : List Nat × Nat := ([41,42,49,88], 0x107b9ac59ffb0b03b07b9ac597fb8167358b3976b396)
private def tr_38 : List Nat × Nat := ([38,70], 0x18b39817185399598a0984c59c61064600612030530362ce505c672cd28831300289014294189805cd6083733050041502030a204708183082)
private def tr_39 : List Nat × Nat := ([22,37,49], 0x35420c2c01415ee52015aa810041502030a204708183082)
private def tr_40 : List Nat × Nat := ([38,49,52], 0x7b905056a05e05ed50835b3c315415a5106262867a8a28d1458882a4289714808c4a49a5106260051202852837b948256a82422015104ca1050041502030a204708183082)
private def tr_41 : List Nat × Nat := ([19,41,44,76,82], 0x20e20c0e10e25a7202133921a02c1ee5a07b6a0708805441328414158d8b58b3877358648c2c50c30041502030a204708183082)
private def tr_42 : List Nat × Nat := ([38,41,44], 0x3dc8282ad0682af72060ab5039ed494357024957b5220d5c914078578369441898a28650ae28c11494734a20c4c00a24050a506118148c2c50c30041502030a204708183082)
private def tr_43 : List Nat × Nat := ([22,44,56,76,88], 0xd50830b035058c1ee50f7c50e48c2c50c30041502030a204708183082)
private def tr_44 : List Nat × Nat := ([25,38,76,82], 0x8188194819888cc15e618a4c30e2984b8a20c4c514f30c5260430d2184c0c40ca46245305287598a0984c5a062065206622f30c52618700c24060a606e28831300289014294190624640ad20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_45 : List Nat × Nat := ([26,38,44,49], 0x1ee494557044952244b5240c34924520571441898a188513029011894938a20c4c00a24050a50622015104ca1050041502030a204708183082)
private def tr_46 : List Nat × Nat := ([25,76,81,88], 0xe30c5260430d2184bcc404a26250728c2b701a8cb8c3149861c03093038394315b8a1c418969060864838101307b480b660084402a2099420a08c0a46162861902030a204708183082)
private def tr_47 : List Nat × Nat := ([41,42,44], 0x3dc5106ae00f0af6a060ab5e08281a8388303a030ce25e518a2c18a0384b9a9382ab7022a4080a24050ad28c11494139251c5492c728d7358b3976b396735271d5671c118148c2c50c30041502030a204708183082)
private def tr_48 : List Nat × Nat := ([22,35,41,56,76,88], 0x4a307ad43ff40bd4856a42a1ad50830b2833dc9386ab7860ac6b98b386e358648c2c50c30041502030a204708183082)
private def tr_49 : List Nat × Nat := ([19,41,44,50,76], 0x20e20c0e10e25a7202133921a02c5ee5a07b6a0708805441328414158d8358b3877358648c2c50c30041502030a204708183082)
private def tr_50 : List Nat × Nat := ([19,41,52,84], 0x1051892a02311828c2950c28aa32b31413098b3167316e314732a315828c29514698b398b718a399518ac14624a8a34231130b51cab5483829751e2a80941bd451468a2d051852a055192984acc504c262cf51491a28b08a444502516f51491a022917a8a28d0a28ca2ac31433118b414614a8a3403090182981b8a3045204a34250250ea2099420a08c0a46162861902030a204708183082)
private def tr_51 : List Nat × Nat := ([81,82,84], 0xf71841b585182bdca106d650603c2bda8302d57820384b9a7202d37027a8c2951468883263912184b4c404a2624e3103290820541c4181d018e6224389734e405a672427017b8c20dace1407857b54805aaf0465017a8c2951468061203053037358b39b7339a7b54825aa82422015104ca1050041502030a204708183082)
private def tr_52 : List Nat × Nat := ([22,41,52,74,81], 0xf51491a065153148b0c50cc462ca3058a90605aaa34441989880944c49c939415583395714608a4a38c92a6281618a1988c59271820b38e3240c1260c9493403053037a8a48d01148bd4514685141515287520808550482a02d50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_53 : List Nat × Nat := ([25,44,50,76,82], 0x1c518a2c0851a4289794818c8a4a262065206623030c52618714c25c518a2c28a298284a34a1d6628261316898819481988c0c3149861c03090182981bca40c640ca45c518a2c28e014480a14a0c83123205690608648384402a2099420a08c0a46162861902030a204708183082)
private def tr_54 : List Nat × Nat := ([25,38,44,49], 0x794628b0214690a26052023129271441898014480a14a0c8312d20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_55 : List Nat × Nat := ([13,38,41], 0x720e50d4e08e55c51062628a1a0a8ca15e51822928e71441898014480a14a0d071060738a1a02b503041a81c118148c2c50c30041502030a204708183082)
private def tr_56 : List Nat × Nat := ([14,38,41], 0x7a4e5055609255c51062628a19ca8ca15e51822928e71441898014480a14a0d271820b38e1240b5220c1c914118148c2c50c30041502030a204708183082)
private def tr_57 : List Nat × Nat := ([22,38,49], 0x7a905056a05455c510626286220a90a25e52023129271441898014480a14a0d48202154120a80b5420c2ca0c22015104ca1050041502030a204708183082)
private def tr_58 : List Nat × Nat := ([28,38,41,52], 0x20a2923406a2ad50c50e28708a44a312e2883131450ca15e51822928e71441898014480a14a0d441328414118148c2c50c30041502030a204708183082)
private def tr_59 : List Nat × Nat := ([28,38,49,50,76,88], 0x41e7282b30872af29011894938a20c4c00a24050a507079c80acce485003072841ada0286a0b28b543b714384402a2099420a48c2c50c30041502030a204708183082)
private def tr_60 : List Nat × Nat := ([25,76,81,82], 0x38c3149810c348612f31012898940c40ca40cc45c618a4c30e018480c14c0c83123205690608648384402a2099420a08c0a46162861902030a204708183082)
private def tr_61 : List Nat × Nat := ([25,73,82,88], 0xf310329033111982b8c3049261d07a4c1b68224cbcc40ca4624030530383d240db4924320569060864838100b073460b660084402a2099420a08c0a46162861902030a204708183082)
private def tr_62 : List Nat × Nat := ([25,73,74,84], 0x6a9283831f08942d49c80a6d2494820215412329299474ca03051852a28d192040612e30c1249810ce45a41821920e7a4c3929268e61af7316736d6734f724e3b2ce384402a2099420a08c0a46162861902030a204708183082)
private def tr_63 : List Nat × Nat := ([25,73,82,84], 0x3cc40ca40cc44660ae30c12498741cd40c1ae8180d0c00c1ea206d68061a82b5481829d50e2206a904042a8246501828c295146806126063205690608648384402a2099420a08c0a46162861902030a204708183082)
private def tr_64 : List Nat × Nat := ([25,74,76,81], 0x3cc3149810c348613031012898941cd3901ad827111380bdc918ace70a2244b5272029b49219c8a4e3041671c6481724c1929268060a6064189690608648384402a2099420a08c0a46162861902030a204708183082)
private def tr_65 : List Nat × Nat := ([25,41,50,52], 0x3ca40c640ca44650ae28c11494741cd40c19e8180d0c00c1ea206b68061a82b5481829d50e2206a904042a8245501828a28d145805125063205690608648384402a2099420a08c0a46162861902030a204708183082)
private def tr_66 : List Nat × Nat := ([25,42,44,49], 0x3ca3145810a348513029011894941cd39019d827111380bdc918aae70a2244b5272029b49219c8a4e3041671c5481724a18a9258050a5064189690608648384402a2099420a08c0a46162861902030a204708183082)
private def tr_67 : List Nat × Nat := ([14,41,42,52,81,84], 0x7b4a20d5c01a55a941c147b4115286505a0a2dd5058122b28a900b56408aa020285714608a4a0a0a28a345164944bd251c5492c07897b9270556f0495891240b5220c1c914f731693ed6b4c728d7b98b3976b3967b9271d5671c118148c2c50c30041502030a204708183082)
private def tr_68 : List Nat × Nat := ([22,41,42,56,76,81,84], 0x44c3149810c348313029071c10718a4586286623165182cd4614a8a34430991880944c4986286620062a03053030142b8a30452504d50830b2831ca35ee62ce5dace59ee49c7559c708805441328414118148c2c50c30041502030a204708183082)
private def tr_69 : List Nat × Nat := ([25,38,41,52,84], 0x8a8c29502a8c94c256628261316618a1988518ac54614a8a3403090182981b8a20c4c515051491a28b0ca44650af28c11494738a20c4c00a24050a506d20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_70 : List Nat × Nat := ([25,38,44,50], 0x102903190229171441898a29ee494757024957b923155c914470d839440d6ce24f724a3ab8124abdc918aae48a2386c1ca292b67120a8aa8388a45e518a2c28a094694390624640ad20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_71 : List Nat × Nat := ([13,38,42,56,81,84,88], 0xe62d072ece0d0560520e3828e11ca88a45c51062628a7b9a828b2f08f42478983d241d74f245491220a90a260520e382927a4a38a92582d2a128d28741c4181ce286c42820d1a02b503041a81d28a904b5504a707b123de9839441328414f735270e5ed0c118148c2c50c30041502030a204708183082)
private def tr_72 : List Nat × Nat := ([25,41,44,52,84], 0x1151892a023118a8c2950c28aa32b31413098b30c50cc428c562a30a5451a018480c14c0e0a2923451619488ca15c51822928e6a903053a1103548202154122a86bca3145851c5501828a28d145805125064189690608648384402a2099420a08c0a46162861902030a204708183082)
private def tr_73 : List Nat × Nat := ([35,41,52,76,84,88], 0x1ea2923404522f51451a1451945566282613167a8a48d01148bd4514685146515618a1988c58060a6063285714608a4a39cb30c17481719098684c058628662306518abd451468a2c02890142941ca3051adc51a5104ca10539a9386ab7060ac6b58b386e358608c0a46162861902030a204708183082)
private def tr_74 : List Nat × Nat := ([14,38,49,56,76,81,88], 0xb3141308431591880944c49ea41415a87515720e5054e72cf72907066ea3c44155208085504a0e6a841cf80404820167283d60de6008530338a8c2b726280a3205055033380b986106e671a018480c14c0de52023129271441898014480a14a0c4402a2099420a0304c9ec59c1b9b010041502030a204708183082)
private def tr_75 : List Nat × Nat := ([22,41,42,52,76,81], 0x62ce60dc60ce64660b130c52618710c264620251312618a1988018a80c14c0d4b0b282d4806eab541801834a20d6d00c06956a907052ed0471896a907152e714551d828a28d145805120285714608a4a082a02d50830b2831ca35ee62ce5dace59ee49c7559c708805441328414118148c2c50c30041502030a204708183082)
private def tr_76 : List Nat × Nat := ([25,38,50,52,73,76,88], 0x4a28302cd0683328a060b3503832032731220edd20c46097b0c40de4c2464899bd893077a49a13ccce4a30adc30a1a8c8cc44660b130c1249874e4a30adc06a33230c52618700c24c0e7250c56e28710624640ad20c10c90702624130b38b460b6660a0f72855b3c508805441328414118148c2c50c30041502030a204708183082)
private def tr_77 : List Nat × Nat := ([26,41,52,74,81,84], 0x1ea292340ca2a6291598a0984c5a0930e4a08932d49030d24918814261ac31433118328c55ea28a345160144941c94614a8a34430989880944c49ea2923404522f51451a145194558628662316928c295146806120305303714608a4094684a04a1c4402a2099420a08c0a46162861902030a204708183082)
private def tr_78 : List Nat × Nat := ([22,41,44,56,74,81,84], 0x107b5492e7c0da560f6a923cf9a3a0f51475e14719454c92ac31433118b19496293064a49a5182cd4614a8a34430991880944c49c939415583395714608a4a38c92a6281618a1988c59271820b38e3240c5260c949340305303714608a4094684a04a1c2a1ad50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_79 : List Nat × Nat := ([25,44,52,76,82,88], 0x40c3149810c34861313103291894a0a30edc0aa1ae28c51614715465ea28a345163144c0c31498614130d307598a0984c5a262065206623030c52618700c24060a606d52060a742206a904042a824550d714628b0a38aa02f51451a28b00a24a0c83123205690608648384402a2099420a08c0a46162861902030a204708183082)
private def tr_80 : List Nat × Nat := ([14,41,50,52,76,81,88], 0x9c5aa48f5e0aa4a550d828a28d14592512e49ca0aad258672ae28c1149474a0b4181ba818190c00c1ea206b68063282988158628662306518ac948302d551a220cc8c404a2624c314331003150182981a904042a8245501828a28d14580512028528349c6082ce384902d48830724508805441328414118148c2c50c30041502030a204708183082)
private def tr_81 : List Nat × Nat := ([25,38,44,56,74,81,84], 0x83dca4973e0ca2a6495598a0984c58ca4b351852a28d45261c94934430d2184c8c404a2624d52507063e11285a939014da490d475aa40c14ea870ce45271820b38e3292994066a30a5451a3240c5260c9493403090182981b8a20c4c00a24050a506440d6906086483a7252096aa0908805441328414118148c2c50c30041502030a204708183082)
private def tr_82 : List Nat × Nat := ([35,44,52,73,84], 0x454614a815465ea29234516298488a45c518a2c28a7a8a48d01148bd45146851465158a8c29514686612316628d618a1988c58660b030c1249873d45246808a45ea28a3428a328ab0c50cc462d151852a28d00c24060a607059460ba40c0a84a34250250ea2099420a835893876b8060ac6b58b386e358608c0a46162861902030a204708183082)
private def tr_83 : List Nat × Nat := ([25,41,42,52,76,82,84], 0x24c59c81dcc1ac2bdcc5947b5ac7298367283144dd98a84c2317b1220edcc1495912244b5272029b4920442ce2d5201aec41066067251036b4c30d415aa40c14ea871103548202154122a80c1451468a2c07897b9270556f0454810144b8a3045250433911902b483043241cf49471524b3dcc5a4fb5ad31ca35ee62ce5dace59ee49c7559c708805441328414118148c2c50c30041502030a204708183082)
private def tr_84 : List Nat × Nat := ([22,37,44,56,74,81], 0x3167306e30a732c31433118b28c164a41816aa8d11066462025131283d451d781d455aa41c54ba8f14e25e518a2c28a20c4c0a41c7041c8291720a0895058c502c31433118b1ca35271820b38e3240c5260c94934030530362ce50dc672d07a8a3af00a8a84a34a1d482021541252c2c9cb5201baad5054342a02d50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_85 : List Nat × Nat := ([28,38,41,56,74,81,84], 0x1e93941558339549c6082ce384903073549167c9146495598a0984c58ca4b149872524d28c366a30a5451a2184c8c404a2624f49ca0aac324ab0c50cc462c339549c6082ce38c903149832524d00c14c0c1013283d6506f3004d50c50e2870a454a312e2883131450ca15e51822928e71441898014480a14a0e7252056ac8508805441328414118148c2c50c30041502030a204708183082)
private def tr_86 : List Nat × Nat := ([28,41,42,52,76,81,82], 0x4a2d4187ae816999c5aa4875e6860442c5cb4181b6c410503507106074061a82b5441c38a1c290d19c4888362618a4c18a220c90c2646202513120b8c84c05862866230652080855048aa4a5501828a28d145805120285714608a4a09e928e2a496398a9cc367262ce6dcce68e51af731672ed672cf724e3aace3a516a902d764284402a2099420a7b9270d56e0c118148c2c50c30041502030a204708183082)
private def tr_87 : List Nat × Nat := ([28,38,49,56,73,74,84], 0x25062481de81248c1cd52459f245164465162cc5dae458101208058c1eb28379802398ab167282e33960c4a94815c5106262862144bca40462524e288313002890142941898444c02e61841b998280e32f72907066ee046525328e994066a30a5451a018480c162618249302924c3929268e61b28b16736d673528a4e3b2ce384402a2099420a945270d9710c118148c2c50c30041502030a204708183082)
private def tr_88 : List Nat × Nat := ([22,42,44,49,76,81,88], 0x22f5a0a2db4244a91054851302901189493167306e314732a3059290605aaa34441991880944c4986286620062a03053036a907152ea3c3389794628b0628e51ac59ca1b8ce59271820b38e2a40b9250c5492c02890142941ce2d5249af4492904042a824b5255a48b98b49c3b5ad329616505a900dd56a88b13282c80bc56482a02d50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_89 : List Nat × Nat := ([25,35,38,76,84,88], 0x1ee4145538141579441898a18ce12628981862930c29461ad52060a7543a5182876e0650d946061db861c188d8bd8a1077688603148141540dcc59cd71b8d14e6566282613166a903053a194360618a4c30e328080c24c0de51062600512028528320c4b483043241d28c146b71469cc59cb719cb08805441328414140d7b9070d4e80c118148c2c50c301825cc59c171b010041502030a204708183082)
private def tr_90 : List Nat × Nat := ([26,41,42,52,76,81,84], 0x93167203730c722c59cc0b8ce684c2226018bd891076e60a0442c5cb4181b6c41256448912d49030d24905c64c40ac31433118328c566a30a5451a220c90c264620251312618a1988018a80c14c0e0a28a3451603c4bdc9382ab7822a4080a24050ae28c1149413d251c5492cf731693ed6b4c728d7b98b3976b3969c94825aa824f724e3aace384402a2099420a7b9270d56e0c118148c2c50c30041502030a204708183082)
private def tr_91 : List Nat × Nat := ([28,38,44,49,73,82,88], 0x1389060b642c48c5eb4141b6c4b06606726a881d7a6182f02f735420e7cf0c568583da828f3d6960a0a85035071060740619c4a4e3041671d0520a0ad44a8abdc928aae496220aa904042a82495017b9aa48b3e5260244a418d415aa20e1c50e140688835e518a2c18a290284a35c5106262862144c0a40462524e288313002890142941c1ed52059ec0508805441328414118148c2c50c30041502030a204708183082)
private def tr_92 : List Nat × Nat := ([13,41,42,52,82,84,88], 0x494624a808c464a30a5430a2a8cb0c50cc462d39354406ba19a45cd5a0c0db5a68320328a881b5a418ca0b251852a28d110648612620599883960c482e32130d307618a1988018a80c14c0d041aa41010aa0915404050ae28c11494141451468a2c728941c4181ce28680ad40c106a071ca35ee62ce5dace59ee49c7559c70880544132841419819c5ec4877a9867b9270d56e0c118148c2c50c30041502030a204708183082)
private def tr_93 : List Nat × Nat := ([26,37,44,56,70,81,88], 0x3167302e30a732c59ca0b8ce5a2f624c2db80bccc5ec4883b73c30182580d66282613168bd893176e02f3317b1250edcf0c731562ce605c6734049549c6082d208a71af28c516147306244c03161441b9982a2e62ce5d9ce58112a02890142941912648912d49030d2491881626106463062184c8c404a26251308323003090182981ce0d6247bd30708805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_94 : List Nat × Nat := ([22,41,44,56,76,81,82], 0x9290605aa1d466726a8e4d5d4788832639191880944c4a70624c1de8040c820160e20c15cc0109c45ee414556b8501265271820b48211c6a0e20c0e71434151a02c5ee5a07b6a07056358b394371ac30ca24441b130c5260c518e54a61ac31433118b0ca15c51822928e618a1988018a80a14a0c06120305303520808550482a02d50830b2834e4c59cdb99cd08805441328414118148c2c50c30041502030a204708183082)
private def tr_95 : List Nat × Nat := ([25,38,49,74,76,84], 0x3167302e30a732c59ca0b8ce584c0317312516dcc1444896a4e40536924339149c6082ce398b3981718539962ce505c672c26018b98928b6e60a0244a4199256093064a49a2982acc504c262cd52060a742206a904042a824650d89862930c38ca03251852a28d00c24c0c312ae28831314310a25e52023129271441898014480a14a0c8312d20c10c907088054413284151839890edd10c118148c2c50c30041502030a204708183082)
private def tr_96 : List Nat × Nat := ([26,38,49,73,76,84], 0x62ce605c614e6566282613168b9893176e0312b1731260edd10c0499831693836b48222d2bd8b3901b9ac909845cc30837330501c65ee520e0cddc08aa3aa3157a905056aa2c441552080855048ca03251852a28d00c24060a606539162ce505c672d17312516dc062562e62441dba2180c12c0644952244b5240c34924520571441898a188512f29011894938a20c4c00a24050a50622015104ca1050041502030a204708183082)
private def tr_97 : List Nat × Nat := ([13,38,49,56,76,82,88], 0x48c40ca414c44a60ab31413098b4e49306da08933392481b69248b30b383d651ef332c158d62ce60dc6b0c678d93d8b39b7379a19ccc4c3149861c718949c6082ce3a707aca0de40cca866067249836d4c31a0067283126dea0680932907231032918900c24060a60652050946b8a20c4c50c4289794808c4a49c51062600512028528341c4181ce28680ad40c106a0708805441328414118148c2c50c30041502030a204708183082)
private def tr_98 : List Nat × Nat := ([14,41,49,52,74,84,88], 0x9c9441db816436507ad05dd6458aa1b051451a28b11054a41a4289794808c4a49c51822928e618a1988518ac94614a8a3493098a4c1929269cb30c1748a58d9c5aa48f5e50e2c54c5cc598bb5c4b28c564a30a5451a4984c5261c9493417190986983b0c50cc400c54060a607051451a28b00a24050a506d4883072452d496507ad48dd56aa2e62d27dad69a0f52095aa09088054413284151731270ed6e0c118148c2c50c30041502030a204708183082)
private def tr_99 : List Nat × Nat := ([14,41,52,56,74,81,84], 0xf51491a065153148acc504c262d28396606f206064300307b5490e7d00c67a58a4c3929268cf0a1719328284c358628662306518abd451468a2c02892839c9eb41b7579a9a8c29514688832430991880944c49ea2923404522f51451a1451945586286623169a8c295146806120305303714608a4094684a04a1d6a4b393d6a46eab551731693ed6b4d392904b550484402a2099420a8b9893876b70608c0a46162861902030a204708183082)
private def tr_100 : List Nat × Nat := ([22,35,44,56,73,84,88], 0x928c49501188c94614a8614551983d451d78a2c628d598a0984c5a0f51475e06515928c29514686612f28c5160c518a358628662316014480a14a0c660b130c124987452730ecb0a61ac31433118b01265271820b48229c68ca160f51475e14728e64ea2ad520e0a5d478cd03269841b59a6a4a30a5451a018480c14c0c720b3941ea1ef921c150d0a80b5420c2ca0ce62ce5b8ce59441328414118148c2c50c30041502030a204708183082)
private def tr_101 : List Nat × Nat := ([25,38,42,49,76,84,88], 0x6a4e405360ce45271820b38e720e5154e10e54871307b4e40676724279113c0bdc9106ae78a0244a41cd056706aca0de6658cd2b369880b65a68a622b31413098b35481829d0881aa41010aa09194362618a4c30e328080c24c0ca922f49471524b10a348513029011894938a20c4c00a24050a50641896906086483a728b548d7668a728a8d6e28d0a606728a856e4c508805441328414118148c2c50c30041502030a204708183082)
private def tr_102 : List Nat × Nat := ([28,38,44,49,74,81,88], 0x2cc504c210c5646202513128bdcc28b6e0912a48899c5241db512464919b54625b8624051983948383375023380b986106e671a034cc1ed40c19eb410503507106074061a8e8ce25271820b38e3240c5260c9493403090182981b5441c38a1c280d1106bca31458314128d71441898a188513029011894938a20c4c00a24050a50707b548167b01422015104ca10505e062f73121db9e18230291858a1860304ca0c59c1b9b010041502030a204708183082)
private def tr_103 : List Nat × Nat := ([22,41,49,52,74,76,88], 0x4cc41cb014c44a61ab31413098b14835e520231292714608a4a3a728b546d781b4cce4a30edc30e2c54c589286ea8962a8c9925586286623168a4c192926a7251876e015190986983c1451468a2c0289283998839602988bca40462524220d91862930628a61ae28c11494718a058628662316018480c14c0e0a2923404523051451a14505454a1c2a1ad50830b2834e516a47af34708805441328414118148c2c50c30041502030a204708183082)
private def tr_104 : List Nat × Nat := ([19,38,44,56,76,81,88], 0x1130c5260518971441898a28a61a3285814838e0a38c522b31413098b10c264620251312618a1988198ac4c3149861c5189814838e0a384522e2883131453167316e30873243159c54625b862458918bdcc28b6e89621ca90a260520e382920946943814640612030530371441898014480a14a0daa41c14ba810d474e41a938c1059c734e4042672424818bdcc48b6e48a9c60f50f7c50e1100a882650828230291858a1860304c9ac59c1b9b010041502030a204708183082)
private def tr_105 : List Nat × Nat := ([26,37,38,56,76,81,88], 0x1130c5260430d20c4c0a41c7041c6291598a0984c588613231012898945ec498bb7018958bd893076e886024ca4e30416904731531c6b167306e339a224ac0a41c70524b20d1ac2c5cb40c5b6ac7116264c59c80dcd64a2618a4c30e9c1ac4937a4921308b06244c02f61841b998280f320309018298185c35ee41c353b8315014251a128179441898a19c828a254166206bdcc5a0fb3b111ca25ee62ce5d9ce5a706b123de98384722f720e2a9ce284402a2099420a08c0a461628619ee41c153bc10041502030a204708183082)
private def tr_106 : List Nat × Nat := ([28,35,44,56,70,81,88], 0x2283985638141941c4181d018a712f28c516145106260520e3820e3946a4e3041671d2520c0b54220ca904042a82495194a80ce2d5245af293026267282cc0de66083033049481aea018c92a64918bd8930b6e49a0244a4194e64c5226285598a0984c58c40b130832318311e648613231012898944c20c8c00c24060a607161441b98044a80a24050a506e62ce5b8ce5a0f6a895e3c90a0060f6a855e40508805441328414118148c2c50c345cb41c1b3c4101825cc59c171b010041502030a204708183082)
private def tr_107 : List Nat × Nat := ([13,38,49,56,74,84,88], 0x1ea41415a84415520808550498b3981718539962ce505c672d27314516ec064564e62841dda4180c5206096030282a81994564a3125451a2988acc504c262d079060ae40c00ce306243bd40316616707aca3de66582f1af729070e6ef0c551d2a82bd48282b55167316839767396220aa083548202154123280c94614a8a3403093030946b8a20c4c50c4289794808c4a49c5106260051202852830ac6b98b41c3b3ac30d884680ad40c106a074e306247bd30708805441328414118148c2c50c30041502030a204708183082)
private def tr_108 : List Nat × Nat := ([22,41,50,76,81,88], 0x2506a4c3d78524cca0d5247af29315a34a61ae28c11494745a83981ab8a3996a907052ea3c56812832b4cbdaa292b6696328a98a4586286623165182c548302d551a220cc4c404a26252835261ebc15a64ad1af6a8a4ad9a58ca2b2828c3b714680932938c105a4108e35071060738a2202bca40c6440c629191883960c48441b030c5260c514c35c51822928e3140b0c50cc462c03090182981b8a3045204a34250250ea41010aa09054342a02d50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_109 : List Nat × Nat := ([28,35,38,56,76,81,88], 0x1130c5260430d20c4c0a41c7041c728d49c6082ce39e510626065123285814838e0a38441b130c5260c528c364a41816aa8d110654820215412814838e03146988362618a4c30e90c4ce5058c1bcc870a0060f6a922cfa0280a4aa0604894833148acc504c262c430991880944c49ec30837300799018480c14c0de510626005120285283731672dc672d38b543b71438530338b542b7262a516a902d764284402a2099420a0ac6b98b386e358608c0a461628619ee41c153bc101825cc59c171b010041502030a204708183082)
private def tr_110 : List Nat × Nat := ([13,41,50,52,76,82,88], 0x1392483b683248ccc41cb0624820d5208085504a7249076d0649199883960c48241b07a881ad88180a0aa073924c3b69268a61ab31413098b4e4930eda00932938c105a4108e362618a4c18a2986b0c50cc462c03090182981964364f61437948b0ca15c51822928e83d440d6c2d416306ad4817fab5445895902c9eb3901b9ac909e060f28835b3c5164064f61437948b00a24050a506239141c4181ce28700b38c1cd58ffd80e6a06083503a680b38c1cd5a3fd9a21100a88265082a727b121dea6182b1b27b1670ee6b0c118148c2c50c30041502030a204708183082)
private def tr_111 : List Nat × Nat := ([25,38,42,52,73,84,88], 0x20a2923404523051451a145194556628261316928c49514686623130c124987354941c18f8b5259ca0d5a89fead5256448942d49c80a6d2486a3a339149c6082ce3986286621462b051491a28b08a45c51062628a9ca0d5a89fe835a91ac8c5ec5947b5ac706254251a50ea60d941cc50b7662a0304c5ec59c1b5b0109e05ee4883573c50122520daa40c14ea871103548202154123280c94614a8a3403090182981b8a20c4c00a24050a506d20c10c90745ec5a4fb5ad30880544132841517b1270ed710c118148c2c50c30041502030a204708183082)
private def tr_112 : List Nat × Nat := ([35,52,73,76,84], 0x22a3125404623151852a18515465ca28a345163944a0e20c0e715151892a023118a8c2950c28aa32e51451a28b3ca260f40c566bc53945246808a45ca28a3428a328ac54614a8a34330918b0a06a03bd65182e97968a8c49501188c54614a86145519728a28d14580512506628d618a1988c58660af30c1249873945246808a45ca28a3428a328ab0c50cc462d151852a28d00c24060a606f59460ba40bca84a34250250ed62ce5b8ce59441328414f6b1270ed6f0c158d6b1670dc6b0c118148c2c50c30041502030a204708183082)
private def tr_113 : List Nat × Nat := ([13,41,50,52,74,84,88], 0x24a3125404623251852a185154656628261316928c49501188c94614a86145519618a1988c5a2e62cc5dac244ace2920eda892794818c8a48c922620599883960c49462b251852a28d1cc262e62ce6dace6a2930e4a49a0b8c84c34c1d041aa41010aa0915404a0e0a28a34516928c29502a8c94c256628261316828a48d14584522228128b828a48d01148c14514685146515618a1988c5a4a30a5451a018480c14c0dc5182290251a128128741c4181ce28680ad40c106a07088054413284151731270ed6e0c118148c2c50c30041502030a204708183082)
private def tr_114 : List Nat × Nat := ([14,35,44,56,81,84,88], 0x9c9aa1075e0131209859c48305b33046505618a1988c18511a220d794628b062805120285598a0984a09462b251852a28d10c2626202513129c9aa1075e0131209859c48305b3304288d1106bca3145831512898c1cc5a4bfdc4b296962e5a90707eeb545505618a1988a18ce52e62cc5b8dc69462b251852a28d00c24060a606a4952a8ec1ea28ebc5163946a4e3041671d07b5491e7ca4c28a56a44183922a490209059454805ab204c50d6280ce507b58aff98aa7283dac4ffd24ce62ce5b8ce5a707b5891ffcc1d28a902b562284402a2099420a08c0a461628619cc59c171b010041502030a204708183082)
private def tr_115 : List Nat × Nat := ([28,35,44,56,73,82,84], 0x1351892a023119a8c2950c286a33130c124987452730ecb00932938c105a4114e360520e3828e1106cda618adc18a3148c8c40ca4624198d9c9440dad30cf28c5160728d38c4a4e3041671cf28c5160728d38c4c52730ecb38e024ca419ca25071060738a220290395a660f6a8b5e34b19454a732c31433118b4565182e90312a128d287618a1988018a80a14a0d48202154125186994066a30a5451a018480c14c0dcc59cb719cb0d4160f6a875e287088054413284151731270ed710c158d731670dc6b0c118148c2c50c30041502030a204708183082)
private def tr_116 : List Nat × Nat := ([28,38,50,56,73,76,81], 0x1029071c062913146acc504c262c620d99880944c4a261824930e6a8838701106b5431438314150d7b9420d6ca0c07899bd8b383737829bd8b39b7306f3307b9a91e7cf1c670d19ccc8c3149861c718941c4181ce2a6f62ce6dcc1bccc1ee6a479f3c719c346733230c5261874c626728b503d76638281a80e938c1059c74e516987ae8298d91862930629061b28a060b3503a728b506d750680d333945a806bad041901939891076e9060244a41b986106e671a0304b0180c24060a606e288313002890142941ce4d5205aecc508805441328414118148c2c50c30041502030a204708183082)
private def tr_117 : List Nat × Nat := ([25,37,38,56,74,84,88], 0x1389881b6804c2ce2d48c1adcc10a244510317b1220edd11493112244b5272029b4929b4c405b215a66706aca3de5a58332a19819c4c40db530c93119c60c4937a4921448c5ec4883b74450122520c2b1ac59cc1b8d6180c12c59cc0b8d80a293064a49a29cc94c1566282613166a9283831f08942d49c80a6d2486a3ad52060a75439482021541249c6082ce38ca4a6501928c2951468c903149832524d00c24060a60636111902b483043241c128d0940bca20c4c50cc40d7b98b41f676223944bdcc59cbb39cb4e306247bd30708e45ee41c5539c508805441328414118148c2c50c30041502030a204708183082)
private def tr_118 : List Nat × Nat := ([25,38,44,52,74,81,88], 0x35272029b06722938c1059c73167302e30a732c59ca0b8ce584c0317b98916dcc1404894832444ce29206da892598a0984c58c923149872524d10c36462025131283da81833d03003072841ada0186a0b07a862af1438f01b072907166f03c140d41c4181d018aa3b051491a28b14e244522f28c5161451ca358b3941719cb098062f73122db98289113389881b6a249262244896a4e40536924339149c6082ce38c903149832524d00c14c0dc51062600512028528320c48c815a41821920e04c2ce4d202d99821100a8826508282f0317b9890edcf0c118148c2c50c30041502030a204708183082)
private def tr_119 : List Nat × Nat := ([13,42,44,50,81,84,88], 0x1e518a2c2251b12898aca405e312c1591814818c8818c522b31413098b44c404a2625331072c0530d794628b0a38a6224289814818c8a49640b182ce406e6b24f28c5161128d8944c60c59cbb9c4b18e563062ce6dcce681033006c31433118b00c14c0e3062ce5dcc144a88e55e518a2c28a0946943a4e3041614e363062ce5dcce58712af28c51614715205c92862a496014480a14a0e3062ce1dcd61a231238859c48305b311c239141c4181ce29041ad40c106a074d016728b548d7668a5152096aa094a2a40ad588a1100a88265082833033839890ef530c118148c2c50c30041502030a204708183082)
private def tr_120 : List Nat × Nat := ([14,38,49,56,73,84,88], 0x3d48282b50882aa41010aa0905406726a841d79418720b392883b72439c41b073549267ce245691839aa4973e696839aa48f3e70e32929925629398165a4d02624130b38bd6606f330437999c60f58f7978e0ac6b167306e3586328a994364a3125451a2988acc504c262c33991982c4c3049261d27ad0506ea0645432033935420ebd20c098904c2ce307ac1bccc141cd50839f008090402c0195415ea41415aa8b1105548202154123280c94614a8a34030930371441898a188512f29011894938a20c4c00a24050a506938c1059c7092444902d48830724508805441328414118148c2c50c30041502030a204708183082)
private def tr_121 : List Nat × Nat := ([28,38,49,56,74,76,81], 0xb3141308431599880944c49aa20e1c0441ad50c50e0c51d435ee520e0cdd47a6f62ce6dcc1bcc8ce664618a4c30e38c4a0e20c0e71537b16736e60de646733230c5261874c626726a060d76638281a80f079460ae5e3a726a060d740a06a0e20c0e80c298d19c4c1a518abc18a0b4ac1cd50839f34302024100b00666819354615b8d3405190282a8199c05cc30837338d24e3041671c64818a4c192926806120305303794808c4a48251ae2883131434ca266f594178ccb38a20c4c00a24050a50739354816bb31422015104ca105064065173121dba418230291858a1860304cdec59c1b9b010041502030a204708183082)
private def tr_122 : List Nat × Nat := ([25,38,50,56,73,76,84], 0x4a28302cd0683328a060b3503832032731220edd20c448983d240d7492408058c1ab183798020ac6b167306e35860304b167302e360219cca4e3041671cc59cc0b8c29ccb167282e33961300c9cc4883b7305024165140c166c811103548202154129bdcc5077600c52c59ca0b8d808c72ac59cc1b8ce686b0b18356306f2b1c180183dca4873e80602928141540c0912906b31413098b0e6167250c56e4c7194366a3125451a19888cc16261824930e6a903053a1103548202154123286c8c3149861c65019a8c29514680612606e28831300289014294190624640ad20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_123 : List Nat × Nat := ([26,37,44,49,76,82,88], 0x62ce505c610e565062ce4dcce484c2226018bd8928b6e60a244a91254851302901189494a0c59cbb98391519cabca3145851c718941c4181ce2a5062ce5dcc1c8a8ce55e518a2c28e83945256a19c44c523331072c18938c35cb418172b8d15065862866231683945256a20a460e52095aa0919c45cb418172b8d4cc41cb062414190986983c5ee5a07b6b8709634441a316140d407618a1988018a80c14c0dc828a25416028a80a24050a506938c1059c729206728b549d7949a728b544d7a2488913393524b6924a726a476d487096462f72d02db56284402a2099420a08c0a46162861a0e52015aa810041502030a204708183082)
private def tr_124 : List Nat × Nat := ([28,37,41,50,76,82,88], 0x250614379039151942bca3045251d272d48383f712b53383d8b49ffb5a614cea0e20c0e7144405814818c88190522a41010aa094145106b60101328316706e7004a601028aa81ca0e628e1fdd8a86a3a938c1059c73d2728eab1472aa38d9396a41c1fba8f4145106b65160404ca0b3901b9c01256a6707b1693ff6b4c299d11c8a0e20c0e71415912202c0a40c6440c8291520808550492a0204954831c9c8dc162f72ca3db5c38b243228d2c80ca0c286f2916720a2895058112a02890142941ce516a93af2934e516a47af4870d416716a876e2874e2d50adc98a1100a8826508282b1b2831670ee6b0c118148c2c50c345ee5a01b6c410041502030a204708183082)
private def tr_125 : List Nat × Nat := ([19,38,44,56,73,84], 0x83d451d7819454ca1b251892a28d14c460520e382923146acc504c262d130c1249873dc9286ae0492ae2883131453167316e31462b07a8a3af1458872b029071c14904a34a1dee48835724501e162f5a060db5e082b1ac59cc1b8d6194732750d6a907052ea3c6501928c29514680612606720d49c6082ce3a0f51475e065153146acc504c262c650d89860924c394602d520e0a5d408ca3b251892a28d1cc458b3983719cd0d6162f5a060db56382f02f72441ab9e180912907130c1248130d0980983b8a20c4c00a24050a506140d41c4181d0188712d3901099c908805441328414118148c2c50c30041502030a204708183082)
private def tr_126 : List Nat × Nat := ([14,37,50,56,73,84,88], 0x107b5492e7c11a560f6a924cf9a48ca4b149cc0b2d268ca2b251892a28d14c460f49495d14921255a941c347a510d0162e5a060db5038ce1ae5a0c0b95c682b1ac59cc1b8d618a832b31413098b0ce66261824930e794818c84142a0815a941c347a03152860f49495d24b20a4548202154123280c94614a8a340309303720a089505a7182c60de40c00c1e9286ba8062cc0ce0f624bbd4cb21255a941c347a510d0162e5a060db5038ce1ae5a0c0b95c682b1ac59cc1b8d6186733130c12498715064a602c31433118b3905144a82c02890142941c4c3049204c34260260e938c1059c7092444902d48830724508805441328414118148c2c50c30041502030a204708183082)
private def tr_127 : List Nat × Nat := ([25,35,44,50,76,84,88], 0x4a0c5103bb036118bd8918b6e60e2244b5272029b492031481415aa40c14ea810e416728a876e487194362618a4c30e0a06a0e20c0e80c53892984bca31458514728d19c8a4e3041671d0290319032911942bca3145851c628989862930c29461ad52060a75438881aa41010aa094e5150edc0ca1b3944c3b70c38321b2831440eed20c06290282a818d8462f62462db98380912906b31413098b35481829d0881aa41010aa09194362618a4c30e328080c24c0e052063206522f28c51614700a24050a50641891902b483043241d394546b71469cc59cb719cb08805441328414118148c2c50c301825cc59c171b010041502030a204708183082)
private def tr_128 : List Nat × Nat := ([14,41,44,52,81,82,88], 0x9c9260db41526586286623162182ccc41cb0624120d9c9240db440c09859c5cb183799822c46ca2c59cbb9c4b0e456726a923d7a438aa4a550d828a28d14592512e49ca0aad2582b1ac59ca1b8d618672a3285714608a4a3a305a0c0dd40c0c860060f6a841cfa0180f0af72060ab5e08281a8388303a030ce25e518a2c18a3946b167286e33961ac2ce2e58c1bcac7066067249036d4c30623651390369c4319414c40ac31433118328c562a41816aa8d11064c723131012898930c50cc400c54060a606a41010aa09154060a28a34516014480a14a0ce61a938c1059c7092444902d4883072454a2c59cdb99cd08805441328414118148c2c50c30041502030a204708183082)
private def tr_129 : List Nat × Nat := ([28,37,50,56,70,73,88], 0x22839836383405939681836d40e0ac6b167306e358619cca4e3041671d272d0306da056358b398371ac308e65071060738a2a02bca40c6450c440d1902c0a41c7041c8291520808550492a0338b54916bca4c048948304c4ce505981bccc10a0645003069462af2028ce1ae5a0c0b95c68cd2a5419314698a256628261316720a089505a2839836383405939681836d40e0ac6b167306e35863386c5cc59cdb3b8d15064a732c31433118b45cc59cbb39cb3905144a82c0895014480a14a0e6d51896e34d0d465aa18a1c50e118898626261064630a1982c8c3049261d130832300309018298188805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_130 : List Nat × Nat := ([14,41,50,56,76,81,84], 0x1130c5260430d20c4c1c4182b920e3388c5cb4181b6b8d40a41c7018a362618a4c30e38c4a0e20c0e71444050906bca40c6440c6291618a1988c59460b38b5420ebca0c088588383d241d7419e364f62ce6dcde686733130c5261871c625071060738a2202848360f49035d1030201600c130b3920c0b5660a6a30a5451a220c90c264620251312941cb1837902b1ac59ca1b8d618300307a481aea019040a8388303a030ce262618a4c18a2c86c9ec59cbb9c8b0ce54a61ae28c11494718a058628662316018480c14c0dc5182290251a128128749c6082ce38492224816a44183922a7252096aa0908805441328414118148c2c50c30041502030a204708183082)
private def tr_131 : List Nat × Nat := ([22,38,44,56,73,81,88], 0x1029071c062913146acc504c262c620d91880944c4a261824930e8bd681836d02b1ac59cc1b8d6182f02f72441ab9e180912938c105a4114e360f51475e1470503507106074063a8ab54838a9751e29cc94e258b3941719cb3907282a70682b029071c147208362f5a060db50382b1ac59ca1b8d618472a83883039c53167306e30a732c59ca1b8ce586b0b17ad0306dab1c140d4077b9250d5c09255ee48835724501e15e0cce02e61841b99c680c12c06c31433118b08a45c51062628a83d451d7805454251a50e030530371441898014480a14a0d48202154120a8685405aa106165068184ce5182cdbcc0d41ee6a859f40508805441328414118148c2c50c30041502030a204708183082)
private def tr_132 : List Nat × Nat := ([14,41,49,52,76,82,88], 0x93d8b397730722a3395714608a4a3a6f72c60de40ac6b167306e358633c6c9ec59cdb9bcd0ce662618a4c30e38c4a0e20c0e714c59cc1b8c29ccb167286e33961ac2c5cb40c1b6ac70503501e2d624a1db8044a8221620ccd2b3945aa36bcd345519618a1988c59ee20c15c867119bdcb3037971a0bccc9ec59c3b9bc30d6166f72c60de563a6620e5831213c6888362618a4c18a0986983ce2a30adc06a3338a862b7143a2618a4c30e90c4ce516a85af4850262660e7249896d024991188985b0c50cc400c54060a606a495828a28d14580512028528349c6082ce38492224816a44183922a728b549d7949a728b523d7a43a0f52055abc508805441328414118148c2c50c30041502030a204708183082)
private def tr_133 : List Nat × Nat := ([28,38,42,49,76,81,88], 0x598a0984218ac8c404a262507b9a8383bf0cf432520c4b55069c6230720e4066ee246701730c20dcce34f624c1ba9e680932938c105a4119a74c71b28316736e6734381989862930c3a43133945a306bb21c66819c5aa35b8d340519018480c14c0e7059460de603948202155026208cdec4903bd30905635cc59c41d9d619cc5a0e2d9d888f32a5391720e5154e72c89850a0aa0e20c0e80d33899ca0f62cffdccf0a4f44f2227818bdcc28b6e78a2a48c0a40462524f49471524b06254251ae28831314348a2650594178c8b38a20c4c00a24050a50645899416405e2b253945aa46bb34512059c5aa25b912429819c5aa15b931528b54816bb21422015104ca105062062f73121dba218230291858a1860304ca0c59c1b9b010041502030a204708183082)
private def tr_134 : List Nat × Nat := ([28,37,50,56,73,74,84], 0x3d8b3903b9835858b9681836d58e4308ca2e62d07fbd88892733941ed513fe9122c94964865162cc5dae459462b06a8a4af14588e1a440d814838e0838312a16950946bca40c6450d37b98b397f70733a39959b4c315b931c5699835452578d2cc31433118b0d454672a3285814838e0a38241a40ed52441a79a1a0e6a880cf5c486a0ad50c50e28708e44e31283883039c5410160e6a900cf6089aa20e1c0441ad50c50e0c505435aa48834f28301a15a0d0522e414112a0b30c50cc400c54050a506a41010aa0925644891307b549267c92465253280cd4614a8a3403090182c4c30492605249872524d4a2c5a4fb5ad31cc365162ce6dace6a5149c7659c70880544132841528a4e1b2e2183003283d890ef500c118148c2c50c30041502030a204708183082)
private def tr_135 : List Nat × Nat := ([13,42,44,49,82,84,88], 0x9c52625b415264a922e49471524b18a366620e5830e2988acc504c262d282d0506ea06454320328a881b5a418aa0a5205618a1988a19462b0520a0ad5458882aa41010aa0919404060a60702901189494e2930eda08933331072c18928c367251076e287064365151036b4832c8163059c80dcd6498b394371ac30141548202155024a08ce2920eda4922c46962063062ce5dce258672af28c5161471c625271820b38e6a507051e9445481724a18a9258050a5070520a4ad4028aa904042aa0502901189410d0546522f28c5161470d044831241f251852a28d460c59cdb98281911cc985c0a4046208a444502516239141c4181ce28680ad40c106a0741ed52059ec0508805441328414118148c2c50c30041502030a204708183082)
private def tr_136 : List Nat × Nat := ([26,41,49,52,74,76,84], 0x13945aa1ebc162a62c49437544b16636707ad05dd6658aa1b051451a28b11255a920e1a492220a948348512f2901189490ca15c51822928e618a1988518acd4624a8a3493118a4c192926a4618a4c0e612718941c4181ce28680b272d0306da81c1901945aa4875e9068b9671836b38e52c6ca2d5247af287162a4b1031731662ed712d17316736d6734a3153282cd4624a8a3493118a4c39292682e32130d3076a48186924a707aca4dd44ccaa4a462c49437524b2a256516a923d7a2a82a1ad52441a7941a726a922d7a6980d12f734e40676d04239141c4181ce292b2244896a4838692482e2244050906903c1451468a2c02890142941ad496707ad48dd56aa2e62d27dad69a0f52095aa09088054413284151731270ed6e0c118148c2c50c30041502030a204708183082)
private def tr_137 : List Nat × Nat := ([28,37,49,56,74,76,82], 0x72d0605ca15065c828a254160144bca404625046291618a1988c588e3333103291894dec59cdb98279911ccc8c31498614718949c6082ce3a6f62ce6dcc13cc88e664618a4c30a98c4ce4d5245af4c5014940912906130d30799881948298894c156628261316794808c4a48250250f39354916bc014940912938c105a4128e35ee520e1cdd478131337ace406e730415919bd8b387735861bc2c1e4182b978e6a8838714388e0a120d2079988194819888c8160f20c15c90719e366f62ce6dcde686733230c5261871c625271820b38e3240c5260c949340309018298188e45071060738a8202c1ee6a919ec1141ee6a899eb894e516a47af4c73dca40ab578a1100a882650828300338c1890ef500c118148c2c50c301415ee52015aa810041502030a204708183082)
private def tr_138 : List Nat × Nat := ([25,37,42,56,76,82,84], 0x1073544067a0dc4671839ab1ffae1c198d9c9440dad30ca58d1a82b5481829d50e2206a904042a82517b1220edc11225a939014da49292065183d8a4ffca4c67a933c4ca0f624dbd3cd018a40c12c59cc0b8d808a932f49431524b06064c50b23103291834d4624a8a3423991188c4c31498614e30d72d0605cae345419598a0984c59c8282254168bd891076e1ac1327b58b49ffb6b222d291225a939014da4901e260f6a460cede08a902f49431524b00a14a0e707356407fab2437119c60e6ac7feb87296367150c56e28702216717356807fb104198d0cc0ce4a206d69860282a81c8c40ca40cc462618a4c30e018480c14c0c8312320569060864838472283883039c54e2e6ad48ff56aa080b38c1cd523fd8229c5aa40b5d68a1100a8826508283003283d890ef500c118148c2c50c30041502030a204708183082)
private def tr_139 : List Nat × Nat := ([28,35,50,52,73,76,88], 0x9c4c405b216244a622f29031914944a162b28c174c4b18a35662826131689860924c3a0d28c55e041899c48305b241c66959c9aa35b8d345519618a1988c5a0a28a345162c4890a25e5206322928942c565182e98963946a4e3041671d249841b38024c8122520c061203053039c5aa2035d0ad03069462af1a588313389060b64838b15258919456828f6d8960a06b905106a74062384bdc7206b3712220aa904042a8245391794818c8a49451a5501828a28d1458122a0289014294182416728c16307fb20418c10c06c1ea206b68069c48305b206244241a40f389060b640c48848360f51035b1030201600dcc59cb719cb0d416726a876e2870a606726a856e4c5088054413284151731270ed710c158d731670dc6b0c118148c2c50c30041502030a204708183082)
private def tr_140 : List Nat × Nat := ([37,38,56,73,82,88], 0x4a3049c3ad8591d2c82c9ec4947bd48b1925609398365a4d160160b28c174c0b218360d5a060db50382b1ac59cc1b8d618a732b31413098b0cc16061824930e794838e00948848362c59c81dcc8186b0b283d6306f2b1cf29071c012910906c4c40ca440c9311945260db49340905903794838e009488483626206522064988ca2f624dbd24d01e65e0d2b23062d2706d6b4cf29071c012910906c58b3903b9903256460c5a4e1dad698b00b283d6506f302c3585941eb1837958e0c8a864065149836d48319e06517b126de9e68093290728bd8926f492426111300b986106e660a038c80c24060a606168d735070d4ed0c5405094684a05c5106262866a0a2895059cd62d07d9d888e512e6b1672ece72c239173507154e714a2099420a08c0a461628619cd41c153b810041502030a204708183082)
private def tr_141 : List Nat × Nat := ([26,35,44,56,76,81,84], 0x598a0984518acd4614a8a34430991880944c4a716a881d782c48962162f5a0a3db625a0520e382921106c4c31498314e30d839a91833b70e0a0aa0814281a8388303a0340e260e6a4e0cee079e518a2c0e512718941c4181ce28680b17ad0306da81c67818bd893176e79a0c4a86206716a841d7a2180d12d065505618a1988a19cc598b71b8d29265462b351852a28d00c24060a6073945aa393df0b13a58918bd6828f6d896220a94e460520e382920a06a0e20c0e80c33891106bca314583140289283524a954760f51475e28b0e674e51a938c1059c741ed52479f2934e307a87be4c74d204130b392900b566098a1ac5019c60f6b15ff3154e307b589ffa699cc59cb719cb4e4a412d54128c1ed6247ff3070a0067183d42df20284402a2099420a0ac6b98b386e358608c0a461628619cc59c171b010041502030a204708183082)
private def tr_142 : List Nat × Nat := ([26,37,49,56,74,76,84], 0xd52441a783344c8c31498614530d835251d7451c66958b4c40db4d34289194523159d11465259a8c4951469262244896a4818692498b3983718539962ce50dc672d230c5260f30d7984bd66202f179a0ac8ac3c1e4182b978e4988b5241c34924120d207324ab0c50cc462d149832524d460d6189bd036118b4c41db441c26996a9220d3cd14289194523159d11465259a8c4951468c912231191862930c2a2930e4a49a0c0c84c34c1e0f20c15c8278d11068c5c5a6206da0512328a462b3a229e313079460ae5e38ad3306a4a3ae9a58a6225305598a0984c58892a44896a481869248a40af29011894904a34250250f351852a005190184981c60d6247bd3073dca40ab578a1100a88265082830031835890ef500c118148c2c50c301415ee52015aa810041502030a204708183082)
private def tr_143 : List Nat × Nat := ([26,35,44,49,76,84,88], 0x83948383370ce52e62cc5b8dc68aa3aa31582905056aa2c4415814808c4a4a517a8a2df04c8aa54562f624a2db9258112b17ad0306db1053941eb517fd1132b282d482eea82c15a99c9aa2075e50644c2ce2a40c1aecd1264552a2af49441ab9258310317b1220edd10c078578341028503507106074062244b5241c3492433891106bca31458314728d49c6082ce3a2f7316947de122e60e390159b8908e45071060738a2250b5241c34924362141068d0162f5a060db50382f02f49441ab9e18b10317b12516dd12ca5a59416a403755aa4c8081254091290602890142941a904042a82538b5491ebca4c39059ca2a1db921cc50d6280ce517b58aff98aa728bdac4ffd24d394546b71469cc59cb719cb4e51512dc8929c5ed6247ff3070a606728a856e4c508805441328414158d731670dc6b0c118148c2c50c301825cc59c171b010041502030a204708183082)
private def tr_144 : List Nat × Nat := ([26,42,44,49,76,81,84], 0x724a38a80946b9250c5450c4495814808c4a4a717b58a27fc1e246728b5483fbf13c36291a8ebdcd51079f2870e676728a0c3d76638ce52e62d2736d6e3467918bd6830b6d79a9a8c2951468883243992184c8c404a262504998186ca0b302f181a618a1988018a80c14c0cad43382d0516ea82c3809839a41833b80e839a93833b8262b40b9a5206ba69649c6082ce3925225481724a18a9258132a02890142941ca0e6b0e4fece48521a220d8bd6818b6d18a4308b10362f62d2817dec4429391388c5ee6245b738505635cc5a4e1dad6188b4a44a12244b5240c34924e62d270ed611695a920e1a49222c28483481da920e1a0241ad49030d103092462f73122db92280e12e0645899416405e2b25392904b5504a2f73123db983a7252056ac8508805441328414118148c2c50c34e505a01bacc1018265062ce0dcd80902030a204708183082)
private def tr_145 : List Nat × Nat := ([22,35,52,56,73,76,88], 0x4e3058c1bc868019ca0f51b7c81a14c0ce4a30adc98a0184ca28302cd3021bcc8d0667251876e18715465ea28a345163944a0e20c0e714340594503059a81cf51491a022917a8a28d0a28ea2ad520e2a5d4786712938c1059c709206726a441d7922a7250c56e0c502624130b38c16306f3305389880b641988ce24182d920e1448ca2818acd88a7a8a48d01148bd45146851475156a907152ea3c338918b0a06bdcd41c39ba030de762e59c60dace38ce1b130c1249873d45246808a45ea28a3428a328ace507a8dbe28d0de667182cc3de4c38103260629819ca0f50b7c98a0404c018241640dcc59cd71b8d14e65862866231689860924098684c04c1dea2923404522f51451a14505454a1c6f0b3941ea1ef8f1c150d6a841859419cc59cb719cb08805441328414158d731670dc6b0c118148c2c50c30041502030a204708183082)
private def tr_146 : List Nat × Nat := ([28,41,49,52,74,76,82], 0x1051451a035156a883871438a41a4289794808c4a49c51822928e49c6082c31c6c8c3149861c248194523159c91531899ca2d50b5e98a2444ce29206da8928b98b39b6b39a238c9924486133310329189388160f734a4cf5c49052307b9a82e7a82c66959ca2d51b5e69a2c54c589286ea8962a8c9925586286623168a4c192926a6f59c80dcc4ac8ce29206da4929102ce516a89af4890a246728b522d7a2280912938c105a410e624471b230c5260c51cc24472283883039c5190164e5a0c0db506832033945a90ebd20c66859ca2d51b5e69a2cc0cdec598bb9ccb25466728b549d79498b1531731662ed712c731562ce50dc672c17999bd8b387737861ac2b966182e958e8b98b39b6b39a8a4c39292682e32130d307618a1988018a80c14c0e0a28a34516014480a14a0e2e62d27dad69a0f52095aa094e516a47af4c7088054413284151731270ed6e0c118148c2c50c30041502030a204708183082)
private def tr_147 : List Nat × Nat := ([22,37,44,56,73,82,88], 0x12310329033111902c0a41c7041c628d89860924c3a0f51475e075156a907152ea3c5389794628b0a288313029071c1071ca358b3943719cb0d6167182c60de563a7249036d0649191881948c4a2f5a0c3db40ac6b167286e35862a068ce54a61b029071c1470483481e7249836d24d0261660e7182cc3de40ac6b167286e358619ca94c360520e3828e1106c1ea18abc18a040c8202600d271820b38e62ce60dc614e658b3943719cb0d6167182c60de563833033924c1b6a618d00339418936f5034049948303cc981950650522e414112a0b40a41c7008835e518a2c18a3146c4c3049261c8291720a2895058a6020289283618a1988c5a26182490261a130130783d451d7805454251a50ea41010aa09054342a02d50830b28308805441328414118148c2c50c345ee5a01b6bc10041502030a204708183082)
private def tr_148 : List Nat × Nat := ([13,38,50,56,76,81,88], 0x1ee51455b0151571441898a18e512c59ca0b8ce59ee50835b28301e264f62ce0dcde0a4f62ce5dcc148a88e55c51062628a898629302186906260520e3820e3148acc504c262c430991880944c49cc5a0a2d9c22c4c9eb3901b9ac91ca25cc5a0e5d9ce59282b07a4a3ae92586c43383d891ef4c1c678d33c0c9ec59cdb9bcd0ce662618a4c30e38c4a4e3041671cd4a0e0a3d289cc5a0a2d9c220a90a260520e382922310a08364a41896aa0949ec3903b9b0938c45ee51035b38911625640b39416406f2b24341989862930c3a4f62ce1dcd61a431239059ca2d1835d90e0c00c1ee52439f4030a6067151856e4c5014940a320505945aa4035d5020c40c5cc4883b74430122520dcc30837338d00c24060a606128d2870304b01b8a20c4c00a24050a506239141c4181ce28680ad40c106a074a2d5205aec8508805441328414118148c2c50c30041502030a204708183082)
private def tr_149 : List Nat × Nat := ([14,35,49,56,76,84,88], 0xf72907066e19ca5cc598b71b8d15475462af520a0ad5458882af2901189494e2a40c1ae859a19c1892937a9961b08910360520e3820e424aa0a45c8288353a0b11c25ee390159b8908e45071060738a6a5070d1e945130c5260430d20c4c0a41c7041c62912184cd26206da312618a1988c5a70624c4de80c0cce0c4903bd4030d8466620e5820e6988ce4d5103af34945a930ece69a328284c34c1d130b38a90306bb344140d407945aa1075e16a0b3941eb513fd5aa24428564481e2d61441db8334ac5a9306ce69a618a1988c59460b28b5420ebca0c08950442c4180a24050a506a41010aa091ca35271820b38e524cce2d5247af2930e416728a876e487092444902d488307245314358a0339460d62bfe62a9ca2a35b8a34e62ce5b8ce5a728a896e4494e306b123ff98385303394542b726284402a2099420a731670dc6b0c118148c2c50c301825cc59c171b010041502030a204708183082)
private def tr_150 : List Nat × Nat := ([25,35,44,56,76,82,84], 0x48c40ca40cc44660b130c52618714c2566282613161140bca31458514728d49c6082ce3a4e61c81dcc1b88c1cd49c79db8714e35e518a2c28e140e9ca24472283883039c50d0162f5a060db503a2618a4c0861a430991881948c4a7183cc3df00cc6ce4a206d69863282cd4624a8a3428191188c4c3149861417990986983c5ec4883b73c30221620e4e61c81dcc1b88c1cd49c79db8714e35e518a2c28e140e9ca24472283883039c50d016716a060d75038331b392881b5a6180a0b38b54806baa0418818bd891076e88603c2bc1b5481829d0881aa41010aa09054342a03392881b59418130b30636118bd8918b6e60e0244a41c8c40ca40cc462618a4c30e018480c14c0c8312320569060864839cc59cb719cb4e307a85be40508805441328414158d731670dc6b0c118148c2c50c301825cc59c171b010041502030a204708183082)
private def tr_151 : List Nat × Nat := ([28,37,42,56,70,81,88], 0x62ce605c614e658b3941719cb4e46182d903303383d890ef530c68059ca0b30f7981a0c86ca2e628e1fde4186c52351d1a82b5431438a1c718949c6082ce3a0e6a880cf40b40ce2d5083af3432d4164e5a900dd56a92a0338b54916bca4c098904c2ce505981bccc1060643003079481aea0184f2317b1220edcf1404894838b9871076738a0304b01856362e62ce1d9d618ce22670572d0605cae345419314898a156628261316720a089505a7230c16c819819c1ec4877a9863402ce505987bcc0d0643651731470fef20c67058b98b3176771a398ab167302e339a52c6ca2e5a907fdd6a86c52351d1a82b5431438a1cc1891300c585106e660a49c6082ce3a2e62ce5d9ce58a902f49431524b0225405120285283310284c3626106463062184c8c404a26251308323003090182981ce0f6247bd30708805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_152 : List Nat × Nat := ([28,37,49,56,70,74,88], 0x3167302e30a732c59ca0b8ce5a728b4c4d782b4cc1ee6a8b9eb4b49456728b544d7a4aa4c49437548b0a4465148836748519226261064630a324ac9260c949353945a626bc15a660f73545cf5a5a4a2b3945aa26bd2545911931250dd522c6495924c3929268261a60e58918b0a20dcd12d141cc1b1c11cca0e20c0e715130832318515014a60a50e06096032a0c94c4566282613162144bca40462524e414112a0b498b49c1b58a4819c5aa48b5e5263cc4c5cb41c5b39c5116948b133941ec593fb5929ca0f62cffdccf1a07672830c4dea068527a2901945220d9d21444899ca0c4937a4927488ca2e624e1fbe4e8ce4ae3113382c5cc598bb3b8d49261c94934130d618a1988c18e62ac59cc0b8ce684c2226018b0a20dccc151731672ece72c0895014480a14a0e261064600612030530383dcd5133d7127b948156af1422015104ca105246162861a2e5a0e0d9e209ee52015aa810041502030a204708183082)
private def tr_153 : List Nat × Nat := ([13,42,49,52,76,82,88], 0x13924c4b682a4c95245c928e2a4963146ccc41cb061c5311598a0984c59e5202312929c9ee62cbfd8799593d8b39773396048ac9ec59c1b9c814e5183986ff84c0cce4e624dbd24d11c664620652312898629303984c9ec59cdb99cd05e64261a60eb20562ce50dc6b0d33959bdcc5947fdccb05e364f731270ff6f0c27a58b98918b6e48a2384ce4e6249bd389218450c1b283d8b41ff76221c0ece306ac62ff60394b1b18356a40bfd5aa22c4c9eb3901b9ac94e4f73165fec3ccac9ec59cbb99cb0245640c0c12c0639219c9241db521ca28d9c54315b8a1c718949c6082ce390922d4a0e0a3d28a0a28a345162a40b9250c5492c02890142941ce2a18adc0ca1b130c5261871c625271820b38e8240c1ea402b58023280ce2a30adc51a01849819e624472283883039c520834680ad40c106a074e5183989ffa09a727b98b3ff733d07a904ad504a0f52055abc508805441328414118148c2c50c30041502030a204708183082)
private def tr_154 : List Nat × Nat := ([26,37,44,56,73,82,84], 0x83d451d7819454c51ab31413098b19436261824930e62ce60dc614e658b3943719cb45eb4187b68540d2986c0a41c7051d17ad061eda11034861a41e158d587618a1988c5a4c59c81dcc4308b98b41c3b3b110d6446b0b159460ba56386e0af72062ab5c38881a4189814838e0838472283883039c506254a80a128d287220cc8c40ca4624c59cc1b8c29ccb167286e33961ac2c5eb4187b6ac715064a61ac31433118b15034650b029071c1470483481d0522a41010aa0901e64ca02607351852a28d3ca3145818a34c512b31413098b18626261824930e1180985b905044a82d07a8a3af0328a994366a30a5451a1984bca31458314628d89860924c38a602c31433118b00a24050a507130c1248130d09809838880544132841528b5270eb710c118148c2c50c345ee5a01b6bc10041502030a204708183082)
private def tr_155 : List Nat × Nat := ([28,38,42,56,73,81,84], 0x26a30a5406a32d51070e287188348613231012898944c3049261d17b1662ed606255c5106262864944bd251c5492c73153946b167282e339649c6082ce384902f72441ab922a2f62ce6dace680f3207898bd8b3836b782720e5054e0ce560520e3828e8bd8938f6b38e5306b5441c38a1ce20d83dcd5133e71233d4bd89306ea79a320ace516a0daea0d15a660d51495e34b19454a932c31433118b09e45ee4883573c5152244522e2883131453d250c5492d07a483ae82a48c0a41c70524e20d83dcd5133e71213c8bdcd50839f3c515a160f73545cf9a592a2b07b9aa4e7ca4c67a98bd8b3176b79a398ab167306e339a1ac2c565182e958e8bd8b3976b3967a4a38a9258312a128d2879b98a1077662a3380b986106e671a0304b01826167252016acc1194066a30a5451a018480c14c0dc5106260051202852838a82ce516a91aec5541ee6a479f3870880544132841517b1270ed710c118148c2c50c30041502030a204708183082)
private def tr_156 : List Nat × Nat := ([13,35,44,56,82,84,88], 0x3ca314581ca34e312938c1059c741ea28ebc0ca1a628d99883960c38ca2b251892a28d38c45cc59cd71b8d14e6566282613169c9aa2035d1320339454926bd24cb5258c1cc5a4bfdad3166067183125dea658712af28c516147446267149076d44721245482021541283d451d7819434c51b331072c187494624a8a34e3117316735c6e345399618a1988c5a6620e5802622130d307028aa8181254050a507331072c0e3117316735c6e3453992986b0c50cc462c3285794628b0a3a231338a483b6a2390922a41010aa09194064a30a5451a018480c14c0dee6a502cbd288091290616917b9a81072f6862384c5cb3901b9b890a2065150836b4451ca24472283883039c511e142b22120d945440dac40c39059ca0f6ac7fec870d015a81820d40e5a82ce507b56aff56a9cc59cb719cb4e507a89be3c908805441328414158d731670dc6b0c118148c2c50c30041502030a204708183082)
private def tr_157 : List Nat × Nat := ([14,37,44,56,81,82,88], 0x9458b397730722a3895814838e0a38c72a6291618a1988c5a7249076d48710c14241b289c81b4c818710b389860b66238c72313101289894e3058c1bc8188d944e40da710c639191881948c49640b38c16406f2b25289c81b4c31c8c8c40ca4625392483b682c86c0a41c7051c629199883960c48241a40e38859c60b30f7988e941892877a916324ace50624dbd24d02064100b006158d62ce50dc6b0c6395618a1988c58060a60738c1641ef2162365162ce5dce2582b22158d62ce50dc6b0c3915814838e0a38c72a6291618a1988c5a7249076d48710c166620e583120906ce49206da20604c2cc1ce0c4947bd019959c9240db530c460d1902c0a41c7041c2291794628b0a28e31283883039c521255a941c347a5115015c828225416094684a04a1ce61a938c1059c74e506249bd309092444902d4883072454a2c59cdb99cd08805441328414118148c2c50c30041502030a204708183082)
private def tr_158 : List Nat × Nat := ([25,37,44,56,74,82,84], 0x839aa2033d06e22f72062ab5c38881aa41010aa093167302e30a732c59ca0b8ce5a518356727f62564651831693ff6b4c281d9ca0f6285ff405024f4121328b52706b720428911440c5ec4883b744511225a939014da494a306ace4fec4ac8ca3062d27fed698503b3941ec50bfe80a049e824265169c80d6e40a5149036d2490a244510317b1220edd114048948303148182580c0f0b37b9ab403fd7820cc0ce4a206d69860282a81acc504c262cd49c80a6c3248c8c40ca462464818a4c1929268060a60717b1220edc01225a939014da41122265149036d4492d246707356407fab24d6099460d624ffdb594a3062d27fed698503b07a8a2af20280f0b37b9ab403fd7820cc0ce4a206d6986028a814160e6a880cf54086e22f72062ab5c38a81af28c5161473905144a82c028928320c48c815a41821920e11c8a0e20c0e715040583dcd5233d8227b9aa40b3d68a1100a882650828300328c1890ef500c118148c2c50c30041502030a204708183082)
private def tr_159 : List Nat × Nat := ([13,42,52,56,76,81,82], 0x8986293039869c625271820b38e9290605aa1106548202154126280ce307b142ff98a8f0133941cc59ffb81e149cc5cc4883b7385018258b394171b0115465ea2923451631ca98a45662826131691880944c4a0520e3810522820d9c948393574122cd0c9eb4141baa0b4e4c598bb9ccb0645672390369c8340a41c7004a44241a40e128d618a1988a18aa3af51451a28b1cc54e512c59ca0b8ce5a2d41856684699220cccc40ca4624d20583daa2033d6926a5070d1ed0c44a1839241d74924820d520808550498a0338c1ec50bfe62a3c04ce5073167fee078527227118b9891076e70a0304b0180c14c0c110b28bdab403fd8824bc08122520e7183dcc2ffc02256516a900d76208aa02f51451a28b02654051250609899c8e405a7304730911c8a0e20c0e714d40c106a074e307b989ff9e9a080b28c1ed523fd8229c98b39b7339a945aa40b5d90a1100a88265082830033839890ef500c118148c2c50c30041502030a204708183082)
private def tr_160 : List Nat × Nat := ([14,41,52,56,76,81,82], 0x9290605aa1106548202154120a80ce2d5083af283022162e5a060db62082b1ac59ca1b8d618aa32b31413098b3d451468a2c33951944b8a3045251d27ad4806ea0d6a60f51075e28705e342f0307b5420e7cf0c08090402c1c4182b98023388c5cb4181b6b8d45cb40c1b6ac706206716a841d7a218ca0ac31433118328c564a41816aa8d1106548202154122a80bd451468a2c028928304c4ce47202d39820a06a0e20c0e80c33891106c4c3149831463912184c8c404a26253831260ef402064100b28396306f3004190d9c8e40da720c639199881948c49040aa41010aa0905406716a921d79418aa4a5499724e5055692c08858b9681836d8820ac6b167286e35867a8a28d14586512e28c11494718e54c502c31433118b05035071060740619c4c4c3149831403090182981b8a3045204a34250250e730d49c6082ce384902d4883072454e4c59cdb99cd08805441328414118148c2c50c30041502030a204708183082)
private def tr_161 : List Nat × Nat := ([25,37,50,56,70,76,88], 0x2283983638239941c4181ce2a261064630a2a0294c15e5206322864148a904042a824c59cc0b8c29ccb167282e33969bd893077a2060b383d8936f5034a4999ca2a48b5e52613ccc8c31498614a30d9c94315b8a1c098904c2cda6202d99829c9aa41b5d51a2b4cc1a5182b96960c00c1e9286ba8062cd0ce0f624bbd4cb112548912d49c80a6d2486722938c1059c741e9286ba0892b07a481ae9248100b069460ae6008cd2b369880b65a68530339454916bd31405250244a4194c44851af2903191494507306c70473283883039c544c20c8c61454052982943c5ec5083bb3c5018a40c12c0605055032a0cacc504c262d1308323003090182981b905044a82d38356406f20d646706ac60de5638300307a4a1aea018b303383d892ef532c44959c1ec4937a4921308c585106e660a794818c8a48112a0289014294190624640ad20c10c90708805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_162 : List Nat × Nat := ([25,37,42,44,82,84,88], 0xd52060a740a86ca2a206d65060482ce4d5101aec811103548202154129c5ed59c9fd895919c5a93935b4929c5ec5a4ffdad30a6767230c56e4c519e46717b126de9e68a932c31433118b10c34861313103291894e2f6ace4fec4ac8ce2f62d27fed698533b391862b726284f2307a462ab9e288912d49c81a6d249a61266859b4c305b2d34130d30711c8a0e20c0e7153941ab40ffd02b1b07b98b287ef5869b82ce5073548ff66e83342140d4077a4a18a925a717b56727f625646716a4e4d6d24a717b1693ff6b4c299d9c8c315b9314430d89881948c48a6125305598a0984c584f2307a462ab9e28a913028c51614508e45071060738a7a4a38a9258a80ae414112a0b04a34250250e0805941cd5a01fec0106434320328a881b5a4180a0aa06d52060a740a86ca2a206d65060482ce4d5101aec811103548202154123280c94614a8a34030930320c48c815a41821920e839aa40b3d68a1100a882650828330338bd890ef530c118148c2c50c30041502030a204708183082)
private def tr_163 : List Nat × Nat := ([13,41,44,50,82,84,88], 0x138a483b683248ccc41cb0624820d520808550482a0307a9250e7ca0c6525328ac94614a8a34e30972cc305d2e3464959c5261db4934530d598a0984c58b11b1830a1bca258650ae28c1149474e2920eda10922820d5208085504a7149076d054912906c0a40c64524b2058c16720373592724e50d5692d27059c9ee6ac7fec9d064365183141dda4180c5318316706e6c042801828a20d6d01405150282a8196234672af28c5161471c625271820b38e6a507051e944f49441ab8024a8122520cb1031830a1bca258051202852837358b4a0ff7845a52250c1c939039da4911ac6726a880d75a4a4e0b393dcd58ffd93a0c86864065151036b4832d4164f6ad4817fab5446218c1840de4c2445895902cdcb20c1bcac92083548202154123280c94614a8a34030930311c8a0e20c0e71434057b9a81d5a81c27117b9a8155ae1422015104ca105066067183121dea6182b1b1831670ee6b0c118148c2c50c301e15ee6a0156bc10041502030a204708183082)
private def tr_164 : List Nat × Nat := ([14,42,49,56,76,81,84], 0x598a0984218ac8c404a2625079460ae40c00c1c9206ba80633c6c9ec59cdb9bcd0ce662618a4c30e20c4c1c920eba20e1388c5cd6145b738511a55aa49034f34915495c928e2a4960c4a95414a40a128d618a1988a19462af520a0ad5458ca03351852a28d00c24c0c882af29011894948a264f594178c8b44c3149810c348313072483ae8838ce22e624c1ba9c688613231012898915264a602c31433118b39250c5492c0285283945481835d18a1ac5019c9ec51c9fbb1519474c722e62d2736d6734a5a5524cb5492069e5263348c5cd6185b734d21846727b1683feec44399d9ca2830f5d98e238c91c260e49075d38905035071060740614868ce24441b130c5260c5194166a30a5451a220c90c24c40b231012898904c34260260e938c1059c7092444902d4883072454e4f5a91baad54e4a412d54128b9ac48f6e60e9c94815ab21422015104ca105062062e6b121dba218230291858a1860304c9ec59c1b9b010041502030a204708183082)
private def tr_165 : List Nat × Nat := ([25,35,52,56,70,76,88], 0x9b4c405b215a660e6a4a3ceda5853033941ea16f93140809839a91833b802524abd451468a2c72898b9871076738a718891c348e1317b987207f77126a9283831f5261c48ca2918ace88e225091225a939014da490de746a3a728d19c8a4e3041671d230c5260130d89841918c19c612e41441a9dc2a682b32859c1ab28f79996334ace4d5181aeb4d15465451af51451a28b1ca25071060738a9a02ce307a881ffa61a726a900d7668853033941ea16f931408c10404820160f6a880cf600a728bd8917fc02626706ac60de660a300339460f627fe8c203d2bc18e2465148c56744706406514883674830122520dcc59cd71b8d14e65662826131689841918018480c14c0e2c28837300895014480a14a0daa40c14ea8721844881aa41010aa09314062f62841dd98a883123205690608648386f0b3941ed58ffd78e5a82ce507b56aff56aa2e62d07d9d889cc59cb719cb08805441328414158d731670dc6b0c118148c2c50c345cb41c1b3c4101825cc59c171b010041502030a204708183082)
private def tr_166 : List Nat × Nat := ([19,37,44,56,76,82,88], 0x24d62ce6dcc1b4c8ce662618a4c30e68c4ce506ac83feda39d21b27358b51ff793a6a907152ed14351d49c6082ce3a7249876d044999c9241db4924590d9358b39773916334ac9ac59cdb9b4d10e666620e583122986acc504c262d3924c3b682c86c9ac59cbb9c8b19a54a61ac31433118b49ac59cdb9b4d40e667283126dea0680932030530389cac60f72d45ff625a2f731683fdf13c479d83d452578f243515814838e0a390522e414112a0b4e506ac80fec7c80c5ee5a01b6bc116206307b96a2ffb12c280183d4515790143515814838e0a390522e414512a0b00a24a0c8c42a41010aa092540520de518a2c0c51a6289618a1988c58c312330599883960c384622616e414112814150940943c5ee5a07b6b874a0d624e1fee07833033941890ef530c88050a06a0e20c0e80d183dcb523fd8224ad4ce307b149ff9499841b3941ac593fb61221c4b4e4042672539460f627fe93e9ca0d62d3fdad30d8a67183d891ffcc1d38c1ea1ef8a1c25918bdcb40b6d58a1100a8826508282b1b26b1670ee6b0c118148c2c50c30041502030a204708183082)
private def tr_167 : List Nat × Nat := ([28,35,49,56,70,76,88], 0x3925182ab1492af520a0ad54594e1af72907066ee5444155208085504a70624c4de81b08ce0c4987bd3074cc41cb041c281991862930c28261b151881b58c18a9325491724a3055692d069462af2028cd2b393546b71a69ca32a70d8bdcc51c3fbb95162462e62ca2d9e258717a378583ca30572f1c45895902ce0f5901bcac94e4d51adc06a333934c3b70c38ad33069462af1a58101300606295031a8e9ca34e312938c1059c74906182cd02832e41441a9d018881b331072c10718a14261b151881b58c18b12328b12516dd12ca4952a8cbd48282b5516220aa904042a82522050c80ca29106ce9064a808122520dcc59cd71b8d14e64a622b31413098b44c20c8c00c24060a6071730e20ece71447097b8e40566e24491529c890a25e5202312928b0a20dcc02254051202852839ca2d5275e526731672dc672d393544b7244a728b523d7a2386a0b393543b714385303393542b726284402a2099420a731670dc6b0c118148c2c50c345cb41c1b3c4101825cc59c171b010041502030a204708183082)
private def tr_168 : List Nat × Nat := ([14,41,44,50,81,84,88], 0xf720a3ab4220ac0a40c6452482050a06a0e20c0e80c3389794628b06280512e28c1149411ca358b3943719cb4e2e5907bc815910906c0a40c6440c67113148c4c404a2624f6b1260edc15a65ed28835734b01e640f0af720a0ab5e09282ad4a0e0a3d289ee414156834157b903055a81cf6b1260edc01e640f0af0606996833039c5cb30f7971a2a4cb927282ab4962c46c4a263062ce5dce258672a530d714608a4a3a7172c83de41388bdc828aad70a4a0ace0c4943bd24b02654130b38b96306f3304588d8c18b3977389619cabca3145851c718941c4181ce29a941c347a5105644880a120d814818c8818c523131012898914c040512506c31433118b3167316e3087324395839272073b3923382b966182e971a1388bdc828aad70a220a90c5485130290319149188162620251312098684c04c1c2b1ab0ee28c1148128d0940943a4e3041671c24911240b5220c1c91528a904b5504a5152056ac4508805441328414118148c2c50c30041502030a204708183082)
private def tr_169 : List Nat × Nat := ([22,41,44,49,74,84,88], 0x1282d0506ea26405271820b48229c6c5cc59cbb59cb122567149076d4492d2467072c80de56484e22f720a2ab5c28722b392883b72438882a520d2144c0a40462524e28c114947494624a808c464a30a5430a3a8cb167302e339a6a907152ea3c3389794628b0628e51a938c1059c7152062c49437524b45cc59cbb59cb022562e62ce0dae2098b3983718539962ce50dc672ca5859416a403755aa9ca0f5a8bfe889959ca0f5a91fecd1056a58b394371ac30ce55e518a2c28e38c4a0e20c0e714c59cc1b8c29ccb167286e339652c2ce507ad48ff56a8334280f07b9482e7a82d15159ca2d5135e8aa1448ca2f6b041ffa228122a090590349c6082ce398b3983718539962ce50dc672ca5859416a403755aa4c80a41c589286ea896324ab0c50cc462d149832524d494624a808c464a30a5430a0a8c9838182580d86286620062a0305303014480a14a0c330338bdac487fe98603c2c1ee52019ebc12904042a82417290a8685405aa106165069ca2f6b13ff49345cc5a4fb5ad3088054413284151731270ed6e0c118148c2c50c30041502030a204708183082)
private def tr_170 : List Nat × Nat := ([25,35,44,56,70,84,88], 0x8a0e6158e05065071060740689841918c18a7125309794628b0a28e51a938c1059c741a5202b90cd2b3835661ef2d3428191400c1ea28abc80a29868ca45e518a2c28e328ac94624a8a3462891188c4c20c8c615391862b708184ce507987be40d064365150836b4830d415aa40c14ea874e507a85be40502626726a880d76608881aa41010aa094e4618adc206133941ea16f901409899c1ab1837998283d451578194564a3125451a314488c462f624c2db8c28a9330735250e7692c66953342cda6182d969a14c0ce507a85be4c50202600cd00b3941e61ef9034190d945420dad20c05055030bcc84c34c1de518a2c0c513130832318514c14251a50ed52060a742206a904042a824150d0a80ca2a106d65060482c81c5ec4883b73c30122520ca732b31413098b44c20c8c00c24060a607161441b98044a80a24050a506418969060864839cc59cb719cb08805441328414158d731670dc6b0c118148c2c50c345cb41c1b3c4101825cc59c171b010041502030a204708183082)
private def tr_171 : List Nat × Nat := ([14,42,49,52,76,81,88], 0x2507b1440fee45e16728c1ea47fb17c19a19b9892077a9864308b1683945b3b110e4167220c16cc8720e20c0e80c4395390690e25ee49c80cece484e222701734a20d5ce144695220abca4046252538c1cd61bfe1303316a4c3b392694e32a30d9290605aaa344699220cc8c404a2624c31433100315018298195404a0daa49034f3490a606718358a17fd31538c1cd62bfe72a1b148d416716a923d79438aa4b051451a28b24a25c92862a49662d0728b670872a43897b9272033b3922310cdcc4903bd30909c444e0317358516dce1459859c60e6b0bff4cb11a55aa49034f34911055e5202312922a92954160a28a345164944b9251c5492c1895094684a04a1e7220c16c829819c60d6285ff4c5064364f62ce1dce41a2f0b39460f513fd8be1b14ce2d5247af2872d495cc5a4e1dad698312245850906903a4e3041671c458993d6405e2b2427a51248b5220c1c915283d6a46eab5504819c60e6b13ff41341ea412b54128b9ac48f6e60e83d48156af1422015104ca10545cd6243b744304605230b1430c0805941eb403758020304c9ec59c1b9b010041502030a204708183082)
private def tr_172 : List Nat × Nat := ([26,38,44,56,73,81,84], 0x1029071c062913146acc504c262c620d91880944c4a261824930e6a4838680906b5240c3440c24917b9220d5c914e41ca1a9c1a0ac0a41c7051c820d1a02c5eb40c1b6a07056358b394371ac318e562c5a4e6dace688b4b259480bc5649a92061a4927902c1ea292bc792328ab0c50cc462c29151148b8a20c4c515259480bc4148a88a45e518a2c28a7b925155c112548513029071c1490883462d2b23162d270ed6b4d28c16506f20a455e518a2c28a20c4c0a41c7041c82918bd682836d4160c4ac43bdc928aae0892a4289814838e0a49041b17ad0306da81c158d5877b925155c112548513029071c149388360e6a881cf9c48100b00707a8a3af00a8a8543541c8912d49030d24940a41c7004a44241a40e128d2877876a4838680906b5240c3440c24917b9220d5c9140785783524ccd4614a8a3403090182981b8a20c4c00a24050a50707b9aa4e7ca4d392904b5504a0f73523cf9c3a7252056ac8508805441328414118148c2c50c30041502030a204708183082)
private def tr_173 : List Nat × Nat := ([28,37,42,49,76,82,88], 0x27249896d054992988acc504c262c5491814808c4a4a7283d8b2ff61e6565062ce5dcce58122b28316706e7205073503067a49c365072d0707ef27459219ca0f62cbfdc8b1e6558b3943719cb060365062ce1dce01a7283d8b2ff61e6565062ce5dcce59122b283968383f79221c9cc5cb40c1b6b8741ca292b50ce22629191881948c4a2f731270fde122765059c80dcce488e4b3924c4b69249c622470583948256ae2415910a08903b968302e571a2a4c9506586286623169c92625b409264492317b1220edc91467899ca0f62cdfdbcd0a0644623130c52618548626516a841d7a428cd0b38b4c3b71a68261a60e08858830ac6ac3ce507b165fec3ccaca0c59cbb99cb0245640d8d0206096032839c92625b415244a623029011894915264c502c31433118b00c14c0e0e520b5aa0b25455e92862a496720a08940a0a84a04a1c281a8388303a034e517b589ff9aca728b549d7949a67133941ec59ffb99e9c5aa25b91253945a91ebd21d38b542b7262a0e52055ac0508805441328414118148c2c50c3014160e52015aa810041502030a204708183082)
private def tr_174 : List Nat × Nat := ([26,41,44,50,76,81,84], 0x7b905055a0d055ee40c156a0705e06707b5890ffcf0c09a504c2ce48302d598249c6082d208471a83883039c511016052063220689862930628883262912184c8c404a2624c59ca1b8c1ac2c5ee5a07b6ac705035071060740619ca8ce25271820b38e7b905055a0d055ee40c156a0705e06707b5890ffcf0c09a548389862930628130b392900b56608ca03351852a28d00c24c0ca61ae28c11494744c3149814c35e518a2c28e38c4a4e3041671d34819c1ed6243ff4d301e162f72d00db5e08b10338bd4516f912c099504c2ce48302d598241c4181ce28880b0290319103194566a30a5451a220c98a448613231012898914c040512506c31433118b3dc828ead0e51ac59ca1b8ce586b0b17b9681edab1c140d41c4181d0186712938c1059c74d206707b5890ffd34c09859c90605ab30407858bdcb4036d7822c40acc504c250517b9682edb12c4415218ac0a40c64525130c5260c5110648612620591880944c48261a1301307714608a4094684a04a1e7252096aa0908805441328414118148c2c50c30041502030a204708183082)
private def tr_175 : List Nat × Nat := ([28,35,41,52,76,82,88], 0x1051491a02291828a28d0a286a2af28c1149474e307ac60ff40c06860065061441dda018122a09099396a41c1fbc810e4862f5a060db503a7183dab2ffa226567183dab47fb34416ad945aa1075e6861c84c4c31498314e30d7316735c6e3466959c5aa35b8d34551929ccb0c50cc462c430991881948c49eb30c174817990986983c1a518abc00d2b07b503067ad052189945aa1075e90a5b42ce307b563ff5ab8301b0729020e6f00c4709939672037371211c8a0e20c0e71415912202903c5eb4147b6a0b490365072d4807ef2452830a20eec0e0167183dab1ffb01c16ad945aa1075e686048a8242640e51831250ffc224562f5a0a3db505a481b272d48383f79221480ca3062441ffa428104a0805803044a8221620d86286620062a03053031b94bdc928eab70e2a8ea8a360a28a34516024a80a24050a506a41010aa09256a5ee62d27dad6992a033945aa4ebca4ce62ce5b8ce5a728b523d7a4386a0b38b543b71438530338b542b726284402a2099420a7b9270d56f0c158d731670dc6b0c118148c2c50c301825cc59c171b0101225ee49c155a410041502030a204708183082)
private def tr_176 : List Nat × Nat := ([26,37,41,56,70,84,88], 0x41a5206ba0100b383d6306f300429819ca2d50b5e98a334a99a266d49876d34d29266716a923d794990522a41010aa09054065150836b2830e416728b543d7a4398a1b3941ac513fe62a24468d844640b331072c10738c35cb418172b8d15065c828a254163144b0c50cc462d251892a28d08c46261064630a9ca2d50f5e0911b392883b70838321b28a841b5a4196a0b272d4806eab54c50d9ca0d6289ff3152184548202154129c1eb18379053033945aa16bd314068983da91833b6828c00ce518358affa3086c533945aa1ebca1c588d8b98b3976789619caa4e3041671d3945aa1ebc122367251076e10731436728c1ac57fcc5408c19c1eb183798020cc0ce2d5243af4c30149520de51822928e9ca2d50f5e0911b392883b708398a1b3941ac513fe62a1308c585106e660a044a80a24a0c321b28a841b5a4180a0aa07251892a02311928c2950c282a3328a841b59418120b20660ef28c1148128d0940943c4c20c8c00c24060a606158d8b98b387675861b82bdc8182ad70e6206c5cc5a0fb3b114e516a89af4494e0d6247bd30708805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_177 : List Nat × Nat := ([14,41,49,50,76,84,88], 0xf59880bc41bccccc41cb061ce3118b9683036d71a2a0cbd4828ab54164bc4c1ee49c39dbd311c166f72c80de5c482b22120d83ce40d6640c239141c4181ce28680b172d0306da81d394543b703286ce5130edc30e0c86ca2d5083af4832d4164f5a900dd56aa2d624a1db8424ab5283868f4a22202c0a40c6440c829193d6a41775416334ac5a9306ce69a524cce2d5247af293056a42a1b28b5420ebca0c09150482c81a904042a825394543b703286ce5130edc30e0c86ca2d5083af4830141540c112a08858831bc2cdee58c1bcbc7056358b398371ac319454a732c31433118b4e2d5247af0b5255a86c9eb5209baad5150462e5a0a2db50586b23331072c10738c448e130724e40e76e249589731693876b5a63382cdee5981bcb8d0d6166f72c60de56382f32178d83ce40d66f0c489529c8c0a40c645251205945aa1075e8861c82ce5130edc90e328284c34c1d86286620062a0305303014480a15c5182292823946a4e3041671c24911240b5220c1c915394546b7146a0f62ce5dcce5a728a896e4490a606728a856e4c508805441328414118148c2c50c30041502030a204708183082)
private def tr_178 : List Nat × Nat := ([25,37,44,50,74,84,88], 0x1a939014d824911240c5ec4883b7245162267183125dea2580c12c59ca0b8d808472af28c51614508e45071060738a0cca95014251b0290319143192562930e4a49a7186bdc818aad70e414891035482021541203c2bdcd52019ebc13167302e30a732c59ca0b8ce59e518a2c0851a4289814818c8a4a50628a4dd80c8aca0c5103bb4830d8462f62462db98388912d49c80a6d24a50628a4dd80c8aca0c5103bb4830d8462f62462db9838091290658899c60c4977a896328ac94614a8a3453091148bca31458514239141c4181ce28c92b149832524d06654a80a53050946943818a40c12c06050550372d0605cae345419598a0984c5a2f62441db82244b5272029b4920444ce2d48c1adc41018258b394171b0108e55e518a2c28a41c4181ce28a80a128d814818c8a190522a41010aa090ce45271820b38e03c2bdcd52019ebc1194064a30a5451a3240c5260c9493403090182981b905044a82d029031903291794628b0a380512028528320c48c815a41821920e1100a882650828330338c1890ef530c118148c2c50c30041502030a204708183082)
private def tr_179 : List Nat × Nat := ([19,38,52,56,73,76,88], 0x9c60b2037906b2338c16306f2b1c280183ca3157901429819c94615b9314289194503159b114351991862930c388313029071c1071ca45c83945539cb4e507a87be28705e35ee50835b3c315414282a128d71441898a19ea28a3451662ce605c614e658b3941719cb098064e62441db98280912938c105a4110e360520e3820e3146acc504c262d130c12498730c50cc40cc564618a4c30e28c48ca160520e3828e3906a4e3041671d38c16406f21a0067283d46df2068ef32c59cc1b8ce686b2235859c60b28f7958e14ca8a6067251856e4c50a254512328a062b362288313029071c10728a367283d43df14382f1af72841ad9e19ee6a907cdde780a3205056a907052ea04551d62ce505c672c2601939891076e60a0244a41981bd452468a2c229128b939891076e00c12c59cc0b8d8080912938c105a4110e360520e3820e29cc9ca45c83945539cb05055c510626286314698a25662826131689860924c384602617130c1248130d0980983b8a20c4c00a24050a506090594503059b204140d41c4181d0188712d3901099c908805441328414118148c2c50c30041502030a204708183082)
private def tr_180 : List Nat × Nat := ([26,37,49,56,70,76,88], 0xc59cc0b8c29ccb167282e33969ca2d51b5e12a333945a936bc9345699835251d74d2d128d8b98b28b6789622c4ce0f5901bcac94e516a8daf095199ca2d49b5e49a2b4cc1a9286ba6969ca2d51b5e12a333945a936bc9345699835251d74d2c128d2870402c01ce516a8daf095199ca2d49b5e49a134cc4c20c8c614330599883960c3a241b38b5440ebd1253945aa16bcd14098904c2cc191255a92061a492835251d7419a56728b546d79a686a33392883b7143a6620e5830e3946c5cc59cbb39cb12256728b544d7a248322328a441b3a418892a44896a483869248241a40e06096032988acc504c262c4289794808c4a49ee51495a882917b948256a8243711939681836d70e0ac6c5cc59c3b3ac319c162e62cc5d9dc698628662306998839608384623230c5261851cc54e61ac59cc0b8ce68320328a441b3a418891338358926f4924261160c4898062c28837330545cc59cbb39cb3905144a82c0895028a80a24050a5071308323003090182981a4e3041671ca4819ca2d5275e5266206c5cc5a0fb3b114e516a47af4474e0d6247bd30708805441328414118148c2c50c345cb41c1b3c4101415ee52015aa810041502030a204708183082)
private def tr_181 : List Nat × Nat := ([26,35,44,52,76,81,88], 0x12520c0b542a8cc1452468a2c6291598a0984c5888332310128989398b39ae306e3233999c5461db861c95198a4c20d9c93444896a481869249e518a2c0e512718941c4181ce28880a40ee49460aadc39492b051491a28b20a45e828c156a0b022162f5a060db620a2f624c2db82244b5240c3492512059ca2a2035d8920c40c5ec4983b7443292667183d46df14680f3207857836206ca0e62d07fdd8881033283968383f78021c0e9ca35271820b38e9290615aa0e425e518a2c18a1a0c98a367151876e1871546586286623168942c5ec4945b744b4e44182d990e524ac1451468a2c728941c4181ce29041a34058bd681836d40e0c40c526106ce88633c0c5ec4985b73cd01264091290603093039290605aa1106646202513122a8c94c058628662316828a28d14580512028528383daa2073e0cf2267858bd8930b6e79a3282ce2a30edc51a224c91225a92061a4922184988164620251312098684c04c1d48202154129c5aa48f5e5261c02ce307a87be407314358a0338c1ed62bfe62a731672dc672d38bdac48ffe60e14c0ce307a85be4c508805441328414158d731670dc6b0c118148c2c50c301825cc59c171b010041502030a204708183082)
private def tr_182 : List Nat × Nat := ([26,37,44,56,74,81,84], 0x6a4838680906b5240c3440c649191880944c4a717b5860ffc01e660f72900cf5e0a4f0b28b4e60eb720c5699835251d74d2c649529ccb0c50cc462d3941ee523fd93e0c10a0a15071060740629c4bca314585144189814838e0838e51ac59ca0b8ce5a51831672ff61a07651831662ff7034c59cc5b8ce68522a2395794628b0a29512aa3155146c1ee51419ea8b1c625071060738a8202c1ee52019ec1141ed524b9f06695324ab0c50cc462c3515814838e0a39050a8388303a031c834871328b4e406b672428918bd891076e88a9244ca2d49c1adc9335241c3404835a92061a2061248c5ec4883b72450222620e717b5860ffcd34079903c2bc1b5241c3404835a92061a2061248b5491069e48a0344b418182580e7183dac57fd15436291a82c1ed52479f28719494ca03351852a28d00c24c0d0522e414112a0b35241c3404835a92061a2063248c8c404a26245301618a1988c58050a507149832524d35240c3419244c40b231012898945261c94934130d0980983a4e3041671d34819c60f6b13ff4d34e4a412d54128c1ac48f7a60e9c94815ab21422015104ca10506006306b121dea018230291858a18604c2ce4e5a01bacc10041502030a204708183082)
private def tr_183 : List Nat × Nat := ([13,38,44,56,81,82,88], 0x9c48305b2066067249036d4c315245ee49455724b0623651390369c43148160520e382920244a4e30416904238d1106bca31458314128d71441898a18e512c59ca0b8ce59ee6a502cbc2250912267283124de92490c22e62d072ecec443415814838e0a38c72a6291598a0984c5a26202513129c48305b2066067249036d4c32c8167182c83de5648311b28a9070eaf10c351d1a82c1ed50c19ea874e24182d90311b289c81b4e219640b38c16406f2b24f724a1ab8124ab8a20c4c515029071c012910946943ce49206da20604c2cc1bdc9106ae48a03c2bc1ca2a41c3ab838859c60b30f7988e1a8e8d4160f50c55e287020641013006158d73168387675861c90ce4920eda90e39869c625271820b38e2310ce506249bd30921245a941c147a514e24182d90311b289c81b4e219640b38c16406f2b24e62d070eceb0c19819c9260db530c46219ca0c4937a6124248bdcd4a0597a511a0067283126dea068093204894830182981a083548202154129398a1077600c5205055030304b01b8a20c4c00a24050a5060909944e405a7204239141c4181ce28680ad40c106a074a2c59cdb99cd08805441328414118148c2c50c30041502030a204708183082)
private def tr_184 : List Nat × Nat := ([14,37,49,56,76,82,88], 0x1331072c0220d89862930628261b2310329183448162d624a1dba218912b38a8c4b72248cd2b3945aa36bcd349519324ace49312da49a2988acc504c262cf2901189493dca292b50ce22629191881948c4a707ac83de40ac8856358b398371ac319e364f62ce6dcde686733130c5261871c625071060738a9c1eb20f7902b22158d62ce60dc6b0c678d93d8b39b7379a19ccccc41cb061ce3117b948256ae2414114070906903b968302e571a2a0cb0c50cc462d27b1672ee60e454672b029071c14720a45ee52095aa0919c45cb418172b8d4cc41cb0624141941c4181d0186712220d89862930628261a60e05152839c1eb20f7902b22158d62ce60dc6b0c678d93d8b39b7379a19ccccc41cb061c120d91881948818a622f29011894918a0586286623160182981ce0f5947bc8158d62ce60dc6b0c19959c9240db530c5205794808c4a48cf1b27b16736e6f3433991982c4c3149861c718941c4181ce28a80a128d0940943ce49312da04932231130b720a2895059e52023104522228128b49c6082ce384922d48830724529206728b549d7949a728b523d7a4384402a2099420a08c0a461628619ee52015aa810041502030a204708183082)
private def tr_185 : List Nat × Nat := ([22,37,42,56,73,84,88], 0x18b394371912858bd8b3976b89631cab167306e339a1ac2c5cb40c1b6ac719c35cb418172b8d110360520e3820e2a0c98a35662826131689860924c3a72828a4df01c8ac0a41c7051cc20d9c1ec2937a612328ab0c50cc462d12859c60f62cbfdc4b22656728a902d76688131338c16306f330538c1ec597fb0332a189583ca40d7450d383d890ef530c08058039ca305a87fec8712226240b39460b513fd89212c8c9cb5205baac5056a42b1ac59cc1b8d6190f2317b968383ef7a233c0c5ec59cdb5bcd28e65aa41c14ba8f4e514187ae8430d9ca0d6189ff18916686707b0a4dea659e83287918bdcb41c1f7bd119e067183d8b37f6f3478199c60f624ffdc0f0a6767250c56e4c5354838a9738a328eb167306e339a52c2c9cb5201baad50d844881a41899c9441db841c190d0c80c9a6106d6906034cb41c94614a8a3403093034148b905044a82d172d0306da19c35cb418172b8d056358b398371ac3110360520e3820e19cc98a36261824930e2a0c94c05862866231649c6082ce38a902f49431524b20a45c828a25416014480a14a0e4a3125404623251852a18505464c1d48202154120c54854342a02d50830b2834e0f6247bd3070880544132841517b1270ed710c118148c2c50c30041502030a204708183082)
private def tr_186 : List Nat × Nat := ([25,37,42,50,76,84,88], 0x941cc5a0ffb838211b10c5cb40c1b6a070e476728a876e48719c34ca1b130c52618734c266d31016cb4d4e0f6aca3fee03a2f62462db9838310317b1220edd10cf31123c4ce0f6ace4fede49ec4983753cd056358b398371ac305a54a60b029031914325645252244896a4e40536924728d49c6082ce3a6d30c16c8269989862930c29461ad52060a75438881aa41010aa094e0f6ace4fec4ac8c1e9206ba49213c8c5ec48c5b73c5118365062881dd9848120b28b9ab403fd9028bd891076e08f1307a481ae9e48a923029031914918a15ec49837518329e667183d8a4ffcf5408c10442c41ce0f6ace0fee00a5062881dd81b08c5ec48c5b730702416517356807fb20418818bd891076e88603c4bc1818a40a0aa06048948372d0605cae34c59cc0b8d808a932541929ccacc504c262cd52060a742206a904042a824650d89862930c38ca0203093039c1ec59cbfd9cb4e0f624bbd24b22655c8282254166a4e405361524605206322922a40bd250c5492c028528320c48c815a41821920e6b04ce0f6b127fedac96a4b383d8b49ffb5a614ce88e45071060738a945cd5a91fead54d016728b548d7668a728a8d6e28d4e5150adc98a945aa40b5d68a1100a8826508283303383d890ef530d07b5270e76d0c118148c2c50c30041502030a204708183082)
private def tr_187 : List Nat × Nat := ([22,37,41,56,76,82,88], 0x814838e03146988362618a4c30e38c4a4e3041671d029071c0628d3106c4c3149861d3924c3b68224cce4920eda4922986c0a41c7051c290d11068c5ca2d4883af4850122520c861323103291894a2d4883af039099c9261db521ca4999c5461db8a34048949c6082d208471b130c5260c510c266620e583122986c0a41c7051c120d2074148b905144a82d130c5260530d28c4bca3045251c53091140945a0e20c0e714f62d2736d611e66707ac83de5e484b4a25917316838b6758a0ac6b167286e358651ccb54838a9751e19ca8ce25271820b38e2310918267283124de984849222481945a91075e48a1c84ce4930eda90e524cce2a30edc51a814838e0a38441b130c5260c538c35cb418172b8d11064c522430991881948c49ee40c156b8720814281a80ec31433118b4e2a30edc02a32130d3079c1eb1837902b1ac59cc1b8d6194732d520e0a5d478d00339418936f503466819ca2d49b5e69a524cce2a30edc51a2986bca3045251c6281618a1988c58060a606f28c1148128d0940943a904042a82419819ca2d4875e9860a8685405aa106165069ca2d5275e5261100a882650828230291858a1860442c5ee5a01b6c410041502030a204708183082)
private def tr_188 : List Nat × Nat := ([22,37,42,56,76,81,88], 0x1130c5260430d20c4c0a41c7041c128d62ce50dc650c6395598a0984c58861323101289893167286e30672b029071c14720a15071060740619c4888362618a4c18a3986a4e3041671ce598a2b941b8cc5cb40c5b6b87116348b13262ce406e6b25130c526187106260520e3820e394488e45071060738a2a0284a358628662286398ab167282e33964308b1035cc5a0e0d9d88a716a926d781b4cce2a30edc30e3a8cb5483829751e62ce50dc618e5586286623169c60a28f7c0312a15150946943a2656728a900d76688310317b1220edd10c478983daa4933e7925a48ce505901bcac944c3149810c348313029071c10704a360f29035d1434e505989bc989256460f49035d24909e460f6a441cf9e28103208090402c01b167286e30c72ac31433118b0ca160520e3828e090690399ea6716a926d794680d32d06060960314c0ce2d5245af4c53d89306ea79a024c8122520c06126068291720a08950598b39437186395618a1988c58050a506c59cc1b8ce6a7151876e015190986983ce2d5247af3472904042a824b5257b1693876b5a652c2c9cb5201baad5054342a02d50830b2834e0f6247bd30708805441328414118148c2c50c30041502030a204708183082)
private def tr_189 : List Nat × Nat := ([28,38,49,56,73,76,82], 0x598a0984218accc40ca4624330589860924c39ea41415a87515720e5054e72cf72907066ea3c44155208085504a7149c81d6c5a48c58b49c1b5ad314e458b3941719cb4dec59cdb98379919ccc8c3149861c718941c4181ce28680b28a060b350398b398b718439921cace293903ad9c9092464e62441db9228120b206060960383ca30572f1d183d6406f2b2458912c42c60f5941bcc4b3dca41c99b86411945061d9a834e30d839a920f3e70e3388b986106e671a29c8b907282a73960a0a8503507106074061a8eb5441c38a1c33891106c1a518abc18a0b4ac1cd50839f343118267062481de9848c9233831260ef4934081904048201600d271820b38e9398928b6e0892b38a4e40eb6924239141c4181ce28680b28a060b35038322a1901939891076e9060304cdec59c1b9b010a606726a922d7a628b12258858c1eb283798961400c1cd52459f40501494091290605055039c1893077a089333831240ef492408190402c1e5182b98020bc6cdec3903b9bc314e458b3941719cb098444c02e61841b998280e32e06431599881948c4806120305303290284a35c5106262862144bca40462524e28831300289014294188805441328414118148c2c50c30041502030a204708183082)
private def tr_190 : List Nat × Nat := ([13,35,52,56,76,82,88], 0x49ee62d07fdc1c90ce4920eda90e1bcea4e3041671c46219ca0c4937a6124248b5283828f4a29c5461db815434a61b029071c14715464c522c31433118b48c40ca4624b418a2b9422c4c9cb3901b9ac91640650624a1dea458092ab31413094119c45cc598b71b8d11054862b029071c14928a35aa20c14ea87020160f6a880cf6008cd2316a0c2b35a688832430999883960c48261a60f029071c082914146b905106a74162384c9cb3901b9b890a4065183d420ffd21408090402ce0b20c1bcc01122142b2240f029071c082914146b905106a74162384c9cb3901b9b890a406728a922d7a4292b23392481b6924a240b3945490ebd10cb525941cc5a4ffdad30a0767183d42df20281312098598391881948298894c1566282613162902c0a41c70524128d0940943b5283868f089433924c4b692488d0b231032910334c460f6a880cf5a4a2d418566b4d410660f6a900cf6088d00339418936f50340499018480c14c0d2f0204894834106a904042a824f51451a28b1ca24472283883039c50de167183dab1ffaf1c34056a0608350398a0339460f62bfe62a5a82ce307b56aff56aa728c1ec4ffcf4ce62ce5b8ce5a7183d44df22484402a2099420a0ac6b98b386e358608c0a461628619cc59c171b010041502030a204708183082)
private def tr_191 : List Nat × Nat := ([28,38,44,56,73,81,82], 0x40a41c7018a44c51ab31413098b18836462025131289860924c3a5120c16c858919460b283798960c8a8643672390369c8318e4666206523122902c0a41c70524220d794628b0628251ae2883131434965202f106b2317ad0306dab1c17817b9aa1073e7860c8ace47206d390631c8ccc40ca46243205814838e0838ad0b07b4a3af1a58251ac314331143050350710607406398a94e258b3941719cb4a3058c1bc8158d62ce50dc6b0c3285814838e0a38472a83883039c520834680b28b50306ba81c190d9c8e40da720c639199881948c49ee49435703285814838e0a38492af72441ab92288f0a120d20762ce50dc60ca160520e3828e11caa0e20c0e714820d1a02ca2d4187aea070d6165182c60de5638321b391c81b4e4188832639199881948c49e40af735420e7cf0c06990342b41a904042a824f724a1ab8124abdc9106ae48a23c2ccc40ca440c3285814838e0a38e622720d9c8e405a672429819b98a1077698a49c6082ce380c52a4815037186b986106e671a0304b0188a44a2c0612030530371441898014480a14a0e0f73549cf949a7262ce6dcce6a0f6a895e3c941ee6a479f3870d4160f6a875e2870a0060f6a855e40508805441328414118148c2c50c30041502030a204708183082)
private def tr_192 : List Nat × Nat := ([22,37,50,56,73,76,88], 0x9c4c405b20a2465140c566c451103466224189814838e0838c51ab31413098b44c3049261cf734e40e6e0dc446e0b28b9681edae1c158d62ce60dc6b0c339949c6082ce3a7182c80de43400ce305989bcc0d0d6465172d03db56388e1af73544066ee2538c16406f20d6467182c60de5638d003383d8936f503407997839c60b2037906b2338c16306f2b1c68019c1ec49b7a81a1bccce0f6247bd3c711836707b0a4de9848332b3935260ebd30c0699683024ca418a2465140c566c450cc464618a4c30e2206906260520e3820e11c8a0e20c0e71454050946bca40c6450d28a0c3b342a0c94c3586286623162a068ca160520e3828e090690380c24060a6068291720a089505a7182c60de40c00c1e9286ba806024aa4e30416904258d11c6ca2818acd18a945cb40b6d58a2444ce24182d98922a06c0a41c7051c83883039c511014241af29031910320a45c828a25416014480a14a0dcc5a0e2d9c1ac4ca2e5a07b6ac705c35ee69c41cddc186f1307a483ae9e38281a8388303a030ce25271820b38e231091826707b124de9848492224819c9a91075e48a1106ce4a18adc18a04c48261660d48202154120a8685405aa106165061100a882650828230291858a1860482ca2e5a01b6c810041502030a204708183082)
private def tr_193 : List Nat × Nat := ([14,35,52,56,76,81,88], 0x44c3149810c348313029071c10718a4566282613162184c8c404a2624e49460aac524abd451468a2d32899c54315b9314670d7316735c6e34339989862930c3a4f72d0717ee11c264e61c81dcdc48a723029071c1490e4246712220d18b9c165183799961c82ce5058c1bcc87116267282c80de5649ee520e2cdc2384c9cc3903b9b89164165183d682ffb22c18219c1892077a806618a1988a18ce52e62cc5b8dc69462b38a8c2b71468aa3af51451a28b12254882a53912144c0a41c705248388303a030ce24441b38a862b70628131209859830184981c4c3149810c348313029071c10718a448613231012898914c0586286623160142941c9cc3903b9839059ca0b30f7990e0c0cc1ed51039f40319a462d49876734d292667151876e28d19c45cc598b71b8d14e44862b029071c149088362618a4c18a2184c8c404a2624130d0980983ce505901bc829819c54315b9314718941c4181ce282b22440520783daa1073e0101208058034308a904042a82527b98b41ff76221bce9ca35271820b38e9c5aa48f5e5261bc2ce307a87be3c7092444902d488307245314358a0338c1ed62bfe62a5a82ce5183d6aff56a9cc59cb719cb4e307a89be4494e306b123ff98384402a2099420a0ac6b98b386e358608c0a461628619cc59c171b010041502030a204708183082)
private def tr_194 : List Nat × Nat := ([14,37,50,56,76,81,88], 0x1e5206321050a82056a5070d1e80c54a183d25257492c82915208085504a7282c83de40ac8856358b394371ac3164364f62ce5dce458672b029071c14704835e5206322064142b5283868f4062a50c1e9292ba4963148acc504c262d231012898941e920eba1841b383d891ef4c1c678d93d8b39b7379a19ccc4c3149861c718941c4181ce28a80ac31433114320c56728a906d75068b343383d892ef532c84956a507051e94507a483ae86106ce0f6247bd30719e364f62ce6dcde68673316a4c3b38c38a933383d892ef492c89959ca2a41b5d9a22a0cb0c50cc462d07a483ae86106ce0f6247bd30719e364f62ce6dcde686733130c5261871c625071060738a2a0294381a65a0c0a3203093039ca0b20f7902b22158d62ce50dc6b0c590d93d8b3977391619cac0a41c7051c120d794818c8818c523231012898914c0586286623160142941ce0628ef80e51ae62ce516ce72c09959ca0b3037998222c4c9cb4101baac919c45cb418172b8d2cc504c250418190c00c1e9206ba8062a0890c55e5206322920a0ca0a15071060740619c4c4c3149831443093102c8c404a2624130d0980983a81b905144a82d07a4a4ae8124a88a44a2d271820b38e2304ce0f6249bd309092444902d48830724508805441328414118148c2c50c30041502030a204708183082)
private def tr_195 : List Nat × Nat := ([13,42,50,52,76,81,88], 0x127ace406e6056464f62ce1dcd618720b3945a306bb21c278183d420d6cf1507a881ad8818100b28c1ab403fd8020282ca2d5201aea814e44182d90241b07a881ad8818700b39460d58ffd80e52c6ce516a87aea87064364f62ce1dce419cc498375047197b9240d74e245499724a38a9258c51b130c52618748626728c1ab1ffb21c180d83d440d6d00cb4915902ce506ac80ff564a6f731693ff6b4c299d9c54615b931466919ca2d51b5d69a2a8cc1452468a2c6291598a0984c588613231012898945cc3083b70471991cc40da6624f72481ae9c4a4e13393dcc59ffb93a5a48cdee62d27fed698533b38c1ab18bfd98a1c82ce5183563ff6438301b07a881ada0188b12b20593d67203735920304c9ec59c1b9b0119e064f62ce6dcde686733130c5261871c625271820b38e8a4c20d9c01264091290603093030ac6ac3ce44182d90321b27b1670ee720c458593d672037359213c0c1ea106b678a0906c1ea206b62060402c01ce516a87ae8190d93d8b3877390652c28543541e726a880d743348c8c404a26253945aa36bad3455192980b0c50cc462c5501828a28d1458051202852839ca306ac7fe8180d83d440d6d00ca58d1a82ce516a87aea870a4362618a4c18a2184988164620251312098684c04c1c110b106239141c4181ce2a518356a47fab5534059ca2d5235d9a2945aa40b5d90a1100a882650828330337b9890ef530c118148c2c50c30041502030a204708183082)
private def tr_196 : List Nat × Nat := ([25,37,44,56,70,82,88], 0xc59cc0b8c29ccb167282e33961300c5ec4883b7305112267283124de92490c22a41010aa0901e15ee6a900cf5e098b3981718539962ce505c672d23103290231189841918c2a060b3835661ef3034569983dcd2833d6969ca0c4877a80604c2ce0d58c1bccc14e51524daf055252a4cca0c4943bd24b0a455e518a2c28a3142c4c20c8c60c55195146c1ee6a8b9ea8b19a55a613369860b65a6a0f50c55e287066067283121dea618101208058030ac6c5cc59c3b3ac338c346e0af72062ab5c39881b17b12316dcc1c17818bd891076e7862244b5272029b49219c8a4e3041671d2831250ef419256728a926d79268522af28c51614518a1626106463062a8ca8a360f73545cf5458cd2ad3099b4c305b2d3507a862af1438101208059c1ab183798020ac6c5cc59c3b3ac338c346e0af72062ab5c39881b17b12316dcc1c19819ca2a4875e98602928122520c0c12c06488d945440dad12528a841b5a4280a0aa06e5a0c0b95c68a832b31413098b44c20c8c00c24060a606e414112a0b4e0d58c1bc819819ca2a4875e9861400c1ea28abc80a0292814540a0af73548067aa0417818bd892876e7860ac6c5cc59c3b3ac30dc15ee40c556b8701255271820b4822a0694e35e518a2c28e8b98b39767396720a2895058112a0289014294190624640ad20c10c90745cc5a0fb3b113dcd52059eb4508805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_197 : List Nat × Nat := ([22,37,41,56,74,84,88], 0x3167306e30a732c59ca1b8ce594b0b272d4806eab54c59cc1b8c29ccb167286e33961ac2ce0f58c1bcac73167306e30a732c59ca1b8ce59e939415583395794608a4a3a0f728a4cf41b88bdc8182ad70e2206ce0f5907bc90709e460f728a2cf5e28ca2b251852a28d41ee51459e867897acc305d2f34d30d6a923153cd1d269881b59a68ca4a6515928c49514684622617383d641ef219e462f62ce6dade694733251852a28d10c266620e583127186bdc8182ad70e0a06a0e20c0e80cd520e2a5d4786712220d18b9c1eb20f7902f22120d20772d0605cae3454194148b905144a82c028928349c6082ce3a0f728a4cf41b88bdc8182ad70e2206ce0f5907bc90709e460f728a2cf5e2a2a2b3945aa26bd1548291720a289505a25122891945a91075e88a0492a41ad2244b23272d4816eab1415a90ac6ac38202600e7183124de81b08ce2920eda20e4248bdc941c197a5119c95cb418172b8d15065c828a2541689448a246728b441d7a22a49033945a90ebd24c098904c2cc18241640e2c49437544b1925586286623168a4c192926a4a3125404623251852a18505464c1de939415583395794608a4a38c92a6281618a1988c59271820b38e3240c5260c949340305303794608a4094684a04a1d48202154120bd4854342a02d50830b28345ec5a4fb5ad34e306247bd3070880544132841517b1270ed6f0c118148c2c50c30041502030a204708183082)
private def tr_198 : List Nat × Nat := ([26,37,41,50,76,84,88], 0x3905144a1105485130290319149208154820215412939682037506e23331072c10725645282293116a4e40536924f72507065e94467259b5261db49345699835250d74d2d24952c80ca0e62ce5fde45a272317b98b397ef89e72d0605cae345419720a2895058112a028962ce505c65046395618a1988c59e60af59860ba5e682b1b28398b387f75867b1693836b5a61c8e8e4167289876e4871cc358b3981719cd24e3041671ca6019ca306b15ff3154e5183589ffa498118307b5270677005272d0406ea256462f731692fdeb4c672572d0605cae3536a4c3b692686e23331072c10715a64a8325311618a1988c5a4e5a904dd41b88ccc41cb041c231189862930c284b22b1899396a40b7558a1ad4bd66182e958e0bcc983c1a9286ba6962a08b905144a82c4895224a90a2605206322926a4818692498b3983718539962ce50dc672c458593968203755923388b968302e571a2a0cb905044a82c9281835250d7492c66959b5261db4d34c31433118b11264860b331072c18935241c3492414110906903a6406728b549d7a499461b38b5491ebca1c05254839ca2a1db8194367289876e18706436516a841d7a4180d12d060505503720a2894220a90a2605206322924102a904042a8246501303720a08940a0a84a04a1c6e0af72060ab5c38281a8388303a034ce26707b5893ff733d394546b7146a728a896e4494e5150adc98a1100a88265082a0f6a4e1cede18230291858a1860442c5ee5a01b6c410041502030a204708183082)
private def tr_199 : List Nat × Nat := ([19,42,44,56,76,81,84], 0x1029071c0628d3106c5eb4187b6987056358b398371ac311e660f51495e3c919454c522b31413098b4d4614a8a34441921cc90c2646202513127b98b3945f792709939ac5a4ffdc9d296960f72923cf9498ce52e624c1ba9c68b24b26b1672ee722c33951944c1ea28ebc28e334a99454a932c31433118b39250c5492cc59cc5b8c518ac1ea28ebc51621cac0a41c70524128d2879c5eb5205fead5116265059060de5648521b130c5260c534c360e6a460ceda3a2e61841db80442c5eb40c1b6c4119e062f730c2db9e680e32070970323cec1ea20ebc7923a869c835271820b38e8a4c20d9c022162f5a060db6208cf0317b12616dcf3404990244a41856358b398371ac349ac59cdb9b4d28e65aa41c14ba8f194066a30a5451a0184981c60f73149ff85a92ce4d62d48fdd6a86c5338c1ea1ef8a1c798d9c9ac5a0ffbccf11886507358b27f6c249591939ac5a4ffdad30a4e62f73122db9c288913072483ae9248ce526711731260dd4e3459259358b3977391619cac0a41c7051c66959358b39b7369a9a8c2951468873262912184c8c404a262454992980b0c50cc462c720d49c6082ce38a902e49431524b00a14a0e728bd6837fa064f42f3317b9890edcf0c08858a0c3059b1053935440eaf20c09859c90605ab30465059c94835aaa341419098684c04c1d040a140d41c4181d0188712d3901099c94e4a412d54128bdcc48f6e60e9c94815ab21428019c60f50b7c80a1100a882650828230291858a1860304c9ac59c1b9b010041502030a204708183082)
private def tr_200 : List Nat × Nat := ([22,41,49,56,74,76,84], 0x1ea41415a865159a8c4951468a622b31413098b11055e52023129262ce60dc614e658b3943719cb296166f5a900dd56a98b3983718539962ce50dc672d37ad482eea194566a3125451a1188c8c3149861434152986c0a41c7051c718941c4181ce29041a3405939681836d40e7acc405e2096464e5a062db5628881b029071c10738c462e62ce6dadc686f3233993146c8c3149861d029071c0828d4106c9cb40c5b6a0711625eb310178ac925e660f724e0cede98503b39414516f901537ad482eea82c65159a8c4951468462261683883039c54d4624a808c466a30a5430a2a8ccdeb5149baa8b096464e5a062db5628281a80f37ad4526ea194566a3125451a7188b966182e971a12c8cdeb5205baac514c360520e3828e1bc48883462e0f70c15cbc74d4624a808c466a30a5430a2a8cce505145be28b0202600c122b20707b8a4ae5c4a6f5a905dd4328acd4624a8a3444152988949cdeb520bba865159a8c4951468882a531183dc52572524271170b0ad48563561d271820b38e9a8c49501188cd4614a861495199c9aa48b5e52604d28122520c132b306c31433118b45260c94935351892a023119a8c2950c282a3260e0289283724e505560ce55c51822928e324a98a05862866231649c6082ce38c903149832524d00c14c0dc5182290251a1281287520808550482a02d50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_201 : List Nat × Nat := ([26,38,52,56,73,76,81], 0x814838e0314898a3566282613163106ccc404a2625130c12498730c50cc40cc564618a4c30e28c4c0a41c7051c229171441898a2a7169c81d6c29c8b167282e33961300c9cc4883b730502416728a900d76408b15258912c42c565182e98962cc2cdeb4141baccb296366f5a900dd56a8882aa41010aa094e3062ce0fec140e8a0060f73542cfa0280d1338b4e406b6d04289194506159b114341991862930c38e31283883039c50d0165140c166a07064064e62441dba4188c13362ce406e6c2495918b1693836b5a649c6082ce3a4618a4c0e61a71899c5a71835b38e74c6cdee5a907fde6e8cf3b3941eb51bfd79a62ce60dc673483883039c522066080b3941eb523fd8221ad48d6162b28c174ac74a2830acd41a244a922267169c80d6e2484d02d52441a79a2a0e6a921cfa0180a4a906551d29c8b167282e339653008146540e50735891ffce1ca60d83d441d78a1c178d0bc0bdca106b67862a82bd451468a2c42892902c0a41c70524128d2876a483869249ea2923404522f51451a145054558628662286398ac58b49cdb59cd012662c5a4e0dad2088b4b38c16406f2b24c59ca0b8ce584c032731220edcc14289194503159b1141801941cd6243ff403024165140c166c811103548202154120a80bdca106b65061bc2c1ee6a879f3c735240c34924c50d941cd6247ff30711c348312320520f6a4838680906b5240c3440c249148b018480c14c0dc510626005120285283941ee6b15ff31541ee6a899f38908805441328414118148c2c50c30041502030a204708183082)
private def tr_202 : List Nat × Nat := ([28,37,50,56,73,76,82], 0x40a41c7018a44c41b33103291892c8166f59c80dcd64853033935420ebd314b6859460e6ac7feb5719c365172d06db5c68a832628d598a0984c5a261824930e945061d9a15064a61ac31433118b15034650b029071c14720a4548202154128b16939b6b08933331032918911695640b37ace406e6b2507a4a3ae8224ac0a41c70524128d618a1988a19062b28b96836da83437199460e6ac7feb8705ab6726a841d79a18131330707a483ae9248cf1a339991862930c38e312938c1059c74e3062d26fec3c0cc58b49cdb59cd4e0f62d27fee0788b4b37ace406e6b2429819c9aa48b5e98a83daa4933e49202928126520d40e662065206623230c52618710624640a41f3310329033111902c1e920eba20e33c6c8c3149861c718949c6082ce384922248148b0184981b5441c3808835aa18a1c18a0a86a8388e45071060738a945061d9a38c365172d06db5c68a832c31433118b4a2e5a07b6b8720a14281a80f07a483ae80906ccc40ca440c54912988c1aa292bc292334ace4d4983af34d2da1651839ab1ffad5c95152a4cc1e928eba4963386ca2e5a0db6b8d15064c51ab31413098b19e36261824930e9ca0f6a93ff293024f5e602f06e414112a0b4527302cb06732938c1059c715264a90307a4a3ae9258cf1a628d89860924c38a602c31433118b00a14a0e6f6183793cd44c3049204c34260260e22015104ca105056366f62ce1dcd618230291858a1860482ca2e5a01b6c810041502030a204708183082)
private def tr_203 : List Nat × Nat := ([13,41,52,56,74,82,84], 0x7b9aa4033d02e5215019c9440daca0ce9859bdcd5a01fecdd4d4624a808c466a30a5430a2a8cacc504c262cd51060a745a86ce0f6ad44ff56a98d2317358b41fef6b22450ca29206da8924248b5283828f4a2918819484988c5260c94934d51060a745a86ce0f6ad44ff56a8ad23029071c14948a36727b1682fef22c3921944c41db521c93118a4c3929268261a60e79959c9472035799e93d85107760122a090990373505155ad2d28a481b6924a282a88918b9ab41c1f7c51162062c49437544b0125520ca0c8c42460993167207736122a8ebd451468a2c728962ce50dc672c35859c1cd58c1feac7096466f7356817fab1419b90cc6ce4a206d69867282bdcd52059eb9511c260e20c15cb892083548202154129a8c49501188cd4614a86145519598a0984c594502f51451a28b1ca258b3943719cb0d616707356307fab1c19b90cc6ce4a206d69860282a81b8a3045204a34250250e07857838388305722083548202154121388bdcd52059eb8505ca42a03392881b59418130b307071060ae40b888483481e707356307fa29635aa20c14ea874e0f6ad44ff56a8cd2337b9ab41bfd69a12c8cdee6ad02ff56280f3337b9ab403fd78291881948c483372198d0cc0ce4a206d6986538cb9415ee6a902cf5ca88e12e205838830572e24820d520808550492832d4a0e0a3d288ca03351852a28d19206293064a49a018480c14c0c472283883039c50d015a81820d40e1100a882650828300328c1890ef500d1731270ed6e0c118148c2c50c30041502030a204708183082)
private def tr_204 : List Nat × Nat := ([26,37,38,56,73,84,88], 0x18b39837185399598a0984c58660b130c1249874e4a18adc0f21b27b96a41ff791e4ad4c1ed52479f29311e367283daa27fcf2409bd04c4ce2d48c1adcc1458b49c1b5ad324e3041671d39454806ba062a6726a881d79418b20b28c1cb283fd9160c4ace2d49c3adc4316684b33b382ca406f332ce9859ca3072c1fecdd4e3062d25fec924ace505149be48b05456726a881d79418720b392862b72438f32b38c1ac49ffb99e340ece3062d26fee068312b162d270ed710ca5a583daa48f3e5269ca0f6b13ff49311e367283daa27fcf2409bd04c48261660e4e5a900dd56aa0a28c55e015159c9aa2075e5063c04ce306b127fee078b33a59859c165203799967cc0ce507b589ffa6f8124a0905903941ed6103ff0379183daa48f3e78e5a92c9cb5201baad526406507b5890ffd24c39059c94315b921c79899c5a938f5b99e31c6ce0628ef830e9c60c5a4dfdad306656706b121dea61810320805803024ca41ce505149be115159ca3072d5fec551e4564f72d483fef23c95a98b1693876b5a62c42ce305941bcc4b066e4330336a4c1b6a618d00338358936f503479959c5a938f5b99e31c6cda930eda30e524cb54918a9e526034c81a25a0c4c02f61841b99828ca3a731562ce60dc6734359120c48c8160520e3820e6286ce506b144ff98a8891338358926f492486114148a904042a8246501928c29514680f32030901829818d6162e5a060db56382e1af720e1a9dc18a80a128d0940bca20c4c50ce414512a0b31035ee62d07d9d888e512f731672ece72d3835891ef4c1cf720e2a9ce284402a2099420a08c0a461628619ee41c153bc10041502030a204708183082)
private def tr_205 : List Nat × Nat := ([28,37,38,56,74,81,88], 0x12520c2b544a8cc1ed52499f2930de467183da91ffcf1c09bd9ca0b203799824c84ce5183169fee4984b4b17b1220edc91418019c60c4877a80674c2ce5073544ff66e8ce22e5a0c0b95c684b22f7316516ceb14060962ce605c6c0448899c60c4937a8921b08c0a41c7041c64918a4c1929268a8325399314894c1566282613162184c8c404a262528b528383df0a94338312526f492c48a14148a907206974123340cdaa30adc69a1492c9cb5205bac85256a52a32d52481a79498ad3a5685834a31578d2d38b52316bc91448899c60c4937a8925a48c58b49c1b5ad32c8158b398371ac31e656728b16737f733d03993c04ca3062ce0fee078131339460c583fb9829ca3062cffd8681d9ca2c59cdfd9cd166767059460de665a516a5070fbe164167282ca3de6458ad3a5685835452578d2c95152a50ce0c4949bd24b1e656728c18b3ff733c281d9c60f6a85ff4053e4364f72d483fef27c08a99396a403755024ad4ce5183169fed698524b2520c2b5642a0833073503067b04466819b54615b8d34951983daa4933e5262450ce306249bd44909246716a462d792286f2338c1ed48ffe78e04de8262660c8b1b029071c10720a454839034ba0940a41c7004a44241a40e088988322c4c98b3901b9ac9098444c02f61841b998286a3a35056a862871438e312938c1059c719206293064a49a340081e64061203053030b86bdc8386a77062a0284a342502f2883131433905144a82cc40d7b98b41f676229ca3062cdfdc0d1ca25ee62ce5d9ce5a7183123de98384722f720e2a9ce284402a2099420a08c0a461628619ee41c153bc10041502030a204708183082)
private def tr_206 : List Nat × Nat := ([28,37,41,56,74,82,84], 0x26d30c56e121899ca2d30f5e90e7186c1ee68c19eb8705a05aa49034f3434e516985af4853968302e571a2b4cc1aa292bc696328a95064c522c31433118b122265149036d449194966a30a5451a324890c2646206523128a4c1929269aa20e1c0441ad50c50e0c52d4366e5a900dd56a9aa48834f066859ca2d3135e69a4988ca29206da4922c48c0a41c70524e20d9b96a413757126208c98b3903b9b09398b41c3b3b110dc160f73460cf5c39691225919b96a40b7558a3292cd4614a8a3435a96a862871438e612239138c4a0e20c0e715040583dcd4033d8226a9220d3c194966a3125451a4988912265149036d249162460d51495e14901a540d0ad06728d49c6082ce3a6e5a902dd41ad4b5441c38a1c35891106cda618adc18a3984a0e20c0e715040583dcd4033d8220b4c85a05aa48834f34301494091290605155038bd8b3176b896598a0984a08e62ac59ca1b8ce586b0af59860ba563a2f62ce6dace6a2930e4a49a0bcc84c34c1dc828a254169b4c315b815a660d51495e34b14c34a612b31413098b0d455aa18a1c50e28c4bca3045251c22911140945866367251036b4c335441c3808835aa18a1c18a0a86a83bd27282ab0672af28c11494719254c502c31433118b24e3041671c64818a4c1929268060a606f28c1148128d0940943b5441c3808835aa18a1c18a0a86ce4a206d650604c2cc1c1e4182b902f22120d2078bd8b49f6b5a61100a882650828300328c1890ef500d17b1270ed6f0c118148c2c50c30041502030a204708183082)
private def tr_207 : List Nat × Nat := ([14,37,42,56,81,84,88], 0x27130c16c903019c60b30f7981a52c6a8c36728a903d75438311b162ce40ee710c790d945cc59c9fbc8f06686707b121dea618100b38c16406f3004d5916a9240d3cd24f7358b387ef6ae1b888dc15ee6a062cbdc388f4247899c1ec4937a7921b088ce460520e3820e3946b167286e33965a92bd8b49c3b5ad34e0f6249bd0361183d241d7441c679189880944c4a707b58a4ffc0d8a60f6a923cf94396a4b383d69183fb5a69c1ed6293ff0362983daa48f3e50e5a92ce3062d26fed6981033006678130333d4bd89306ea79a2a4cb0c50cc462d28b987207f710c2328b98b41ff76221c8ece4618adc90e3cc4ce293901adccf0e2167130c16cc4708e45ee69c41cbce28ce23131012898919c165172d06dd5c682832130d0980983ce0f6249bd0361183d241d7441c279178b0ac6ac3b167306e30a732c59ca1b8ce59862866231652c2a8c1541d8b3983718539962ce50dc672cc31433118b29615460b3935420ebca0c098904c2cc1c94614a8a351310128823111180985bdcd41c597847a123c4c1e920eba79219c48883462c281ad4a0e1a3d018a942f49431524b35283868f0a942f49471524b15014251a50ef4947150128d7a4a18a8a19092ad4a0e1a3d288880a40e8291720a089505a707b124de81b08c1e920eba20e13c8bda5106ae78a034ab5283828f6822a50bd250c5492ce414512a0b00a24050a506938c1059c70a294492224816a44183922a5172d48dd56aa5152096aa094e0f6247bd3074a2a40ad588a1100a882650828230291858a1860482ca2e5a01bac810041502030a204708183082)
private def tr_208 : List Nat × Nat := ([28,38,44,50,73,81,88], 0x41ee6a8b9f0951583dcd4973e496334acdaa30adc69a598a0984c586a32d51070e287188348613231012898944c3049261c09899ca2605b3304f72462ab80244a4e30416904638d9418b39b7339a1c0cc06260f73523cfa038ce1b331072c18738c460f73544cf9c482f22f724a1ab9e19492b0728a1ad94586a0ad51070e2870483605206322061148b8a20c4c515331072c0e30d7106c1ee6a479f387220360e520e1cde08a2f5a060db5039c623072881ad9c49640a158d9418b387735862c82ca0c59cbb9c8b08e55e518a2c28a1a8e8d415aa18a1c50e38c4a4e3041671cf72462ab880c4c1ee6a479f40719c366620e5830e7188c1ca206b67121a82b5441c38a1c820d8bd681836d40e5902856365062ce1dcd618720b394460b6643a0f73523cf8340699c367289876c987064365062ce1dce41a0f73523cf8340699c366620e5830e4106c5eb40c1b6a070563561dc623072881ad9c49aa20e1c0441ad50c50e0c50543541e0f73523cf8340699c367289876c987064365062ce1dce4188b0a40f3831260ef50340985983520808550492a0204990244a41ca0b3901b9ac908e45071060738a7b923155c01225271820b48231c6ca0c59cdb99cd0e066031307b9a91e7d01c670d9ca261db261c190d9418b387739061ac2c5eb40c1b6ac70503501e0f73545cf84a8ac1ee6a4b9f24b05a560f73521cf9a180f0af06128d287730c20dcce3403090182981b8a20c4c00a24050a50606099418b3837360283dcd5273e5261400c1ee6a859f40508805441328414118148c2c50c30041502030a204708183082)
private def tr_209 : List Nat × Nat := ([28,37,42,50,76,81,88], 0x941cc51c3fb837058b9681836d70e8206c1e920eba80e43c8c5ee62d02fbde8a1103282ce406e700538c1ed627fe8c21b14ce2f6b123ff983a50731683fef04406b173168383676022310918265062ce4dcd8482b232831670ee6b0c39059c88305b321c120d6a9240d3c40c351d49c6082ce392b1224911240b5491069e48a0342ce4d5101aeb412904042a824b52552c6c9cb5201baad54a2e6ad00ff40b5685a060f6a441cf9a18310317b1220edd10c080994167203738024ac8912260f49035d24919e45ec4983753cd3167306e35860304b167302e36022982c0a40c6450c549929cc98a45662826131691880944c494839034b8f4118bdcc5a0ff7bd1162762f7316517df12c36218b96818b6d40e3386b96830ae571a83d240d74f24b49122c4ca0b3901b9ac9056358b398371ac3410665072d0707ef045383d891ef4c1c06099418b3837360234069a0065062ce6dce0686733130c5261870d474e312938c1059c74e5168c1ae8190d9418b387739066ac2ca2e6ad00ff5ab83103149841b3a219aa48834f34301494093204894833340ce2d51adc69a028c80c24060a6073924e406b60a494492224818bd891076e48a2304ca0c59c9b9b09056465062ce1dcd618720b391060b66438910a120d2073944ce0f62ce5fece5a707b125de9259132ae414112a0b4e44182d90321b2831670ee720c45850906c0a40c6440d12918bdcc5945f7c4b116265059c80dcd6480c1328316706e6c042801828a20d6d0140515014480a14a0d40e4f133941ec59ffb93e9c1ec5a4ffdad30a674472283883039c54d016728b548d7668a716a896e4490d416716a876e2874e2d50adc98a945aa40b5d90a1100a8826508283303383d890ef530c118148c2c50c30041502030a204708183082)
private def tr_210 : List Nat × Nat := ([28,37,42,56,76,81,82], 0x12520c4b542a0cb0c50cc462c0519520808554082823331032910300c1646202513024142a0e20c0e80c731121c4ce47202d3392618a1988198a8ca160520e3828e4148a904042a82495019c5aa48b5e5260244a4e30416904638d1982c4c3149861d28b5061eba05a66716a841d79a18110b28b50306bb1045681835452578d2c3515814838e0a390523073548267a824671172d0605cae3418210a0ca0e20c0e80c338949c6082ce38a902b31413094148c404a26241301618a1988c1a0d51495e03515814838e0a38c523231012898941aa292bc06a2b029071c14718a4666206523128354525780d4560520e3828e3148c948312d53120a08903814660e6a900cf540830428388303a030ce25271820b38e83545257820a4548202154124a8aa5406716a922d7949809129066681018298199a56516a0c3d75a68a83262f38b54916bc0149548202155022a08c0a41c70524048949c6082d208471a83883039c520a34680a81f38b54916bc0149548202155022a08c0a41c70524628d618a1988c580912938c105a4118e34660a61ef49431524b4e2d5245af0052552080855408a823029071c14901225271820b48211c6a0e20c0e714540509469438a43462c1313306e414512a0b30c50cc40cc54660b130c52618714624650b029071c14708a44a2daa20e1c50e9988194819888cc162618a4c30e20c48c81483e462025104622230130b6a8838701106b5431438314150d5079c98b39b7339a945aa40b5d90a1100a8826508283003383d890ef500c118148c2c50c30041502030a204708183082)
private def tr_211 : List Nat × Nat := ([26,41,44,52,76,81,82], 0x117b1220edc02216518396807fb10468018c1ea30b7c81a028ca904042aa0444896a4838692482822120d998819488180f3203090182c8c404a2604f72060ab5e0a4f0b3931670ee720c35858bdcb40f6d58e0a06a0e20c0e80c731121c4ce47202d33920304ce4c59c1b9b01398b49cbb58a5a5524ace2d5243af2932d416505a900dd56a98a0338c1ed62bfe62a0442ca3072d00ff6209300338c1ed627fe82604debdc8282ad78249c6082d208471a83883039c50d054680b17b9681eda81c158d62ce50dc6b0cc59ca0b8d80a2618a4c18a828a48d1458c72a62912986acc504c262ce28c11494741ed51039f067918bd6830b6d79a0402ca3072d00ff6008310338bdac487fe88604debdc8182ad7821ac4c5ee5a07b6ac705035071060740619c4a4e3041671d17b98b497ef14b4b38b5490ebca4d183d6a40bfd5aa1ac4c5ee5947b6ac720a35ee40c156a0745ee5a0bb6a0b02254110b17b96806db10517b9651eda20a362f72d03db50384b1b183d6a40bfd58a4ad4c5ee62d25fbd69a716a921d7949a2f72d05db5058112a08859460e5a01fec41260067183dac4ffd04c09bd783024aa41c9e1672390369c8344c314983146505310284c358628662306518ac948302d551a220ca904042a8245501828a28d1458051250663912184c8c404a2624e62d272ed629695492b38b5490ebca4cb5059416a403755aa6280ce307b58aff98a8110b28c1cb403fd8824c00ce307b589ffa098137af720a0ab5e09271820b48211c6a0e20c0e71434151a02c5ee5a07b6a07056358b394371ac33167282e3602828a28d14586513130c5260c514c35c51822928e31ca98a058628662316018480c14c0dc5182290251a12812879839460f72d1fec9f4e4c59cdb99cd08805441328414118148c2c50c30041502030a204708183082)
private def tr_212 : List Nat × Nat := ([22,41,44,49,76,82,88], 0x8bdcb4176d0912a4415814808c4a4a7151876e015190986b0c50cc460c731562ce605c67352831672ee672c09159418b38373902941672037312b23392483b69248521a2901945a91075e90a731693876b5a65382c1ee52019eb950d6162f72ca3db56380912938c105a4108e35e518a2c18a11c8a0e20c0e714828d41068d015ee40c156a0745ee5a0bb6a0b02254110b17b96806db105130c5260530d794628b0a38e312938c1059c73167306e30a732c59ca1b8ce5a0f728a4cf43394994567151876e28d40c365062ce6dce068a732e49ca1aace59c93947558639531c6ca0c59cdb99cd0e064c51b38a8c3b70c38aa3307b945267aa2c17297079c1cb1837980e0ac6ac3c5cb4181b6b8d062062f62441dba218092a048948333c8c5eb4185b6bcd09c462f72d02db5c288b13282ce406e6b24239141c4181ce298b3983718539962ce50dc672c35858bdcb40f6d58e0a06a03ce49306da08933392481b69248130b30707b945267a19e462f5a0c2db5e688b1338396406f2b2467293388c5cb4181b6b8d06206516a441d7a218ca2b38a8c3b714680912938c105a4108e362618a4c18a8186ce0e58c1bcc0720e20c0e71434058bdcb40f6d40e0ac6b167306e35869418b39b7381a29ccca0c59cbb99cb0a606728b542d7a628122a09099033148b0c50cc462c44192184c8c40ca462538a8c3b700a8c84c34c1e7249076d0590d9418b3977391619cabca3145851c718949c6082ce38492224818bd891076e48a41c4181ce28910a4405090690381e15e0c0c12c06c31433100315018298180a24050a506a41010aa09054342a02d50830b2834e516a89af44908805441328414118148c2c50c30041502030a204708183082)
private def tr_213 : List Nat × Nat := ([14,41,49,56,76,82,84], 0x3d48282b512a2ae49ca0aad25a516a923d79498882af2901189493143651835891ffcc1c590d93d8b3977391619cab8a3045251d27b16736e60de646732e59860ba4c382b1b27b1670ee6b0c378583dc30572f1c18019460d6243ff403022162e5a0c0db62088e3307b8a4ae5c48c522c31433118b1106646206523128b96828b6d0912b389883b72248882b029071c1491ca360f731672ff672c281d9c60d60c5ff405116264f59c80dcd6494c1b38a862b71438331b392881b5a618ca0b351892a28d08c462618a4c30a11c89c625071060738a41068d0162e5a060db50388e1307b880ae5c482b1b27b1670ee6b0c378583dc30572f1d38c1ac18bfe14c1b38a862b71438331b392881b5a618ca0b351892a28d08c462618a4c30a38c4a0e20c0e715351892a023119a8c2950c282a33392881b59418730b3945aa1ebd31c590d93d8b3977391619cac1ee28eb928e0bc6c9ec59c3b9bc32d4346b0b172d0306dab1c140d4079bd6a403755aa9a8c49501188cd4614a861415199c9440daca0c09859830404c01c5cb4145b684415814838e0a48e51b07b98b397fb396140ece306b062ffa029041b172d0316da81c458993d67203735925306ce2a18adc50e11c89c625071060738a8202c1ee52019ec11066367251036b4c319ca4ca0b351892a28d38c45cb30c174b8d11c260f71015cb89056364f62ce1dcd6186f0b07b860ae5e38300328c1ac487fe806044a8221620c261a60ec59ca1b8c19cac1ee28eb928e0bc6c9ec59c3b9bc3116164f59c80dcd648472283883039c51101481d86286620062a0305303014480a14a0d482021541249c6082ce384902d488307245314040c1327b16706e6c0539460d62bfe62a1480ce516a85af48508805441328414118148c2c50c30041502030a204708183082)
private def tr_214 : List Nat × Nat := ([25,37,42,56,70,84,88], 0x1a939014d824818bd891076e48a23c4ce0f6249bd3c9392462f731270fdee4c67058a0e60d8e60c060962ce605c6c0423999c8c315b8614a30d928c4951469c623073544067ae24239141c4181ce2a080b073548067b04418019c1ec4877a80604c482616726a880d76608321a1901945420dad20c35056a903053aa1cc59cc0b8c29ccb167282e339683ca40d7409e462f62441db9e29252244896a4e40536924080583da91833b80219c8a4e3041671d383d8936f406065ec49837518309e667230c56e185026266d30c16ccc128c36726a906d75468ad33069480ae5a583003079481aea01a726a903d75438b343383d8526f532c92919c1ec4937a49213c8c5ec4883b73c50122520ca932f49431524b35272029b0492224818bd891076e48a33c4bd89306ea79a11c8a0e20c0e715130832318515265e928e2a4962a0294c14251a50ed49c80a6c19c8a4e3041671c24911240c5ec4883b724501e25e0c0c12c06190d945420dad20c050550372d0605cae345419598a0984c59c8282254169c60f6293ff036299c9aa40f5d50e2cd0ce505149be4cb26456728c18937fd24c67a9928c4951469e623383d8936f4f34781983da93873b81e3342cda6182d969a83ca40d74f2405159c9aa2035d5020cc0ce0f6243bd4c302304100b2839ab203fd8020c86864065150836b4832d4956a0b3941ab513fd5aa724ca5c462f731270fdee4c95919c1ed5a47fdad3056362e62ce1d9d618ce0b1731662ecee34c3143311831cc54e61ac59cc0b8ce684c03161441b998292522d49c80a6d2486722938c1059c745cc59cbb39cb15205e92862a496720a2895058112a02890142941c4c20c8c00c24060a606361120c48c815a41821920e6206c5cc5a0fb3b114e0f6247bd30708805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_215 : List Nat × Nat := ([28,37,41,56,70,82,88], 0x41ee69479e8670d8b98b39b6771a29ccc5cc59cbb39cb02255e518229282334a98a3586286623169ca2d51b5e69a1a8cccc41cb061cd51070e2870483646206522061188c4c20c8c6151731662ece02255e5182292824146b905144a82c73153944b167286e339641c4181ce28680af72060ab503a2e62ce6d9ce682e32170d8b98b387677061ac2ce0f58c1bcac745cc598bb380895794608a4a09051ae414512a0b1cc54e512c59ca1b8ce59071060738a1a02bdc8182ad40e8b98b39b6739a0b8c85c362e62ce1d9dc1a728b546d784a8cce516a4daf24d15a660d51455e34b2cc504c262c3515794608a4a3a4c29037909291941892877a496448ace516a907f7e488ad3b069462af1a58b342599d9c1eb28f799961a8e9ca35271820b38e9c9261db4112666620e583128906ce516a47af44716436707aca3de4a38f32b3945a941fdf99e0cd0ca2d4a0e1f7d018cd3a66859ca2d51b5e69a7a8cbdcd52019ebd54e506189bd093119ca0c49b7a49a3c0cce507b127fee078527b07b9a5167af14599d9c1eb28f799965146c1aa292bc516034ab419648650624a1dea45889428291520808550492a02049548362ce605c673539418926f492426111300c585106e660a8b98b39767396044a941b905144a82d3945aa36bc25466728b526d79268ad3306a8a4af1a5966282613161a8abca3045251c22911140945b5431438a1d3924c3b68224cce4920eda49299883960c48521a220d18b7acc305d2f34158d587945420dad214d51070e0220d6a8628706282a1aa0f331072c013110906903ce506243bd4c302024100b0073945aa36bc25466728b526d792682d333945a90ebcd0c09859830986983bca3045204a34250250f1308323003090182981ce516a93af2934e516a89af44908805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_216 : List Nat × Nat := ([19,42,44,52,76,81,88], 0x62ce60dc614e658b3943719cb3d05182ad0cf0323101289811905506232520c2b5506a7183d46df1e6872123309794628b06287032628d9c5461db861ca41010aa094e307a87be4071d435aa41c14ba8f4a0b4145ba8458992ca405e2b2464159290615aa83499154c84ce4d4901adc930924629308367245022162f5a060db620a0f29075e0a28d9c60f50f7c50e0c06c1ee29039f403448162f73121dba2180f0af0738c1ea26f91246791338898a448613231012898949ac59cbb9866959358b39b7369a19ccccc41cb061c43952988c965202f129212c8ca0b4145baac5190564a41856aa0d26455321339352406b724c24918a4c20d9c91408858bd681836d88233c080c24c0e717b14937fcf3406295032a92954660a28a3451683ca41d7828a367183d43df1438301b07b8a40e7d00d12059c60f5137c89233c8c8c404a2624f30103c2c5eb40c1b6bc1062062930836744345ec4985b73cd09c462f73122db9c2a0a292345162a4494c244522517391060b66438e41a938c1059c744c3149810c348313079483af0839451b38c1ea1ef8a1c180d83dc52073e806828a48d145a240b38c1ea26f912467913148c8c404a2624f30103c2c5eb40c1b6bc1062062930836744345ec4985b73cd38c244e2317b98916dce1404894830ac6ac3c948302d508832a41010aa0948c404a262455192a80c1451468a2c53010144941b989306ea71a2a4cb0c50cc462d141860b340c40c5ee6243b744319e162f5a0c3db5e682b1b26b1670ee6b0c39059c88305b321c220d898629306288613231012898905064261a1301307724a18a925a2f5a0a3db412c6c5eb4145b6ac53ca3145831532899c60f730bff4cb062562f73121dba2180f0af41460ab5e08282a128d094094385035071060740621c4b4e4042672429819c60f50b7c98a1100a882650828230291858a1860304c9ac59c1b9b010041502030a204708183082)
private def tr_217 : List Nat × Nat := ([28,37,42,56,73,82,84], 0x4d4624a808c466a30a5430a1a8cb5431438a1c718949c6082ce3a6a3125406a32d50c50e2870cc448313029071c10720a45482021541262ce60dc614e658b3943719cb35616717356807fad5c16816a9220d3cd0c05255030244a4198a36261824930e9c5cd5a01fe816ad0b40b5491069e68662ce50dc6b0c3395814838e0a38241b392881b58818730b369862b72638891307b549267c92471898bd671836b38e52c6a8c360f6a923cf94396a4b372d4806eab545699835452578d2c87914148a904042a82517b968383ef7a233d499454ca03351852a28d19e04061260739398b397f70727239159460f58c1fdc8745cb40c1b6b870e674672b17ace306d671c158d73168387675862382b945202b57121ccace2d4187aecc7118865183d8b27f6c245699835452578d2c959183d241d74924540d814838e0a390f2282915208085504a2f72d0707def4467813280c4c3049260465155186ce4a306d651a1480ce4a106d690a6a8838714383122120d9c9440dac40c09859836a8838701106b5431438314150d50741c4181ce2a26182491461aa3019c9460daca34a41010aa8135441c38a1c14110906ce4a206d620604c2ce3072d00ff660a2a0b38c1cd523fd8aa0c10a03bd89306ea79a2a4c9506586286623167a4a18a925a6e5a900dd40cc0ce4a206d69861ad48d415aa18a1c50e20c48c8160520e3820e4148a904042a8246501598a0984c0a6a30a5451a398a9cc258b3983719cd0d6162b28c174ac720e20c0e71517b1672ed672c18952a0284a34a1dc8282254169a8c49501188cd4614a861435196a862871438e31283883039c50d0162e5a060db5038ce1ae5a0c0b95c682b1ac59cc1b8d6186733130c12498715064a602c31433118b24e3041671c54817a4a18a9259c828a25416014480a14a0e26182490261a13013078bd8b49f6b5a61100a88265082a2f624e1dae2183003283d890ef500c118148c2c50c30041502030a204708183082)
private def tr_218 : List Nat × Nat := ([25,37,50,56,74,76,84], 0x1aa4a0e1c7c1a8ec58b3987b59c7298367283d8a17fcc54093d03c4c60f6ac80fede08ad0b069460ae5a58f013183dab393fb81e12c8c9cb40c5b6ac54a0e6ac60ff64088e1b073544067ae24060962ce605c6c04239991862930c294b1aa30d1a82b5481829d50e1448ca2918ace88a3292cd4624a8a3444a14988912260f49495d24904a35e520632286414891035482021541262ce605c614e658b3941719cb460f6ac80fec4ac8c5ed5a4e0fed698512328a462b3a2288912d49c80a6d24a6831016a854112988bca40c64524f728e40e6e0dc446e0b272d0316dae1c440d9a0c405aa824351d89cc3059671c239991862930c29461b051462af14392622d49c81a6d248ca2b39354836baa3456992b42c1a5182b96960946943a6606728314917fd34c458d22c4c60f6ac80fed64a2512289194523159d11405250244a419e026307b56707f703d37b98b40bf706c43162d271ed6c1ca38d7b9483873751e1bd0ce4d4187aea07460f6ad23fede388b4a45899c1cd5901feac941ee6a924efd248ca4b351892a28d09a644623230c52618538c346e2237059ca0e6ac7feb87296367250c56e28706634330337b1420eed30c078978303148182580c0a0aa06672572d0605cae35183d892ef512c64952a0cacc504c262ce414112a0b4d06202d50b30339414516f932c78098c1ed59c1fdc0f09e05ea28835b3c515064a622c31433118b014540a0aa41010aa8112456726a904d76448a822f2903191493905144a82c02890142941c5260c9493537b98b387f70733a39859c94315b931cb50d1ac2c1ab30c1bcac744e6182cb38e3382ce5073566ff5c684d32239991862930c283032130d3076a4e4053609244490328a462b392281113106d52060a742206a904042a824650d91862930c38ca03351852a28d00c24c0c8312320569060864838472283883039c54e4e6ad48ff56aa080b3941cd523fd8229c9aa40b5d68a1100a8826508283003183d890ef500c118148c2c50c30041502030a204708183082)
private def tr_219 : List Nat × Nat := ([19,42,44,49,76,84,88], 0x9c5ea28f7c0ca1a628d99883960c38441b17ad0316da31489959ca0f5209fecd1056358b394371ac319454a622b31413098b28c0548202155022a08a0a162f5a0a2db50588b133839ab203fb5923bc8c5ee62ce5fbde784e2227018bdcc28b6e70a244a90e54851302901189494e5150edc0ca1b3944c3b70c38f21b283568383f791e8bd6830b6d08f32430999883960c482832130d62ce60dc660ca3996a907152ea3c36896a4830536d1cb4919c1cd5901fdac909c462f7316717dee14479d9c9ea2937c792028ac1ea40c19ea812d436517ad4817fab543589794628b0628f32a72913946b167286e3396731693876b5a60c06c1ac59c3b9c030d6162f5a060db5639ea29075e0651562ce62dc662cd28d8358b3977369699cacdcc2903bd4cb4e0e6ac60feda38ef2317b98b49fef79e0ac6b98b49c3b5ac31169525233731240ef4924180d9c1cd6103fdc03226167152060d766890c22a41010aa094a0d62d07fdd888723b394543b724394732750d6a907052ea3cf51483af03a86b54838a9751e69468da266e6ad2307f6d1d06b1672ee6d2d33959c9ea2937c9968bd6818b6d18a3bc8c5ee62d27fbde782b1ae62d270ed6b0ca5a59c5ee6293ff29319ca5cc49837538d1526586286623168a0c3059a05064261a60f1291945ea28b7c89603148145540e517ad4817fab5445899c1cd5901fdac909c45ee288357385448162f73121dba2180f0af06c59cc5b8c51cca8e55aa41c14ba8f28c54aa0328bd4516f8a2c0895883048ac81ce517b986ff80bccb167306e330651ccb5483829751e538cb9406717b9491ffce540939941ab41c1fbc810e476728a876e4872d4956a1b28bd6a40bfd5aa4ac4b98b49c3b5ad30d6162f5a060db56382f02f71441ab9e18b10317b98516dd12d17b98916dc9140709703618a1988018a80c14c0ce41a938c1059c715205c92862a496014480a14a0c281a8388303a0312275a72021339299c4ce0e6b167fee67a728a8d6e28d4e51512dc89214c0ce5150adc98a1100a882650828230291858a1860304c1ac59c1b9b010041502030a204708183082)
private def tr_220 : List Nat × Nat := ([14,37,49,56,74,84,88], 0x8b1250dd4122567183124dea2486c23331072c10719254a622b31413098b3ca4046252528c1ac107fe00c12f62ce406e6c0408090402ce0f5901bcc01356462e6ad0707ded5c48b97b945256ae2458a18948c589286ea896424ab5283828f4a283d272033b0d03b38c18b303fb81a8b9ac49c3f7867253382b968302e571a0a0cb0c50cc460cd4a0e1a3d018a9429315824a40d7492c48b97b945256ae2512919460d6143ff44b0201600d8b3981719cd45cd62ce2fbc81c4ce0f624e4fee078b33af39481acce586f0b383d6306f2f1c46ad22c6ce0f5901bcac90a006506b14517fd01448b97b945256ae2512918b5851076e8969ca0d628bff4cb018a40c12c0606956839c60c4937a8921b088ce466620e5820e6988b5492069e69272d0605ca11c65ee51495ab8915064c522c31433118b10c166620e583120906903824540a2a507169862b39a68ca4b149872524d41aa49479f066958b4c20d9cd346515324a98a3586286623163292c5260c94934650d1982987ce306249bd036119c5241db441c289188b9460d6083ff006098b1693836b602040482016707ac80de6009f11338c1ec5a7fb8be12d28964562e4a30a5451a8a4c39280986c5260c9460c249930b720a2895059e52023104522228128b9460d6083ff008090402c1e4182b98022444ce2920eda89213c68d824441a31706a9251e7c1d4354839034ba8f11a55aa49034f34919494ca2b251852a28d24c26293064a49a2982acc504c262c54112902bca40462524239141c4181ce29092ad4a0e1a3d288a80ae414112a0b04a34250250f3935420ebc02624130b30738b5491ebc194964a30a5451a4984c5261c94934730d62ce605c6734c50d5300ce518358aff98a81153107251852a005190184981a4e3041671c27a51248b5220c1c91524819ca306b13ff4934e306247bd3073dca40ab578a1100a882650828230291858a1860482c9ee5a01bac8101415ee52015aa810041502030a204708183082)
private def tr_221 : List Nat × Nat := ([26,37,50,56,73,76,84], 0xf62ce626e6256462e5a50707deb4c86112250a904042a824c501941ac5247ff315218366f731683feec4437a1945cb40f6d40e339299c366f7316737eee34399d9c94315b931c65253286cd4624a8a3493118a4e60596934158d62ce60dc6b0cc59cc0b8d8086732718949c6082ce39e7290159927819ca0f6b0dff49f1e066306b1271ff703c460d7b1672077361231ca98e358b3983719cd0d6446b0b28b9681edab1c440d1902c0a41c7041c569983da52574d2c8291520808550498b3981718539962ce505c672cd39060a6c6106ca0d62923ff9838ca1b351852a28d18e34e612c59cc1b8ce6a506b1491ffc194366a3125451a23068cc45a720c14d9074ce366f72d0707ef33d39460e58ffd98e1bd0ca2e5a07b6a070563561d3303383dac527fe9a693c0ce507b58affa4fa707b58a27fcc2406296031340b5491069e68a02928141540cce1b28b96836dae3454193146acc504c262d029071c0120d794818c88190522a41010aa0905405ea28835b28301e260f69c80cede08503b051462af2028ca2a650d9a8c49514692622f6b1260ef493456993146b0c50cc462c568183da92d74d2c04950142941acc504c20cc560520e3828e6940c1ed292ba6964148a904042a82415016a9220d3ca0c6525924c20d9c934068969c830536d05351852a28d08e346612220d18b720a2895059aa48c54f065257b5893077a49a20c4c0a41c7041c650d9a8c2951468ad32628d2984acc504c262c568983da52574d2c22911140945a418de64660b130c1249873d8b3989b9895918b96941c1f7ad3218466f731683feec4437a1945cb40f6d40e339299c366f7316737eee34158d62ce60dc6b0c399d9c94315b931c379932868ce664618a4c30e38c4a4e3041671c93113240c926106ce49a2250a904042a82465019a8c29514680612030530311c8a0e20c0e71504059ca3072d1fec11112260f6a495d24941ed48eba78e1100a882650828300307b521aea018230291858a1860482ca2e5a01b6c810041502030a204708183082)
private def tr_222 : List Nat × Nat := ([28,41,44,49,74,82,84], 0x13945a626bc15a65ed51455e34b162462e62ce5dae258c72b17316736d6734a7199a8c4951468a622b31413098b0d455aa20e1c50e290690a260520231292714608a4a3907106070680b07b9a81e7a81c280d19c4bca31458314728d49c6082ce38a9031624a1ba925a2e62ce5dace58112b17316706d710507b9a51e7a0a035e518a2c18a4146bdc8182ad40e83dcd4173d416034ac1ee6a019eb413ca3145848a3643133945a61ebd21d3945a616bd214730d8b9671836b38e2b4cbdaa28abc6960ac6b167286e35869418b39773916328a98e5586286623162444ca29206da8928b98b39b6b39a538ccd4614a8a3464912184c8c40ca4625149832524d3ca314581ca34e312938c1059c7092062f62441db9228911328a481b6a2496923282ce406e6b2459019418b31773916398ab167286e339611c8a0e20c0e714340583dcd40f3d40e0c0c860365062ce1dce0186b0ae59860ba563a2e62ce6dace682e32130d3070cc6ce4a206d698694167203730b2032831672ee722c33958b9671836b38e794628b0a382b22158d9418b3877358680c48e0160e20c15cc0708e45071060738a2202c1cd41019ea0905c44241a40e83883038340583dcd40f3d40e14068ce25e518a2c18a3946a4e3041671c54818b1250dd492d1731672ed672ca895945aa4875e8aa5a92ce0b5201baad515405ed51455e28b01a540d0ad07073504067a05045071060740621c4ca0b3901b99c915a05ed51455e34b0d455e518a2c28e0ac8ca0c59c3b9ac340624700b071060ae60385203392841b5a429aa20e1c50e0b88848367251036b1030261660d07106070680b07b9a81e7a81c280d19c4bca31458314728d49c6082ce38a9031624a1ba925a2e62ce5dace58112b10607857830304b0180a24a0e728b4c4d782b4cc1ee6a0b9eb4b16244882a5311814808c4a4a2e62ce5dae258c72a6281618a1988c5948202154128b98b39b6b39a538c994066a30a5451a018480c14c0dc5182290251a12812877282c1ee6a919eb9545cc5a4fb5ad341ed52059ec05088054413284151731270ed6e0c118148c2c50c30041502030a204708183082)
private def tr_223 : List Nat × Nat := ([28,37,50,56,74,76,81], 0xd51070e0220d6a86287062a2930e4a0261b149832518341e9292ba0c92a6291598a0984c58c923331012898949cb40c5b68670d72d0615cae34f4197b948383377a22206c0a41c7041c128d794818c8a188b12b2059bd672037359262ce60dc6b0c67819bd8b39b7379a19ccc8c3149861c239138c4a0e20c0e7150405839aa4033d8224148a904042a824a58d9b96a403755aa62ce50dc618e5586286623164142a0e20c0e80c338991862930628e61ac59cc1b8ce6a6a41896a854192988b0c50cc462c5411794818c8a4a0f49075d05491814838e0a4a6a41896a8341119889078d0664e5a062db5038ce1ae598a2b95c688b1337ace406e6b24931583d251d7492c678d9bd8b39b7379a19ccc8c3149861c239138c4a0e20c0e71454052879a90625aa15064a622c31433118b15044850b029071c1490483481e6a41896a854192988b0c50cc462c5411814838e0a49050a8388303a030ce24441b230c5260c51cc366f62ce6dcce680f32f073520c4b542a0894c460d51495e14919a54a832c31433118b0d454650a51e158d5879354615b8d340519503794818c84148a081548202154124142a0e20c0e80c338991862930629461a65019354615b8a34069968330383d25257419244c523331012898919254a602c31433118b00a14a0e0e6a904cf43388b968302e571a2a08bca40c64524620599880944c48304214194142a0e20c0e80c338991862930628261a13013071a8ea4e3041671cb314130893154940c1e9292ba4964148a904042a824950183daa4933e5263248ccc404a2624930148349b50f99880944118888c04c2dc828a254168b1693876b08b4a45859aca405e2b2507b549267c924052552080855409271820b48229c6c0a41c7051c14110906bca40c6440c828541c4181d018a71337b1672ee672ce414112a0b0a6544522228128b9c9aa40b5d98a1100a8826508283003183d890ef500c118148c2c50c30041502030a204708183082)
private def tr_224 : List Nat × Nat := ([13,38,50,56,73,84,88], 0xe41ca1a9c1a0ac0a41c7051c120d794818c8818472a229171441898a29ec59c81dcc4ac8c58b49c3b5ad3162162d5a0a0db62582d2ad4a0e1a3da18882b029071c14911286707b124de92490c22820d520808550482a02f729070e6ea0c37a19c1ec48f7a78e4306b98b41c3b3b11194764a30a5451a3984b167306e339a7b945156c05455ee50835b283398b4145b3846212304ce0f6249bd30921245a941c147a513167302e30a732b31413098b3dca41c19b837a19c1ec48f7a78e4306b98b41c1b3b11458b4987b58860d7316831767622220cccc41cb0624f30d83d251d74f1c45a5224ace0f6249bd24909845cc30837330501c65c0e6f624c1de9e68ca3a73158a4e60d96734049930362ce505c672d07b9492e7c1945566282613163292a4c066f624c1de92686f33331072c18738c464f73081dd9c48892b383d8926f4925383d891ef4f1c86114306b98b4145b3b113986106e671a0304b01ce516907ae866919ca2d30f5d69a99883960c49461b392883b71438321b20e90645899c60b20f795922c48910560520e382924106a904042a824c59cc0b8c29ccb167282e33965300c9ee6283bb3150e4167250c56e4872cc504c262c650d89860924c394602050550383d251d74112560f49075d24940a41c70524278d11068c589e05e2c131209859c60b1837998293dcc517760322b27b98a0eed20c062962ce605c6c04339949c6082ce39490307b9490e7ca4c6515598a0984c5a261824930e51808141548202155021a08c0a41c7041c929183d240d74925383d892ef492c19959c1ec4877a9860402c01c94614a8a3507b9492e7c19494c92b149cc1b2d268ca2ab31413098b494624a8a342399118888c04c2e4f73145dd80c8ac9ee6283bb483018a58b394171b010141548202155021a08c0a41c7041d1515945aa40b5d8aa2c4488e54452251658858aca305d312c158d58789860924098684c04c1e0520e3802522120d2070946943b8a20c4c00a24050a506239141c4181ce28680ad40c106a0708805441328414118148c2c50c30041502030a204708183082)
private def tr_225 : List Nat × Nat := ([26,37,44,56,76,81,82], 0x12520c4b542a0cb905044a82c6281618a1988c580a32a41010aa810504666206522060182c8c404a26048388303a031cc448713391c80b4ce4a0520e380e51a938c1059c724a44a9033831262ef492c0995598a0984a0889332310128989060642602c3143311831cc558b3943719cb40a41c7008a45e518a2c28a3146b0c50cc462c330589862930c3a0f51495e03515814838e0a3925233831262ef492d07a883af1438cf2317b12616dcf340995598a0984a0889332310128989060642602c31433118341ea292bc06a2b07a883af1438cf2317ad061edaf34540d814838e0a38c523231012898941ea292bc06a2b07a883af143a0520e3828e33c898a46662065231283d4525780d4560520e3828e3148c948312d531283d441d78a1c17910a08903c5ec4883b73c3014660f72900cf5408110b17b96806db10467818bd6830f6d79a0c1085035071060740619c4a4e3041671d33103290f3117902c1ea20ebc7922a86c1ee51419ea8b45ec4883b73c340a41c7051c8291520808550492a0338b5490ebca4c08858bdcb4036d88233c0c5ec4985b73cd0126520c060a60707a8a4af01a8ac1ea20ebc50e33c8c5eb4187b6bcd150360520e3828e3148c8c404a262453012832a0c98bcda9306da0ad3306a4a3ae9a580933231012898111254a623029071c14918a35862866231649c6082d208c71a330530f720a289505a0520e3804522228d28b18b0ac6ac3c948302d5088332310128989054642602c3143311831cc558b3943719cb2904042a824a5859396a403755aa0a80a83cc1c5ec4945b7018959c5aa4875e886029281415482021550249c6082d208471af28c5160c511254a8224289814838e0a49071060738a2a02b905044a82c128d0940943b5241c349253310329033111982c4c3149861c41891902907ce4c59c9b9863919c98b313733121308b05b5241c3404835a92061a2061248a45c8c404a208c44460261739316736e673425918bdcb40b6d58a1100a88265082830033835890ef500c118148c2c50c30041502030a204708183082)
private def tr_226 : List Nat × Nat := ([26,37,41,56,76,82,84], 0x26e5a900dd41ad4ce2a18adc50e0cc6ce516a83af4c3194158b39837198326605271820b48229cc94e358b3943719cb0d615eb30c174ac729e660f728a0cf5ea8ca2ab31413098b3ca3045251cf62d251ed629255451b07b945167aa2c78099418b49cdfdc0f08e65071060738a8202c1ee52019ec1119ea4cf12f59860ba5e694b4aa499945aa4875e5265306a96367150c56e287066367251036b4c306064ca0b23103291834e5183585ff8034ac1ed48c19db4126654a902f62d272ed692c33957b16938f6b38e52d2ca2d5243af2930e456506b123dea4394c1b38a862b71438331b3945aa0ebd30cb5050ac6b98b41c3b3ac3118864c59cc4dcd8484b2317b96816dab14478983c830572f25029071c14708e64472283883039c511014241a40f372d4806eab5538c1cb517fd02b52c59ca1b8d618ca2ac31433118b0ce560520e3828e0906c8c40ca440c938c1059c728c16728b541d7941a6902099504c2cc182254a0e6a3125451a1188c4c3149861539460c30bfe06c12f62d271ed6c1ca5a5945aa4875e5266984ce516a85af3450e426728b543d7a438331b3945aa0ebd30d39460d61bfe69a0c0c994158628662306518a954360f728a2cf545a6e5a900dd56a93302938c105a411e0260f6a4e3cee078471a83883039c5410160f72900cf6088cf53351892a28d3cc45eb30c174bcd096362f72d02db56288f13079060ae5e4a0520e3828e11068c5c8c40ca40cc44640b029071c10718a3586286623161982987c0a41c7020a35041af72060ab50382e1ae0e8291720a289505a2618a4c0a61a5309598a0984c58a312f28c11494708a04a2d48202154128986293039849c625071060738a8202ce3072d48ff60892b52f62d2706d6b4c730d49c6082ce39490328b5490ebca4cc59cc0b8ce694c02050550383dca2833d0cf5317ad061edaf34258d8bdcb40b6d58a23c4c1e4182b97921106c4c31498314540d2986bca3045251c5419720a0895058ca2a6281618a1988c58ca03351852a28d00c24060a606f28c1148128d0940943ce518358aff98aa728c1ac4ffd34c22015104ca10506006506b121dea018230291858a1860442c5ee5a01b6c410041502030a204708183082)
private def tr_227 : List Nat × Nat := ([13,38,52,56,73,82,88], 0x13924c1b68224cce49206da49204c2ce3058c1bccc11a00626182493022186c8c40ca46243205814838e0839051ae41ca1a9d0582b1ac59ca1b8d618472a229171441898a2a7249836d044999c9240db492409859c48305b330458918b5682836d896234ac1ed51019eb491a0056628261302218ac8c40ca462417817b9420d6cf0c55057a8a28d1458882a42892902c0a41c70524820d5208085504966282610862b029071c14918836261824930e9c5aa18b5d0911338c16406f3124359183d441d7841cb50d93dcb5205fbad502426728c18b07f7205389060b642c48c0a41c70524b20d93dcb5209fbac90d6a6716a862d7543a7182c80de41ac8ce24182d920e1448c4599c45cc30837338d310467283d8a27fcc2406290304b01ce2d50c5ae8b50d9c1ed5a89fead519a462d30c566b4d10c360520e3820e8948922267182c80de62484b22b1658a97a8a28d145a2d30c566846999c1ed5949feb4905a55a941c347b4315285c8394153a0b0d644861b029071c10716224472a229128b93dcb5205fb835a983d441d78a1c39091ac48883462e7182ca0de625a70624a3de9258332b39458b307fb9867c42ce307b560ff62f872433941891ef521c860d73168387676223cc4ce5183127fee678d03ac59cc1b8ce686b0b38c16306f2b1d3924c1b68224cce49206da49204c2cc1c98b3903b9835859c60b1837958e0cc0ce49306da9864ac8912667283124de92484c22e61841b998280e32e06606430991881948c4a0520e3802522120d207918819486988b4816707b56a27fad2425919c1ed5a85feac535283868f6862a50ce0c4947bd24b45ab4141b6a0b0d6a60f50c55e287486264f73142dda42a7283123dea4390c1ae62d070ecec4418959460c49c3fdc43018a40c12c59ca0b8d808f31339460c49ffb99e340e98e558b3983719cd0d616707b5651ffab1c66958b506059ad34b31413098b410660f6a902cf6088332b3941890ef530d030104048201600c2f1a17817b9420d6cf0c05055030946943c4c3049204c34260260ee28831300289014294188e45071060738a1a02b503041a81d39460c5a7fb5a69ca3062cdfdc0d08805441328414118148c2c50c30041502030a204708183082)
private def tr_228 : List Nat × Nat := ([13,38,52,56,74,81,88], 0x4e0c4949bd03611814838e0839132a828d731683976741631cab98b41cdb39cd11c660f724a4cf9c4a726a906d76688cf4b27ad0606eaf3455197a8a48d1458c92a6291598a0984c588d32649191880944c49cc5a0c5d9c4a0ace0c4949bd24b192464a41896a9890146548202155021a08c0a41c7041cd6118b9ac49c3f7b5934a44ad0b383dab28ffd6963ccace5183167fee678d03a73157316839b6739a038cb98b41c1b3b8138a20c4c50c728d3944b167282e33969c1892937a1132b39354836bb34446999290625aa62424918b9891076e48a1b088d0460520e3820e4146b98b41cbb3a0b162262c49437544b15464c92ac31433118b3d452468a2c23951148b8a20c4c515383dab28ffd0f32b39460c59ffb99e140ec1e518abc80a7316839767396234a910548513029071c1492083548202154129290625aa25045262338c18926f492428918b9891076e88a9c9aa41b5d08d332520c4b54c48b34338c1892ef532c48952a08c0a41c7052538312526f444a467183125dea259132b39354836bb34446999290625aa624341120f424ab98b4145b3a0b4e306249bd44925626728c18b4ff6b4c29251248a45ce0c4949bd089959c9aa41b5d9a2234c992464a41896a98921255cc5a0e5d9d0586823029071c10708e544522516d6118b9ac49c3f7b5940a41c7020a45041b2520c4b55049a62339354836bad3459a1731683976741699cace0f6aca3ff665a728c18b3ff733c281d83ca315790152289941ed5941fec8b05a55a1e4a41856ac850146540c251a50e060960338c4a4e3041671cd4a0e0a3d288c9020309303820cca0f6ad00ff608a293064a49a8182ce306243bd403026167283dab07fb30528c189387fb0d03ae62d0736ce734471983dca4933e7125a92ce5183169fed698524b1731220edc914060962ce505c6c04239583ca3157851467a593d683037579a2444ce306249bd449192462930e4a49a1b0890c360520e3820e5146c1ea18abc50e90c4c94830ad590a2a8cbd452468a2c6291598a0984c5886132310128989410660f6a902cf608a060208090402c01b8a20c4c00a24050a50639059ca0f6ac7fec8705e342f02f72841ad9e196a0a158d731683876758641c4181ce286c4234056a06083503a7283dab57fab5539460c59bfb81a9ca0f6a89feb494e306247bd30708805441328414118148c2c50c30041502030a204708183082)
private def tr_229 : List Nat × Nat := ([28,38,42,52,73,81,88], 0x20d29075e066959b54615b8d3462913146acc504c262c180d839420d6d00c35191a82b5441c38a1c620d2184c8c404a2625130c124987026267289816ccc145ec598bb58189571441898a192512f49471524b1cc54e51ac59ca0b8ce59271820b38e1240bdc9106ae48a8bd8b39b6b39a03cc81e262f62ce0dade098b3983718539962ce50dc672cd5859460d5a01feb5705a05aa48834f34330c50cc462c5525828a48d1458a912229171441898a29e92862a4966a8838701106b5431438314b50d9416a403755aa6a9240d3c09245aa48834f24515a160d28c55e34b154960a28a345163944a0e20c0e714d52481a781248b5491069e48a2a92c1451468a2cf72507065e11285ee6a481cf924a2e2317b968383ef8ba9ca2625b312467a14188c94830ad541a9416a4137541212c8ca0b5205baac509e45ee4883573c516424a91251707b9a5267c45c467289896cc4920c46505a904dd50484b23282d4816eab1427917b9220d5cf1459092a4488a460d28c55e14545ee5a0e0fbe2e8cf43282d4836ea8347819941cb41c1fbc0f0e4e60f734a3cf9c382d2ad0f282d0506eb22c14154079ca261db321c730d49c6082ce3a7289896c8e8917188c1ee69499f38908a460d28c55e14545ee5a0e0fbe2e8cf43282d4836ea8347819941cb41c1fbc0f0e4e67289876cc8738c360f734a3cf9c382d2ad52441a79a184f22f72441ab9e280a4a04894831ad4b5431438a1ce62d070ece0d884680b28b50306ba81d17b1271ed6c1c638d9ca261db261c290d9416a40b7590a1ad4b5441c38a1c358911068c5c1ee69079f1270d941cb41c1fbc9d1a076505a906dd6068883328b50406ba825394483b66438cf2267119ca2625b262435a96a8838714383122120d2079416a41b750f033072907166f03d33899ca2f62cffdccf0d6a5aa18a1c50e149ec86264a41856ac8511066505a080dd5049ee4883573c5154760a292345164ac8a4a448912f735240e7c92512059ca2405b3125394460b66438530336a8c2b72628cf2267119b54625b862406990342b418146540ccf0317b1662ed6f34731562ce60dc673435858aca305d2b1d17b1672ed672cf49471524b06254251a50e18c10c06c1ca106b68066a8838701106b5431438314150d5076a8838701106b5431438314150d839420d6ca0c08058033380b986106e671a0304b0180c24060a606e288313002890142941c5ec5a4fb5ad30880544132841517b1270ed710c118148c2c50c30041502030a204708183082)
private def tr_230 : List Nat × Nat := ([26,41,44,49,76,82,84], 0x1071060ae41388c5ee5a05b6b85116265059c80dcd64852033945aa16bd2140689839a71833b68229c894e358b3943719cb060365062ce1dce0186b0b17b9681edab1c540d8bdcb4176d416244a9483605202312921942b8a3045251ce59860ba4538cc1ee52059eb9511c260e69c80cedc4870130734e3067701c238d8986293062a6a30a5451a398488e45071060738a1a02c5ee5a07b6a07056365062ce1dcd618d00b2831662ee7034130d618a1988c18e62ac59cc0b8ce6a5062ce5dcce584d033945aa16bcd1409150484ca0c59c1b9c8141c4182b904e2317b96816dae14180d9418b387738061ac48d6162f72ca3db5638441af28c5160c520a35ee40c156a0745ee5a0bb6a0b022562f72d00db620a0e69ca4cec034ac1cd39019db4109c462f72d02db5c288b13282ce406e6b24239141c4181ce28680b17b9681eda81c158d62ce50dc6b0c59019418b3977391683883057209c462f72d02db5c28301b2831670ee700c35891ac2c5ee5a07b6ac705035071060740619c488835e518a2c18a3946a4e3041671d07b945267a19e462f5a0c2db5e68a83307b9482e7a82c67297316939b6b71a1388c5ee5a05b6b85116948b13282ce406e6b245901935892877a916334ac9a9306da69a11c8a0e20c0e71434058bdcb40f6d40e0ac6b167306e3586328a94e6586286623169a8c29514688932430991881948c4a0e20c15c827118bdcb40b6d70a22c4ca0b3901b9ac9164065062cc5dce458441b130c5260c51cc54e61328316736e673418190c06ca0c59c3b9c0341cd38c19d8280d83dca40b3d80a11c6bca31458314828d7b905155a82c67299a8c4951469c6224709839a72033b712839a72073b0700b071060ae60384e2317b96816dae14458994167203735921480ce516a85af48501a25a0d041aa41010aa0941cd38c19d8280d83dca40b3d80a11c6bca31458314828d7b905155a82c67299a8c4951469c6224709839a72033b7121340b5491069e68a0292a8199c15cb30c174b8d45ee5a07b6a070563561e6a3125404623351852a1850546541c472283883039c54e0b4181ba818199418b387738061ac2c5ee5a07b6ac705064281a80f351892a023119a8c2950c282a33392881b59418130b306130d307024aa419cbc5ec4945b704895224a94991225a92061a4928bd891076e08912d49070d24912214241a40e07857830304b01b0c50cc400c54060a60602890142941ce516a89af44908805441328414118148c2c50c30041502030a204708183082)
private def tr_231 : List Nat × Nat := ([19,37,42,56,76,84,88], 0x3167282e30c72ab31413098b24a05271820b48231c6ccc41cb061c731162ce605c673538c1ec527fe06c5338c1ea48ffe50e5a92ca3072d48ff56a83043079481aea018cf23331072c18914c360520e3828e4148a08154820215412814838e039489ca35c72883539cb24e3041671d37059ca3072d5fecdd4e0f6243bd4c322016518396a47fb04495a95240ce307b149ff94980c52a0667a97b1260dd4f345499618a1988c5a2f7316717de116264e5a080dd5649e82317b968383ef7a20c40c5ec4883b744311e260f29035d3c91a016707b126dea0694f32a7819c60f6293ff3d526406728c18a4ffd24c06290292b945202b5502328a9526566282613164940a4e30416904538d814838e0a38e522e39441a9ce58ce22670572d0605cae34620599883960c482832130d3076034a0e3151e10e34831241f331072c0730d3906a50718a8f38e3988b167302e339a60c48980582ca942e414512a0b45ec4883b7008858bdcb41c1f7c4149e064e5a900dd64088f4247899c1ed62c9fdbc92904042a8243611814838e083a451b394543b724398a1ac501939ac5083fbb154dc16728c1cb57fb375383d890ef530c88059460e5a91fec11096464e5a902dd56292b5328b54940bdf5262c5ac5ee62ce5fbe25a472b26a0e616af23d39460f627fe93e2c92ce505149be48b018258b398171b0128e65aa41c54ba8f15a64ca2a54192984acc504c262c56899c1ed62cbfdb4b15285c82822541614ca88a444502517079481ae84148b905044a82c928149c6082d20a471b27358b41ff791e2310ce0f6b164fed8484f2317b1220edcf1408859c5481835d8820cd0ce0f6243bd4c322016518396a47fb04425919396a40b7558a0ad4b167306e35860304b167302e36024102a904042a824a3996a907052ea3d394543b72439460a150d0a80a83b98b41cdb3846219c1ed62c9fdb09256460f49075d24911c666620e583122986c0a41c7051ce20d8b9681836d70e43c8c5ee5a0e0fbde883103149841b3a219ca29015ab8919e05ec4983753cd056358b398371ac3150650522e414112a0b19454a9326281618a1988c59482021541251ccb5483829751e328080c24060a607331072c073113986b167302e339a5180a904042aa04f4118bdcb41c5f7bd1098062f7316717dec14478983d241d74f24720d49c6082ce392b1224911240a45ce5150edc0ca1b3944c3b70c38321b20ef49431524b3905044a05054250250e140d41c4181d018913a438969c8084ce4a707b58b4ff6b4d394546b7146a728a896e4494e0f6247bd3070a606728a856e4c508805441328414118148c2c50c30041502030a204708183082)
private def tr_232 : List Nat × Nat := ([26,37,44,50,76,81,88], 0x3ca3145810a348513029031914920a15071060740621c4ca0c59c9b99c90d844831232059c88305b241c190d9418b387739069c1ed628bff079959418b397733964c8ac1a9286ba496334acda930eda69a328aa8c367151856e28d1e626728358b3ff733c26ad83daa1073e68a1b14ce2a20edc50e0c48c5ec4883b744301e162f72d00db5e0a1102080994167203738022304ca0c59c9b9b0908e45071060738a2202c9cb4101baa0919c45cb418172b8d112648912d49070d2490483605206322063148c8c404a2625130c5260730d38c4a4e3041671c64819c5ed624dff24d15a660d49435d34b492565062ce5dce458c72b28316736e673407998bdcb4036d7828440820665059c80dce008472283883039c51101605206322064148a904042a825130c5260730d38c4a4e3041671ca4819c1ed6293ff293018a58b394171b0118e565062ce6dcce681033282ce406e7004239141c4181ce2a680b39454836bb34405195033032a0cb0c50cc462d07b545267c19a566d49876d34d38c35cb418172b8d19454a8326291598a0984c58cf2323101289893cc062f624c2db9e69493338a8c2b71468f3133941ac59ffb99e1356c1ed50839f34545ee5947b6b87062562f62441dba21a0f6a921cf94980f0b17b96806daf0508810404ca0b3901b9c0111225a920e1a4926106918265062ce4dcd848472283883039c515014251a50f2310128823111180985ca0d624e1fee499e518a2c0851a4289814818c8a49050a8388303a0310e265062ce4dcce486c2241891902ce44182d920e0c86c838563561de518a2c0e51283883039c54a0c59cbb99cb06454a80a128d814818c8a18831232059c88305b241c829152080855048321b2831670ee720ca5859396a403755aa0a80a83b905044a82d36a4c3b682b4cc1a9286ba696024aa4e30416904238d89862930629461b38a8c2b71468f3133941ac59ffb99e1356c1ed50839f3450d4167151076e287062462f62441dba2180f0b17b96806daf0508810404ca0b3901b9c01118265062ce4dcd848472283883039c5110164e5a080dd5048ce22e5a0c0b95c68893244896a483869248241b029031910318a448613231012898915064a602c31433118b3905144a82c02890142941c9cb5201ba815a90a80c1ed51039f28319e44cf0b17b12616dcf352831670ee6b0c39059c88305b321c36091106c4c3149831444992244b5240c3492443093102c8c404a2624130d0980983ce307b589ffa30a717b5891ffcc1c25918bdcb40b6d58a1100a88265082833033835890ef530c118148c2c50c30041502030a204708183082)
private def tr_233 : List Nat × Nat := ([14,41,44,49,82,84,88], 0x4e2920eda0a41b0290118949162363062ce5dce258672ae28c1149474e517b586ff83bccbdcd49c397bcf49c167283dcb47fb27419a19c5240db530d28a881b5a418ca0a6205618a1988c1a4a30a5451a234c90c266620e58312398a9cc358b3981719cd022f40f0af72060ab5e08281a8388303a030ce24441af28c5160c51ca363062ce5dcce58112b18316706e7105039481acc1c02ce0e58c1bcc07056358b394371ac30c8167149076d107162363062ce5dce258672af28c51614708e44e31283883039c541ee51499e867293388b966182e971a8186ce0e58c1bcc07056358b398371ac3460c59cdb9c0d3ce64cf22f6b0c20edcf346515618a1988c5a4a30a5451a234c90c262620652312724e50d56192567149876d24d3167316e33162c46c60c59cbb9c4b0ce55e518a2c28e9ca2d5201ef858a19460c5945fbc4b1e456518316717ef23cc59cc5b8ce59ee414756a0b28c55451a550183dca2933d51622c4ce0e5901bcac90e2267149076d44719ca64a30a5451a33c899c448613331072c1894e4a20edc50e1c048ce24441a316f3999c9eb4187febcd3966182e971a9c1cb1837980e0c86ca2a206d69065a82856363062ce1dcd618d00b282d0606eb035251892a02311928c2950c282a3328a881b59418120b20614190986983bdcd49c397bcf41ee52079e8180d8c18b387738060b94a96142a1b28a881b59419d20ae0f3941ee5a3fd93a9ca0f5a91fead5066867149036d4c34a3062d47fdc2c8ece507ad45ff6459132b3941eb523fd9a21ad4ce0e58c1bcac73167286e33960c06c60c59c3b9c0311616505a080dd56486a3b392883b71438321a190193dac5083ff4834148292b54160314814540a0aa41010aa8105044241a40e140d4078c18b397730712a3395794628b0a3a231338a483b6a238241b38a481b6881a728b542d7a228131209859839460c5945fb879159460c59c5fbc8f25625cc5a4a3dad698701338396306f301ca60d52c6ce4a20edc50e0c86ca2f6b041ffa419092af720a3ab505a7283d6a47fab5419a19c5240db530c820552080855048281a8388303a030ce24441af28c5160c531406728bdac57fcc54728d8c18b3977339614c0ce516a85af4c5022f4112a08898836948bda5106ae69603c2bdcd48c197bc135283828f4a282905256a0145548202155021a088ca467149076d107162363062ce5dce258682a3395794628b0a38e31283883039c50d015ee40c156a0705e05ed2883573c301a55a0c0c12c06c31433100315018298180a24050a506938c1059c7092444902d4883072454e516a89af34908805441328414118148c2c50c30041502030a204708183082)
private def tr_234 : List Nat × Nat := ([19,37,44,56,74,84,88], 0x1272d0406ea256452823049481ae9249100b283dcb403fd8220bc0c5ec4883b73c3018258b394171b0118e562730c1659cd2a205ca29015aa810a0067283d42df2028b313383d8a497fe9967b92838b2f4a23392b968302e571a2c44c589286ea8969ca307b15ff45519494c92b149872524d0d8a5461b07a8a3af1438ca2b251852a28d15064a612b31413098b0dc45ee40c556b87264040912938c105a413905044a82c2281794628b0a28871a41891902c0a41c7041d383d8a497fe06c533941ea1ef8a1c590d9ca0f5177c91614cab98b3945b3945116267059060de56483003049481aea01853033945ec30bfe98a328a992558b398b7198b018258b398171b01056358b394371ac3122267149076d449194964a30a5451a23cc992448732430999883960c48672a720d49c6082ce3a7183124de81b08ce2920eda20e1448c5ec4883b744501e160f72900cf5e0830421801824a40d7500c060962ce605c6c04a3999290605aaa34849152080855049aa41c14ba8f3167302e30a732c59ca0b8ce5a7230c56e05989298494625c728835394548e54b21b283dcb283fd91683d4515784ca267283d42df2628101300637057b903055ae1cf49441ab88944c5ec4883b744501e15e0e707b1492ffd32d15159ca307b15ff455018a40c12c0605255037b92838b2f4a23392b968302e571a8b1250dd512c64952a0cacc504c262ce414112a0b460d624e1fec340e9a016728c1ec37fd0341799618a1988c18e62b139860b2ce68a71ae39441a9ce586e0af72060ab5c382f02f49441ab9e18b1031624a1baa258092a0289283939ab41c1fbc8f264040912907383d8a497fe0532b3945ec30bfe98a7316728b6728a19caa4e3041671c95891240c5ec4883b7245018a40c12c59cc0b8d808ca2a6495618a1988c58911338a483b6a24948202155023292c94614a8a344799324890e648612430599883960c488f0a14110906903c5261c94934c314331033151982987947bd25106ae0892b38a483b69248512317b1220edd114b4897316728b6758a03c2bdc8182ad7821b0488835ee40c5568c505c35c7288353b8310e548512526e62ce516ce34a264e6ad0717eed1495898bd891076e48a03c2c1ee51419ebc149cd62ce5fdda580c12c59ca0b8d808911338a483b6a248d00339460f61bfe81a23cc992466620e583121c8a8ce54a61b029071c14720a45c828225416328a98a05862866231652080855048723b3941ea1ef921c750d3906a4e3041671cd520e0a5d478ca03251852a28d19206293064a49a018480c14c0dc8282250282a12812870a06a0e20c0e80c479d21c4b4e4042672539460f627fe9269c60d62d3fdad34e507a89be3c94e306247bd30708805441328414118148c2c50c30041502030a204708183082)
private def tr_235 : List Nat × Nat := ([26,37,44,50,73,84,88], 0x49cb5201ba815a983daa4873e5064c80a4e30416904238d794628b0628c51b331072c187194952623149cc1b2d2698b398371ac314e64e513062ce526e672c86118b98941c3f7b1111c948e0ae51480ad5c484b2317b96816dab1448892442ce24182d9892328ab0c50cc462c44a16a483869248241b029031910335241c3404835a92061a2061248c1ed48839f2450202607290159c0101a26716a460d6da08472af28c5161451c625271820b38e8bd6830f6d1c61b17b96836dae344419830c525e4624081903ccacc504c260473158b16939b6b39a52d2a92660f6a921cf94996a0b28398b387f7586941cc59c1fbc0116476727a8a2df245a2a2b159460ba6258720b392883b724386e0b17b9681edae1cc50d6206c58b38c1b5b074a2f72902ff62a84b1b17b96816dab1448899c48305b312479899c5a938f5b99e11c688835e518a2c18a3944b167282e33964308b98b41c1b3b1134e41829b0471a220d794628b0628e513039480acce5a706b0c4de81c0cce0d6247bd407218362f72d03db50384b1af28c5160c515a65a51338358526f4d2c86118bdcc4a05f7b1111c948942d49030d2494e507b585ff84c8ace0d624bbd24b09a55e518a2c28a38c4b4e41829b38e0906903c5ee5a05b6ac5122267131016cc4938c45ca29015ab8919c35cb418172b8d19454a832b31413098b44c3049261d3941ed617fe1322b3835892ef492c2695794628b0a28e31338b5271eb671c299d9ca0f6185ff4c5020640f3260707b5220e7cd140809803728a4056a25c462e62d283fdee4d15158bdcb28f6d8961b10c5ee5a07b6a074a2f72902ff62a84b1b17b96816dab1448899c48305b3124670d8bdcb41b6d71a820cc1ca41c19bc114e0d624dbd40d4da930eda30e03cc81a656628261302328e9cc562c5a4e6dace694b4aa49983daa48f3e5262250b5241c34924c50d9c1ac48f7a60e140688835e518a2c18a3944c0e5202b33961400c1ed48839f40501a25a0c0c12c07272d4806eab5499010244a4186654251a50f251852a28d3ca3145818a34c512b31413098b18626261824930e1180985a0a454820215412794628b039469c625271820b38e5240c1ed52439f2931ca258b3941719cb298040a0aa06239141c4181ce2a0520632105228205520808550498a02c59cc0b8d808a732c59ca1b8ce586b0b17b9681edab1c670d72d0605cae35130c1249873cc06728bd6837faf345419618a1988c58334282850a06a03b905044a82cd39060a6c2b40c1a9286ba696024aa4e30416904239111c6a0e20c0e71434058bdcb40f6d40e12c6c5ee5a05b6ac5122267120c16cc4919c35cb418172b8d08835e518a2c18a3146c4c3049261c54192980b0c50cc462ce414512a0b00a24050a507130c1248130d0980983ce507b58aff98aa7283dac4ffd24c22015104ca10506606706b121dea618230291858a18603c2c5ee5a01b6bc10041502030a204708183082)
private def tr_236 : List Nat × Nat := ([26,37,42,49,76,84,88], 0x6a4838680906b5240c3440c5491814808c4a4a0e51495a8671199883960c492522d49070d249088362618a4c18a8184ce0f62cc5fee0694f3338bdac527fe7aa1b14ce2d5247af2872d495ec5a4e0dad699cb418172b8d0506507106074063ccacce26707b16707f733cc3143311831cc5650731672fee72c391d9ca261db921c730d62ce605c6734c314331083154182b968302e541a41c4181d0186713130c5260c511c648613331072c189388362e5a060db5c39881b28398b41ff76221c8ece5130edc90e52c6a8c36716a923d794396a4af62d270ed6b4d331072c0e30d7106c5cb40c1b6b873103650731683feec44391d9ca2a1db921c750d839483873751e8b9681836d1881b28398b41ff76221c8ece5150edc90e3386994362618a4c30e7984c5ec4883b73c545cb40c1b68c40d941cc5a0ffbb110e476728a876e48719c34ca1b130c5261874166202f104b2317b98b28bef58a3c4ace0f62ce5fece59132b39460b41bfd9a2140c99e24c2c318310f00f394543b703286ce5130edc30e3c86ca0e62d07fde4786c43172d0306da81c170d70714ce9c625071060738a998839607186b88362e5a060db5c38281a80f17b98b49fef89e52d2ce2f6b149ff9498cf52f624c1ba9e69c622e5a0c0b95c68a9325419618a1988c59cb4181728141941c4181d0186713130c5260c511c648613331072c189388362e5a060db5c39881b28398b41ff76221c8ece5130edc90e09869838563561c8e4b0728a4ad5c492522d49030d24941ed39019d827918bd891076e78a1340ca2d5083af34544e462f731270fdf13c47252382c1ca292b57124948b5241c3492448850906903b0c50cc420c55060ae5a0c0b950688e33331072c18928c36716a923d794396a4b17b98b49fef5a62392c1ca292b571241c4181d0192522d49070d24912274e41a438983da72033b39213c8c5ec4883b73c509a06516a841d79a28110b106062960372d0605ca05065071060740619c4c4c3149831447192184ccc41cb0624e20d8b9681836d70e83945256ae2492916a48186924a240a18818bd891076e886618a1988c18e62b28398b397f73963986b167302e339a0ac6bd8b49c3b5ac329696716a923d79499881ae62d0706cec44391d9ca2a1db921cc50d5300ce517b58aff98a8127a07a903c4bc1c5cb40c1b681881945aa1075e8863344cda930eda69a524cce2d5247af29331436728bdac57fcc54093d03d4bd8b49c1b5bc1116948b1b062ce406e6b24470d83945256ae2492916a48186924867223205998839608384623130c5261851cc358b3981719cd31035cc5a0e0d9d8884c22c1891300b05b5241c3404835a92061a2061248a45b905144a82c0915028a80a24a0de92862a4966a4818682a489481605202312927a4a38a9258251a128128749c6082ce3a728b549d7804928149520e5072d48dd56a94603394546b7146a728a896e4494ded6247bd3074e5150adc98a83948156b01422015104ca105066066f6b121dea618230291858a1860482ca0e5a01bac81014160e52015aa810041502030a204708183082)
private def tr_237 : List Nat × Nat := ([26,37,42,44,81,84,88], 0x6a4838680906b5240c3440ce41451280289720a0894a09e928e2a0251af4943151434ded6149bd036117b4a41d7441c26959ca0d6245ff3451e6267169c80d6e678cd033941ac49bfe69a2c92ca2e598bbac8b1e0658b398b719cd018258b394171b0141ee62ce5fbe078512a2395814628b0a28472283883039c506654a80a128d0940b0c50cc450c030589880944c09062a8311945cb41b7541a618a19880182acc504c2604d3157b4a40d74d2c3285814628b0a38e512c59ca0b8ce592502f62d2706d6904b2057b1693876b58622d2c58b3901b9ac94da930eda69a7186c1c818aad70e4308b1035cc5a0e0d9d88a6f6b0a4de81b08bda520eba20e0cca84a35ed29035d1432c815ec5a4e1dad6188b4b159480bc5649312b17b589387fb8a61c42ce26182d988e334aacc504c262cf69481ae8334ab0c50cc462d3941ac48bfe0ad1337b58526f4d2c5925945cc59cbfbc8b2184651731683feec44391d49c6082ce3a6f6b0a4de81b08bda520eba20e134ace506b122ff9a28124a906289511cac0a3145851419950946943bd8b49c3b5845a522c2c565202f15924c4ac5ed624e1fee298710b389060b66238241a40e0305303618a1988018a80c167130c16c9811623651731672fef12c391d19caa4e3041671d028c51614702454a90202890142941ce4618adc90e3cc4ce2d3901adccf4ded6149bd036117b4a41d7441c19950946bda5206ba2865902c565202f1592334aacc504c262d2281945ca293759167b1693876b58652d2a5455aa48834f293262562f6b1270ff714c38859c4c305b311c671189880944c49a60206896839b5261db4d3538bd8b397fb0533a29959ca0d6245ff4c515a25ed29075d34b02495271820b48291c6ce4a20edc90e144a88e560518a2c28a945cc5a0ffbc8f0d885051a820d83903155a81c670d32869878182580c472283883039c54e2d3901ad8299d7316728b6738a0304bd8b49c1b5b01116948b1328b96526eab25391862b72628f21b28b98b397f791e1c4ace26182d988e31c8b167316e339a19caa4e3041671d028c51614702454ad0254810144acc504c2504671189880944c482602c31433118334c55ed29035d34b4da930eda69a7186c1c818aad70e4142a0814281a80ee36d52441a782b44cded6149bd34b0d8466620e5820e3986b167316e339a11cac0a3145851483883039c506654a80a128d618a1988a19271820b38e324080c1626202513023292a4c55262293692ec314331093157a4a18a9259050a8388303a034ce267169c80d6e67a7250c56e4c51e436517316727ef23c66819bdac3137a69a1b88c1c818aad70e1b08910346723331072c1071cc35271820b38e3240c4c404a260493117b1260dd4934a79983daa48f3e7aa62ce60dc6734b5254ac8bd8b49c3b5ad329615460a150d507417493720a2894220a90a24a4c517a279183d23155cf14d49070d0120d6a4818688184922917251852a28d44c404a208c444602616d49070d0120d6a481868818492307a462ab92280f12f07389060b6414468883462e5172d48dd56aa5152096aa094ded6247bd3074a2a40ad588a1100a882650828330337b5890ef530c118148c2c50c34a2e5a01bac810041502030a204708183082)
private def tr_238 : List Nat × Nat := ([14,37,41,56,82,84,88], 0x107b945267a19ea4cf22f59860ba5e68ca2b251852a28d19c44861338a4c4b68c48a932f49ca0aad259cb418172b8d056358b394371ac320a4548202154126280b167282e36022a0c94c35662826131619cabca3045251ce414112a0b30c50cc410c166620e58312398a9cc358b3981719cd2980548202155022a08c0a41c70524728d62ce50dc672c35859c1eb1837958e0906ce29206da2060c00ce306243bd4033d8b49cdb5903999c60c49b7a81a724cb968302e571a0bcc850658628662306518ac14518abc5167b9a941f2f7262a50c125206ba4963c04bdcd41c5979c511e26707ac80de5e4a3062d270ff703c8805941ee5a01fec11398b41c3b3a032d4364e5a900dd56a8327af62d270ed6f0c46214148a904042a824c5017b1693836b60212d289645cc59441d9d628e51ac59ca1b8ce586b0b383d6306f2b1ca41c81a5c328eb167302e339a5300a904042aa045411824a40d74524239141c4181ce29092ad4a0e1a3d289ec5a4e6dac81ccce30624dbd40d39265cb418172b8d05e642832c31433118328c560a28c55e28b3dcd4a0f97b93152860929035d24b460c5a4e1fee0796a1b272d4806eab55383d8b48ffb58e7b1693876b7862306c0a41c7041c8291520808550498a02f62d2706d6c0425a5731651076758a3946b167286e339683dca2933d0ce22e5a0c0b95c68ca2a54193148b0c50cc462c679189881948c4a0520e380e522720d9c5272035b3922ccece0f5947bcccb1ca35ee69ca1cbce58cf0a60e67a97acc305d2f34158d5874079460d6145ff099158c1892877a496044a8222620c1012080580372d0605ca250667183126de926830321719618a1988c18e62ac59cc0b8ce694c02a41010aa810d0460f20c15c9073167286e33961ac2ce0f58c1bcac70600630624a1dea018112b38a4e406b710427917b8a3155af14299d11c8a0e20c0e71484956a5070d1e944828d1a02bdc8182ad40e0b86b83ce4618adc98a0c86ca2a206d690662ce60dc614e658b3943719cb296164e5a900dd56a9862866231651828540541d8b3983718539962ce50dc672ca5859396a293755aa3388b968302e571a328ab0c50cc462cd5917b9ac5a0ff7b5711884883282915208085504a26206523125182854065151036b28302454120b206f734e50e5e11e16707ac83de5e482b22158d62ce50dc6b0c37057b903055ae1c540d19cac0a41c7051c6291618a1988c58860b331072c1890483481e2620652066223205814838e08390522a41010aa09314058b398171b0118a35862866231619cc8cc14c3e4a30a5451a9c52625b409264462261728b0c516ec22256716a9283fbf14499152a50b12628eea496724cbdcd49c397b9319e15eb30c174bcd16676707aca3de66596a4aa58d9396a40b755aa4ac4bd8b49c1b5ad33968302e571a0a0cb0c50cc460c430999883960c48e62a730d62ce605c6734a60152080855408a823029071c1491ca35c72883539cb298346a3b392883b71438321b28c1ac107fe9060404820160f20c15cc010e2267149076d4470dc15ee40c156b8706684281a8388303a0309e45ee6a0e2cbde286712220d18b987618a19882182ccc41cb062473153986b167302e339a62ce50dc672c35859c1eb28f7958e5300a904042aa045411814838e0a49051af72060ab50382e1af734a20e5ee0c478923c2c1e4182b97920906ce29206da2060c00ce306243bd40302654130b306e414512a0b01a540512506f62d272ed6096964e5a902dd56282b5338b5490ebca0c65259c5260db493484956a5070d1e94444059c5240db440c09859c1eb183799820ac6b167286e358619cabca3045251ce414112a0b18a05862866231652080855048d00339460d61bfe81a3280c94614a8a340699018480c14c0de5182290251a128128749c6082ce388c1338c18926f4c2424911240b5220c1c91539460d62bfe62a9ca306b13ff4934e516a89af34908805441328414118148c2c50c33dcd41c197b410041502030a204708183082)
private def tr_239 : List Nat × Nat := ([26,38,44,52,73,81,88], 0x35241c3404835a92061a2061248bdc9106ae48a7316839b6708c43383dac513fe61233c8c5eb4181b6bcd4a0b4101baa09260060f73549cfa0980c5205259290605aaa05149cc0b2d208683317ad0306da81c95918b16939b6b5a60ac6b167306e358662ce505c6c0437197b923155ce1c2395794628b0a286732718969c83053671c5519828a48d1458c522b31413098b11265a920e1a4923106c8c404a2625130c12498734e41829b0471a220d794628b0628e512c59ca0b8ce5a5169c60d6c148688e35ee48c5570c519c366620e5830e4106c948312d54127988c1ee6a899f3c945c462f7316917df17517ad0616daf3445a522c4c965202f1592148ac94830ad590a2a0cb907282a74168bd681836d40e0ac6b167286e35862a8cb0c50cc462d051491a28b08e544522e2883131454a0e62902fdc1b148d886707b5851ffcc1c89959ca2a40b5d9a22c84c965202f19163cc4ce516b167fee6784d5a25918bd6830b6d58a2c54c565182e989623ccc1ee6a899f3c919c448833331072c189208362f5a060db50394b1b282d4806eab54a41010aa0945eb4185b68458992ca405e2b2429159290615ab214479983dcd5133e7923388910666620e583124106a907206974128bd681836d40e0ac6ce5162cc1fed618130b38b52306b7304351d49c6082ce3a4b290178829159416a40b7590a6ac4ca2d62ce1fedab86b5317ad0306dab1c440d94168203754124ac8c58b49c3b5ad33dcd52507efc1a8ec58b49c7b59c721835ee62d283fdec4454a17b98b49cbf7a4b19a864a41896aa0d11696505a080dd5648682317ad0306da81c158d58799883960839e62307b9aa267cf2517118bdcb41c1f7c5d19e76707a8c2df1e68f3133945a706b733cf7354941fbf06a3b162d271ed671c860d7b98b4a0ff7b1115285ee62d272fde92c66a19290625aa83445a594168203755921a08ccc41cb041cf31183dcd5133e7928b88c5ee5a0e0fbe2e8cf3b383d4616f8f3517ad0306da81c158d9ca2c5983fdac302624130b30678198a4e60d9673536a4c3b69a680a4a04994839416a3137506b23331072c1073cc460f73544cf9e4a2e2317b968383ef8ba33cece0f5185be3cd1e626716a4e3d6e679471b272d48387f751e3c0cb167306e339a1ad48d6162b28c174ac70625621c0a32a07283968383f781e720e5054e82d07a862af143872733944c3b66439c61af72462ab9c3a0a29234516134a88e544522f28c51614534e41829b0471a220d18b0c06c1ca106b6806828a48d01148c14514685141515507828a48d01148c14514685141515839420d6ca0c08058032876a48186924a505a902dd41ad48d6262f5a060db5638c81b2520c2b55068721328b4e306b721c35197b9aa48f3e50e2a92c1452468a2c92917b9251d5c92c238d7b923155c314670d99883960c39c62307b9aa267ce24d49070d24905e44241a40e6701730c20dcce340609603303945a72035b89211c8a0e20c0e714c59ca1b8c31cab0c50cc462c82857a0a3055a82cc59cc1b8ce686b0b17ad0306dab1c140d40783dcd4973e1492b07b9aa4e7ca4c08259416a403758020ad4b167286e358631cac58b49cdb59cd01266716a460d6d2088b4ad49030d24920815071060740699c4ce5169c1adccf0a6066a30c56e4c54965202f159289860924c08722b3944c3b66438aa32530d618a1988c5948202154120a80c1ca106b65061c02c1ea18abc80e2a86c1452468a2c2695114894625c51062628a1942947c5eb40c1b68158d62ce60dc6b0c140d41c4181d01887324389945a72035b3929ca2625b2624289188b794628b039469ca258b3941719cb09805cc3083733050dc65ee48c5573871c625071060738a1a02c5eb40c1b6a07056358b398371ac30ce665169c60d6ce3a7289876c9870643641da920e1a0241ad49030d1030924522e462025104622230130b78789860924098684c04c1da920e1a0241ad49030d10309245ee48835724501e15e0dc5106260051202852831340c1ee6a859f34508805441328414118148c2c50c30041502030a204708183082)
private def tr_240 : List Nat × Nat := ([14,38,52,56,73,81,88], 0x814838e0314898a3566282613163106c8c404a2625130c1249874a305a900ff43410c9eb520dbaa0d162a65182ca0de6258522b27ad4816eb214079993d6a4037578222c4ce507ad44ff56482b52c59cc1b8d6186733351862b70c382a1a15019b5461075e5062b4cb9a9286ae6962a8cb0c50cc462c4189814838e0839ea29234516124a88a45c51062628a730c20dcc11c667289896c98941ee6a899f38916244ad23029071c149308348c133831240ef4c2507b9a92e7cd2c67a593d6a41b7579a9c18928f7a60e524abd451468a2d228993d6a40b7590a4ad4a54660e6a921cf949a0832880583d051833d8228a4e60d9693458859c60b28f7989693d68283759164ac4c58b49c1b5ad3056358b398371ac305054281a8388303a031e656728b16737f733d039981c4ca3062ce0fee0798b3941719cb4e305947bc8a58d9ca0f5a89fead512256728c164de62484b22b418a2b95628f32ae41ca0a9ce5888324415520e40d2e824431599883960c488513029071c1490d4760f51075e287498b3903b98861193d68203754121ac8c565182e958e0c4ace5162cc1fee219cc5a0e1d9d88a6931036d084994188c50618acd41a2206a904042a825349881b68424ca0c462830c566a0d110354839034ba090d4766a30c56e2870146540dee520e0cdc33ce99476293983659cd3d2660f724a4cf9e99092a82915a0c515ca82d27ad0616eaf34441952080855049462a65019b5461075e51a4c84ca293901adc9311a660f73544cf9a48ce233944c4b64c48512311739454816ba16685c8394153a0b4ce5670624a4dea65a492b259480bc64586c2338c18b48ffb60e4c84ce5183169fee49a252248899ca305937989212d28964562cb152f51451a28b4e0c4949bd036119c18928f7a60e44cace2d52041f7e689c8394153a0b162a5ea292345162c4489254472a229128b2c42c565182e98960ac6ac3907ce5183167fee678503a239141c4181ce29a941c347a5149eb4185ba8779993dcc5a0ffbbcf0e4e60f734a3cf9c388d2b029071c1493083671831691ff6c1c158d7358b49c3f7ac3458b49cdb59cd26426728c18b4ff724ca5a593d6a403755aa2310a904042a824a4993280cdaa3083af28d11ab48b1339460b26f2b24469983dcd5133e6923388ce51312d93121448c50618acd88a9c1892077a612839aa4873e526820ca20160f41460cf6088282a140d4078a4e60d963d265e73327ad0616eaf3507b9a92e7cf4d24959ca306249fdc9321845cc5a0e2d9d8888b1339460b26f2b2458912c42c565182e989652c6c9eb5201baad51106548202154123280cdaa3083af28d49eb4141bac8b3dca41c59bbcf11a648d2b07b9aa267cd24671199883960c4a0520e382921a8ec1ea20ebc50e0a0aa0e20c0e80c390919c48883462e7289876cc8748e6206d306723029071c10734c45a522d52481a79a496a4b27ad4836eab5539460c5a7fb5a61492c94830ad590a4a0cb5283828f4a23340cdaa3083af34d25e6629398365a4d162162b28c174c4b41ee69479f34b41ee6a479f3d3056358b398371ac30d4660f73543cf9438ce1a339930f730c20dcce3406096030bc6bdca106b67867a8a48d01148bd45146851415155077a8a48d01148bd45146851415157b9420d6ca0c07857839c1ee6149ff117118948ce51312d98924188a904042a82465019bdcd5185ff28d01a65a941c147b4119285cb41cc2d9d0692f33149cc1b2d26a2e6b1270fdf17458859c60b28f798964ac4c58b49c1b5ad3056358b398371ac31e656728b16737f733d039981c4ca3062ce0fee0798b3941719cb098444c02e61841b9982a707b9ac4ffcf4c09b9038cb81943b8a20c4c10a24850b029071c1490483481e2830c566854192a06b907282a74163380b986106e671a2c44ca305941bcc4b018258b394171b010e4567289876cc8714c35862866231628c4b8a20c4c51433951942947b167306e306b0b39460b1ef2b1c33999ca261db261c190d9070182981b8a20c4c00a24050a506938c1059c7092444902d48830724502624130b39460b06f330503099ca3059b7981a1400c1ee6a859f40508805441328414118148c2c50c30041502030a204708183082)

private def subArr_0 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_0.1 tr_0.2) (TreeArr.leaf tr_128.1 tr_128.2)) (TreeArr.node (TreeArr.leaf tr_64.1 tr_64.2) (TreeArr.leaf tr_192.1 tr_192.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_32.1 tr_32.2) (TreeArr.leaf tr_160.1 tr_160.2)) (TreeArr.node (TreeArr.leaf tr_96.1 tr_96.2) (TreeArr.leaf tr_224.1 tr_224.2)))
private def subArr_1 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_1.1 tr_1.2) (TreeArr.leaf tr_129.1 tr_129.2)) (TreeArr.node (TreeArr.leaf tr_65.1 tr_65.2) (TreeArr.leaf tr_193.1 tr_193.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_33.1 tr_33.2) (TreeArr.leaf tr_161.1 tr_161.2)) (TreeArr.node (TreeArr.leaf tr_97.1 tr_97.2) (TreeArr.leaf tr_225.1 tr_225.2)))
private def subArr_2 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_2.1 tr_2.2) (TreeArr.leaf tr_130.1 tr_130.2)) (TreeArr.node (TreeArr.leaf tr_66.1 tr_66.2) (TreeArr.leaf tr_194.1 tr_194.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_34.1 tr_34.2) (TreeArr.leaf tr_162.1 tr_162.2)) (TreeArr.node (TreeArr.leaf tr_98.1 tr_98.2) (TreeArr.leaf tr_226.1 tr_226.2)))
private def subArr_3 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_3.1 tr_3.2) (TreeArr.leaf tr_131.1 tr_131.2)) (TreeArr.node (TreeArr.leaf tr_67.1 tr_67.2) (TreeArr.leaf tr_195.1 tr_195.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_35.1 tr_35.2) (TreeArr.leaf tr_163.1 tr_163.2)) (TreeArr.node (TreeArr.leaf tr_99.1 tr_99.2) (TreeArr.leaf tr_227.1 tr_227.2)))
private def subArr_4 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_4.1 tr_4.2) (TreeArr.leaf tr_132.1 tr_132.2)) (TreeArr.node (TreeArr.leaf tr_68.1 tr_68.2) (TreeArr.leaf tr_196.1 tr_196.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_36.1 tr_36.2) (TreeArr.leaf tr_164.1 tr_164.2)) (TreeArr.node (TreeArr.leaf tr_100.1 tr_100.2) (TreeArr.leaf tr_228.1 tr_228.2)))
private def subArr_5 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_5.1 tr_5.2) (TreeArr.leaf tr_133.1 tr_133.2)) (TreeArr.node (TreeArr.leaf tr_69.1 tr_69.2) (TreeArr.leaf tr_197.1 tr_197.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_37.1 tr_37.2) (TreeArr.leaf tr_165.1 tr_165.2)) (TreeArr.node (TreeArr.leaf tr_101.1 tr_101.2) (TreeArr.leaf tr_229.1 tr_229.2)))
private def subArr_6 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_6.1 tr_6.2) (TreeArr.leaf tr_134.1 tr_134.2)) (TreeArr.node (TreeArr.leaf tr_70.1 tr_70.2) (TreeArr.leaf tr_198.1 tr_198.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_38.1 tr_38.2) (TreeArr.leaf tr_166.1 tr_166.2)) (TreeArr.node (TreeArr.leaf tr_102.1 tr_102.2) (TreeArr.leaf tr_230.1 tr_230.2)))
private def subArr_7 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_7.1 tr_7.2) (TreeArr.leaf tr_135.1 tr_135.2)) (TreeArr.node (TreeArr.leaf tr_71.1 tr_71.2) (TreeArr.leaf tr_199.1 tr_199.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_39.1 tr_39.2) (TreeArr.leaf tr_167.1 tr_167.2)) (TreeArr.node (TreeArr.leaf tr_103.1 tr_103.2) (TreeArr.leaf tr_231.1 tr_231.2)))
private def subArr_8 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_8.1 tr_8.2) (TreeArr.leaf tr_136.1 tr_136.2)) (TreeArr.node (TreeArr.leaf tr_72.1 tr_72.2) (TreeArr.leaf tr_200.1 tr_200.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_40.1 tr_40.2) (TreeArr.leaf tr_168.1 tr_168.2)) (TreeArr.node (TreeArr.leaf tr_104.1 tr_104.2) (TreeArr.leaf tr_232.1 tr_232.2)))
private def subArr_9 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_9.1 tr_9.2) (TreeArr.leaf tr_137.1 tr_137.2)) (TreeArr.node (TreeArr.leaf tr_73.1 tr_73.2) (TreeArr.leaf tr_201.1 tr_201.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_41.1 tr_41.2) (TreeArr.leaf tr_169.1 tr_169.2)) (TreeArr.node (TreeArr.leaf tr_105.1 tr_105.2) (TreeArr.leaf tr_233.1 tr_233.2)))
private def subArr_10 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_10.1 tr_10.2) (TreeArr.leaf tr_138.1 tr_138.2)) (TreeArr.node (TreeArr.leaf tr_74.1 tr_74.2) (TreeArr.leaf tr_202.1 tr_202.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_42.1 tr_42.2) (TreeArr.leaf tr_170.1 tr_170.2)) (TreeArr.node (TreeArr.leaf tr_106.1 tr_106.2) (TreeArr.leaf tr_234.1 tr_234.2)))
private def subArr_11 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_11.1 tr_11.2) (TreeArr.leaf tr_139.1 tr_139.2)) (TreeArr.node (TreeArr.leaf tr_75.1 tr_75.2) (TreeArr.leaf tr_203.1 tr_203.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_43.1 tr_43.2) (TreeArr.leaf tr_171.1 tr_171.2)) (TreeArr.node (TreeArr.leaf tr_107.1 tr_107.2) (TreeArr.leaf tr_235.1 tr_235.2)))
private def subArr_12 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_12.1 tr_12.2) (TreeArr.leaf tr_140.1 tr_140.2)) (TreeArr.node (TreeArr.leaf tr_76.1 tr_76.2) (TreeArr.leaf tr_204.1 tr_204.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_44.1 tr_44.2) (TreeArr.leaf tr_172.1 tr_172.2)) (TreeArr.node (TreeArr.leaf tr_108.1 tr_108.2) (TreeArr.leaf tr_236.1 tr_236.2)))
private def subArr_13 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_13.1 tr_13.2) (TreeArr.leaf tr_141.1 tr_141.2)) (TreeArr.node (TreeArr.leaf tr_77.1 tr_77.2) (TreeArr.leaf tr_205.1 tr_205.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_45.1 tr_45.2) (TreeArr.leaf tr_173.1 tr_173.2)) (TreeArr.node (TreeArr.leaf tr_109.1 tr_109.2) (TreeArr.leaf tr_237.1 tr_237.2)))
private def subArr_14 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_14.1 tr_14.2) (TreeArr.leaf tr_142.1 tr_142.2)) (TreeArr.node (TreeArr.leaf tr_78.1 tr_78.2) (TreeArr.leaf tr_206.1 tr_206.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_46.1 tr_46.2) (TreeArr.leaf tr_174.1 tr_174.2)) (TreeArr.node (TreeArr.leaf tr_110.1 tr_110.2) (TreeArr.leaf tr_238.1 tr_238.2)))
private def subArr_15 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_15.1 tr_15.2) (TreeArr.leaf tr_143.1 tr_143.2)) (TreeArr.node (TreeArr.leaf tr_79.1 tr_79.2) (TreeArr.leaf tr_207.1 tr_207.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_47.1 tr_47.2) (TreeArr.leaf tr_175.1 tr_175.2)) (TreeArr.node (TreeArr.leaf tr_111.1 tr_111.2) (TreeArr.leaf tr_239.1 tr_239.2)))
private def subArr_16 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_16.1 tr_16.2) (TreeArr.leaf tr_144.1 tr_144.2)) (TreeArr.node (TreeArr.leaf tr_80.1 tr_80.2) (TreeArr.leaf tr_208.1 tr_208.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_48.1 tr_48.2) (TreeArr.leaf tr_176.1 tr_176.2)) (TreeArr.node (TreeArr.leaf tr_112.1 tr_112.2) (TreeArr.leaf tr_240.1 tr_240.2)))
private def subArr_17 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_17.1 tr_17.2) (TreeArr.leaf tr_145.1 tr_145.2)) (TreeArr.node (TreeArr.leaf tr_81.1 tr_81.2) (TreeArr.leaf tr_209.1 tr_209.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_49.1 tr_49.2) (TreeArr.leaf tr_177.1 tr_177.2)) (TreeArr.node (TreeArr.leaf tr_113.1 tr_113.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_18 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_18.1 tr_18.2) (TreeArr.leaf tr_146.1 tr_146.2)) (TreeArr.node (TreeArr.leaf tr_82.1 tr_82.2) (TreeArr.leaf tr_210.1 tr_210.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_50.1 tr_50.2) (TreeArr.leaf tr_178.1 tr_178.2)) (TreeArr.node (TreeArr.leaf tr_114.1 tr_114.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_19 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_19.1 tr_19.2) (TreeArr.leaf tr_147.1 tr_147.2)) (TreeArr.node (TreeArr.leaf tr_83.1 tr_83.2) (TreeArr.leaf tr_211.1 tr_211.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_51.1 tr_51.2) (TreeArr.leaf tr_179.1 tr_179.2)) (TreeArr.node (TreeArr.leaf tr_115.1 tr_115.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_20 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_20.1 tr_20.2) (TreeArr.leaf tr_148.1 tr_148.2)) (TreeArr.node (TreeArr.leaf tr_84.1 tr_84.2) (TreeArr.leaf tr_212.1 tr_212.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_52.1 tr_52.2) (TreeArr.leaf tr_180.1 tr_180.2)) (TreeArr.node (TreeArr.leaf tr_116.1 tr_116.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_21 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_21.1 tr_21.2) (TreeArr.leaf tr_149.1 tr_149.2)) (TreeArr.node (TreeArr.leaf tr_85.1 tr_85.2) (TreeArr.leaf tr_213.1 tr_213.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_53.1 tr_53.2) (TreeArr.leaf tr_181.1 tr_181.2)) (TreeArr.node (TreeArr.leaf tr_117.1 tr_117.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_22 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_22.1 tr_22.2) (TreeArr.leaf tr_150.1 tr_150.2)) (TreeArr.node (TreeArr.leaf tr_86.1 tr_86.2) (TreeArr.leaf tr_214.1 tr_214.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_54.1 tr_54.2) (TreeArr.leaf tr_182.1 tr_182.2)) (TreeArr.node (TreeArr.leaf tr_118.1 tr_118.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_23 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_23.1 tr_23.2) (TreeArr.leaf tr_151.1 tr_151.2)) (TreeArr.node (TreeArr.leaf tr_87.1 tr_87.2) (TreeArr.leaf tr_215.1 tr_215.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_55.1 tr_55.2) (TreeArr.leaf tr_183.1 tr_183.2)) (TreeArr.node (TreeArr.leaf tr_119.1 tr_119.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_24 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_24.1 tr_24.2) (TreeArr.leaf tr_152.1 tr_152.2)) (TreeArr.node (TreeArr.leaf tr_88.1 tr_88.2) (TreeArr.leaf tr_216.1 tr_216.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_56.1 tr_56.2) (TreeArr.leaf tr_184.1 tr_184.2)) (TreeArr.node (TreeArr.leaf tr_120.1 tr_120.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_25 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_25.1 tr_25.2) (TreeArr.leaf tr_153.1 tr_153.2)) (TreeArr.node (TreeArr.leaf tr_89.1 tr_89.2) (TreeArr.leaf tr_217.1 tr_217.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_57.1 tr_57.2) (TreeArr.leaf tr_185.1 tr_185.2)) (TreeArr.node (TreeArr.leaf tr_121.1 tr_121.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_26 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_26.1 tr_26.2) (TreeArr.leaf tr_154.1 tr_154.2)) (TreeArr.node (TreeArr.leaf tr_90.1 tr_90.2) (TreeArr.leaf tr_218.1 tr_218.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_58.1 tr_58.2) (TreeArr.leaf tr_186.1 tr_186.2)) (TreeArr.node (TreeArr.leaf tr_122.1 tr_122.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_27 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_27.1 tr_27.2) (TreeArr.leaf tr_155.1 tr_155.2)) (TreeArr.node (TreeArr.leaf tr_91.1 tr_91.2) (TreeArr.leaf tr_219.1 tr_219.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_59.1 tr_59.2) (TreeArr.leaf tr_187.1 tr_187.2)) (TreeArr.node (TreeArr.leaf tr_123.1 tr_123.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_28 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_28.1 tr_28.2) (TreeArr.leaf tr_156.1 tr_156.2)) (TreeArr.node (TreeArr.leaf tr_92.1 tr_92.2) (TreeArr.leaf tr_220.1 tr_220.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_60.1 tr_60.2) (TreeArr.leaf tr_188.1 tr_188.2)) (TreeArr.node (TreeArr.leaf tr_124.1 tr_124.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_29 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_29.1 tr_29.2) (TreeArr.leaf tr_157.1 tr_157.2)) (TreeArr.node (TreeArr.leaf tr_93.1 tr_93.2) (TreeArr.leaf tr_221.1 tr_221.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_61.1 tr_61.2) (TreeArr.leaf tr_189.1 tr_189.2)) (TreeArr.node (TreeArr.leaf tr_125.1 tr_125.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_30 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_30.1 tr_30.2) (TreeArr.leaf tr_158.1 tr_158.2)) (TreeArr.node (TreeArr.leaf tr_94.1 tr_94.2) (TreeArr.leaf tr_222.1 tr_222.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_62.1 tr_62.2) (TreeArr.leaf tr_190.1 tr_190.2)) (TreeArr.node (TreeArr.leaf tr_126.1 tr_126.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_31 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_31.1 tr_31.2) (TreeArr.leaf tr_159.1 tr_159.2)) (TreeArr.node (TreeArr.leaf tr_95.1 tr_95.2) (TreeArr.leaf tr_223.1 tr_223.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_63.1 tr_63.2) (TreeArr.leaf tr_191.1 tr_191.2)) (TreeArr.node (TreeArr.leaf tr_127.1 tr_127.2) (TreeArr.leaf tr_0.1 tr_0.2)))

private theorem subArr_ok_0 : checkArr subArr_0 = true := by rfl
private theorem subArr_ok_1 : checkArr subArr_1 = true := by rfl
private theorem subArr_ok_2 : checkArr subArr_2 = true := by rfl
private theorem subArr_ok_3 : checkArr subArr_3 = true := by rfl
private theorem subArr_ok_4 : checkArr subArr_4 = true := by rfl
private theorem subArr_ok_5 : checkArr subArr_5 = true := by rfl
private theorem subArr_ok_6 : checkArr subArr_6 = true := by rfl
private theorem subArr_ok_7 : checkArr subArr_7 = true := by rfl
private theorem subArr_ok_8 : checkArr subArr_8 = true := by rfl
private theorem subArr_ok_9 : checkArr subArr_9 = true := by rfl
private theorem subArr_ok_10 : checkArr subArr_10 = true := by rfl
private theorem subArr_ok_11 : checkArr subArr_11 = true := by rfl
private theorem subArr_ok_12 : checkArr subArr_12 = true := by rfl
private theorem subArr_ok_13 : checkArr subArr_13 = true := by rfl
private theorem subArr_ok_14 : checkArr subArr_14 = true := by rfl
private theorem subArr_ok_15 : checkArr subArr_15 = true := by rfl
private theorem subArr_ok_16 : checkArr subArr_16 = true := by rfl
private theorem subArr_ok_17 : checkArr subArr_17 = true := by rfl
private theorem subArr_ok_18 : checkArr subArr_18 = true := by rfl
private theorem subArr_ok_19 : checkArr subArr_19 = true := by rfl
private theorem subArr_ok_20 : checkArr subArr_20 = true := by rfl
private theorem subArr_ok_21 : checkArr subArr_21 = true := by rfl
private theorem subArr_ok_22 : checkArr subArr_22 = true := by rfl
private theorem subArr_ok_23 : checkArr subArr_23 = true := by rfl
private theorem subArr_ok_24 : checkArr subArr_24 = true := by rfl
private theorem subArr_ok_25 : checkArr subArr_25 = true := by rfl
private theorem subArr_ok_26 : checkArr subArr_26 = true := by rfl
private theorem subArr_ok_27 : checkArr subArr_27 = true := by rfl
private theorem subArr_ok_28 : checkArr subArr_28 = true := by rfl
private theorem subArr_ok_29 : checkArr subArr_29 = true := by rfl
private theorem subArr_ok_30 : checkArr subArr_30 = true := by rfl
private theorem subArr_ok_31 : checkArr subArr_31 = true := by rfl

private def rootArr : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.node (subArr_0) (subArr_16)) (TreeArr.node (subArr_8) (subArr_24))) (TreeArr.node (TreeArr.node (subArr_4) (subArr_20)) (TreeArr.node (subArr_12) (subArr_28)))) (TreeArr.node (TreeArr.node (TreeArr.node (subArr_2) (subArr_18)) (TreeArr.node (subArr_10) (subArr_26))) (TreeArr.node (TreeArr.node (subArr_6) (subArr_22)) (TreeArr.node (subArr_14) (subArr_30))))) (TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.node (subArr_1) (subArr_17)) (TreeArr.node (subArr_9) (subArr_25))) (TreeArr.node (TreeArr.node (subArr_5) (subArr_21)) (TreeArr.node (subArr_13) (subArr_29)))) (TreeArr.node (TreeArr.node (TreeArr.node (subArr_3) (subArr_19)) (TreeArr.node (subArr_11) (subArr_27))) (TreeArr.node (TreeArr.node (subArr_7) (subArr_23)) (TreeArr.node (subArr_15) (subArr_31)))))

private theorem rootArr_ok : checkArr rootArr = true := by
  simp only [rootArr, checkArr, subArr_ok_0, subArr_ok_1, subArr_ok_2, subArr_ok_3, subArr_ok_4, subArr_ok_5, subArr_ok_6, subArr_ok_7, subArr_ok_8, subArr_ok_9, subArr_ok_10, subArr_ok_11, subArr_ok_12, subArr_ok_13, subArr_ok_14, subArr_ok_15, subArr_ok_16, subArr_ok_17, subArr_ok_18, subArr_ok_19, subArr_ok_20, subArr_ok_21, subArr_ok_22, subArr_ok_23, subArr_ok_24, subArr_ok_25, subArr_ok_26, subArr_ok_27, subArr_ok_28, subArr_ok_29, subArr_ok_30, subArr_ok_31, Bool.and_self]

private def orbitBST : OrbitBST := OrbitBST.node 27192242772 66 (OrbitBST.node 23744751000 145 (OrbitBST.node 15219831352 194 (OrbitBST.node 14282402388 203 (OrbitBST.node 14178593432 107 (OrbitBST.node 14146087576 16 (OrbitBST.node 14081075864 2 (OrbitBST.node 14078980760 4 (OrbitBST.node 14072695448 156 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14137707160 15 (OrbitBST.node 14081077848 190 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 14170213016 55 (OrbitBST.node 14148184664 0 (OrbitBST.node 14146089560 17 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14173357656 183 (OrbitBST.node 14171260568 71 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 14271793816 92 (OrbitBST.node 14179643960 148 (OrbitBST.node 14179640984 224 (OrbitBST.node 14178595416 97 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14181739064 228 (OrbitBST.node 14181738072 227 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 14280176216 110 (OrbitBST.node 14280174232 113 (OrbitBST.node 14273825432 163 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14280307284 4 (OrbitBST.empty) (OrbitBST.empty))))) (OrbitBST.node 14379725400 19 (OrbitBST.node 14312680088 5 (OrbitBST.node 14307444312 18 (OrbitBST.node 14307378840 119 (OrbitBST.node 14307347096 135 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14312616600 4 (OrbitBST.node 14307575380 51 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 14313730616 195 (OrbitBST.node 14312813140 4 (OrbitBST.node 14312682072 153 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14315958834 159 (OrbitBST.node 14313861684 4 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 15211447960 207 (OrbitBST.node 15154816664 20 (OrbitBST.node 15151674008 149 (OrbitBST.node 15146436248 114 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 15210400408 238 (OrbitBST.node 15154819640 193 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 15218782808 184 (OrbitBST.node 15218780824 220 (OrbitBST.node 15213545048 157 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 15219828376 126 (OrbitBST.empty) (OrbitBST.empty)))))) (OrbitBST.node 15386554932 164 (OrbitBST.node 15352803992 177 (OrbitBST.node 15255479864 240 (OrbitBST.node 15243953816 56 (OrbitBST.node 15221926456 0 (OrbitBST.node 15221925464 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 15252337208 74 (OrbitBST.node 15252334232 120 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 15347566232 168 (OrbitBST.node 15347534488 233 (OrbitBST.node 15345534616 67 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 15347762772 51 (OrbitBST.node 15347631704 128 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 15354049076 130 (OrbitBST.node 15353000532 213 (OrbitBST.node 15352869464 132 (OrbitBST.node 15352867480 98 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 15353918008 80 (OrbitBST.node 15353915032 35 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 15381087896 21 (OrbitBST.node 15356146226 160 (OrbitBST.node 15356144180 99 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 15386423864 171 (OrbitBST.empty) (OrbitBST.empty))))) (OrbitBST.node 20716270232 49 (OrbitBST.node 20590635416 0 (OrbitBST.node 20580151960 231 (OrbitBST.node 20515140248 23 (OrbitBST.node 15453467192 22 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20582249048 166 (OrbitBST.node 20582247064 234 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 20615803448 104 (OrbitBST.node 20615800472 125 (OrbitBST.node 20612657816 36 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20714238616 50 (OrbitBST.node 20624188824 179 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 20749890104 216 (OrbitBST.node 20716466772 41 (OrbitBST.node 20716335704 41 (OrbitBST.node 20716333720 50 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20749791896 219 (OrbitBST.node 20724853140 50 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 23736362648 100 (OrbitBST.node 23733219992 48 (OrbitBST.node 20750021172 199 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23736365624 43 (OrbitBST.empty) (OrbitBST.empty))))))) (OrbitBST.node 27022471768 0 (OrbitBST.node 23937558104 35 (OrbitBST.node 23837025848 131 (OrbitBST.node 23803472440 84 (OrbitBST.node 23801374360 185 (OrbitBST.node 23800328792 187 (OrbitBST.node 23800326808 197 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23803471448 147 (OrbitBST.node 23801377336 188 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 23811859800 0 (OrbitBST.node 23809762712 192 (OrbitBST.node 23808715160 39 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23833883192 36 (OrbitBST.node 23833880216 35 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 23935595060 68 (OrbitBST.node 23935365784 37 (OrbitBST.node 23935207064 47 (OrbitBST.node 23842268568 57 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23935463992 75 (OrbitBST.node 23935461016 35 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 23937492632 35 (OrbitBST.node 23937462872 212 (OrbitBST.node 23937460888 169 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23937495608 108 (OrbitBST.empty) (OrbitBST.empty))))) (OrbitBST.node 26957458072 2 (OrbitBST.node 23942932884 200 (OrbitBST.node 23937690164 78 (OrbitBST.node 23937689172 24 (OrbitBST.node 23937559096 52 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23942801816 103 (OrbitBST.node 23937692210 94 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 26951299736 89 (OrbitBST.node 23971017272 88 (OrbitBST.node 23946078609 52 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 26957394584 127 (OrbitBST.node 26955362968 10 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 27018406552 117 (OrbitBST.node 26957591124 150 (OrbitBST.node 26957585048 170 (OrbitBST.node 26957460056 79 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 26965977492 2 (OrbitBST.node 26965973400 165 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 27022406296 186 (OrbitBST.node 27022215832 162 (OrbitBST.node 27018408536 44 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27022469784 0 (OrbitBST.empty) (OrbitBST.empty)))))) (OrbitBST.node 27056157236 11 (OrbitBST.node 27033086354 0 (OrbitBST.node 27024693848 196 (OrbitBST.node 27024501400 178 (OrbitBST.node 27022602836 138 (OrbitBST.node 27022596760 214 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27024566872 0 (OrbitBST.node 27024503384 53 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 27030985112 161 (OrbitBST.node 27030858136 0 (OrbitBST.node 27024697940 158 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27033082200 0 (OrbitBST.node 27030989204 218 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 27055108692 36 (OrbitBST.node 27054975640 69 (OrbitBST.node 27054912152 36 (OrbitBST.node 27054721688 42 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27055102616 38 (OrbitBST.node 27054977624 36 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 27056023192 111 (OrbitBST.node 27055927960 101 (OrbitBST.node 27055769240 25 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27056026168 46 (OrbitBST.empty) (OrbitBST.empty))))) (OrbitBST.node 27063363992 40 (OrbitBST.node 27058121272 118 (OrbitBST.node 27058054808 70 (OrbitBST.node 27058025048 44 (OrbitBST.node 27058023064 54 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27058120280 61 (OrbitBST.node 27058057784 46 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 27058252340 81 (OrbitBST.node 27058251348 63 (OrbitBST.node 27058248248 38 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27058254386 44 (OrbitBST.empty) (OrbitBST.empty)))) (OrbitBST.node 27066640785 64 (OrbitBST.node 27064542612 122 (OrbitBST.node 27064411544 76 (OrbitBST.node 27063495060 95 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27066639762 44 (OrbitBST.node 27066639700 62 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 27158784596 72 (OrbitBST.node 27158721108 53 (OrbitBST.node 27156689492 83 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27165075860 65 (OrbitBST.empty) (OrbitBST.empty)))))))) (OrbitBST.node 30178810424 106 (OrbitBST.node 28106828177 0 (OrbitBST.node 28096210584 0 (OrbitBST.node 28039718292 112 (OrbitBST.node 28031103640 143 (OrbitBST.node 27192341042 60 (OrbitBST.node 27192338996 5 (OrbitBST.node 27192275508 11 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28028056216 73 (OrbitBST.node 28023992984 12 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28031325848 7 (OrbitBST.node 28031201848 181 (OrbitBST.node 28031198872 82 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28039714200 7 (OrbitBST.node 28031332916 141 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 28095165016 0 (OrbitBST.node 28094909080 26 (OrbitBST.node 28092150328 105 (OrbitBST.node 28092147352 204 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28095163032 0 (OrbitBST.node 28095099544 198 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28095956632 237 (OrbitBST.node 28095296084 226 (OrbitBST.node 28095290008 176 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28096115352 236 (OrbitBST.empty) (OrbitBST.empty))))) (OrbitBST.node 28098438740 154 (OrbitBST.node 28098242200 235 (OrbitBST.node 28096344628 27 (OrbitBST.node 28096337560 8 (OrbitBST.node 28096213560 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28098212440 123 (OrbitBST.node 28098210456 28 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28098308664 0 (OrbitBST.node 28098307672 0 (OrbitBST.node 28098245176 232 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28098435640 93 (OrbitBST.node 28098434648 8 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 28104598936 0 (OrbitBST.node 28103551384 0 (OrbitBST.node 28098441778 225 (OrbitBST.node 28098439732 182 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28103682452 142 (OrbitBST.node 28103678360 180 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28106827092 0 (OrbitBST.node 28106823992 0 (OrbitBST.node 28104730004 221 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28106827154 0 (OrbitBST.empty) (OrbitBST.empty)))))) (OrbitBST.node 30172522136 1 (OrbitBST.node 28140381585 201 (OrbitBST.node 28131763864 45 (OrbitBST.node 28128716440 35 (OrbitBST.node 28128621208 36 (OrbitBST.node 28128462488 42 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28128850484 36 (OrbitBST.node 28128719416 36 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28131993140 172 (OrbitBST.node 28131862072 239 (OrbitBST.node 28131766840 45 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28137235860 96 (OrbitBST.node 28137104792 40 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 28232528434 211 (OrbitBST.node 28232462900 174 (OrbitBST.node 28232430164 230 (OrbitBST.node 28230431284 90 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28232526388 77 (OrbitBST.node 28232525396 35 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30171474584 1 (OrbitBST.node 28265984564 144 (OrbitBST.node 28237769108 136 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30171476568 12 (OrbitBST.empty) (OrbitBST.empty))))) (OrbitBST.node 30176588344 10 (OrbitBST.node 30175664792 1 (OrbitBST.node 30175474328 1 (OrbitBST.node 30175283864 1 (OrbitBST.node 30172525112 109 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30175539800 175 (OrbitBST.node 30175537816 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30176490136 1 (OrbitBST.node 30176331416 1 (OrbitBST.node 30175670868 3 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30176585368 1 (OrbitBST.empty) (OrbitBST.empty)))) (OrbitBST.node 30178619960 30 (OrbitBST.node 30178585240 1 (OrbitBST.node 30176719412 3 (OrbitBST.node 30176712344 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30178616984 1 (OrbitBST.node 30178587224 29 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30178807448 1 (OrbitBST.node 30178683448 2 (OrbitBST.node 30178682456 13 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30178809432 7 (OrbitBST.empty) (OrbitBST.empty))))))) (OrbitBST.node 30252214673 223 (OrbitBST.node 30243440216 6 (OrbitBST.node 30187201876 2 (OrbitBST.node 30184057236 2 (OrbitBST.node 30178816562 31 (OrbitBST.node 30178814516 2 (OrbitBST.node 30178813524 115 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30184053144 167 (OrbitBST.node 30183926168 2 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30185104788 3 (OrbitBST.node 30185100696 7 (OrbitBST.node 30184973720 139 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30187198776 9 (OrbitBST.node 30187197784 2 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 30242581144 1 (OrbitBST.node 30239630936 140 (OrbitBST.node 30187202961 2 (OrbitBST.node 30187201938 9 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30242327192 1 (OrbitBST.node 30239631928 205 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30242773592 215 (OrbitBST.node 30242646616 0 (OrbitBST.node 30242583128 124 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30242777684 206 (OrbitBST.empty) (OrbitBST.empty))))) (OrbitBST.node 30245694040 6 (OrbitBST.node 30243695160 0 (OrbitBST.node 30243628696 1 (OrbitBST.node 30243598936 173 (OrbitBST.node 30243596952 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30243694168 0 (OrbitBST.node 30243631672 209 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30243825236 217 (OrbitBST.node 30243822136 151 (OrbitBST.node 30243821144 8 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30243828274 210 (OrbitBST.node 30243826228 5 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 30251166098 137 (OrbitBST.node 30245923378 6 (OrbitBST.node 30245726776 6 (OrbitBST.node 30245725784 6 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30251161944 152 (OrbitBST.node 30250969496 32 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30252213588 134 (OrbitBST.node 30252210488 129 (OrbitBST.node 30252082520 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30252213650 202 (OrbitBST.empty) (OrbitBST.empty)))))) (OrbitBST.node 30284588376 40 (OrbitBST.node 30276332084 85 (OrbitBST.node 30276134552 1 (OrbitBST.node 30275946072 42 (OrbitBST.node 30275880600 1 (OrbitBST.node 30254310738 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30276104792 36 (OrbitBST.node 30276102808 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30276201016 58 (OrbitBST.node 30276200024 35 (OrbitBST.node 30276137528 36 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30276331092 35 (OrbitBST.node 30276327992 38 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 30279247448 91 (OrbitBST.node 30277153336 133 (OrbitBST.node 30277150360 1 (OrbitBST.node 30276334130 36 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30277379636 155 (OrbitBST.node 30277248568 229 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30279476786 191 (OrbitBST.node 30279280184 208 (OrbitBST.node 30279248440 102 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30284522904 59 (OrbitBST.empty) (OrbitBST.empty))))) (OrbitBST.node 30377914930 86 (OrbitBST.node 30377657940 47 (OrbitBST.node 30284720529 121 (OrbitBST.node 30284719506 189 (OrbitBST.node 30284719444 87 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30287865169 9 (OrbitBST.node 30285768081 116 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30377911892 35 (OrbitBST.node 30377849396 3 (OrbitBST.node 30377816660 3 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30377912884 5 (OrbitBST.empty) (OrbitBST.empty)))) (OrbitBST.node 30385187220 3 (OrbitBST.node 30379944500 14 (OrbitBST.node 30379943508 35 (OrbitBST.node 30379911764 222 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30380010034 13 (OrbitBST.node 30379946546 33 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30413466164 5 (OrbitBST.node 30386301329 14 (OrbitBST.node 30385252754 146 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30413468210 34 (OrbitBST.empty) (OrbitBST.empty))))))))

private def checkOrbit (d0 y0 y1 y2 z0 z1 z2 sumDeg : Nat) : Bool :=
  match Nat.beq sumDeg degTarget with
  | false => true
  | true =>
    match Nat.ble (lexKey y0 y1 y2) (lexKey z0 z1 z2) with
    | false => true
    | true =>
      let tid := lookupOrbit orbitBST (orbitKey d0 y0 y1 y2 z0 z1 z2)
      let req := (lookupTree rootArr tid).1
      req.all (fun m => Nat.beq m d0 || Nat.beq m (Nat.lor y0 32) || Nat.beq m (Nat.lor y1 32) || Nat.beq m (Nat.lor y2 32) ||
                        Nat.beq m (Nat.lor z0 64) || Nat.beq m (Nat.lor z1 64) || Nat.beq m (Nat.lor z2 64))

private def checkZ2 (d0 y0 y1 y2 z0 z1 sZ1 : Nat) : List Nat → Bool
  | [] => true
  | z2 :: zs => checkOrbit d0 y0 y1 y2 z0 z1 z2 (Nat.add sZ1 (degVec z2)) && checkZ2 d0 y0 y1 y2 z0 z1 sZ1 zs

private def checkZ1 (d0 y0 y1 y2 z0 sZ0 : Nat) : List Nat → Bool
  | [] => true
  | z1 :: zs => checkZ2 d0 y0 y1 y2 z0 z1 (Nat.add sZ0 (degVec z1)) zs && checkZ1 d0 y0 y1 y2 z0 sZ0 zs

private def checkZ0 (d0 y0 y1 y2 sY : Nat) : List Nat → Bool
  | [] => true
  | z0 :: zs =>
    (match Nat.ble y0 z0 with
     | true => checkZ1 d0 y0 y1 y2 z0 (Nat.add sY (degVec z0)) zs
     | false => true) && checkZ0 d0 y0 y1 y2 sY zs

private def checkY2 (d0 y0 y1 sY1 : Nat) : List Nat → Bool
  | [] => true
  | y2 :: ys => checkZ0 d0 y0 y1 y2 (Nat.add sY1 (degVec y2)) pairCands && checkY2 d0 y0 y1 sY1 ys

private def checkY1 (d0 y0 sY0 : Nat) : List Nat → Bool
  | [] => true
  | y1 :: ys => checkY2 d0 y0 y1 (Nat.add sY0 (degVec y1)) ys && checkY1 d0 y0 sY0 ys

private def checkY0 (d0 sD : Nat) : List Nat → Bool
  | [] => true
  | y0 :: ys => checkY1 d0 y0 (Nat.add sD (degVec y0)) ys && checkY0 d0 sD ys

private theorem orbits_ok_13 : checkY0 13 (degVec 13) pairCands = true := by rfl
private theorem orbits_ok_14 : checkY0 14 (degVec 14) pairCands = true := by rfl
private theorem orbits_ok_19 : checkY0 19 (degVec 19) pairCands = true := by rfl
private theorem orbits_ok_22 : checkY0 22 (degVec 22) pairCands = true := by rfl
private theorem orbits_ok_25 : checkY0 25 (degVec 25) pairCands = true := by rfl
private theorem orbits_ok_26 : checkY0 26 (degVec 26) pairCands = true := by rfl
private theorem orbits_ok_28 : checkY0 28 (degVec 28) pairCands = true := by rfl

private theorem checkZ2_sound {d0 y0 y1 y2 z0 z1 sZ1 : Nat} :
    ∀ zs, checkZ2 d0 y0 y1 y2 z0 z1 sZ1 zs = true →
      ∀ z2 ∈ zs, checkOrbit d0 y0 y1 y2 z0 z1 z2 (Nat.add sZ1 (degVec z2)) = true := by
  intro zs; induction zs with
  | nil => intro _ _ h; cases h
  | cons z r ih =>
    intro h z2 hz; unfold checkZ2 at h; simp only [Bool.and_eq_true] at h
    cases hz with | head => exact h.1 | tail _ hm => exact ih h.2 z2 hm

private theorem checkZ1_sound {d0 y0 y1 y2 z0 sZ0 : Nat} :
    ∀ zs, zs.Pairwise (· < ·) → checkZ1 d0 y0 y1 y2 z0 sZ0 zs = true →
      ∀ z1 ∈ zs, ∀ z2 ∈ zs, z1 < z2 → checkOrbit d0 y0 y1 y2 z0 z1 z2 (Nat.add (Nat.add sZ0 (degVec z1)) (degVec z2)) = true := by
  intro zs; induction zs with
  | nil => intro _ _ _ h; cases h
  | cons z r ih =>
    intro hpw h z1 hz1 z2 hz2 hlt
    obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hpw
    unfold checkZ1 at h; simp only [Bool.and_eq_true] at h
    cases hz1 with
    | head =>
      cases hz2 with
      | head => omega
      | tail _ hm => exact checkZ2_sound r h.1 z2 hm
    | tail _ hm1 =>
      cases hz2 with
      | head => have := hgt z1 hm1; omega
      | tail _ hm2 => exact ih hpw' h.2 z1 hm1 z2 hm2 hlt

private theorem checkZ0_sound {d0 y0 y1 y2 sY : Nat} :
    ∀ zs, zs.Pairwise (· < ·) → checkZ0 d0 y0 y1 y2 sY zs = true →
      ∀ z0 ∈ zs, ∀ z1 ∈ zs, ∀ z2 ∈ zs, y0 ≤ z0 → z0 < z1 → z1 < z2 →
        checkOrbit d0 y0 y1 y2 z0 z1 z2 (Nat.add (Nat.add (Nat.add sY (degVec z0)) (degVec z1)) (degVec z2)) = true := by
  intro zs; induction zs with
  | nil => intro _ _ _ h; cases h
  | cons z r ih =>
    intro hpw h z0 hz0 z1 hz1 z2 hz2 hyz h01 h12
    obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hpw
    unfold checkZ0 at h; simp only [Bool.and_eq_true] at h
    cases hz0 with
    | head =>
      have h1 := h.1
      have hble : Nat.ble y0 z = true := Nat.ble_eq_true_of_le hyz
      rw [hble] at h1; dsimp only at h1
      cases hz1 with
      | head => omega
      | tail _ hm1 =>
        cases hz2 with
        | head => have := hgt z1 hm1; omega
        | tail _ hm2 => exact checkZ1_sound r hpw' h1 z1 hm1 z2 hm2 h12
    | tail _ hm0 =>
      cases hz1 with
      | head => have := hgt z0 hm0; omega
      | tail _ hm1 =>
        cases hz2 with
        | head => have := hgt z0 hm0; omega
        | tail _ hm2 => exact ih hpw' h.2 z0 hm0 z1 hm1 z2 hm2 hyz h01 h12

private theorem checkY2_sound {d0 y0 y1 sY1 : Nat} :
    ∀ ys, checkY2 d0 y0 y1 sY1 ys = true → ∀ y2 ∈ ys, checkZ0 d0 y0 y1 y2 (Nat.add sY1 (degVec y2)) pairCands = true := by
  intro ys; induction ys with
  | nil => intro _ _ h; cases h
  | cons y r ih =>
    intro h y2 hy; unfold checkY2 at h; simp only [Bool.and_eq_true] at h
    cases hy with | head => exact h.1 | tail _ hm => exact ih h.2 y2 hm

private theorem checkY1_sound {d0 y0 sY0 : Nat} :
    ∀ ys, ys.Pairwise (· < ·) → checkY1 d0 y0 sY0 ys = true →
      ∀ y1 ∈ ys, ∀ y2 ∈ ys, y1 < y2 → checkZ0 d0 y0 y1 y2 (Nat.add (Nat.add sY0 (degVec y1)) (degVec y2)) pairCands = true := by
  intro ys; induction ys with
  | nil => intro _ _ _ h; cases h
  | cons y r ih =>
    intro hpw h y1 hy1 y2 hy2 hlt
    obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hpw
    unfold checkY1 at h; simp only [Bool.and_eq_true] at h
    cases hy1 with
    | head =>
      cases hy2 with
      | head => omega
      | tail _ hm => exact checkY2_sound r h.1 y2 hm
    | tail _ hm1 =>
      cases hy2 with
      | head => have := hgt y1 hm1; omega
      | tail _ hm2 => exact ih hpw' h.2 y1 hm1 y2 hm2 hlt

private theorem checkY0_sound {d0 sD : Nat} :
    ∀ ys, ys.Pairwise (· < ·) → checkY0 d0 sD ys = true →
      ∀ y0 ∈ ys, ∀ y1 ∈ ys, ∀ y2 ∈ ys, y0 < y1 → y1 < y2 →
        checkZ0 d0 y0 y1 y2 (Nat.add (Nat.add (Nat.add sD (degVec y0)) (degVec y1)) (degVec y2)) pairCands = true := by
  intro ys; induction ys with
  | nil => intro _ _ _ h; cases h
  | cons y r ih =>
    intro hpw h y0 hy0 y1 hy1 y2 hy2 h01 h12
    obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hpw
    unfold checkY0 at h; simp only [Bool.and_eq_true] at h
    cases hy0 with
    | head =>
      cases hy1 with
      | head => omega
      | tail _ hm1 =>
        cases hy2 with
        | head => have := hgt y1 hm1; omega
        | tail _ hm2 => exact checkY1_sound r hpw' h.1 y1 hm1 y2 hm2 h12
    | tail _ hm0 =>
      cases hy1 with
      | head => have := hgt y0 hm0; omega
      | tail _ hm1 =>
        cases hy2 with
        | head => have := hgt y0 hm0; omega
        | tail _ hm2 => exact ih hpw' h.2 y0 hm0 y1 hm1 y2 hm2 h01 h12

private theorem pairCands_pw : pairCands.Pairwise (· < ·) := by decide
private theorem pairCands_lt32 : ∀ m ∈ pairCands, m < 32 := by decide

theorem orbit_covered_sound {d0 y0 y1 y2 z0 z1 z2 : Nat}
    (hd : d0 ∈ dCands)
    (hy0 : y0 ∈ pairCands) (hy1 : y1 ∈ pairCands) (hy2 : y2 ∈ pairCands)
    (hylt : y0 < y1 ∧ y1 < y2)
    (hz0 : z0 ∈ pairCands) (hz1 : z1 ∈ pairCands) (hz2 : z2 ∈ pairCands)
    (hzlt : z0 < z1 ∧ z1 < z2)
    (hlex : lexKey y0 y1 y2 ≤ lexKey z0 z1 z2)
    (hdeg : degOK d0 y0 y1 y2 z0 z1 z2 = true) :
    ∃ req code, req.length ≤ 7 ∧
      (∀ m ∈ req, m ∈ [d0, y0 ||| 32, y1 ||| 32, y2 ||| 32, z0 ||| 64, z1 ||| 64, z2 ||| 64] ∧ m < 128) ∧
      (base13 ++ req).Nodup ∧ checkCert req code = true := by
  have hyz : y0 ≤ z0 := by
    have h1 := pairCands_lt32 y1 hy1; have h2 := pairCands_lt32 y2 hy2
    have h3 := pairCands_lt32 z1 hz1; have h4 := pairCands_lt32 z2 hz2
    unfold lexKey at hlex
    change y0 * 1024 + y1 * 32 + y2 ≤ z0 * 1024 + z1 * 32 + z2 at hlex
    omega
  have hy0_ok : checkY0 d0 (degVec d0) pairCands = true := by
    simp only [dCands, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact orbits_ok_13
    · exact orbits_ok_14
    · exact orbits_ok_19
    · exact orbits_ok_22
    · exact orbits_ok_25
    · exact orbits_ok_26
    · exact orbits_ok_28
  have hz0_ok := checkY0_sound pairCands pairCands_pw hy0_ok y0 hy0 y1 hy1 y2 hy2 hylt.1 hylt.2
  have horb := checkZ0_sound pairCands pairCands_pw hz0_ok z0 hz0 z1 hz1 z2 hz2 hyz hzlt.1 hzlt.2
  unfold checkOrbit at horb
  unfold degOK at hdeg
  rw [hdeg] at horb; dsimp only at horb
  have hble : Nat.ble (lexKey y0 y1 y2) (lexKey z0 z1 z2) = true := Nat.ble_eq_true_of_le hlex
  rw [hble] at horb; dsimp only at horb
  let tid := lookupOrbit orbitBST (orbitKey d0 y0 y1 y2 z0 z1 z2)
  have hlt_ok := lookupTree_sound rootArr rootArr_ok tid
  obtain ⟨hlen, hlt128, hnd⟩ := checkMeta_sound hlt_ok.1
  refine ⟨(lookupTree rootArr tid).1, (lookupTree rootArr tid).2, hlen, ?_, hnd, hlt_ok.2⟩
  intro m hm
  have hall := List.all_eq_true.mp horb m hm
  simp only [Bool.or_eq_true] at hall
  refine ⟨?_, hlt128 m hm⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hall with (((((h | h) | h) | h) | h) | h) | h
  · exact Or.inl (Nat.eq_of_beq_eq_true h)
  · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))
  · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.eq_of_beq_eq_true h))))))

end R38Core

namespace R38H1Bridge
open R38Core

private def U0 : Finset (Fin 7) := {0, 1, 2, 3, 4}
private def P0 : Finset (Finset (Fin 7)) := {{0, 1}, {0, 2}, {1, 3}, {2, 4}}

private def mask7 (s : Finset (Fin 7)) : Nat :=
  (if (0 : Fin 7) ∈ s then 1 else 0) +
  (if (1 : Fin 7) ∈ s then 2 else 0) +
  (if (2 : Fin 7) ∈ s then 4 else 0) +
  (if (3 : Fin 7) ∈ s then 8 else 0) +
  (if (4 : Fin 7) ∈ s then 16 else 0) +
  (if (5 : Fin 7) ∈ s then 32 else 0) +
  (if (6 : Fin 7) ∈ s then 64 else 0)

private def unmask7 (m : Nat) : Finset (Fin 7) :=
  Finset.univ.filter (fun a : Fin 7 => m.testBit a.val)

private theorem mask7_lt (s : Finset (Fin 7)) : mask7 s < 128 := by
  unfold mask7; split_ifs <;> omega

private theorem mask7_lt32 {s : Finset (Fin 7)} (h5 : (5 : Fin 7) ∉ s) (h6 : (6 : Fin 7) ∉ s) :
    mask7 s < 32 := by
  unfold mask7; simp only [h5, h6, ↓reduceIte]; split_ifs <;> omega

private theorem bit_add_two_mul_zero {c x : Nat} (hc : c ≤ 1) :
    (c + 2 * x).testBit 0 = (c == 1) := by
  rw [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
  have : (c + 2 * x) % 2 = c := by omega
  rw [this]
  cases c with
  | zero => rfl
  | succ c' => cases c' with | zero => rfl | succ _ => omega

private theorem bit_add_two_mul_succ {c x k : Nat} (hc : c ≤ 1) :
    (c + 2 * x).testBit (k + 1) = x.testBit k := by
  rw [Nat.testBit_succ]
  have : (c + 2 * x) / 2 = x := by omega
  rw [this]

private theorem mask7_testBit_iff (s : Finset (Fin 7)) (a : Fin 7) :
    (mask7 s).testBit a.val = true ↔ a ∈ s := by
  set c0 := if (0 : Fin 7) ∈ s then 1 else 0
  set c1 := if (1 : Fin 7) ∈ s then 1 else 0
  set c2 := if (2 : Fin 7) ∈ s then 1 else 0
  set c3 := if (3 : Fin 7) ∈ s then 1 else 0
  set c4 := if (4 : Fin 7) ∈ s then 1 else 0
  set c5 := if (5 : Fin 7) ∈ s then 1 else 0
  set c6 := if (6 : Fin 7) ∈ s then 1 else 0
  have h0 : c0 ≤ 1 := by simp only [c0]; split_ifs <;> omega
  have h1 : c1 ≤ 1 := by simp only [c1]; split_ifs <;> omega
  have h2 : c2 ≤ 1 := by simp only [c2]; split_ifs <;> omega
  have h3 : c3 ≤ 1 := by simp only [c3]; split_ifs <;> omega
  have h4 : c4 ≤ 1 := by simp only [c4]; split_ifs <;> omega
  have h5 : c5 ≤ 1 := by simp only [c5]; split_ifs <;> omega
  have h6 : c6 ≤ 1 := by simp only [c6]; split_ifs <;> omega
  have hm : mask7 s = c0 + 2 * (c1 + 2 * (c2 + 2 * (c3 + 2 * (c4 + 2 * (c5 + 2 * (c6 + 2 * 0)))))) := by
    unfold mask7
    have e0 : (if (0 : Fin 7) ∈ s then 1 else 0) = c0 := rfl
    have e1 : (if (1 : Fin 7) ∈ s then 2 else 0) = 2 * c1 := by simp only [c1]; split_ifs <;> omega
    have e2 : (if (2 : Fin 7) ∈ s then 4 else 0) = 4 * c2 := by simp only [c2]; split_ifs <;> omega
    have e3 : (if (3 : Fin 7) ∈ s then 8 else 0) = 8 * c3 := by simp only [c3]; split_ifs <;> omega
    have e4 : (if (4 : Fin 7) ∈ s then 16 else 0) = 16 * c4 := by simp only [c4]; split_ifs <;> omega
    have e5 : (if (5 : Fin 7) ∈ s then 32 else 0) = 32 * c5 := by simp only [c5]; split_ifs <;> omega
    have e6 : (if (6 : Fin 7) ∈ s then 64 else 0) = 64 * c6 := by simp only [c6]; split_ifs <;> omega
    omega
  rw [hm]
  fin_cases a
  · change Nat.testBit _ 0 = true ↔ (0 : Fin 7) ∈ s
    rw [bit_add_two_mul_zero h0]; simp [c0]
  · change Nat.testBit _ 1 = true ↔ (1 : Fin 7) ∈ s
    rw [bit_add_two_mul_succ h0, bit_add_two_mul_zero h1]; simp [c1]
  · change Nat.testBit _ 2 = true ↔ (2 : Fin 7) ∈ s
    rw [bit_add_two_mul_succ h0, bit_add_two_mul_succ h1, bit_add_two_mul_zero h2]; simp [c2]
  · change Nat.testBit _ 3 = true ↔ (3 : Fin 7) ∈ s
    rw [bit_add_two_mul_succ h0, bit_add_two_mul_succ h1, bit_add_two_mul_succ h2, bit_add_two_mul_zero h3]; simp [c3]
  · change Nat.testBit _ 4 = true ↔ (4 : Fin 7) ∈ s
    rw [bit_add_two_mul_succ h0, bit_add_two_mul_succ h1, bit_add_two_mul_succ h2, bit_add_two_mul_succ h3, bit_add_two_mul_zero h4]; simp [c4]
  · change Nat.testBit _ 5 = true ↔ (5 : Fin 7) ∈ s
    rw [bit_add_two_mul_succ h0, bit_add_two_mul_succ h1, bit_add_two_mul_succ h2, bit_add_two_mul_succ h3, bit_add_two_mul_succ h4, bit_add_two_mul_zero h5]; simp [c5]
  · change Nat.testBit _ 6 = true ↔ (6 : Fin 7) ∈ s
    rw [bit_add_two_mul_succ h0, bit_add_two_mul_succ h1, bit_add_two_mul_succ h2, bit_add_two_mul_succ h3, bit_add_two_mul_succ h4, bit_add_two_mul_succ h5, bit_add_two_mul_zero h6]; simp [c6]

private theorem unmask7_mask7 (s : Finset (Fin 7)) : unmask7 (mask7 s) = s := by
  ext a; simp only [unmask7, mem_filter, mem_univ, true_and, mask7_testBit_iff]

private theorem mask7_unmask7 {m : Nat} (hm : m < 128) : mask7 (unmask7 m) = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · have hiff := mask7_testBit_iff (unmask7 m) ⟨k, hk⟩
    have hmem : (⟨k, hk⟩ : Fin 7) ∈ unmask7 m ↔ m.testBit k = true := by
      simp [unmask7]
    have heq : (mask7 (unmask7 m)).testBit k = true ↔ m.testBit k = true := hiff.trans hmem
    cases hm1 : (mask7 (unmask7 m)).testBit k <;> cases hm2 : m.testBit k <;> simp_all
  · have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask7_lt (unmask7 m))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)))
    have h2 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)))
    rw [h1, h2]

private theorem unmask7_injective {a b : Nat} (ha : a < 128) (hb : b < 128)
    (h : unmask7 a = unmask7 b) : a = b := by
  rw [← mask7_unmask7 ha, ← mask7_unmask7 hb, h]

private theorem mask7_injective : Function.Injective mask7 := by
  intro s t h
  rw [← unmask7_mask7 s, ← unmask7_mask7 t, h]

private theorem disjoint_unmask7_iff {a b : Nat} (ha : a < 128) :
    Disjoint (unmask7 a) (unmask7 b) ↔ (a &&& b) = 0 := by
  constructor
  · intro hd
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 7
    · cases hka : a.testBit k with
      | false => simp
      | true =>
        cases hkb : b.testBit k with
        | false => simp
        | true =>
          exfalso
          have ha' : (⟨k, hk⟩ : Fin 7) ∈ unmask7 a := by simp [unmask7, hka]
          have hb' : (⟨k, hk⟩ : Fin 7) ∈ unmask7 b := by simp [unmask7, hkb]
          exact Finset.disjoint_left.mp hd ha' hb'
    · have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)))
      simp [h1]
  · intro h0
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [unmask7, mem_filter, mem_univ, true_and] at hxa hxb
    have hk := congrArg (fun n => n.testBit x.val) h0
    rw [Nat.testBit_and, hxa, hxb] at hk
    simp at hk

private theorem subset_unmask7_of_and {a s : Nat} (h : (a &&& s) = a) :
    unmask7 a ⊆ unmask7 s := by
  intro x hx
  simp only [unmask7, mem_filter, mem_univ, true_and] at hx ⊢
  have hk := congrArg (fun n => n.testBit x.val) h
  rw [Nat.testBit_and, hx, Bool.true_and] at hk
  exact hk

private theorem shift_and1_eq_testBit (s k : Nat) :
    (s >>> k) &&& 1 = if s.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (s >>> k) with h | h <;> simp [h]

private theorem card_unmask7_eq_pop7 (s : Nat) : (unmask7 s).card = pop7 s := by
  unfold unmask7 pop7
  rw [Finset.card_filter]
  have hsum : (∑ a : Fin 7, if s.testBit a.val = true then 1 else 0) =
      (if s.testBit 0 = true then 1 else 0) + (if s.testBit 1 = true then 1 else 0) +
      (if s.testBit 2 = true then 1 else 0) + (if s.testBit 3 = true then 1 else 0) +
      (if s.testBit 4 = true then 1 else 0) + (if s.testBit 5 = true then 1 else 0) +
      (if s.testBit 6 = true then 1 else 0) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
    rfl
  rw [hsum]
  have h0 := shift_and1_eq_testBit s 0
  simp only [Nat.shiftRight_zero] at h0
  change (if s.testBit 0 = true then 1 else 0) + (if s.testBit 1 = true then 1 else 0) +
    (if s.testBit 2 = true then 1 else 0) + (if s.testBit 3 = true then 1 else 0) +
    (if s.testBit 4 = true then 1 else 0) + (if s.testBit 5 = true then 1 else 0) +
    (if s.testBit 6 = true then 1 else 0) =
    (s &&& 1) + (((s >>> 1) &&& 1) + (((s >>> 2) &&& 1) + (((s >>> 3) &&& 1) +
    (((s >>> 4) &&& 1) + (((s >>> 5) &&& 1) + ((s >>> 6) &&& 1))))))
  rw [h0, shift_and1_eq_testBit s 1, shift_and1_eq_testBit s 2, shift_and1_eq_testBit s 3,
      shift_and1_eq_testBit s 4, shift_and1_eq_testBit s 5, shift_and1_eq_testBit s 6]
  omega

private theorem unmask7_or32 {m : Nat} :
    unmask7 (m ||| 32) = insert 5 (unmask7 m) := by
  ext a
  simp only [unmask7, mem_filter, mem_univ, true_and, mem_insert, Nat.testBit_or]
  have h32_0 : Nat.testBit 32 0 = false := by decide
  have h32_1 : Nat.testBit 32 1 = false := by decide
  have h32_2 : Nat.testBit 32 2 = false := by decide
  have h32_3 : Nat.testBit 32 3 = false := by decide
  have h32_4 : Nat.testBit 32 4 = false := by decide
  have h32_5 : Nat.testBit 32 5 = true := by decide
  have h32_6 : Nat.testBit 32 6 = false := by decide
  fin_cases a <;> simp [h32_0, h32_1, h32_2, h32_3, h32_4, h32_5, h32_6]

private theorem unmask7_or64 {m : Nat} :
    unmask7 (m ||| 64) = insert 6 (unmask7 m) := by
  ext a
  simp only [unmask7, mem_filter, mem_univ, true_and, mem_insert, Nat.testBit_or]
  have h64_0 : Nat.testBit 64 0 = false := by decide
  have h64_1 : Nat.testBit 64 1 = false := by decide
  have h64_2 : Nat.testBit 64 2 = false := by decide
  have h64_3 : Nat.testBit 64 3 = false := by decide
  have h64_4 : Nat.testBit 64 4 = false := by decide
  have h64_5 : Nat.testBit 64 5 = false := by decide
  have h64_6 : Nat.testBit 64 6 = true := by decide
  fin_cases a <;> simp [h64_0, h64_1, h64_2, h64_3, h64_4, h64_5, h64_6]

private theorem pairCands_aux : ∀ m : Fin 32, pop7 m.val = 2 → m.val ∈ pairCands := by decide

private theorem pairCands_complete {s : Finset (Fin 7)} (hs : s ∈ U0.powersetCard 2) :
    mask7 s ∈ pairCands := by
  rw [mem_powersetCard] at hs
  have h5 : (5 : Fin 7) ∉ s := fun h => by have := hs.1 h; revert this; decide
  have h6 : (6 : Fin 7) ∉ s := fun h => by have := hs.1 h; revert this; decide
  have hlt : mask7 s < 32 := mask7_lt32 h5 h6
  have hpop : pop7 (mask7 s) = 2 := by
    rw [← card_unmask7_eq_pop7, unmask7_mask7, hs.2]
  exact pairCands_aux ⟨mask7 s, hlt⟩ hpop

private theorem dCands_aux :
    ∀ m : Fin 32, pop7 m.val = 3 →
      (if (3 &&& m.val) == 3 then 1 else 0) +
      (if (5 &&& m.val) == 5 then 1 else 0) +
      (if (10 &&& m.val) == 10 then 1 else 0) +
      (if (20 &&& m.val) == 20 then 1 else 0) ≤ 1 →
      m.val ∈ dCands := by decide

private theorem dCands_complete {s : Finset (Fin 7)} (hs : s ∈ U0.powersetCard 3)
    (hsub : (P0.filter (fun p => p ⊆ s)).card ≤ 1) : mask7 s ∈ dCands := by
  rw [mem_powersetCard] at hs
  have h5 : (5 : Fin 7) ∉ s := fun h => by have := hs.1 h; revert this; decide
  have h6 : (6 : Fin 7) ∉ s := fun h => by have := hs.1 h; revert this; decide
  have hlt : mask7 s < 32 := mask7_lt32 h5 h6
  have hpop : pop7 (mask7 s) = 3 := by
    rw [← card_unmask7_eq_pop7, unmask7_mask7, hs.2]
  have hp_card : (P0.filter (fun p => p ⊆ s)).card =
      (if ({0, 1} : Finset (Fin 7)) ⊆ s then 1 else 0) +
      (if ({0, 2} : Finset (Fin 7)) ⊆ s then 1 else 0) +
      (if ({1, 3} : Finset (Fin 7)) ⊆ s then 1 else 0) +
      (if ({2, 4} : Finset (Fin 7)) ⊆ s then 1 else 0) := by
    rw [Finset.card_filter, P0]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    omega
  have hiff : ∀ (a b : Fin 7) (k : Nat), ({a, b} : Finset (Fin 7)) = unmask7 k → k < 128 →
      (({a, b} : Finset (Fin 7)) ⊆ s ↔ ((k &&& mask7 s) == k) = true) := by
    intro a b k hk hkl
    constructor
    · intro hss
      rw [hk, ← unmask7_mask7 s] at hss
      rw [beq_iff_eq]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and]
      by_cases hj : j < 7
      · cases hkj : k.testBit j with
        | false => simp
        | true =>
          have hmem : (⟨j, hj⟩ : Fin 7) ∈ unmask7 (mask7 s) :=
            hss (by simp [unmask7, hkj])
          simp only [unmask7, mem_filter, mem_univ, true_and] at hmem
          simp [hmem]
      · have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hkl
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j)))
        simp [h1]
    · intro hbeq
      rw [hk, ← unmask7_mask7 s]
      exact subset_unmask7_of_and (beq_iff_eq.mp hbeq)
  have h1 := hiff 0 1 3 (by decide) (by decide)
  have h2 := hiff 0 2 5 (by decide) (by decide)
  have h3 := hiff 1 3 10 (by decide) (by decide)
  have h4 := hiff 2 4 20 (by decide) (by decide)
  rw [hp_card] at hsub
  simp only [h1, h2, h3, h4] at hsub
  exact dCands_aux ⟨mask7 s, hlt⟩ hpop hsub

private theorem base13_lt : ∀ m ∈ base13, m < 128 := by decide

private theorem base13_in_target (T : Finset (Finset (Fin 7)))
    (h97 : ({0, 5, 6} : Finset (Fin 7)) ∈ T) (h98 : ({1, 5, 6} : Finset (Fin 7)) ∈ T) :
    ∀ m ∈ base13, unmask7 m ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪ P0 ∪ T) := by
  intro m hm
  have hmem : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64 ∨
      m = 3 ∨ m = 5 ∨ m = 10 ∨ m = 20 ∨ m = 97 ∨ m = 98 := by
    simp only [base13, List.mem_cons, List.not_mem_nil, or_false] at hm; exact hm
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨0, mem_univ _, by decide⟩)))
  · refine mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨1, mem_univ _, by decide⟩)))
  · refine mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨2, mem_univ _, by decide⟩)))
  · refine mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨3, mem_univ _, by decide⟩)))
  · refine mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨4, mem_univ _, by decide⟩)))
  · refine mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨5, mem_univ _, by decide⟩)))
  · refine mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨6, mem_univ _, by decide⟩)))
  · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (by decide)))
  · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (by decide)))
  · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (by decide)))
  · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (by decide)))
  · rw [show unmask7 97 = ({0, 5, 6} : Finset (Fin 7)) by decide]; exact mem_insert_of_mem (mem_union_right _ h97)
  · rw [show unmask7 98 = ({1, 5, 6} : Finset (Fin 7)) by decide]; exact mem_insert_of_mem (mem_union_right _ h98)

private def σ12 : Equiv.Perm (Fin 7) := Equiv.swap 1 2 * Equiv.swap 3 4
private def σ56 : Equiv.Perm (Fin 7) := Equiv.swap 5 6

private theorem σ12_U0 : U0.image σ12 = U0 := by decide
private theorem σ12_P0 : P0.image (fun s => s.image σ12) = P0 := by decide
private theorem σ12_056 : ({0, 5, 6} : Finset (Fin 7)).image σ12 = {0, 5, 6} := by decide
private theorem σ12_256 : ({2, 5, 6} : Finset (Fin 7)).image σ12 = {1, 5, 6} := by decide
private theorem σ12_5 : σ12 5 = 5 := by decide
private theorem σ12_6 : σ12 6 = 6 := by decide

private theorem σ56_P0 : P0.image (fun s => s.image σ56) = P0 := by decide
private theorem σ56_056 : ({0, 5, 6} : Finset (Fin 7)).image σ56 = {0, 5, 6} := by decide
private theorem σ56_156 : ({1, 5, 6} : Finset (Fin 7)).image σ56 = {1, 5, 6} := by decide
private theorem σ56_5 : σ56 5 = 6 := by decide
private theorem σ56_6 : σ56 6 = 5 := by decide
private theorem σ56_on_U0 : ∀ a ∈ U0, σ56 a = a := by decide

private lemma image_finset_inj (σ : Equiv.Perm (Fin 7)) :
    Function.Injective (fun s : Finset (Fin 7) => s.image σ) := by
  intro s t h
  ext x
  have hx := Finset.ext_iff.mp h (σ x)
  simp only [mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] at hx
  exact hx

private lemma image_perm_cancel (σ : Equiv.Perm (Fin 7)) (s : Finset (Fin 7)) :
    (s.image σ).image σ.symm = s := by
  ext x; simp [mem_image]

private lemma image_symm_cancel (σ : Equiv.Perm (Fin 7)) (s : Finset (Fin 7)) :
    (s.image σ.symm).image σ = s := by
  ext x; simp [mem_image]

private lemma transport_graph (σ : Equiv.Perm (Fin 7))
    (P T : Finset (Finset (Fin 7)))
    (hPfix : P.image (fun s => s.image σ) = P)
    (hex : ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) :
    ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T.image (fun s => s.image σ)), ∃ i, L i = r) := by
  obtain ⟨G, L, htri, hdisj, hhall, hcov⟩ := hex
  refine ⟨G, fun i => (L i).image σ, htri, ?_, ?_, ?_⟩
  · intro i j hadj
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hxi
    obtain ⟨b, hb, hab⟩ := mem_image.mp hxj
    have hba : b = a := σ.injective hab
    subst hba
    exact Finset.disjoint_left.mp (hdisj i j hadj) ha hb
  · intro I hI
    have hbi : I.biUnion (fun i => (L i).image σ) = (I.biUnion L).image σ := by
      ext x; simp only [mem_biUnion, mem_image]
      constructor
      · rintro ⟨i, hi, y, hy, rfl⟩; exact ⟨y, ⟨i, hi, hy⟩, rfl⟩
      · rintro ⟨y, ⟨i, hi, hy⟩, rfl⟩; exact ⟨i, hi, y, hy, rfl⟩
    rw [hbi, card_image_of_injective _ σ.injective]
    exact hhall I hI
  · intro r hr
    have hpre : r.image σ.symm ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪ P ∪ T) := by
      rcases mem_insert.mp hr with rfl | hr1
      · refine mem_insert.mpr (Or.inl ?_)
        ext x; simp only [mem_image, mem_univ, true_and, iff_true]; exact ⟨σ x, σ.symm_apply_apply x⟩
      · rcases mem_union.mp hr1 with hr2 | hrT
        · rcases mem_union.mp hr2 with hrS | hrP
          · obtain ⟨a, _, rfl⟩ := mem_image.mp hrS
            exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨σ.symm a, mem_univ _, by simp⟩)))
          · rw [← hPfix] at hrP
            obtain ⟨p, hpP, rfl⟩ := mem_image.mp hrP
            rw [image_perm_cancel]
            exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ hpP))
        · obtain ⟨t, htT, rfl⟩ := mem_image.mp hrT
          rw [image_perm_cancel]
          exact mem_insert_of_mem (mem_union_right _ htT)
    obtain ⟨i, hi⟩ := hcov _ hpre
    refine ⟨i, ?_⟩
    dsimp only
    rw [hi, image_symm_cancel]

private lemma filter_image_perm_card (σ : Equiv.Perm (Fin 7)) (S : Finset (Finset (Fin 7))) (a : Fin 7) :
    ((S.image (fun s => s.image σ)).filter (fun t => a ∈ t)).card =
      (S.filter (fun t => σ.symm a ∈ t)).card := by
  have h : (S.image (fun s => s.image σ)).filter (fun t => a ∈ t) =
      (S.filter (fun t => σ.symm a ∈ t)).image (fun s => s.image σ) := by
    ext t
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, ha⟩
      refine ⟨s, ⟨hs, ?_⟩, rfl⟩
      obtain ⟨x, hx, hxa⟩ := mem_image.mp ha
      have : x = σ.symm a := by rw [← hxa, σ.symm_apply_apply]
      rwa [← this]
    · rintro ⟨s, ⟨hs, ha⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, mem_image.mpr ⟨σ.symm a, ha, σ.apply_symm_apply a⟩⟩
  rw [h, card_image_of_injective _ (image_finset_inj σ)]

private lemma filter_subset_perm_card (σ : Equiv.Perm (Fin 7))
    (P : Finset (Finset (Fin 7))) (hPfix : P.image (fun s => s.image σ) = P) (t : Finset (Fin 7)) :
    (P.filter (fun p => p ⊆ t.image σ)).card = (P.filter (fun p => p ⊆ t)).card := by
  conv_lhs => rw [← hPfix]
  have h : (P.image (fun s => s.image σ)).filter (fun p => p ⊆ t.image σ) =
      (P.filter (fun p => p ⊆ t)).image (fun s => s.image σ) := by
    ext q
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hsub⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      intro x hx
      have h1 : σ x ∈ t.image σ := hsub (mem_image_of_mem σ hx)
      obtain ⟨y, hy, hyx⟩ := mem_image.mp h1
      rwa [σ.injective hyx] at hy
    · rintro ⟨p, ⟨hp, hsub⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, image_subset_image hsub⟩
  rw [h, card_image_of_injective _ (image_finset_inj σ)]

private theorem bridge_h1_ordered
    (A D Y Z : Finset (Finset (Fin 7)))
    (hAeq : A = {{0, 5, 6}, {1, 5, 6}})
    (d0 : Finset (Fin 7)) (hDeq : D = {d0}) (hd0_in : d0 ∈ U0.powersetCard 3)
    (y0 y1 y2 z0 z1 z2 : Nat)
    (hy0 : y0 ∈ pairCands) (hy1 : y1 ∈ pairCands) (hy2 : y2 ∈ pairCands)
    (hylt : y0 < y1 ∧ y1 < y2)
    (hz0 : z0 ∈ pairCands) (hz1 : z1 ∈ pairCands) (hz2 : z2 ∈ pairCands)
    (hzlt : z0 < z1 ∧ z1 < z2)
    (hlex : lexKey y0 y1 y2 ≤ lexKey z0 z1 z2)
    (hYeq : Y = {insert 5 (unmask7 y0), insert 5 (unmask7 y1), insert 5 (unmask7 y2)})
    (hZeq : Z = {insert 6 (unmask7 z0), insert 6 (unmask7 z1), insert 6 (unmask7 z2)})
    (hdeg : ∀ a, (P0.filter (fun p => a ∈ p)).card + ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card = 5)
    (hsub : ∀ t ∈ A ∪ D ∪ Y ∪ Z, (P0.filter (fun p => p ⊆ t)).card ≤ 1)
    (hex : ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P0 ∪ (A ∪ D ∪ Y ∪ Z)), ∃ i, L i = r)) :
    False := by
  have hp_lt32 : ∀ m ∈ pairCands, m < 32 := by decide
  have hy0_lt := hp_lt32 y0 hy0; have hy1_lt := hp_lt32 y1 hy1; have hy2_lt := hp_lt32 y2 hy2
  have hz0_lt := hp_lt32 z0 hz0; have hz1_lt := hp_lt32 z1 hz1; have hz2_lt := hp_lt32 z2 hz2
  have hd0_T : d0 ∈ A ∪ D ∪ Y ∪ Z :=
    mem_union_left _ (mem_union_left _ (mem_union_right _ (by rw [hDeq]; exact mem_singleton_self d0)))
  have hd0_cand : mask7 d0 ∈ dCands := dCands_complete hd0_in (hsub d0 hd0_T)
  have h_not5_um : ∀ m < 32, (5 : Fin 7) ∉ unmask7 m := fun m hm h => by
    simp only [unmask7, mem_filter, mem_univ, true_and] at h
    change m.testBit 5 = true at h
    have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (by decide : 32 ≤ 2 ^ 5))
    rw [hf] at h; cases h
  have h_not6_um : ∀ m < 32, (6 : Fin 7) ∉ unmask7 m := fun m hm h => by
    simp only [unmask7, mem_filter, mem_univ, true_and] at h
    change m.testBit 6 = true at h
    have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (by decide : 32 ≤ 2 ^ 6))
    rw [hf] at h; cases h
  have h56_A : ∀ s ∈ A, (5 : Fin 7) ∈ s ∧ (6 : Fin 7) ∈ s := by
    intro s hs; rw [hAeq] at hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl <;> decide
  have h56_D : ∀ s ∈ D, (5 : Fin 7) ∉ s ∧ (6 : Fin 7) ∉ s := by
    intro s hs; rw [hDeq, mem_singleton] at hs; subst hs
    have hss := (mem_powersetCard.mp hd0_in).1
    exact ⟨fun h => by have := hss h; revert this; decide,
           fun h => by have := hss h; revert this; decide⟩
  have h56_Y : ∀ s ∈ Y, (5 : Fin 7) ∈ s ∧ (6 : Fin 7) ∉ s := by
    intro s hs; rw [hYeq] at hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;>
      exact ⟨mem_insert_self _ _, fun h => by
        rcases mem_insert.mp h with h65 | h6
        · exact absurd h65 (by decide)
        · exact h_not6_um _ (by assumption) h6⟩
  have h56_Z : ∀ s ∈ Z, (5 : Fin 7) ∉ s ∧ (6 : Fin 7) ∈ s := by
    intro s hs; rw [hZeq] at hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;>
      exact ⟨fun h => by
        rcases mem_insert.mp h with h56 | h5
        · exact absurd h56 (by decide)
        · exact h_not5_um _ (by assumption) h5, mem_insert_self _ _⟩
  have hdisj_AD : Disjoint A D := Finset.disjoint_left.mpr (fun s h1 h2 => (h56_D s h2).1 (h56_A s h1).1)
  have hdisj_ADY : Disjoint (A ∪ D) Y := Finset.disjoint_left.mpr (fun s h1 h2 => by
    rcases mem_union.mp h1 with hA | hD
    · exact (h56_Y s h2).2 (h56_A s hA).2
    · exact (h56_D s hD).1 (h56_Y s h2).1)
  have hdisj_ADYZ : Disjoint (A ∪ D ∪ Y) Z := Finset.disjoint_left.mpr (fun s h1 h2 => by
    rcases mem_union.mp h1 with hAD | hY
    · rcases mem_union.mp hAD with hA | hD
      · exact (h56_Z s h2).1 (h56_A s hA).1
      · exact (h56_D s hD).2 (h56_Z s h2).2
    · exact (h56_Z s h2).1 (h56_Y s hY).1)
  have hcard3 : ∀ (s0 s1 s2 : Finset (Fin 7)) (a : Fin 7),
      s0 ≠ s1 → s0 ≠ s2 → s1 ≠ s2 →
      (({s0, s1, s2} : Finset (Finset (Fin 7))).filter (fun t => a ∈ t)).card =
        (if a ∈ s0 then 1 else 0) + (if a ∈ s1 then 1 else 0) + (if a ∈ s2 then 1 else 0) := by
    intro s0 s1 s2 a h01 h02 h12
    rw [Finset.card_filter]
    have h1 : s0 ∉ ({s1, s2} : Finset (Finset (Fin 7))) := by simp [h01, h02]
    have h2 : s1 ∉ ({s2} : Finset (Finset (Fin 7))) := by simp [h12]
    rw [sum_insert h1, sum_insert h2, sum_singleton]
    omega
  have hne_ins5 : ∀ {u v : Nat}, u < 32 → v < 32 → u ≠ v →
      insert (5 : Fin 7) (unmask7 u) ≠ insert 5 (unmask7 v) := by
    intro u v hu hv huv heq
    apply huv
    apply unmask7_injective (by omega) (by omega)
    ext x
    by_cases hx5 : x = 5
    · subst hx5; simp [h_not5_um u hu, h_not5_um v hv]
    · have h := Finset.ext_iff.mp heq x
      simp only [mem_insert, hx5, false_or] at h
      exact h
  have hne_ins6 : ∀ {u v : Nat}, u < 32 → v < 32 → u ≠ v →
      insert (6 : Fin 7) (unmask7 u) ≠ insert 6 (unmask7 v) := by
    intro u v hu hv huv heq
    apply huv
    apply unmask7_injective (by omega) (by omega)
    ext x
    by_cases hx6 : x = 6
    · subst hx6; simp [h_not6_um u hu, h_not6_um v hv]
    · have h := Finset.ext_iff.mp heq x
      simp only [mem_insert, hx6, false_or] at h
      exact h
  have hdeg_at : ∀ a : Fin 7, a.val < 5 →
      (if (mask7 d0).testBit a.val then 1 else 0) +
      (if y0.testBit a.val then 1 else 0) + (if y1.testBit a.val then 1 else 0) + (if y2.testBit a.val then 1 else 0) +
      (if z0.testBit a.val then 1 else 0) + (if z1.testBit a.val then 1 else 0) + (if z2.testBit a.val then 1 else 0) =
      5 - (P0.filter (fun p => a ∈ p)).card - (A.filter (fun t => a ∈ t)).card := by
    intro a ha5
    have hda := hdeg a
    have hsplit : ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card =
        (A.filter (fun t => a ∈ t)).card + (D.filter (fun t => a ∈ t)).card +
        (Y.filter (fun t => a ∈ t)).card + (Z.filter (fun t => a ∈ t)).card := by
      rw [filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj_ADYZ)]
      rw [filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj_ADY)]
      rw [filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj_AD)]
    have hDc : (D.filter (fun t => a ∈ t)).card = if (mask7 d0).testBit a.val then 1 else 0 := by
      rw [hDeq, Finset.card_filter, sum_singleton]
      simp [mask7_testBit_iff]
    have ha5ne : a ≠ 5 := fun e => by rw [e] at ha5; exact absurd ha5 (by decide)
    have ha6ne : a ≠ 6 := fun e => by rw [e] at ha5; exact absurd ha5 (by decide)
    have hYc : (Y.filter (fun t => a ∈ t)).card =
        (if y0.testBit a.val then 1 else 0) + (if y1.testBit a.val then 1 else 0) + (if y2.testBit a.val then 1 else 0) := by
      rw [hYeq, hcard3 _ _ _ a (hne_ins5 hy0_lt hy1_lt (by omega)) (hne_ins5 hy0_lt hy2_lt (by omega)) (hne_ins5 hy1_lt hy2_lt (by omega))]
      simp only [mem_insert, ha5ne, false_or, unmask7, mem_filter, mem_univ, true_and]
    have hZc : (Z.filter (fun t => a ∈ t)).card =
        (if z0.testBit a.val then 1 else 0) + (if z1.testBit a.val then 1 else 0) + (if z2.testBit a.val then 1 else 0) := by
      rw [hZeq, hcard3 _ _ _ a (hne_ins6 hz0_lt hz1_lt (by omega)) (hne_ins6 hz0_lt hz2_lt (by omega)) (hne_ins6 hz1_lt hz2_lt (by omega))]
      simp only [mem_insert, ha6ne, false_or, unmask7, mem_filter, mem_univ, true_and]
    rw [hsplit, hDc, hYc, hZc] at hda
    omega
  have hdegOK : degOK (mask7 d0) y0 y1 y2 z0 z1 z2 = true := by
    have h0 := hdeg_at 0 (by decide)
    have h1 := hdeg_at 1 (by decide)
    have h2 := hdeg_at 2 (by decide)
    have h3 := hdeg_at 3 (by decide)
    have h4 := hdeg_at 4 (by decide)
    have hp0 : (P0.filter (fun p => (0 : Fin 7) ∈ p)).card = 2 := by decide
    have hp1 : (P0.filter (fun p => (1 : Fin 7) ∈ p)).card = 2 := by decide
    have hp2 : (P0.filter (fun p => (2 : Fin 7) ∈ p)).card = 2 := by decide
    have hp3 : (P0.filter (fun p => (3 : Fin 7) ∈ p)).card = 1 := by decide
    have hp4 : (P0.filter (fun p => (4 : Fin 7) ∈ p)).card = 1 := by decide
    have ha0 : (A.filter (fun t => (0 : Fin 7) ∈ t)).card = 1 := by rw [hAeq]; decide
    have ha1 : (A.filter (fun t => (1 : Fin 7) ∈ t)).card = 1 := by rw [hAeq]; decide
    have ha2 : (A.filter (fun t => (2 : Fin 7) ∈ t)).card = 0 := by rw [hAeq]; decide
    have ha3 : (A.filter (fun t => (3 : Fin 7) ∈ t)).card = 0 := by rw [hAeq]; decide
    have ha4 : (A.filter (fun t => (4 : Fin 7) ∈ t)).card = 0 := by rw [hAeq]; decide
    rw [hp0, ha0] at h0; rw [hp1, ha1] at h1; rw [hp2, ha2] at h2; rw [hp3, ha3] at h3; rw [hp4, ha4] at h4
    change (if (mask7 d0).testBit 0 = true then 1 else 0) + (if y0.testBit 0 = true then 1 else 0) +
      (if y1.testBit 0 = true then 1 else 0) + (if y2.testBit 0 = true then 1 else 0) +
      (if z0.testBit 0 = true then 1 else 0) + (if z1.testBit 0 = true then 1 else 0) +
      (if z2.testBit 0 = true then 1 else 0) = 5 - 2 - 1 at h0
    change (if (mask7 d0).testBit 1 = true then 1 else 0) + (if y0.testBit 1 = true then 1 else 0) +
      (if y1.testBit 1 = true then 1 else 0) + (if y2.testBit 1 = true then 1 else 0) +
      (if z0.testBit 1 = true then 1 else 0) + (if z1.testBit 1 = true then 1 else 0) +
      (if z2.testBit 1 = true then 1 else 0) = 5 - 2 - 1 at h1
    change (if (mask7 d0).testBit 2 = true then 1 else 0) + (if y0.testBit 2 = true then 1 else 0) +
      (if y1.testBit 2 = true then 1 else 0) + (if y2.testBit 2 = true then 1 else 0) +
      (if z0.testBit 2 = true then 1 else 0) + (if z1.testBit 2 = true then 1 else 0) +
      (if z2.testBit 2 = true then 1 else 0) = 5 - 2 - 0 at h2
    change (if (mask7 d0).testBit 3 = true then 1 else 0) + (if y0.testBit 3 = true then 1 else 0) +
      (if y1.testBit 3 = true then 1 else 0) + (if y2.testBit 3 = true then 1 else 0) +
      (if z0.testBit 3 = true then 1 else 0) + (if z1.testBit 3 = true then 1 else 0) +
      (if z2.testBit 3 = true then 1 else 0) = 5 - 1 - 0 at h3
    change (if (mask7 d0).testBit 4 = true then 1 else 0) + (if y0.testBit 4 = true then 1 else 0) +
      (if y1.testBit 4 = true then 1 else 0) + (if y2.testBit 4 = true then 1 else 0) +
      (if z0.testBit 4 = true then 1 else 0) + (if z1.testBit 4 = true then 1 else 0) +
      (if z2.testBit 4 = true then 1 else 0) = 5 - 1 - 0 at h4
    have hdv : ∀ m : Nat, degVec m =
        (if m.testBit 0 = true then 1 else 0) +
        (if m.testBit 1 = true then 1 else 0) * 8 +
        (if m.testBit 2 = true then 1 else 0) * 64 +
        (if m.testBit 3 = true then 1 else 0) * 512 +
        (if m.testBit 4 = true then 1 else 0) * 4096 := by
      intro m
      unfold degVec
      change (m &&& 1) + ((((m >>> 1) &&& 1) * 8) + ((((m >>> 2) &&& 1) * 64) +
        ((((m >>> 3) &&& 1) * 512) + (((m >>> 4) &&& 1) * 4096)))) = _
      have hm0 := shift_and1_eq_testBit m 0; simp only [Nat.shiftRight_zero] at hm0
      rw [hm0, shift_and1_eq_testBit m 1, shift_and1_eq_testBit m 2,
          shift_and1_eq_testBit m 3, shift_and1_eq_testBit m 4]
      omega
    unfold degOK degTarget
    rw [Nat.beq_eq]
    change degVec (mask7 d0) + degVec y0 + degVec y1 + degVec y2 + degVec z0 + degVec z1 + degVec z2 = 18642
    rw [hdv, hdv, hdv, hdv, hdv, hdv, hdv]
    omega
  obtain ⟨req, t, hreq_len, hreq_mem, hnodup, hcert⟩ :=
    orbit_covered_sound hd0_cand hy0 hy1 hy2 hylt hz0 hz1 hz2 hzlt hlex hdegOK
  obtain ⟨G, L, htri, hdisj, hhall, hcov⟩ := hex
  set ls := base13 ++ req with hls_def
  have hls_len : ls.length = 13 + req.length := by simp [hls_def, base13]; omega
  have hls_lt : ∀ i < 13 + req.length, ls[i]! < 128 := by
    intro i hi
    have hmem : ls[i]! ∈ ls := by
      have hi' : i < ls.length := by omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      simp only [Option.getD_some]
      exact List.getElem_mem hi'
    rw [hls_def, List.mem_append] at hmem
    rcases hmem with hb | hr
    · exact base13_lt _ hb
    · exact (hreq_mem _ hr).2
  have hls_target : ∀ i < 13 + req.length,
      unmask7 ls[i]! ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P0 ∪ (A ∪ D ∪ Y ∪ Z)) := by
    intro i hi
    have hmem : ls[i]! ∈ ls := by
      have hi' : i < ls.length := by omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      simp only [Option.getD_some]
      exact List.getElem_mem hi'
    rw [hls_def, List.mem_append] at hmem
    rcases hmem with hb | hr
    · refine base13_in_target (A ∪ D ∪ Y ∪ Z) ?_ ?_ _ hb
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (by rw [hAeq]; decide)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (by rw [hAeq]; decide)))
    · have hm := (hreq_mem _ hr).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h
      · rw [h, unmask7_mask7]; exact mem_insert_of_mem (mem_union_right _ hd0_T)
      · rw [h, unmask7_or32]
        exact mem_insert_of_mem (mem_union_right _ (mem_union_left _ (mem_union_right _ (by rw [hYeq]; simp))))
      · rw [h, unmask7_or32]
        exact mem_insert_of_mem (mem_union_right _ (mem_union_left _ (mem_union_right _ (by rw [hYeq]; simp))))
      · rw [h, unmask7_or32]
        exact mem_insert_of_mem (mem_union_right _ (mem_union_left _ (mem_union_right _ (by rw [hYeq]; simp))))
      · rw [h, unmask7_or64]
        exact mem_insert_of_mem (mem_union_right _ (mem_union_right _ (by rw [hZeq]; simp)))
      · rw [h, unmask7_or64]
        exact mem_insert_of_mem (mem_union_right _ (mem_union_right _ (by rw [hZeq]; simp)))
      · rw [h, unmask7_or64]
        exact mem_insert_of_mem (mem_union_right _ (mem_union_right _ (by rw [hZeq]; simp)))
  let idx : Nat → Fin 21 := fun i =>
    if h : i < 13 + req.length then Classical.choose (hcov _ (hls_target i h)) else 0
  have hidx_L : ∀ i (hi : i < 13 + req.length), L (idx i) = unmask7 ls[i]! := by
    intro i hi
    simp only [idx, dif_pos hi]
    exact Classical.choose_spec (hcov _ (hls_target i hi))
  have hidx_inj : ∀ i j, i < 13 + req.length → j < 13 + req.length → idx i = idx j → i = j := by
    intro i j hi hj heq
    have hL : unmask7 ls[i]! = unmask7 ls[j]! := by
      rw [← hidx_L i hi, ← hidx_L j hj, heq]
    have hval : ls[i]! = ls[j]! := unmask7_injective (hls_lt i hi) (hls_lt j hj) hL
    have hi' : i < ls.length := by omega
    have hj' : j < ls.length := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at hval
    simp only [Option.getD_some] at hval
    exact (List.Nodup.getElem_inj_iff hnodup).mp hval
  let adj : Nat → Nat → Bool := fun u v => decide (G.Adj (idx u) (idx v))
  refine checkCert_sound hreq_len hcert (adj := adj) ?_ ?_ ?_ ?_ ?_
  · intro u v _ _
    simp only [adj, decide_eq_decide]
    exact G.adj_comm (idx u) (idx v)
  · intro u _
    simp only [adj, decide_eq_false_iff_not]
    exact G.loopless.irrefl (idx u)
  · intro u v hu hv hadj
    simp only [adj, decide_eq_true_eq] at hadj
    have hd := hdisj (idx u) (idx v) hadj
    rw [hidx_L u hu, hidx_L v hv] at hd
    rw [getL_packLabels (by omega) (hls_lt u hu), getL_packLabels (by omega) (hls_lt v hv)]
    exact (disjoint_unmask7_iff (hls_lt u hu)).mp hd
  · intro u v w hu hv hw huv huw
    simp only [adj, decide_eq_true_eq] at huv huw
    simp only [adj, decide_eq_false_iff_not]
    intro hvw
    have hclq : G.IsNClique 3 {idx u, idx v, idx w} := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [mem_coe, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact huv
        · exact huw
        · exact G.adj_comm (idx u) (idx v) |>.mp huv
        · exact absurd rfl hxy
        · exact hvw
        · exact G.adj_comm (idx u) (idx w) |>.mp huw
        · exact G.adj_comm (idx v) (idx w) |>.mp hvw
        · exact absurd rfl hxy
      · have hne1 : idx u ≠ idx v := G.ne_of_adj huv
        have hne2 : idx u ≠ idx w := G.ne_of_adj huw
        have hne3 : idx v ≠ idx w := G.ne_of_adj hvw
        rw [card_insert_of_notMem (by simp [hne1, hne2]),
            card_insert_of_notMem (by simp [hne3]), card_singleton]
    exact htri {idx u, idx v, idx w} hclq
  · intro idxs s hpw hlt hpop hsub_s
    let I : Finset (Fin 21) := (idxs.map idx).toFinset
    have hnd_idxs : idxs.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
    have hnd_map : (idxs.map idx).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd_idxs]
      intro a ha b hb hab
      exact hidx_inj a b (hlt a ha) (hlt b hb) hab
    have hI_card : I.card = idxs.length := by
      rw [List.toFinset_card_of_nodup hnd_map, List.length_map]
    have hbi_sub : I.biUnion L ⊆ unmask7 s := by
      intro x hx
      obtain ⟨v21, hvI, hxv⟩ := mem_biUnion.mp hx
      simp only [I, List.mem_toFinset, List.mem_map] at hvI
      obtain ⟨u, hu, rfl⟩ := hvI
      rw [hidx_L u (hlt u hu)] at hxv
      have hand := hsub_s u hu
      have hult : u < (base13 ++ req).length := by rw [← hls_def, hls_len]; exact hlt u hu
      rw [getL_packLabels hult (hls_lt u (hlt u hu))] at hand
      exact subset_unmask7_of_and hand hxv
    have hnot_clq : ¬ Gᶜ.IsClique (I : Set (Fin 21)) := by
      intro hclq
      have h1 := hhall I hclq
      have h2 : (I.biUnion L).card ≤ pop7 s := by
        rw [← card_unmask7_eq_pop7 s]
        exact card_le_card hbi_sub
      omega
    unfold SimpleGraph.IsClique Set.Pairwise at hnot_clq
    push Not at hnot_clq
    obtain ⟨x, hxI, y, hyI, hxy, hnot_c⟩ := hnot_clq
    have hGxy : G.Adj x y := by
      by_contra hna
      exact hnot_c ⟨hxy, hna⟩
    simp only [I, mem_coe, List.mem_toFinset, List.mem_map] at hxI hyI
    obtain ⟨u, hu, rfl⟩ := hxI
    obtain ⟨v, hv, rfl⟩ := hyI
    exact ⟨u, hu, v, hv, by simp [adj, hGxy]⟩

private lemma extract_pair_masks (k : Fin 7) (hk : k ∉ U0) (S : Finset (Finset (Fin 7)))
    (hS : S ⊆ (U0.powersetCard 2).image (fun p => insert k p)) (hSc : S.card = 3) :
    ∃ m0 m1 m2 : Nat, m0 ∈ pairCands ∧ m1 ∈ pairCands ∧ m2 ∈ pairCands ∧
      (m0 < m1 ∧ m1 < m2) ∧
      S = {insert k (unmask7 m0), insert k (unmask7 m1), insert k (unmask7 m2)} := by
  let S' : Finset (Finset (Fin 7)) := S.image (fun s => s.erase k)
  have hS'_sub : S' ⊆ U0.powersetCard 2 := by
    intro q hq
    obtain ⟨s, hsS, rfl⟩ := mem_image.mp hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (hS hsS)
    have hkp : k ∉ p := fun h => hk ((mem_powersetCard.mp hp).1 h)
    rwa [erase_insert hkp]
  have hS_eq_img : S = S'.image (fun p => insert k p) := by
    ext s
    simp only [S', mem_image]
    constructor
    · intro hs
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (hS hs)
      have hkp : k ∉ p := fun h => hk ((mem_powersetCard.mp hp).1 h)
      exact ⟨p, ⟨insert k p, hs, erase_insert hkp⟩, rfl⟩
    · rintro ⟨q, ⟨s', hs', rfl⟩, rfl⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (hS hs')
      have hkp : k ∉ p := fun h => hk ((mem_powersetCard.mp hp).1 h)
      rwa [erase_insert hkp]
  have hS'_card : S'.card = 3 := by
    have hle1 : S'.card ≤ S.card := card_image_le
    have hle2 : S.card ≤ S'.card := by rw [hS_eq_img]; exact card_image_le
    omega
  let M : Finset Nat := S'.image mask7
  have hM_card : M.card = 3 := by rw [card_image_of_injective _ mask7_injective, hS'_card]
  let L := M.sort (· ≤ ·)
  have hL_len : L.length = 3 := by rw [Finset.length_sort, hM_card]
  have hL_nd : L.Nodup := M.sort_nodup (· ≤ ·)
  have hL_pw : L.Pairwise (· ≤ ·) := M.pairwise_sort (· ≤ ·)
  have hL_mem : ∀ m, m ∈ M ↔ m ∈ L := fun m => (Finset.mem_sort (· ≤ ·)).symm
  match hL : L with
  | [m0, m1, m2] =>
    have hm_mem : ∀ m, m ∈ M ↔ m = m0 ∨ m = m1 ∨ m = m2 := by
      intro m
      rw [hL_mem m]
      simp
    have hM_eq : M = {m0, m1, m2} := by
      ext m; rw [hm_mem]; simp
    have hpw_lt : m0 < m1 ∧ m1 < m2 := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.nodup_cons, not_or] at hL_pw hL_nd
      omega
    have hm_cand : ∀ m ∈ M, m ∈ pairCands := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
      exact pairCands_complete (hS'_sub hp)
    refine ⟨m0, m1, m2, hm_cand m0 (by rw [hM_eq]; simp), hm_cand m1 (by rw [hM_eq]; simp),
      hm_cand m2 (by rw [hM_eq]; simp), hpw_lt, ?_⟩
    have hS'_eq : S' = {unmask7 m0, unmask7 m1, unmask7 m2} := by
      ext p
      constructor
      · intro hp
        have : mask7 p ∈ M := mem_image_of_mem mask7 hp
        rw [hm_mem] at this
        rcases this with h | h | h
        · rw [← unmask7_mask7 p, h]; simp
        · rw [← unmask7_mask7 p, h]; simp
        · rw [← unmask7_mask7 p, h]; simp
      · intro hp
        simp only [mem_insert, mem_singleton] at hp
        have hlt_all : ∀ x ∈ pairCands, x < 128 := by decide
        have hm : mask7 p ∈ M := by
          rcases hp with rfl | rfl | rfl
          · rw [mask7_unmask7 (hlt_all m0 (hm_cand m0 (by rw [hM_eq]; simp))), hM_eq]; simp
          · rw [mask7_unmask7 (hlt_all m1 (hm_cand m1 (by rw [hM_eq]; simp))), hM_eq]; simp
          · rw [mask7_unmask7 (hlt_all m2 (hm_cand m2 (by rw [hM_eq]; simp))), hM_eq]; simp
        obtain ⟨q, hq, hqm⟩ := mem_image.mp hm
        rwa [mask7_injective hqm] at hq
    rw [hS_eq_img, hS'_eq, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  | [] => simp at hL_len
  | [_] => simp at hL_len
  | [_, _] => simp at hL_len
  | _ :: _ :: _ :: _ :: _ => simp at hL_len

private theorem bridge_h1_canon
    (A D Y Z : Finset (Finset (Fin 7)))
    (hD : D ⊆ U0.powersetCard 3)
    (hY : Y ⊆ (U0.powersetCard 2).image (fun p => insert 5 p))
    (hZ : Z ⊆ (U0.powersetCard 2).image (fun p => insert 6 p))
    (hAD : A.card = D.card + 1)
    (hYc : Y.card = 5 - A.card)
    (hZc : Z.card = 5 - A.card)
    (hdeg : ∀ a, (P0.filter (fun p => a ∈ p)).card + ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card = 5)
    (hsub : ∀ t ∈ A ∪ D ∪ Y ∪ Z, (P0.filter (fun p => p ⊆ t)).card ≤ 1)
    (hex : ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P0 ∪ (A ∪ D ∪ Y ∪ Z)), ∃ i, L i = r))
    (hA2 : A.card = 2)
    (h0in : ({0, 5, 6} : Finset (Fin 7)) ∈ A)
    (h1in : ({1, 5, 6} : Finset (Fin 7)) ∈ A) :
    False := by
  have hAeq : A = {{0, 5, 6}, {1, 5, 6}} := by
    have hsubA : ({{0, 5, 6}, {1, 5, 6}} : Finset (Finset (Fin 7))) ⊆ A := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard : ({{0, 5, 6}, {1, 5, 6}} : Finset (Finset (Fin 7))).card = 2 := by decide
    exact (Finset.eq_of_subset_of_card_le hsubA (by omega)).symm
  have hDc : D.card = 1 := by omega
  obtain ⟨d0, hDeq⟩ := Finset.card_eq_one.mp hDc
  have hd0_in : d0 ∈ U0.powersetCard 3 := hD (by rw [hDeq]; exact mem_singleton_self d0)
  obtain ⟨y0, y1, y2, hy0, hy1, hy2, hylt, hYeq⟩ :=
    extract_pair_masks 5 (by decide) Y hY (by omega)
  obtain ⟨z0, z1, z2, hz0, hz1, hz2, hzlt, hZeq⟩ :=
    extract_pair_masks 6 (by decide) Z hZ (by omega)
  by_cases hlex : lexKey y0 y1 y2 ≤ lexKey z0 z1 z2
  · exact bridge_h1_ordered A D Y Z hAeq d0 hDeq hd0_in y0 y1 y2 z0 z1 z2
      hy0 hy1 hy2 hylt hz0 hz1 hz2 hzlt hlex hYeq hZeq hdeg hsub hex
  · have hp_lt32 : ∀ m ∈ pairCands, m < 32 := by decide
    have h_img_um : ∀ m < 32, (unmask7 m).image σ56 = unmask7 m := by
      intro m hm
      have h_mem_U0 : ∀ a : Fin 7, m.testBit a.val = true → a ∈ U0 := by
        intro a ha
        have hlt5 : a.val < 5 := by
          by_contra hge
          have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ a.val)))
          rw [hf] at ha; cases ha
        fin_cases a <;> first | decide | exact absurd hlt5 (by decide)
      ext x
      simp only [mem_image, unmask7, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rwa [σ56_on_U0 a (h_mem_U0 a ha)]
      · intro hx
        exact ⟨x, hx, σ56_on_U0 x (h_mem_U0 x hx)⟩
    have hA_fix : A.image (fun s => s.image σ56) = A := by
      rw [hAeq, image_insert, image_singleton, σ56_056, σ56_156]
    have hD_fix : D.image (fun s => s.image σ56) = D := by
      rw [hDeq, image_singleton]
      congr 1
      ext x
      simp only [mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rwa [σ56_on_U0 a ((mem_powersetCard.mp hd0_in).1 ha)]
      · intro hx
        exact ⟨x, hx, σ56_on_U0 x ((mem_powersetCard.mp hd0_in).1 hx)⟩
    have hY_img : Y.image (fun s => s.image σ56) =
        {insert 6 (unmask7 y0), insert 6 (unmask7 y1), insert 6 (unmask7 y2)} := by
      rw [hYeq]
      simp only [image_insert, image_singleton, σ56_5,
        h_img_um y0 (hp_lt32 y0 hy0), h_img_um y1 (hp_lt32 y1 hy1), h_img_um y2 (hp_lt32 y2 hy2)]
    have hZ_img : Z.image (fun s => s.image σ56) =
        {insert 5 (unmask7 z0), insert 5 (unmask7 z1), insert 5 (unmask7 z2)} := by
      rw [hZeq]
      simp only [image_insert, image_singleton, σ56_6,
        h_img_um z0 (hp_lt32 z0 hz0), h_img_um z1 (hp_lt32 z1 hz1), h_img_um z2 (hp_lt32 z2 hz2)]
    set Y' := Z.image (fun s => s.image σ56)
    set Z' := Y.image (fun s => s.image σ56)
    have hT_eq : A ∪ D ∪ Y' ∪ Z' = (A ∪ D ∪ Y ∪ Z).image (fun s => s.image σ56) := by
      simp only [image_union, hA_fix, hD_fix, Y', Z']
      ext s; simp only [mem_union]; tauto
    refine bridge_h1_ordered A D Y' Z' hAeq d0 hDeq hd0_in z0 z1 z2 y0 y1 y2
      hz0 hz1 hz2 hzlt hy0 hy1 hy2 hylt (by omega) hZ_img hY_img ?_ ?_ ?_
    · intro a
      rw [hT_eq, filter_image_perm_card]
      have hP : (P0.filter (fun p => a ∈ p)).card = (P0.filter (fun p => σ56.symm a ∈ p)).card := by
        conv_lhs => rw [← σ56_P0]
        exact filter_image_perm_card σ56 P0 a
      rw [hP]
      exact hdeg (σ56.symm a)
    · intro t ht
      rw [hT_eq] at ht
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      rw [filter_subset_perm_card σ56 P0 σ56_P0 s]
      exact hsub s hs
    · rw [hT_eq]
      exact transport_graph σ56 P0 (A ∪ D ∪ Y ∪ Z) σ56_P0 hex

theorem bridge_main
    (A D Y Z : Finset (Finset (Fin 7)))
    (hD : D ⊆ U0.powersetCard 3)
    (hY : Y ⊆ (U0.powersetCard 2).image (fun p => insert 5 p))
    (hZ : Z ⊆ (U0.powersetCard 2).image (fun p => insert 6 p))
    (hAD : A.card = D.card + 1)
    (hYc : Y.card = 5 - A.card)
    (hZc : Z.card = 5 - A.card)
    (hdeg : ∀ a, (P0.filter (fun p => a ∈ p)).card + ((A ∪ D ∪ Y ∪ Z).filter (fun t => a ∈ t)).card = 5)
    (hsub : ∀ t ∈ A ∪ D ∪ Y ∪ Z, (P0.filter (fun p => p ⊆ t)).card ≤ 1)
    (hex : ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P0 ∪ (A ∪ D ∪ Y ∪ Z)), ∃ i, L i = r))
    (hA2 : A.card = 2)
    (h0in : ({0, 5, 6} : Finset (Fin 7)) ∈ A)
    (h12 : ({1, 5, 6} : Finset (Fin 7)) ∈ A ∨ ({2, 5, 6} : Finset (Fin 7)) ∈ A) :
    False := by
  rcases h12 with h1in | h2in
  · exact bridge_h1_canon A D Y Z hD hY hZ hAD hYc hZc hdeg hsub hex hA2 h0in h1in
  · let f : Finset (Fin 7) → Finset (Fin 7) := fun s => s.image σ12
    have hT_eq : A.image f ∪ D.image f ∪ Y.image f ∪ Z.image f = (A ∪ D ∪ Y ∪ Z).image f := by
      simp only [image_union]
    refine bridge_h1_canon (A.image f) (D.image f) (Y.image f) (Z.image f) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      have htp := mem_powersetCard.mp (hD ht)
      refine mem_powersetCard.mpr ⟨?_, by rw [card_image_of_injective _ σ12.injective, htp.2]⟩
      rw [← σ12_U0]; exact image_subset_image htp.1
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (hY ht)
      refine mem_image.mpr ⟨p.image σ12, ?_, by simp [f, image_insert, σ12_5]⟩
      have hpp := mem_powersetCard.mp hp
      refine mem_powersetCard.mpr ⟨?_, by rw [card_image_of_injective _ σ12.injective, hpp.2]⟩
      rw [← σ12_U0]; exact image_subset_image hpp.1
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (hZ ht)
      refine mem_image.mpr ⟨p.image σ12, ?_, by simp [f, image_insert, σ12_6]⟩
      have hpp := mem_powersetCard.mp hp
      refine mem_powersetCard.mpr ⟨?_, by rw [card_image_of_injective _ σ12.injective, hpp.2]⟩
      rw [← σ12_U0]; exact image_subset_image hpp.1
    · rw [card_image_of_injective _ (image_finset_inj σ12), card_image_of_injective _ (image_finset_inj σ12)]; exact hAD
    · rw [card_image_of_injective _ (image_finset_inj σ12), card_image_of_injective _ (image_finset_inj σ12)]; exact hYc
    · rw [card_image_of_injective _ (image_finset_inj σ12), card_image_of_injective _ (image_finset_inj σ12)]; exact hZc
    · intro a
      rw [hT_eq, filter_image_perm_card]
      have hP : (P0.filter (fun p => a ∈ p)).card = (P0.filter (fun p => σ12.symm a ∈ p)).card := by
        conv_lhs => rw [← σ12_P0]
        exact filter_image_perm_card σ12 P0 a
      rw [hP]
      exact hdeg (σ12.symm a)
    · intro t ht
      rw [hT_eq] at ht
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      rw [filter_subset_perm_card σ12 P0 σ12_P0 s]
      exact hsub s hs
    · rw [hT_eq]
      exact transport_graph σ12 P0 (A ∪ D ∪ Y ∪ Z) σ12_P0 hex
    · rw [card_image_of_injective _ (image_finset_inj σ12)]; exact hA2
    · rw [← σ12_056]; exact mem_image_of_mem f h0in
    · rw [← σ12_256]; exact mem_image_of_mem f h2in

end R38H1Bridge

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro A D Y Z
  dsimp only
  intro _hA hD hY hZ hAD hYc hZc _hTc hdeg hsub hex hA2 h0in h12
  exact R38H1Bridge.bridge_main A D Y Z hD hY hZ hAD hYc hZc hdeg hsub hex hA2 h0in h12
