import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

namespace R38Core

def base13 : List Nat := [1, 2, 4, 8, 16, 32, 64, 3, 5, 10, 20, 97, 104]
def dCands : List Nat := [13, 19, 25]
def pairCands : List Nat := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24]

def lexKey (a b c : Nat) : Nat := Nat.add (Nat.add (Nat.mul a 1024) (Nat.mul b 32)) c

def degVec (m : Nat) : Nat :=
  Nat.add (Nat.land m 1) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight m 1) 1) 8)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight m 2) 1) 64)
  (Nat.add (Nat.mul (Nat.land (Nat.shiftRight m 3) 1) 512)
           (Nat.mul (Nat.land (Nat.shiftRight m 4) 1) 4096))))

def degTarget : Nat := 18138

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

def initNoBase13 : Nat := 0x1a68019e1005140128a00d8500b8301840018200041001208005040028200981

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
  (evalStream L n 92 0 no0 code).isSome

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
  cases he : evalStream (packLabels (base13 ++ req)) (13 + req.length) 92 0 (initNoFast (packLabels (base13 ++ req)) (13 + req.length)) code with
  | none => rw [he] at hc; cases hc
  | some rem =>
    exact evalStream_sound (by omega) hsym htri hhall 92 0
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
private def tr_1 : List Nat × Nat := ([35,42], 0xe6a4e1aac)
private def tr_2 : List Nat × Nat := ([42,74], 0xe6b123ba8)
private def tr_3 : List Nat × Nat := ([42,44,76], 0x1ee6b123db8)
private def tr_4 : List Nat × Nat := ([13,76,84], 0x1ee6a902d74)
private def tr_5 : List Nat × Nat := ([19,74,82], 0x1ee6a4e1d6c)
private def tr_6 : List Nat × Nat := ([42,50,82,88], 0x20f73589de8)
private def tr_7 : List Nat × Nat := ([50,56,82,88], 0x20f73589de8)
private def tr_8 : List Nat × Nat := ([50,56,74,82], 0x20f73589de8)
private def tr_9 : List Nat × Nat := ([50,52,82,84], 0x20f73544dd8)
private def tr_10 : List Nat × Nat := ([19,35,50], 0xf734e1acc)
private def tr_11 : List Nat × Nat := ([19,42,50], 0x1ee6a4e1cec)
private def tr_12 : List Nat × Nat := ([42,56,88], 0x1ee6b123de8)
private def tr_13 : List Nat × Nat := ([35,38,70], 0x1ee6ad07d9c)
private def tr_14 : List Nat × Nat := ([25,76,81,84], 0x20f73548d74)
private def tr_15 : List Nat × Nat := ([19,37,38], 0x34e4042608e45ee41c5539c508805441328414810185102)
private def tr_16 : List Nat × Nat := ([19,38,49], 0x720e5154e05055c51062628621ca90a25e52023129271441898014480a14a0d071060740621c4b4e4042672422015104ca1050041502030a204708183082)
private def tr_17 : List Nat × Nat := ([25,38,76,82], 0x8188194819888cc15e618a4c30e2984b8a20c4c514f30c5260430d2184c0c40ca46245305287598a0984c5a062065206622f30c52618700c24060a606e28831300289014294190624640ad20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_18 : List Nat × Nat := ([19,41,44,50,76,82], 0x8bdcc58f6d02b1b2835670ee6b0c91858a186)
private def tr_19 : List Nat × Nat := ([38,41,70], 0x3927282ab0672a938c1059c7092544902f6b1220edc914d2883131450ca15c51822928e030481815cc594174b0134a20c4c00a24050a506118148c2c50c30041502030a204708183082)
private def tr_20 : List Nat × Nat := ([13,35,38], 0x3503041a05035ee41c353a0304605230b1430c708183082)
private def tr_21 : List Nat × Nat := ([25,38,44,49], 0x794628b0214690a26052023129271441898014480a14a0c8312d20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_22 : List Nat × Nat := ([25,38,44,50], 0x102903190229171441898a29ee494757024957b923155c914470d839440d6ce24f724a3ab8124abdc918aae48a2386c1ca292b67120a8aa8388a45e518a2c28a094694390624640ad20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_23 : List Nat × Nat := ([25,38,50,52,74,76], 0x1a4182191c41b07b944ad9c4a5173123db9c384402a2099420a08c0a46162861902030a204708183082)
private def tr_24 : List Nat × Nat := ([13,38,49,50], 0x10728a2ad80a8ab8a20c4c50c4289794808c4a49c510626005120285283839420d6ca0c080983ce40567004239141c4181ce28680ad40c106a0708805441328414118148c2c50c30041502030a204708183082)
private def tr_25 : List Nat × Nat := ([19,35,52,84], 0x828c49501188c14614a86145519598a0984c5a0a30a5400a3203093036a907052ea04551d7a8a48d1458e522e3941119cb3548382970aa3a55017a8a28d1459c728623396014480a14a0da7202133921100a88265082902030a204708183082)
private def tr_26 : List Nat × Nat := ([38,49,82,84], 0x3cc40ca414c44a60ab31413098b41cb4141ba818150c00c1ea206d68062a82b948282b5516220aa904042a8246501828c29514680612606520569441898a188512e29011894934a20c4c00a24050a50622015104ca1050041502030a204708183082)
private def tr_27 : List Nat × Nat := ([13,81,82,84], 0x1079841b585182c1ea106d65060402c1c8302d5802828c29514688832430971880944c4a0f30836b008058394805ab0046501828c29514680612030530303c4bdc7202d378211c8a0e20c0e71434056a06083503a0e52096aa0908805441328414118148c2c50c30041502030a204708183082)
private def tr_28 : List Nat × Nat := ([25,44,50,70], 0xe28c5160428d2144bca40c64524e28c5160628981841918c28a60a128d287598a0984c5a0610646006120305303794818c81948b8a3145851c0289014294190624640ad20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_29 : List Nat × Nat := ([13,38,41], 0x720e50d4e08e55c51062628a1a0a8ca15e51822928e71441898014480a14a0d071060738a1a02b503041a81c118148c2c50c30041502030a204708183082)
private def tr_30 : List Nat × Nat := ([19,70,81], 0x720e6158e05065c61064630621cc90c25e62025131271841918018480c14c0d071060740621c4b4e4042672422015104ca1050041502030a204708183082)
private def tr_31 : List Nat × Nat := ([38,49,52], 0x7b905056a05e05ed50835b3c315415a5106262867a8a28d1458882a4289714808c4a49a5106260051202852837b948256a82422015104ca1050041502030a204708183082)
private def tr_32 : List Nat × Nat := ([70,81,84], 0x7b90605aa05e05ed50836b3c319415a6106463067a8c29514688832430971880944c49a6106460061203053037b94825aa82422015104ca1050041502030a204708183082)
private def tr_33 : List Nat × Nat := ([70,81,82], 0x3dc7302d308732f71c80b4ce49ed51856b015197b5420daca0c078978369841918c188612e31012898934c20c8c00c24060a60622015104ca1050041502030a204708183082)
private def tr_34 : List Nat × Nat := ([38,49,70,82], 0x40c40ca414c44a60ab31413098b3cc20c8c00c24060a606520569441898a188512e29011894934a20c4c00a24050a50622015104ca1050041502030a204708183082)
private def tr_35 : List Nat × Nat := ([19,38,41,44], 0x10724a1ab8124ab8a20c4c5143285794608a4a39c510626005120285283839220d5c914080583d03055b004140d41c4181d0188712d3901099c908805441328414118148c2c50c30041502030a204708183082)
private def tr_36 : List Nat × Nat := ([25,73,82,84], 0x3cc40ca40cc44660ae30c12498741cd40c1ae8180d0c00c1ea206d68061a82b5481829d50e2206a904042a8246501828c295146806126063205690608648384402a2099420a08c0a46162861902030a204708183082)
private def tr_37 : List Nat × Nat := ([19,52,56,73,74,84], 0xd520e0a5c628eb14064f73144df18a8ec2318316736d6c3c339981860924c3a0c598174b0149ee6289be076293b08c60c59cdb5b0f28e65aa41c14ba8f194064a30a5451a0184981b4e404267251824e3b2ce384402a2099420a08c0a46162861902030a204708183082)
private def tr_38 : List Nat × Nat := ([25,81,82,84], 0x35481829d02a1a150183d440daca0c08058390605ab004441971880944c49aa40c14e8150d83d440daca0c08058394805ab0046501828c29514680612606440d1902b483043241d072904b550484402a2099420a08c0a46162861902030a204708183082)
private def tr_39 : List Nat × Nat := ([19,38,41,50,76,84,88], 0x22618a4c0a61a5309598a0984c594602a41010aa81050460520632206114894625c51062628a1942bca3045251ce288313002890142941a0e20c0e80c438969c8084ce4a728a8d6e28d08805441328414118148c2c50c30041502030a204708183082)
private def tr_40 : List Nat × Nat := ([25,38,41,52,84], 0x8a8c29502a8c94c2566282613166a903053a1103548202154123280c54614a8a34030930371441898a28aa1b051491a28b0ca44650af28c11494738a20c4c00a24050a506d20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_41 : List Nat × Nat := ([25,38,42,49,70], 0x720e5154e05055071060740621ca90e25a939034d9c915a160d62ca0de5a59c5106262862a48bd251c5492c428d2144c0a40462524e2883130028901429418c815a41821920e1100a8826508282c0317b9890edcc0c118148c2c50c30041502030a204708183082)
private def tr_42 : List Nat × Nat := ([25,38,50,52,73,74,84], 0x794818c81148b8a20c4c51512858b1662dd312ca3159a8c49514686623130c1249873ca40c6408a45c51062628a8942c58b316e9896518acd4614a8a3403093031902b483043241d07b945ad94584402a2099420a945270d9710c118148c2c50c30041502030a204708183082)
private def tr_43 : List Nat × Nat := ([19,38,50,52], 0x41ee506b60aa0b07b8a1ad8a18100b07b544066f004e41ca2a9c0a0ab8a20c4c50cd2897b4e50566d2ca3957b9aa3873751e0282a81b8a20c4c00a24050a5068388303a0310e25a72021339283dca2d6ca2c278183dca156cf15073548166ed1422015104ca1050041502030a204708183082)
private def tr_44 : List Nat × Nat := ([25,37,44,50,74,82], 0x3ca3145810a34851302903191494a0b3903b9835911ac2b165182e958e11c8a0e20c0e71454050946943b905044a82d029031903291794628b0a380512028528320c48c815a41821920e1100a8826508282c0328c1890ef4c0c118148c2c50c30041502030a204708183082)
private def tr_45 : List Nat × Nat := ([25,37,38,70,82], 0xf71ca1a9c3382c0c20c8c60c23952984bca20c4c51513103290231181841918c28a60a50ee5a0c0b95c68a832b31413098b40c20c8c00c24060a606e414112a0b3ca20c4c00a24050a506320569060864839ee41c5539c508805441328414118148c2c50c30041502030a204708183082)
private def tr_46 : List Nat × Nat := ([25,44,50,76,82], 0x1c518a2c0851a4289794818c8a4a262065206623030c52618714c25c518a2c28a298284a34a1d6628261316898819481988c0c3149861c03090182981bca40c640ca45c518a2c28e014480a14a0c83123205690608648384402a2099420a08c0a46162861902030a204708183082)
private def tr_47 : List Nat × Nat := ([25,38,42,52,70,81,88], 0x3907286a70472a83883039c519054c80b2520c2b55068b21326b16506f322ce288313145154660a29234516334a98a44c50ab31413098b44c20c8c60c430991880944c4a261064600612030530371441898014480a14a0e726b166de5a684402a2099420a0b00c5ee6243b73030041502030a204708183082)
private def tr_48 : List Nat × Nat := ([25,38,49,50,74,84], 0x41e7282b30872b079c80acce4850030728a2ada028ca2b251892a28d14c45662826131683945156c054560e50835b283020260f390159c010ce45271820b38e3240c5260c94934030530371441898a188512f29011894938a20c4c00a24050a506d20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_49 : List Nat × Nat := ([19,35,44,52,76,82,88], 0x138a8c3b702a8c94c3566282613169ca2a49b5e00a3204993030292a4e30416904550d29c6b165182e928e5300b548382975022a8ec1452468a2c729171ca088ce59aa41c14b8551d2a80c1451468a2ce3943119cb00a24050a506d3901099c94e307b15be31508805441328414158d939ab3877358608c0a46162861902030a204708183082)
private def tr_50 : List Nat × Nat := ([25,37,50,70,76,82], 0x918819481188c0c20c8c6151824c3b38124cc4c31498614130d3078c123159c914480d941440dad024050552080855408a822e414512a0b10a25e520632292918819481188c0c20c8c6145305598a0984c58250250f030832300309018298190624640ad20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_51 : List Nat × Nat := ([19,38,41,52,74,84,88], 0x1251852a055192984acc504c262d39418a26f81d8a4ec2317b1672ed6c3c28958b9891076e88a2a44bd27282ab49651cab5483829751e3280c94614a8a3464818a4c192926806120305303828a48d14584522e2883131450ca15e51822928e030481815ec594174b0138a20c4c00a24050a506d3901099c908805441328414118148c2c50c30041502030a204708183082)
private def tr_52 : List Nat × Nat := ([19,38,41,56,76,82,84], 0x1130c5260530d2984acc504c262d38c18616f8020641013079060ae6008cf22620d91881948c49040aa41010aa093d8b316e979a198ac4c3149861c65019a8c29514680612030530328c4b8a20c4c5143285794608a4a380c12f62ca0ba5809c51062600512028528341c4181d0188712d3901099c908805441328414118148c2c50c30041502030a204708183082)
private def tr_53 : List Nat × Nat := ([25,35,38,52,74,84], 0x928c49501188c94614a86145519828a28d145a4a30a540aa33051491a28b14c244522516b31413098b4145246808a460a28a3428a328ab0c51cd062ca30d6a903053aa1c728d49c6082ce38ca03251852a28d19206293064a49a018480c14c0dc72822339679441898014480a14a0d441328414140d7b9070d4e80c118148c2c50c30041502030a204708183082)
private def tr_54 : List Nat × Nat := ([25,38,44,74,81,82], 0xd49c80a6c19c8a4e3041671d289cc1b4c21ccca27206d33921c42c5ac58c1bcc47116362d62c80de5649a60b16b16606f2d3426111300c1ee6245b73050122520c9013282481b6a048c923049872524d10c3626202513126a4e4053619246462065231219c8a4e3041671c6481824c1929268060a6063205690608648384402a2099420a941a93875b68608c0a46162861902030a204708183082)
private def tr_55 : List Nat × Nat := ([19,35,52,56,70,76,88], 0x40a41c701ca34e41a938c1059c745aa41cdab826998a0e6158e61494199452838b4f4a29ca2a49b5e49a02928122520caa325399598a0984c5a26106460061203053036a907152ed14d520e0a5d408aa3af51491a28b1ca45c7282233966a907052e15474aa02f51451a28b38e50c4672c02890142941924748712d3901099c94e507a89be48908805441328414118148c2c50c30041502030a204708183082)
private def tr_56 : List Nat × Nat := ([25,52,70,84], 0x1051892a02311828c2950c28aa32b31413098b30c51cd028c55461b051892a28d08c45e61064630a828c49501188c14614a86145519618a39a0c58261a60ea28d6a903053aa1c440d52080855048aa02506e51451a28b414614a815464a612b31413098b39452468a2c22911140945bcc20c8c00c24060a606d20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_57 : List Nat × Nat := ([25,35,44,52,74,82,84], 0x4d4624a808c466a30a5430a2a8cc1451468a2d351852a05519828a48d1458a612229128b598a0984c598628e680861b231032918928c560a292345161148bca31458514728d49c6082ce3a6a30a5451a3240c5260c9493403090182981b8e5044672cd52060a742206a904042a824550d794628b0a38aa03051451a28b00a24a0c83123205690608648384402a2099420a08c0a46162861902030a204708183082)
private def tr_58 : List Nat × Nat := ([25,50,52,76,84], 0x8a8c49501188c54614a86145519598a0984c5a0618a4c1461b151852a28d30c51cd028c55461b151892a28d08c44c2daa40c14ea871103548202154122146b8a40c6452455010142941bd451468a2d151852a055192984acc504c262cf51491a28b08a444502516d52060a742206a904042a824650d81862930c38ca03151852a28d00c24c0c83123205690608648384402a2099420a08c0a46162861902030a204708183082)
private def tr_59 : List Nat × Nat := ([19,41,42,52,76,82,84], 0x414524681d454e522f731672ed672ca61d6a907052ea3cc5019c60c50b7c62a0304b98b282e960259cc50dc628c566a30a5451a21cc90c2646206523127182b98b302e971a59cc50dc628e666a30a5451a018a80c24060a6068205520808550486b0ae62c60ba56384c0338c18a16f8c1476297b98b3976b61e51cab5483829751e2a80c1451468a2c02890142941a0e20c0e80c438969c8084ce484402a2099420a7b9270d56e0c118148c2c50c30041502030a204708183082)
private def tr_60 : List Nat × Nat := ([19,38,41,52,76,82,88], 0x89862930298694c256628261316935672877306b0b17ad0306dab1c18818b9891076e8861c8ace515247af48715494a912f49ca0aad258672a938c1059c745cc4985b7037198b98918b6e70e024c8122520e2618a4c30e0184981954360a29234516134a88a44a312e2883131450ca15e51822928e030481815ec594174b0138a20c4c00a24050a506140d41c4181d0188712d3901099c941cd52059bb4508805441328414118148c2c50c30041502030a204708183082)
private def tr_61 : List Nat × Nat := ([19,38,56,73,76,82], 0x460818acd0b013062cc5ba6058662b130c52618714625e520e3828e1148b8a20c4c5152310329053112902bca41c70525062cc5ba4c58302a128d287918819481988c4c3149861c41891902907bca41c7004a45c510626286314698a2566282613160906c8c40ca440d030c12498708c444602617030c1248130d0980983b8a20c4c00a24050a506140d41c4181d0188712d3901099c9088054413284152835270eb700c118148c2c50c30041502030a204708183082)
private def tr_62 : List Nat × Nat := ([25,35,44,56,70,82,84], 0x35272029b06722938c1059c709244490317b12316dc91446098358b203796121ac8c1ac58c1bcac7450730ac702833130832318314e24a61307a8a2af0a28ca2a5399598a0984c59c72822339683d4515780d455e518a2c28e0144941c5cb41c3b3a030d6158b30c174ac728c360f50c55e2870202600da939014d8339149c6082ce38492224818bd8918b6e48a0304b01c4c20c8c00c24060a606488d20c4b483043241d394546b5946a728a896b44908805441328414118148c2c50c30041502030a204708183082)
private def tr_63 : List Nat × Nat := ([19,35,44,56,70,84,88], 0x26620e580441b07a862af0628d012231189841918c2a4a3125404623251852a18505464c1e7061877c40d14c360f51475e1472cc504c262c751571ca088ce5a26106461460b251852a28d40c267062cc0de60684c0317b12516dcc1404950244a4e3041690459819ca0f6177c9961c8a94e360f51475e1470a0060f51455e4051d455c728623396044a80a24050a5071308323003090182981b5483829751e0a86854065150836b2830e4167283d83df2439441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_64 : List Nat × Nat := ([25,35,52,70,76,82], 0x918819481188c0c20c8c6151824c3b38124cc60918ace48a2406ca0a312d68122a8cbd451468a2c6289598a0984c5a30498767024998c123159c914480d9414625ad0245519618a39a0c58e51a938c1059c74a0a312d602a33282881b594187023182462b3a0380912906f51451a28b00a24a0c4623130c52618504c34c1dc728623396918819481188c0c20c8c6145305598a0984c58250250f030832300309018298190624640ad20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_65 : List Nat × Nat := ([25,35,38,50,76,84,88], 0x7b905154e05055e5106262863944bdc838aa738a2384c1c7206b371219c8a4e3041671cf720a2a9c0a0abca20c4c50c67093144c4c31498614a30d6a903053aa1d36b16406f20d6466d62c60de56384c2226018bd8918b6e60a23c6c1ea206b67920282a818122520dcb398171b8d14e6566282613166a903053a194362618a4c30e328080c24c0dc72822339679441898014480a14a0c831232056906086483a728a8d6e28d0a606728a856e4c508805441328414140d7b9070d4e80c118148c2c50c30041502030a204708183082)
private def tr_66 : List Nat × Nat := ([19,38,50,56,73,76,84], 0x390728aa70282ae28831314310e548513029071c1491c835271820b38e1240c9cc4883b724518a35662826131689860924c380c1206058b16605d2c04f2903190229171441898a29c8394553843952144c0a41c70524720d49c6082ce3a4e62441db80304818162c594174b010625629398365c4301264091290614150946943a0815482021541251ccb5483829751e3280cd4614a8a3403090182981b8a20c4c00a24050a506090594503059b204140d41c4181d0188712d3901099c908805441328414118148c2c50c30041502030a204708183082)
private def tr_67 : List Nat × Nat := ([25,37,42,50,76,82,84], 0x1130c5260430d2184c8c40ca46245305814818c8a190522a41010aa094e2d4187ae8140d41c4181d0188713282ce40ee672435911ac2b165182e958e134cc4c31498614a30d9a8c4951468a622428d814818c8a4a2618a4c0861a430991881948c48a60a50f38a862b71438331b392881b5a6180a0aa065419598a0984c5a462065206623130c52618700c24060a606e414112a0b35272029b0a92302903191490ce45271820b38e2a40bd250c5492c028528320c48c815a41821920e9c5aa40b5d68a1100a8826508282c03283d890ef4c0c118148c2c50c30041502030a204708183082)
private def tr_68 : List Nat × Nat := ([19,35,44,56,76,82,84], 0x918819485182cd4624a8a34f31183d452578f2517b0c3bb1e68a61b07a8a3af0a3966282613163a8a9ca45c72822339672ce605c610e6646206523121b8c8cc158b30c174987098062f60c57630538625ee4a0e3cbdc39ee4a0e2cbdc28894328312526f4924479d83d452578f2404950244a4e30416904538d83d451d7851c75153948b8e50c4672c09150142941ce46106d60061203053034308a081548202154126a907052ea3c150d0a80ce4a106d65068bd8b40f6d6220a06a0e20c0e80c438969c8084ce48730b38c1ec1ef931c22015104ca105056364e6ace1dcd618230291858a1860484c9cd59c1b9c810041502030a204708183082)
private def tr_69 : List Nat × Nat := ([13,38,50,52,74,81,88], 0x3dca41c39b8550571441898a18aa3a728979ca4056672c6291598a0984c5a46202513127b9483873706a3a35056a883053aa1c66918b9ab4185f7b4d12284911338a483b6a2488e33331072c18921245041aa41010aa094948312d506823331072c10714c45e729015994930c51cd062c128d71441898a1a451327ace506e722ca3957b9483873751e9290615ab21405190282a81a4e3041671c94196a507051e944648130371441898014480a14a0c8b1327ace406e6b24239141c4181ce2a2930e4a49a1bd08d015a81820d40e7986bcc26728bd8b37f6f3507b945ad945a0f72895b3894e2f6247bd3c709e060f72855b3c508805441328414118148c2c50c30041502030a204708183082)
private def tr_70 : List Nat × Nat := ([13,38,50,56,73,82,84], 0x1c839435383415814838e0a38241af29031910308e544522e28831314540a41c7018a44c41b231032918940a41c7004a44241a40eb31413098b0cc16261824930e9c18a20f7c02c52f729070e6ea0c198d9c9ee307769864308c5ac5a01b6b11058064f624c1de9818ca3b149cc1b2ce686f42379983d251d74f1c4499224aca293903ada49194358628e6830e2c48962162c598b74c4b11c64862b2310329189148160520e382924106a904042a82465019a8c2951468061203053030946943b8a20c4c00a24050a506239141c4181ce28680ad40c106a074e4f7289bb38908805441328414118148c2c50c30041502030a204708183082)
private def tr_71 : List Nat × Nat := ([25,37,50,56,70,74], 0x107a4a1ae8224ac1e9206ba4926a4e4053615244a903283d892ef492c8915945283874f922598a0984a08c94283158a0e60d8e834239989841918c2a493064a49a8358b30f790ad3306b1651ef2d2c158d8b968387675863382b968302e571a2a0cb0c51cd062c1819098698388e45071060738a839a81833d08e1b073548267ae2418210a06a03c03c1e9286ba0892b07a481ae9248100b0065411720a2895058851a4289794818c8a4a283983638239989841918c28a8325305598a0984c59071060738a2a02b905044a82c128128789841918018480c14c0c640ad20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_72 : List Nat × Nat := ([13,35,52,56,70,82,88], 0x998839604188a0c3651520e6d5d069041aa41010aa090540651520e1d5d418aa325399598a0984c58aa3af51451a28b1ca25c7282233968a0e60d8e08e66261064630a1a0c8cc158b30c1749874507306c706833331072c18708e64462313083231854a0c4943bd0049549c6082d208722a538d618a39a0a38e62b28a90736ae734441999883960c48d00b3830c3be20682a32130d3070302b01ca2a41c3aba832083548202154122a8e95405ea28a3451671ca188ce580512028528389841918018480c14c0d071060738a0ac6c5cb41c3b3ac30e484680ad40c106a074e506247bd48708805441328414118148c2c50c30041502030a204708183082)
private def tr_73 : List Nat × Nat := ([25,35,50,56,70,76,84], 0x41cd48c19d8180183d240d7500c470d83dcd4933b7121248892065148836724502416726a900d76408330338a841b5a6186a0ad52060a75438881aa41010aa094d4624a80d4646622c59860ba4c382b1b172d070eceb0c34059c9a81835d40e1300ce5060c5be3050640651488367483112260f49035d24902024100b0735230677004470d7b8e40d66e24339149c6082ce3a6a3125406a32331162cc305d261c26019ca0c18b7c60a3c04a0e20c0e714158d8b968387675861a02ce4d40c1aea0706406514883674830122520e7250c56e28706634330338a841b5a6180a0aa07130832300309018298190624640ad20c10c90741ee6a4f9dc0f08805441328414118148c2c50c30041502030a204708183082)
private def tr_74 : List Nat × Nat := ([25,35,44,52,70,82,88], 0x1141cc2b1c0a0ca0e20c0e80d130832318314e24a612f28c5161451ca35271820b38e794628b05146c1451468a2c628989841918c29e518a2c1451b051451a28b450730ac70a712530928b0a0cc5cb41c3b3a030d6158b30c174ac704c34c1c4c0317b12316dcc14488d945440dad12435056a903053aa1c440d5208085504a6d62c80de41ac8cdac58c1bcac7098444c0317b12316dcc1419819ca2a4875e9862446ca2a206d689202928141540c09129065399598a0984c5a261064600612030530371ca088ce59aa40c14e8440d52080855048aa1af28c516147154060a28a34516014494190624640ad20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_75 : List Nat × Nat := ([13,35,50,56,70,84,88], 0x1251892a02311928c2950c29ca32e59cc0b8dc68a732b31413098b38e5044672d17358b417ef08d2a441583d25257452484918b9ac4a05f7a514e506ad44ff5a484b2317358b40bef58a2384bdc7202b37128b9ac5a0bf784695220abca40c6452517358b417ef08d2a441583d25257452484916a5070d1e94446852079ca0d5a89feb4909646517ad4817eeb140789783044a81254050a5071308323003090182981c5ee5a907fddca80912938c105a4148e36517ad483fef23cc51d8b9ac5a0ff7b0f118848c13383083be1849041aa41010aa0908e45071060738a9ca0d62d5feb15056a42a0328a841b59418720b3941ac58ffd90e0ac6c5cb41c3b3ac30de84680ad40c106a074e0f6247bd3c708805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_76 : List Nat × Nat := ([25,35,50,52,70,76,88], 0x4e51524daf055252a8cc1452468a2c54994948b925182ab4966a4e40536924470d7b8e40d66e24728d19c8a4e3041671d28356a403fd06b533941ac58ffd58e0c06860060f51035b4030d415aa40c14ea871103548202154129ca0c50f7c16a1b3941ac5abfd5aa0314ce506b160ff5808530339454916bd3153941ac58ffd58e0c06860060f51035b403014940a0aa061901945220d9d20c0489483598a0984c5a261064600612030530371ca088ce59a939014d824911240ca29106ce48a0482ca0d5a900ff64086b533941ac58ffd58e0c06860060f51035b4030d415aa40c14ea8711035482021541229c8bca40c645245501828a28d1459c728623396014480a14a0c640ad20c10c90708805441328414118148c2c50c30041502030a204708183082)
private def tr_77 : List Nat × Nat := ([25,37,42,50,70,84,88], 0x9c9aa2035d0530339354816bb31466899b58b30f7969a52c6c9cb5201baad5064065150836b48328c346a0ad52060a7543a4a3125451a1188c4c20c8c61459a19c1ed62cbfdccb05a54a60b029031914320a44881aa41010aa094507306c704733130832318538c162e5a0e1d9dc186b0b36b1661ef2b1ca30d9c94315b8a1c83883039c5310164e6b16807fac4416019c1ec4877a60604c4826166d31016ccc115a66707b58b2ff6d2c89959c9aa4135d9a2928c4951468a8225311814818c8a4a283983638239941c4181ce2a261064630a2a0294c14a1c321a1901945420dad20c050550372d0605cae345419598a0984c5a2610646006120305303720a0895059a939014d85491814818c8a486722938c1059c715205e92862a496014294190624640ad20c10c9070880544132841507b5270e76d0c118148c2c50c30041502030a204708183082)
private def tr_78 : List Nat × Nat := ([19,38,44,50,73,84,88], 0x250735670fee0e474720b392883b72438ea1a720d49c6082ce3a052063204522e28831314541ee524b9f06515324aacc504c262c65254980c527306cb49a2c42c5eb4141b6c4b05054a1d20d040aa41010aa0928e65aa41c14ba8f4a0f73149ff82c92ca0f73145ffa45a0f72925cf92580a4a938c105a4148e3650735670fef23c39059c9ec50f7c90e328aacc504c262c650d89860924c380c53162cc0ba58094602a07251852a28d3ca3145818a34c512b31413098b18626261824930e1180985c4c3049204c34260260e35858bd681836d58e83dca4973e0ca4a6515928c2951468c92a93098a4e60596934b31413098b0ce65271820b38e89860924c384902f72441ab9229e602078578371441898014480a14a0c281a8388303a0310e25a7202133929ca2f62cdfebcd08805441328414118148c2c50c30041502030a204708183082)
private def tr_79 : List Nat × Nat := ([13,38,42,50,81,84,88], 0x25182d0737ee0e4746732938c1059c740a40c6434a45a50af7358b283ef6968c1673077306b0af7358b48fef58e19ccbdcd49c7979c745c363072d0707ef17445a58c16720373592814818c84948bd250c5492d38c1ec597fb0512b0728a2ad8a28332a1515287839420d6ca0c08098031c42ce24182d988e0cc0ce0f6243bd4c30181580e3059cc4dcc4ac8bdcd62d23fbd6982b1b182ce60ee6b0c33997b9a938f2f38e8b868e2167120c16cc473a606728398937fd37528c1cb41bf78ba038cb81c1e9206ba492145e89e444f02f72441ab9e28124a04990244a41b8a20c4c00a24050a507392883b724387032650d1a0cccc41cb061d28a900b56408ca03131012898108e45071060738a928c49514687042820d1a02b503041a81cd3116982ce516b166ff5a69a40b3945aa26bad2528a904b5504a707b123dea03a5152056ac4508805441328414f735270e5ed0c118148c2c50c30041502030a204708183082)
private def tr_80 : List Nat × Nat := ([13,38,50,56,76,81,82], 0x3907286a70682b029071c14704835e52063220611ca88a45c51062628a898629302186906260520e3820e3148acc504c262c430991880944c4a0f49075d05491814838e0a48c41b391cc4b4cc4a0f49475d24b19e36727ace6dcde686733130c5261871c625271820b38e9bd893077a06f3307a4a3ae9e38892b383d8926f492486118b58b40b6d6220304818165062ca0de5808d0032831662ef3034c3147341870645672390369c8310c5666206523122902c0a41c70524820d5208085504a723903698b2059c9eb387735862c82ca0c5941bcc8b3dca206b60ce23331032918940a41c7004a44241a40f17312616dce3406096030c00c1ee52439f403014940a0aa0604990244a4180c24060a606128d28771441898014480a14a0c8b13393d6726e6b24239141c4181ce28680ad40c106a0708805441328414118148c2c50c30041502030a204708183082)
private def tr_81 : List Nat × Nat := ([19,35,38,56,76,84,88], 0x40a41c701ca34e41a938c1059c744c3149814c34a3133830a3be0a38532af288313145250718a8f0894307b9aa493bf4921bc8bd2518aae78e3292992566d49cc1d6d268871a4189814838e0838b33b32892cc2ce0c28ef8996298284a34a1d48202154129c18b2037904c2317b12316dcc14478d7b9aa207377921ac890624640b029071c10704a35e5106262869944ce0c5941bcccb4e0c58c1bcac7060060f735490f7f00ca60102928141540cce52e30972ce605c6e34569929ccacc504c262d38316406f20d6467062c60de563a7061077c107098444c0317b12616dcc14680103cc8126406126060489483734a40566d2c729171ca088ce59e5106260051202852831388bdc838aa770a21c4b4e4042672539460c56f8c5539460c36f9035394546b714685303394542b726284402a2099420a0a06bdc8386a740608c0a461628619ee41c153bc10041502030a204708183082)
private def tr_82 : List Nat × Nat := ([25,37,38,56,74,82,84], 0xf71ca1a9c11cabca20c4c51482857b9070d4e80c37059c1cd62c7feb87296366e5a900dd56a8331a19819c9440dad30c35056a903053aa1c440d5208085504a0e6a862cf42b44bca20c4c514d285839aa2933d6965a86ce0e6ad44ff56a8ca2b351852a28d19c44c522430991881948c486b233839ac58ffd58e718285c35ee41c353b83310166e6b16807fac4528c1890ef4c0c08090402ce0e6b160ff600a707358a1ffa2d436707358b1ffab1c170d7b9070d4ee0d04059c1cd5a01fec114e0e6b16aff56a8300328c1890ef500c06290302b01866343303392881b5a6180a0aa06e5a0c0b95c68a832b31413098b4dcb5201ba835a99c1cd62c7feac705c35ee41c353b83410165183121dea0180c0b3839ac583fd6020cc6866067251036b4c30d415aa40c14ea8741cd52019ec111103548202154123400ce5183d86ffa068ca03351852a28d01e640612606e414112a0b3ca20c4c00a24050a50641891902b483043241cf720e2a9ce284402a2099420a945a93875b68608c0a461628619ee41c153bc10041502030a204708183082)
private def tr_83 : List Nat × Nat := ([19,38,42,56,76,81,84], 0x128316406f21a0065062cc4de60686b22c59460ba56384c2226018b98930b6e60a024cc8c404a2604048949c6082d2086e32331189862930c38871a4189814838e0838e522e41ca2a9ce58282a128d71441898a1a0f6a460cec2b46c9ab3941b9b4b1a0065062cc5de60696628261302198ac4c3149861c27817b9220d5cf1454897a4a18a9258672a51891942c0a41c7051c720d49c6082ce398b28c1748458d814838e0838251b079481ae8a18100b28316506f3005029071c0228d1106c4c31498314e30d8b98930b6e71a2a4cbd250c5492d130c5260430d20c4c0a41c7041c128d287598a0984c5a4620251312814838e01146888362618a4c18a7186c5cc4985b738d01264c0c0c12c0627917b9220d5cf14048948392ca405e2b2429151148945c8c404a208c444602616e288313002890142941a0815071060740621c4b4e40426725392904b5504a2f73123db9c3a7252056ac8508805441328414118148c2c50c30041502030a204708183082)
private def tr_84 : List Nat × Nat := ([19,38,44,50,76,81,88], 0x107b9492e7c19494c92b1731260edc9352520c0b554688e330728a4ad9c48b10b17b0a3bb22582a2a53050946c0a40c6450c6291598a0984c588833231012898940a40c6408a45c51062628a1942b165182e928e814818c81148b8a20c4c515361483be08948c5ec28eec8960cca84a34a1e7062481dea618492317b98916dc91406096034308c5ec5a07b6b1105636506ace1dcd618720b391060b6643a2f62d03db412c6c5ec5a05b6ac5118848c133831240ef4c24249183dca48b3e48a3292ce0c4983bd24d4e2a30adc51a9c54315b8314098904c2cc1ce2a20edc8923906a4e3041671d02903190229171441898a28650ac59460ba4a382b1b2835670ee6b0c39059ca2a40f5d90e0cd0ce0c4983bd4c3098062f73122db982809320489483040c80c24060a606e288313002890142941a081548202154125302ce2f6287be315054342a03072841ad9418281a8388303a0310e25a7202133921100a882650828230291858a1860404ca0d59c1b9c010041502030a204708183082)
private def tr_85 : List Nat × Nat := ([25,35,38,44,82,84,88], 0x9c5260db41126626206523128182ce506187be40d28c364a30a5451a7184c1ee4a0597b8541e9106ae8062250912267149036d24922616728356a47fb34435a99ca0d62c7feac7064365151036b4830d415aa40c14ea872904042a825172ce40ee609c45ee41c553b8514e260518a2c28a39468ce45271820b38e898819488188c0c1672830c3df2069461b251852a28d14c25e51062628a9c5260db41126626206523122982943ce4a18adc50e9ca0d62c9fec09098467283062df182a7149036d24902624130b3941ac583fd9829ca0c50f7c16a1b3941ac5abfd5aa0314b01860060f4883574030122520c6b2235859ca0d62c7feac706434320328a881b5a4180a0aa06e59cc0b8dc68a732b31413098b4e29306da0893338a481b69249130b3941ab523fd9a21ad4ce506b163ff5638321b28a881b5a4186a0ad52060a7543a26206523123280c94614a8a3403090182981b8e5044672cf28831300289014294190624640ad20c10c90708805441328414140d7b9070d4e80c118148c2c50c30041502030a204708183082)
private def tr_86 : List Nat × Nat := ([19,38,52,56,74,76,81], 0x48c3149810c348613331012898924c05271820b48221c6906260520e3820e3948b90728aa73960a0a84a35c510626286918629302986946260520e3828e3906a4e3041671d3520c0b54220ca904042a825029071c0a28d83d441d78a1ce20d7b9aa413377123208cd4830ad541a2cc4ce0c5941bcccb40a41c7028a360f51075e28738835ee6a904cddc48c82337ad0606ea834979983dca48b3e7a60404c01c8c3149814c34a3131624a3ba8a38512b28b98916dd11406096030bc685e05ee50835b3c3014940a0aa0604894832a8c9925566282613162184ccc404a262539290316ba16634b31336ace506e732c550d19ca946260520e3828e3906a4e3041671c64813037a8a48d14584d2a229128b8a4c192926a0520e380451ae28831314518a44c50ab31413098b088364618a4c18a2184ccc404a2624130d0980983b8a20c4c00a24050a506140d41c4181d0188712d3901099c94a2e6247b73873dcd52059bb4508805441328414118148c2c50c30041502030a204708183082)
private def tr_87 : List Nat × Nat := ([13,38,50,56,74,81,84], 0x83d25257419254c923149872524d14c360520e3828e3148acc504c262d23101289893907286a70682b029071c14708e544522e2883131454e0f73145ff83b14ca2f62ce6fed8786f32c31473418726655262b07b9492e7c92ca3993a8abdca41c19ba8f3907282a739683dca4973e0ca2a6495618a39a0c59e61b27ace60ee6f34a3997b9483873751e945ec5983fd8a6059c1ee628bff3150de658628e6830e4ccaa4c560f72925cf92582a2aa0e358562ca305d2b1c59059418b2837991683dca4973e0ca2a6495618a39a0c59e61b38bdcc307fe79a0302b0181c65c0dee51455b015157b9420d6ca0c0789783220a90a260520e382920946943c5cd5a0e1fbc2342ce506b144ff5a494b0b3941ac5abfd5aa0b14c1ee52439f28312286307b124dea2482c2307a481ae881a307b121de9818100b00684916a507051e94409859c94805ab30465253280cd4614a8a3464818a4c19292680612030530371441898014480a14a0d071060738a1bd0a0834680ad40c106a074e307b989ffa69a7252096aa09460f6247bd3c708805441328414118148c2c50c30041502030a204708183082)
private def tr_88 : List Nat × Nat := ([19,38,44,56,74,81,84], 0x83dca4973e0ca4a64958a4c3929268a61b029071c1471c835271820b38e9a40ce48302d5982328a98a4566282613169a8c29514688832430991880944c49ee494557124959244ca2d49c3adc9316415c5106262869144ca0c5941bcc8b458b3983b5835859ca0f62c7feac7064f4321b28b5270eb720c29258bdcc48b6e48a2c44c5ee62ce5fbe2594c3b383d8a1ef8c54798d9b9ab41c5fbccf116264b290178ac915a264d59ca0dcda58672b029071c1470a4544522e288313145390728aa70872a4289814838e0a48282a128d2878bdcc4876e78603048181580e5062cc4de47988ce307b986ff9e686e332831661ef261c259112c6c5ee5a0e2fbd62891431831241ef512426119c60f7305ff30502226516a4e0d6e208524a249183dca48b3e48a1486c1ea18abc18a040c8202600c8f3b07a883af1e48ea1a720d49c6082ce394732d520e0a5d478ca4a65019a8c2951468c903149832524d00c24060a606e288313002890142941a0e20c0e80c438969c8084ce4a7183dcc4ffd34d392904b5504a2f73123db9c3a7252056ac8508805441328414118148c2c50c30041502030a204708183082)
private def tr_89 : List Nat × Nat := ([13,38,42,52,81,82,88], 0x11520c0b54220ca904042a8241501928c20daca0c5519828a48d1458c522b31413098b10c2626202513126a883053a1d43651520e1d5d478710b38c1ac20ffd88e0c06c1ca106b68066282ce306b144ff58a82d2216119c9240db440d393d890ef4c0c09859c60d62c1fecc14e24182d90311b289c81b4e219a40b38b54406bad2419819c9ec4877a9860302b01a4e3041671c84916a507051e945389060b640c46ca27206d38866902ce2d5101aeb49066067249836d4c30126520d041aa41010aa094946106d600a3205055030184981c548302d508832a41010aa0944c404a262415190a80c1ca106b65063402ce306b166ff60682d321301307828a48d04a8abd250c5492cd2916942bdcd62ca0fbda5a0e6a928177ea4c27817b9220d5cf1537019ca0f7313ff4dd02095a941c147a41112848913392481b692482c03393d890ef4c0c09859c48305b3304188d944e40da710cd2056a883053ad24820d520808550482a1a1501839420d6ca0c080580371441898014480a14a0c1213289c80b4e408472283883039c50e484680ad40c106a074e4f6247bd48708805441328414f735270e5ed0c118148c2c50c30041502030a204708183082)
private def tr_90 : List Nat × Nat := ([19,37,50,56,70,76,88], 0x1c828a250882a4289794818c8a49040aa41010aa094a29306ce0493328a441b3922a4c28c576006099398b2836d602248ace4a312dc9122a8cbd45106b651603c4ce0f6ac80fede08300307b5270e7700c681d9c1ed5989fdc0d0a606728a922d7a6280a4a048949c6082d208c71af6ace60ee673437993146c906182cd30e2b4c950656628261316941cc5a8bfe835a99ca0c50f7c50e3b14ca2e62ce5fbd878923a49159c94625b9224751959cc50dc6734d520e2a5d479a62a66897b5662037369a13cc89e05ea28835b3c5022540a2a506b1891ac2c9cb40c1b6ac705c35c7288353b833da7286b3696720a2895058872a4289794818c8a4a7251896e035199c9441db8a1d331072c18706444241a40f20e231189841918c2a0f49035d05491794818c8a48640b331072c10708c462839856398541e9286ba49681ccc1ed49c39dc0f1a0167061877c40d05064261a60e0505503720a08940a0a84a04a1e707b56927f609694492328a441b39228120b2071308323003090182981a0e20c0e80c25918b96838b6758a21c4b4e40426724f40d8bdcd5a0ffbbd14e0f6247bd3c708805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_91 : List Nat × Nat := ([19,38,42,52,73,84,88], 0x1051491a02291828a28d0a28ca2ab31413098b4e506289be076293b08c5ec59c1b5b0f4e506289be076293b08c5ec49c3b5b0f4e5073122ff82c92ca0e6aca4fde45a2e2317316839bef8ba2310cd86292f861244cab968398bb3a0b4e2f6ac83fee24a728a902d76688137209899c5a91835b9823346c9cd5a0e6fdda69e83307b9aa4a3bf7a24ac891285262307a9241e7c924a61d9c1ec5247ff3151a094c902e624c20edc934391d9c9441db921c720d8bd671836b38e038cc1cd52019bb814e5183166ff60683182180d0c00c1ca106b68068bd8b48f6b5a63286c58b30ee930e5a828563567314371ac319ea5ec3143753cd09e45ee4883573c5162a4b113162cc5ba6258aa4aa395518ac1452468a2c26952a4488a45c51062628a7a4a18a925a0a2923404523051451a145194562c598b7498b06254a1e21c0c1206056039ca0c5137c0ec5276118bd8b39b6b61e03ccbc1a904042a824a3996a907052ea3c6501303928c295146a0a28a340ca2a6289598a0984c5a4a3125451a118888c04c2e26182490261a130130771441898014480a14a0da720213392941cd5a91fbad541cd52059bb4508805441328414118148c2c50c30041502030a204708183082)
private def tr_92 : List Nat × Nat := ([25,37,38,50,74,84,88], 0x35272029b0492224817a4a3155c914728981ca4056672c478d83d440d6cf24280183d420d6d01435056a903053aa1c64958a4c1929268a60a128d814818c8a190522440d5208085504a052063204522f2883131454e5183d41ff804de826166d62c80de6608115318358b383fb8821c82ce4a18adc90e3cc4ce306b127fee6784c3a26111300c5ec48c5b73051d4360f728e5cdd478b11223957a4a3155c5146515928c49514692b2293112244b5272029b49249c6082ce3a7250c56e0b50d941ee5a8bfbad506454321b39460f507fe90604de826166d62c80de66086b22c59460ba5638115318358b383fb8823cc4ce306b127fee6784c3a26111300c5ec48c5b7305194564a30a5451a2c4494c25e928c5571450122520e2c49477544b19256293064a49a298284a34a1c8f1b07a881ad9e48500307a841ada0280a0aa06b31413098b354941c18f844a16a4e40536924351d6a903053aa1c440d52080855049271820b38e3292994064a30a5451a3240c5260c9493403090182981b905044a82cf28831300289014294190624640ad20c10c9074e306b169fed6984722f720e2a9ce284402a2099420a08c0a461628619ee41c153bc10041502030a204708183082)
private def tr_93 : List Nat × Nat := ([25,37,42,56,70,82,84], 0x18b30c17481601941ec4877a6060402c1cd51019ec010dc46707358b1ffae1ca58d9b96a403755aa0cc686606728a836b4c328c346a0ad52060a75438881aa41010aa0948c40ca438c45c60ae5a0c0b95c68a832b31413098b3905044a82d23103290231189841918c29cb41817285419618a39a0c582e32130d3073946c5ee62ce5fbce59c828a25416044a80a24a0e2e5a0e1d9dc186b0b3839ac58ffd58e2386ce0e6b164ff5c484c3a26118bd8918b6e60a23c4c1e5206ba7924ac8a4a448912d49c80a6d249271820b38e9188194819888cc15ec49877518729e665183d490ffcf545499598a0984c580a4a928148311c8a0e20c0e714c4059b9ac5a01feb114a0f6243bd30302304100b3839ac583fd8029188194819888cc15ec4987751871526566282613164940c1ed48c19da4129e654f0328bd8a487fe7aa5a92ce0e6b16aff56a83003283d890ef500c06290302b01bd250c5492d23103290231189841918c28a60ab31413098b04a04a1c331a19819ca2a0dad30c050550389841918018480c14c0c911a32056906086483a507b58b4ff6b4d394546b5946a728a896b44948626507b123dea43a728a856b48508805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_94 : List Nat × Nat := ([13,42,50,52,76,81,82], 0x12520c0b54220ca904042a82415019a8c20daca0c5519828a48d1458c522b31413098b10c2646202513129ca0f51c9fb8381d9460d62c7fec07296346a3ad51060a7543a6a30836b005190282a8199a462d418566b4d18836723989699890643672398369c830d0646733130c5261871c625271820b38e9c9ec49c9fd85925724a18a925a450b28c18b317fd9163c4ac5cd62ce0fbe278e62ae62ce506d672c261d9c60e6245ff3054e47312d339a718899c06718398937fce3447099bdcc4937a7125a48cdee5a4e1fed69a727ace1dce4182c22458583d440d6c40c0825040c82016518356807fb0040505945aa4035d5020c40c526106ce886024c8122520c0612606f290319062913142acc504c262c620591880944c48260260f28c1ac50ffd0321b393d670ee720c162952c2854367152441d7941a4913393d89393fb9263c06ce507a8e4fde078aa3b37b98b397fb396130ece30730a2ff98288e1337b98926f4e2486114248a904042a824938c1059c735283828f4a2044a82216516a900d76208aa4a5501828a28d1458a902e49431524b026540512028528304c4ce47202d39829c9eb3937359211c8a0e20c0e714d40c106a074a306ad48ff56a9880b28c1ac5a3fd622945aa40b5d90a1100a8826508282c0337b9890ef4c0c118148c2c50c30041502030a204708183082)
private def tr_95 : List Nat × Nat := ([13,38,52,56,74,81,82], 0x24a41856a859099418b28f7991622c6c9eb4101baac915464a832c31473418b05e05ee50835b3c30141548202155020c86ce47206d3906218690c2666206523121a088c8160520e3820e4146b907286a74167a8a48d1458472a229171441898a2a5062ca3de422c6c9eb4101baac906454321b391c81b4e41868223205814838e08382f02f72841ad9e18aa0af51491a28b18a45662826131691880944c4a5062ca3de452c6c9eb5201baad506454321b391c81b4e41a0f51075e28705e342f02f72841ad9e18aa0af51451a28b10a24a40b029071c14920835482021541293d682037506b223411814838e083a25231624a3baa259092b27ad0506ea82d2831651ef2b1d38a481b6a248322a190d9c8e40da720c649199881948c4a0520e3802522120d2070bc0bdca106b67860282a81b5283828f4a2324098184a34a1e293064a49a9290615aa164265062ca3de64588b1b27ad0406eab2417817b9420d6cf0c0505520808554086823029071c10715065051ae41ca1a9d058472ae28831314515465ea29234516314898a1566282613160c86ce47206d390621849881646202513120980983b8a20c4c00a24050a506239141c4181ce28680ad40c106a0708805441328414118148c2c50c30041502030a204708183082)
private def tr_96 : List Nat × Nat := ([19,37,44,56,70,82,88], 0x117b1220edc11e160f51075e3c9192267283126de9268503307a862af2028ca1b28a8c1b594680a0aa41010aa81186266620e5830e2304918167061077c30905044241b231032910308c46261064630a8a0e6158e10e648613331072c1891c835271820b38e945cd59c3fb839397b903155ae1cb1891ac2b166182e958e945440dac0d4160f50c55e2870e2448313331072c1071a024462317b12616dc61517b1261edd11c5499941892877a496448aca2e6ad07fde4887272f72060ab5c382f3217818bd891076e78603048181580d040aa41010aa094e506ac80fec8c00ce307b149ffa3080c52c59860ba58082b1b28b9ab387f75860cc0ce515243af4c30e4e5ee40c556b8748624520328a841b5a4280a4a0505503598a0984c59050ae414112a0b4a2a206d606a0b07a862af1438712338c1ec48ffe88e0460820267062c60de60082b1b28b9ab387f75862cc0ce0c292f89961c9cbdc818aad70e1948bca3145851c41891902ce0c20ef820e1308898062f624a2db9828112a049501449418122520cce0ae5a0c0b95c68d00b3830c3be20682832130d30789841918018480c14c0c281a8388303a03096462e5a0e2d9d6288712d3901099c94e506247bd48708805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_97 : List Nat × Nat := ([19,37,44,50,76,82,88], 0xe414512844152144c0a40c6452482055208085504a728b54827be1648650624a1dea458892b39454926bc924052549c6082d209471b38a883b71439c41b0735440e6ee2458b5834e50d66d2c5411720a2895058b12243952144c0a40c64524e41451280289720a0894a0a0e6a8a1cdc3a8ac1a7286b33969ca2a49b5e00a320499598a0984c080a4a938c105a4128e36717b143df14380c52f7316506dac0512818bdcb4036d8828bdcc59b6d06e3317b0c3bb0c380f32b3141309813166182e91c61b17316606dae34a6019c5ec50f7c62a3a86a4e3041671d3924c3b68224cccc41cb0624e5a0c0b944a0cce50624dbd24d0e0646e3261f3945aa4a3df4a29c9241db49253941891ef501ce90d939ab41c1fbc9d16484b2032831250ef522c0525024aa41c5ee62cdb6837198bd861dd861c07993032c40941bc1ce51524daf0049972d0605ca604052549c6082d2086e32638d99883960c38ea327311934e60da673456992a0c98b962d5a5d05e6620e5802622130d3070906903c1cd51c39ba8f0141540dc8282250282a12812870cd0ce506243bd4c321815071060740621c4b4e4042672437058bdcc58f6d70e8bdcc5a36d6228bdcc5976d8961100a8826508282b1b2835670ee6b0c118148c2c50c30041502030a204708183082)
private def tr_98 : List Nat × Nat := ([13,38,44,50,81,82,88], 0x4d8520ef81132b38b54816bb34458898c167283738961400c1ca106b680a0282a904042aa0494117b9a940b2f4a22244ce506249bd249058467283121de9818131209859c48305b3304828d720e50d4e82c188d9460b3877388622c284836052063220611ca88a45c51062628a7b58b40b6d08c4246099ca0c4937a6124248a904042a825289c81b4c5902ca3059c3b9ac3162163059ca0dce258472af28c5161451c625271820b38e9c9240db4308167283124de9848c923131012898924c067249836d24d4e506243bd303026167120c16ccc1062365182ce1dce219641a35857b58b1836d58e9c48305b208835e518a2c18a3944c60b3941b99cb06254311b289c81b4e21a7120c16c8188d9460b3877388622c28483481c33033941890ef530c0605603598a0984098a84c04c1d20c5003072841ada0280a0aa06d4a0e1a3d288ad0af69460ab5a58251a50f389060b640cc0ce49206da9866902ce2d5107aeb491d43651520e4d5d4787243392483b6a438311b28c1670ee710cb20d1ac2bdac58c5b6ac73dcd408397b4331045ed62d02db5888e312938c1059c7118267283124de9848492224817b9220d5c914078578371441898014480a14a0c8b1328c16726e6b24239141c4181ce28680ad40c106a0708805441328414118148c2c50c30041502030a204708183082)
private def tr_99 : List Nat × Nat := ([19,38,44,56,76,81,82], 0x1c839455384395814838e0a48441af28c5160c505054251ae2883131433dc9286ae0492af72441ab922a5152062d742c84ca0c5941bcc8b0a0060f50c55e4051d435aa41c14ba8f4e0c4949bd024957b92838b2f48a1ccace0c4907bd4c719284c92317b98936dc934479d23ccc1ea292bc7921a8aca2a40c5aea87494830ad541a2c84ca0c5941bcc8b4e0c4949bd024957b92838b2f48a3250c94830ad541a1ccace0c4907bd4c7164265062cc5de6458c92317b98936dc934479d23ccc1ea292bc7921a8ac1ea18abc50e040c8202600c0a32a06938c1059c741ea292bc06a2b07a883af1438cf2317b98936dcf340499483598a0984c08662b029071c1470dc64c41b130c526187098462f60c57630540a41c7008a34441a316430999881948c4a0f51495e0351583d441d78a1d029071c14705e44241a40ef0f130c5260430d2184ccc40ca462441891902c0a41c7041c128d287814838e01146888362f60c5760c50182580c4522517029071c0228d71441898a28c5226285598a0984c5a2618a4c18a2184c8c404a2624720d49c6082ce384902f72441ab9228cf0b17b0c3bb1e68261a130130771441898014480a14a0c281a8388303a0310e267269c9699c945ee6247b738708805441328414190d9c9a70da720c118148c2c50c30041502030a204708183082)
private def tr_100 : List Nat × Nat := ([25,37,38,42,82,84,88], 0x49cd62d00ff42310ce306b164fed848502307a441aba0292b2244899c5240db492416019c60c4877a60604c2ce4d5101aecc1064065151036b4830d415aa40c14ea871103548202154129c60c4877a1130a86057b9070d4e80c670589881948c19c623272d4826eae2435a99c94315b8a1c79899c60d59c9fdccf4e4d5209aecd131046718358b27f6c24281183d220d5d01404899c1ac48c1fda410d6466d62c60de563a4e6b16807fac4538c1ab393fb0533b392862b726296a1a35919c9cd62c7feac74e4e6b16aff56a83372170d7b8e50d4ee0c281183d220d5d014548911cabca20c4c515049431524b4e306ace4fec14cece4a18adc98a5a868d646727358b1ffab1d3939ac5abfd5aa3408c4c40ca462538c18936f50345499824a38a92583372170d7b9070d4ee0c5405298284a34a1e7183121dea6180c5206056039c5260db41126626206523127182bdc8386a77066202c9cd62d00ff588a7149036d249058067183121de9818130b30704947150128d824a18a8a18492b07b98b28bef28a0304cdac58c1bcb01296367250c56e2871e626716a4e4d6e678330338a481b6a61a4e5a902dd56a92b12249183d220d5c91408098030c86864065151036b4830141540dcb418172b8d1506566282613169c5260db4112667149036d24902616726a880d76608320328a881b5a4186a0ad52060a75438881aa41010aa0944c40ca46246501928c295146806120305303720a0895059e51062600512028528320c48c815a41821920e9c60d62d3fdad308e45ee41c5539c508805441328414118148c2c50c30041502030a204708183082)
private def tr_101 : List Nat × Nat := ([19,41,50,52,74,76,84], 0x26a312540aa325311598a0984c5a0a28a345162144bca40c645248205520808550498a0339418a16f8c5406097316505d2c051624a1ba84302c9cc5a0bb6b11124567283144df2448ec5276118b98b3976b61e044ac5ee6ace0fee208092af735270676904b398a1b8c51cca8c566a3125451a4988c5ec4903bd249162462c49437544b012562e62460dad2090c0b2731682edac4449159ca0c5137c9123b149d8462e62ce0dad87a293064a49a7182b98b302e971a1ac2b98b182e958e9a8c49503a8c9cc462c59cc1dace686b0b272d0306dab1ce62cc5ba4538ca8c566a3125451a4988c5ec4903bd249218464e62d05db5888122b207149832524d4d4624a815464a622e62cc5ba4c582e3260f072903067ae5458918b98b3976b8963a86c5cc49c7b59c7298767283142df18a80c1206056038b0c50dd424c562c49437524b218164e62d05db5888922b39418a26f9225149832524d38c15cc598174b8d098067283142df1828ec5276118b98b3976b61e044ac41860343003079441ada0180f12f064415794818c8a49040aa41010aa0928e55aa41c14ba8f154060a28a345160144941c98628aec0122ae49ca0aaca08892b17b1240ef4925272d0306db20486119398b40f6d6222c48c5cc59cbb5c4b298767283142df18a80c1206057316305d2c04158d59cc50dc6b0ca315828a28d1458872a4289794818c8a49040aa41010aa0928e65aa41c14ba8f194066a30a5451a3240c5260c9493403090182981b8a3045204a34250250e140d41c4181d0188712d3901099c908805441328414f735270e76e0c118148c2c50c30041502030a204708183082)
private def tr_102 : List Nat × Nat := ([19,38,44,52,73,82,88], 0x250728c2dd82c84ca0e6aca1fde4588e33071481ad9c487032380583ca41d7901c67918bd683036d79a2a0cbd05182ad4162a8c98a356628261316310690c2646206523121982c4c3049261d3924c1b68224cce49206da49204c2ce2d48c1adcc109a360f50c55e0c51e03650735670fef03c0805839aa40337802941cd59c3fb8381d1c02c1ea18abc80e58c4b9683985b3ac501c65c0d271820b38e8a4e61d9640e36061b07a862af20396312e5a0e616ceb152839ab387f781e8c02ce307ad00ff630a50728c2dda0680e33073548066ee04980183dca48b3e8265a92ce2f5a900ff56a8334219819c9260db530d39458b49bfb5a6024c8122520c3152150d928c20daca0c551959cc50dc662c59099356728773916220ca904042a824a3956a907052ea3d07a862af02a8694626707b0a3df0a38f32b26ace506e672c29151480c946106d690a0c06c1ca106b6806028c8141540c8733231032918900c24060a60635858bd681836d58e7b9250d5c09255ee48835724501e15e0e0a29234516134a88a45c51062628a9c9260db4112667249036d24916616707b0a3df2658301b072841ada018aa0b051491a28b18a4646206523122982c58b316e93160c4a84a34a1e7249836d004990182c58b302e93025300ce0f6285be31502624130b389060b66609271820b48251c6c9cd5a8e1fdd4788c13383d841ef8c2435a983d441d78a1c35859c60f62c7feac706304301b072841ada0180a0aa41010aa8105e45ee4883573c311226728b524d6d248312214110906903b8a20c4c00a24050a506140d41c4181d0188712d3901099c94e516a4fadccf41cd52059bb450880544132841528b5270eb710c118148c2c50c30041502030a204708183082)
private def tr_103 : List Nat × Nat := ([13,35,44,50,82,84,88], 0xe394311833951942bca3145851c718949c6082ce3a3072ce4dcc0ac8c1c7206b32061388b905106a770a1a0a8ca15e518a2c28e83d491073e00a0aa41010aa8125045ee6a502cbd2888e1318396726e6e24159189881948819262338a483b69248ca4b38c18936f493438199c60c48f7a80e0404c60e59c1b9c010a2345103289841b5a22a4a30a5451a19848cc158b30c17498701e15ed62c60db5e0a6620e5804622230d944c20dac61408898c1cb383738828c1cb3937302b23071c81acc818ce23139880b4cc49cb398171b8d14e65662826131671ca088ce5a5150836b038899c5241db511c84917b9a940b2f4a22384c60e59c9b9b89056465151036b1032d4164f6ad4807fab55283d8928bfe0124a09159030bc0bd25106ae786024a80a14a0e6620e5804622230d944c20dac61408898830404c01a904042a824e3943118028571ca088ca08c72af618a2bb0c58ef32730972ce605c6734a719839481073772a7b9a83832f79e0bc0c1ea48839f3c34a2a306d651a1c10ce306247bd407020263072ce0dce008511a2881945420dad11447098c1cb393737120ac8ca2a206d620602928141540e5151036b06505928c29514688612620599883960c48261a60e060960311068c58122520dc7282230472a228128b7b9a83832f0cf3a67817b0c315d8f34730d945073075739a1c50ce2920eda88e1c8e9c625271820b38e2304ce306249bd309250650922d4a0e0a3d288c90338c18936f493408198c1cb383738021440ca26106d688a4106a904042a8246501928c29514680612030530311c8a0e20c0e71439059c9ed62c7fec870d015a81820d40e1100a8826508282b1b1839670ee6b0c118148c2c50c30041502030a204708183082)
private def tr_104 : List Nat × Nat := ([13,35,50,52,76,82,88], 0x8b58b4176d08c43393d8926f4c24549193d892877a4961c8ac5ac5947b694711a55aa20c14eb494e4f6247bd48721e360f720a1cdde88912b38a883b72248882a820d52080855049e5206322925302ce306b16aff58a82b52a2850a86854060f51035b2834e515183af095199ca2a4875e5260442c5ac58c1b6c414e49306da49a6282ce507b144ff98a82c2216019c9ec4877a606941cb41cdfb8a719928c20daca3507b9470e6ee54b505941eb51c9fbad531476306b14817fac5439219c9241db521c38191a0c8ce662618a4c30e1c0e9c625271820b38e93dcc49c3fdb0f118848c1246059c9ec4937a6124248b5283828f4a2928c20dac2d416718356a47fab5459a1720a20d4e82d32859bd8928f7a996324ac526106ce49a33c6ca0f5189bb3cd122167151896e4490e064c51b331072c18738c45cb398171b8d15464a732b31413098b45ac5987b69030d9c60d62cdfec0d11a667249896d18921245a941c347a5111a16716a880d75a48312218818a4c20d9d10c049930371ca088ce5a2d62ca3db4334ace306b166ff5a687032628d99883960c39c622e59cc0b8dc68a73253018b0c515d862c76099c9ec59c9fdb0f022562d62c60db62082c22160193d892877a6062ccece4f624bbd4cb38e50c4672c0915024a80a14a0c0912906a41010aa092cc504c228c554603251841b594694502050550383ca20d6c28a160f50835b28319e264f59cc4dcde684732231130b98799883960098884c34c1c2b22120d2079c60d62d5fe816290ad4ce515083af283022162d62c60db62082c03393d890ef4c0c098904c2cc191c25ee390159b89024264f72ce0dce40a0f28835b0a28583d420d6ca0c0789783828a28d1459c7282230472a228128b11c8a0e20c0e71438059c60d62c7fec070d015a81820d40e1100a8826508282b1b27b9670ee6b0c118148c2c50c30041502030a204708183082)
private def tr_105 : List Nat × Nat := ([19,38,44,56,73,82,84], 0x9188194819888c8160520e3820e3146acc504c262c330589860924c39ee4a0e2cbc2250912265062483de9248b21b26ace50ee722c669559cc50dc662c35859c60f62c7feac7066367230836b4c3218462f62d06db58888f3a479983d441d78f243395814838e0a38ea1a720d49c6082ce38121328b52706b7205393989307fe06e32f72462ab9c3a431328b5271eb721c668d8a4e61d9661d338d9c60f5207fecc74e46106d690a0c10ce5073121ffa01a72735670fef33c18a90a86ce4a206d650604d2826167183d8b07fb30486058bd8b4036d6228bd8b30b6d08b1328c1ab203fb5927448c5ee5a0e0fbe2ea728398927fce2484917b92838b2f4a223ce91e660f51075e3c9162262c598b74c4b0cc560520e3828e3106c52730ecb30e99c6ce307a903ff66390c2338c1ec5a3fd6220c10ce5073121ffa01a72735670fef33c18a90a86ce4a206d650604d282616726a880d5e60a2c598b748a895518ac1ea292bc5163bc8bdc941c597bcf112865062481de92490c2317b10316dac44f72507165e15285c8394153a0b41ee524b9f24b11e760f51495e3c94ce567183d8b2ffb32c65158b1662dd262c289588b814838e011468883462e7152060d762a96a4b162d2736d6b4ca61d9c1ec50f7c62a5a86cdcd5a900fdd6a9100b38c1eb403fd8229b9ab41c1fbccf066343303391841b5a6181213206b398a1b8c51caa8c560f51495e28b19e45ee624c2db9e680e32e0606090302b01b0c51cd028c35451b07a862af1439631338bd6a40bfd58a4ad4ca3062d26fed69a0f72922cf9498b15258898b1662dd312ca31583d452578a2c67919c60f62cdfebcd02064101300635858bd681836d58e0bc0bdc9106ae786024c8122520e4d398369b4d1106646206523124102a904042a824a3996a907052ea3c65019a8c2951468061203053031148b8a20c4c51507a8a3af00a86ce4a206d65061902c0a41c7041c65159a8c2951468a6122291720e5154e51533959c9cd59c3fbccf0d6162c594774ac7166167183d8b2ffb32d162cc5ba4c58312a14150946943b8a20c4c00a24050a506140d41c4181d0188712d3901099c90880544132841528b5270eb710c118148c2c50c30041502030a204708183082)
private def tr_106 : List Nat × Nat := ([19,37,50,56,74,76,84], 0xe414512844152144bca40c6452482055208085504966282611262a928183d25257492cb4918bdab49c3fdad311616307b56407f6b2428911440ca2918ace88a78c4bd45106b678a0244a4e30416904538d814838e0a38241af2903191031d454e522e39441a9ce59ee6a8e1cdd47a307b56407f6256462f6ad2707f6b4c28911440ca2918ace88a2244c1ed49019da49460f6acc0fec2b4cacc504c262d32819c1ec524bff4cb018a6307b16607f6c043799920c3059a61c9419424ace4d52504f7d288134b3941cb403fd9820c80ce513103af48345456728b54827bf15458a18b1672876b8962c9abda7286b36962c8890e55e5206322927102c1ee6a924efdc48ce4b3941cc59bfd71a3c0c9cc462c59cc1dace6a4e62ca2db64598822461d2304c60f6249bd3092d2462f6ad270ff6b4c35859396818b6d58e22c4c60f6ac80fed64a307b56707f703c28911440ca2918ace88a02928122520e6a3125404623351852a1851546566282613165140bd45106b65161bc48c5ce5072903ff45a86ce5073163ff5638331b30e170d7079ca0e5a91fead54e5073168ff58883043183d890ef500d39460c48ffe0f31b373568383f799e2cd296606728398b2ffb32c09159398b4036d90249c6082ce38a902b31413094124c560f49435d24b22016728398b47fb04416210b00b03ce5183123ff83cc6cdcd5a0e0fde678b34a59819ca0e62cbfeccb024564e62d00db6409271820b38e2a40acc504c2504931583d250d7492c16210b00c60f6243bd3030201600e293064a49a8c1ed5901fd8959183d2525749240495598a0984a09a62af6ace606e6d34279991862930c285122288194523159d114f1897a8a20d6cf1517b569387fb5a61ac2c58b3987b5ac7118760c31077c30906064300307b9aa487bf8067b9aa287376960244a4e30416904538d814838e0a38ca4aa3999a8c49514682622120d794818c8818ea2a729171ca20d4e72cf735470e6ea3c67253382b968302e571a8a4c39292682832130d3079a8c49501188cd4614a86145519598a0984c594502f51441ad94580f12f06e414512a0b48c3149814c34a612b31413098b146260520e3828e0906bca40c6440c229111409458141540dc828a250882a4289794818c8a49040aa41010aa09194066a30a5451a0184981b905044a05054250250e140d41c4181d0188712d3901099c9460f6247bd3c708805441328414118148c2c50c30041502030a204708183082)
private def tr_107 : List Nat × Nat := ([19,38,42,44,81,84,88], 0xc59860ba422c6cdec4907bd107098444c03061862bb1828a313041460ab4a39282a84918392838b2f4a2240e920660f728a4cfa048cf52f624c3ba9e68ce22e30d72d0730b6771a328a952656628261316928c2951468883243992184c4c404a2625051483af03c08c1c941c597c0f152860828c156a0b1d454e51b16ace506e672c2695939ab41c5fbb450e4767251076e4871d434e41a938c1059c73d8b3941b58a61d9ca0c5137c62a3c08c1ee41cb97c0f19e86515a0c5dd5069a62b16ace506e6d2d33959c58b283799968b4e60da6d3439159c94315b921c150d945aa207575061c42ce2c58c1bcc474e2f6ace0fee678330337b1240ef530c458d9bd8920f7a20e4308c18b4141b6b114a3062d05ff40c60c5a7306d38862310cdec4907bd3092c8367162cc3de5638ad32530d94568317753167a0cc1ee414197bd139aa41419bb4b1d455c83941539cb3a2362e6ad0707ef17528b9ab417f70cd2b169cc1b4da68717238859c58b30f7988e2986ce2c598bbc98b1e6560f731672fde72c481d83dca4933e8125a92ce505a902ff56a8334337b1240ef530cf62d271ed6b4c371122c6cdec4907bd107218460f731682fdec4467a172d0730b6741a9c5ed59c1fdccf3a6040e32e073941cc48bfe9ba1c8ace5060c5be487298767283142df18a80c12c07041460ab4a39282a84914a0e3151e944e5a0e616ce11c65ca29035b389110666620e5831251868d4160a29075e2871e0460e4a0e2cbe078a943041460ab5058ea2af39460aace58451a220d18b828a41d781e0460e4a0e2cbe078a943041460ab5058ea2a728d8b56728373396134ac9cd5a0e2fdda28723b392883b72438ea1a720d38f9c58b28f790c51b38b1661ef261c458d9c48305b241c188d8b4e60da710c56999c5ed5941fdb4b4e2c598bbc98b0a654530331667a97b1260dd4f3539418a26f8098467283142df18282c5328b5440eaea0d08859ca3062d1fec6116684b31338b1662ef332c831572d0730b6741a3c08c1c941c597c0f152860c5a0a0db50580e3307b98b283ef7020b108580581c124a049948351ccb5483829751e0482ca2a402d59023280c94614a8a3403090182981916262b290178ac90a2f44f2307b922ab9e28512a54891148b8a20c4c515041460ab40a0a84a34a1e0f7245570548983dc5155c514078978371441898014480a14a0d040a140d41c4181d0188712d3901099c941ee496ae4969454825aa82507b923ab9c3a5152056ac4508805441328414180183dc90d5d00c118148c2c50c30041502030a204708183082)
private def tr_108 : List Nat × Nat := ([13,35,50,52,74,84,88], 0x724a30556212560f720a0cdd058d00339418626f90348611941ac5a05feb11256262e6b12317de9151731691ed6b4d270d93dcb41cdfbc9d34c462e6ad0737ded34a7197b9483833772a2384bdc7202b371213c0ca2f61841ff9e280c12060562ca305d2c04158d93d683983fbac335441829d6921c8e8e4167251076e4870de64ca1a3399618a39a0c38914248899c5241db512484914106a904042a824728d38c4a4e3041671c94196a507051e94464818a4c1929268ca020305598a0984c08aa3ae3941119cb4e506b164ff40b4885845ee39035990309c460f72902cddc280f1307b948066ef0425919416828b7558a048ace506b160ff6408300307b9050e6f00d173568387ef6862cc0ce2f618bbd4cb058062e62ca1dad8186b0b1731651ed6b1c67293386c5cc598bb5b8d250562c49477524b0de658628e6830e044ac5cd5a0e0fbe208914338a483b6a248e51a938c1059c721245a941c147a5145cc5981b5858818b98b3176b896538cbdca41c19bb9535441829d02a1af729070e6ea0c16917b8e40d6640c271183dca40b3770a3394c5cc5981b5b8d35283868f6862250ce2920eda4924448c5cd5a0e0fbe28a72830c4df06988ce506b166ff5a6930333941ec493fe8264248b5283868f4a22342ce506b164ff5a482c22f71c81acc8184e2307b948166ee151624c5ba92684b23282d0516eab151624a1ba9818124b3941ac583fd9023394c5cc598bb5b8d16606717b125dea658722b392883b72438aa1a34158b1251dd451c08958830c00c1e5106b680603c4bc1b5441829d0ca1b331072c18724c46293064a49a8182ca0628af481a048ace4d5101aec8105a45ee39035990309c45c8288353b8541ee41439bc0335283868f6862250ce2920eda4928a0aa22462e6ad0707df14458818b1250dd512c19819c5ec4877a9860302b018125520e728358b27fa05a442c22f71c81acc8184e2307b948166ee14078983dca4033778212c8ca0b4145baac502456728358b07fb204180183dc8287378068b9ab41c3f7b4316606717b0c5dea6582c031731650ed6c0c35858b98b28f6b58e339499c362e62cc5dadc69282b1624a3ba92586f32c314734187022562e6ad0707df10448a19c5241db5124728d49c6082ce390922d4a0e0a3d288c903149832524d00c14c0d041aa41010aa0915475c7286233962a8080a14a0d462b251852a28d3dca41c19b8278183dca40b3778a339499c25cb398171b8d15475c7286233962a8080a156628261282518ac94624a8a342399118888c04c2e0a28a3451671ca088c11ca88a04a2c472283883039c50de84680ad40c106a074e2f6247bd3c708805441328414118148c2c50c30041502030a204708183082)
private def tr_109 : List Nat × Nat := ([19,37,44,50,74,84,88], 0x1c828a250882a4289814818c8a49040aa41010aa094e306189bd058918b1251dd512c26117b98b28b6d60a1ac4bdcc5947b6ac70e064c51b331072c18708835ee40c5568c519256293064a49a718285c35c7288353b8310e54a6224289814818c8a4a0e6a841cdc1c048da25e518a2c18a9944cdec5147be4cb34a36716a460d6da3a0e6a8a4cdda58ea1b0735470e6ea3c6515928c2951468ce2262912184ccc41cb0624e30d1b82bdc8182ad70e9c9ec50b7c98a5440ce5183d8affa2a8330338c1890ef530c0629030481815ee62ca0db580a727b083df033c8ce4f6187be3cd4cc41cb062426117b98b28b6d60a29868ca25ee62ca3db4a394b1b272d4816eab54458993968203755927b903155a31417110b86c1cd51c39bb830d4767251076e2871e4364e6ad0707ef23d2839ab387f70723b392883b72438ea1b0735470e6ea3d069ca1acc1b4a8ce55ee62ca3db4a384b1b27356838bf758a1c8ece4a20edc90e3a86b54838a9751e1b44bdc818aad18a0b86b83c1a7286b306d2a339562ca305d251c158d587928c49501188c94614a8614951983d492873e5268a8ac589286ea8969ca307b15ff455018a40c0ac0664958a4c192926a6620e5802622130d3079c5a91835b68e62cc305d20563650735670feeb0c391d9c9441db921c750d839aa3873751e71868dc15ee40c556b87406267283d420ffd01416019c60c4877a60604c48261660d8b30c1748158d941cd59c3fbac30e4767251076e4871d4360e6a8e1cdd479c61a37057b903155ae1d01899460f5083ff40529806728c1ec57fcc5408a90444c418241640c0f0af06938c1059c741cd50839b837057b903055ae1c38098bd8918b6e18a2b44bdcc5945b694501825ee62ca0db58082f0307a9250e7cf0c45899396820375592839aa293376962444ce2920eda892328ac94614a8a3464953248c5260c949346711314890c24860b241880b54c49320205250244a4185044241a40ee5a0c0b95c68a832b31413098b3905044a82d251892a075193988c58b3981b59cd298754c03393d8a2ef8c5458819c60c4977a8963ccace2d49c7adccf1e4564e6ad0707ef23c9901024aa4e30416904538d71ca20d4e72c568d839aa28737696839aa3873751e1b82bdc818aad70e794628b0a3a0313051441ada0280a2a02892830282a81b905144a11054851302903191492081548202154123280c94614a8a340309303720a08940a0a84a04a1c281a8388303a0310e25a7202133929ca307b13ff4934e306247bd40708805441328414118148c2c50c30041502030a204708183082)
private def tr_110 : List Nat × Nat := ([13,35,52,56,74,82,84], 0xe49460aac9a4ace515249af4d3162a4b1231731651ed712c670d93dcb41cdfbb8d056364f72d070feeb0d3798a2bd26586f3a37991bc2c1ea20ebc78e32868ce658628e6830e814838e0a490922820d52080855048e51a938c1059c725065a941c147a5119494c903149832524d19404060ab31413098138e5044672d393d6839bf70b33b3798a2bd26586f3a379983d441d78f1c650d1a0c8ce658628e6830e3946a4e3041671ce41441a9c2384c9cb3901b9b8909646707b58b17fab1478099460e59c1fdc0f450562c49437544b018240c0b28c1cc583fb6028b98b1836b0ce1ac59860ba4c382b1b27b968287f75868b98b3036b71a03c2ce0f6b160ff5e0a5149036d0649191881948c498628e681461aa28d83d441d78a1c178d93dcb4143fbbc34e4f5a0e6fdc1bcec5cb38c1b59c719c35cb398171b8d40e66707b0c2df20686f32c3147341873dca41c39b8b5059c9eb520ffbad519e76707b0c2df1e68ce5328c1cc59bfb71a3c0cc4e6182cb39a72ce605c640e66518398b37f7034371930f8b9671836b70e29c6947a5065a941c347a5130c51cd028c35451ad51060a754382d22d0e599d9c1ec28b7c9963c04ca3072ce4fee0786f0b383dac58ffd78e0ac88563561c81c331b391841b5a61a293064a49a9460e49c9fd8281d9c1ec30b7c80a4248b5283868f4a23342ce0f6b166ff5a68ef32f729070e6ef3d139860b2ce686f0b07a883af1e38aa1a538d618a39a0a38ce5328c1cc59bfb71a0c0c99414261a60f28c1890ef500c06090302b01ce46106d61460b392841b59418130b3062711720a20d4ee1514159460e62cbfdc4b0245412132072310329093118a4c1929268660ac59860ba4c382b1b272ce40ee6b0d28a481b69249840b28c1cc593fb6121388b905106a770a8a0aca3073165fee258122b39290706af204599d2cc0ce0f6145be4cb09646707b58b17fab1476098b98b3836b61e0b00ca306243bd30302024100b00688918b9ab41c1f7c51458928eea2451b28c1cc597fb916044ac418125520e727ad0737ee166766f31457a4cb0de746f3307a883af1e38ca1a3399618a39a0c38e51a938c1059c725065a941c147a5119206293064a49a0182981a083548202154122a8eb8e50c4672c55010142941a8c566a30a5451a814838e04148a0a35c8288353a0b19c25cb398171b8d2083548202154122a8080a156628261282518acd4624a8a342399118888c04c2dea28a3451671ca088c11ca88a04a2c472283883039c50e484680ad40c106a074a306247bd48708805441328414118148c2c50c30041502030a204708183082)
private def tr_111 : List Nat × Nat := ([19,38,42,52,76,81,88], 0x828a48d0328a98a45662826131691880944c49460338a8c2b714681313391060b6660a0e6a900cdd409d21b273568383f793a9c54615b815465662826131604c4ce4c5981bccc138c062e624c2db9c6889133935240eb692446096102cd8520ef86120b00c5ee6243b73031621671830a3df2258f32b3935270eb733c59252c82ca0b4141bac8b1ca45c83945539cb412667183d891ffd04c180d839420d6d00cf49471524b15414282a128d71441898a1a0a28a345169290615aa0e4262618a4c18a220cc1cd52099ba0919c45c61b17312616dce3454897a4a38a9259451b38c18a1ef8a1d04999c60f6247ff413060360e50835b403018a40a0b39454606baa05391060b66438310317b9890edd10c06090302ce4c5981bcb010a6067151856e4c515465662826131691880944c4a2618a4c1a61ad1899bdac5a47fdb47056362f72d270fdeb0c45a59c98b20379592244ece306107be4494dec4907bd24902216728c18b07fb10426b11308898062e624c2db982a093338c1ec48ffe8263c06a4e3041671d38c18a1ef81d8a62f731693fdec3c489d9c5441db9124680d3286b0c51cd061ca3159290615aaa34f4198bdcc5a51f7bd148a364d59ca0dce4588942a41010aa0928e55aa41c14ba8f44c3149834c35a31337b58b48ffb68e0ac6c5ee5a4e1fbd618913b38c1841ef9124180d839420d6d00c05055037c84ce4f6b160fee4f88b4b39316406f2b2537b1241ef492416218bdcc4876e6060442ce5183160ff62084d6226111300c5cc4985b730545ee624db73cd0126520c4f22f72441ab9e28a912f49431524b4e4c5901bc895918bdcb49c3f7ad30d6158b28c174ac7122767183083df224a6f62483de9248110b39460c583fd8821308898062e624c2db98284f22f72441ab9e2a093338c1ec48ffe8260c06c1ca106b68062a44bd251c5492c55050946943c9a7306d369a1c82ce44182d990e7a4a38a80946bd250c5450c24958b98930b6e48a0304bd8b3941b5b01298767183dcc57fcc5467a98bdcc49b6e79a51cab5483829751e3280ce2a30adc51a824cce307b989ffa098137209899837a4a38a80946bd250c5450c24957b9220d5c9140789783038c981c1452468a2c26951148945b81ce4c598bbc829959c54315b9314e288313145154360a292345161c8a8cc546522328562ca305d251d39460c58ffd90e22c6ce4c5989bcac9098444c0317312616dcc14048949c6082d20a093338c1ec48ffe82634068dc646623130c52618710e34831241f2310128823111180985ce5182d00ff40c40c5ee6243b744321816728c18b47fac4419a10cc0cc3ce2a30edc02a32150d839420d6ca0c68050986983c0e66506ad0707ef03d2520c0b542a8cc1452468a2c6291598a0984c588832a41010aa0948c404a26241501839420d6ca0d03010402c01b8a20c4c00a24050a5068388303a0310e25a7202133929ca3062cdfec0d45ee6247b738741cd52059bb4508805441328414118148c2c50c30041502030a204708183082)
private def tr_112 : List Nat × Nat := ([13,38,50,52,73,82,88], 0x79ca4056608e544522e28831314549eb3983b9837999bd8928f7a78e19cca4e3041671ca4955240c9ee62921ff94980c52a41010aa81310466c29077c30944a462d62ca2db625a2d62d02db58889113389060b66249641b38358b28ffd58e334ac5a8302cd69a598a0984c586833130c124987066543303393d890ef530c06090302c58b302e96029c48305b20a2462d62d02db62283303393d890ef530c06058b58b4036d602231091826727b124de98490922820d52080855049c83941539341599cacd8520ef89969c5aa40b5d9a20b0884a4646206522067c44ce517b169fee2f88b4a9311945272035b4929ca293875b99e9c9260db4935393d890ef4c0c098904c2ce24182d99827448c5cd5a0e0fbe2ea4f72d470fee0d6a46a3b38b54316baa1c48899c48305b312479899ca293835b99e9c9240db430816727b124de9848c923331072c1891cc35cb41cc1d9ce6928333924c1b6926a727b121de9818130b30607197032c54c58b282e98965906c58b182e958e9ca291835b1121b27b968387f79221bd0cdec4947bd3c7292564f731490ffca4c19950cc0ce4f6243bd4c3018a40c0ac06a06938c1059c735283828f4a293dcc5243ff006290302ce0d62ca0ff58082d2b173568387ef6860292a904042aa04c4118b58b40b6d622245c92226728a4e4d6e248533b3830a316f931419950cc0ce49306da9862304ce4f6249bd3092d246728b16937f6b4c049948330379ca4056608e544522517389060b641448c5ac5a05b6c4506606727b121dea6180c0b16b16806dac044621520808550488c13393d8926f4c24b4919ca2c5a4dfdad3194040932b31413098128c564a30836b28d24e3041690439099c9ec48f7a90e13c688e34441a31727b968387f707243392483b6a439692339458b49bfb5a633d0ce4f624dbd3cd212662d418566a0d122267120c16cc4935283868f4a22b4c95a16718358b2ffad2cb20d8b1651dd2b1c19950cc0ce4f6243bd4c3018162c594174b01458b316e93160c608625621e728b16937f6116948933393d8926f49248611520808550498a0327b98a487fe62a2a92cdec4947bd24b09e362d62c62db462a2d62d02db58889113389060b66248c41b2310329189066543303393d890ef530c06090302c58b182e96028b1661dd261cb2050ac6ac3916264f59c80dcd64a7249836d004996a507051e90444a19c9ec4937a4924308c5ac5a01b6b1105806727b121de9818130b38b54306bb304650d618a39a0c3948202154123280acc504c260458a98b1662dd312ca315928c20daca3409099039c1ac5947fe8158d93d6730773586334ac5a8302cd69a598a0984c586833130c12498706656727b121dea6180c0b162cc0ba58084f3223991180985c4c3049204c34260260e180d83dca0d6d00c55050946943c1ee506b60aa0b07b8a1ad8a18100b006e28831300289014294188e45071060738a1a02b503041a81d07b945ad945a0f72895b38909e060f72855b3c508805441328414118148c2c50c30041502030a204708183082)
private def tr_113 : List Nat × Nat := ([19,38,44,52,74,81,88], 0x3dc9286ae0492af72441ab922a6620e580e622730d8b1673076b39a5302c1ca106b6506530ec1cd520f9ba8f0e074700b383d8316f901cd1896a4830536d1d383d8a16f8c54720d49c6082ce38492224818bdcc48b6e48a7b9283972f2672b383dcc497fe9963412ce0f5185be40d026e60e6a0a0cddc088f3a47999c1ec20f7c7920c06860060e50835b403014154820215502325099054c8232520c2b55068aa326495598a0984c5a46202513129c5a93875b99e04c2ce4c5981bccc14e4c5989bc895914988ce2920eda4924448c5ee5a0e2fbe2886b12c59460ba563a2f731693fdeb4c479d83d441d78f24a61d9c1ec50f7c62a1146c1ea18abc18a3c06ca0d5a0e0fde07a2c59cc1dac19ccccc41cb061c83119416830b7541a1ac4b165182e958e530ea9816707b143df18a8451b07a862af0628f01b0734e50e6f03d072841ad94181032080580352080855049472a750d6a907052ea3cc59460ba452c6ca0b5205baad511626505a080dd5648c823331072c18928a360f50c55e28734c35a312d49060a6da384922f72507165e91464a19290615aa834479d9c1ec20f7c7920c06860060e50835b403014640a0aa06938c1059c719204c0dee4a0e2cbc2a50952262f73125db9259112b17b96838bef8a222c4c965202f1592941682837541623cece0f6107be3c9060343003072841ada0180a0ad520e0a5d408aa3b26ace506e672c291590b9290615aa164264d59ca0dce45a672b383d851ef932ca28d83d431578a1c180d839420d6d00c05059290605aaa045519598a0984c58883323101289894e2d49c3adccf026167262cc0de66092602938c105a4141cd52099ba090dc44871a418920f9ca2d62cdfdb4d09ac44c22c1707a862af02a8694626707b0a3df0a38f01b2839ab41ff781e1c9cce44182d990e3906a4e3041671c64819c98b3037930214ca8a60662e0e69ca1cdc1c0ea4e3041671c6481598a0984c08662b3931661ef261ce90d941cd5a91fbc9d28e55aa41c14ba8f056a42a03072841ad9418700b07a862af2038aa1a518962ca305d251c158d5879c1ec50b7c0b313383d851ef932c06296a907052ea04351d5146c1ea18abc50e0c06c1c5206b68063388ccc41cb0624e30d8b9861076e71a68c4b5241829b68e3906a4e3041671c24911240c5ee6245b7245018240c0ac073945a41eb606436728b481d6e418130b3945a406b7304668d9ca2d3135b69a99883960c39262338a483b69248e41a938c1059c7192056628261302498ac5ee624bb724b0a2545122288188b91880944118888c04c2e505a902dd44c84ce516a47adc933a436507356a47ef27435a962ca305d2b1d17b98916dc91448899c5241db5124b4918b1693876b5a61346ce0f60c5be0c529806707b142df18a88c3a46092302ce0f6107be30916626707b0a3df2659451b07a883af14388b12458594168203755920c06860060e50835b4030141548202155020bc885044241a40ef0f149832524d41ea18abc0aa1a51899c1ec28f7c28e3ccac9ab3941b99cb4e2d49c3adccf026167262cc0de66084c0317b98916dcc152489148ac94830ad590a945a93875b9267c82ce507b166ff64f83032180d839420d6d00c05059290605aaa0417997b9250d5cf0c58898bdcc4976e8962a8c9925566282613162184c8c404a2625149872524d05064261a1301307828a48d14584d2a229171441898a2a4a41856a844199416a4137541212c8ca0b5205baac516426505a0a0dd6458aa32c31473418b4cc41cb0624d30d6984ce516b166feda684d63383d8316f8c1459899c1ec28f7c9961ad4c1ea18abc50e0c06860060e50835b403154160a292345161148bca31458514d1896a4830536d1cc59460ba5638e41a938c1059c7092444902f72441ab92282c0317b9890edcc0c07857a0a3055af0414150946943b8a20c4c00a24050a506140d41c4181d0188712d3901099c945ee6247b738741cd52059bb4508805441328414118148c2c50c30041502030a204708183082)
private def tr_114 : List Nat × Nat := ([19,37,42,44,82,84,88], 0x1c828a2500512e4141129414d86292f802c2338bd890ef4c0c099504c2ce2f6ac80fee6084f22278183d23155cf1444896a4830536924259172cc515cab14668d8b4e60da6d34339949c6082ce38a9020289598a0984a09062ae5a0c0b950686e33072062ab5c3a23122881945420dad114a3010282a904042aa04141189881948818720b392883b72438ca1a330599883960c3a0f288357008058398b4036d8020144acc504c250447899c5ec4937a7925180a904042aa0416110a08ce29206da206498a992467149836d24d058842c0338bd890ef4c0cc59460ba45300ce506285be315166260e62ca2db4a294b1b272d4816eab54458993965203755929ca0c28f7c9963c8a9ca35cd51ca1cdce588c133941841ef8c2468119ca0c30f7c81a1a8ea8c367251076e2871e435271820b38e62cc305d214c358b28c174947056360f731650fdeb0c86059c98b4181feb11020160e62ca0db6009cd51ca1cdc1a8ebd8b49c7b59c711696728a924d79248b24b23959ca0c5177c91614cac1cc5945b6945296364e5a902dd56a88b13272d0406eab24c411230ece506289be3091a0467282d0607fb03516ace506e648e567283145df2459112b28b54826af144c4119ca0c5137c6123408ce506187be40d0a6560e62ca2db4a28321b28a881b5a4188b12b2059c5ed5901fdac941ee62ca1fbd61a110208058039c60f6293ff46128c36707b1491ffca1d28398a40bfd6229ca0c50b7c98a0314818240c0ac060525483939ab41c1fbc8f4e2f6ac80fec0ac8ca2e6ace1fdd618b23b39414526f922c6811830c315d903446099c5ec2937a6123ccac5ab3941b99cb4e2f6ace0fee6787172e30d83903155ae1d11891440ca2a106d688a444aca2d5209abc51050465151036b1030241640dcd51ca1cdc1a8ebd8b3947b59c748e5672830a3df2458532a228d8398b28b6d28a52c6c9cb5205baad5116264e5a080dd56498822461d9ca0c5137c6123408ce506187be40d28c367251076e28749cd5a0e0fde478321a1901945420dad20d28398a40bfd6229ca0c50b7c98a0314818260e62ca0db5808300307a441aba018711307a462ab86280f12f06e51480ad5408ce22e5a0c0b95c68cf5267919c5ec49b7a79a334a99454a9325419598a0984c5a72831681ffa118867283083df18494b1b272d4806eab5468119ca0c30f7c81a5186ce4a20edc50e0c86864065151036b4832081548202154123280981c1cc5a05b6846212304ce2f6249bd3092d2462f6ad270ff6b4ca5859396a40b755aa22c4ce2f6ac80fed6484f22278183d23155cf1511891440ca26106d688a52080855048720b392883b724382a1a15015079c5ed5a49fd825a512c8c1cc5945b6ac511826717b124de9848cf2338bd8936f4f345499598a0984c594602d520e0a5d4086a3b392883b71438321b289841b5a418111338b52406b7104938c1059c724a244922248148b93968203751882328398a40bfd6220314b166182e960212c8896360e62ca2db56288c133941841ef8c2468119ca0c30f7c81a3388b968302e571a2a0cb0c51cd062ca3016a907052ea04351d5186ce4a20edc50e0c86864065130836b4830e2260518a2c18a3946b8e5106a739649c6082ce38a90202892839ca0e62c7fe8a58d9c9441db8a1c190d944c20dad20d3941cb523fd5aa1c44c1c818aad18a0cdc85c35c1c334330f38bd862ef402655662826128223ccce2f6249bd3c928c054820215502444aca2d5209abc5105844282338a481b68819262a64919c5260db493538bd890ef4c0c09859838b4e60da6d3528b9ab513f707173072062ab5c384b22b1899396a40b7558a1ad4b166182e958e735472873704d2ad520e2a5da286a3a938c1059c739aa39439b826956a907152ed14351d7b16938f6b38e22d2ce515249af2490149520cb24b23959ca0c5177c91614cac1cc5945b6945116264e5a080dd56482b1b07b98b287ef5866208ca0e62902ff588a7283142df26280c520605603728a4056aa046515598a0984c5a517356a27ee0e2e60e40c556b870d6a56312c59860ba56394c0328398a40bfd62a2310c9cb4101baa093548382975021a8ea4e3041671c25918398b28b6d58a2a4080a24a0c8c3a46099ca0c20f7c61234089a01672830c3df2068ce22670572d0605cae35392883b7143a4e6ad0707ef23c190d0c80ca2a206d6906328285064c40a130d098098390e64c4e4a30a5451a7b0c50dd411816717b0c4de98484f32279183d23155cf1444896a4830536924668d8b4e60da6d34339949c6082ce38a902b31413094120c55cb418172a0d44c40ca440c371983903155ae1c61891982ccc41cb061c23111180985a0bce5073163ff40cdcce2f6243bd4c3218160e62d03db58884b1b07316516dab1446099c5ec4937a61213c8c1e5106ae78a0402c1c8182ad8020c86ca2a106d69061c44c1c818aad18a0b86b8e5106a77060282a904042aa045411720a2895058a92243952144949a50718a8f0a942e414112a0b24a040912938c105a4110e34831241ef49431524b3905044a05054250250e140d41c4181d0188712d3901099c94e2f6247bd44708805441328414118148c2c50c30041502030a204708183082)
private def tr_115 : List Nat × Nat := ([19,37,42,56,76,82,84], 0x720a28940144b905044a505351892a023119a8c2950c2a718396807fa162062f731672fdf12ca61d9c60c50f7c62a3a868ce55271820b38e2a40acc504c250493157b1260dd49344799941ec2937a792244ece306107be44948c40ca4625029071c147066343303392881b5a6190c2282914102a904042a824d520e0a5d47a707316507fa26606728c18937fd34c39959c60c30f7c98e140cc526106ce30a0442c506182cd8825300ca307b149ff98a8cf52f624c3ba9e68a93254192986acc504c262c0525494081225271820b48229c6c0a41c7051c729171ca20d4e72cf62ce50ed6298765183d8a4ffcc5407a983da91833b7822b46c9ab3943b9b4b4e4d51c3aba8f0ce560520e3828e1ccea4e3041671d12919c60e62cbfec4b2665669033945490ebd34d38a862b726396a4b27b569387fb5a65a868d6162e5a060db5638910b38c1ca413fd89290c4ce4a106d690a0b88850467251036b10302616718396807fb305029071c072913946c9ab3943b99cb19a564d398369b4d28e65aa41c54ba8f0da267150c56e0c52d4346b0b38c1cc58ffd58e0cc6ce4a106d69860484ca0f62ca0fee40a0f6a460ceda3a4d3101698569993567283736967988c1e920eba7921248ce515245af24516696672b38398b283fd9961c84ce2a18adc18a5a92c9ed5a4e1fed6996a1a35859c60e62c7feac71e6366e6ad0707ef33d26ace506e619a564d398369b4d28e66726a8e1d5d478733b38c1861ef931c281989862930c28672a530d814838e0a3a252338c1ca413fd89290c4ce4a106d690a0b88850467251036b1034e3073165ff6259332b39460f627fe9a604de8261660e71839481ffa2d436718398b1ffab1c198d9c9420dad30c090990378393dab49c1fd829019c9420dad21537819ca307b15ff4df4dcd5a0e0fde608733a39859c60e62c7fecc7056364f6ad270ff6b0ca5a59460f6293ff293018a580d271820b38e9c1cc5941fe899954cc0ce5183126ffa6985033149841b38c294c0328c1ec527fe62a02928122520ccf52f624c1ba9e68a932b31413098b4e3072903ff45a86ce3073163ff5638f31a938c1059c74dcd5a0e0fde678b30338c1cc597fd996044a95204a0c110b106170d7075038bd8918b6e0cf12f624c3ba9e68a932b31413098b24a040912938c105a4114e360520e3828e3948b8e5106a73962304c18620ef861289862930c2a4313392841b5a4282623392881b58818730b38c1861ef931c67059c60e62cdfeb8d06064261a60f130c5260530d2984acc504c262c5189814838e0a384522228128b7b0c50dd424c55ec49837524d11e66507b0a4de9e4a46206523124308a0a45040aa41010aa0928c142a02a0ef618a1ba8498abd89306ea49a23ccca0f6149bd3c948c40ca462486114148a08154820215412328080c14c0e718396a47fab5538c1cc5a3fd6229c60e5205fec05060843003283d890ef500cc59860ba40980c8c40ca460cf311941ec2937a7927b1261dd4f34a30d9c60c50f7c50e3b149d845ec5a4e3dad8782b1b27b569387fb58652d2cdcb5201baad520a45040aa41010aa0935483829751e524ca54065152441d79498331a19819c9420dad30c39094a0e3151e314048949c6082d2098b30c1748258d8b98b40b6d58a2304ca0f6149bd30921e462f731683fdef44530d598a0984c5a250317b98b397ef896244ece2a20edc892530ece306287be3150ce560520e3828e9c54315b8314198d9c9440dad30c82914102a904042a824750d6a907052ea3d3935470eae0e674730b38c1861ef931c7819328e9cc364d3983699cd15a65662826131659cc50dc634c564d398369b4d10e6646206523126a483053609a35aa41c54bb45314767183143df18aa7150c56e0c52d4366e5a902dd56a9692245899b968203755928bdcc59cbf7b0f122767183083df22482e2216110a08903ce3073163ff56382e1ae39441a9dc1a672a798d9b9ab41c1fbccf16606718398b2ffb32c0895283814838e039489ca35c72883539cb19c15cb418172b8d05064c1e2618a4c0a61a5309598a0984c58a313029071c14708a444502517283dab287fb69693dab49c3fdad33968302e52083338c1cc59bfd81a1b8cb166182e930e8b98b40f6d70e0ac6ac3ca0f6aca1fec1ac2c5cc5a07b6ac719a564d398369b4d19c34673233057b1261dd461ca7999460f5243ff3d53968302e571a2a4c9506566282613160292a4a0520d40e0f29035d087918bdcc5a0ff7bd1122767151076e449298767183143df18a8331b392881b5a6190522820552080855048ea1ad520e0a5d478ca0260671f17b96838bef08b1338398b293fd59223d091e26507b0a4de9e48913b38c18a26f912426119c5cc5205feb050e6567183143df2638ce2317316836dae34441991881948c4a0520e3828e4148a081548202154120b14a8c142a1a15015070442c5cc5a01b6c4141ed49c39dc0f22016718398b47fb04416210b00b03a8dc0a41c7020a46726a904d5d048b243228d9172a50a0ba50718a8f0a942e414112a0b24a040912938c105a4110e34831241ef49431524b3905044a05054250250e140d41c4181d0188712d3901099c94a0f6247bd48708805441328414118148c2c50c30041502030a204708183082)

private def subArr_0 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_0.1 tr_0.2) (TreeArr.leaf tr_64.1 tr_64.2)) (TreeArr.node (TreeArr.leaf tr_32.1 tr_32.2) (TreeArr.leaf tr_96.1 tr_96.2))
private def subArr_1 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_1.1 tr_1.2) (TreeArr.leaf tr_65.1 tr_65.2)) (TreeArr.node (TreeArr.leaf tr_33.1 tr_33.2) (TreeArr.leaf tr_97.1 tr_97.2))
private def subArr_2 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_2.1 tr_2.2) (TreeArr.leaf tr_66.1 tr_66.2)) (TreeArr.node (TreeArr.leaf tr_34.1 tr_34.2) (TreeArr.leaf tr_98.1 tr_98.2))
private def subArr_3 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_3.1 tr_3.2) (TreeArr.leaf tr_67.1 tr_67.2)) (TreeArr.node (TreeArr.leaf tr_35.1 tr_35.2) (TreeArr.leaf tr_99.1 tr_99.2))
private def subArr_4 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_4.1 tr_4.2) (TreeArr.leaf tr_68.1 tr_68.2)) (TreeArr.node (TreeArr.leaf tr_36.1 tr_36.2) (TreeArr.leaf tr_100.1 tr_100.2))
private def subArr_5 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_5.1 tr_5.2) (TreeArr.leaf tr_69.1 tr_69.2)) (TreeArr.node (TreeArr.leaf tr_37.1 tr_37.2) (TreeArr.leaf tr_101.1 tr_101.2))
private def subArr_6 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_6.1 tr_6.2) (TreeArr.leaf tr_70.1 tr_70.2)) (TreeArr.node (TreeArr.leaf tr_38.1 tr_38.2) (TreeArr.leaf tr_102.1 tr_102.2))
private def subArr_7 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_7.1 tr_7.2) (TreeArr.leaf tr_71.1 tr_71.2)) (TreeArr.node (TreeArr.leaf tr_39.1 tr_39.2) (TreeArr.leaf tr_103.1 tr_103.2))
private def subArr_8 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_8.1 tr_8.2) (TreeArr.leaf tr_72.1 tr_72.2)) (TreeArr.node (TreeArr.leaf tr_40.1 tr_40.2) (TreeArr.leaf tr_104.1 tr_104.2))
private def subArr_9 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_9.1 tr_9.2) (TreeArr.leaf tr_73.1 tr_73.2)) (TreeArr.node (TreeArr.leaf tr_41.1 tr_41.2) (TreeArr.leaf tr_105.1 tr_105.2))
private def subArr_10 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_10.1 tr_10.2) (TreeArr.leaf tr_74.1 tr_74.2)) (TreeArr.node (TreeArr.leaf tr_42.1 tr_42.2) (TreeArr.leaf tr_106.1 tr_106.2))
private def subArr_11 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_11.1 tr_11.2) (TreeArr.leaf tr_75.1 tr_75.2)) (TreeArr.node (TreeArr.leaf tr_43.1 tr_43.2) (TreeArr.leaf tr_107.1 tr_107.2))
private def subArr_12 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_12.1 tr_12.2) (TreeArr.leaf tr_76.1 tr_76.2)) (TreeArr.node (TreeArr.leaf tr_44.1 tr_44.2) (TreeArr.leaf tr_108.1 tr_108.2))
private def subArr_13 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_13.1 tr_13.2) (TreeArr.leaf tr_77.1 tr_77.2)) (TreeArr.node (TreeArr.leaf tr_45.1 tr_45.2) (TreeArr.leaf tr_109.1 tr_109.2))
private def subArr_14 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_14.1 tr_14.2) (TreeArr.leaf tr_78.1 tr_78.2)) (TreeArr.node (TreeArr.leaf tr_46.1 tr_46.2) (TreeArr.leaf tr_110.1 tr_110.2))
private def subArr_15 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_15.1 tr_15.2) (TreeArr.leaf tr_79.1 tr_79.2)) (TreeArr.node (TreeArr.leaf tr_47.1 tr_47.2) (TreeArr.leaf tr_111.1 tr_111.2))
private def subArr_16 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_16.1 tr_16.2) (TreeArr.leaf tr_80.1 tr_80.2)) (TreeArr.node (TreeArr.leaf tr_48.1 tr_48.2) (TreeArr.leaf tr_112.1 tr_112.2))
private def subArr_17 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_17.1 tr_17.2) (TreeArr.leaf tr_81.1 tr_81.2)) (TreeArr.node (TreeArr.leaf tr_49.1 tr_49.2) (TreeArr.leaf tr_113.1 tr_113.2))
private def subArr_18 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_18.1 tr_18.2) (TreeArr.leaf tr_82.1 tr_82.2)) (TreeArr.node (TreeArr.leaf tr_50.1 tr_50.2) (TreeArr.leaf tr_114.1 tr_114.2))
private def subArr_19 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_19.1 tr_19.2) (TreeArr.leaf tr_83.1 tr_83.2)) (TreeArr.node (TreeArr.leaf tr_51.1 tr_51.2) (TreeArr.leaf tr_115.1 tr_115.2))
private def subArr_20 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_20.1 tr_20.2) (TreeArr.leaf tr_84.1 tr_84.2)) (TreeArr.node (TreeArr.leaf tr_52.1 tr_52.2) (TreeArr.leaf tr_0.1 tr_0.2))
private def subArr_21 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_21.1 tr_21.2) (TreeArr.leaf tr_85.1 tr_85.2)) (TreeArr.node (TreeArr.leaf tr_53.1 tr_53.2) (TreeArr.leaf tr_0.1 tr_0.2))
private def subArr_22 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_22.1 tr_22.2) (TreeArr.leaf tr_86.1 tr_86.2)) (TreeArr.node (TreeArr.leaf tr_54.1 tr_54.2) (TreeArr.leaf tr_0.1 tr_0.2))
private def subArr_23 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_23.1 tr_23.2) (TreeArr.leaf tr_87.1 tr_87.2)) (TreeArr.node (TreeArr.leaf tr_55.1 tr_55.2) (TreeArr.leaf tr_0.1 tr_0.2))
private def subArr_24 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_24.1 tr_24.2) (TreeArr.leaf tr_88.1 tr_88.2)) (TreeArr.node (TreeArr.leaf tr_56.1 tr_56.2) (TreeArr.leaf tr_0.1 tr_0.2))
private def subArr_25 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_25.1 tr_25.2) (TreeArr.leaf tr_89.1 tr_89.2)) (TreeArr.node (TreeArr.leaf tr_57.1 tr_57.2) (TreeArr.leaf tr_0.1 tr_0.2))
private def subArr_26 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_26.1 tr_26.2) (TreeArr.leaf tr_90.1 tr_90.2)) (TreeArr.node (TreeArr.leaf tr_58.1 tr_58.2) (TreeArr.leaf tr_0.1 tr_0.2))
private def subArr_27 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_27.1 tr_27.2) (TreeArr.leaf tr_91.1 tr_91.2)) (TreeArr.node (TreeArr.leaf tr_59.1 tr_59.2) (TreeArr.leaf tr_0.1 tr_0.2))
private def subArr_28 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_28.1 tr_28.2) (TreeArr.leaf tr_92.1 tr_92.2)) (TreeArr.node (TreeArr.leaf tr_60.1 tr_60.2) (TreeArr.leaf tr_0.1 tr_0.2))
private def subArr_29 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_29.1 tr_29.2) (TreeArr.leaf tr_93.1 tr_93.2)) (TreeArr.node (TreeArr.leaf tr_61.1 tr_61.2) (TreeArr.leaf tr_0.1 tr_0.2))
private def subArr_30 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_30.1 tr_30.2) (TreeArr.leaf tr_94.1 tr_94.2)) (TreeArr.node (TreeArr.leaf tr_62.1 tr_62.2) (TreeArr.leaf tr_0.1 tr_0.2))
private def subArr_31 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.leaf tr_31.1 tr_31.2) (TreeArr.leaf tr_95.1 tr_95.2)) (TreeArr.node (TreeArr.leaf tr_63.1 tr_63.2) (TreeArr.leaf tr_0.1 tr_0.2))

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

private def orbitBST : OrbitBST := OrbitBST.node 20615800404 105 (OrbitBST.node 20515134104 63 (OrbitBST.node 14178398808 24 (OrbitBST.node 14145956440 0 (OrbitBST.node 14078974616 75 (OrbitBST.node 14072498840 103 (OrbitBST.node 14070467224 1 (OrbitBST.node 14066403992 20 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14078849624 104 (OrbitBST.node 14078847640 108 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 14081075796 110 (OrbitBST.node 14081071704 72 (OrbitBST.node 14078980692 4 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14137510552 6 (OrbitBST.empty) (OrbitBST.empty)))) (OrbitBST.node 14171063960 79 (OrbitBST.node 14170016408 29 (OrbitBST.node 14146087508 8 (OrbitBST.node 14146083416 7 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14171032216 26 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 14173161048 98 (OrbitBST.node 14171260500 27 (OrbitBST.node 14171129432 89 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14178396824 24 (OrbitBST.empty) (OrbitBST.empty))))) (OrbitBST.node 14280174164 9 (OrbitBST.node 14179510840 69 (OrbitBST.node 14178593364 26 (OrbitBST.node 14178589272 34 (OrbitBST.node 14178462296 31 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14179509848 112 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 14179643954 80 (OrbitBST.node 14179641908 87 (OrbitBST.node 14179640916 70 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14181739058 95 (OrbitBST.empty) (OrbitBST.empty)))) (OrbitBST.node 20508848792 81 (OrbitBST.node 14312680020 2 (OrbitBST.node 14312616532 4 (OrbitBST.node 14307378772 27 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 14313730610 94 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 20515007128 25 (OrbitBST.node 20514943640 10 (OrbitBST.node 20512912024 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20515009112 49 (OrbitBST.empty) (OrbitBST.empty)))))) (OrbitBST.node 20590631256 0 (OrbitBST.node 20580145816 12 (OrbitBST.node 20575957592 15 (OrbitBST.node 20523526548 25 (OrbitBST.node 20523522456 55 (OrbitBST.node 20515140180 68 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20575955608 15 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 20580018840 0 (OrbitBST.node 20579955352 11 (OrbitBST.node 20579764888 114 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20580020824 0 (OrbitBST.empty) (OrbitBST.empty)))) (OrbitBST.node 20582242904 96 (OrbitBST.node 20582052440 97 (OrbitBST.node 20582050456 109 (OrbitBST.node 20580151892 115 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20582115928 0 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 20588534168 90 (OrbitBST.node 20588407192 0 (OrbitBST.node 20582246996 5 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20588538260 106 (OrbitBST.empty) (OrbitBST.empty))))) (OrbitBST.node 20613572248 91 (OrbitBST.node 20612526680 60 (OrbitBST.node 20612461208 39 (OrbitBST.node 20612270744 35 (OrbitBST.node 20590635410 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20612524696 51 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 20613318296 107 (OrbitBST.node 20612657748 52 (OrbitBST.node 20612651672 19 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20613477016 16 (OrbitBST.empty) (OrbitBST.empty)))) (OrbitBST.node 20615603864 78 (OrbitBST.node 20615572120 16 (OrbitBST.node 20613706292 83 (OrbitBST.node 20613575224 111 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20615574104 16 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 20615670328 113 (OrbitBST.node 20615669336 102 (OrbitBST.node 20615606840 84 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20615797304 30 (OrbitBST.empty) (OrbitBST.empty))))))) (OrbitBST.node 27018406484 82 (OrbitBST.node 26951168600 17 (OrbitBST.node 20716270164 18 (OrbitBST.node 20622091668 66 (OrbitBST.node 20620913048 16 (OrbitBST.node 20615803442 99 (OrbitBST.node 20615801396 88 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20621960600 43 (OrbitBST.node 20621044116 16 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 20624189841 86 (OrbitBST.node 20624188818 61 (OrbitBST.node 20624188756 37 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20714238548 59 (OrbitBST.empty) (OrbitBST.empty)))) (OrbitBST.node 20749888052 2 (OrbitBST.node 20749791828 3 (OrbitBST.node 20722624916 101 (OrbitBST.node 20716333652 5 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 20749824564 3 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 26951103128 65 (OrbitBST.node 26950912664 85 (OrbitBST.node 20749890098 3 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 26951166616 53 (OrbitBST.empty) (OrbitBST.empty))))) (OrbitBST.node 26963745176 76 (OrbitBST.node 26957388440 28 (OrbitBST.node 26955356824 1 (OrbitBST.node 26951299668 17 (OrbitBST.node 26951293592 13 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 26955362900 1 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 26957458004 57 (OrbitBST.node 26957453912 74 (OrbitBST.node 26957394516 46 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 26957584980 62 (OrbitBST.empty) (OrbitBST.empty)))) (OrbitBST.node 27017955992 100 (OrbitBST.node 26965973332 56 (OrbitBST.node 26963876244 73 (OrbitBST.node 26963749268 58 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 26965973394 64 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 27018275416 0 (OrbitBST.node 27018211928 17 (OrbitBST.node 27018209944 92 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27018402392 45 (OrbitBST.empty) (OrbitBST.empty)))))) (OrbitBST.node 27055927892 17 (OrbitBST.node 27030985044 71 (OrbitBST.node 27022596692 93 (OrbitBST.node 27022465624 0 (OrbitBST.node 27022406228 67 (OrbitBST.node 27022400152 77 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27022469716 0 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 27030853976 0 (OrbitBST.node 27024501332 44 (OrbitBST.node 27024497240 28 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27030858130 0 (OrbitBST.empty) (OrbitBST.empty)))) (OrbitBST.node 27054971480 19 (OrbitBST.node 27054906008 19 (OrbitBST.node 27033082194 0 (OrbitBST.node 27030985106 50 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27054912084 17 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 27055769172 38 (OrbitBST.node 27055102548 19 (OrbitBST.node 27054975572 40 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27055921816 41 (OrbitBST.empty) (OrbitBST.empty))))) (OrbitBST.node 27058054740 22 (OrbitBST.node 27056026162 17 (OrbitBST.node 27056023124 36 (OrbitBST.node 27056020024 47 (OrbitBST.node 27055960628 14 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27056024116 2 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 27058022996 21 (OrbitBST.node 27058018904 21 (OrbitBST.node 27056151092 32 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27058051640 22 (OrbitBST.empty) (OrbitBST.empty)))) (OrbitBST.node 27063298452 48 (OrbitBST.node 27058121266 54 (OrbitBST.node 27058057778 17 (OrbitBST.node 27058055732 22 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27058248242 33 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 27064411538 17 (OrbitBST.node 27064411476 42 (OrbitBST.node 27063363986 17 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 27064412561 23 (OrbitBST.empty) (OrbitBST.empty)))))))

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
private theorem orbits_ok_19 : checkY0 19 (degVec 19) pairCands = true := by rfl
private theorem orbits_ok_25 : checkY0 25 (degVec 25) pairCands = true := by rfl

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
    rcases hd with rfl | rfl | rfl
    · exact orbits_ok_13
    · exact orbits_ok_19
    · exact orbits_ok_25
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

namespace R38H2Bridge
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
    ∀ m : Fin 32, pop7 m.val = 3 → m.val.testBit 0 = true →
      (if (3 &&& m.val) == 3 then 1 else 0) +
      (if (5 &&& m.val) == 5 then 1 else 0) +
      (if (10 &&& m.val) == 10 then 1 else 0) +
      (if (20 &&& m.val) == 20 then 1 else 0) ≤ 1 →
      m.val ∈ dCands := by decide

private theorem dCands_complete {s : Finset (Fin 7)} (hs : s ∈ U0.powersetCard 3)
    (h0s : (0 : Fin 7) ∈ s)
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
  exact dCands_aux ⟨mask7 s, hlt⟩ hpop ((mask7_testBit_iff s 0).mpr h0s) hsub

private theorem base13_lt : ∀ m ∈ base13, m < 128 := by decide

private theorem base13_in_target (T : Finset (Finset (Fin 7)))
    (h97 : ({0, 5, 6} : Finset (Fin 7)) ∈ T) (h104 : ({3, 5, 6} : Finset (Fin 7)) ∈ T) :
    ∀ m ∈ base13, unmask7 m ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪ P0 ∪ T) := by
  intro m hm
  have hmem : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64 ∨
      m = 3 ∨ m = 5 ∨ m = 10 ∨ m = 20 ∨ m = 97 ∨ m = 104 := by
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
  · rw [show unmask7 104 = ({3, 5, 6} : Finset (Fin 7)) by decide]; exact mem_insert_of_mem (mem_union_right _ h104)

private def σ12 : Equiv.Perm (Fin 7) := Equiv.swap 1 2 * Equiv.swap 3 4
private def σ56 : Equiv.Perm (Fin 7) := Equiv.swap 5 6

private theorem σ12_U0 : U0.image σ12 = U0 := by decide
private theorem σ12_P0 : P0.image (fun s => s.image σ12) = P0 := by decide
private theorem σ12_056 : ({0, 5, 6} : Finset (Fin 7)).image σ12 = {0, 5, 6} := by decide
private theorem σ12_456 : ({4, 5, 6} : Finset (Fin 7)).image σ12 = {3, 5, 6} := by decide
private theorem σ12_0 : σ12 0 = 0 := by decide
private theorem σ12_5 : σ12 5 = 5 := by decide
private theorem σ12_6 : σ12 6 = 6 := by decide

private theorem σ56_P0 : P0.image (fun s => s.image σ56) = P0 := by decide
private theorem σ56_056 : ({0, 5, 6} : Finset (Fin 7)).image σ56 = {0, 5, 6} := by decide
private theorem σ56_356 : ({3, 5, 6} : Finset (Fin 7)).image σ56 = {3, 5, 6} := by decide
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

private theorem bridge_h2_ordered
    (A D Y Z : Finset (Finset (Fin 7)))
    (hAeq : A = {{0, 5, 6}, {3, 5, 6}})
    (d0 : Finset (Fin 7)) (hDeq : D = {d0}) (hd0_in : d0 ∈ U0.powersetCard 3) (hd0_0 : (0 : Fin 7) ∈ d0)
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
  have hd0_cand : mask7 d0 ∈ dCands := dCands_complete hd0_in hd0_0 (hsub d0 hd0_T)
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
    have ha1 : (A.filter (fun t => (1 : Fin 7) ∈ t)).card = 0 := by rw [hAeq]; decide
    have ha2 : (A.filter (fun t => (2 : Fin 7) ∈ t)).card = 0 := by rw [hAeq]; decide
    have ha3 : (A.filter (fun t => (3 : Fin 7) ∈ t)).card = 1 := by rw [hAeq]; decide
    have ha4 : (A.filter (fun t => (4 : Fin 7) ∈ t)).card = 0 := by rw [hAeq]; decide
    rw [hp0, ha0] at h0; rw [hp1, ha1] at h1; rw [hp2, ha2] at h2; rw [hp3, ha3] at h3; rw [hp4, ha4] at h4
    change (if (mask7 d0).testBit 0 = true then 1 else 0) + (if y0.testBit 0 = true then 1 else 0) +
      (if y1.testBit 0 = true then 1 else 0) + (if y2.testBit 0 = true then 1 else 0) +
      (if z0.testBit 0 = true then 1 else 0) + (if z1.testBit 0 = true then 1 else 0) +
      (if z2.testBit 0 = true then 1 else 0) = 5 - 2 - 1 at h0
    change (if (mask7 d0).testBit 1 = true then 1 else 0) + (if y0.testBit 1 = true then 1 else 0) +
      (if y1.testBit 1 = true then 1 else 0) + (if y2.testBit 1 = true then 1 else 0) +
      (if z0.testBit 1 = true then 1 else 0) + (if z1.testBit 1 = true then 1 else 0) +
      (if z2.testBit 1 = true then 1 else 0) = 5 - 2 - 0 at h1
    change (if (mask7 d0).testBit 2 = true then 1 else 0) + (if y0.testBit 2 = true then 1 else 0) +
      (if y1.testBit 2 = true then 1 else 0) + (if y2.testBit 2 = true then 1 else 0) +
      (if z0.testBit 2 = true then 1 else 0) + (if z1.testBit 2 = true then 1 else 0) +
      (if z2.testBit 2 = true then 1 else 0) = 5 - 2 - 0 at h2
    change (if (mask7 d0).testBit 3 = true then 1 else 0) + (if y0.testBit 3 = true then 1 else 0) +
      (if y1.testBit 3 = true then 1 else 0) + (if y2.testBit 3 = true then 1 else 0) +
      (if z0.testBit 3 = true then 1 else 0) + (if z1.testBit 3 = true then 1 else 0) +
      (if z2.testBit 3 = true then 1 else 0) = 5 - 1 - 1 at h3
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
    change degVec (mask7 d0) + degVec y0 + degVec y1 + degVec y2 + degVec z0 + degVec z1 + degVec z2 = 18138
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

private theorem bridge_h2_canon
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
    (h3in : ({3, 5, 6} : Finset (Fin 7)) ∈ A)
    (hd0c : (D.filter (fun t => (0 : Fin 7) ∈ t)).card = 1) :
    False := by
  have hAeq : A = {{0, 5, 6}, {3, 5, 6}} := by
    have hsubA : ({{0, 5, 6}, {3, 5, 6}} : Finset (Finset (Fin 7))) ⊆ A := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard : ({{0, 5, 6}, {3, 5, 6}} : Finset (Finset (Fin 7))).card = 2 := by decide
    exact (Finset.eq_of_subset_of_card_le hsubA (by omega)).symm
  have hDc : D.card = 1 := by omega
  obtain ⟨d0, hDeq⟩ := Finset.card_eq_one.mp hDc
  have hd0_in : d0 ∈ U0.powersetCard 3 := hD (by rw [hDeq]; exact mem_singleton_self d0)
  have hd0_0 : (0 : Fin 7) ∈ d0 := by
    rw [hDeq] at hd0c
    by_contra hnot
    have : ({d0} : Finset (Finset (Fin 7))).filter (fun t => (0 : Fin 7) ∈ t) = ∅ := by
      ext x; simp only [mem_filter, mem_singleton, notMem_empty, iff_false]; rintro ⟨rfl, hx⟩; exact hnot hx
    rw [this, card_empty] at hd0c; omega
  obtain ⟨y0, y1, y2, hy0, hy1, hy2, hylt, hYeq⟩ :=
    extract_pair_masks 5 (by decide) Y hY (by omega)
  obtain ⟨z0, z1, z2, hz0, hz1, hz2, hzlt, hZeq⟩ :=
    extract_pair_masks 6 (by decide) Z hZ (by omega)
  by_cases hlex : lexKey y0 y1 y2 ≤ lexKey z0 z1 z2
  · exact bridge_h2_ordered A D Y Z hAeq d0 hDeq hd0_in hd0_0 y0 y1 y2 z0 z1 z2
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
      rw [hAeq, image_insert, image_singleton, σ56_056, σ56_356]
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
    refine bridge_h2_ordered A D Y' Z' hAeq d0 hDeq hd0_in hd0_0 z0 z1 z2 y0 y1 y2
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
    (hA : A ⊆ U0.image (fun a => ({a, 5, 6} : Finset (Fin 7))))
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
    (hnot12 : ¬ (({1, 5, 6} : Finset (Fin 7)) ∈ A ∨ ({2, 5, 6} : Finset (Fin 7)) ∈ A))
    (hd0c : (D.filter (fun t => (0 : Fin 7) ∈ t)).card = 1) :
    False := by
  have h34 : ({3, 5, 6} : Finset (Fin 7)) ∈ A ∨ ({4, 5, 6} : Finset (Fin 7)) ∈ A := by
    have her : (A.erase ({0, 5, 6} : Finset (Fin 7))).card = 1 := by
      rw [card_erase_of_mem h0in, hA2]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp her
    have hxA : x ∈ A := (mem_erase.mp (by rw [hx]; exact mem_singleton_self x)).2
    have hxne : x ≠ ({0, 5, 6} : Finset (Fin 7)) := (mem_erase.mp (by rw [hx]; exact mem_singleton_self x)).1
    obtain ⟨a, haU, rfl⟩ := mem_image.mp (hA hxA)
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
      simp only [U0, mem_insert, mem_singleton] at haU; exact haU
    rcases ha_cases with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hxne
    · exact absurd (Or.inl hxA) hnot12
    · exact absurd (Or.inr hxA) hnot12
    · exact Or.inl hxA
    · exact Or.inr hxA
  rcases h34 with h3in | h4in
  · exact bridge_h2_canon A D Y Z hD hY hZ hAD hYc hZc hdeg hsub hex hA2 h0in h3in hd0c
  · let f : Finset (Fin 7) → Finset (Fin 7) := fun s => s.image σ12
    have hT_eq : A.image f ∪ D.image f ∪ Y.image f ∪ Z.image f = (A ∪ D ∪ Y ∪ Z).image f := by
      simp only [image_union]
    have h0sym : σ12.symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact σ12_0.symm
    refine bridge_h2_canon (A.image f) (D.image f) (Y.image f) (Z.image f) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    · rw [← σ12_456]; exact mem_image_of_mem f h4in
    · rw [filter_image_perm_card, h0sym]; exact hd0c

end R38H2Bridge

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYc hZc _hTc hdeg hsub hex hA2 h0in hcond
  exact R38H2Bridge.bridge_main A D Y Z hA hD hY hZ hAD hYc hZc hdeg hsub hex hA2 h0in hcond.1 hcond.2
