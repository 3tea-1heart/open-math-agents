import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

namespace R38Core

def base13 : List Nat := [1, 2, 4, 8, 16, 32, 64, 3, 5, 10, 20, 97, 104]
def dCands : List Nat := [14, 22, 26, 28]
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
  (evalStream L n 89 0 no0 code).isSome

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
  cases he : evalStream (packLabels (base13 ++ req)) (13 + req.length) 89 0 (initNoFast (packLabels (base13 ++ req)) (13 + req.length)) code with
  | none => rw [he] at hc; cases hc
  | some rem =>
    exact evalStream_sound (by omega) hsym htri hhall 89 0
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
private def tr_1 : List Nat × Nat := ([35,69], 0x1cd5a0e0d9c)
private def tr_2 : List Nat × Nat := ([35,42], 0xe6a4e1aac)
private def tr_3 : List Nat × Nat := ([22,82,84], 0xf73544b58)
private def tr_4 : List Nat × Nat := ([35,37], 0xe6a0e0a9c)
private def tr_5 : List Nat × Nat := ([42,74], 0xe6b123ba8)
private def tr_6 : List Nat × Nat := ([35,67], 0xe6ace0b8c)
private def tr_7 : List Nat × Nat := ([37,69], 0xe6ad00b94)
private def tr_8 : List Nat × Nat := ([22,38,52], 0xf73542ad8)
private def tr_9 : List Nat × Nat := ([28,84,88], 0xf73544b70)
private def tr_10 : List Nat × Nat := ([73,81,88], 0x1ee6b166de4)
private def tr_11 : List Nat × Nat := ([14,42,76], 0x1ee6b123db8)
private def tr_12 : List Nat × Nat := ([22,50,52], 0xf73544ad8)
private def tr_13 : List Nat × Nat := ([22,37,38], 0x1ee6a902cdc)
private def tr_14 : List Nat × Nat := ([26,35,50], 0x1ee6a4e1cec)
private def tr_15 : List Nat × Nat := ([26,42,88], 0x1ee6b123de8)
private def tr_16 : List Nat × Nat := ([26,56,74], 0x1ee6b123de8)
private def tr_17 : List Nat × Nat := ([28,76,84], 0xf73542b70)
private def tr_18 : List Nat × Nat := ([28,52,56], 0xf73544af0)
private def tr_19 : List Nat × Nat := ([14,35,38], 0x1ee6a4e1cbc)
private def tr_20 : List Nat × Nat := ([14,38,42], 0xf73521ab8)
private def tr_21 : List Nat × Nat := ([50,52,82,84], 0x20f73544dd8)
private def tr_22 : List Nat × Nat := ([14,42,44], 0xf73523ab8)
private def tr_23 : List Nat × Nat := ([14,44,76], 0x1ee6b123db8)
private def tr_24 : List Nat × Nat := ([22,70,84], 0xf73542b58)
private def tr_25 : List Nat × Nat := ([42,56,88], 0x1ee6b123de8)
private def tr_26 : List Nat × Nat := ([41,56,81,88], 0x20f7358bde4)
private def tr_27 : List Nat × Nat := ([42,44,76], 0x1ee6b123db8)
private def tr_28 : List Nat × Nat := ([26,74,88], 0xf73523b68)
private def tr_29 : List Nat × Nat := ([26,42,50], 0xf73521ae8)
private def tr_30 : List Nat × Nat := ([26,42,56], 0xf73523ae8)
private def tr_31 : List Nat × Nat := ([26,74,82], 0xf73521b68)
private def tr_32 : List Nat × Nat := ([35,38,70], 0x1ee6ad07d9c)
private def tr_33 : List Nat × Nat := ([35,50,81,82], 0x20f73567dcc)
private def tr_34 : List Nat × Nat := ([28,44,52], 0xf73542af0)
private def tr_35 : List Nat × Nat := ([28,38,56,74,82], 0x460f73589ff8)
private def tr_36 : List Nat × Nat := ([28,42,70,82,88], 0x460f73589ff8)
private def tr_37 : List Nat × Nat := ([28,37,44], 0x1ee6a902cf4)
private def tr_38 : List Nat × Nat := ([28,50,70,74,88], 0x460f73589ff8)
private def tr_39 : List Nat × Nat := ([22,37,49], 0x35420c2c01415ee52015aa810041502030a204708183082)
private def tr_40 : List Nat × Nat := ([22,38,49], 0x7a905056a05455c510626286220a90a25e52023129271441898014480a14a0d48202154120a80b5420c2ca0c22015104ca1050041502030a204708183082)
private def tr_41 : List Nat × Nat := ([38,49,52], 0x7b905056a05e05ed50835b3c315415a5106262867a8a28d1458882a4289714808c4a49a5106260051202852837b948256a82422015104ca1050041502030a204708183082)
private def tr_42 : List Nat × Nat := ([38,41,49], 0x3ca4046208a45a51062628a1942b8a3045251cd28831300289014294188805441328414118148c2c50c30041502030a204708183082)
private def tr_43 : List Nat × Nat := ([38,49,50], 0x3dc7282b30872af71c80acce49ed51455b015157b5420d6ca0c078978369441898a188512e29011894934a20c4c00a24050a50622015104ca1050041502030a204708183082)
private def tr_44 : List Nat × Nat := ([14,35,49,76,82,84], 0x9460d50b5e0111317b96706e7104810185102)
private def tr_45 : List Nat × Nat := ([38,41,56,81,84], 0xe28c1148128d0940b4a20c4c50d028983dcc597798168c14815ab014118148c2c50c30041502030a204708183082)
private def tr_46 : List Nat × Nat := ([28,35,49,70,76,82], 0x9460d50b5e0121327b96706e7204810185102)
private def tr_47 : List Nat × Nat := ([26,38,44,49], 0x1ee494557044952244b5240c34924520571441898a188513029011894938a20c4c00a24050a50622015104ca1050041502030a204708183082)
private def tr_48 : List Nat × Nat := ([28,38,41,50], 0x20e51435b035151a82b5431438a1c518971441898a28650af28c11494738a20c4c00a24050a506118148c2c50c30041502030a204708183082)
private def tr_49 : List Nat × Nat := ([70,81,82], 0x3dc7302d308732f71c80b4ce49ed51856b015197b5420daca0c078978369841918c188612e31012898934c20c8c00c24060a60622015104ca1050041502030a204708183082)
private def tr_50 : List Nat × Nat := ([14,35,41], 0x35220c1c01225ee49c155a410041502030a204708183082)
private def tr_51 : List Nat × Nat := ([38,49,81,82], 0x598a0984218abcc404a2625079cc1b4c21ccc0c40ca4624030530383ce40da672457852902b4a20c4c50c4289714808c4a49ee594178bcb34a20c4c00a24050a50622015104ca1050041502030a204708183082)
private def tr_52 : List Nat × Nat := ([26,37,41,50,76,82], 0x7b16505d244a062f73165db62582c032835890ef4c0d17b96806db104708183082)
private def tr_53 : List Nat × Nat := ([38,49,70,81], 0x166282610862b03101289893cc20c8c00c24060a606e29011894934a20c4c00a24050a50622015104ca1050041502030a204708183082)
private def tr_54 : List Nat × Nat := ([26,70,76,81], 0x1ee498567044992244b5240c34924620571841918c188613031012898938c20c8c00c24060a60622015104ca1050041502030a204708183082)
private def tr_55 : List Nat × Nat := ([14,38,41], 0x7a4e5055609255c51062628a19ca8ca15e51822928e71441898014480a14a0d271820b38e1240b5220c1c914118148c2c50c30041502030a204708183082)
private def tr_56 : List Nat × Nat := ([26,37,49,76,82,84], 0x9460d5075e0900b28a881b5881a5183544d7a048120b27b96806eb20405057b948056aa04708183082)
private def tr_57 : List Nat × Nat := ([28,35,38,50,76,81,88], 0x20f50835b035059c5aa1db8a1c91858a1860404ca0e59c1b9c010041502030a204708183082)
private def tr_58 : List Nat × Nat := ([38,41,42], 0x7b8e5055609e05ed4883573c515225a51062628a7a4a18a9258672a3285714608a4a39a5106260051202852837b9271d5671c118148c2c50c30041502030a204708183082)
private def tr_59 : List Nat × Nat := ([35,38,49], 0x73505154e11a25ed390159b4905055c51062628629c890a25e52023129269ca088ce59c5106260051202852831100a882650829cd41c353a030041502030a204708183082)
private def tr_60 : List Nat × Nat := ([38,41,44], 0x3dc8282ad0682af72060ab5039ed494357024957b5220d5c914078578369441898a28650ae28c11494734a20c4c00a24050a506118148c2c50c30041502030a204708183082)
private def tr_61 : List Nat × Nat := ([35,41,52,74,84], 0x1151892a023118a8c2950c28aa32f51451a28b454614a815465ea29234516298488a44a2d6628261316824c1928024c80c14c0e050307358b2ed702ca2099420a839ab3836b802735270556904708183082)
private def tr_62 : List Nat × Nat := ([26,37,44,50,76,81,82], 0x20e20c0e10e267282ce4dcce49880b17b98b46dac4425918bdcb40b6d58a5104ca1054e0d6243bd3030041502030a204708183082)
private def tr_63 : List Nat × Nat := ([28,35,49,70,82], 0xd51070e0220d6a8628706282a1b182841b5941944132841491858a1860444c5ee59c1b9c410041502030a204708183082)
private def tr_64 : List Nat × Nat := ([35,52,73,74,84], 0x728a48d01148b94514685146515618a39a0c58e51ad3941119cb30c51cd01ca35a728623396018a80a14a0e2a30a5451a0184bcc30492604d30d83dac59b6b69a83dac48f6b68e83d271d9671ca2099420a08c0a46162861902030a204708183082)
private def tr_65 : List Nat × Nat := ([22,38,41,50], 0x1039480acc11ca88e45071060738a2202c0a40c6440c229171441898a28650af28c11494738a20c4c00a24050a506a41010aa090a0060e6a855b405088054413284141501839aa0d6ca0c118148c2c50c30041502030a204708183082)
private def tr_66 : List Nat × Nat := ([26,38,41,70], 0x6a4838680906b5240c3440c2491839891076e48a030481815ec594174b0138a20c4c00a24050a506a2099420a48c2c50c30041502030a204708183082)
private def tr_67 : List Nat × Nat := ([28,70,73,82], 0x20e51836b035191a82b5431438a1c618971841918c28660af30c12498738c20c8c00c24060a606118148c2c50c30041502030a204708183082)
private def tr_68 : List Nat × Nat := ([22,70,81], 0x7a90605aa05465c610646306220c90c25e62025131271841918018480c14c0d48202154120a80b5420c2ca0c22015104ca1050041502030a204708183082)
private def tr_69 : List Nat × Nat := ([28,70,73,84], 0x20a3125406a32d50c50e28708c44c312e3083231850cc15e61824930e71841918018480c14c0d441328414118148c2c50c30041502030a204708183082)
private def tr_70 : List Nat × Nat := ([28,38,41,52], 0x20a2923406a2ad50c50e28708a44a312e2883131450ca15e51822928e71441898014480a14a0d441328414118148c2c50c30041502030a204708183082)
private def tr_71 : List Nat × Nat := ([70,81,84], 0x7b90605aa05e05ed50836b3c319415a6106463067a8c29514688832430971880944c49a6106460061203053037b94825aa82422015104ca1050041502030a204708183082)
private def tr_72 : List Nat × Nat := ([37,38,41], 0x734e50d4e0da15ed40c156b4708e55c51062628a2a068ca15e51822928e6a0a0895059c51062600512028528373507154e714118148c2c50c30041502030a204708183082)
private def tr_73 : List Nat × Nat := ([28,35,50,73,82,84], 0x1251852a035196a883871438c41a430989881948c4a4a3125404623251852a1850d465aa20e1c50e09069038cc160c59877498728826508282b1b17b9670ee6b0c91858a186)
private def tr_74 : List Nat × Nat := ([14,50,56,70,81,88], 0x3dc9206ba0cf0b27b0c3be1e68c40a130d81841918c188613131012898940c20c8c00c24060a60624916a4418392284402a2099420a48c2c50c30041502030a204708183082)
private def tr_75 : List Nat × Nat := ([26,38,42,49,81,84], 0x6a4818682a489481605202312927a4a38a9258251ae28831314344a2630594178c4b38a20c4c00a24050a50728a902b562284402a2099420a48c2c50c30041502030a204708183082)
private def tr_76 : List Nat × Nat := ([14,38,49,56,74,81,84], 0x7a905056a054542a030735420e7ca0c4415794808c4a482502e28831314302024100b283d8b06f30052289941ec597799169c94825aa825392902b564284402a2099420a0b00c5cd6243b73030041502030a204708183082)
private def tr_77 : List Nat × Nat := ([14,38,49,56,73,82], 0x720e5154e05055071060740621ca90e265149c81d6ce48b10a520571441898a18b1224289794808c4a49c5106260051202852831248b5220c1c915183d8b2ef312c22015104ca1050041502030a204708183082)
private def tr_78 : List Nat × Nat := ([22,38,41,56,76,81], 0x720e50d4e08e55071060738a1a0a8d0165152062d75038b212518971441898a28b21a3285794608a4a39c5106260051202852830a86b5420c2ca0d283d8b2ef322c118148c2c50c30041502030a204708183082)
private def tr_79 : List Nat × Nat := ([14,37,50,56,81,84], 0x3ca40c6420a15040ad4a0e1a3d018a94307a4a4ae92590522e414112a0b41e9292ba1092ad4a0e1a3d288880af29031910320a45c828a25416014480a14a0c4922d4883072454a2a412d54125104ca1050041502030a204708183082)
private def tr_80 : List Nat × Nat := ([37,38,70,81], 0x3568302e502d32e69ca1a9da18472ae28831314515064c50ab31413098b3cc20c8c60c430981880944c49e6106460061203053036a0a0895059c51062600512028528373507154e71422015104ca1050041502030a204708183082)
private def tr_81 : List Nat × Nat := ([26,37,38,49,76,82,88], 0x48c40ca414c44a60ab31413098b45cc598bb684719218ac8c40ca462403053032902bca20c4c50d072904ad5c48912a54112144c0a40462524e414112a0b3ca20c4c00a24050a5073945aa26bd12422015104ca1050041502030a204708183082)
private def tr_82 : List Nat × Nat := ([28,37,38,49,74,82,88], 0x246206520a6225305598a0984c59aa18a1c0ea1a718949c6082ce38c902606520579441898a18851302901189493ca20c4c00a24050a50707b9483e6ea3d394526b69269ee41c5539c508805441328414118148c2c50c30041502030a204708183082)
private def tr_83 : List Nat × Nat := ([14,37,42,50,81,84], 0xd4a0e1a3c2a50bd251c5492c54050946c0a40c6450cf4947150128d7a4a18a8a19092ad4a0e1a3d288880a40e8291720a089505a05206321040ad4a0e1a3d018a942f49431524b20a45c828a25416014480a14a0e5152096aa09246162861902030a204708183082)
private def tr_84 : List Nat × Nat := ([26,37,38,44,82,88], 0x838a3055a20a360e40c156a0705c35ee394353b8308e55e51062628a838a3055a05c35ee41c353b8315014251a50ee414112a0b3ca20c4c00a24050a506180183d220d5d00c4489945a925b4924f720e2a9ce29441328414118148c2c50c30041502030a204708183082)
private def tr_85 : List Nat × Nat := ([26,38,41,50,81,84], 0x107b4e5267609a560e6a441cf9a281013182ce506e7004239511c8a0e20c0e71444896a4838692482f2244050906c0a40c6440c28951148b8a20c4c5143285794608a4a39c5106260051202852839454825aa82528a902b5622944132841507b5270e76f0c118148c2c50c30041502030a204708183082)
private def tr_86 : List Nat × Nat := ([28,38,49,73,82,84], 0x1251852a035196a883871438c41a430989881948c48660b030c12498735441c3819434c41ac31473418710c562620652312928c295146806120305303290284a35c5106262862144bca40462524e28831300289014294188805441328414118148c2c50c30041502030a204708183082)
private def tr_87 : List Nat × Nat := ([26,37,49,56,70,76,82], 0x3d66202f104b23172d0716ceb1463899bd673037339a13cc88c46261064630a7acc405e2096462e5a0e2d9d628c71337ace606e673427991188c8c31498614130d30789841918018480c14c0e631229819c5420dad3153835891ef531cf72902ad5e284402a2099420a48c2c50c301415ee52015aa810041502030a204708183082)
private def tr_88 : List Nat × Nat := ([26,35,52,56,70,73], 0x166282610e62ae3941119cb35240c3421245040aa41010aa0915405ea28a345160144941a50718a8f4a20244a4e30416904140d41c4181d018c71a638972ce605c6734618989841918c286e32330591860924c3a2610646006120305303941cd6247fdb8708805441328414118148c2c50c30041502030a204708183082)
private def tr_89 : List Nat × Nat := ([28,35,50,70,76,81], 0xf290319062913142acc504c262d2520c0b544a8cc60930ace49a220ca904042a82495018c1aa48b5e5260244a4e30416904538d618a39a0a38862af29031914938e50c4672c0285283310284c3606106463062184c8c404a2625030832300309018298188805441328414118148c2c50c30041502030a204708183082)
private def tr_90 : List Nat × Nat := ([14,37,42,56,81,82,84], 0x4a27302d308733289c80b4ce4a7230836b0a3059c9420daca0c09099039a8c2951468861313101289893dcd41c597847a123c4c1e920eba792390690e26513901699c90a4067230836b48500c24060a606938c1059c7092444902d4883072454e2a412d54121100a882650828230291858a18604c2ce2e5a01bacc10041502030a204708183082)
private def tr_91 : List Nat × Nat := ([26,38,41,52,74,81,84], 0x2cc504c228c566a30a5451a2184c8c404a2624d49070d0120d6a481868819692317ad2706d6b4c28818b9891076e88a2a44bd27282ab49619caa4e3041671c64818a4c1929268060a607259480bc564a0a29234516148a88a45c51062628a1942bca3045251c06090302bd8b282e960271441898014480a14a0e7252056ac8508805441328414118148c2c50c30041502030a204708183082)
private def tr_92 : List Nat × Nat := ([14,37,49,50,76,82,88], 0x4e2a312dc12a333924c4b69268a622b31413098b4e2a312dc1a6233945aa36bcd3405193039ca2d5135e6922c48c5cc5945b6c4b10a25e52023129283ce4056630e467283d8b3ff6c3c599d9ca0f62cbfdccb4a0f59cbb99cb02456507ace0dce4085003051441ada0280a2a02890142941a56267283d8b4ff6b4c46099ca0c4937a61213d289245a91060e48a9ca2d5275e5267b948156af1422015104ca10501415ee52015aa810041502030a204708183082)
private def tr_93 : List Nat × Nat := ([14,37,49,56,74,82,84], 0x25183125de81c8ac58928eea28e244aca306249bd449058465183121de9818100b07b16506f3004e39441a9c21ca90e265149c80d6ce48b1231624a1baa2580c0ac0629019c9420dad214a8819ca2d5075e8aa2382bdca412b57122a0890a24850af2901189494e4a206d6206720a08950584922d4883072454d256690339460d627fe9a69940ce0f73165ff665a5183123dea4384402a2099420a04c2cdee5a01bacc101415ee52015aa810041502030a204708183082)
private def tr_94 : List Nat × Nat := ([14,37,49,56,70,82,88], 0x116b1250edc122565151036b4490c8166620e5820e0986c4c20c8c60c93099c92625b493466959ca2d51b5e69a2a8c94c45662826131689841918018480c14c0de520231292524aa8a060f7316a2ffaa2c06290302ce0f62c1bcb01256a67283d8b4ff6b4c27a51248b5220c1c91518019ca306b13ff4614e516a93af2934ca16707b165de6659ee52055abc50880544132841419819ca2d4875e98648c2c50c345cb41c1b3c4101415ee52015aa810041502030a204708183082)
private def tr_95 : List Nat × Nat := ([28,35,38,73,82,84], 0x24a30a5406a32d51070e2871883486131310329189494624a808c464a30a5430a1a8cb5441c38a1c120d20781860924c39aa20e1c0ca1a620d941a830f5d30e034cca0d40c1aeb411106626206523120c86864065151036b4832081548202154123280c94614a8a3403093036a8838701106b5431438314150d50781860924098684c04c1c4402a2099420a0a06bdc8386a740608c0a46162861902030a204708183082)
private def tr_96 : List Nat × Nat := ([28,37,50,56,70,74,81], 0x3ca40c6418a44c50ab31413098b4e0c5987bc8598d9c5ee59cbfbccb296367172d483feeb54351d6a883871438672a520d618a39a0a38862af29031914902254050a506938c1059c7292066a41816aa813d0667283d8b37f6f34181983d240d7500c951983daa4933e5263248c9261c9493462050986c4c20c8c60c430999880944c4a26106460061203053039c5ee5a0ffbbd108805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_97 : List Nat × Nat := ([26,38,41,52,76,81,82], 0x598a0984198ac4c3149861c430991880944c49c8394353834151a02ca2a40c5aea07164267259cc5dce458732b38b5491ebd31c55257a4e5055692c190d9c8e60da720c339919caa4e3041671d17312616dc0dc662e62462db9c3809320489483198ac4c3149861c03090182981954360a29234516114894625c51062628a1942bca3045251c06097b16505d2c04e28831300289014294188805441328414118148c2c50c30041502030a204708183082)
private def tr_98 : List Nat × Nat := ([28,38,42,50,73,81,84], 0x1351852a035196a883871438c41a430991880944c4a261824930e8b1662dd22a255462b0728a1ad94586a0ad51070e2870483605206322061148b8a20c4c51507b9aa2e7c19ea5ec4987753cd19454a932c31473418b28c35aa18a1c50e83dcd5173e0cf52f624c3ba9e68ca2a5499618a39a0c59461ad51070e2870883462de928e2a4960b4a84a34a1e6a30a5451a0184981ce516a91aec550880544132841507b9a90e7cd0c118148c2c50c30041502030a204708183082)
private def tr_99 : List Nat × Nat := ([14,35,52,56,70,81,88], 0x251520e1d5c0282a904042aa0464113202ca2a41cdaba0d0e4167283163de64388b1b272ce406e6b24671172ce605c6e343391814838e0838aa3a55197a8a48d1458a7326291598a0984c58e51ae3941119cb4948302d50aa32c31473418b1106548202154122a80bd451468a2c728d71ca188ce58051202852830986c4c20c8c60c430991880944c4a261064600612030530349c6082ce384902d48830724508805441328414118148c2c50c30041502030a204708183082)
private def tr_100 : List Nat × Nat := ([26,37,44,50,70,81,88], 0x814818c8314898a1566282613168b96838b6706b1233897b903155a314170d8b9672876770619caa4e3041671ca4819c5aa4875e5261ac2ce4c5987bcac7164367262cc5de6458132a09859c98b303799821300c5ec4945b7305150358628e6828e0282a904042aa0444952a0890c560520632292720a2895058112a0289014294191225a92061a492310284c3626106463062184c8c404a2625130832300309018298188805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_101 : List Nat × Nat := ([28,37,42,50,70,81,88], 0x40a40c6418a44c50ab31413098b4da618adc0e31283883039c519015cb418172a0d05c662e59ca1d9dc182d3338b5420ebcd0c098904c2ce44182d99821ac2ce4c5987bcac7164367262cc5de6458672a520d618a39a0a380a0aa41010aa8122656726a904d76688a8224315814818c8a49271820b38e2a40bd250c5492ce414512a0b0225405120285283310284c3626106463062184c8c404a2625130832300309018298188805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_102 : List Nat × Nat := ([14,35,49,52,74,84,88], 0x9c5aa48f5e0b1531731662ed712ca7197b9483833772a3286b0c51cd061c6501598a0984c08aa3a728d71ca088ce5a716a923d782c54c5cc598bb5c4b29c65ee520e0cddca8ca1ac31473418715474e51ae3943119cb15404050a5066525518ac94614a8a3493098a4c19292698628e680e51ae3943119cb00a156628261282518ac94614a8a3493098a4c3929268261a1301307828a28d1459e52023104522228128b49c6082ce384902d48830724508805441328414118148c2c50c30041502030a204708183082)
private def tr_103 : List Nat × Nat := ([14,37,38,56,81,82,88], 0x138c18b06f21a0067162cc0de4c0a7120c16c8b20d9c60c58f7958e0c46ca27206d388694567287730712a38859c48305b311c391519ca8ca160520e3828e22c28483481d0522a41010aa0949ed62841ff803148141540e7182c80de56483003283dac487fe8060302b01b905044a82cf2883130028901429418242651390169c8124e3041671c46099ca0c4937a612124889205a91060e48a7cc0ce507b589ffa6fa7183166de606a7283123dea4384722f720e2a9ce284402a2099420a08c0a461628619ee41c153bc10041502030a204708183082)
private def tr_104 : List Nat × Nat := ([22,37,50,56,70,73,88], 0x8a0e60d8e08e65071060738a2a02bca40c6450c3205814838e0838a832628d598a0984c590522e414112a0b4e2d4883af0098904c2ce44182d99820c88ca2941c3a7c8319284c913249cc0b2d26a7220c16c81911945283874f9062250c1e9292ba4922cc0ce0f624bbd4cb0125520e28398363a0d08e65071060738a220284835e5206322064148b905144a82c02890142941c4c20c8c614330591860924c3a2610646006120305303520808550482a02d50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_105 : List Nat × Nat := ([26,37,42,44,81,82,84], 0x1289cc0b4c21ccca27202d33929c8c20dac28c167250836b2830242640e6a30a5451a2184c4c404a262538b94526ea26256516a4e0d6e298132a5481728a4056a504951583daa48f3e52633d4bd8930eea79a3340c9a9306da69a3388b8c367172d06dd5c688932441991881948c4a0e40c556b87054367251036b2833d250c5492c82914142c1cc5a0bb6a0b35240c349241621410285035071060740621c4ca27202d339290c48a4067230836b485194066a30a5451a018480c14c0e7152096aa0949ed6247bd4870880544132841527b5890ef4c0c91858a18604c2ce2e5a01bacc10041502030a204708183082)
private def tr_106 : List Nat × Nat := ([22,35,49,52,74,76,88], 0x9ca2d51b5e0b1531624a3baa258c92b3945a936bc93456992a8cacc504c262d1731662ed62a256728b549d7a2a94e326525518ace4a312dc51a1988ce4a20edc20e2c88c98518aec9163b04c5cc49c3b5b0f298167283143df18aa4618a4c30e3c069c625271820b38e3240c5260c9493403090182981b54838a9738a6946c1ee6a0b9bb4b154760a28a34516220a90a25e52023129271ca088ce5a0d28835b00695014480a14a0c100b07a900ad60082a1a15016a84185941a0f73548cddcaa0f73507cde07a0f52095aa094e516a47af34708805441328414118148c2c50c33dcd41c19bb410041502030a204708183082)
private def tr_107 : List Nat × Nat := ([28,35,44,50,70,81,88], 0x40a40c6418a44c50ab31413098b45cb4145b3835899bdac18b7c18a2304cded6107be30919e466f6b0c3df1e682d3338b5420ebcd0d3931661ef2b1c590d9c98b3177991604ca82624130b39354406bb3044415520808550492a0307b549167ca4c56817b5451578d2c048949c6082d2086a2a35056a883871438a71a520d618a39a0a388e13071c81acdc48a7224315814818c8a49c728623396044a80a24050a50662050986c4c20c8c60c430991880944c4a26106460061203053031100a882650828230291858a1868b968383678820404ca0e59c1b9c010041502030a204708183082)
private def tr_108 : List Nat × Nat := ([14,37,42,49,82,84,88], 0x4e29312da0a9325311598a0984c59e92862a4962142c0a40462524e598a2b944b8ca4c55261338bd8936f4934a799945460daca35331072c013110986983ce2f6b149ff9ea80c5338c1ec583fb60213c0bda5106ae78a034ab5283828f6827b9a93872f7262382c1ca412b57120a08b5283868f4062a50bd250c5492ce414512a0b00a24050a507251852a0051901849818a2065150836b44506606728b541d7a618241b28a881b588196a4a95899c60f62d3fdad30a094492224816a44183922a5072d48dd56aa0e52055ac050880544132841491858a1860482ca0e5a01bac81014160e52015aa810041502030a204708183082)
private def tr_109 : List Nat × Nat := ([26,35,49,52,74,76,84], 0x6a4838680906b5240c3440d28b5491ebc162a62c49477544b194358628e6830e3946a4e3041671c6481598a0984c08892af29011894938e5044672cc3147340a30d5146ca2d5247af287162a62e62cc5dae2594e32f72907066ee54551d71ca188ce58aa0202852833292a8c566a3125451a4988c5260c9493528b5491ebc162a62e62cc5dae2594e32f72907066ee54550d618a39a0a38aa3ae3943119cb15404050ab31413094119495462b351892a28d24c462930e4a49a098684c04c1d24e0a28a34516794808c4114888a04a2c4402a2099420a08c0a46162861902030a204708183082)
private def tr_110 : List Nat × Nat := ([26,35,44,52,70,81,88], 0x251520e1d5c0282a904042aa0439059c98b30f7990e0ac6c5cb41c3b3ac319044c80b28a90736ae834551d2a8cc1452468a2c53993148acc504c262ce3941119cb41ed51039f0380583d441d7901c520d9c1ec2937c29233c899e162f624c5db9e68132b39316606f330426111300c5ec4945b730501255271820b4822a8694e358628e6828e518a994164a41816aa8d1106548202154122a80c1451468a2ce3943119cb0225405120285283224c91225a92061a492310284c3626106463062184c8c404a2625130832300309018298188805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_111 : List Nat × Nat := ([14,37,50,56,73,82,84], 0x49eb3989b98159191881948819a623393dac307fe69a1cc2ce3073163ff66382b1b27ace60ee6b0c379983daa48f3e78e3386b968302e571a3292994366a30a5451a4a0ca4c2629398165a4d08e45071060738a6a5070d1e94504059c60e62d1fec1111885482021541219cc8cc16261824930e941ec4877a8066280818162c598174b0141e9292ba1092a8291720a089505a0f49495d084954148b905144a82c02892836a5070d1e94504059c60e62d1fec114a0f6243bd403018162e62d00db58088c42a41010aa09194066a30a5451a0184981a4e3041671d283d8926f4c2424911240b5220c1c9153941ed62bfe62a9ca0f6a89ff34908805441328414118148c2c50c30041502030a204708183082)
private def tr_112 : List Nat × Nat := ([22,35,44,56,74,81,84], 0x107b5492e7c19a54ca2a6495598a0984c598628e680862b029071c14908835e518a2c18a3946a4e3041671d07b5492e7c19a54ca2af618a2bb0c588c131831241ef4c24120d9c5a92075e2061448ce2d4883af44502694092a04894830144941b4c366d30836b34d11e660f6a924cf9e4a0f6a923cf9a38ca4a64918a4c1929269460b351852a28d10c264620251312794628b039449c625aa41c54b9c5154760f51475e28b1ca35271820b38e3240c5260c94934030530371ca188ce5a0f51475e015150946943826167252016acc1054342a02d50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_113 : List Nat × Nat := ([22,35,52,56,70,73,88], 0x4927306cb0a9332731251ed692ca9155482ce4a40c1aec9506684330338bdac307fe9862b4cbda5106b66961bcc8de160f50c55e3c701ac5aa41c14bb4119c35cb398171b8d15475450af51451a28b14e64c51a6289598a0984c58d012618989841918c28660b230c124987018164c598174b0144c20c8c00c24060a606e3941119cb48c3049204c342603130832318340c260f50c55e405106260f51075e10705e35ed28835b3c301a55aa41c14bb4115475ea28a3451671ca188ce58051202852830a06c5cb41c3b3a03054342a02d50830b2834e5062cdbcc0d0d6167283163de5639441328414118148c2c50c30041502030a204708183082)
private def tr_114 : List Nat × Nat := ([22,37,41,50,76,82,88], 0x4e4930eda0521b130c5260c5112648613331072c18914c3566282613169ca0c3137a1262339418936f4934081994167203738020ac8ca0b3943b9ac30e456728b523d7a438ad1b06a8a4ad9a592a2af49ca0aad258672a938c1059c74e4930eda0521b130c5260c538c362e62cc2db5c688b13282ce406e6b2468019ca0c49b7a81a024ca4180c24c0c520328b5220ebd214239141c4181ce28891339418926f492486112202a904042a824120d814818c8819ee40c156b8715034650af28c1149473905044a82c15016a8418594180c12f62ca0ba580a728b549d7949a2f73168db588a252312818bdcc5976d8969ca2d5135e8921100a882650828230291858a1860442c5ee5a01b6c410041502030a204708183082)
private def tr_115 : List Nat × Nat := ([22,35,41,52,76,82,88], 0x4145246808a460a28a3428a328ace2a30edc51a2986acc504c262d051491a02291828a28d0a28ea2ad520e0a5d478cd033945a936bcd340499303794608a4a39c7282233969c9ee59c1fd8293d8c1eb5205febc50a6e67150c56e4c5486267249076d4872d245641a458993967203735921388c1cd41459bb850a406516a441d7a42a682a599d9c60f62cbfeccb06606728b521d7a618112a08858c1eb5201fec414e307b163ff5638301a1801834a20d6d00d38c1eb523fd9a2034ab548382976824ad4bdcc5a4bb5ad308e45aa41c54b9c5154760a28a3451671ca188ce58092a0289014294185ea42a1ad50830b28325406728b549d794984402a2099420a7b9270d56f0c118148c2c50c301225ee49c155a410041502030a204708183082)
private def tr_116 : List Nat × Nat := ([26,37,44,49,70,82,88], 0x1282ce506e60e454672af28c51614710a26052023129262cc305d204c3626106463068184ce0c5981bcc0d4a0b3981b98339999883960c385032231189841918c29cb4181728471999883960c482832130d30783945256ae2492918bd8928b6e49641c4181d0188713282ce406e6725120d8bd8918b6e88e12c8bdcc5945b6ac50182580e26106460061203053030ac6c5cb3943b3ac30dc15ee40c556b8715034672af28c5161473905144a82c0895028a80a24050a506938c1059c748624520328a841b5a42949033945aa4ebca4d3945aa26bd12444899c9a925b4925393523b6a43a0e52055ac050880544132841419819c9a90db530c118148c2c50c345cb41c1b3c41014160e52015aa810041502030a204708183082)
private def tr_117 : List Nat × Nat := ([14,41,42,52,81,82,84], 0x25139816984399944e405a672429019c8c20dad214e305731662dd2e34a3159a8c29514688613131012898945cc5901bc876117b98b49f6b61e12d289646705a0a2dd5629282ad4a0e0a3d288132a56817316505d250416017b0c50dd4c0c671191881948c49040a8388303a0310e26513901699c90a4067230836b485398b316e971a518acd4614a8a340799018480c14c0ded28835734b41451468a2c92897a4a18a9259c5182290251a128128704c2ce2a402d59829c9420dac0242651390169c8108e45071060738a2202ce4a206d620604c2ce305a01bacc1060060f6a841cfa0180f52050550303c4bdc9382ab7821240b5220c1c91538a904b550484402a2099420a7b9270d56e0c118148c2c50c30041502030a204708183082)
private def tr_118 : List Nat × Nat := ([22,35,44,52,74,81], 0x1051491a02291828a28d0a28ea2ad520e0a5d47a4a41816a85519828a48d1458c522b31413098b1106646202513126a907152e154760a2923451629c488a45e518a2c28a828a48d01148c145146851475156a907152ea3c338918b3946a4e3041671c648130394168303751303307b549167d04cb5258b9693876b5a652c2ca0b5201baad5110664620251312498081225271820b48211c6c1ea18abc18a0c06860060d28835b403354838a9738a2a8ec1451468a2c06950144941c5260c949352520c0b54220cc8c404a262415190980983b41b8e50c4672d051491a02291828a28d0a282a2a50ea41010aa09054342a02d50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_119 : List Nat × Nat := ([22,37,50,56,73,76,82], 0x26620652066223205814838e0838c51ab31413098b20a45c828225416930c515d81cc266f59cc1dcce686f33383d891ef4f1c598d9c1ec2937a996198ac0a41c7051c83883039c511014241af29031910320a45c828a25416048a80a24050a5063585945cc58f6d58e33868cc16261824930e0304c58b302e96029bd672037312b23172d28383ef5a633c0cdeb3983b9bcd0d6165173163db5638ce1a339991862930c384722718941c4181ce28880b331032910324e3041671c67254988992064930836724d00c24060a60629819c9a91075e98a225091226707b124de92490c22a41010aa0905405aa10616506945cc5a36d622945cc59b6d71a1100a882650828230291858a1860482ca2e5a01b6c810041502030a204708183082)
private def tr_120 : List Nat × Nat := ([28,37,41,50,70,82,88], 0x4a2a306d606a33331072c1870d415aa20e1c50e0906c8c40ca440c231189841918c2966282610862b331072c18914835e51822928e945483875706a3ad50c50e2871c625071060738a941672077306b23331072c10714c458628e683167b1651dd2b1c53913946c5cb3943b39cb4e4930eda08933392483b6924a6620e583122c8694835ec5947749470563561c6e0af72060ab5c38281a80e59219460a28776916028a941a4e3041671ca4810282a904042aa045411720a2895058912a4289814818c8a4a6620e5802622120d2070986983bca3045204a34250250f1308323003090182981ce516a93af2934e516a89af44908805441328414118148c2c50c30041502030a204708183082)
private def tr_121 : List Nat × Nat := ([14,37,50,56,76,81,82], 0x107a481ae84402a0815071060740621c4ce4f59c9b99c9096462e62d02db562a518398b47fb04446215208085504a716a841d7804c4ce4f59c1b9cc145e04110b28c1cc583fd8829c9eb39b7306f32339989862930c38861323101289894e4f59cdb98379919ccc4c3149861c030930383d251d74f1d328d9c1ec4977a996424ab905044a82d383d892ef421255c828a2541604ca80a24a0e72390169cc108e44e31283883039c535283868f4a28202ca3072d00ff608a716a841d7804c4ce4f59c1b9cc145e04110b107383d890ef500c060560383d240d7430816707b121de9818100b006050550349c6082ce388c13383d8926f4c2424911240b5220c1c91538c1ed627fe8be9c60d6247ff4c708805441328414118148c2c50c30041502030a204708183082)
private def tr_122 : List Nat × Nat := ([26,37,44,50,73,82,84], 0x1e518a2c0e51a728981ca4056672d282ce50ee60e454672af28c51614744a262f72d02db6229ab133941ed50bfe68a0404c019c625a720c14d9c74e4d5107af4874a0d5a4e1fedab94b4ab50d9b96a403755aa0cc6866067250836b4c3024f4121328b4e406b720418910906c0a40c6440c8291720a0895059e518a2c0e51a718969c83053671d282ce50ee672c0915945a72035b9020c488483605206322064148b905144a82c02892833340c9a9306da69a524cc1ed52439f29331416728358a27fcc548611520808550486b0b162c60ba5638472283883039c5194066a30a5451a018480c162c598174981310162f73168db588a250b17b98b2edb12c22015104ca1054a2d49c3adc4305806506b121de9818230291858a18603c2c5ee5a01b6bc10041502030a204708183082)
private def tr_123 : List Nat × Nat := ([26,37,49,50,70,76,88], 0xd49070d0120d6a481868818492328a441b3922a514985670449999883960c488912d49070d249088364618a4c18a0986c4c20c8c60d3945aa36bc25466728b526d792684d333945aa16bcd1409899bd8b303799829c94625b80d4667251076e2874cc41cb061d120d9ca2d5135e8922c88c0a40c645253928c4b701a8cce4a20edc50e99883960c383222120d2079398b28b6d9160304b0191625eb310178ac909e644622616f290118822911140945c83ce516a8daf095199ca2d49b5e49a2b4cce0d624bbd34b06656706b121dea6180c0b27316506dac04b31413098b0645651488367483112548912d49030d24914815e5202312920940943b5241c3404835a92061a2061248ca29106ce48a0482c81c4c20c8c00c24060a6073945aa4ebca4d3945a91ebd11cf72902ad5e284402a2099420a48c2c50c30041502030a204708183082)
private def tr_124 : List Nat × Nat := ([14,35,44,56,81,82,84], 0x9c50605aa066067251036b4c30d4160f51475e2870c8160520e3820e328a98a4566282613169a8c29514688832430989880944c4a707b0a3df03cca9e636728a8e4d5e678a723029071c149188358628e6830e2a8ea8c560f51475e28b48c40ca4624150d9c9440daca0cf28c5160728938c4a0e20c0e714440520704c2ce2a402d59823280cd4614a8a3403093033946b8e5044672d39454726ae0e676707b0a3df2638132b38a900b56608aa3a550183d451d78a2c650d618a39a0c3a6a30a5451a218a90c26462065231229c8c0a41c70524820541c4181d0186712220d794628b0628e51ae3943119cb00a24050a50738a0c0b540cc0ce4a206d69863282cd4614a8a34441921849881626202513120980983a4e3041671c24816a44183922a7152096aa0908805441328414118148c2c50c30041502030a204708183082)
private def tr_125 : List Nat × Nat := ([14,41,44,50,81,82,84], 0x9c8c20dac0242651390169c8108e45071060738a220290c1605206322063148acc504c262c3285714608a4a3a7230836b0a3059c9420daca0c09099460b38373902944e605a610e66513901699c90a4067230836b48528c160f6a841cf9418101300607857b9a91832f782941892077a00c0ae62c60ba5809640a158d9416728773586048aca27202d39024308bdcc5a0bb6b110d054672af28c5161474a3059c9b9ac908e44e31283883039c50d015ee40c156a0705e05ed2883573c301a55a0c0512028528304c2ce28302d59829a8c29514688832430989880944c4a46206521040a8388303a031cc448713289c80b4ce4a5182ce6dcce68103328c16706e700429019c8c20dad21409859c54805ab30465019a8c29514680612030530349c6082ce38492224816a44183922a7152096aa0908805441328414118148c2c50c30041502030a204708183082)
private def tr_126 : List Nat × Nat := ([26,38,44,50,73,81,84], 0x8a4e6059611265a920e1a4923106c8c404a2624339949c6082ce3a261824930e9a40ce4a402d59826280c58b302e960283dcd5173e12a2b07b9a92e7c92c269583dcd50b3e68a0404ca0b3941b9c0108e55071060738a2202c0a40c6440c29151148b8a20c4c515282ce506e60a454472af28c5161451c625071060738a945a93875b0b24af724a2ab925a45125905941672837391631cab0c51cd062c730d8a4e60d9673458858bd682836d8960a0aa0391225a92061a49294167283730522a2395794628b0a28e31283883039c51101481e0e51455b0d28983dcd5173e6960a8ac1ca106b650683dcd50b3e68a0404c0184a34a1d271820b38e9a40ce4a402d5982524c994066a30a5451a018480c14c0dc5106260051202852839c1ee6b15ff3154e0f73589ffa69a0f73549cf949a7252096aa094e4a40ad590a1100a8826508282f0307b9a90e7cf0c118148c2c50c30041502030a204708183082)
private def tr_127 : List Nat × Nat := ([22,35,49,56,70,76,88], 0xf73505166e19e266f62cc0de5e6a261064630a6b00ce506b123ff9ac8cd1a33059c9461db861c66959ca2d51b5e69a2a8cbd48282b5516598a0984c588e12f71c80acdc48882a5391794808c4a49c7282233969c1ec58f7902f1af735070e6ef0c158d8b968387675867b9a828b3708e12f71c80acdc484722d520e2a5ce28aa3af520a2ad5458cf1337b16606f2f353928c3b706986ce516a8daf34d1d465cb3981719cd354838a9751e21c4bdc7202b3392138c89c462e5a0a2d9dc288b13383d6406f2b2518019ca306b13ff4614e506b123ff9a380d62c0734159c9481835d9a20a06a03ca29306ce0493328a441b39228120b20713083231854e4a30edc02a32130d30771ca188ce58112a06950142941ce516a8daf095199ca2d49b5e49a034c981a904042a824150d0a80b5420c2ca0d3945aa4ebca4d32899c1ec5977999614c0ce516a85af4c508805441328414118148c2c50c345cb41c1b3c413dcd41c19bb410041502030a204708183082)
private def tr_128 : List Nat × Nat := ([22,38,42,56,73,81,84], 0x20520e380c522628d598a0984c58c41b231012898944c3049261cd52483a787106c1cd52499f38909245aa48c54f245486265183163de643a0f73523cf9c38cd1b162cc3ba4c382b1b17b1660ed6b0ca79983dcd5273e7aa3292c527306cb49a83dcd4933e06e2307b9a91e7ce1c668d8b1661dd261c458d83d241d7441cb4918bd693836b5a683daa20f3e0ad1b029071c14741ee6a479f0668d8b1661dd261c470d22c6907c1ee6a8b9f34b41ee6a899f389254560f73549cf9498cf52f624c1ba9e680932907259480bc56484f2227817b9220d5cf1429152a4488a45c51062628a7a4a18a9259cd51455b122899460c59779916334ac58b316e93160c4a85454a1e21d4732d520e0a5d478cd03369841b59a6a6a30a5451a0184981b8a20c4c00a24050a50609859c94805ab304150d0a80b5420c2ca0c06059460c583796028182ca3062cdbcc0d4e4a40ad590a1100a882650828300307b9a90e7d00c118148c2c50c30041502030a204708183082)
private def tr_129 : List Nat × Nat := ([14,37,44,50,81,82,88], 0x12310329033111982ce2c5987bc987116365182ce4dcd648672232059c48305b241c188d9460b387738869c48305b20623651398369c4310e6646206523123906ca3059c9b99c909645ee62ca2db5628851302903191494cc41cb01cc44e61b289cc1b4ce68710b389060b6623a5182ce4dcce482b22120d2079460b397730722a3895618a39a0a3a7249076d48710e54e41b28c16726e672425917b98b28b6d58a218a90a2605206322923102c4c404a262538b1661ef311c130d0980983c60b3941b98680172d0605ca60454199c58b317793160ccace49206da9869460b39b7381a1b8c8ce667162cc3de4c38312a188d944e40da710cf731651edae1c23957b98b28b6d28a22c4ac8165182ce4dcd648472283883039c515015c828225416094684a04a1c2b1ab0f392481b686102ce506243bd3030261660d271820b38e2304ce506249bd309092444902d48830724508805441328414118148c2c50c30041502030a204708183082)
private def tr_130 : List Nat × Nat := ([26,38,41,52,73,82,84], 0x598a0984198ac4c3049261cf72507065e11285a920e1a4920906c8c40ca440ce3113380ce5073586ff9c693033073549167d04c54897a4e5055692c6525935260db4934339549c6082ce380d320689945a93835b68269c83053618e44c71ab398a1b8ce6a672b3945aa49fdf99e628eca2f6b127fed878527b07a903167af14620d8a0c3159a61c441991881948c49040a140d7b9283872f4069bc2ce307ad00ff66f83182180d941cd6143ff40311286726a924d7924833033939ac487fe9864c00ce5073589ffa098b34b3941cd617fe996134ab54918a9e68a2a92b126286ea4963340c9a9306da69a024c8122520ccf52a3159a8c29514680612030530352080855048aa1a5189794608a4a38b153051491a28b0a454b11222911140b8a20c4c514c5019ca0e6b15ff31545ec59ae979a8942c5ec596e98969ca0e513767121ac2c5ec58ee958e1480ce507285bb4850880544132841528b5270eb710c118148c2c50c3018162f62c174b010041502030a204708183082)
private def tr_131 : List Nat × Nat := ([26,37,50,56,70,73,84], 0x117b58a487fe00c52050552080855409882327310316dac444909941662037991283dac3137a6124ac8ca2e5a507fbd698ce4a670d9ca0e62cdfeb8d22064c942640d8a0e60d8e83504059ca0e5a01fec1106606717b5860ffd30c26996a923153cd146525924e60596934339949c6082ce3a283983638239941c4181ce28a80af2903191430c8160520e3820e2a0c98a3566282613164148b905044a82cb398a1b8c1ac2c9cb40c1b6ac719c362e59cc5d9dc68672ad39060a6ce38a81a3315814838e0a384732239141c4181ce28880a120d794818c8818ad0307b4a4ae9a590522e414512a0b02254051202852835208085504a2f6b1490ffc018a40a4a05055034833286cd4624a8a34231130c4c4c20c8c61437991982c8c3049261c06090302c98b302e960289841918018480c14c0c891307b524ae924a0f6a475d3c708805441328414180183da90d7500c118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_132 : List Nat × Nat := ([28,35,50,52,70,73,88], 0x4927306cb1093328a5070e9e9445905720a20d4e50c64158a0e60d8e835262ca3ba64582b1b172d070eceb0c440583d440d6c40c3805834a3157901c670972ce605c6e34669529cc98a34c512b31413098b38e5044672d2731251ed6192564c598b7498b12455e5206322929102ca2e62441fbe418c913249cc0b2d268ce1a670972ce605c6e34339949c6082ce3a4e624a3dac3386b967302e371a29ccc98b316e9316248abca40c64525249cc1b2c424cc507306c741a945283874f4a211cca0e20c0e714490522029038125520c9213391880b6644a49398165824999c5aa48b5e48a2a92952066f624a1de9258473283883039c5110160f51035b1030e016706b062df2038132a098904c2cc1a8a360a28a3451671ca188ce58051202852839b54625b8d34a41010aa090d4646a0ad50c50e28708c44c31313083231850cc16461824930e6280818240c0b262cc0ba580a26106460061203053039c60f6b15ff31508805441328414118148c2c50c30041502030a204708183082)
private def tr_133 : List Nat × Nat := ([22,41,42,52,76,81,82], 0x3d86286ea1262af624c1ba92680f33391cc0b4cc088733331032918921815040a8388303a0310e26723901699c93d86286ea1262af624c1ba92694f332520c0b55468883323101289893d86286ea1262af624c1ba92680f32606d52483a783346cda6106d669a3106c4c3149861c430999881948c4a240b38c1ed107fe8861c02c60c50c5be4074e2d5249af44909246716a922d79228ec12f731672ed6c3ca3959c9aa3935751e11c89c625071060738a2a92c1451468a2c02897316505d2504162962028580581e7183daa17fcf5409899839290605aa1106646202513120a8c84c04c1c0f12f724e0aade0a717b5890ffc02216518396807fb10498019c60f6b13ff41301ac6726a880d5da08530338b54916bd3145525828a28d1458651317b12316dc31407897b8e50556f043395714608a4a380c1206057316505d2c0492810244a41bd250c5492d051491a02291828a28d0a282a2a50ea41010aa09054342a02d50830b2834a3073168ff5889ee49c7559c708805441328414118148c2c50c30041502030a204708183082)
private def tr_134 : List Nat × Nat := ([28,35,41,52,70,82,88], 0x918819481188c4c20c8c61528c1cb507f706e52f724e3aadc3a071b28c1cb387f781e1c02c1ed40c19ec070d6a5aa40c14ea873d4160f6a900cf5ea9ee49475580495794608a4a08e51af724e3aace394e1b28c1cb507f772a1ad4b5431438a1d3924c3b68224cce4920eda49299883960c48521a220d18b939672037304723141cc2b1ce28ce2243099bd8b3137931213c8c1ed40c59ebc50d64483133835841ef841c86119c1ed6207feb110603601daa20e1c0441ad50c50e0c50543541e516a441d7a42833433945a90ebd30c06856830a0c850362e5a0e1d9d0186b0af62cc3ba5639cb398171b8d14e65ec598b7498b05e64261a60ee3943119cb3ca3045204a34250250f051491a02291828a28d0a286a2af62ca3ba4a39aa20e1c50e0ac6c5cb41c3b3ac311014241a40ed51070e0220d6a8628706282a1b28a841b5941812132071308323003090182981a904042a82498019ca306b13ff41325406728b549d794984402a2099420a7b9270d56f0c118148c2c50c301225ee49c155a410041502030a204708183082)
private def tr_135 : List Nat × Nat := ([28,35,38,56,74,81,84], 0x83daa4933e0ca4a64918a4c39292686f22430d814838e0838e51a938c1059c74d2067241816acc118a4566282613169a8c29514688832430991880944c4a2f62441db80302ca0c5941bcb01118267183dac27fcc2488918bdcb4a0ff7c51116964e59c80dcd6488942448983daa4933e4921bc88ce460520e3820e2c44ca3073165fee2584e22f720e2a9dc28522a53891148bca20c4c514d52481a781248b5491069e48a2b42c1ed524b9f34b19454c92ac31473418b28c346a0ad52060a75439aa49034f024916a9220d3c914d51070e0220d6a8628706282a1aa0e068568328783545157819a54ca2ac31473418b10a260520e382925186b5441c38a1cf20d83daa4933e7921248c1ed52459f2454e307b586ff9a68103208098033946a4e3041671c65253280cd4614a8a3464818a4c19292680f3203090182981b8e5044672cf288313002890142941ce307b589ffa699040b392904b5504a307b5891ffcf1d392902b564284402a2099420a0a06bdc8386a740608c0a461628619ee41c153bc10041502030a204708183082)
private def tr_136 : List Nat × Nat := ([14,35,52,56,74,81,84], 0x1ea292340ca2a6291598a0984c5a46202513127a8a48d01148bd4514685146515618a39a0c59461b07b5491e7ca1c778d93dcb41c1fbbcf19e94cf03393d6836eaf3494196a507051e945029071c072913906ca293901ad9c90a2445103169841b3a2280d32d06606728d71ca088ce5a0f6a923cf833d299e366f31457a3cd194358628e6830e04cace4a402d5982518a95405ea28a345163946b8e50c4672c02890142941cd4614a8a3493098a4c192926a72520e1d5c8202ce507b168ff60888c4328c1cc493fb6121448c5a618ace88a90c48e4165062cc3de64394b1b07b5491e7ca1c778d7b9aa49c3dfbcf314766f6b1420ffcc54399d9c60d6187ff4c745cc49c3b5b0f018240c0b28316606f2c0467293388ca3073166fedc683032180183daa4873e806234cc1ed52499f349026167241816acc119e94cf0b393d6836eaf34441991880944c48ca0b351852a28d24c262930e4a49a098684c04c1d271820b38e5a92ca3073169fed698524a24911240b5220c1c915393d6a46eab55392904b5504a7252056ac8508805441328414118148c2c50c30041502030a204708183082)
private def tr_137 : List Nat × Nat := ([26,35,49,52,70,76,88], 0x2514985670449999883960c488912d49070d249088364618a4c18a0986c4c20c8c60d3945aa36bc25466728b526d792684d333945aa16bcd1409899bd8b3037998272ce605c60dc666620e5830e7106bdc7202b371211cc88e46514a0e2d3ce28b23b261462bb245a2e5a0e2d9c1b848ce2462dcc5a4a3dadc382b1ae62d250ed6b0c45a5225091225a92061a4928b9683876708b0a440520703048181580c8b12f59880bc56484f32231130b524ac1451468a2cf2901188229111409459ca35c728623396930a315d8018266f62cc0de5808c313331072c18744836716a881d7a248b30b36b1251ef532c29819ca2d50b5e98a13cc99a26261064630a334ace516a8daf34d15464a6225305598a0984c58322b28a441b3a418aa0b051451a28b112548912d49030d24910a24a40af29011894904a34250250e938c1059c741ea402b513002950148389841918018480c14c0e728c1ac4ffd04d3945aa4ebca4d07a904ad504a728b523d7a23a0f52055abc508805441328414118148c2c50c30041502030a204708183082)
private def tr_138 : List Nat × Nat := ([22,41,44,50,76,81,82], 0xf720a0ab41a0abdc8182ad40e714608a4a3a250317b96806db1053831240ef4092460f6a441cf92290c0a820541c4181d0188713391c80b4ce48101339416706e700506a8a4ad8334a99454c522b31413098b3dc828ead0882b029031914920814281a8388303a030ce25e518a2c18a3946a4e3041671cc3147340d30d6946c1ed51079f34719e462f6185763cd0a0362f60c5760c51d826507316707f6c3cb20d9ca0b3937359211c8a0e20c0e714c4050b00ce0c4943bd30334c560f6a4a1cf9a58500307b5220e7d01404950244a41ce0b3943b99cb02654051202852839b4c20dacd34a3059290605aaa3444192184c8c404a26253831250ef401255271820b48229c6bdc828ead28e220ac0a40c645248605410285035071060740661c4ca0e62ce0fed878d0033818a1bca06a7059ca1dcce58132a03150142b98b282e92821300c5ec30aec60a03cc80c24060a606098998303c2bc1a184548202154120a8685405aa106165068bdcc5a36d6228bdcc5976d8961ac2c5ee62c7b6ac708805441328414118148c2c50c30041502030a204708183082)
private def tr_139 : List Nat × Nat := ([14,35,44,52,81,82,88], 0x618a39a0398aca2e59cdb99cd11c665172ce4dcdc486b2338b1661ef2b1c33912186ce24182d920e0c46ca2e59c3b9c434a27306d308733289c81b4ce4a7120c16c8620d9c58b30f7930e0c46c438563561e4620652312618a39a0398a9cc36513983699cd0e2167120c16cc470483481dc728223396944e60da610e66513903699c90e2167120c16cc4748c40ca4624820552080855049071060740619c488835e518a2c18a2a80c1451468a2c02892837b0c315d805e660f6a841cf9e18700b383d851ef901c2995794628b0a2a23131520c2b5622a707b142df26280c5205058a90605aaa04141941c4181d0188713289c81b4ce48710b389860b66238aa33051491a28b18a458628e683163102c4c404a262406099c58b30379602098684c04c1dc7282230472a2281794628b0a28e31283883039c51101548202154120a80ce4d5083af2834e49206da20604c48261660dc7286230672a328528f89880944118888c04c2d271820b38e124889205a91060e48a1100a882650828230291858a1860484ca2e59c1b9c810041502030a204708183082)
private def tr_140 : List Nat × Nat := ([14,41,50,52,74,81,84], 0xf724e5267605c45c9394355b830ce562c49477514708e45071060738a424ab5283868f4a22202bca40c6440c82919c16828b75416044ac5cc48c1b5c41026567252016acc1154060a28a34516014480a15cc5941749412cc504c228c566a30a5451a2184c8c404a2624f290319082056a5070d1e80c54a14148ce0b4145baa0b26656717b5890ffd34c09859c94805ab30465019a8c29514680612607051451a28b24a25c9394155a4b0ce54650ae28c1149474e0c28c5be0798d9ca2d520fefccf164d67282ca4dd6459ab22d52483a79a496a1ae62ca3ba5638e51ae49ca1aace588e0b28bdc9393fb7121448ce2f6b041ffa22a2e6ad0707ded5c56819c1ed6145ff34b060360f28835b40331476707b58a17fcc540789945ee59c1fdbc1162a4b14258818b1250dd512c239138c4a0e20c0e71484956a5070d1e94444050906bca40c6440c82919c16828b7541604ca826167252016acc1154060a28a34516014480a14a0c0c12060560349c6082ce396a4a9589945ee5a4ffdad30a494492224816a44183922a7282d48dd56aa517b98b3ff6c3d392904b5504a7252056ac8508805441328414118148c2c50c30041502030a204708183082)
private def tr_141 : List Nat × Nat := ([28,37,38,42,81,82,88], 0x1251841b58028cce26182d93028b96a403755021ad4ce2c5987bcac70d415aa18a1c50e2186906267120c16c9070623651390369c4310c26462065231294548387570880b28a90726ae8245921941ed628bff48b19a564f6b12617fcd34548979441898a2a507b58a2ffc2245651520e1d5e4882d2a54052873414ce50624dbd40d1526609394155a4b4a0f6b142ff804148202600e507b58a4ffc1a0a67283126dea068893339354926bc924052548323ccbdca39499bbc9018a6716a880d75408ce22e5a0c0b95c68ca2a541931ca98a4566282613160b40ca0f6b121ff9a180c1206059c58b303796029b4c315b8166267162ca0de6658a312f2883131450e254650ac59460ba4a382c03283dac487fe606034c81a16716a880d75a094b1b172d4806eab54650130399883960c48ca3aa30d928c20daca347309944e60da673438859c48305b311c35056a883871438241a40ee5a0c0b940b8cbdc7286a770611cabca20c4c51454193142acc504c262c1301307720a0895059e5106260051202852830484ca27202d39027cc0ce507b589ffa6f84722f720e2a9ce284402a2099420a08c0a461628619ee41c153bc10041502030a204708183082)
private def tr_142 : List Nat × Nat := ([26,35,38,56,76,81,84], 0x898629302186906260520e3820e3946a4e3041671d34819c90605ab3046291598a0984c588832430991880944c498b28c1748158d72ce60dc6b0c371989862930c39c312f720a2a9dc28282af28831314348a265062ca0de645a5062ca3de422c6c9cb3901b9ac93e436727b9683fef27c3391814838e08387372399d9c54315b931c650d89862930c384e22e1897b907154ee14291529c488a45e51062628a7b907154e0dc246713130c5260c538c35cb398371b8d458518aec245132831651ef322cf90d9c9ee5a0ffbc9f0e6e4733b38a862b72638ca1b130c5261873dc838aa706e12338918b0ac6ac386254a1e2f62441dba2180c120605603839a91833b70e81ccc1cd49c19dc0f398b4941b584495814838e0a488b4ab20d9418b2037959262ca305d2b1c26111300ce2f6b0c2ff98280d3206896833946a4e3041671d34819c94805ab30465019a8c2951468d0020799018480c14c0dc72822339679441898014480a14a0c8912d49030d2494e307b589ffa69a728c18b37fb03482059c94825aa825183dac48ffe78e9c94815ab21422015104ca1053dc8386a740608c0a461628619ee41c153bc10041502030a204708183082)
private def tr_143 : List Nat × Nat := ([26,37,49,50,74,76,84], 0x41e7282b30872b079c80acce485003051441ada028ca2b351892a28d14c4566282613162144bca40462525383dcb397f70733b392862b72638ea1b07b9472e6ea3c4395814818c8a4a0f59cc0dcc1c0c8ce664618a4c30e6984ce516983af34d25e66293064a49a8b4c41db409a664618a4c30a098884c34c1c81e0f6a4e0cede984d033935420ebcd14289194523159d11444896a483869248e41a938c1059c74d206728b521d7a698120b27316806db204162141c4181d0188713079c80acce4a03122801828a20d6d0140995028a80a24a0e726a881d782c88964164e62ca2db64588b12f59880bc56492f3307b9aa497bf7a63b04c58b3981b5b0f28e654839034ba8f19cd4cd2b169881b69a69510328b5491ebd154b50d62ca305d2b1ce5a0c0b95c68b1231624a3baa258ca4a65159a8c495146a293064a49a2a0c94c44a60ab31413098b11c95ee52095ab8911255a92061a4922a0890a24a40af29011894908e45071060738a2a02b905044a82c128d0940943cd4614a801464061260737b96a46eab551835891ef501c22015104ca10505806306b121de9818230291858a18604c2cdee5a01bacc101415ee52015aa810041502030a204708183082)
private def tr_144 : List Nat × Nat := ([28,37,42,50,76,81,82], 0x8b98b4036d02c428388303a0310e26723901699c9422067282ce0dce00a6a30836b035191982c4c3149861cd50c50e2874a2e6b103ff43386bd8930eea30e23ccce0f6249bd3c92d246707ad270ff6b4c458593968203755920b088504605206322062a4cbd250c5492c1621414285035071060740619c4a4e3041671c8388303843899ca0b393733920ac89101605206322061942b165182e928e5208085504a707ad270ff6b0ca5a552c6c9cb5201baad525406716a922d794980912906671172d0605cae3454193148acc504c262d23101289894e2d5245af0048949c6082d2096a4b383d69387fb5a622c2ce5059c9b9ac908e44471a83883039c51101605206322061942b165182e928e4148a904042a824a58d9396a403755aa3280cd46106d651a0182981b905044a82d0290319082914102b5041829d4120b40ce2d5083af343022162e62d00db62082c42140d41c4181d0186712938c1059c715205e92862a496720a2895058051202852836a883871438521a220d18b91880944118888c04c2daa20e1c0441ad50c50e0c50543541c131330738c1ed627fe8c2945aa40b5d90a1100a8826508282c03383d890ef4c0c118148c2c50c30041502030a204708183082)
private def tr_145 : List Nat × Nat := ([14,37,41,50,82,84,88], 0x7a4e5055621255a941c347a511101605206322064148a904042a82433951942bca3045251ce414112a0b31405ec594174b014a3072ce1fdc1c5c8dc15ee40c156b87410360e520e0cde0898a3af7358b41fef61e1c8e8e4167251076e4872d4364e5a902dd56a88d5a45898c167203735929460b41c3fb838217b903055a81d170d945cb41c1fbc5d0e474720b392883b724396a1b272d4806eab5507a4e5267605e45e9394355bc34ce56728358517fd32c09159030404c019e6267149c80d6e67a0929075d4070d615ec594774ac716286251a58818c1892877a8969c5241db511c239141c4181ce29092ad4a0e1a3d288880a120d814818c88180c0af7316806dac0446214148a904042a82528c1cb387f70723a39059c9441db921c38b91b82bdc8182ad70e0a06a0e20c0e80c720d21c4c1e939019d9c909e45ee62ca2db5e2a716a923d7a2396a4ab50d9396a40b755aa4ac4ce0f62d20fed6985003051441ada0286b0af62c60ba56394c0205150282a81ce29206da1840b38c1890ef4c0c0985983720a28950580d2a02890142941a4e3041671c46099c60c4937a612124889205a91060e48a9ca306b15ff3154e516a89af34908805441328414118148c2c50c33dcd41c197b410041502030a204708183082)
private def tr_146 : List Nat × Nat := ([28,37,42,50,73,82,84], 0x1e928e2a0251af49431514321255aa4a0e0c7d288cd3a66819ca0f6b0dff34d4a0b3983b99cd020665059c80dce0085203392841b5a428ca4af624c3ba9268137a07998bd891836b78204c2cdcb5201bacc1096466e5a902dd56286b52351d5186b5431438a1c718949c6082ce3a0a28835b0d28583daa2933e6968a8ace2d5205aec5512226517ace407f712507b9a9387bf686239291c160f73547277ee24669d9ca0d624dff34d4a0b3983b99cd020641013282ce406e70052289941ec2937a9161480ce4a106d690a04d2826166e5a900dd6608cf52f624c3ba9e686b52a30d6a883871438241b282ce40ee640cc51d8bd8b3836b61e4ac8ca0f6249bd24921e462f72d0707def44d51070e0220d6a862870628ca1af624c3ba8c380f32f0604994838b16505d312c8291720a089505a0a28835b0080994167203738021480ce4a106d690a04c2cdcb5201bacc10d4558628e6828e12c8cdcb5205baac50d6a5461ad50c50e2871c625271820b38e2a40bd250c5492c0315014480a14a0d8a0b3941ac513fe62a4308a904042a825283d69387fb5a61ac2c58b182e958e11c8a0e20c0e714c4058b98b4036d6223280cd4614a8a3403090182c58b302e93021100a8826508282c03283d890ef4c0c118148c2c50c30041502030a204708183082)
private def tr_147 : List Nat × Nat := ([28,35,49,50,70,76,88], 0x1051441ad84142bd4828ab54164a8ab925182ab4965386c60e5a8e1fddcaa2e5a0e1d9d0186b52358562ca305d2b1c67899bd8b3037979a998839601186888364c28c5760c50182580c6a3a728d49c6082ce3a6f62c80de41308898064c28c576305096462e5a0a2d9d628c313331072c18712256241b151881b5a248aa32a28d7a905056aa2c4415520808550492a02906b31413098b11c260f71c959b8912454a7224289794808c4a4a6620e580461a220d930a315d831406099bd8b203796024308ca2e62d05fbd8884b23172d0516ceb14441552080855049451a5501828a20d6ca2c49392384c1ee392b3712248a94e460520632292044a80a24050a50728a4c1b38124cca29106ce48a248290388c46261064630a930a315d8106266620e5820e248a94c448513029031914918a158628e683163946a4e3041671c24818c1ac4883ff245018240c0b37b16606f2c052205945aa1075e9063342ce4d30edc69a0bcc84c34c1e26106460061203053039ca2d5275e52683dc72d6672d393544b7244a728b523d7a2386a0b393543b714385303393542b726284402a2099420a83dc70d66f0c118148c2c50c345cb41c1b3c41020260f71c159c010041502030a204708183082)
private def tr_148 : List Nat × Nat := ([14,38,52,56,73,81,82], 0x3dca41c59b8379d83d441d78f1cb50d9460c58f7958e0c86ce47306d3906628ece5162ce6fed87887333310329189208150710607406390690e26723901699c9450618acd0911328c16406f31243591220690c360f51075e1072d4365183163de5638321b391c81b4e4184722718941c4181ce2a728b16737f629875473338b549387df51e3292b126286ea49a2c54c58b316e9896518acd46106d651a8a0c3159a122265182c80de62486b23162cc3ba5638861a418983d441d7841c150d5077a8a48d1458492a229171441898a2a72398369843999c8e40da6724590593d68283759160a0a943be2165183d6807fb17c18210a06a039106666206523129c8e60da60e4165183163de64386733162cc3ba4c394b1b07a883af1438241a40e178d9bdcd6083ff3c30262660e4f5a900dd56a9ee520e2cdc628ece5162ce6fed878873333103291890de760f51075e3c7208150710607406390690e26723901699c90a6066f735820ffd314150d7b9420d6ca0c078578371441898014480a14a0d482021541249c6082ce384902d48830724540c1670735890ffd00cc5010304818165183160de580a707b9ac57fcc5503099460c59b7981a1400c1ee6a859f40508805441328414118148c2c50c30041502030a204708183082)
private def tr_149 : List Nat × Nat := ([22,35,44,49,76,82,88], 0x9c18b2037904b2317ad0516dab1426111300c5ec28aec60a244a910548513029011894945eb4185b684589941cb293735923388b967302e371a19ccc5ec30eec30e23ccbd4520ebc7923a8ab54838a9751e19c488835e518a2c18a8948c5ec28eec8963946a4e3041671ce598a1b8c398ab967302e339a238cc1c7202b371211c8a0e20c0e71534059c60f5a91fecd14e49206da9864ad4ad245cc5a4a1dad69a7062c80de564831832839670ee700c35858bd8b1836d58e4308c5ec5a01b6b114e307b163ff46ac6ca0e6ad07fddab83182180d839a8387378061c908d0162830c166a074e4930eda90e524cce2a30edc51a6986ce2f6b123ff9a380d62c0617817a4a20d5cf0d28b5220ebd10c04950244a41c9a6106d669a220c90c2646206523129c5461db805464261a60ef28c5160728d38c4a4e3041671c2481945a91075e48a41c4181ce28910a4405207945a91075e00912938c105a4114e362f61477614702254110b1073945aa36bc25466728b526d792680d32606e3943119cb0245405120285283520808550494c0b38bd8a1ef8c5429819ca2d50b5e98a0a8685405aa106165069ca2d5275e5269ca2d5135e8921100a882650828230291858a1860484ca0e59c1b9c8141cd41c19bb410041502030a204708183082)
private def tr_150 : List Nat × Nat := ([28,35,49,52,70,74,88], 0x12731691ed6056364e5a4e1dad6188b4b392483b69248ce1b331072c18744836728b544d7a249cb398171b8d164a64c49477548b19255662826131611ccc5cb41c5b39c511c25ee390159b8914e45e5202312929ca2d4935e07123392483b688396923272d2706d6b4d2731691ed6056364e5a4e1dad6188b4b392483b692494e1ad51070e28744836728b544d7a248b2532624a3baa458092a906f72907066ee54550128322c4bd66202f159214888a4065148836748509e64c912231189841918c2a493064a49a9c9241db4192466620e583128906ce516a89af4490a446516a841d7a428cd0b3945aa36bcd345929931251dd522c5519324ab0c51cd062d249872524d04c34c1daa20e1c0441ad50c50e0c515434a3caa3b051451a28b3ca4046208a444502516d51070e0220d6a8628706282a1aa0ee3943119cb3d66202f104b23172d0516ceb1448959ca2d5135e8922c94c98928eea9161488ca29106ce90a13cc99226261064630a324ac9260c9493453112982acc504c262c47097b8e40566e25051451a28b11054a7224289794808c4a49c728223396094684a04a1e261064600612030530383d48256a8253945a91ebd11d07a902ad5e284402a2099420a48c2c50c30041502030a204708183082)
private def tr_151 : List Nat × Nat := ([22,35,44,56,76,81,82], 0x139354726ae08e45aa41c54b9c5154760f51475e28b1ca35271820b38e83d441d78088362618a4c18a33c8c5ec30eec79a2986c1ea28ebc28e328ac948302d551a598a0984c588832430991880944c4a0f51455e078093944a0e20c0e71504059460b5201fec114e0e62ca1fee018732b3831241ef531cb4915906ca0c5901bcac941ea28abc0651307a862af0628101300695a9731693876b5a61ac2c5ec58c1b6ac7218462f62d00db588a728398b37f61e0667272ce6dcce688e333941cc593fb71212c8c5eb4185b6ac51106666206523124102a0e20c0e80d03899c60f6a85ff405098462f618576305026f40f32f0717b0c2bb023ccccc40ca4624820541c4181d01a071307a8a2af202a0f51075e3c90ca24441b17b062bb06280c12c0707a8a3af0a3a728398b3ff703ca61d3a8ab5483829751e3340cda6106d669a018480c14c0e0f51455e078099ca0e62cffdc0f29874ea2b39354726aea3c239141c4181ce2a080b28c16a403fd8220c00ce0c4943bd403256a670731692ff6b4c0995024a80a24a0c310338b5220ebd10d38b54916bca4c048948371ca188ce5a0f51475e015150946943a904042a824a6058c1ec50f7c62a0a8685405aa106165061100a882650828230291858a18604c4ce4e59c1b9cc10041502030a204708183082)
private def tr_152 : List Nat × Nat := ([28,35,50,52,73,76,82], 0x26f624c1de8024ca4e30416904238d941ac18b7c18a0c06c1ea106b680603cc81e266f72ce0dcde085303351841b5a628061328a0c0b34c09071060738a1a8c8d415aa20e1c50e1a0ca0834680b28a060b3503a2e624c1dac238cbdc7206b371231c8c527306cb39a8442ca306b163ff63082d5b3935420ebcd0c39899c1ed6107ff4c719e366f624c1de9e68893337b1240ef492528358316f8314180d83d440d6d00c86119458b41b6d6221a82b5441c38a1c44193106ccc40ca4624e49460aac324ac527302cb49a1240ce4d5245af2452d496707ad4727eeb5409899bdcb3837398213c0c1ea106b678a1c0e8e016506b062df2038e313172ce306d671d1731691ed6b4c670d72ce605c6e345399598a0984c5a6f624c1de8024ca4e30416904238d941ac18b7c18a0c06c1ea106b680603cc81e266f72ce0dcde085303351841b5a6280612606a28d828a28d1458e512e3941119cb498628aec1a62b26a8c2b71a686613261462bb062a506b0a2df1a59451b051451a28b024540512506239141c4181ce286a3235056a8838714382b22440509069038241640d4820215412628eb1406506b142df18aa6f731270ff6c3c06090302c58b182e96021982c58b30ee930e1100a8826508282b1b37b9670ee6b0c118148c2c50c30041502030a204708183082)
private def tr_153 : List Nat × Nat := ([22,37,42,50,76,81,88], 0x3945202b50ca2b2520c0b55468ce22e5a0c0b95c696628261316220cc8c404a262517316316da19c362e62cc2db5c688b1b39316626f2b2486118b98b40b6d6224ac4ce5062d26fed698524b17b12316dc91527899454818b5d90a9ca0f62cbfdc9f152667262cc5de4c59132b3945481ebb344f49471524b06454251b029031914311034662232059c88305b241c190d94167307739063b04ce5062ce6fed878533a29819c54315b9314381919ccc4c3149861c718949c6082ce3a7151076e018910906c0a40c6440d12858b98b2836d89683da91073e0701317b12316dc31447899c1ec2937a7924308c5cc5a05b6b11116265059c81dcd648720b39454306bb21d12059ca2a2035d89244cace515201aecd106606707b121dea6180c1206056030c40c526106ce886024c8122520c472283883039c540a40c6420a15040a80e6068291720a089505a5059cc1dcc1c82ce44182d990e14c0ce2a18adc98a1c0c8ce662618a4c30e38c4a0e20c0e71444050906c0a40c6440c938c1059c715205e92862a4964148b905144a82c02890142941c8c404a208c44460261738a8c3b700a8c84c34c1d482021541252c2c9cb5201baad5054342a02d50830b2834e0f6247bd40708805441328414118148c2c50c30041502030a204708183082)
private def tr_154 : List Nat × Nat := ([26,35,44,52,74,81,84], 0x1a920e1a0241ad49030d10319246462025131283daa48f3e0f01b283968383f781e34129a0067282cc4dd60692b23172d270ed6b4cb50d1ac2b165182e958e828a48d01148c14514685146515618a39a0c59461b07b5491e7ca1c68259ca0b3137581a4ac8c5cb49c1b5ad345ee62d22fbc1b84c5cc5a47b5b87056362e5a4e1dad6188b4a45899ca0b313755924c0cc1ed52479f413194358628e6830e518ac1452468a2c82917a0a3055a82c140d41c4181d018671317b12316dc31408898833c06ca0e5a0e0fde07a2f7316917de0dc262f62462db862a2e62d23dadc381113172d2706d7104158d8b9693876b58622d2916267282cc4dd56481033007051491a02291828a28d0a28ca2ac31473418b28c360f6a923cf9438f01b283968383f781e34129a006707b0c2df20680f32f060609603498891225a92061a492794628b039449c625071060738a22029039ca35c72822339683daa48f3e0d04a680d9c0c515e9034650d618a39a0c38e51ae3943119cb02654062a02890142941a4e3041671d392900b56608ca4a65019a8c2951468c90203093038a4c1929269a92061a0c922620591880944c4a2930e4a49a098684c04c1e7282d48dd56aa7252096aa0908805441328414118148c2c50c30041502030a204708183082)
private def tr_155 : List Nat × Nat := ([22,37,41,56,70,82,88], 0x20a28c55e0728d49c6082ce392a2a5481941892877a496448ace516a507f7e488b33b172ce50ece72c86058b968387674061b82bdc8182ad70e040482016707b160de6008894339418926f4924440d9c1841df041c86117b98b4036d6222cd0b905144a82c08950144bd8b282e9282918819481188c4c20c8c615331072c0e3117106b945202b57124a8aca0c4943bd24b3968302e571a0a0cc5cb41c3b3a030dc15ee40c156b870e454a81af28c11494720a45c8282254167b903055a05c362e5a0e1d9dc1a481b28b5070eaf245149862b38224c912267249c80d6d2488613239880b4cc48a732c31473418b122346723029071c10716674e51b172ce50ece72c37057b903055ae1c140d40749c6082ce3a0929035d084919ca2d4a0fefa51166762e59ca1d9ce586e0af72060ab5c38281b28b5070eae80c5921941892877a916024aa41966850522e414512a0b02254051250668059c1861df1034130d3077b903055a05c362e5a0e1d9dc1a481b28b5070eaf24444052070302b01c4c20c8c00c24060a606a41010aa094e516a93af2934ca16707b165de665a516a896b449486267283123dea4386b0b383d8b1ef2b1c2901945aa15ad21422015104ca10506606728b521d7a6182a1a1501945aa0daca0c118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_156 : List Nat × Nat := ([22,38,44,56,73,81,82], 0x20520e380c522628d598a0984c58c41b231012898944c3049261d391cc1b4c21ccce47206d33927b9251d5c34a360f73525cf9a58492af72462ab922a0f73523cf9a388e1b07a883af083a0f73544cf9c48cf2317b16616daf34f731262edc0dc65ec30c57618711e660f51075e3c941ee6a479f38715a360520e3828e7b0c315d811e660f73544cf9e486e2307b9a91e7ce1c568d618a39a0a38861a41ed3159b4c20dacd3409899c9aa2035798283dcd4973e696924ace5149cdadc9328e65aa41c14ba8f41ea20ebc1c41b07b9aa267ce2477917b92838b2f79e7b923155ce1c44a12244ce0c4949bd249218462f62062db588a492b39452736b724c140d41c4181d018873243899c8e405a6724299514c0cda6106d698a034cb41a92664a41856aa8d164264b290178c8b0964562e5183083de44308c5ec5a0db6b1111e660f51075e3c92c8365182c80de56485123117029071c0228d11068c5ca3062c7bcac70643641c883333103291893dc9286ae0492af72441ab92288f0b07a883af1e48241a40e229171441898a2a0f51475e01515094694380c14c0dc510626005120285283520808550482a1a15016a8418594180c1328c18b06f2c0507b9aa4e7ca4d03099460c59b7981a1400c1ee6a859f40508805441328414118148c2c50c30041502030a204708183082)
private def tr_157 : List Nat × Nat := ([28,37,38,50,74,81,88], 0x1cc59462db40ac6bd683983b3ac311e660f6a4a4cf9e482e1af720e1a9dc182d2a5405298284a35e51062628629cc9ca26072901599cb116265059c80dcd64a0312280183d420d6d01405059c9aa2035d502324a95064c522b31413098b1924646202513120b40c60f6b121ff9a180c1206059c98b3037960283d450d6c0d454650ac59460ba4a382c03183dac487fe6060342ce4d5101aeb41296364e5a900dd56aa052063204522f288313145398b28c5b68060962ca305d2c04158d7ad073076758629cc9ca26072901599cb20a454839034ba0930c51cd062c54050946943bd683983b385399618a39a0c58e51b039480acce59052244056a083053a82445850906903bd683983b38539981ca4056672c358562ca305d2b1c6291618a39a0c58a80a128d79441898a1a451339316506f322c89959c9aa41b5d9a29b54625b862416018c1ed6243ff30301a640d0ad072520c2b564280a32a06458994167203735920b86c1ee51c39bb830d4746a0ad50c50e2871c625271820b38e820cc10365072d0707ef044680103cc9920406120305303720a0895059e5106260051202852838a4c3929269f30338c1ed627fe9be8186ce5183166fee06a7183123dea0384722f720e2a9ce284402a2099420a08c0a461628619ee41c153bc10041502030a204708183082)
private def tr_158 : List Nat × Nat := ([28,37,41,50,74,82,84], 0x1351892a023119a8c2950c29ea32f73548067af5416816a9220d3cd0c55258b1251dd492ca28d828a20d6ca2c080994167203738021480ce4a106d690a044ac5ec48c1b5c414d204130b372d4806eb304b48912c8cdcb5205baac50d6a5aa20e1c50e0906c0a40c6440cc5059ca0d6289ff315218450522a41010aa094a0b3901b9829019ca2d50b5e90a0454822262f62460dae2084b23372d4816eab1435a96a862871438e312938c1059c74dcb5205ba835a96a883871439641a45899416720373592941672077312b2328a481b69248b12302903191494e505a8e4fdc2ccece505149bb4cb31476728358a27fcc5425919b96a40b7558a8948ce5183584ffa2486b52d51070e28705844241a40f282ce50ee672d28c1892ef512c09159038bd8b3836b61e941672037304b23372d4816eab1435a96a86287143a031328c1891ef501c590d2c80ca30624bbd48b458928eea28e044ac418125520c5003051441ada0280a2a05055037b16605d2f353945a60ebc01a640d0af73548067ad0409859b96a403759821ad4b5431438a1c718949c6082ce38cf52f62cc5ba5e68ca03351852a28d19206293064a49a018a80c24060a60728c169387fb5a61ac2bd8b182e958e11c8a0e20c0e714c4057b98b4036d622720a2895058051202857b16505d250539460d627fe9a61100a8826508282c0328c1890ef4c0c118148c2c50c30041502030a204708183082)
private def tr_159 : List Nat × Nat := ([26,38,44,52,73,81,82], 0x4948302d508832a41010aa09054066a30836b283154660a292345163148acc504c262c430991880944c48660b130c12498745eb4185b6877998bdcb4a0ff7bcf116948b13259480bc5648522b2520c2b56428aa32c31473418b20a362830c566a071cc35cb41cc1d9ce6891724719838a40d6ce24a585839420d6ca0d18059460f5a01fec613907286a741638c4ca2d38c1ad9c7064f4321b391c81b4e41891133945a726b7124239511c8a0e20c0e715391cc1b4c21ccce47206d33921c82ca2a40c1aec87062a60e50835b2830e0160f52060cf60396a1b17ad0306dab1c140d407828a48d14584522e2883131454a2d38c1ad8190d9c8e40da720c239111c6a0e20c0e71454058bd682836d41683d431578314b50d8b1651dd2b1c180d839420d6d00c5505828a48d1458c523162cc5ba4c58312a128d2879416a403755aa9c1cd6103ff0a6059c1cd6289ff315218462f62d06db58888f3307b9aa267cf2467119c1c61077671a839420d6ca0c08190402c019106666206523127b9220d5cf0c44a12244b5240c349248388303843899ca2d3935b3920c489101481da920e1a0241ad49030d10309245ee48835724501e15e0d48202154129a8c20dac014640a0aa0603090182981b8a20c4c00a24050a50609899ca2d3835b9821340c1ee6a859f3450880544132841538b5270eb710c118148c2c50c30041502030a204708183082)
private def tr_160 : List Nat × Nat := ([14,38,50,56,73,81,84], 0x40a41c7018a44c51ab31413098b18836462025131289860924c39e52063204522e28831314549cb520e0fdc1c9cce514187aec874e0e6b062ff9c38f31b3945a839bdf99e7a0cbd035ee520e1cdde886b52351d1a82c14518abc50e7986c9eb3983b9bcd19c05cd624c1db9c6a0f49075d3c72c8346b0b162ca3ba5638b26b22892c82ca3062cbbcc8b15a660f73545cf9a58ca2b162cc5ba4c58312b149cc1b2e21a0732780983d272033b81e93d672037359211c89c625071060738a735893076e00e32e41ca0a9dc08ad3307b9aa2e7cd2c651531cab0c51cd062c730d8a4e60d96735029071c072913906c8e6206d33927188bdca206b671291cc40da614e44a623029071c1492c836507b16927f6b24a5a59ca305a91fead5062a541ca732e41ca0a9ce58ce02e6b1260edce35162ca3ba5638b20b28c18b2ef322c569983dcd5173e696328ac58b316e93160c4ac43a1846728c18b47fac4418210a0aa0384a34a1e0f49c80cec340ec527306cb39a2442ca293901adc4908e45071060738a2202903a92666a30a5451a0184981b8a20c4c00a24050a50627819bdcd6083ff3c524e3041671c29251248b5220c1c915348104c2ce4a402d59826280818240c0b28c18b06f2c05383dcd62bfe62a9c1ee6b13ff4d341ee6a939f29340c165183166de606a7252096aa094e4a40ad590a1100a882650828300307b9a90e7d00c118148c2c50c30041502030a204708183082)
private def tr_161 : List Nat × Nat := ([26,37,38,56,76,81,82], 0x7b8e50d4e08e55e51062628a4142bdc8386a74068986293028c4bca20c4c514530d1942c0a41c7051c6291598a0984c5a462025131283daa1073e0101208059418b2037980212c8c9cb5205baac50d6a62e62c60db5638310338b5420ebd10c56899c1ac2937a6961308c5ec4985b73050d4165152062d75438b213392ce62ee722c44999c8e625a6624190d9c8e60da720c339949c6082ce3a5152062d742c86964265062ca0de645a0f6a441cf804048201600d6a1b17316306dab1c18819c5a91075e8869396a403755aa4a80ce2d5245af29315a26706b0a4de9a584c2317b12616dcc140499483198ac4c3149861c39952a06946260520e3828e11ca88a45e51062628a9418b283790d0032831662ef303419159c8e40da720c431599881948c48a40b029071c14904a34a1e723989698339989862930c38e312938c1059c724c44c90317b12616dc934060960303cc981b5241c3492533103290331189862930c388312320520f6a4838680906b5240c3440c249148b91880944118888c04c2c2e1ae0f029071c0228d79441898a28c5226285598a0984c58441b130c5260c510c264620251312098684c04c1dc82822541679441898014480a14a0c1313391c80b4e60a706b123dea6384722f720e2a9ce284402a2099420a08c0a461628619ee41c153bc10041502030a204708183082)
private def tr_162 : List Nat × Nat := ([14,37,49,50,74,84,88], 0x20f3941598439583ce405667242801828a20d6d0146515928c4951468a622b31413098b10a25e520231292814818c84148a0815ee52095aa0919c45cb418172b8d4cc41cb062504198186ce3062cc0fee06a507b9672fee0e4767251076e4871d4360f728e5cdd478872b029031914941ee6a4e0efc33dac1eb3981b9bcd0e0646733331072c18719c95c622e5a0c0b95c692832d4a0e0a3d28a7182ce607f60e0646732c31473418724c560d524a1cf9258b33b3941ac517fe996034ab41c5a6106ce69a3292c94614a8a3493098a4c192926a6620e5802622130d3073946b8e5106a73962382bdca412b57120a08903818a580c911338a483b6a2490710607406390690e260f3901599c941ee41c19bc110a0060a28835b4053905144a82c0915028a80a24a0e51835820ffc3e2267183d6727f717c299d9ca0d6285ff4c50d6466f62ca3de56380c5206059bd8b283796020ccace29206da9862304ce306249bd3094e2920eda20e2c48c58928eea8960bc6c1e7206b37860404c1e7202b38022902bca40462524239141c4181ce29092ad4a0e1a3d288a80ae414112a0b04a34250250f3935420ebc02624130b30728b5420ebc022a41113107251852a005190184981a4e3041671c27a51248b5220c1c91524819ca306b13ff4934e306247bd4073dca40ab578a1100a882650828230291858a1860482c9ee5a01bac8101415ee52015aa810041502030a204708183082)
private def tr_163 : List Nat × Nat := ([22,35,38,56,76,81,88], 0x40a41c7018a34c41b141860b34c38c522b31413098b110664620251312814838e01106ce2a18adc18a2cc488a45e51062628a8b0a315d84ca267150c56e4c548e6206d30a6231618a2bb0c5a07333941cc59ffb81e14dcce5162cc2ff6628a7224289814838e0a494c3ad520e2a5d479ee41c553b850e4246712220d18b0c4a943916267282c80de564a728b16617fa116264e59c80dcd648a723029071c14909c45ee41c553b850e4246712220d9c54315b831409899832ccece0c28ef89963946a4e3041671d17b12616dc01264091290717b0c20edd10c07993031c82ca2a40c1aec8744c3149810c348313029071c10718a45662826131691880944c49e60317b0c20edcf34728d49c6082ce38490317b1220edc91408858839c54315b8026267283160de66088313383083be08384c22260160b91880944118888c04c2e0520e380451af28831314518a44c50ab31413098b088362618a4c18a2184c8c404a2624130d0980983c4c3149810c348313029071c1071ca35271820b38e1240c1ed48839f24518a4566282613162184c8c404a2625030104048201600dc72822339679441898014480a14a0d040aa41010aa09298167183143df18a82a1a15016a84185941a7283166de60684402a2099420a0a06bdc8386a740608c0a461628619ee41c153bc10041502030a204708183082)
private def tr_164 : List Nat × Nat := ([14,41,50,52,76,81,82], 0x41c4181c21c4ce4f59c9b99c905644880b37b1240ef440c8611520808550498a0338c1ac50bfe62a04c4ce4f59c1b9cc109e060f28835b3c50e016518398b1ffb01c158d9bd67287735862c86ce4f59cbb9c8b0e656716a923d7a638aa4a550d828a28d14592512e49ca0aad258672a3285714608a4a380c1206057316505d2c0537b12526f40265672390169cc108e45071060738a424ab5283868f4a22202bca40c6440c82915a0c515ca82c45899398b20379592518ac948302d551a3388b98b302e971a220c90c2646202513129bd892077a10c0a820541c4181d019871327b98b383fb61e9c5ed6243ff0860541c4181d0186713130c5260c51cc36727ace6dcce68117a07997838b0c515d8c1408950442c5cd62460fbe20a718358617fc1d825071060738a6202ce0f6b0a1ff981a4f7316707f6c3c099504c4ce4f59c1b9cc109e060f28835b3c502064100b28c1cb403fd8020c40c5a6106ce886034c81a55a0c062a03090182981b54920e9e02a1b38b5490ebca0c48859c5aa4935e8925b48c5cd5a0e0fbdab8ad03383dac287fe6960402ca3072d00ff6008b13a58818b0a315d912c55259bd892877a4963946cdeb3943b99cb0265672390169cc111616727ace4dcd6484722718941c4181ce28880a120d9bd892077a20603048181580d0c22a41010aa09154060a28a34516014480a14a0d271820b38e124889205a91060e48a9460e62d1feb1108805441328414118148c2c50c30041502030a204708183082)
private def tr_165 : List Nat × Nat := ([22,37,44,50,73,82,88], 0xe414512844152144c0a40c6452517b98316da2c6262f73163db5638ce1ae5a0c0b95c68a832b31413098b3905044a82d39418626f422065cb418172a0d3cc462f73166db5e686e32f72062ab5c38a81af28c5161471c625271820b38e2a40ca0c4943bd24b3905144a82c09150144941c1cd41c19bc1144c3049261cc6810304818162c598174b0141cd39439b8a39583545256ca2d1695945a941c3efc5b0e4867283123dea439101af72062ab5039631317b98b1edab1c670d99883960c39c6224705839aa20337712839a8383378226a907052ea3c6681934c20dacd3517b98b36dae340799018480c14c0e7283dac4ffcd653941ed513fe792049e824265059c80dce4084b2317b96816dab1512912444922167120c16cc4908e45071060738a22028483481e72830c4de81c0cce506247bd40722435ee40c556a0719c366620e5830e0906c8c40ca440c718949c6082ce39262264819c9260db493517b98b36dae3407990182c58b302e93020b00ce506243bd3031661672830a4dea659122b28b528387df9222c5ac1aa292b669641c4181ce2905225405720a0895058b10a15150940943ca0b3901b9895918b96941c1f7ad33e4067283da90ffd27c67253240ce49306da49a11c8a0e20c0e71517b98b36dae3407990182c58b302e93026202858067283121de9818130b306280183da91073e80a2250912267283124de92490c22a41010aa0905405aa106165068bdcc5a36d6228bdcc5976d8961100a882650828230291858a18603c2c5ee5a01b6bc10041502030a204708183082)
private def tr_166 : List Nat × Nat := ([22,37,50,56,73,74,84], 0x720a2894220a90a25e5206322929bdcd59c3fb847059c60e6289feb890e6767062883df26386d5ad52462a79a38ec5328b16736d6c3ca3996a907052ea3c66819b4c20dacd3435858b16305d2b1c09859c60e62c1fecc1112260f6a924cf92490c2317316806dac4465259a8c295146a493064a49a018480c162c5981749814a27302cb06733130c12498724c065149c165a412cc504c20cc56261824930e7b9a72933702e22f734e50e6ee0c36956a923153cd1c448983daa4933e4923292cd4614a8a34030930319cac0a41c7051c8291720a089505a4c31437509315941ec4977a496048a941c81c9260c94935351892a0151909889838181580c4722718941c4181ce28312244050906903cda6206d60ad32f6a8a4ad9a59262307a4a4ae9248640b029071c10719256493064a49a2cc2ce3073165ff6658a60b162cc5ba4c590522e414112a0b062542a2a128d0940943ce3073143ff42386c18620ef820e0cc6cda6106d69867b9aa39337712034cb54838297682328e9cc365162ce6dace684c3b38c1cc50bfd60a2444c60c5989bcc49256462e5a50707deb4c239141c4181ce288942931183daa4933e4924308b10162e62d00db5888ce4b38c1cc59bfd71a3292cd4614a8a346481924c1929268103203090182c58b302e93020b1485806507b121de981810120805803520808550483152150d0a80b5420c2ca0d28a4e3b2ce384402a2099420a945270d9710c118148c2c50c30041502030a204708183082)
private def tr_167 : List Nat × Nat := ([28,38,44,50,73,81,82], 0x9290615aa15464a83253098b1662dd262ca895945aa40b5d8aa2444ca24182d98922c84ca0b3941b9c8b3907286a7416839450d6ca2c35056a883871438321b3941670ee720c45850906c0a40c6440c23951148b8a20c4c51507b9aa2e7c254560f73525cf92582d2b3839ac487fe6860302c58b302e960283dcd5173e12a2b07b9a92e7c92c16959c1cd6243ff343018162c58c174b01056367282ce1dcd618b20b282ce506e722c2395794628b0a28e312938c1059c745ee5a507fbc22d2912860f6a483cf9248cf3a67918bd6830b6d79a220cccc40ca4625073528387bf0d04317ad0616da83477998bdcb4a0ff7bcf11694894307b5241e7c92417912079c1ca3077681a245cc1ca292b67128948922265120c16cc490dc646a32c3147341871cc56293983659cd15a74ad0b07b9aa2e7cd2c95157b925155c92d07b9a91e7ce1c280d794628b0628e513282ce506e672c58858b16505d312c35056a883871438322a190d9ca0b3877390659068d6162c58c174ac741ee6a8b9f0951583dcd4973e4960b4ace0e6b121ff9a180c0ac06a41010aa093dc9106ae7864a8081264091290603093030946943916267282ce4dcd648472283883039c545ec5a01b6816210b00ce0e6b121ff98180d0b28b50306bad04190d9ca0b387739061ac2c5eb40c1b6ac70503501e26182490261a130130771441898014480a14a0e6f0339416706e7305383dcd627fe9be83dcd5273e5261400c1ee6a859f40508805441328414118148c2c50c30041502030a204708183082)
private def tr_168 : List Nat × Nat := ([14,35,44,49,82,84,88], 0x18b28c1748a6019ca2f6b15ff315022f67283d6807faf04a58d9c9441db8a1d3941eb523fd5aa2cd0ce507b165ff6659322b393dac48ffe9260c86864065150836b4830141548202155022a08bdcd414597a0b3da928eae4962384c1c7202b37121106bca31458314469529c890a2605202312923946b8e5044672d072907066e19ca5cb398171b8d14e658628e683161a8ea8c367251076e287064365130836b483494614a8a34430989881948c4a0e520e0cdc3394b967302e371a29ccb0c51cd062c351d9c9441db8a1c190d945440dad20c6505928c29514688613331072c18904c34c1e727b083df04308ce507a904ff5048ef23071c80acce48ce22e59cc0b8dc68a732c31473418b4cc41cb0625030d9c18b3037981a5300ce517b58aff98a9ee6a4e1cbde78117a07859ca0f5a01febc14e507b163ff60394b1b392883b71438321a1901945440dad20c05055039ca0f5a91fead54e507b168ff5888334338a481b6a61a7149836d0a499928c295146a061303059c18b3037981a9416a40b7580a9c5aa4875e5265300ce507b16aff58a9130b3941eb523fd9a21ad4ce507b163ff5638301b1839670ee700c458922c2ca0b4101baac94e4a20edc50e0c86864065150836b4830141548202155020a08903ca26106d60720b392883b72438ca1ac314734187494614a8a340315018480c14c0d071060740619c488835e518a2c18a3946b8e50c4672c02890142941a4e3041671c29819ca2d50b5e98a124889205a91060e48a9ca2d5135e6921100a882650828230291858a1860444c60e59c1b9c410041502030a204708183082)
private def tr_169 : List Nat × Nat := ([28,35,38,56,76,81,82], 0x1ee4145538141579441898a18e512f720e2a9ce2a2618a4c0a312f28831314514c34650b029071c14718a45662826131691880944c4a2c5a0c2db42310c60d6107be30911066516a904d75048b1231835851ef912c16959c5aa1075e6860442ca2d40c1aec41018265062ca0de5808d0032831662ef303466818b54615b8d343519618a39a0c38322a190d9c8e40da720c431599881948c48a40af28831314314e448513029071c1491ca35271820b38e9c8e40da614e460520e382922c8284a35e5106262869144ca0c5941bcc8b4a0c598bbc8331589862930c38a313029071c1470a4544522f288313145460d6147be04895814838e0a482d2a128d287040cc01c60d6107be449098462f624c2db98282c0317b1260edcc0d38b5420ebcd0c0885945aa4035d8823340ce2d4985af34d2081548202154124a80ce2d5245af29301264091290607993036a88387143a662065206623130c52618710624640a41f33103290331189862930c3883123205814838e0838251af28831314348a264b290178c8b1ca467272ce4dcce484b22b16271170b91880944118888c04c2daa20e1c0441ad50c50e0c50543541e0520e380451af28831314518a44c50ab31413098b088362618a4c18a2184c8c404a2624130d0980983b8e5044672cf288313002890142941ca2d5205aec8508805441328414140d7b9070d4e80c118148c2c50c3026267272ce0dce609ee41c153bc10041502030a204708183082)
private def tr_170 : List Nat × Nat := ([26,37,41,50,70,84,88], 0x814818c819488c8166620e5820e2986acc504c262cf28c1149474a2d4883af066899c1ac49b7a69a524cce516a93af29302495271820b48229c6c5cb398bb39cb49cb5201bac813d8b28ee928e0ad4856362e5a0e1d9d6186e3237057b903055ae1c83153206c507306c741a945420daca0c39059c9441db921c239989841918c287032650d1982ccc41cb061c83883039c511014241b029031910320a454820215412618a39a0418aa0c3628398363a0d20a35ee40c156a0708e65071060738a0b86c5cb41c3b3b834cc41cb028c367251076e287388364e5a080dd5c484b23172d0716ceb153945a61ebc15a658628e68316244690a366620e5820e7186c5cb3983b3b8d08e64e2c6e0af72060ab5c38281a80f331072c0a30d9c9441db8a1c520d7b1651dd251c158d58789841918c2a728b4c3d782446ccc41cb041c56997b1662dd262c17990986983c1a9286ba696224a9504605206322926a48186924a6620e581461b392883b71438241a40e190d0c80ca2a106d69060282a8182254a0e4a3125451a814818c83148bd8b316e93160bcc9881626106463062184989b5241c3404835a92061a2061248a45b905144a82d331072c0131189841918c18a61a5309598a0984c58241b02903191033ca3045251c22911140945bca3045204a34250250f1308323003090182981ce516a89af4494e0d6247bd4070880544132841507b5270e76f0c118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_171 : List Nat × Nat := ([14,35,44,50,81,84,88], 0x3dcd40c5978470d2384c1c7206b371222068ce44831232059c48305b241c188d8c1cb387738861ac2b165182e958e839aa49c3df8b5255a82c5cb520e0fdd6aa30731692ff6b4cc51d8c1cc49c3fdb0f0a254492af28c516145460e59c3b9ac344624710b389060b66238e41b071c81acce48ce52671172ce605c6e345399598a0984c5a4a30a5451a2184c4c404a2625389060b64144688835e518a2c18a2144c0a40c64524f28c5160728938c4a0e20c0e714f73503165e11c348e13071c81acdc48672241899c48305b241c188d8c1cb387738868b96a41c1fb895a9839aa49c3dfa93460e62d25fed698ce5318396736e6e3453999c58b31779316144a89255e518a2c28a8b96a41c1fb895a99c60c5a4dfdad3292660e6a9270f7ea4c67298c1cb39b7371a19ccce2c5987bc9870a23462d8628e680e62a730d8c1cb39b7339a538cc5cb520e0fddca82b52a0ec51d8c1cc49c3fdb0f4e24182d90441af73503165e31537099c60e62cbfdcdd19c363072ce6dcdc68673338b1661ef261c18950c46c43866567062481dea6190c22f62d051edac44158d5870a0a8503501ca1e4a30a5451a040c80c24c0de518a2c0e512718941c4181ce28880a40e0605603928c2950028c80c267162cc0de4c094c02a06728d71ca088ce5a7120c16c8288d1106bca31458314728d71ca188ce580512028528349c6082ce3853033941ed50bfe98a1452892444902d4883072454e507b58aff98aa5152096aa094a2a40ad588a1100a882650828230291858a1860404c60e59c1b9c010041502030a204708183082)
private def tr_172 : List Nat × Nat := ([28,37,38,50,73,82,88], 0x81ca4056608e544522f2883131453dcd52502efc2244ce4d5249af2492d4962e5a50707deb4c67257b96839b6771a03ccacc504c260493158a4e60d9693454a19c18928f7a49644068d0662e5a060db5038b10b162ca3ba6258332b3941890ef530c06058b16305d2c0433998b1661dd261ca58d941eb51c3fbad541ee520f9bc110d475aa18a1c50e38c4a4e3041671d38b9ac28ffd0312b149cc1b2e218a9333831251ef492c680d941673077381a29ccacc504c262d130c124987066e4332b3941890ef530c1695941ed6243ff343018162c598174b014d8520ef80241b282ce40ee640c95919ca0c4937a4924308c5cc5a01b6b114e24182d90512317316816db114620d9c92625b462446219ca0c4937a6125a48916265059c80dcd649aa20e1c0441ad50c50e0c5194364a30836b28d0242640d8628e6830e398ac527306cb39a2c42ce2e6b0a3ff62582d2b283dac487fe68603048181580c337219959c9260db530d39458b49bfb5a6024c80c24c0e072901599cb20a454820215412928c20dac024265059c80dce4092b2339458b49bfb5a6028c812640613162cc0ba4c094c03283dac527fe62a9c9aa4935e4920292a81a41ce2e6b163ff40cdcce506243bd4c305ab6507b5890ffcd0c06058b16305d2c04158d5876a8838701106b5431438314150d50789860924098684c04c1c2e1af720e1a9dc18a80a128d2876a8838701106b5431438314150d83d420d6ca0c0809803720a0895059e5106260051202852837cc0ce507b589ffa6f84722f720e2a9ce284402a2099420a08c0a461628619ee41c153bc10041502030a204708183082)
private def tr_173 : List Nat × Nat := ([28,38,42,52,73,81,82], 0x9c8e605a610e66723901699c90a606707358a17fd314062952080855408c82328b50606ba8345699834a41d78d2c62913146acc504c262c180d839420d6d00c35056a883871438c41b231012898944c3049261c16819bdcd6243ff343018240c0b162cc0ba580a516a060d740c86ce47306d390621ccccc40ca462482050a06a0e20c0e80c43899c8e405a672429819a8c20dad31416819bdcd6243ff343018162c58c174b010d4662c59877498729636505a900dd56a9482021541283dcd50b3e00f5207898bd891836b7827b9220d5c49e264913282d4816eb21445899416a413755920a08ccc40ca440c35a98b1661dd2b1c73113986ce47306d339a1c82ca2d40c1aec874e517ace0fee4f94f03383dcd62bfe7aa0b40cdee6b121ff9a180c5206056039ca293835b92649c6082ce3a2f59c60dac31c6c58b30ee930e52c6ca0b5205baad511626505a080dd5648282333103291031cc46723983699cd0e416516a060d764382d02d52441a79a19f2133945eb383fb93e13c0bdc9106ae78a02928122520c281a8388303a0310e26723901699c90a6066a30836b4c50146540daa20e1c50e9ca2f59c1fd8293d7b9220d5cf14048949c6082d208871b391c80b4ce485303351841b5a628cf02f624c3ba9e6a0933282d4836eb0352520c2b564288833282d4826ea82405199416a403755021ad48d6462c598774ac710c3666206523126a8628714388312320520f6a8838701106b5431438314150d5076a8838701106b5431438314150d839420d6ca0c0805803018480c14c0dc5106260051202852839c1ee6b13ff41308805441328414118148c2c50c30041502030a204708183082)
private def tr_174 : List Nat × Nat := ([28,37,49,50,74,76,82], 0x41e7282b30872b079c80acce4a2930e4a0261b1498325183152662c49477524b20a35ee6a060cf503a6e1b383dcb51ff79ba4ad4ce4d5249af293122567183124dea249692338c169387fb5a60bc6ce0f59c3b9bc3058448b0aa41c81a5c818b22327316506db22d383d6726e6b24351d6a8628714384722718941c4181ce29880b27316806dac4509018038a4c39280986c5260c9460c54998b1251dd492c48959ca2d4935e8925a48ce305a4e1fed6986b0ac59460ba5639451b051441ad9458b22322859398b2836d9160404c1e7202b38029c1eb393735926a8628714384722718941c4181ce29880b27316806dac4419019ca2d4875e9060342b41a4e3041671d37ace606e609e644733230c52618504c3666206523065902ce305a4e1fed6188b4b3945a926bc92459119398b2836d9169c1eb3937359211c8a0e20c0e714c4059398b4036d6221448ca2918ace88a8480ce0f59c1b9c014c624530339354916bd31405250244a4194c4566282613169c1673077308b0b331032910338c464e62cc2db5c688b13383d6726e6b24760911c8a0e20c0e714c4059398b4036d6229c60c59cdfdb0f0ce664618a4c30e848082066707ace0dce00a631229819a8c20dad314938c1059c719206293064a49a028c80c24060a606f72904ad5c48a8224289794808c4a49c8282254166a083053a05a06728b521d79a18120b27316806db20414110906c0a40c6440c16210a06a0e20c0e80c729121c4c1e7202b33929c1eb3977339604cace0f59c1b9cc10a0060a28835b40501454051202852839ca306b13ff4a14e516a47af4c73dca40ab578a1100a8826508282c0338c1890ef4c0c118148c2c50c301415ee52015aa810041502030a204708183082)
private def tr_175 : List Nat × Nat := ([28,35,44,50,74,81,84], 0x8bdcb41c1f78a8819c60f6a85ff4551228491131831240ef5125272d48383f75021ad4b165182e958e4302ce4f62d06ff5888327a178183daa4873e7861300cded6185be30515a64ad0b07b5492e7cd2c479d23ccc1ed52499f3c94a30724e1fee418524b07b549167c9148388303a030d475aa20e1c50e3b089c8348713071c81acce48ce52671172ce605c6e346525324a99246293064a49a2982c0a40c6450c651529cc98a456628261316220cc8c404a2625272d48383f706b52351d6a883871438441af28c5160c510a2605206322926942c1ed524b9f34b19454c92ac31473418b38c362e62460dadc398b28c174ac73d8b4145b6844152144c0a40c64524f6a8a2af0328ab0c51cd062ca30d6a883871438441af28c5160c544a26518398b2ff712c19150b4a943918863062481de9848512338c1ed60bfe88a03048181580d8b28c1748a58d9396a41c1fbad50d475aa40c14ea8705035071060740661c4898067183dac17fcc1408898830b40b5492069e6864ac4ca3072d27fed69a51839270ff720c29251248c1ed52459f24519ca6518398b37f6e3465258a4c1929268103265010182981bca314581ca24e31283883039c51101481ce51ae3941119cb48c404a214c44a602c31473418b40a40c64524820541c4181d019461ad51070e2870ce24441af28c5160c51ca35c728623396014480a14a0e6a30a5451a91880944118888c04c2daa20e1c0441ad50c50e0c50543541d271820b38e83daa48b3e00a4b392900b55409330204894839c60f6b13ff4d34a3073167fed87a7252096aa094e4a40ad590a1100a882650828230291858a1860404ca0e59c1b9c010041502030a204708183082)
private def tr_176 : List Nat × Nat := ([28,37,49,56,70,74,82], 0x4e507b164fec0b08ce506243bd30322015071060740612c8c5cb41c5b3ac518e266f59cc0dcce6a6620652206149e8a4465148836748509e64c912231189841918c2a493064a49a9ca0f62d3fd867a59ca0f62cdfdbcd0a4f651488367485116948913392481b69248b2232624a1baa459640b37ace406e6b25172d070eceb0c670572d0605cae3464952a0cacc504c262cf29011894908e45071060738a8202860667283121dea0180c0b07b16506f2c04e414112a0b4e2a206d607122320583c83057241d178d944c3159d11c9309945220d9c914f9099ca0f62c1fdc9f45ee5a907fde2f86b52c59860ba563a72830c5de8448aca2941c3a7c9119285062ae5a0c0b950682e33172d070ecee0d079060ae47106c1ee6b163ff5c382f1af729070e6ef0d3941862ef422456514a0e1d3e488c942831572d0605ca83417197070b56ac3a265671520e1d5e6894b1b07b98b517fd5aa8202860667283121dea0180c5206056039ca2d51b5e12a333945aa4ebca4c09299031a8ea4e3041671d172d070ece11c148b0b392481b68819692337ace406e6b253941ec5a7fb5a633d2ce507b166fede68472283883039c54101430333941890ef500c06059ca0f62c1fdb010a4f4522328a441b3a42952033945aa4ebd25405250244a41b905144a82c05150144941c9261c9493416990986983ccc40ca414c44a60ab31413098b3ca40462524e2058b968387677066ac2c1ee6b165ff5ab8a80ae414112a0b05a54250250f1308323003090182981b5431438a1d318914c0ce2a106d698a8c00ce5183589ffa30a0f73548cf608a0f73544cf5c4a7283123dea639ee52055abc5088054413284153945a90ebcd0c118148c2c50c345cb41c1b3c4101415ee52015aa810041502030a204708183082)
private def tr_177 : List Nat × Nat := ([22,37,44,50,74,81,88], 0x49a83981ab8569983545256cd2ca399328ac948302d551a6a907052ea3cb31413098b1106646202513126340ce4c5981bcb0140a40c6420a15040a8388303a0310e265059c80dcce484b22e5a0c2b956288e33331072c189388360e6a880cddc49ee40c156b8731a05ee62ca0db5809cb4185728471999883960c49c41b0734e40e6ee24458994167203735921b82bdc818aad70e11c89c625071060738a2a02c0a40c6450d0734e50e6e0da54672a328562ca305d251cd58d6a9241d3cd1c65259bd8a30f7c51a0b14ca3062ce1fed8184c3af61862bb182a50735670feed5c39059c88305b321c649199883960c486e0af72062ab5c38e31283883039c511014241a40f0290319082854102a0e20c0e80c33897b0c315d8314060960303ccbc1c1066081b283968383f7822340080c24c0dee62ca0db40bc0ce307b521ff9e182c0338c1890ef4c0c09859834148b905044a82d38b52316bc492264a41856ac851e626728c18b3ff733c261d7b98b28b6d60a22c4ca0b3901b9ac91a0064a41816a9814e5183169fee4994b4a95196a9241d3ca4c568d839a7287376962444ce2920eda8923248910648613331072c1890dc15ee40c556b8715034672af28c51614708e44e31283883039c511014241b029031910320a45c828a25416014480a14a0d271820b38e814818c84148b905144a82c02890142bdcc5941b69413c8142f0338c1ed487fe78604c2ce4c5981bccc1358060e6a880cdda0a0f6a924cf9e48500307b549167d01465259290605aaa34671172d0605cae346491220cc8c404a262493010244a41a904042a824a5859396a403755aa8a4c39292682a1a15016a84185941a7183dac4ffcd65030d9ca3062cdfdc0d4e306247bd40708805441328414118148c2c50c30041502030a204708183082)
private def tr_178 : List Nat × Nat := ([26,37,44,50,74,81,84], 0xd49070d0120d6a481868818c92323101289893905144a11054851302903191494a0b3941b98291511ca88a05ee62ca2db4a28ec13283587203fb61e22c4ca0b3901b9ac9354941c38f856a19c1ed6149ff34b19476518316737f6734261d8bd8918b6e60a2444ce307b584ffa2490522e414512a0b026540512f7316506da50417910bc0c1ed52439f3c33d25106ae2492b228992ca405e322c95918b1693836b5a6130ec5ec48c5b7305122265169c80d6e24a516a4e0d6e49a707b58a2ffc454567183dac2ffd12c9995835250d7492c86956a9283831f6a2328eca3062ce6fece684c3b17b12316dcc1408898834148b905044a82d162d2706d6116964b314978ac91620651831662ff712c99159460d624ffdc93098766f62862df1828f31b383967287f799e7a4a20d5c92c37057b903155ae1c540d19cabca3145851c8291720a2895058132a0315014494191e16707b58a27fcf2538c1ed62bfe8aa0b14a96142a1aa0e08198036a923153c05435aa48834f28301a25a0c4722718941c4181ce28894293112244b5241c34924161122028483481e2f62462db83b04ca3062ce6fed878b11338c1ed617fe89619ccb0c51cd061c9995498ac1ed524b9f24b09a560f6a922cf9a288912d49c80a6d248cd0338c1ed61bfe69a040c820265059ca0dce0082a2b07b5490e7ca0c291511cabca31458514239138c4a0e20c0e714079903c2bdcc5941b6bc115015c828225416094684a04a1cca4a65019a8c29514680612607149832524d35240c3419244c40b231012898945261c94934130d0980983a4e3041671d39396a46eab5534819c60f6b13ff4d34e4a412d54129c94815ab21422015104ca10505806306b121de9818230291858a18604c2ce4e5a01bacc10041502030a204708183082)
private def tr_179 : List Nat × Nat := ([26,38,42,52,73,81,84], 0x828a48d0328a98a4566282613169a8c2951468861323101289894965202f11322b28b52706b724c95918bd693836b5a67b4a40d7409a55c51062628a92ca405e226456516a4e1d6e498720b28b4e306b721c638d8a4e60d9673495918bd693876b5a62c429438126520c4d02d52462a79a28ca1ac314734187458b316e98962a92a8c560a292345164948b5240c3492528b5270eb616494b20b259480bc64592b2317ad270ed6b4c588571441898a19a512d52462a79a29ed29075d34b194358628e6830e8b1662dd312c5525518ac1452468a2c92916a483869248241a40f07b5441e7c1a0367282d06dd6069e83317b96941fef7a2245cc1ee6a899f38919ea62f62d26dade68093317ad2706d690445a592ca405e2b25289060b66249322b28bdac48ffb9263286b0c51cd061ca315828a48d1458894292916a483869248521a220d18b92ca405e225645a939014da4908e45071060738a414895016505a0a0dd5059322b28b52706b724c26816a9220d3cd14f618a1ba8a19262a64817b1260dd4934a7997b9aa4873e7aa0302c58b182e96025a92c5ec5a47b5ad32d4142b1ab0ef49471524b4a2d3901ad818918bd693876b88611c8a0e20c0e71445a56a4838692488b0a44050906bda5206ba206134a89a05aa48c54f3454965202f15922a92954360a29234516148a88a44a312e2883131453d250c5492c328528f149e89e45ee4883573c535241c3404835a92061a2061248a45b5241c3404835a92061a2065a48c5eb49c1b5ad34e505989baac9412060f73521cfa099062339416836ea83408190402c01b5241c3404835a92061a2061248bdc9106ae48a03c4bc1cd4614a8a3403090182981b8a20c4c00a24050a50739416a46eab55392904b5504a7252056ac8508805441328414118148c2c50c30041502030a204708183082)
private def tr_180 : List Nat × Nat := ([28,38,50,52,73,74,81], 0x2716a902d742c54962262c594774c4b29636705a902dd56a8b31337ace506e732c45899bd672037359211ca88e45071060738a2202ce2d4101aea0906245e52063220671441898a29a50b069483af1a58c522b31413098b060360f72835b40328a346a0ad51070e28718836662025131289860924c382d0327b9ac487fe6860302c58b302e96029bd67283730472a83883039c511016716a904d75048532b38b54816bb3141891794818c8818b112229171441898a28b15312858b16505d312d38b54816ba162a4b113162ca3ba62594b1b382d4816eab5459899bd672837399622c4cdeb3901b9ac908e54472283883039c511016716a080d75049451ad51070e28706244241af29031910308a45c51062628a834a315784ca26705a0a0dd6658c82b382d4836ea835382d4816eb31445899bd67203735921ad4b5431438a1c239138c4a0e20c0e71527b1240ef4224465172d283fdf24448b99c58b313798923b08cdeb3901b99c920c46705a904dd50484b4a25919c16a40b7558a2cc4c1a518abc28a3250ce0b520dbaa0d0d6a5aa18a1c50e9c16a40b7506b52d51070e2870e6246b12220d18b9c9ec59c3fdb0f4e0b4141baccb0e616716a060d76638282a140d407834a315784ca26705a0a0dd6658c82b382d4836ea835382d4816eb31445899bd672037359211c89c625071060738a2202ce2d4101aea090d6a5aa20e1c50e0c488483481d303307b9a92e7d04c35858b1651dd2b1c5519324ac58b316e93160c06c1ee506b68060c4a85a54aa0a128d28783dca0d6c154160f71435b1430201600c49232731220edc914168193dcd6243ff343018240c0ac0609099452705972046481924c1929268060a606e288313002890142941c1ee516b651683dca256ce2528a4e3b2ce384f0307b942ad9e284402a2099420a945270d9710c118148c2c50c30041502030a204708183082)
private def tr_181 : List Nat × Nat := ([14,35,50,56,76,81,84], 0x8a0c3059a062062d30836744311a660f6a924cf9a496a4b39460b523fd5aa0c1085035071060740619c4c4c31498315030583dc93873b806340e9cc35cb3981719cd11c66507b98927f6e2486119ca2c5a0dfeb1111064861323101289894a0c20c1bc886119ca3062d1feb11060860f49035d40320815c8288353a0348a14321b27b9670ee720c358562ca305d2b1d272d48383f718a3b27b989387fb61e9ca3062d5feb15056a6716a841d7941a4f72ce1dcd618b20a5885720a20d4e50d161462bb2258ce5327b96736e6e34339989862930c38e31283883039c53dcd524e1efc3394c9ee59cdb9b8d0ce658628e6830e2a8ea8c55ea28835b28b4a2a40c1ae8190d93dcb3877390652c28543541e306b1491ffc1d8a4ea1af73549387bf51e3394c9ee59cdb9b8d14e662c31457618b49ee624e1fed878312b38b5420ebd10cb50593dcb387735862c82943ad496728c16a47fab5418210a06a03c1e9206ba806720a20d4e11014850a40f38bdac107fe0117a088588303048181580c882b029071c1491ca35c7282233969c60f6b0bff008bd044aca2a40c1aec410643647310369c8311a560f6a924cf9a49c622f71c81acdc496a4b39460b523fd5aa0c10c1e9206ba806410285035c8288353a0349ee59cdb9b8d194346732c31473418711054a723029071c1491ca35c72862339604ca80c54050a50738bdac107fe0117a0885945481835d8820304818165062c60de5808321b239881b4e4188b1b27ace626e6b24650d19cc8cc462618a4c30e22068ce448312320520f9ca3062d1fe868219ca2c5a0dfea0d11886507b98927f6c24271170b04c2ce4a402d59823280cd4614a8a34680103cc80c24060a606938c1059c74a0f73169fed698524a24911240b5220c1c91539460c59bfd81a9144ca0f73165fee45a7252096aa094e4a40ad590a1100a882650828230291858a18603c4c9ee59c1b9bc10041502030a204708183082)
private def tr_182 : List Nat × Nat := ([22,37,50,56,74,76,81], 0x41ed52499f065253248c5260c94934a3059a90605aaa34441999880944c49c828a250882a4289794818c8a4a4e62d06db42310c60f6249bd3090a2465148c5674454d2267183d8b4ff734ca5a583daa4933e5263248910666f59cc4dccc4a7252062d766284b2327316616dab14f40d7b9a8387377a21b8c8dc16728398a1ffae1c76296a907052ea3d3941ca40ffd0d04336a90736ae834c51d9ca0e6287feb1519c364e62cc2db5c688b1337ace626e6b24931183d25257492534959c60f62d3fdcd3296952a32d52462a7949a7183d8b4ff6296960f6a924cf9498534a249148b2b46bda5106b669603c4ce307b160fede0a728398a1ffa1d8a5ee6a8e4cdd4782e22170d7b9a7287377061b4aca306b123ff9a380d62c0732899bd67317739969c94818b5d98a2a068ce54662b029071c14720a45c8282254169ca0e6287fe876297b9aa3933751e0b8885c35ee69ca1cddc18672b029071c14720a45c828a25416034a80a24a0c0d32d06198d9bd67307739863b04ce2f62ce6fed87a7183d8b37f7034379919ccc8c3149861c239138c4a0e20c0e71444050906903cd65202f106b233831651ef2b1c19950cc6cdeb3983b9cc340a41c7041c379919ccc8c3149861c718941c4181ce2905225405720a0895058251a12812879a90615aa410667183d8b37f7034379991862930c39331338c1ec5a7fb9a652d2a54660f6a924cf9498492328a462b39228e31283883039c541016728396807fb045183d890ef500c06059ca0e62c1feb0106406513083674830222620e728398a1ffa0a6366a41856acc5254660f6a922cf94982e1af734e20e6ee0c448983d240d74924820541c4181d0186f12338991862930629e83337b968383f77a2798699e067183d8b37f6f3416298c1ec4877a606040c82024100b006938c1059c719206293064a49a018480c14c0d482021541252c2cdcb5201baad5054342a02d50830b283460f6247bd3c708805441328414118148c2c50c30041502030a204708183082)
private def tr_183 : List Nat × Nat := ([28,35,38,44,81,82,88], 0x41e9286ae0492b07a441ab922a7130c16c8430d9c48305b241c188d944e60da710c5399598a0984c5a2e5a90707ee19ca65172ce6dcdc68a732c31473418b0d6a46a3aa30d9c5aa40f5d50e0c46ca2e59c3b9c430d6158b28c174ac745cb520e0fdc1b948d475aa18a1c50e70c4b925182ab70e4ad4c1ee62d25fbd69a726a924d79498492a249193dac4883ff245018240c0ac06728d49c6082ce3a71835881ffa06304311b28b9670ee710c3585831681836d58e0b10858064f6b1260ffcc0c04994830cd0ce4d5103af4c301a640d0b38b54406bad0407993280981ce49306da08933392481b69248130b307251841b59468861323103291894e2d5205ae859899c1ac28f7c9961c4488a360c30c5760c54e26182d988e0304ce2c5981bcb010668433033935440ebd30c66953342ce0d6187be34d2cc504c262c430989880944c483032130d0980983c03b5441c3808835aa18a1c18a0a86a83c1e9286ae0492b07a441ab9228100b006f720e2a9dc28a712f28831314535441c3808835aa18a1c18a0a86c1ed50839f28315a16706b0a3df1a58332b392481b6a618492307a441ab9228100b041460ab6008282a128d287944e60da60ce658628e6830e418aa0c162a41856aa0d394662f72d483feee549889945cc49c3fdc530e2f60f4947573c7118765172ce4dcce49c6133945cc59bfb71a4ad4c1ee62d25fbd698537227117b907154ee14249529c4bca20c4c5148285820a3055a82d27b589107fe48a9c1ac50b7c98a0314b165182e96020ac8856365172ce1dcd618710b389060b66239f303393dac487fe9be1a8e9ca35271820b38e5240ce4d5243af293118248c0b3835841ef8c2418110c00c1ed50839f40301a15a820c14eb412904042aa0489859c5aa4135d9a21a82b5441c38a1c14110906903b8e5044672cf28831300289014294188805441328414140d7b9070d4e80c118148c2c50c3024265172ce0dce409ee41c153bc10041502030a204708183082)
private def tr_184 : List Nat × Nat := ([14,35,49,52,76,82,88], 0x2718316307fa056364f72ce1dcd61a2f0b38c1ec583fd8be0c40ca2d5083af4431e0360f720e0cde0794c02050583d48056aa0537b08306f205e364f72ce1dcde186b0ac59460ba56384c2226019460d6083ff30529816516a841d79418110b38a90306bb104e50d7106b925182ab70e0cd0ce49206da986410285035c8288353a0311c25ee390159b8911054a722f2901189493126286ea1493338c16a41bfd51a0302cdec58c1bcb01166866f62ca3de66582b1ae59cc1b8d618cf1b27b96736e6f340819018ab967302e330219ccc4c3149861c4719220c90c2646206523129c54625b834c46728b546d79a686a33130c5261874e49312da04932231130b9c5441db8a1d3945aa26bcd241891945aa1075e8869c9ec49c9fd8261d1308ca306b041ff9828910b38a883b722494c0a150d5070906903ce49312da04932231189862930c28261a60ee41441a9d0588e12f71c80acdc48533a239138c4a0e20c0e715162d0306da058842c0327b989287fb6060ac6c9ee59c3b9ac345e16516a841d7a2186a0b38a90306baa1d38c1eb523fd8be0cd0ce49206da98641028503501e6f61060de45906cdec58c1bcac705e364f731250ff6f0d37b16406f2b2426111300ca306b041ff98294c0b28b5420ebca0c08858834ad4c9ee62d25fed698122a506f72907066ee55392481b6844c2a0815c8288353a034e307ad48ff66892b52e62d2506d6b4c18bd93dcb387737861ac2b165182e958e945aa1075e8862384bdc7202b3712220a94e45e5202312925300a8a040a0aa06a4952a8ec1451468a2cf2901188229111409459ca35c7286233968b0a315d83c6266f62ca3de5e380c1337b16506f2c04158d93dcb387735868bc2ce307b165ff62f8312b28b5420ebd10c19959c9240db530c5505828a28d145885125205794808c4a48251a12812870402c01a4e3041671c29819ca2d50b5e98a13d2892444902d4883072454e518358aff98aa728b549d7949a0f52095aa0941ea40ab578a1100a882650828230291858a1860484c9ee59c1b9c810041502030a204708183082)
private def tr_185 : List Nat × Nat := ([26,35,41,52,76,82,84], 0x1ee62d25dac52d2a9256516a923d79498521b130c5260c538c35cb398371b8d10e65ee69c80cece4a7230836b485296167251036b2833e6167183d6807fb37d17118bdcb41c1f7c5d19e46462065231289028620629308367443162762c31457644b4e0b5201baad51a00671830c2df2068cd0326a4c1b69a680932b3141309813dc938eab70e2a8694e35e51822928e0304bd8b282e96028b0c515d81e2562f72d0707df13c48b993967207737121ac2bd8b182e958e3b0488e45071060738a6202ce307b168ff5888337b392881b5a619ee62ce0dad8798a0a1601624c50dd4c0c449991881948c492b22d49030d249458518aec2651b38c18516f932c78958bdcb41c1f7c4f122e64e59c80dcdc4a7150c56e4c7486245203391841b5a429f30b38c1eb403fd9be0c00ca306b121ffa01a516a923d7a438d04b38c18616f90347609939ac49c3fdb0f298142a1b28b5490ebca0c65258a4c20d9c934239141c4181ce292b22d49070d24912214880a120d2078a4c20d9c1126646206523126a481869249040a8388303a0330e25ee62ce0dad8784c031618a2bb1828112a08858837b98b4976b5a6024a941bd8b316e979a518acd4614a8a34d52462a7890c4ca2d5247af4872d496705a900dd56aa728b542d7a428cd133945a60ebcd3418019ca306b03ff403298142a1b3945aa0ebca0cf9859c60f5205fecdf3dcc5a4bb5ad30125566282612822442c8c40ca440c67a933c4bd8b316e979a518acd4624a8a3423111180985cd4624a808c466a30a5430a2a8cbd8b316e93160bcc983c1451468a2c941c62a3c29c694625e51822928e2250b5240c3492482050a06a0e20c0e80c53891140945b8e50c4672cf28c1148128d0940943c1452468254552522f731692ed692ca5a58c1eb5201fead505ea67251036b28335240c3492512050c40ce516a43af44326006728c1ac4ffd04d3945aa4ebca4c09a504c2cc1a904042a825051451a005150144bd8b282e92825300a81ce518358aff98aa728b544d7a2484402a2099420a7b9270d56f0c118148c2c50c301225ee49c155a410041502030a204708183082)
private def tr_186 : List Nat × Nat := ([22,41,44,50,74,81,84], 0x3dc8282ad0682af72060ab5038cf02f618a2bb1e680612b31413098124c55c9394155a4b0ce55c51822928e0304b98b282e96026a9241d3c15a35e518a2c28e38c4a0e20c0e714820d1a02bdc8182ad40e33c0c8c404a2604f3117b0c515d8f34d315834a20d6cd2c06098b9891836b60283daa4933e7921248c1ed52459f24502026518396707f7004f61862bb023ccc8c404a2624d301941ab41c1fbb410a0060d28835b4050dab5a61a36956a9241d3cd1c38219460e6247fdc0741ed52499f3c90a494492317b12316dc914590d794628b0a38ec12718941c4181ce29041a34057b903055a81cf61862bb08186ca3073123fee038524b17b12316dc914590d794628b0a38ec12718941c4181ce29880b1618a1ba9819ee62d05db5888882a4315814818c8a49ec30c5761030d9460e6247fdc070a4962f62462db9228b21af28c5161471d824e31283883039c51101481e5059cc0dce0694732d520e0a5d47a052063210522f731682eda82c16214102a0e20c0e80cc3897b0c515d8c151618a1ba9819262b07b5250e7c92c069568323ccc1ed52499f3c9192464620251312814818c84148bdcc5a0bb6a0b05885040a8388303a0330e25ec3145763054586286ea60603cc80c54c0c500338c1ed107fe80a03c2bc1b98b182e958e8b0c50dd424c562c49437524b0181580e518398b2ff722c08950444c41cda6106d669a3292cd4614a8a352310128823111180985941b927282ab0492b17b12316dc914339528c4b8a3045251c58899460e62cbfdc4b01825cc594174b010a4544502516938c1059c74e307b125ff804ca82254092ab31413094110c5605206322927902ce307b521ff9e1a0f6a924cf9e4a518396707f7104280183daa48b3e80a3292cd4614a8a3464912184c8c404a262409a549808122520e293064a49a9a8c49501188cd4614a86141519307714608a4094684a04a1c130b392900b566082a1a15016a84185941a518398b3ff6c3d392904b5504a7252056ac8508805441328414118148c2c50c30041502030a204708183082)
private def tr_187 : List Nat × Nat := ([14,35,52,56,73,82,84], 0x2462065206622320583d441d7841c678d9bd6830b7579a3286cd4614a8a3494194984c527302cb49a19ccc4c3049261d38a90306ba490364f72d070fef244379d1bc2c1ea20ebc78e7106c1c939019db894e4d50c5af487066343303391841b5a61a2e62460dadc396a1a35858b16305d2b1c281d9ca0f6a85ff40502426518398b07f72052310329033111902c0a41c7041c82919bd6828b754163ccace2d520e0f7e67a3062c83de40ac885635cb398371ac329c660f73548177ee5447099460e6249fdb8921846707b16817fac445891814838e0a48241b23103291031a085062337ad0616ea8353941ed61bfe81a1bccc1ea18abc78e3c04ca3072ce0fee07a462065206622320583d441d7841c678d9c9ed6185ff3cd0242640c0d32d06650d19ccb0c51cd061c551d3946b8e50c4672d2310329033111902c1ea20ebc20e33c6cdeb4185babcd2506629398365a4d194346732c31473418716214251a50f1831641ef2056442b1ae59cc1b8d6194e3307b9aa40bbf72a2384ca3073124fedc490c23383d8b40bfd6223410ce0f6185be40d162460520e382920906c8c40ca440c83119bd6830b7541a1bccc1ea18abc78e32868ce658628e6830e3946b8e5044672d32819c1ec28b7c9963c04ca3072ce0fee0785203391841b5a428130b30606096038b98b3836b04c3a26019c60c5985feb05122265149c80d6e24852033941ed50bfe90a040c8202600cb153162cc5ba6259462b351852a28d00c24c0c4722718941c4181ce29a941c347a5130c51cd010c360520e3820e3946b8e50c4672c82914142ad0628ae5416518acd4614a8a3444192184c8c40ca462482054077a8a28d14598628e681462b351852a28d10c348613231032918940a41c7041c820541c4181d019ea29234516394694e25c728223396114888a04a2e26182490261a13013075208085504a6a30a5400a3203098b16605d2604a60150349c6082ce3a6f5a902dd56a92b1224911240b5220c1c9153941ed62bfe62a9460e62d3fdad308805441328414118148c2c50c30041502030a204708183082)
private def tr_188 : List Nat × Nat := ([22,38,50,56,73,76,81], 0x1029071c062913146acc504c262c620d99880944c4a261824930e8c1ec5a47fd8d58d9b9ab41c1fbb5731a06507358917fcd6478099c60f59c1fdc0f0e6e67183083de663a0f6a883cf9a3a4e62462db9c388b4b38c18b26f2b2428bd1448ca2830acd88a2244c1e920eba4924308ca2c5a0db6b110d0664618a4c30e38c4a0e20c0e714878d7b9a8387377a241068d0165140c166a073ca40c6408a45c51062628a83d252574092544523051462af0a28f01338c1eb383fb81e145eca2c5985b6c45116266f59c80dcd6484722718941c4181ce2a6f59cc1dcc1bccc1ee51479f3c719c346733230c52618741e920eba04f1a220d18b9c60c20f791641b38c18b26f2b24e891945cc5a43f7c5d296966b520a0dd56aa7183163de5638332a198d987918629307986bc6260f49075d3c72c8367183164de5648512328a0c2b36229e83337ace60ee6f35162ca3ba5638b30b38c18b2ef332c53998b1662dd262c1895887814838e039489c836673103699c90e6167183163de66386733162cc3ba4c382b1ab0ef72905066ef44e41ca0a9ce590c2339460c5a3fd6220c108505501c2a2a128d2879bd67307730730b389060b666388b0b37ace406e6b24289194503159b114f40d1bccc1e920eba78e19ccc8c3149861c239138c4a0e20c0e714f735070e6ef4444050906903b8c464e61841db9c6849232731220edc91409059039bdcd59c3fb836ad1ac2c60f62d23fed638737239859c60c20f7998e83daa20f3e68e9398918b6e70e22d2ce3062c9bcac90a2f4512328a0c2b36228891307a483ae92490c2328b16836dac44341991862930c38e31283883039c521e35ee6a0e1cdde89041a340594503059a81c1901939861076e906038cb81a4e3041671d38c1eb383fb0d03b149cc1b2ce69510b39454806bb15428bd94506159b11504199ca305a01fec11064064e62441dba418093204894830184981b8a20c4c00a24050a506a41010aa09018240c0b38c18b06f2c0507b9aa4e7ca4d03059c60c59b7981a7b9aa256ce2427817b9aa156cf1422015104ca105060060f73521cfa0182a1a15017b9aa0d6ca0c118148c2c50c30041502030a204708183082)
private def tr_189 : List Nat × Nat := ([26,35,38,52,76,81,88], 0xf720a2a9c0a0abca20c4c50c72897b907154e71517b12616dc11e660f720a4cdde480c12c59460ba58094b1b282d4816eab5445899416820375592320a990464a41856aa0d0e4267220c16cc874e2a30edc50e14c0ce2a30adc98a2a8cc1452468a2c6291618a39a0c588933331072c18944c3149831507b905266e19054c8232520c2b55068721317b12316dc314679133c6c5ec4985b73cd4e44182d990e0304ce4c5981bcb010a6067151856e4c5154660a292345163148acc504c262d23101289893dcc5a505fbc9a0ace5183168ff66882c42e62d250ed6c0d361483be2659492b051491a28b08a45e51062628a8bd893176e1462b38a8c2b71468131339460c583fd9820c4a862062f624c1dba2190c0af73169417ef622524ac148282b55160a0a943a9696716a923d794996a1b282d4806eab5444a15208085504a0a2923412a2a9291731692836b49622d2ce4c5901bcac929206716a921d79498110b39460c583fd88214c0ce2a30adc98a028c8141540c6b0ac59460ba56384c2226018bd8930b6e60a03cc981c126671835891ffd04c680d30f9c88305b2164367262cc5de6458532a29819c54315b9314331589862930c38aa1b051491a28b08a44a312f2883131450ca14a3da920e1a4929c98b317790532b38a862b72629e51062628a2a86c1452468a2c3915198a8ca44650ac59460ba4a3a728c18b1ffb21c458d9c98b313795921308898062f624c2db98280f3323101289814126671835891ffd04c680d1988c4c3149861c418920f1388b85a4e3041640e3671835891ffd01c68253240c5ec4983b724d01e667262cc0de4c084c0317b1220edcc1408859ca305a01fec4121816728c18b47fac4419a10cc0cc3b5241c3404835a92061a2061248a45c8c404a208c44460261738a8c3b700a8c854360f50835b2831a014261a60f283968383f781e9290605aa154660a292345163148acc504c262c44195208085504a46202513120a80c1ea106b650681808201600dc72822339679441898014480a14a0e728c18b37fb03422015104ca1053dc8386a740608c0a461628619ee41c153bc10041502030a204708183082)
private def tr_190 : List Nat × Nat := ([22,35,41,50,76,84,88], 0x30c51cd034c35a51b38b5491ebcd1c6525624c50dd49340495598a0984a09a62ae6a905166ed2d269881b59a690c0b17b1682edac4467297188b967302e371a2384c1c7206b3712244a91054a723029031914920815071060740651cc9d455aa41c54ba8f4e2d4987af0a4999c5aa48f5e5262b4c95a360d51495b34b18a466620e58312328a94c356628261316794608a4a3a0f724e4cec0bc8c1c7206b32063388b967302e371a51ccb5483829751e8bdcb41c1f78589d2c40c58628aec896398ab967302e339a245c91c660e390159b890a0060d28835b40501a55a0cc923331072c18934c36716a923d79a38ca4b149841b3926a4d30836b34d3dc928eab0e51af724e3aace38ce1ae59cc0b8dc6a6620e5830e11cc88c44c2c092a506f724a3aac2386c1c7206b3712024abca30452504428d814818c8a48640a41ef7316706d6098744c02c16239138b814818c84102a0e20c0e80c53891148945ccc41cb038c35ee49c755b8714e34a41b161462bb0a39631317b16516dab1467898b0c515d8614f62cc5ba5e69a62ae6a905166ed2d269881b59a68ce52e31172ce605c6e34a3993a8ab5483829751e6340ce506b081ff9aca2f5a060db5639130a140d720a20d4e80d39454806bb34406090302ce5162cc0ff58090c2317b1682edac444709838e40d66e244895220a94e448513029031914944814310310ee6a905166e19ca5cb398171b8d19a54ca2a5399624c50dd462c8605720a20d4e80c04958bd682836d2828bd8b4176d6222384c1c7206b3712244a91054a7224289814818c8a4a240a1881945a91075e8869ca2d49b5e69a524cce516a93af2930249640d893143750860541c4181d0198712f7316706d6c3c26018b0c515d8c140495018ac5eb4141b694145ec5a0bb6b1112254882a4289814818c8a4a240a18818a4c20d9d10c04990184981b8e50c4672cf28c1148128d0940943a904042a82439059ca2a1db921ca3050a8685405aa106165069ca2a35b8a35394544b722485303394542b726284402a2099420a7b9270d56f0c118148c2c50c301225ee49c155a410041502030a204708183082)
private def tr_191 : List Nat × Nat := ([26,35,44,49,70,84,88], 0xd49070d0120d6a48186881a4a3125404623251852a18541ea40c59e8680d3404ce0c5989bcc0d25645cc5a4e3dad698c81b141cc1b1d068ce1ae59cc0b8dc68a71af28c51614708e644622618989841918c28ca1a330562cc305d261c261d41c4181ce282b1b172d070eceb0d1308323033091982ccc41cb061c220d794628b0628e51a938c1059c74cc41cb028c367251076e2873166182e91461b3945aa1ebca1c488d22c6907864365150836b4833166182e908b1b331072c10740c360f52062cf60382a1aa0f331072c0230d11068c5ce0c5901bcac91a0267062cc0de606a728b543d782446ce4a20edc20e0a86ce2d5243af283194966d49836d24d06436728b4c1d7a4184d333945aa16bcd14098904c2cc1c4c20c8c61538316406f206606716a921d7a6180a4b282d4806eaa0435a91ac8b166182e958e9ca2d50f5e50e2446ccc41cb041c190d945420dad20c65050986983ca2d4883af066899ca2d49b5e69a89841918c29460b28a841b5941949333945aa4ebca4c09250482c81a41ce0c5901bc819819c5aa4875e9860292ca0b5201baa810d6a46b22c59860ba563a728b543d79439271820b48229c6bca3145851c488d20c4ce4f6107be10719e46727b0c3df1e68321a1901945420dad20c65050986c4c20c8c60c43093130a06a03898444c0317b12516dcc15331072c023111186c4c20c8c615072907066e19ca5cb398171b8d14e658628e683161a8ece4a20edc50e0c86ca2a106d6906328284c34c1e2839856385399618a39a0c582833130832318310c266620e583125186ce4a20edc50e0c86ca2a106d69060282a81a0e20c0e80c33891106bca31458314728d49c6082ce38a903029011894124a4525d46e05202312252312818974936a4838680906b5240c3440c249148b814808c4114888a04a2dc728623396998839601186c4c20c8c61453112982acc504c262c220d794628b06288513029011894904a34250250f1308323003090182981ce516a89af44908805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_192 : List Nat × Nat := ([28,35,49,52,74,76,82], 0x83d05056a11055e5202312925140c1ea402b55026a8838702a86948362c4947751472a256728b546d7a2a82d333945a90ebcd0c0905920c3059b20464958a4c39292682832130d99881948c19040a140d720a20d4e80c55192988acc504c262c47097b8e40566e24441529c8bca40462524d51070e0220d6a862870629ca1b17312306d6e1d1731651ed6056362e62ca1dad6194e1ad51070e287188358628e6830e498ac58928eea496544ace516a85af455122267149036d4491924666206523129ca2a3075e0920b3945aa26bd22428919ca2d50b5e88a4a8cce516a93af293162a62e62ca1dae25a707ad4727ee256a6728b549d79498b1531731651ed712c15910ac6ac38e076506b062df20384722718941c4181ce294e1ad51070e28711014241a40e06090302b01c5cb49c1b5ad3498b4181b68162141c4181d0188712f71c80acce48ce22441999881948c4a440a1901944c20d9d20c16018b98b2876b6061ac2c5cc5947b5ac74e4d5249af48919c362e62cc5dadc698628e6830e2a92a4c562c49477524b24c2449233945a916bc91408950444c41c5260c9493538bdc9387fb0cf4a67857acc405e2f3495914988ce29206da4929102ce516a43af48319a16728b546d79a6a728b544d7a448517a28919ca2d50b5e88a8b9693836b5a62c54962062c49477544b15464c92ac31473418b45261c94934130d3073946a4e3041671d3310329093118a4c1929269a60b38b5440ebcd0d3945aa36bcd34e5198b98b3036b71a9c5240db4924820541c4181d019871226019ca0d6245ff305162a6717b98b2ff712d38bdcc59ffb61e145e8a246728b522d7a22a110339460d627fe8c204128122520dee520e0cddca8132a55012832a8eb8e50c4672d3310329053112982acc504c262c5205794808c4a48250250f006d51070e0220d6a862870628ea1af72907066ea3c67298b98b3176b71a544ace516a93af45519495462a65019a8c20daca34938c1059c719206293064a49a018480c14c0e0a28a34516794808c4114888a04a2daa20e1c0441ad50c50e0c50543541e0f52095aa0941ea40ab578a1100a882650828230291858a18604c4cdee59c1b9cc10041502030a204708183082)
private def tr_193 : List Nat × Nat := ([28,35,44,49,74,82,84], 0x26f6b142df00314818262e62ca0dad80951030520a0ad5408c82b382d0606ea83428199ca2d30b5e30a9ca2d50b5e8aa244a92226728b4c4d7a248ad32f6a8a2af1a58ca2b351892a28d14c456628261316814808c4a4a728b542d780454c5cc59c1b5c4142226518398b3ff7184261d41c4181ce28680b07b503067a81c180d941cb387738066ac2b5491069e6869c1ed5a01feb57014960f6a900cf54082f02f49441ab9e18ad02f6a8a2af1a584c0337b58316f8c1404950244a4e30416904351529c6bca3145851cd50c50e2873d25106ae2692b383d8b28ffd9962244ca29206da4921448ce517b582ffa2280c1317312306d6c0458818b98b28f6b8965386c1ca41c19bb9529636705a900dd56aa705a0c0dd4140cce516985af18512226728b4c4d7a248283323103291833cc46728bdac37fcf345699618a39a0c59c61b17312306d6e1d17316606d6e353945aa16bc022a4111310737b58a16f8018a40c12c06f6a8a2af1a580a2aa0737b5841ef8f2486114102b5041829d412049e81e160f6a060cf5e0a707b5881ffac44140d41c4181d0186a3a728d19c4a4e3041671d37b58a16f8018a40c13383dac183fd60283daa4033d5020bc0bd25106ae786024a8122520e728b542d782444ce516a89af449162a62e62ca3dae2594e1b072907066ee54a58d9c16a403755aa2a8ea8a34aa02f6a8a2af14580d2ad06d51070e2870a034441a3165070290118862913140b0c51cd062d231032918920815482021541241c4181d019461ad51070e2870ce24441af28c5160c51ca35271820b38e3280cd4614a8a3464818a4c192926806120305303814808c4114888a04a2e717b5891ffd34c198d9c9420dad30cd51070e0220d6a8628706282a1aa0ee3943119cb3165182e902b1b172d270ed6b0c45a5945240db4924a6019bdac50b7c62a3b04ca3073167fed87851822891945a91075e88a2b42cded6147be34b4e0b4101baac92904042aa04048949c6082d208471a83883039c515044a80b382d0506ea82c19950cc6ce4a206d69861a82b5441c38a1c220d794628b062885125205814808c4a48251a12812876a8838701106b5431438314150d9c9420daca0c098598383daa40b3d80a1100a882650828230291858a1860484ca0e59c1b9c810041502030a204708183082)
private def tr_194 : List Nat × Nat := ([14,35,52,56,76,81,82], 0x4a307b163ff452c6c1ea20ebc50e33c6ca2f62cc2ff5e6a4f5a902dd56a932133941c9393fb92622c4ce4e59c9b9ac919c44c41b391cc4b4cc48321b391cc1b4e41a7272ce6dcdc686732330589862930c38ec133941cc59ffb61e140e88e44e31283883039c549eb4185ba899099ca0e6249fdc9321846517b16837fac44379983d441d78f1c650d9290605aaa3445899c9cb393735923388ce4e59cdb9b8d0ce658628e6830e220ca904042a8245501598a0984a08862b23101289894e2d5083af008859460f62c1fec410d4160f51075e2871de364f72d0707eef3d27ad0616ea26426728398927f724c8611945ec5a0dfeb11116267272ce4dcd648ce2339396736e6e343399618a39a0c388832431599881948c49040aa41010aa09398b4941b58a5a56a9240d3ca4d24959ca0e6249fdc93098462c3145763054a307ad48ff56a8304307b5440e7d00c67119c9cb39b7371a19ccb0c51cd061c48959c60f6a89ff44919a44862b331032918930c51cd01cc54e61b391cc4b4ce69a62338c1ed513fe6920c48903ce2d5185af34d4e2d5083af443014640a0aa0728316506f322d27ad0616ea26426728398927f724c8611945ec5a0dfeb11116267272ce4dcd648ce2339396736e6e343399618a39a0c38883333103291892081548202154122a8080c54a0c0f320785783945ec5985fe899099ca0e6249fdc9321846517b16837fac44379983d441d78f1c650d9c5aa30b5e51a234cce307b544ff9a48b1231618a2bb22588b1339396726e6b2467119c9cb39b7371a19ccb0c51cd061c4419218accc40ca46248205520808550498a02060960330329c8c0a41c7052533103290331189862930c388312320520f618a39a0218ac8c404a2625029071c149088362618a4c18a098684c04c1ce51ae3943119cb40a41c701ca44e41b391c81b4ce49040aa41010aa09314058b28c174b01056367272ce1dcd618b20b28c1ec597fd9160c4ace2d5083af44338e5044672c5505094684a04a1dea28a345169988194819888cc162618a4c30e20c48c8160520e3820e3946b8e5044672c22911140945a03c8c404a208c444602616938c1059c70a0067183daa17fd01424911240b5220c1c91538c1ed62bfe62a1100a882650828230291858a18604c4ce4e59c1b9cc10041502030a204708183082)
private def tr_195 : List Nat × Nat := ([26,35,38,52,73,84,88], 0x828a48d01148c14514685146515598a0984c59ee4145538141579441898a18e512f720e2a9ce2a0a2923404523051451a145194558628e683169ca0c50b7c08c1339418a26f8c241629624c50dd4c0d249594165203759164c80ce493083af4934e4d5103af28322616728a902d76688093317312306d6904e9899c5cd6247fdcdd19c35cb314371b8d0d6162c58c174ac739a520c19d8670d7b96839b6771a6a0cb54941c18fb514da6206da69a7906ce0f6b123ff9e38d04b39418616f903426959ca0f6a85ff3454e507b544ff9e48137a098904c2ce2d48c1adcc1354918a9e1c31338b9ac48ffb70e14dcce506185be4c5260660f6a922cfa0980d12d06339949c6082ce38ca4a93113240bd893083b724d018240c0ac0658a92a8ec1452468a2c58891148bca20c4c51538a90306ba0668433033935440ebd30c58a92a82c148282b55160a0a943c145246808a460a28a3428a8a8ace5150c1aec550a6067250c56e4c5106267251076e10706434320320f162cc5ba625a0a2923404523051451a14519454c5e0a2923422a2b12918b16505d312c26019ca2c5985feb054e515205aec55122267120c16cc49066866d49836d4c33e6067283daa17fd37c06990344c1cd51060efda09641b1731691ed6b1ce9899c5cd6247fdcdd19ca4ce1b17316936d6e3404998b9693836b48222d29162564dcb314371922859ca0c3177c9163ccace2d49c7adccf1cc54c71ae59cc1b8ce694b0b282d4806eab5437199c5cd6247fdb870a6e67250c56e4c5106267251076e107064343203283cc20eed20d07a841ad94187032380580f3286987a50718a8f0a712518979441898a28a71a328528f1388b85c145246808a460a28a3428a8a8ac58b282e98960b00ce2e6b121fed8185372f720e2a9dc2a671338b5270eb733ca8859ca2a1835d8aa44c2ce5140c1aecd10a6067250c56e4c5106267251076e107064343203283cc20eed20c150d83d420d6ca0c08190402c01912848912d49030d24920815482021541203cc99404c0e4a30a5451a828a28d0328a98a256628261316928c49514684622230130b89860924098684c04c1dc72822339679441898014480a14a0c4402a2099420a0a06bdc8386a740608c0a461628619ee41c153bc10041502030a204708183082)
private def tr_196 : List Nat × Nat := ([26,37,38,56,73,82,84], 0x9188194819888c8160520e3820e3146acc504c262c829152080855048660b130c124987314062c598174b0145cc5985b6897198b96941c1f7b931d82651835893ff6c3c281d83daa48b3e80a22d291626718398b27fab2418910b88c8c40ca440c65254988c9a9306da49a034c81a26306b12307f6d04f71ca1a9dc18b112239579441898a2a250b162ca0ba625a690338c1cc583fd982225091226506b124de92490c2317316806dac44d39060a6c31c6988362830c56698749036727ad060fef2444889945a72035b89290c48a4067230836b48535491069e0ad133941ed617fe6961c8ac0a41c7051cf20d83daa48f3e78e4cca954958931437524b28c55ca29015aa8b19c45cb418572b8d3126286ea1492aa315728a4056aa2c97118bdcb4a0ff7b9329695aa48834f2932da26518356707f6d5c281d9c60e60c5fec05122f4911328b4e406b71253941ed617fe1332b2835892ef492c3915814838e0a39e41b07b5491e7cf1cb5259460d62d3fdad309ab44d2b27b589107fe68a0484c81ac5c0a41c7008a34441a317029071c0828d4106ce2a40c1aea07062a541d6a1b38c1cc58ffd58e0cc6cc3bd683983b39cd4e3073163ff40cc6ce4a206d69865a828563561de51062628a835251d744d256718398b2ffb32c66958b1662dd262c18950946943c9a9306da69a224c910664620652312225091225a92061a4929ca0f6b0bff09995941ac4977a496134ac9ed62441ff9a28121328b4e406b7204f2883131450e454650b029071c14711225a920e1a4920c488483481e6e5a900dd56a82e1af720e1a9dc1a080b38c1cb403fd8229c8c20dac02426516a4e0d6e40a690209859836a923153c11225a920e1a4927906c1ed52479f3c72d4366e5a900dd56aa718398b1ffab1c170d7b9070d4ee0d04059c60e5a01fec11066343303393dac307fe98638c4a4e3041671c65253240c9a9306da49a034c81a25a0e506b121dea0180c1206056039b96a4037512b5328c18b49bfb5a6524cc1ed52439f293066067283daa0ffd30cc505941ac4877a606040c8201600d0522a41010aa09194066a30a5451a03cc80c24060a606e414112a0b3ca20c4c00a24050a5073941ed62bfe62a9ca0f6b13ff4d34e507b544ff9e4a506b123dea4384722f720e2a9ce284402a2099420a945a93875b88608c0a461628619ee41c153bc10041502030a204708183082)
private def tr_197 : List Nat × Nat := ([22,35,52,56,73,76,82], 0x3d45246808a45ea28a3428a3a8ab5483829751e9988194819888c8160520e3820e91862930c38e51a718949c6082ce38c9033831260ef49352291941ec28b7c9163b04b54838a9738a2a8ebd451468a2d32899c1cc5943fdccb02064101208059c60e62c1fdc010a6066d30836b4c50d6162c58c174ac745cc59c1b5b0f01a640613162cc0ba4c0a0520e380c522628d598a0984c58c41b130c1249873dcd41c39b8379d1bc2c1ea20ebc78e41068d0165140c166a074a0f6145be04915814838e0a48c41b230c5261871e024e51271896a907152e714c51d8b98b39b6b61e81ccce3073166fee0688e3338c1cc493fb7123248ce4d4983af24d0241640ce51a938c1059c74e3073164fec4ac8ce3073124fed2484e22f735020e6ee14378583d441d78f1c820d1a02ca28182cd40e0c80ce4d4983af4830126520e718396707f703c29819b4c20dad31406993031448ca2830acd88a4308ca2c5a0db6b1111064861333103291894e4d4983af00699024cacc504c2604331591862930c39c61338c1cc59bfb71a440cca0f62d02ff608a5162d06db50688c4338c1cc493fb6120c48ce516a4e1f7e218b16b38c1cc597fb8961ccacc62672835891ffd31c568d7b4a20d6cd2cb49122c4cdcb3901b9ac940a41c7051c591d9148ca0f6145be48b1e026718396707f703c29819c9a91075e98a1388bdcd40839bb8501225271820b48279c6bdcd41c39bbcf0de160f51075e3c71ca24472283883039c512414880a120d2079c60e62c9fd895919c60e6249fda490a24651418566c4519c46718398b37f6e34081994506059a60486119458b41b6d622220c90c26662065231291028640672835890ffd20c08058039ca0f6b15ff31501ac40c12c06f51491a022917a8a28d0a28ea2ad520e2a5d4798713283d8a16f8c1408099c60e62c1fdc010a6066d30836b4c545cc59c1b5b0f01a640613162cc0ba4c082c52160160789860924098684c04c1dea2923404522f51451a14505454a1da0dc7282233969c60e59c1fd8281d1400c1ea18abc80a14c0ce4d4883af4c501225271820b48229c6ca0f6147be14702454120b28a060b36408881a418983d441d7841c178d7b4a20d6cf0c06956a907052ed04d520e2a5ce28aa3af51451a28b38e50c4672c02890142941a904042a824150d0a80b5420c2ca0d38c1cc5a7fb5a69ca0f6a89ff48908805441328414118148c2c50c30041502030a204708183082)
private def tr_198 : List Nat × Nat := ([26,35,44,49,76,82,84], 0x69c83053614e34a41b17b0a3bb0a38912a5391814808c4a49c728223396839483833718a3b273589387fb61e5302c5ed62923ff98a8ce52e59cc0b8dc68ca4b26a4c1b69268473283883039c51101646206522069a8c49514684d3223111180ce46106d630a520808550482a1a15019c9420daca0d17b1681eda056365072ce1dcd61a300b38c1ec5a3fd8c20b10c9cd624e1fed8194c3b072907066ea3d38bd8a1ef8c54672972ce605c6e34650d19ccc506182cd30e220ca904042a82538c1ea40ffd16a1b38c1ec58ffd58e9c60f5a91fead506304301b2839670ee700d38c1ec58ffd03182180d838a40d6700c671172ce605c6e34339962cc305d261c158d5879c5ec50b7c00c5206096035039c5481835d0ca1ac31473418719404062a606140d41c4181d0186712f28c5160c544a462f61477644b1ca35271820b38e69c83053608e44471a83883039c50d0162f5a060db5038441b17b062bb06280c1317b16306dac04158d941cb387735868c02ce307ad00ff63082f02f49441ab9e18092a907149841b3a2188933231032918935240c34924e598a1b8c398ab967302e339a538cc1ca41c19bb95314764e6b1270ff6c3ca6059c5ec50f7c62a52c2ce0b5201baad524c05271820b48211c6a0e20c0e71444055208085504a7150c56e0c5054342a0328b5490ebca0c65258a4c20d9c93448852079c5ec50f7c02c53273589387fb606130ea0e20c0e71444055208085504a46206522064988b5241c34924220d9c54315b8314150d0a80ca2d5243af283194962930836724d45ec28aec60a044a8221620e6a30a5451a839483833718a3b273589387fb61e5302ce2f6287be31519ca5cb398171b8d08e65071060738a2202a904042a824150d0a80ca2d5243af283194964d49836d24d1221646206522069a8c49514684d32231111809858663661de518a2c0e51a718949c6082ce3a69033945aa4ebd34c6525935260db493483883039c51101646206522069a8c49514684d3223119c8c20dac614a41010aa09054067250836b2830261660e2830c166814190a06a0e20c0e80c3389794628b0628b10317b0a3bb2258e51a938c1059c715205e928835724b19e162f6187763cd04c34260260ed49070d0120d6a4818688184922916e3943119cb00a24050a50626819ca2d50b5e68a9ca2d5135e8921100a882650828230291858a1860484ca0e59c1b9c810041502030a204708183082)
private def tr_199 : List Nat × Nat := ([22,35,38,56,73,84,88], 0x9ca2a40b5d0911338c18b26f312486119ca2c5a0dfeb1116684a832f735482e6e82c18a98a4e60d9710ca49983daa48f3e52623c6bdaa292b67923394b967302e371a1ac8c0a41c7041c59891148bdaa28ab628a9c1851df132c6695328a94e64c51ab31413098b19a36261824930e7b1261076e1493307b5491e7ca4c478d7b9a7207377920304818162e62460dad808ce1a668d618a39a0c386723029071c1071ca35271820b38e5a44c5cb49c1b5ad34e2d49c62f7c29c6c0a41c7051c620d9a4c40db4624599d9ca0a2937c9964c8ac125206ba4964248c5283985a7a5119a362830c56698741065100b28c18b403fd8224c80ce4d4883af49302624130b38c18b06f330446219ca0c5137c6123b14c5cc59c1b5b0f3d893083b7006090302b0181264091290658b52c44c58b316e9896698ab9aa29019bb4b2c625eb39841d9d628a712229179441898a29c928c155844956a9241d3c925029071c1493c8360f6a923cf9e39ee69c81cdde49872339418a26f8c2476298b9893876b61e0302c5cc48c1b5b0119494c903149cc1b2d268ce1a668d618a39a0c38b10b162cc5ba6259a62af735482e6ed2c1415094694389c45ee6a902cddc28ce52e59cc1b8dc69473275156a907052ea3c07993340981c9a6106d669a928c2951469cb398171827197b905154ee14141579441898a18a7326289598a0984c584602617251852a0e5197184c5cc5983b5b8d3dc828aa770a0a0abca20c4c50cf735483e6ee5472896a907152e714c51d8b9893876b61e5442ca2a40c5aec55122267182c80de62485303392862b726294c0b39418a1ef8c54359120c4ce4a20edc20e0c86c83c94624a808c464a30a5430a0a8c983c9ed5a0e2fdc1b56c1ed52479f3470e4767250c56e48711e348313029071c10714e244522f28831314544a162e624e1dae2194c3b39418a16f8c551731251ed712cf735483e6ea3ce9897b9aa40b3770a3394994964a30a5451a324aa4c2629398165a4d41ed49039f3c924e3041671c95898b9693836b5a61248892060f6a441cf922a71839891ff7374670d72ce605c6e34628d598a0984c5a261824930e81ccc1ee6a4e1efe0780c1206058b16605d2c05030104048201600dc72822339679441898014480a14a0d040aa41010aa09054342a02d50830b2834e3062cdbcc0d0d6167183163de56384402a2099420a0a06bdc8386a740608c0a461628619ee41c153bc10041502030a204708183082)
private def tr_200 : List Nat × Nat := ([26,35,41,52,70,84,88], 0x30c51cd028a36728b543d79438911b331072c1073a435c61af72503165ee1cb1898b9651076758a9460e5205fbc9d19ca4ce12e598a1b8dc69462b251892a28d19e24462313083231853cc15ec598174bcd11285a92061a4924102850362e5a0e1d9d0186b0af62c60ba563a0a28a34516044a80a24050af62ca0ba4a0a4a3125404623251852a1851546566282613169c5aa48f5e0911b331072c10738c35cb398171b8d08e65071060738a7b9271d56e1c550d29c6bd8b28ee928e0ac6c5cb41c3b3ac33dc94145978d4159c5aa4a0fefb510a675ee4a0e2cbce28ce12e598a1b8dc6a728b543d782446ce4a20edc20e2a86bd8b28ee928e0ac6ac3c60d624a1ff9a5a7283d4817fb31408059ca0f5a01fec011a09672830c4df20690c233941ec5a3fd6220cd0ce2d5243af4c3064f4321b28a841b5a41a0f52062cf43406ce5183586ffa0684d32d52462a79a28c313331072c18744836716a923d7a2382a1aa0e140d4079ca2d3075e0720b392883b7243a241b38b5491ebd11c150d9c5aa4875e506134cce516a85af34502624130b3066525624c50dd493467a933c4bd8b316e979a518ac94624a8a34231189841918c2a4a3125404623251852a18515465ec598b7498b05e64c1e51839020fee0e0160f52062cf603a6e1337b9ab383fb9ba14cece506145be4c511e25ee69c80cede49132b28c1cb417f74161c9cce516a87af487122346e22440d20c4b4e41829b20e11c8a0e20c0e714f724e3aadc38a71af62ca3ba4a382b1b172d070eceb0d34059c1eb5201fecd109ab44d0328b5220ebcd1419819ca2d4875e9860bd4854365150836b2834a0b5205baac526006728c1ac4ffd04c95a99ca2d5275e526049282454120b206f731692ed6b4c0895024a941954760a28a34516928c29502a8c94c256628261316828a48d14584522228128b71ca188ce59e5182290251a12812872250b5240c3492528c1ac107fe0100b282d4806eb0049901945a91075e9260344b4e41829b6820ad4ca2a106d65061c82ce4a20edc90e2a86c1451468a2c728911c8a0e20c0e714538d71ca188ce58650af62ca3ba4a382b1b172d070eceb0c44050906903818240c0ac06a41010aa0941451468014540512f62ca0ba4a094c02a071308323003090182981ce518358aff98aa728b544d7a2484402a2099420a7b9270d56f0c118148c2c50c345cb41c1b3c4101225ee49c155a410041502030a204708183082)
private def tr_201 : List Nat × Nat := ([14,41,49,52,74,82,84], 0x9ca306b05ff0090993d67283739020460822262e59ca0dae209512b3945aa4ebd15439159ca2d48f5e90e2cd295495c9394155a4b41e8282b58022cc6ce0f5a0bbaccb41451468a2c44152144bca404625243395714608a4a380c12e62ca0ba5809673143718a39983dcd520fdfa8f0e0760f72903cf60382f1af39481acde18672a3291618a39a0a38881a33912186b54920e9e20e52c285435aa49034f28319ed4cd23169841b39a6a6f5a0c0dd5e688833231032918919496293064a49a8b4c3159c48626728b4c2d7a429ed32f73548383bf7b6628ece506b149ff98a8d04b382d0616eb03537ad0606eaf353945a91ebd21c59a59c1eb417759964a0ca5055a941c147a5139a8394397894156a5070d1e944f7354941fbf0cf6b169862b39a69e312f72903067af1cc51d941ac5243ff3151528568314572a0b1a096705a0c2dd606a6f5a0c0dd5e682832140d407034ab4181815cc58c174b01256262e62d23dad6982b1b172ce50ed6b0ce49ca1aad25a2e62ce5dad879512b28b5490ebd154550d19cab0c51cd051c198d9c9440dad30c65258a4c3929268ce0a65050986983ce2d50c5af0798d9ca0f59cbfbccf0e0760f72903cf60382f1b27ace50ee6f0c3915945aa48f5e90e2c54c586286ea8960302b98b182e960219cab98b28ee928e22c6910348312d52483a78838cd233945a60ebcd35383d6526eab25231032918919496293064a49a52c2a8c142a1b392881b594190523383d682eea82c099504c2cc1ce4d5249af059a59c1eb417759964a0ab5283828f4a2334899a06728c1ac37fcd351731692ed692c08c1044ac5cb49c1b5c4109696705a0c2dd56288833231032918919496293064a49a040c80c14c0c911328a481b6a24a728b5483fbe0e4860f72903cf5038cf1b37ad0606eaf34599d2cc0ce0f5949baccb356462e6ad070fded5d28b5491ebd21c58a92c50c58928eea8963406b0c51cd061c551d3946b927286ab396424aa0a4568314572a0b354920e9e6928180ce0b4185bac0d256262e5a4e1dad698ca4a94198a4c19292694b0aa3050a86c1cd52041efd4188e1247057b9272033b71211c8a0e20c0e714d4a0e1a3d288880a120d2073394b98b316e971a518acd4614a8a3514987250130d8a4c1928c184932616080583d48056b0045501828a28d14580512028528349c6082ce384f4a24911240b5220c1c915383d6a46eab5507a904ad504a0f52055abc508805441328414118148c2c50c30041502030a204708183082)
private def tr_202 : List Nat × Nat := ([14,41,49,50,76,82,84], 0x3d48282b50882aa41010aa09054060a28835b283194566a3125451a2988acc504c262cf29011894948a26507ace5dce458672ae28c11494744c314981cc34e613239880b4ce69c622f71060ae5c484722718941c4181ce28880a120d941892077a2064308c5cc5a01b6b11398b302e971a7b8830572188362618a4c30e3388b98b316e971a218a90c264620652312814818c8a4a0f731672ff629875472b3941ea393f751e1ccece2a18adc98e5a86c5ee5a900ff56a8ce52e62cc5ba5c69462b051441ad945a728358a0ffcc553928c1b59468317b3945aa0ebd10d239880b4c7188c5cc5985b6b8d28e666a30a5451a91cc405a608e6446226173941ea393f751e1ccece2a18adc98e0a86a83cdeb5201ba835a99c54315b8a1c198d0cc0cc3c5cc58c5b6ac711c25ee20c15cb8911626507ace4dcd648472283883039c511014241a40f172d0306da296366f5a900dd56aa7150c56e287066343303392881b5a619040a140d41c4181d018c71327ace606e673465059a8c49514684623130c52618505e64261a60ef71060ae41388c5cc5a05b6b85118865062481de98486b13172d0306dab1c82050a06a0e20c0e80c338911068c58182580e2618a4c0e61a730991cc405a6734e3117b8830572e24b20d941eb3937359211c89c625071060738a6202c5cc5a01b6b11398b302e971a7316305d2b1c16016075208085504a0a28835b005150282a8180a24a0e2e5a060db452c6cdeb5201baad5066067251036b4c30d416728b543d79438f31b3941ea393f799e31c8c8c40ca462482050a06a0e20c0e80c290d19c4c4c31498314651d3986ca0b3983b99cd2904042a82465019a8c295146810320309018298185e36507ace1dcde19ea41455a835159c54315b8a1c198d9c9440dad30cb5059bd6a40b755aa4bc4c1ee49c99dbd309c462e62c62db5c288b12b205941eb3937359211c89c625071060738a1a0a8d0162e5a060db50380c12e62c60ba580a4513283d672ee722c3395731651dd251c158d587714608a4094684a04a1e728b543d781486ce2a18adc18a5a86cdeb5201baad5154060a28835b28b398b182e958e0cc686606728b541d7a618051202857316505d2504c5050b00ca306b121ff981a728c1ac57fcc5408c10442c41a4e3041671c24911240b5220c1c9140809941eb383738021480ce516a85af48508805441328414118148c2c50c30041502030a204708183082)
private def tr_203 : List Nat × Nat := ([22,41,49,52,74,76,82], 0x49cb4141b6849159c9aa4935e9122a9295245c9394155a4b0ce55271820b38e3240c5260c949340305598a0984c08882af29011894938a3045251d172ce50ed62a256728b549d7a2a8aa4ae49ca1aad25a2c3143750a8959ca2d50b5e8aa04c4cdeb3981b9cc10de65ee20c15cbc7018162e62460dad8086732938c1059c7092065148c567245122267149036d449188364618a4c30e338899244861333103291894deb3981b98379919ccc8c3149861c930994523159c91448899ca2d4935e8925a48c5cb49c1b5ad324e3041671d3945aa26bc162a62e62d25dae2588b4b3945a926bc924289194523159d11404950244a41cdeb3901b9ac9166066f59ca1dce6586f0af71060ae5e38472283883039c5064442e2244050906903ca0c5185be076298b1673076b61e4a8cce516a93af293162a62c31437544b018240c0b17312306d6c04339949c6082ce3a4618a4c30e040c992040612606f71060ae433889883666206523129102ce4d5249af4891949650628c2df14682f1b07b5070e6ef0c381d1c0cca0c50c5be4071d825071060738a6202c9cc5a01b6b11058062c3143753031d8a62e62ce5dad879271820b38e91862930c39261224911240ca2918ace48a044a8222620e66206521c622e2057b8830572e24278d11068c5b83ce29206da0c923331032918948816728b544d7a448512328b54316bd11471898b9671836b38e2c54962062c31437544b20e20c0e7143405939681836d40e0302b98b182e96022b46b98b28ee928e0ac6ac3c5260c9493538a481b685a48ac8166f59c80dcd648530339354916bd314289194523159d114648991862930c284722718941c4181ce28680b272d0306da81d1731691ed6b4c158d8b9672876b58649c6082ce39512b3945aa4ebd15455252a40b927286ab4968a4c3929268ce0a130d30751cab5483829751e2b40941b98b316e971a9ca2d4935e0322338a481b6881851233945a916bd114048949c6082d208471a83883039c5310164e62d00db58882c031624a1ba98187313230c5260c54e516a47af4c715a34a61b1624a3ba8a39512b3945aa36bd15464912184cdaa312d6312324ace516a4daf24d15a64aa3262f069441ad9a5a0a28a34516794808c4114888a04a2e0a2923404523051451a14505454a1c100b07a900ad60082a1a15016a84185941a0f52095aa0941ea40ab578a1100a88265082832033945a90ebd20c118148c2c50c30041502030a204708183082)
private def tr_204 : List Nat × Nat := ([28,35,50,52,74,76,81], 0x4e506b103ff42310ca0d6107be30905035071060740619c4a4e3041671c648199880944c0a726a904d75048b2225311834a41d785252835851ef922c66959354615b8d345519618a39a0c58531b230c5260c541a520ebc0cd2a6291598a0984c5a66202513129c5ec5989fd895914988c5ec4903bd2492184672835881ffac44820541c4181d018531a3389941ac18b7c18a0304818158b28c174b010a2465130836744545cc5a47b5ad329636705a900dd56a948202154120482ce4d5201aec814e4d40c1ae81901944c20d9d20c08898b9891836b8820cc6cdee59c3b9cc30d6158b28c174ac74a0d6285be006290304b01a81a4e3041671c0799334099204c0e4c3145760031599880944c09c622f71c81acdc48922a5391794818c8a49040a8388303a030ce262e59c60dace3a506b083df24490c233941ac40ffd6229c5ee62cdfdb8d0de66717b98b1ff6f1c298d941ac18b7c18a0304c5cc58c1b5b01162062e62ca3dae2594b1b382d4806eab54a41010aa0938e50c4672c55010142941acc504c21cc55c7282233965140a904042aa0464119c1683037541a3c0cb967302e339a99880944c49e60338bdcc59bfb79a1b8cb87ce0b4181ba8981983daa4933e8260292cd48302d55023248ccc404a2624930149c6082d208471b28358316f8314760941c4181ce286832340540f9354615b8d34351930f5146b5441c38a1d39350306ba064065130836748306636717b9270ff730c29a594523159c91408898b9891836b8823340c9aa30adc69a3386ce2f73166fedc680f32648199880944c08281a8388303a0330e244c0328358316f8c1435191988c8c3149861cd50c50e2871062483e662025104622230130b828a28d145a5130836709309945220d9c91449059c9aa4135d9120a08bca40c6440c82859c1682837541641c4181d018b11338bdcc597fb89629c4b8e5044672c2995114888a04a2c301b07a841ada019aa20e1c0441ad50c50e0c50543541e293064a49a945aa48b5e0115208898b98b3036b882238cbdc7206b371253008149548202155020244a4e3041690528358a16f8c54760911c888e35071060738a320899016705a0c0dd5068303307a881ada0186a0ad51070e287088364618a4c18a2184988166620251312098684c04c1e7072d0707ef03cd51070e0220d6a8628706282a1b07a841ad9418100b00738bdcc59ffb61e9c9aa40b5d98a1100a882650828230291858a18603c4cdee59c1b9bc10041502030a204708183082)
private def tr_205 : List Nat × Nat := ([26,37,38,50,76,81,88], 0x4e515207ae8290d9ca2a40b5d90a2cd0ce0d6149bd4cb09a560f6a441cf9a2a0f51455b145410360f72902cde088701338a862b70628131339316606f330426111300c5ec4985b730511e660f51495b3c929264ca2b2520c0b554696628261316220cc8c404a262538358626f415a66706b0a4de9a590c231731681edac44458d92ca405e2b253931662ef262c89959ca2a40f5d9a20c8ac0a40c6450c440d19888c8167220c16c907064365059cc1dce418530338a862b726287032339989862930c38e312938c1059c741ea28ab602a2af28831314334a26706b0a4de9a59132b39454816bb34439099c88305b321d07b5220e7cd1507a841ad94187012220d9c54315b831479899c9a72035b99e9ca2a40f5d0521b39454816bb21459a19c1ac2937a996134abca20c4c5153945481eba0a436728a902d76428b34338358526f532c269583d45156c514151528783da91073e68a83d420d6ca0d040d83dca40b378221c04ce2a18adc18a04c4cc1ce0d624dbd038199b5261db461c06996831308c5ec4985b73050126520c0f3260738b5491ebca4d07a8a1ad81a8a8ca158b28c174947098062e62c62db58288b13282ce406e6b2501891400c1ea106b680a52c68d41543da920e1a0241ad49030d1030924522e2f62441db80304818158b28c174b01162162e62ca3db6258251b029031914311225a92061a4925902ca0b3901b9ac90a0060f50835b4052d4142b1ab0e82915208085504a4e5a900dd56a9a920e1a0c922620d9c9a73135b3129c1ac49b7a49a034cce4d3901adb410a674530338a8c2b726280a33282ce606e6604339949c6082ce387033130c52618740624500307a841ada029490307b5490e7ca4c050550391880944118888c04c2c2e1af720e1a9dc1a2f62441db82304918166c29077c30948a367220c16cc87122167151076e4492d4362e5a062db563a4e5a902dd56a8b213282ce506e722c4589941672037359214ca8a606716a462d7a628ad1306a4a1ae9a59492b07a8a1ad94582e1af71ca1a9dc1a0312280183d420d6d01507b5490e7ca4c0505520808554088912d49070d24905044241b029031910308e544522f28831314520a14281a80eb31413081315814818c8a190522a41010aa09054060f50835b2830e0262618a4c18a2184988164620251312098684c04c1dc82822541679441898014480a14a0e706b123dea0384722f720e2a9ce284402a2099420a08c0a461628619ee41c153bc10041502030a204708183082)
private def tr_206 : List Nat × Nat := ([22,35,44,52,73,82,88], 0x4145246808a460a28a3428a3a8ab5483829751e794628b039469c625271820b38e7a4a20d5c11e1646206522067988c5ec5985b6bcd41ea20ebc7920c06c1a5106b6806334ac9aa30ad669a324ace5149cdada4d0e426728a4e3d6e438b33b361483be265a252317b16516db12c86118bd8b40b6d6222444ce24182d98921ac4c5cb38c1b5ac719c35cb398171b8d08e346612220d794628b0628aa3253993146acc504c262d130c124987018262c598174b013d8628aec0ef3273159ca2939b5b39a2ccece0f62ca0ff6658ec1317316706d6c3d383d8516f81e654f31339452736b733c5399624c50dd462ca4959c9aa4935e5265a48c9cb3901b9ac909c460e6a041cddc2a707b0a2df03cca9e626728a4e3d6e678521a238d83d431578314180d80772cc50dc611c664e59c80dcdc49462b39354936bca3495919c9aa4935e4925a92ce0f5a900ff56a86b0b17ad0306dab1c19a10a06a03c8c40ca462526a8c4b58728cc1cd52059bb9538c448e13272ce406e6e2425918bd8b30b6d58a8b9893076b71a3bccc527306cb39a2444922167120c16cc490483481c0c1206056038bd8b30b6d0911339452726b7124b49122c4c9cb3901b9ac91de66728a4e6d6ce68b33b383d8516f932ce9891388c1cd40839bb854d016717ad4807fb3453945cc583fb9ba2c54c58b282e98963b04c5cc59c1b5b0f35806728358937fcd6495a983daa48b3e526041282064100b00717b968383ef79e7b0c515d8018262c58c174b0105635cb314371ac329c660e6a902cddca88e13272ce406e6e24a3159c9aa49b5e51a4ac8ce4d5249af24915495e928835724b01e640f0af062901934c20dad2153924c1b6a61a728b16937f6b4c0699024c80c24c0e726a441d781c84ce5149c7adc8716676707b0a2df2658471af28c5160c518a35662826131689860924c380c13162cc0ba580926033924c1b69268131209859830244a4188e45aa41c54b9c5154760a28a345166a907152e154760a2923451629c488a44a2e2e62ce0dac130e89806707b0a2df1828f32a79899ca2938f5b99e1486c9a6106d690a034cc5eb4181b698111e648832430991881948c49e40a17817a4a20d5cf0d07a883af1e48092a048949c6082d208471a220d83d431578314180d834a20d6d00cd520e2a5ce28aa3b051451a28b01a540512507130c1248130d0980983b41b8e50c4672d051491a02291828a28d0a282a2a50ea41010aa09054342a02d50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_207 : List Nat × Nat := ([22,41,42,50,76,81,84], 0x4e515207ae8140d41c4181d018521a33899c54315b8314f624c3ba803ccc8c404a26045311814818c8a49040a8388303a030ce262618a4c18a2a4c94c356731437198b0ce55c51822928e91880944298894c056731437198b10e567269c81d5ce4a05206322924102ce4d41c3aba0349cc20c1bc867117316605d2e3486119ca2c5a0dfeb111106646202513126a9241d3c2d4965172d4807fab55283969383fb5a61492892462f62462db9228ec1283883039c5310162e62d00db588a2e62d05db4220ac0a40c6452416214102a0e20c0e80cc3898b0a315d8c140895883941cc59c1fdb0f45cb4145b684415814818c8a488e12e205941cc49c9fdb89098762c28c576305022565172d4807fb104239141c4181ce290c22c4059ca2c5a91feb11256a52b12f5a4e60ed6b4ca4996a9241d3ca4c29251248c1ed48839f2450202600c2c52f618a1ba98180f32031530383dc93933b0472283883039c505c44880b07a481ae8818cf2323101289893cc05ec4983753cd29265aa49074f293092462f62462db92280c1206056033346c4c3149861d2310128853112980c58628aec3160304c9cc20c1bcb0109c462e5a0a2db5c290c231731682edac440895945481835d882220ac0a40c6452482050a06a0e20c0e80c358919c48c5b98b28ee958e918809442988c0a40c64524820541c4181d0186713130c5260c514c34a602b398a1b8cc58672a51e190d9072837b0c50dd401e6566282613028940ce5162cc5ff6258662b130c5261870e456431328b98b50ffd90e945cb5201fec4101815cc58c174b011d8a5ee62ce5dad878732a3395731651dd251c15a90ac6ac3a8e66726a907d5d478733b31f282ce626e6020665059c80dce00a46202513021ac8b98b28ee958e2146c0a40c6452433991988c4c3149861c339120c48c81483e6d30836b34d4d4614a8a352310128823111180985c5ec48c5b705189714608a4a380c12e62ca0ba5808a912228128b9a8c49501188cd4614a861415193077a4a18a9259c5182290251a128128703c4bdc9382ab782945481835d0281a8388303a030a434671317b12316dc31407897b8e50556f043395714608a4a380c12e62ca0ba58092502f731692ed692ca5a5945cb5201fead506206716a441d7a21a716a922d79498134a048948304c2ce4a402d59820b94854342a02d50830b2834e4a412d54127b9271d5671d392902b564284402a2099420a7b9270d56e0c118148c2c50c30041502030a204708183082)
private def tr_208 : List Nat × Nat := ([14,35,49,56,70,84,88], 0x1079060ae40bc6c1ee62ca1fede19100b283d8b417fd822048ace507a880ff640a300339460d62bfe8c28b9683876740652c2ce507b16aff56a8ec53173589387ef61e0302cdec5981bcb0109e65ea41455abc53d48282b52823a8abdca41c19ba8f19ca5cb398171b8d11884882aa41010aa09054065150836b2830e4167251076e48744c20c8c614650d19cc8cc166620e5830e814838e0a4a7061077c3094906202d50a832541193d68283754164c8ab925182ab496598a0984c59e5202312927b948383370ce52e59cc0b8dc686732c31473418715475462af520a2ad54592f1307b98b497fb7a612d2c5cb4145b3ac5110560929035d149492565061462df2458101208059ca0f5101fec012904042a8253941eb513fd06b52359162cc305d2b1ca30d828a31578a1c08099c1ec583798028b9ac4a07f7854a18b5892876e496334ace516987af34d12236728b544d7a2496d2317358b40bef6ae2310c906202d54120a06bdca41c39ba03150662e5a0a2d9d0588b13383d6406f2b24672972ce605c6e345399618a39a0c586f0b383d8b1ef2f1ca58d1a8ea8c367283143df143a300339460d62bfe8c29ca0f62d5fead54e506289be309018a40c0ac060515503044a941ce506b123ffa498321b28a841b5a4198628e680e62a730d72ce605c6734a7197b9483833772a628ec5cd624e1fbd8794c0b39460d62bfe62a0460ce507a880ff60082a02a0f283d8b417fd0122af520a0ad4a0a682b3941ec5a3fd9a20c10c1ee62ca1fee01a2e5a0e1d9d0194b0b3941ec5abfd5aa2310ce506289be3091d8a4ea2af72907066ea3c672972ce605c6e3423998b96838b6738a1bc2ce0f62c7bcbc7116348b13383d6406f2b25173589387ef61e0302ce0f62c1bcb014600671835891ffd184488d944c40dad124a41010aa0944c20c8c614a3050a80ca2a106d65060482c8191c35ee390159b890ce4483e261064606612330599883960c38441a3173941eb513fd02b5215918b968387675862202a904042a8241501945420daca0c39059c9441db921c650d99883960c38241a40f251892a28d3967302e308e32f71c80acdc486723029071c10714e64c522c31473418b04c3626106463062184989c0a41c701ca44e41af71c80acce484e22e16c59860ba47986cdec5981bcbcd4e0f62c7bcbc711636707b164de564a7061077c107098444c02c16728d71ca188ce5a6931036d0249989841918c28a6225305598a0984c58a40af29011894916614250250f1308323003090182981a4e3041671c24911240b5220c1c91532899c1ec5977999614c0ce516a85af4c508805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_209 : List Nat × Nat := ([28,35,41,56,70,82,84], 0x8b96828b672482b28b96a41ff79221b948dc25ee49c755b8714e358628e6828e698acda620edc69a941cc5943fdc8b41aa28abc6961ac4ce0d60c5be0c531476728c1ac57fcc5408c10404c1e4182b98024402c1ed52099ec11118248c0b3835841ef8c240515520808554086b52a30d6a8838714382f2214110906c8c40ca440c231189841918c28331b3944c1b5a618cf52f3057b16605d2f35172d070ece80c35857b16305d2b1cf7316706d6c3ce3943119cb02254051202857b16505d250523103290231189841918c2a6d30c56e05699835452578d2c62912184c8e6202d331261c8ce0d6289be3091d8a5ec49cc3dad879493328b5490ebca4d369862b708184ce0d6187be40d05a65a1d471b28b96a387f751e9c1ac18b7c80a1ad4b5431438a1d0724e40e762d2464e59c80dcd648ce23239880b4cc48503b38358a16f9015172d0716ce71437097b9271d56e1c762951c6ca2e5a8e1fdd479872317b98b41fef61e245ec1e4182b97922310ce0d6107be3090d6a5aa20e1c50e1ac48883462e50731690ff6b4d079060ae48bc8c5ee62d05fbe2f88c433835841ef8c24520d83da828f3d28e244a910560d51495e14919a56706b0c3df1a68304218198077b12730f6b0a93307b925267692d17918bdcc5a0ff7c5f298765172d483feea3c59218b96828b674165a48c9cb3901b9ac908e462e5a0e2d9ce286e12f724e3aadc38712a538d814838e0a38ce2262919b4c41db86252289941cc5943fdc8b05a6651835890ffcd0d28398b487fb5a69460d6247ff44711886706b083df18486b52d51070e2870a4346b12220d9c1ac18b7c18a9ca306b15ff31502304101208058035208085504a0e49c81cec5a48c9cb3901b9ac919c466d31076e189088366d30c56e0c54a0e62d21fed698503a23918a0e6158e71503093402ce0d6187be40d4e0d6285be40505a66516a921d79a180c5205255030a0c850362e5a0e1d9d0186b0af62cc3ba5638ce52e59cc0b8dc68ca2a53997b1662dd262c198d9ca2a0dad30c1799328284c34c1dc728623396794608a4094684a04a1e707b58b1ffa05ab6516a921d79a18ca4b2831261ef4934881983daa40b3d8228a0e60d8e834290d9c1ac18b7c18a33c488e66261064630a33d4bcc15ec598774bcd20e20c0e714158d8b968387675862202a904042a824c5019ca306b15ff315023041013079060ae6008337a198d9ca2a0dad30ca30d1a82b5441c38a1c17910906903818240c0ac071308323003090182981ce5151ad651a9ca2a25ad12429019ca2a15ad21422015104ca1053dc9386ab78608c0a46162861a2e5a0e0d9e209ee49c155a410041502030a204708183082)
private def tr_210 : List Nat × Nat := ([14,35,49,50,76,84,88], 0xf520a0ad4220aa904042a8241501828a20d6ca0c65158b0c515d862c4895794808c4a4a70624c4de81c0cce0c4907bd407218462c5a0a2db58888b13383d69393fb5922ccece51628bbe4cb1d8a60f731693ff6c3ca5a593d6a417755aa048ace515201aec81066866931036d4c309e95ea41455abc53dca41c19ba8f19ca5cb398171b8d29266716a923d79498ca1b331072c18719454a73253118b0c515d862c8388303a030ce262c28c5760c512254882a5391814818c8a49cc5a4a1dac12d2c58b4185b6ac50d6166f62ca3de5639132b39458b41bfd9a22a0cb126286ea31623109181670624c4de98487033049483aea039092ae41441a9d05a2523161462bb2259c622e59cc0b8dc69493338b5491ebca4c650d19ccc4c3149861d07b8e4acdc484722718941c4181ce29a941c347a511101481d4820215412828a20d6c014540a0aa0737b16406f235646728358a27fcd2416290b08858058931437530321255c8288353a0b45cd5a0e0fbdab8cd0316a4c1b39a6a516a841d79419a941c347a5112214880b0290319103122e60f714959b891627625231618a2bb2259493338b5491ebca4c650d618a39a0c394820215412328080c54c0ca0e71628a3df00314cdec5941bcb01066566931036d4c33d48282b5502524cce2d5247af293194366620e5830e328a94c462c31457618b05055071060740619c4c58518aec18a244a94815e5202312920940943ce506b145ff8048ac9eb5201bac81256a5cc5a4a1dad6986b0b37b1651ef2b1c89959ca2c5a0dfecd119a54a832c498a1ba8c58ec53173589387ef61e23109181670624c4de98487033049483aea039092ae41441a9d05a2d49836734d1d455ee520e0cdd479a941c347a511101548202154120a80ca2d5083af2831221605206322060142bca4046250448b983dc52566e24589d8948c58518aec8963394b967302e371a9c5aa48f5e52632868ce64c313331072c187092644622230130b814818c80142bca4046250512918b0a315d912c41891902907c1ee392b30a72307b8a4acca484e22e1737b08306f22c8366f62c80de564a6f62c60de56384c22260160b794808c4114888a04a2e6f61060de45906cdec5901bcac94dec58c1bcac7098444c0328c1ac107fe60a5302ca2d5083af2834e518358aff98a8118208858839ca2a1db8194367289876e1870643641e516a841d787c42ce517b166ff62f8720b3944c3b724382f32650509869839ca35271820b38e124889205a91060e48a9ca2a35b8a3507b8e5acce5a728a896e4490a606728a856e4c508805441328414178d83dc70d66f0c118148c2c50c3020260f71c159c010041502030a204708183082)
private def tr_211 : List Nat × Nat := ([26,35,44,52,73,82,84], 0xd49070d0120d6a481868819c7286230050ae3941119414527302cb06732938c1059c7152058931437524b2cc504c2505130c124987018162c598174b013ca314581ca24e31283883039c50d0167152060d75038331a19819c8c20dad30c650d618a39a0c38e51a938c1059c702426516a4e0d6e409e518a2c0e51a718969c83053671c728911c8a0e20c0e71517ad0616da11e66707b0a4df1e490c2317b98b4a3ef62222d2916267059480dd5648f32b3945aa383df99e2444ce516a880f7e2498628e681c61b28b9ac48ffb70e3946ca2d49c7ad9c70a4360f50c55e0c50603672835840ffd00c86114302c5ec5a01b6b1130c51cd038c3651735891ff6e1c728d945a938f5b38e1486c1ea18abc18a0c06ce506b081ffa0190c2286058bd8b41b6d62203ccbc1b966286e371a1ac2c58b182e958e8a4e61d9614e358628e6828e7186c5ee62503fbdc39cb398371b8d3ce662f72d0707def3c67818bd8b41b6d79a1ac2c5ec5a07b6ac71188672835840ffcc2518059c60f5205fec6116226707b0a2df0a28f32b3945aa49fdf99e2a92b126286ea49603048181580e7230836b485054367251036b28302694130b30717b16836da01e662f62d00db5e082c421601624c50dd4c0ca49583daa48b3e5265b44ce0b4185baac502094103300728b9ab383fb6ae618a39a05186a8a367152060d75438331a19819c8c20dad30c09099038bd8b4036d02c421601624c50dd4c0c17817a4a20d5cf0c049501449418503501e2e624c3dac238c91c364e59c81dcdc48c723149cc3b2ce68a71ac3147341470d6446b0b162cc3ba5638861a41e90666813032c54c58b316e98962a8ea8c560a2923451672cc50dc611c664e59c81dcdc484b23382d0516eab1435858b16305d2b1c26019c1ec28b7c60a3ccace516a8e4f7e678b15258918b1662dd312c551d828a28d1458882a5391218a90a24a4e0a292340ca2a62918b1662dd262c1895287935260db4d344499220cc8c40ca46253945aa393df0b33b383d8516f932c58a98b1662dd312c551d518ac1451468a2c7609394488e45071060738a0c489101481c8942a41010aa094e0f6285be006290304c58b302e96025180a81cd4614a8a353945aa393df0b33b383d8516f932c58a98b1662dd312ca315828a28d1458e512239141c4181ce28880aa41010aa09062464620652206628eb1406707b142df18aa6a3125451a0304c58b302e9602118888c04c2ce5d24da920e1a0241ad49030d1030924522e26182490261a1301307945cd624ffdb0f0880544132841528b5270eb710c118148c2c50c30041502030a204708183082)
private def tr_212 : List Nat × Nat := ([14,35,50,52,73,84,88], 0x4e2a40c1ae819a19c9ed6243ff4c316495c928c155a4b3905106a74062386910367120c16c9074a0b4145bac8b11c25ee390359b8916244882a5391794818c8a4a2c5a0c2db42310cd8520ef861244cace516a907f7e688533b39458b30bfd98a2444ce24182d98921c8ece4a20edc90e7106b925182ab70e7b8e40d66e24239141c4181ce29092a82912a02ad0628ae54164a0cb5283828f4a28b5073074f12832d4a0e1a3d28a727b5860ffc0de65e929075d3c744a467120c16cc49388362e6b1281fdee1cf71c81acdc488c42c3919bd892077a612924ace4f6b121ffa499130b38b54940fdf9a23250ad0628ae541a9416828b759160a0a8503501c0d32d07149cc1b2d26a2e624e1dad878b10a50eb31413098115475c7282233969a4c40db42126568314572a0d45cd62503fbd2888c4337b1240ef4c248985720a20d4e80d39454806bb344470d22068cc467120c16c90716406505a0a2dd64588e12f71c81acdc48b122441529c8bca40c64524e3943119cb00a14a0e2c5a0c2db42310cd8520ef861244caad0628ae54169ca2d520fefcd10a676728b16617fb31494198a4e60d96934c51d8b9893876b61e894892224910b389060b66248723b392883b72439071060738a6a5070d1e94444050906903ce0f6b125ff83412c527302cb49a924ace507b585ffa458132a0695598a0984a09a602f73549383bf6829c9a61075e69a3394b967306e371a2a8eb8e50c4672ca5855142ce4d5083af2834e4f6b121ffa49a72830c2df20684f033941ed50bfe78a04c48261660e728a880d741448ca2a40c5aec450a6067250c56e4c5110348313392883b70838321a190190732868ce658628e6830e71ca188c19ca8ca14a3dee3903598371119c8ce24182d920e1448ca2d520e2f7e228723b3945481ebb21c19a10cc0cdec4903bd4c345cc48c1b5b872d4362c58c174ac720814281a8388303a0331475871317316706d6c3c26111300b05b8e50c460ce54650ac3147341471cc35cb3983719cd29c65ee6a9270f7ee5435858b16305d2b1cc51d8b98b3836b61e62828580581cb153162cc5ba6259462b051451a28b4e506147be079153c86ca2d520e2f7e478532b39458b30bfd98a0304c58b182e96020ac6b967306e3586538cbdcd524e1efdca86732c314734187060360f51035b40315415e5206322864102a0e20c0e80c58a92c44c58b316e98962a8ea8c560a29234516394694e25c728223396114888a04a2e4a30a5451a8a4e605960ce66261824930e124c88c04c2e26182490261a13013075208085504a4a30a5400a3203098b16605d2604a60150349c6082ce396a4b282d4816eab5495898b9693836b5a6124889205a91060e48a9ca0f6b15ff31508805441328414118148c2c50c30041502030a204708183082)
private def tr_213 : List Nat × Nat := ([22,35,49,56,74,76,84], 0x3d48282b50ca2b351892a28d14c456628261316220abca40462525351892a023119a8c2950c2a4618a4c0e61a718949c6082ce3a690337ad4806eb30415a98b98b3076b5869ca306b13ff4d301ac40c0b17316606d6c0458818b98b3176b896398a9cc25cb3981719cd29c65ee6a902cddca9ee6a0e2cdce29ee6a8a4cdc3394b967302e371a51cc9d455aa41c54ba8f1ca448712f71c80acce4a0f72460cec33c6bd66202f179a1400ce506285be405058a62e62ca1dad8188c1307b16526f2c2435911ac2c5cc5947b5ac709e965148c56724502254111317312306d71044189814838e08390522f735482e6e82c75157b9aa41f3751e339499c35cb398171b8d3580651835891ffcd64668d19ccb0c51cd061c728d49c6082ce3a0f735492f7e19e95eb310178bcd256460d524a4cf92490522f735482e6e82c75157b9aa41f3751e3394b966286e371a8b9693876b5a652c2cdeb5201baad526606726a922d7a698092a048948383dcc5943fd927859460d6243ff48322015071060740681c4c60f72ce0fee0794b0b383d8b517fd5aa9ca0c5a0dfec110a064500339418a16f9015230c52618534c3651835891ffcd1c76298b9893876b61e0358818162e62460dad80a727b16837fb27c46212304c1ec5949bcb09256462e5a4e0dad698517a288194523159d114470d20c4c0a41c7041c728d49c6082ce3a690209959bd68303759824bccc1ee6a925efde9a726a922d7a698891306a925267c92454194148bdcd520b9ba0b3dcd520f9ba8f19ca5cb398171b8d19454c92a53993179b4c40dacd35230c5260730d38c4a4e3041671d34819bd6a403759820ad4c5cc5983b5ac34e5183589ffa6980d6206058b98b3036b6022c40c5cc598bb5c4b354838a9738a328e9cc55cb3981719cd11c648612626e26f16f73545266e19ca5cb398171b8d28e64ea2ad520e2a5d478e52243897b8e40566724271170b8b98b3076b00c0b17316606d6c0458818b98b3176b896538cbdcd520f9bb9515475462b06a925167ca2ca5859bd6a403755aa4cc0ce4d5245af4d3012540912938c105a4114e360520e3828e4148b905106a74160404c1e4182b98022384bdc7202b371211c8a0e20c0e714178d7b9a83873778622028483481cca4aa37351892a0e5197188c5cc5983b5b8d3dc7202b37127b9aa41f3772a11c8b54838a9738a628ec5cc49c3b5b0f298167283143df18a94b0b37ad4806eab54198d0cc0cc3c5260c94935351892a023119a8c2950c282a3260ee3943119cb01a54051202852838b9893876b14c3aa6059ca0c50f7c62a6a907152ea3c33899c94315b8314198d9b4c20dad30c938c1059c719206293064a49a034c80c24060a606a41010aa09054342a02d50830b28308805441328414118148c2c50c33dcd41c19bb410041502030a204708183082)
private def tr_214 : List Nat × Nat := ([28,35,38,52,73,82,88], 0x3dc828aa70282af2883131431ca25ee41c5539c54e2d520dae84419520808550492a0339354936bca4d36a8c4b70c480d3338b50306bad04e5199ca2e62cdfdb8d0a6e6716a902d7662833433924c1b6a618093317312306d6904a70d93dcb51c3fbb95162a4aa3b051491a28b44a462c594174c4b0d6a46b0b162c60ba563a2c5981749814e49206da0c923231032918920815a820c14ea094e49306da49a44c2ce2d40c1aecd13925182ab0c92b149cc0b2d268ce1ae59cc0b8dc69662826131619ccc4c3049261d051491a02291828a28d0a292a2ae49460aad258ce1b38b5061eba61d3945cc59bfb71a14dccdaa30adc98a0cd0ce49206da9864a8cce4d5249af2931924488332310329189208154820215412724a3055619c358628e6830e418ac105202b54163208ce2d520daea0d162a6728b98b2ff712ca495828a48d1458522a229179441898a2a0a2923404523051451a14525455c928c155a4b29c364f72d470feee55041480ad43208ce2d520daea0d162a60a292345168948c58b28ee98960ac6ac385054a1c33433935460ebd30c79959ca293835b99e9ca2e62cdfdb8d0a6e6706b142df26285203283dac50bfe90a4ad4ce4d5249af293192466d51896e189018a40a32a0727b589307fe49a03cc81a64c0c6a3a728d49c6082ce3a2e5a4e0dad69a2c5a0c2db422c4c9cb3901b9ac90a4064f6b1220ffd214c3918b9893876b61e8442ce306b103ff630833433935440ebd30c441991881948c488c428205520808550492a02d52441a79498091290606856830302b01ce24182d98929c1ac20f7c6126a88387143a293987658049949c6082d2088732438d939672077339289860924c086b2235858b1661dd2b1c430d91881948c48640a41f149cc3b2c024ca4e30416904439921c6c9cb3903b99c944c3049260435911ac2c58b30ee958e2186c8c40ca462432059c48305b241c289188b1388b85c5cc48c1b58270d7b907154ee14338949c6082ce38c903162cc0ba4c094c02a41010aa810504646206522064988ce4920eda492148688836706b062df062a7283daa17fd2153924c1b6926a7283dac57fcc5409bd04c48261660e293987658049949c6082d2088732438d93967207733922186c8c40ca462435911902ce0d6107be1070d6162c58c174ac709c45ee41c553b8530e262e62ce0dad87a2c598174981098444c02c16e59cc0b8c138cbdc828aa770a0a0abca20c4c50c53993144acc504c262c230130b0c06c1ea106b68066a8838701106b5431438314150d50789860924098684c04c1daa20e1c0441ad50c50e0c5054360f50835b2830201600dc72822339679441898014480a14a0c4402a2099420a0a06bdc8386a740608c0a461628619ee41c153bc10041502030a204708183082)
private def tr_215 : List Nat × Nat := ([22,35,52,56,74,76,81], 0x9a90605aa15465ea292345163148acc504c262c441999880944c49ea2923404522f51451a1451d455aa41c14ba8f4e3073124fec1388bdcd52059bb8519ca66d520e6d5d468534b393d8b30bfd98a4308ce4f62d06ff588a08333941eb403fd8220c80ca26106ce9064448ce516a907f7e28a2e62cc1dadc68b1531731650ed712d3941ec59bfd81a4bccc1ed52499f3d325624492328a462b39228111338c1cb383fb882140e8a006507b062df2029450af51451a28b1d824e512d520e2a5ce298a3b1731270ed6c3ca605941ec50f7c62a5a92c5cb49c3b5ad3296166f5a900dd56a8b23b283d851ef922c339991862930c38831307a883af0838ef1b37b968383f779e99cc40da60e6167283d8b1ffb31c458d9b967203735921388bdcd40839bb850cc460f51075e1071de35ee6a0e1cdde786733230c52618708e44e31283883039c5460c4907bd05891814838e0a496922b20d9c18b2037959262ca305d2b1d339881b4c4188cdaa41cdaba0d39465ee6a907cddca86f3b283d8316f8f1c780911c8b54838a9738a2a8ebd451468a2cd520e2a5c2a8ebd452468a2c53891148945bd45246808a45ea28a3428a3a8ab54838a9751e19c48c5c0e66718396707f703d28bdac30bfe0117a088988303588182580e2e62cc1dadc6a2e62ca1dae2590c233941ec5a3fd6220c10ce3073161fee01a727b16837fa410667283d8b47fb04416216078b9693876b5a69b9672037306e231731691ed6e1c25a512c8cdeb5205baac5266265148c56724502226718396707f7104281d941ec18b7c80a83d441d7841c778d9bdcb41cdfbbcf29c666e5a90707eee5537ad4836eaa3538c1cc487fb9a619ccc8c3149861c760911c89c625aa41c54b9c5314762e624e1dad8794c0b3941ec5abfd62a820ca20167283d6a47fb04415a90ac6ac38e6167252060d7663a67310369883119b54839b5741a1cc2ce3073163fee639ca32670d8b98b3076b71a7b9aa41f3772a6ac6cdee6ad07fddab86f3b283d8316f8f1d230c5261871e024472271896a907152e714551d7a8a28d145a25131731650ed712ca5859ca0f5a91fead50608651835890ffd00d03999c60e59c1fdc0f4a306b123ff9a380d6206090302ce3073160fed8085103289841b3a228120b206140d4077a8a48d01148bd45146851415152877b9a83873706f3b07a883af1e38880a120d2073400ce507b166ff60680f320785783034cb419ca35271820b38e3240c5260c9493403090182981b8e5044672d1731650ed602256718396707f7104281d1400ca0f60c5be4051d8262e624e1dad8794c0b283d8a1ef8c54a5859bd6a403755aa20c4c1ea20ebc20e0bc685e05ed28835b3c301a55aa41c14bb41354838a9738a2a8ebd451468a2ce3943119cb00a24050a506a41010aa09054342a02d50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_216 : List Nat × Nat := ([26,35,38,44,81,84,88], 0x4e507b585ff83ccace516a8e4f7e6798a3ae62d2706d6c3d3941ed62bfe62a4c8ac92067283dac4ffd24c09bd9c58b303799821300c18618aec60a1c8ece506187be48740e44903307b545267d02466959b5261db4d3467917986bd683985b3bcd4a28302d5902328a94e656628261316928c2951468893244192184c4c404a262527b589307fe0124a0499839281832f482434cca2f5a0e6fdd0686732c31473418728c560a29075e28b4e516a907f7da898a3b39418a26f8c5478119c5a72035b3929386ca2f72d07fde4e8723b392883b724396a1b39416a40bfd5aa2cd096674b313361483be2658717b389060b66239cc5a4e1dad879641a358562ca305d2b1d38b4e406b6166767162cc5de6659062af72d0736ce83437199c58b30f7930e22c68ce467120c16c90740e6672830c2df2069f11b28bdcb41ff78be1c9c8e4767283062df243a72830a3df03c8a9e436517ad0737ef23c38bd9c58b30f7988e22c6cd8520ef820e7186bdcb41cdb3b8d15064a73338b1662ef262c299598b839281832f70e93dac4983ff086999ca2d520fefb51154760a29075e28b1e044e41b38b4e406b672459a12ccece2c598bbcccb194358628e6830e418abd683985b3a0d40e660f624c2dba068723b3941ac48ffe90e04928126520c0c12c07369881b68434ca0c45eb41cc2d9d0686732c31473418728c560a29075e28b4e516a907f7da88f022720d9ca2d51c9ef9c931475cc5a4e1dad8794b0b39416a40bfd5aa2cd0966767283dac2ffd32c391d9c94315b921c150d9c9aa2075e506134ace507b542ff9a2a7283dac57fcc5499159ca0f6b13ff493026f413120985983828a41d781e0467169cc4d6ce49641ac59460ba56384c0338358918bfe60a2cce966267162cc5de6659062a83117ad0730b6741a32868ce666d49876d187292652a2b07b549167ca4c06990344b41824165152016ac81194064a30a5451a03cc80c24c0e0828c156a0b1ca352838c5479c741e918aae78e928c29501a8c8cc267162cc3de4c394b1b392883b71438321b3935440ebd20c05059454805aaa049901839281832f4829ca0b5205fead5166860828c156a0b4e507b585ffa6584d2b3941ed50bfe68a4c8ace507b589ffa498137a098904c2ce24182d9982144689c34451a220d18b830c315d8446267130c16cc47018267162cc0de580833033935440ebd30c09059450605ab204430989880944c48ca0b28a906b5546830321419098684c04c1d0c22860583dcc5a51f7b1141ee62d25fbd2588b4a45898aca405e2b24289529c488a45e51062628a820a3055a05054251a50ee3941119cb3ca20c4c00a24050a50707b928165ee14180183d220d5d00d07b9283e5f03c44a12244b5240c3492482059454825aa82528a902b562284402a2099420a0a06bdc8386a740608c0a461628619ee41c153bc10041502030a204708183082)
private def tr_217 : List Nat × Nat := ([22,37,42,56,76,81,82], 0x720a2894220a90a260520e382927b0c50dd424c56716a4c1d792688f33383d8526f4f2486114302ca3073168ff5888304338c1ed487fe8060442ca3073160ff6209ac0206999c9aa203576829c8e605a6604439999881948c49040a8388303a0310e26723901699c94a3073160ff40c40ce307b521ffa2182c03383d890ef4c0d28316406f209645cb418572ac5218462e62d06db58886e3328c1cc50ffd70e0b14bd86286ea60623cc91066723989699890643672398369c8341e920eba79219cc8cc562618a4c30e38c4a4e3041671c24911240ce2d4883af24502216518398b07fb105162d061eda096362e62d02db56288c43383d8526f4c2467917b1261dd4f35130c5260c515264a61ab31413098b1106646202513128bd8918b6e24f133941ec5a7fb93e52d2ce2d5245af293112260f49075d24919e45ec3143753cd164967259cc5dce45a5152062d7642a723989699890643672398369c830ce64662b130c5261870ce54e312938c1059c7458b4187b68258d89862930629c61b28c1cc50ffd70e8b98b41b6d71a8b98b40b6d58a2310ce0f6149bd3090643672390369c8319e4488333310329189458b4187b68e30d8b98b41b6d71a820cce5062d26fee06a518398b1ffae1c258d8bd8918b6e18a93c4ce507b169fee4f8b24a590d92ca405e322d28b98a40bfd90a12c8c5cc5a05b6ac5118863062883df1848312240e76297b1693876b61e7b1260dd4f3528c1cb403fd8220c40ce2d4883af44329696716a922d79498093204894833038bd8918b6e24f133941ec5a7fb93e52d2ce2d5245af293112260f49075d24919e45ec3143753cd164967259cc5dce45a5152062d7642a723989699890643672398369c830ce64662b130c5261870ce54e312938c1059c715204a0c0c1206056039c9aa3935751e11c8a0e20c0e714f618a1ba8498abd89306ea49a23ccc1e920eba7921248ce2d4883af24502216518396807fb105331032918921816518398b47fac4418214102a03c038262660e518398a1ffa19c35cb418172b8d40c06707b0c5dea0688f3244199c8e625a6624190d9c8e60da720c3399198ac4c3149861c718949c6082ce38490338c1ed48bfe48a23c4ce0f6149bd3c90262672390169cc108e45071060738a4308b10162e62d00db5888310338c1ed487fe8860b1485806707b121de981810120805803720a2894220a90a24a4dc828a2500512e4141129410d05503c732a51f33103290331189862930c388312320520f91880944118888c04c2e4a41816a8441991880944c482a3213013077a4a18a925a4b290178835919418b28f7958e0c8a8643672390369c830c8160520e3820e11c8a0e20c0e71482912a02b905044a82c128d0940943a904042a824a5859396a403755aa0a8685405aa106165069c60f6b13ff3594e0f6247bd4c708805441328414118148c2c50c30041502030a204708183082)
private def tr_218 : List Nat × Nat := ([26,35,44,52,76,81,82], 0x38e50c4600a15c728223282828a48d01148c1451468514d39060a6c11c6bca31458314728911c8a0e20c0e715391cc1b4c21ccce47206d33921c82ca2a40c1aec87194358628e6830e518ac948302d551a9416a41b7501033282d4806eb004351989862930c396313183d6a40bfd58a1ad4ca2a40c1aea87064367272ce1dce4186b0ac59460ba563a6a30836b035191a82ca2a40c1aea870643672398369c830ce65271820b38e945481835d16a1b183d6a40bfd5aa0c86ce4e59c3b9c830d6246b0b17b16306dab1c17817a4a20d5cf0c0495483618a39a0c39e518a2c18a018a80a24a0e5152060d745a86c60f5a902ff56a8321b3939670ee720c35891ac2c5eb40c1b6ac719e062f6185763cd45ec18aec18a0304b019818503501dcb314371847199c9cd61c9fdb8909876307b58917fcc14082594168303758021c0cc1ea20ebc80e33c8c5eb4185b6bcd0d6246b0b17b16306dab1c938c105a4108e44471a83883039c521845880b17b16806dac4416019b5892877a606524ace2d5245af293194358628e6830e794628b0628132a06950144acc504c2504a3159290605aaa3537819c60f6a85ff4df34c040d12d0712858a4c20d9d10d36a4c1b69a688932441999881948c49a720c14d826819c5a91075e68a2442ce516a8e4f7e248471af28c5160c51ca24472283883039c51101481de518a2c0e512718941c4181ce28880b331032910324e3041671c648191880944c092623149841b39268110b106a41010aa092cc504c228c554603351841b59469450205055039290605aa1106548202154120a80c1ed51039f2830e0160f29075e40715464c522c31473418b19e44c40b231012898919e162f6187763cd04c34260260e589d8bd851dd912cd39060a6c1340c60f6b122ff9a28ec133939ac393fb61e3388b966286e371a0412ca307ad00ff6008327b3939670ee720c35858bd8b1836d58e11c8a0e20c0e71486116202c5ec5a01b6b110580589314375303062062930836744305e05e92883573c3012540512b31413094128c564a41816aa8d11264883323101289894526106ce0110b28a90306bb104190d9c8e60da720c439999881948c49040a140d41c4181d0188712d39060a6ce48cd0336a4c1b69a680932606a41010aa092cc504c228c554603351841b59469450205055039290605aa1106548202154120a8c854060f6a881cf9418700b07a883af2038cf22620591880944c48cf0b17b0c3bb1e68261a130130749c6082d208aa1a538d19429479547545ce5da920e1a4929988194819888cc162618a4c30e20c48c81483da920e1a0241ad49030d1030924522e462025104622230130b1100a882650828230291858a18604c4ce4e59c1b9cc10041502030a204708183082)
private def tr_219 : List Nat × Nat := ([22,41,44,52,74,81,82], 0x3dc8282ad0682af72060ab5038cf02f618a2bb1e680612b31413098124c55c9394155a4b0ce55c51822928e0304b98b282e96029b1252077a1092b28b528383df4a25a0c515ca82cb20583dcc5949feac919e45ec3145763cd0a496505a902dd64292b1338b5220ebc91448a1894892226716a924d7a248b15258818b0c50dd512c861183dcc5a91feb11018240c0ae62c60ba580a2e62d23dad6982b52158d59cc50dc6b0c76299ca2c59cdfdb0f19ca4ce22e62cc5ba5c68ca4aa399518ac948302d551a324891064861323101289893dc941c1978679d9c8e625a673464a14188ca0b520dbaa0d256a62e62d25dad6992a32a4956a9241d3ca4cf618a2bb1e68103307b948067b00417298b9672876b7061248c5ec48c5b72451d8262e62ce5dad878112a08898b9891836b8821ac2b98b182e958e6a9241d3c09245aa48c54f2452d496505a900dd56aa505a906dd44ad4a5465aa49074f29319244883333103291894e2d5249af0b5259416a41b755aa4448c5ee5a0e0fbe289283284917b9283832f4a233ce9d465673143719cd4a0b5205ba899094ac4c5ec48c5b7245122267149076d44921245ee4a0e0cbd289131b3935070eaf344679d9c8e60da67353945270eb724c39059398b20f7990e0ad4856442b1ab0e40e08198037b0c515d8f35172d2706d6b4c58a92c40c586286ea89603048181580cad1b069441ad9a584e22f720a2ab5c28700b07a862af20390c22f731682edac443415794628b0a384722718941c4181ce29041a34057b903055a81cd52483a782b46c1a5106b66965a92c1ee62d48ff56a82e52e49ca1aadc1a2e62d25dad69a2c494775147212562f731281fde9440805941cc5a01fec013dcc5a0bb6a0b058862c3143753032c8364e62c80de5648914338a481b6a248ce22649199881948c49040a140d41c4181d018ec52c3898b98b3976b61e044ac5cc48c1b5c41398b182e958e130889805ec31457630501e65e0dcc598b74b8d00c540612606099504c4ce4d5101abcc128e55aa41c14ba8f49cc5949bc899159ca293835b92612c8bdcc5945b6ac5018262e62460dad80a6e133945cb383fb9ba8948962062e59ca1dae258ec2339458b39bfb61e21ccce47202d339214c0cdaa30ad698a034cc948302d5302728c99c45cc598b74b8d24c55c9394355a4b29c160f72903cf5ca94b0b282d4806eab5538a481b6a248c92244192184ccc40ca462482050a06a0e20c0e80ca3956a907152ea3c338983d431578314180d0c00c1a5106b6806034ab41941c1451468a2d172ce506d60a254510317b12316dd1145489724e5055692c339528c4b8a3045251c06097316505d2c04228128b49c6082ce3a505a0c0dd44c0ca60060f6a922cfa098ca4b2520c0b554688833231012898924c040912907149832524d4948302d508833231012898905464260260f051491a02291828a28d0a282a2a50ea41010aa09054342a02d50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_220 : List Nat × Nat := ([22,35,44,49,74,84,88], 0x20a41415a86515928c4951468a622b31413098b110560520231292928c4950728cb8c462e62cc1dadc6a0e390159b8941cd520f9bb9508e45aa41c54b9c5314762e624e1dad8794c0b393d8a1ef8c54a5859416a403755aa4c80a4e30416904538d794628b0a388313392883b7083a728bd891ffd24d251892a02311928c2950c2a0e6a8a4cdc3948c1c7202b33923a8ac1cd520f9ba8f19ca4ce2317316606d6e34e59cc0b8c29ccc5cc598bb598b11c660e390159b8908e45071060738a941ec5a0bfe934159ca0f62d1fecd10588501e2e62ca1dad81a7283d8b2ffb32c39158b1251dd451c089588399883960c49a61ad52483a79a3a7062c60de43406b166182e930e22c6ce0c5901bcac9098462f62462db9828831241f17316306d619c358b30c174987116367062c80de56490c233941ec5a3fd6222cd0c1cd520b9ba0b1d4560e6a907cdd478ce5317316606d6e353941ec597fd9961c8abca3145851c41899c5241db441c28911440c45c9a6106d669a839aa40b370ce52e59cc0b8dc684733073507166e714680930b839aa293370ce52e59cc0b8dc69473275156a907152ea3c729121c4c1c7202b33921388b85ce0c5981bcc0d49a6106d606d32330999883960c39c623073545266ee24220d794628b062a451b27b14516f922c8291839aa417374163b149d4560e6a907cdd478ce531731660ed6e3538bdac48ffe68e8b9893876b61e0358818240c0ac06652551b8b98b3076b00c0b17316606d6c0458818b98b3176b896398ab967302e339a538cc1ee6a928efdca8d04b059880bc6068ca4b251892a28d25644894293114938b9693876b5a6928c49501188c94614a861495199ca2d5275e5260492a4e30416904238d8bd8918b6e18a2444ce516a89af449162a6505a905dd545a2c49437544b4d0567283d8b2ffb32c09159416a403759023b04b54838a9738a628ec5cc49c3b5b0f298167283d8b57fac553941eb523fd9a20ad4ac3c9a6106d606d3338bdac48ffe68e0358ce0c5981bcb01260660f73549477f04c54a1839aa417374163394b967302e371a3292c94614a8a3433991984b0c51cd061c75156a907152ea3c3389794628b0628e51a938c1059c724c54a90292f21f073545266e19c466620e583126986b54920e9e68e934c20dacd348291839aa417374163394b967302e371a51cc9d455aa41c54ba8f0ce24441af28c5160c51ca35271820b38e3292c94614a8a34930912488920522e2e62cc0dac538cc1cd520f9bb9531476727b142df18a8ec1317316706d6c3cd6019c5ed6247ff35919a366620e5830e928c4951469262338a483b69249071060738a220284836728b481d78818512228819ca2d1075e88a9ca2d3075e69a04c48261660e4a312541ca32e3118b98b3076b71a838e40566e250735483e6ee5423916a907152e714c51d8b9893876b61e5302ce4f6287be31529616505a900dd56a8321a19019078a4c192926a4a3125404623251852a18505464c1dc728623396034a80a24050a5071731660ed629c660e6a907cddca98a3b1731270ed6c3ca6059c9ec50f7c62a52c2ca0b5201baad5064343203269841b5a41a4a30a5451a034c80c24060a606a41010aa09054342a02d50830b28308805441328414118148c2c50c341cd41c19bb410041502030a204708183082)
private def tr_221 : List Nat × Nat := ([26,35,49,56,70,76,84], 0xe3943118028571ca088ca0a0f734e0cec0c00c1cd49c39dc034e516a4daf0269989841918c29460b38a841b5941949333945aa4ebca4c39859ca0d6247ff4c73d4828ab50882b37ad0406ea824378983d8b28f7978e12c8896362e5a0e2d9d628e51a338969c83053671c6515598a0984c588e12f71c80acdc48a722f2901189493d4828ab50882b37ad0406ea8246515618a39a0c586f1307b1651ef2f1c259112c6c5cb41c5b3ac511c25ee390159b8914e460520e3829239468ce25271820b38e7b9a93873b0cf4a67859bd683037579a0a0cc5cb41c3b3a030d6158b30c174ac7450730ac7028328388303a0310e25a720c14d9c914e360520e3828e9148ca2c4945b748b0182580c092a90608952839c8c41db922503999ca0c30f7c81a94526159c934220d91862930628331a19819c5420dad30c65050986c4c20c8c60d3945a61ebc066367150836b4c30d416516a923d79438ca4b28a4c3b39268461b28a462b38629ea41415a86515598a0984c58882af2901189493166182e904c0339418316f8c1468099ca0c30f7c81a52c6a8c367250c56e287066367150836b4c33dca41c19b8672972ce605c6e343399618a39a0c38aa3aa3157a905156aa2c67897acc405e2f3425918b96828b6758a220ac0a41c70524728d69c83053671d120d9c4c40dad12439859c94315b931c150d50762cc305d2098067283062df1828d0133941861ef9034a58d9c94315b8a1c198d9c5420dad30c65050986983cdeb5201baad53dca41c19b8672972ce605c6e343399618a39a0c38aa3aa3157a905156aa2c67897acc405e2f3425918b96828b6758a220ac0a41c70525120d9c4c40dad124728d49c6082ce39460b38a841b5941a690209859839ca0c18b7c0331b38a841b5a6196a0b37ad4806eab54460983d8b293796124cc0a4e30416904538d814838e0a390522f520a2ad5058cf12f59880bc5e68ea2af72907066ea3c672972ce605c6e34780911cca0e20c0e71415918b9683876758622028483481c112a506a41010aa094deb520bba805159bd68283752823ccace2a41c5abccf314758712f7358b383fb61e9c1ec5a89feb15110566f5a904dd504a0f62ca4de4a484d5a25919ca0b5205feac51a0864830c166a0d050362e5a0e1d9d0186b52358562cc305d2b1c26111300ce5060c5be3051a02672830c3df2069461b392862b71438331a19819c5420dad30c05055039bd68203750330338a841b5a6180a0aa41010aa8115045ea41455aa0b194558628e68316814838e0a486f1307b1651ef2f1c259112c6c5cb41c5b3ac51ca346712d39060a6ce38461a220d18b8b9893883f7806057b9ac59c1fdb01118748c1307b16526f2c2426ad12c8c5cb41c5b3ac51ca44871272711f07b9a4067646006728c1ac37fd184781972ce605c673427191388b8589a64c2e69e07ce5e6a3125451a94526159c11265a92061a4923102c4c20c8c60c43093136a4838680906b5240c3440c249148b794808c4114888a04a2da920e1a0241ad49030d10309246514883672450241640e26106460061203053031340ce516a85af34508805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_222 : List Nat × Nat := ([26,38,50,52,73,76,81], 0x128a0c0b341a0cca28182cd40e0c80c9cc4883b748311225a920e1a4923106ccc404a2625130c124987018240c0b162cc0ba580a2f6b1270ff629875ee520e1cdd4786f4307b5441e7cf1cb50d9c16a403755aa6280ca0e6b142ff98a9641b162ca3ba56380c1206058b16505d2c04628d8b1662dd262ca8959ca2a41b5d8aa4a8cc527306cb49a0344ce2d3901adb414deb3901b9ac942216728c16807fb18428bd1448ca2830acd88a1a0c8ce664618a4c30e11c89c625071060738a1a02ca28182cd40e939892876e10c0b28b98b4a3ef622245cce24182d98923c8ace516a907f7e478c943149cc1b2d2686732c31473418715a85062b382d0506ea82d08859ca305a91fec6111696705a904dd56486b5307b5441e7ca1c298d13c6ca2818acd18a0a088503507106074062a8e9ca34a71337ace506e672c29959ca2a40b5d98a94506159a834f6a4a1ae9a59a920e1a4920906bca40c6440c58891148b8a20c4c51538b4e60eb60e6167120c16ccc701a667169c80d6da08512328a062b36228c81b39454836ba83495198a4e60d96934b20d9bd672037359219ccc8c3149861c239138c4a0e20c0e714c314734073153986cdeb3983b99cd21e66728a906d750692a33249841b392688912d49070d249388364e624a3db9c38f22b3945aa387df91e83dc8283377a22a8eb907282a7396618a39a0398a9cc367169cc1d6ce690d333945aa41fdf6a22a8eb90728aa73968944ca2941c5a7c4512476728a8c4d76448871338b4e406b6724e891945cc5983f7c5d41ed51079f0b50d9c1ee5a91fbad519e84cf1b37ace60ee6f3439b99398928f6e70e3c8ace516a907f7e478cd4338b4e60eb6d35389060b66638aa3ae41ca2a9ce58e41a43899c5a72035b39289448a2465140c566c450ce664618a4c30e9418520f7c0f22a79119452838b4f91e9bd67203733924ac8ca2e62d28fbd6984c2328b16616dac1448b98948922267120c16cc49390728aa739699448a636705a902dd66286b5307b5441e7ca1c278d1ac48ce24441a31616216073250ce51520daea0d254652623249841b392688912d49030d2494105202b5028221291207038cb81b90728aa726513382d4816eb31435a983daa20f3e50e31cab0c51cd062c278d1ac48ce24441b230c5260c51cc367169cc1d6ce680d32d0659859c168283759960a0a8503501cb10a128d2872c54c58b282e98961ac2c58b182e958e6a4838680906b5240c3440c2491939891076e48a03048181580c120b206938c1059c7458b28ee914b1aa28d83daa20f3e50e43c6bdca41c39bbd1314762f6b1270ff6c3d2839ac50bfe62a0344ce2d3901adb410a2f4512328b16616db11445899bd67203735928442ce5182d00ff63080c1206058b16505d2c04a8959ca2a4035d8aa11c8a0e20c0e714820d1a02ca28182cd40e0c80c926106ce9069c16a403755aa520808550492a0204990244a41a9255ee6a921cf9498301b07b941ada019e72901598239511c8a0e20c0e714440552080855049e5206322061148b8a20c4c514a2850a80a83c1ee506b60aa0b07b8a1ad8a18100b00603090182981b8a20c4c00a24050a50707b945ad945a0f72895b38909e060f72855b3c508805441328414118148c2c50c30041502030a204708183082)
private def tr_223 : List Nat × Nat := ([26,37,38,50,73,84,88], 0x13941ac513fe02c521611941ed6243ff30316496507b9672fef22c391d69c83053671d06a4a1ae92584d2a268183da91073e68a1c82ce4a20edc90e0a86c1ea106b65060404c0e5202b38022244b5241c34924120d814818c8818472a229179441898a2a6d49876d05499618a39a0c5a061b283dac307fe81a7a4a3155c92c728981ca4056672c478d941ed6103ff3c90c8166c29077c1070a0060f6a441cfa0280d3206899c5a91835b68238c4a4e3041671d2481941ed6243ff49302416728b98b07fb20444899c1ac4937a4924308a0a4548202154128b98b4036d6223280c94614a8a3407990184c58b302e93027ad073076706f32f49462ab9e388912d49030d24938815ca29015ab891925629398365a4d19454a8325399598a0984c5a261824930e9c1ac49b7a0703336a4c3b68c39493307b5490e7ca4d38358936f40e0666d49876d18729265aa48c54f2930543541c8912d49030d2494e0d624dbd03819618a39a0c39493307b5490e7ca4ca3152a82b945202b55160b8890381a640d1338b52306b6d0517310316da42226718316937f718507a8a2ada0294b4a951583dcd524fdfa9311c960e51c80cddc488c433618a4be1849a92061a49219888c815a720c14d9074e0c498bbd24b49cb5201baad526406507b5890ffd24c39059c94315b921c67353340ce0d624dbd34d1e626716a4e3d6e6787032650d31c6b0c51cd061d040d83dca41f37822328e9cc56293983659cd0126520cc0e072901599cb20a4548202154128a4e605960ce65271820b38e89860924c394932a48183daa4873e52651808141540e4a30a5451a7ad073076706f32f49462ab9e38c92a64898a4e60d969345419598a0984c5a261824930e11cc88c04c2e0f51495b08291520808550482a2a150183d440d6ca0c37917a4a3155cf1c44896a481869248640b389060b6483851231730a316db1152495941ed6243ff49316416728b98b2ffb22c189588781ca4056608e5445225173945cc597fd0512b17316816db11446219c1ac2937a6121ac4c5cb40c1b6ac726456706b125de92584d2b07b5220e7cd15283dac487fe92683d45156c514829152080855048720b392883b724382a2a150d0a80c1ea106b65068206c1ee52059bc1111225a920e1a4921c048883462e507b5890ffc16494b20b3941aa293fe9169c1ac4977a496134ac1ed48839f34511225a92061a4927102b945202b571283d45156c5148291520808550482a2a150183d420d6ca0c08098030304b01ce5173166ff5c68337219959c1ac4877a9869b0c525f00cc466c29077c1071e656716a4e3d6e678c71ac3147341871cc56072901599cb4527306cb39a2c42c58b282e98961400c1ea106b680a524cc1ed52439f29331416728358a27fcc5486114148a904042a82517316806dac446501928c29514680613162cc0ba4c082c02c0f283dac507fe0ec53162d271ed6c3d238d1c82ce5173163ff64394b4b07b5490e7ca4cb505941ee5a91fbad54a0f72d07fde47a0f72907cdd4787043172d0306da81c19b99c1ac4877a9860302c58b182e96020ac6ac3ce5173166ff40cdcce0d6243bd4c3018162c598174b0105c64260260e170d7b9070d4ee0c54050946943ce4a18adc16a1b272d4806eab54190d0c80ce507b541ffa41a2c58c174ac7406260f50835b405314167283dac57fcc546501928c29514680613162cc0ba4c082c033835890ef4c0c09bd04c48261660dc82822541679441898014480a14a0e706b123dea0384722f720e2a9ce284402a2099420a08c0a461628619ee41c153bc10041502030a204708183082)
private def tr_224 : List Nat × Nat := ([22,37,41,50,74,84,88], 0xe414512844152144c0a40c64525269841b582b4cc1aa292b6696328ac94614a8a34430999883960c48a61ab31413098b3ca3045251d362cc406f209645ee62ca2db5629e62247899bd84183797927b16605d2f3486117b98b4036d622839a72873706d2a33957b1651dd251cd58d6a923153cd1d273568383f76ae1c8e9c625271820b38e72cc515ca0d6262f59c60dad638471a33099c5a918b5e18a698a99a36728b4c4d79a686e33331072c18724c467149076d2493a2460e6a880cddc4a0d51495b34b45456728b542d7a2a8f31338c1eb383fb99e618a39a0698ab4c364d30836b34d49cb3101ba917119ca2d3135e8921b8c8da666620e5830e1188985896464e6ad020feeb1436ad7b1651dd2b1cd28d6a923153cd1ce598a2b94418ab968302e541a1b8c8cc266620e5830e4988b54920e9e4925b46c9cd5a041fddab86b1317ace306d6b1c238d18b834a20d6cd2c08098038bdcb41c1f7c5d162862c49437544b0125520d6a4b272d4806eab55251892a02311928c2950c292a32d52462a794996d1af62ca3ba5638e51b283967287f7396941cd59c3fbb570e474e312938c1059c749204122b2073945aa16bc162a67183d8b2ff712c79953cc4ce307ace0fee6785003069441ada02a0e69ca1cdce5a0d51495b28b01a55a0e2c314375093158b1250dd492c08958830302b01941c1cd39439b8369519cabd8b28ee928e6ac6ca0e6ace1fddab9aa48c54f3470e474e312938c1059c7194964a30a5451a324080c24c0e516a441d7a49a0e69ca1cdc1b4a8ce55ec5947749473563650735670feed5cd52483a79a38723a938c1059c7194964a30a5451a4984892444902916f72060ab5c3a081b0735070e6f0450734e5266e28e560d51495b28b01a560e6a0e0cdda09e518229282839aa41f3751e1400c1cd52059bc050e085051af72060ab50382e22170d7074148b905144a82d269841b582b4c94c2566282613164980a4e30416905238d941cb3943fbc8f41cd39439bb4b0dc15ee40c156b870e454a81af28c1149473905044a82c23951140945b905144a00a25c8282252821a0abdc8182ad40e0b86c1cd39439bb830da55aa48c54f347194964a3125451a7988bd8b316e979a498abd27286ab49623c2cdeb20c1bcbc90ce54e312938c1059c749206516a441d7a49a4e5a900dd64096913272d4816eab14f62ca3ba4a382b5215910ac6ac3b96628ae506b1317ace306d6b1c0289598a0984a09062ae5a0c0b950686e32f72060ab5c392602938c105a41410360e6a902cde0887012238d1984b54918a9e18a7b98b4176d4162310ce306189bd30919a36728b4c4d79a687033331072c187194964a3125451a4988912267149076d2490a244510311717b1672ed64ce567183d8b2ff732c08958bd8b3836b8829c60f624ffdccf3d8b282e9282130e8980582e293064a49a928c49500a8c84c44c1c720b392883b72438472283883039c511014241a40ef28c1148128d0940943b54918a9e0ad1b361483be0a396312f7316516dab1447899c60f62c9fdbc941aa292b66964ac8ce2920eda4928a8ace516a89af4550a246728b441d7a2296a4b272d4806eab5499010244c5ec48c1b5a414e516a43af4931d8262f62ce0dad878720b392883b72438241b02903191033d8b182e958e41c4181ce290c22c4057b98b4036d6222c40ce307b165fee2590522e414512a0b02654051202857b16505d250416019c60c4877a60604c48261660d48202154120a8685405aa106165069c60f62d3fdad34e306247bd40708805441328414118148c2c50c30041502030a204708183082)
private def tr_225 : List Nat × Nat := ([22,35,44,50,76,81,88], 0x45ec58c1b68178183da91073e7862244ce0c4907bd249422067183d891ffd184880d839a8387378221a02c5eb40c5b6a07116267262c80de56482b1b2839670ee6b0c39059c88305b321c29819c54315b931426111300c5ec18aec60a83da92073e0ef23071c81acce484e230734e20e6ee14820541c4181d0186712938c1059c709244490307b5220e7c91507b9a9387bf79e9b0a41df01e656728398b3ff733c29b99c60f6a85ff4c5023062f5a060db620a0e69c41cddc290c2317b1681edac44e3941119cb04a342503029031914320814281a8388303a0329875aa41c54ba8f0ce25271820b38e62ca305d204a34250302903191432c8167262c80de56490c2317b1681edac45040d9c60f6247ff407023062f62c60db620a5072ce4dcc0ac8c1c7206b32063388b967302e371a29ccacc504c262d23101289894e0c4947bd124959146c965202f191612c8ce5162cc2ff562a50731270ff724c79953cc4ce5062ce6fee6794c3aa3996a907052ea3d17b968383ef0cf3b28396736e6734a7199396a41c1fbb953147650731270ff6c3c592592ca405e322c25918bd8b40b6d58a2310cd8520ef86129c18928f7a496245cc1c7206b37120cca84a3605206322869396a41c1fb8c51d9ca0c59cdfdb0f19ca65072ce6dcdc69e73317b968383ef79e245cca0e59c9b9b890564481c533b38bdac48bfe98a0358b41c94830ad551a1a0cce0c4987bd187220362f5a060db503a6c29077c019950946c0a40c6450cb2059c98b313795924188c94830ad541a3a8cce5062ce6fece68533b38c1ed50bfe98a4308c5ec5a07b6b1129875aa41c14ba8f31a067183dac4ffcd65040d9c60f6247ff4070230620e70624c1dea618103204993032c4ec5ec28aec8963944b8e5044672ce59cc0b8c238cc8c404a262503019ca0c59cdfdc0d3ce662f72d0707def3c599d9c18928f7a996530eb5483829751e694695a060d28835b34b41ed51079f347220362f5a060db5038b13a58818bd8515d912c48b9941cb393737120bc885646052063220671ca188ce58092a02890142941c5ec30aec79a0304b0188e45071060738a839a83873782272ce605c611c6646202513128180ce5062ce6fee069e73317b98b49fef79e22d2ce5062ce4fed64a7062481de92489173071c81acdc4847230734e20e6e71537099ca0e62cffdcdd16674b30b361483be265a7183daa17fd314a61d6a907052ea3cc6819c60f6b13ff359023062f5a060db620a2f6185763cd018258b28c174b01218462f62d03db5888b13b17b0a3bb2259c728223396094684a06052063228641028503501c091290615a90ac6ca0e59c3b9ac30e424720b391060b6643a2f62d02db42310918267062481de98486b1317ad0306dab1c82050a06a0e20c0e80c338949c6082ce38492224819c5a91075e48a8440ce307b542ffa308131209859838bd851dd806254251b02903191434481621e7220c16c8590d941cb31773916040cce4c5981bc9810a6067183daa17fd31408c18bd8b1836d882238cca0e59c9b9b8910c567262cc4de4c484b22258d8bd6828b6d58a1308898062f61457630514e45c7286233961942c5ec28eec28e244a910548512526f0f07b5240e7c1de460e3903599c909c460e69c41cddc29040a8388303a030ce25271820b38e1248892060f6a441cf922a0f735270f7ef3c078578318b9c5441db912517ad0316da116348b1339316626f2b24331189862930c384c2317b062bb1828881a418920f91880944118888c04c2e7151876e015190986983a904042a824a6059c5ec50f7c62a0a8685405aa106165061100a882650828230291858a1860404ca0e59c1b9c010041502030a204708183082)
private def tr_226 : List Nat × Nat := ([26,37,41,56,70,82,84], 0x2716a862d785a86cdcb5209baad5310460f62ca4de58492522d49030d249122346e22320583c83057241d17918bdcc5943f7c5f096462e59441d9d62a0d49475d24b1ca362e59ca1d9ce5a6f0b383dcc583fd9be034a81a260f6a460ceda09271820b38e5240c1ee52019ea8119ea5ec598174bcd3dc8182ad70e0c10850362e5a0e1d9d0186b0af62c60ba5639ee62d00db5888112a02897b16505d250523103290231189841918c2a0f735472f7e19476473101699cd0a0760f728a2cf6028cf52f3117b1661dd2f34158d8b967287675861c4ace2d48c5af44738e5106a738a0344c1ed48c19db410ce55271820b38e5240b945202b550261c8c5ee62d07fbd8788c43372d0406ea82497118bdcc4883f7b9316696728354527fd32c25917b98b28b6d58a245e91e260f29015cbc94a0d6149bd30919cd5cb418172b8d24a46506b125de9258cd2a65152a0cacc504c262c3915794608a4a3a0f735472f7e19cd66e59880dd5c68ca3b239880b4ce68503b07b945167b01425917b98b28b6d58a798891e260f728a4cf5e48cf52f62cc3ba5e68472283883039c50ce55ec594774947056362e5a0e1d9d61a2e59ca1d9c19cac0a41c7051d120d9c5aa18b5e88e5a868d615ec598774ac729e660f72900cf5ea8304280f372d4806eab5538b54316bc2d436728b96a47eeb54488d814838e08387272f72060ab5c38281b172d070ece80c35857b1651dd2b1c59219146ca2d628a1ffa4580c52a0606950344c1ed48c19db4125c45ee4a0e0cbdc99271820b38e4a8a95285252254818b1251076e496044a941ce0f72d00ff40c10c5cb41c3b3a030d615ec598774ac7066f42f32f0f28358936f4d341819098698391225a92061a49283da91833b0ad025481598a0984a09a62b3945a936bcd3459a57a4e50d5692d33959c1cc5949feccb4a0d6149bd34b218462f731020fdec45393967203f799e1c9cbdc8182ad70e11c8a0e20c0e71439152a06bd8b28ee928e0ac6c5cb41c3b3ac320a44880b372d0406ea82497118bdcc4883f7b9309645ee62ca2db5628917a478923c2c1e4182b97922244b5241c34924120d207720a289505a71520e2d5c2cce94e262e59ca1d9ce586b0af62cc3ba56394f3307b945067af54c51d8bdcc5a0ff7b0f1188548202154126280ca2d628a1ff98a8712b149862b3a23a728354527fd32c48bd83ca40572f2528358526f4c245489941ac4977a496334aca0d624dbd34d060662610646306328a94c34a612b31413098b3ca3045251c2915114888a04a2c0c12c06e41451280289720a0894a08c82af62cc5ba4c588f33079060ae5e4a241b38b54316bd11c068983da91833b6823a86a4e3041671ca48152080855408c822e5a0c0b950682e33130832318310c264731016998928e6651520e1d5d478472283883039c50e484680af72060ab50382e1ae0f2835890ef500ce5a0c0b942a0cb0c51cd062c17190986c4c20c8c60cf3097b8a3155af14f62cc0ba5e69051af72060ab50382e1b172d070ecee0c35857b16305d2b1cc4057b98b4036d622720a28950580512f62ca0ba4a082c02c0ea499945aa4875e5260cc6ce51506d698691cc405a608e64472283883039c5110154820215412918819488184623130832318528c142a02a0ef28c1148128d0940943ce51506d60ca0b3944c1b58c18130b306e5a0c0b942a0cb0c51cd062c17190986c4c20c8c60cf3097b8a3155af14f62cc0ba5e69051af72060ab50382e1b172d070ecee0c35857b16305d2b1cc4057b98b4036d622720a28950580512f62ca0ba4a082c032835890ef4c0c080580389841918018480c14c0e728a8d6b28d4e51512d689290c4ca0d6247bd4870a406728a856b48508805441328414118148c2c50c345cb41c1b3c410041502030a204708183082)
private def tr_227 : List Nat × Nat := ([14,35,50,52,76,81,88], 0x4dee62d25fec3ccace4f73167fee6785373283dcb40bf770a52d2ce2d5243af293162162d624a3dba25a492b27b989387fb926230ebdc7206b33923388b967302e371a33d0bcc066f624c1de9e69130b39460b403fd9a29c1ed6289ff3093e2067183dac57fd17c06290302b165182e960294168283759169416a40b755aa794818c8a188b12b205941682037559271ca088ce594502a41010aa8119054c8232520c2b550682b1b27b9670ee6b0c39091c82ce44182d990e334a99a462d49876734d4126671835891ffd04d0399941cb41c1fbc0f06034300307a841ada0186a0b38a8c3b71438530338a8c2b72628aa33051491a28b18a458628e6831699883960c49071060740619c4c4c3149831516a0e6169e11a660f6a883cf9a49e832678d9bd893077a79a941ee5a91fbbd1256a64f731693ff6b4c29259ca3062c5fec85118748c1337b1240ef4c24489d7b8e40d6672512059c5aa1075e8864302ca3062d00ff5888300307a841ada018ce2323101289892980546020505945481835d5027c40ce307b542ffa2fa7183143df18aa7151076e4490503507106074061ac48ce267150c56e0c54e2d5247af29319ca4ca1b38a8c2b71468131209859c88305b3304e59cc1b8dc6a728c18b1ffab1c190d93dcb387739068b0c515d802254062ac59460ba4a0a728c18b07fb10539316606f2604f290319112918942c58628aec8969c5aa1075e8864102a904042a824c5019c60c50b7c62a44c2ce515205aecd14e2a20edc89241c4181d018721233899c54315b8314a3153286ce2a30adc51a93dcb39b7300f32e59cc0b8cc086e32e62d251ed6e1ca5a59416a403755aa6280ce306287be31529256716a923d7949a727b16937f629696716a926d794986f3337b1241ef4f1c46999c1ed6289ff3491d8464f731270ff6c3c29259290615ab21539460c5abfd5aa0314c948302d5502220cc105202b54120a0aa0e20c0e80c43897b8e40d66724671172ce605c6e34f29031914318a45662826131691880944c4a473103698c3919bd893137a6126988b5492069e69293dcc49c3fdb0f16496505a0a0dd6459282ad4a0e0a3d288cd0338b54936bcd345525724a3055692c670d93dcb39b7371a03cc981c9ee59cdb98079972ce605c6604471991cc40da6624f71c81acdc48a722f29031914938e50c4672c028528393d673137300f33231012898120c464a41856aa0d264267249c80d6e498533a239141c4181ce28880b282d0406ea82415912071a8ca87cc58181580de5206322252312858b0c515d912d38b5420ebd10c8205941682037541212c8ce5183162ff562a7151076e44920e20c0e80c390919c4ce2a18adc18a518a994367151856e28d02624130b306f71c81acc29c8bca40c64524820541c4181d0198713393d8b39bfb61e2ccece306147be4cb02256728c18b07fb10429819c54615b931435199c5aa48f5e50e5a92b98b48c1b5ad319c466f624c4de8c4a505a900dd56a9482021541271ca188ce58aa02028562ca305d2504670d93dcb39b7371a1bcccdec4907bd3c7098444c02c17051451a28b49ee59cdb98079972ce605c66043719724a30556e1c24951140945ca0b5201ba815a90a80a83c9cb520e0fdc628ec9ee624e1fed878524b282d4816eb2144589941ee5a89fbac919ca64a41816aa8d1106548202154125302ce518316aff58a82b52150183d420d6ca0c671172ce605c6e35231012898940c04100b00639059ca3062c7fec870563561e093338c1ac48ffe82634068ce64c3dc7286230672a328528f91cc40da60e416728c18b1ffb21c458d93d673137359203ccc8c404a2604680d19cc8cc462618a4c30e19c890624640a41f2310128823111180985ce2a30edc02a32150d83d440d6ca0c620591880944c48d00a130d0980983a4e3041671c24911240b5220c1c91539460c59bfd81a1100a882650828230291858a18603c4c9ee59c1b9bc10041502030a204708183082)
private def tr_228 : List Nat × Nat := ([22,37,42,50,73,84,88], 0xe41451280289720a0894a09e928e2a0251af494315143494624a808c464a30a5430a6a9241d3c092460f6a441cf922a301339454816bb11459a19c1ec3177a9969c60f62cdfdc6119496707b126de92687032668d618a39a0c38e51ab398a1b8ce581313389060b666083122120d814818c8818315312858bd673076b88651ccb5483829751e3340c9a6106d669a03cc81e262f62460dade086b0b162c60ba56380613162cc0ba4c09aa48c54f0668d934c20dacd34448983d240d7492487918bdcb41c1f7bd119e06707b0c5de9e68ca4b149cc1b2d26870323399618a39a0c380612b31413098106654b10a128d0940c0a40c6450cd52462a783346ccc41cb061c93112244c1ed52499f2491949629398365a4d28e65aa41c14ba8f19a064d30836b34d21e462f72d0707def4467810184acc504c2604d52462a783346c9a6106d669a7984c1ed48839f3c5020260e6a880cde008891307b549267c924171183dcd49c3dfb8319c95cb418172b8d3d0650f2317b968383ef7a29c5a941c1ef859a12ccece507b145ffa658ea2b283967317f73962c5aca0d3149bb34b0da65aa48c54f347024f64e5a900dd64096913272d4816eab1517b1691ed6b4c15a90ac6c5ee5a0e1fbd619322b39354926bd24c67a14188b968302e541a4b8cb92460f735270f7ee4c4705839aa203377126a9241d3c19a364d30836b34d24c24492307b5220e7c914080980303c4bc19d8a5aa41c14ba8f4a0d3149bb036996a923153cd1cb4899396a40b7558a8bd8b48f6b5a60ad4856362f72d070fdeb0c99159c9aa4935e92633d0a0c45cb418172a0d25c65c92307b9a9387bf7262382c1cd51c99bb8931476707b58a4ffcc5406b1034ab419949629398165a4d0e0646733130c124987354918a9e0cd1b331072c18724c44891307b549267c92465258a4e60d96934a3996a907052ea3c6681934c20dacd3487918bdcb41c1f7bd119e04061260650667a97b0c50dd4f34d52462a783346c9a6106d669a5a44c5cc5a05b6ac511886707b0a4de984a2f5a4e0dad6990f2317b968383ef7a233c0ce0f618bbd3cd1949629398365a4d0e0646732c31473418700c2566282613020cca84a34250250f17b1270ed6c3c48892442ce24182d98921c8ece4a20edc90e090690386606707b121dea6180c0ac06718949c6082ce3a707b126de81c0cbd8930eea30e03ccc5ee5a0e0fbde088f43383d8926f4f24e49183dcd49c3dfb9311c15ca29015ab891d455673143719cb0d6162c58c174ac7058442c03383d890ef4c0c09859c48305b330418910906c0a40c6440d12858a4e60d9710ca3996a907052ea3c6681934c20dacd3404990184acc504c260492814838b1662dd312d269881b588902ce26202d98928a4e60d9710c19819c1ec4877a9860302c58b302e960211cc88c444603269841b58c28ad3306a8a4ad9a58ca2a549931781ca405660a0060f6a441cfa0280912938c105a4118e54c71b149cc1b2ce68a932b31413098b44c3049261cf3018bdcb41c1f7bc111e848f1307a481ae9e49c92307b9aa49fbf72633d4c5ec5983b5bcd2d4962f5a4e1dad6998a3b17b1270ed6c3ca8859ca2a1835d8aa5302ce4c5147be31522656728a060d76689ca29015ab890a6067250c56e4c5296164e5a900dd56a8322a1515094684a060520632286220690624640b392883b70838321a190190751b2a50a4ba0bb0c51cd024c55e928e2a4960946c0a40c6450c32059c9441db841c190d934c20dad20c06996a907052ed04f624c3ba9268ca3a730d8bd8b39b6b39a03ccc5ec59c1b5bc145ec49c7b59c7494614a8a3403098b16605d2604261d1300b0588e45071060738a720a08940a0a84a0605206322864102a03b905144a110548512527251892a02311928c2950c282a3260ea41010aa09054342a02d50830b2834e0f6247bd40708805441328414118148c2c50c30041502030a204708183082)
private def tr_229 : List Nat × Nat := ([22,37,44,56,74,81,82], 0x8c1ec5247ff058a983daa4973e5169c60c4977a8961b4ac0a41c7051c2995124a88a45ee62ca2db4a296a4a95899ca3062d3fdad30a4962f62462db922a307b5891ffcd1c06b10304ca0c20c1bcb0149a83985abc854c6266d30836b4c501a66726a880d5da08321b391cc1b4e418e41a938c1059c71920672398169981122267149036d4491d8a4ec2339458b39bfb61e3248910648732430999881948c49040a8388303a03354838a9751e21c4ce47202d33929c60f6a43ff009bd03c2bdcc5a01b6bc1058842c0338c1890ef4c0c880541c4181d018671307a862af062a0f72902cf608a728b16737f628e66726a8e4d5d4784c3a239171ca20d4e71437057b903155ae1c540d720a2895059251338312526f492c399519cac0a41c7051cb20d9418b2037959262cc305d2b1d38b5220ebc91448899c60c4937a892130889805ec30c57630511e660f6a924cf9e49a61b07b5491e7cd1c65259290605aaa346491220cc8c404a262538c1ed487fe0137a07857b98b2836d7820b00ce306243bd3034e47206d30c723331032918920815071060740661c4bd8618aec60a03ccbdcc5941b6bc105806728b1660ff6c0d39460c59ffb61e340e9cc36723983699cd3dcc598bb6837197b903155ae1c540d198ac0a41c7051c620d9c8e625a662433997b0c315d861c07997b98b2836d7829ca3062cbfd899159c60c4977a496544ac60f62923ffa2a8ca4b2520c2b55469321339460c5a7fb92612d2c5ec48c5b724512226728c16727f71243995794628b0a384b22f7316516dab152520c2b544c84ce5183169fee4994b4a95198c1ec5247ff293162a62c49437544b092562f62462db9228911338a481b6a248c92333103291894e5182ce4fec12c8bdcc5a05b6ac5118867183124de9848c923391cc4b4cc4947332520c2b55468b21339460c597fb916144a8a2462f62462dba22a4a41856a899099ca3062d3fdc93296952a33183d8a48ffe5262c54ce30624bbd44b0925522c732b029071c1470483481ca2e0f728a0cf545a083307b948067b044f731662eda0dc65ee40c556b8715034662b029071c14718836723989699890ce65ec30c57618701e65e0c0c0ac0676299ca3062cffdb0f0a074472283883039c53dcc598bb683315814838e0a386e32620d7b0c315d861c079983dca4033d78299881948c49ee40c556b8706085040a140d4079ca3062cffd8281d130ea0e20c0e714440599881948819262338312526f49243995814838e0a39641b28316406f2b2524959ca3062d3fdc93296960f6a923cf94996d1b28316306f2b1d28316506f322c26111300b058643641e01dc82822541683daa4933e0cf23391cc4b4cc48ca4aa3999290615aaa35041983dca4033d82233c0bd8628aec79a4c84ce5183169fee4984b4a24918bd8918b6e48a2444ce5182ce4fee2484b22f7316516dab1476099ca3062cffdb0f0a0744722e39441a9ce286e0af72062ab5c38a81a3395794628b0a39c828a25416018a80a24a0daa41c14ba8f49cd5a0e0fddab8cd0260707b9481e7a060867183da90ffd00c09bd03c2bdc8182ad7820b86b8e5106a770619ca8ca260520e3828e0a06a0e20c0e80c338911068c5b905144a110548512527017369841b59a6a462025104622230130b49c6082ce3a728c16727f60a0760f6a922cfa028ca4b2520c0b554684b22f7316816dab1446212304ce306249bd30908e45071060738a2202ce29206da2061448ce2d4883af445192448833231012898924c04091290609899838a4c192926a4a41816a8441991880944c482a32130130783d451d7805454251a50f38c1ed487fe0137a07857b98b4036d7829c8e605a7304162141c4181d0194732d520e2a5d4786712938c1059c7092060f6a922cf9228ca4b149832524d28c164a41816aa8d41ea18abc18a820cc1ee52059ec11058067183121de981a060208090402c01a904042a824a5859396a403755aa0a8685405aa106165069ca3062cdfdc0d4e306247bd4c708805441328414118148c2c50c30041502030a204708183082)
private def tr_230 : List Nat × Nat := ([28,35,38,52,74,81,88], 0x3dc828aa70282af2883131431ca25ee41c5539c535441c3808835aa18a1c18a828a48d01148c1451468515069462af09944ce0d60c5be4c5106260d29075e1074e0d6147be4cb49cb3901b98359119c8ce0d6107be10721846728316807fac4539354826ba82419a19ca2c5983fdcc30d6158b28c174ac735492069e04922d52441a792280d0b39354406bad04b5259416a403755aa820a4056a19054c822f5a0e616ce83447997b947207377921b94b925182ab70e324aacc504c262d041480ad4320ab0c51cd062c430d6a083053a41c16816a9240d3cd0cb5259416a40b755aa4c84ce5173121fee49a2f62441db9228911338a481b6a249130b39354826bb34464117ad0730b6741a03cc981c8e6206d33125a48c9cb3901b9ac90a6e6706b142df2629872338358a26f8c2406295038b9693836b5a69ca2e6243fd829259290615ab21489859ca0d6291fecd111886706b144df18480c532520c0b55408883307b948266e8243729724a30556e1c29b99b54615b931456992a8c99255662826131633c8c8c404a2624f3018bd861076e79a8bd891076e48a0444c41b01c5cc49c3b5b0f3925182ab1492ad52481a794996923272ce406e6b24c3919b0c525f0c2517b98b41fef61e2450ce26206da8923386b0c51cd061cd3159b54625b8d3483117ad0730b6741a820a4056a82456850a0abca20c4c50d22899c98b283799163ccace513983adccf22616728316807fb344e59cc1b8dc6a505a902dd64280a33282d4806eaa05172d270ed6b4c35a91ac2b165182e958e03ccce4c5981bc981058842c02c0f3945cc58ffb0ce1b3931661ef261c458d93967203735929ca2e62cdfdb8d0a6e6706b062df2628672241899c88305b241c190d9079ca0d6207fe859a194168283754169c98b31779996148a8a436505a902dd64286b52c59460ba56382c0317b1220edcc0c548979441898a29a50ad52481a79a196923272ce406e6b2517b96941fef5a661c8c5ee62d07fbd878914248899c4c40db512464a14188bd683985b3a0d11885a820c14ea0919a066d51856e34d0d4658628e6830e03ccacc504c26045525498ab925182ab4969c1ac20f7c612138688836706b062df0628131209859839ca0c5a01fe819a19c4c40db530c29819c5a918b5e98a58c4b165182e958e4988ce2920eda4924448c5ee62d07fbe288111317316706d7104b4898b98b49f6b5a60b00c5cc49c3b5b03118848c3b3835841ef8c24720d9396720373392941682037541212c8ac5ce5062d00ff45300ce4d5101aea814e506b148ff58a88c433835841ef8c24620d618a39a0c38cd02b31413098134c56726a906d75a692a32d52481a79498c922441991cc40da662539354826ba82419a19ca273075b9862c82ca0b4141bac8b0a674530338358316f931456850a0abca20c4c50c728911c89c624e2d271820b38e9ca0d6291fe846219c1ac5137c6120314c948302d5502220cce4d5209aea09066867149036d4c30a2462f62441dba2280c0b39316606f2c0429819b54615b931456992a8cacc504c262c649191880944c49260204894836979ca293875b0b33a59859c1ac28f7c9960b4ab5492069e6862c92954962c49477524b122567149076d449188358628e6830e324890c564731036998916416505a0a0dd6458282af28831314314e448512526c3147340730d49c6082ce38c902b3141309811cc54e6caa3aa2ea1f38a481b681448ce2d48c5af44502624130b39316606f330493010244a4e30416904438d93967203733923248ce4c5989bc9890d6458b28c174ac710626706b083df08384c22260160b828a48d01a8ab5431438a1c229128c4bca20c4c514328528f1388b85c8c404a208c444602616180d83d420d6d00cd51070e0220d6a8628706282a1aa0f149832524d4a0b4181ba8181983d420d6d00c05059290605aaa045519828a48d1458c522b31413098b48c404a262414190980983c8c404a204c44260339458b307fb3061c82ce44182d990e7cc0ce2f6b121ffa6f80d0ad41060a75a088b0b282d0406eab2446059c1ac20f7c6120c06c1ea106b680644c2ce4d5209aecd10d415aa20e1c50e0a088483481daa20e1c0441ad50c50e0c5054360f50835b2830201600dc72822339679441898014480a14a0c4402a2099420a0a06bdc8386a740608c0a461628619ee41c153bc10041502030a204708183082)
private def tr_231 : List Nat × Nat := ([28,35,49,56,70,74,84], 0x9bd68303750a832f520a2ad50592f32978983dc93833b7a6140e8a006706b062df2028e313172d0716ce7149589939693836b5a62384bdc7202b371229c8c1aa292bc292334ace516985af34d194558628e683163946a4e3041671d351852a28d24c24490328a441b39229aa20e1c0441ad50c50e0c54deb5149ba879959c54838b5799e81c4c1ee49c79dc0f11c360f20c15c90705e360f724a1cede19100b383d8b403fd82233d2bd66202f179a628ecded62902ff58a8500338358316f9014e3117b8e40566e24c39183d8b293796124148cdeb5209baa0909645631337ad4816eab1416218b968387674061ad48d6158b30c174ac749cc5981b5b8d49cc59c1b5b0f058064c4943753033d4828ab541629c6c98928eea28e93c4ca0f73165fee4fa6a3125404623351852a18549cc5987b58a7195386bdca41c19bb95314764e624e1dad8780c0ac59860ba580a706b142df18a8101307b544067b004a58d9bd6a403755aa9bd6a293750f32b38a90716af33d038983dc938f3b81e2386c1e4182b920e29c6b0c51cd051cd3159c1ac30f7c69a140cc4c20c8c614f3050bc6c1ee49439dbc322016707b16807fb04467a57acc405e2f34c51d9bdac5205feb154e0d60c5be40541aa292bc6967188bdc7202b37122310b0e460f62ca4de5849052337ad4826ea824259158c4cdeb5205baac545cb41c3b3a030d6a46b0ac59860ba5639ea41455aa0b49e26507b98b07f727d27316606d6e3527316706d6c3d37ad0606ea15065ea41455aa0b25e652f1307b9270676f4c281d8b96838b6738a4ac4c9cb49c1b5ad330c51cd062c728d49c6082ce384902d52441a7922a507b96707f60a4f5ea41455abc549056514a0e1d3e488c943141cc1b1d068503a239941c4181ce2a707b58a47fa118860f6a904cf5048304307b98b287fb8067acc405e209e666f6b14817faf1446219bd682037541212c8c5cb41c5b3ac549cb38c1b58538d83d8b28f7928e22c6cdeb4101baac9310466f6b14817fac452789941ee59c1fdc9f0a074e2c8e1b079060ae48382f1af0ef59880bc412c8c5cb41c5b3ac540e26507b96707f703c293d7a905156af1464159bd683037541a83d8b317793164bccc1ee49439dbd322016707b56807fb04437859c1ed62c7febc705ab42b1ab0e80e28191188c4c20c8c61507b9270e7619e966f5a0c0dd5e68503b172d0716ce71445899bd6820375592820cc1ed52099ec11310466f6b14817fac4437891bc2c1e4182b978e1106cda618adc18a81849a016706b0c3df20682d3260ed0f38358a16f901447097b8e40566e24c3919c1ac5137c612939893876b61e03148181580e707b5881ffa118860f6a904cf5048d04337ad0606ea83507b1662ef3034279989841918c29a60ad52441a79a19a62b369883b71a684f1b37ad4816eaf14048949c6082d208471b172d0716ce714140d8b968387674061ad48d6246b0ac59860ba5639c62327316606d6e3506a8a2af1a588e12f71c80acdc4987233835841ef8c24220d9c1ac18b7c18a9398b3836b61e5300ce0d6285be3150202600d40e6f5a0c0dd42a0cbd4828ab54164bcca5e260f724e0cede98503a28019c1ac18b7c80a38c4c5cb41c5b39c511c25ee390159b8914e460520e382920906b5492069e2064ac4c9cb49c1b5ad330c51cd062c728d49c6082ce38492224816a9220d3c91406856833292a8dc8bcd4624a808c466a30a5430a2a8cb0c51cd062ca28d517618a39a03946a4e3041671c5481598a0984a09262a92ea1f2173945a626bc0e246728b4c3d7a238ad333835851ef8d2cc31473418b0a446514883674852d2262e5a0e2d9d629c62247097b8e40566e2453912146c1ec5949bc94949cb49c3b5ad30d6446b0ac59860ba563a4e62cc0dadc68f32b38a90716af33cc51d61c4c9cc59c1b5b0f4e0d6107be1074e0d6289be315098444c02c16d51070e0220d6a862870628ea1af72907066ea3c672972ce605c6e345399618a39a0c58e51a938c1059c74d4614a8a3493091240ca29106ce48a9280ce516a85af4950242640e4930e4a49a9a8c49501a8cb5431438a1c231130c4c4c20c8c614330530f794808c4114888a04a2dc7286233968a0e60d8e15064a80b37ad0506ea82c53992982acc504c262ce3941119cb06654250250e198d9c5420dad30cd51070e0220d6a8628706282a1aa0ed51070e0220d6a8628706282a1b38a841b59418130b307130832300309018298188805441328414118148c2c50c30041502030a204708183082)
private def tr_232 : List Nat × Nat := ([22,41,49,50,74,76,84], 0x26a3125404623351852a18539465cc598b74b8d24c55c9394355a4b29c15ee52060cf5ca82f1b079ca1acde18872b029031914920814281a8388303a0310e260f3901599c94d4624a808c466a30a5430a8b0c50dd42a256516a923d7a2a9462af520a0ad5458882af29011894915a35c51822928e0302b98b282e9602945cb41c1f78591d83ce5256672c58a14148b90518aad4168b98b2876b8968206c60c4907bd40711c163062481de88190c2327316816dac4447097b8830572e24178d9c1ed59c3fbbc3164064c28c57648b2d2448b13383dab393f75929c1ed5a0ffbc110dab5cc594774ac734a35aa48c54f347018240c0b17312306d6c05172d2706d6b4c399d1cc2ce4a18adc98e14488a2065148c5674451c625271820b38e814818c89148c8816728b4c4d7a4484623369841b58c2a728b4c1d7a4186d33139860b2cc3a4c28c57648b1d8262e624e3dad87a671b37b568383f799e1b56b98b28ee958e6946b54918a9e68e1cc2ce4a18adc98e1448ca2918ace88a7b9481833d0c81ab418a2b95069a62b369841b59a68730b392883b72638b22327316516db22c47097b8830572e24178d83ce40d66f0c4415814818c8a4a4c31457607915945cb41c1f7c8f16285062af520a2ad505a2f133945a616bd1151624a3baa2586d32d28d6a9241d3cd1cb4917acc405e2b25183dcb387fb8be4188cdeb4181baa0d25e660f724e1cede9a706ad0617ee0dab5aa49074f347212460f729282f7e94456995a0c515ca62d14158c1ee62cbfdc4b0a2f6514883674453e4164f7314307fb27d07b548166ef1438211c0cc1ee49c79dc0719e966f5a0c0dd5e686832f72903067a81d28b968383ef8a22c8ec9cc5945b6c8b11c25ee20c15cb8905e35e1e706ad0617ee0dab5aa49074f347212460f729282f7e94456995a0c515ca62c38211c0cc1ee49c79dc0719e966f5a0c0dd5e686832f72903067a81d1415945cb41c1f7c51164764e62ca2db64588e12f71060ae5c482f1b07b98b287fb7868b1250dd512c06056033a8ab927286ab3968b9693876b5a66a9241d3c2d245ee62ca4de56482c231624a1ba981a2e62d25dad698ad1b1624a3ba8a39112b28b968383ef8a22c8ec98628aec916418acdeb4181baa0d20a45ea41455aa0b1d4560f3943599cb0de646f1237857b8830572f1c1711707207930c515d820c566f5a0c0dd5069ea41455aa0b1d4560f3943599cb0de646f1237857b8830572f1c27119398b28b6d70a048ac818cc262730c1659870d6262e59c60dad638ec5276098b98938f6b61e11c68c599ca62e59cc0dadc6a05206322452322059c98b3101fec8949cc5945b6c8b11c25ee62c80de5c492b2293116a9241d3c92486119398b4036d6221ac4b98b182e958e0b00c589286ea6060c80ca29106ce9068b98b4976b5a62b46c58928eea28e3b04c5cc49c7b5b0f08e365148c5670c50225411131069981024aa41ce4d5245af4d3354920e9e0cd1b369841b59a68730b392862b7263a4618a4c30e38c4a4e3041671c930912488920522e6f5a905dd48a8ac589286ea896224a910560f3949599490ce55271820b38e9a40ce4d5245af4d311225aa49074f2494a2d5247af455026566f5a900dd66080c0ae62c60ba5808ad1ae62ca3ba4a382b52158d5876a9241d3c09245aa48c54f24519a366d30836b34d0e6167250c56e4c748c3149861c718949c6082ce38c902030930341c4181ce2a2e59cc0dac2c40c589286ea8960302b98b302e9602324a94c05cc598b7498b29c65ee52060cf5ca82f1b079c81acde19040a140d4072833292a8dcd4624a808c466a30a5430a3a8c9cdc5cb3981b58288194523159d1145301731662dd262ca71951cccd4624a8a3493112244c1c939039da4929c15ee52060cf5ca84e22e41462ab5c282f1b079c81acde19c518229282220a90a360520632292220690624640a41f172ce506d62a256728b544d7a2a8512228819ca2d30b5e88a034c80c256628261302498ab927282ab4969a40ce306b121ffa69a6f5a0a0dd6608732a39859c9441db931c5911939682836d9168480ce506b142ffa508ec5307b98b397fb61e51cabd48282b5516220a94835e520231292714608a4a380d6206090302b98b282e96026940b41c1ed51c99ba8f4d4624a808c466a30a5430a728cb98b316e971a498ab927286ab4965382bdca40c19eb9505e360f394359bc310e560520632292410285035071060740621c49c9c1a5106b6696794808c4114888a04a2c1013007149832524d4d4624a808c466a30a5430a0a8c983b8a3045204a34250250ea41010aa09054342a02d50830b28308805441328414118148c2c50c30041502030a204708183082)
private def tr_233 : List Nat × Nat := ([22,35,50,56,73,76,84], 0x71ca188c0142b8e50446505351892a023119a8c2950c2a307b9891ff60a2f44f1b07b549167cf14780983dcd524fdfc0f4a2c5985b6c4519c346613130c124987194952603149cc1b2d2680912938c105a4108e35aa41c54b9c5314762e624e1dad879510b3945481ebb154672972ce60dc6e34a6059ca0c50f7c62a1ac4ce4a18adc18a1ac2ce5183163ff5639ee69c41cdc2384bdc7206b37124102a0e20c0e80c378919c4b54918a9e18a83daa48f3e78e49c6082ce38891307b549267c92465253240c527306cb49a5442ce518316aff62a8ec52d520e0a5d478cd1a66819b4c20dacd35162cc3ba4c382b52158d72ce60dc6b0d17316736d6c3c030972ce605c660507a481ae84402a0815071060740681c4c60f72ce0fee07a728c16a47fb04418a98a4e60d9710c95a9524cc1ed52499f2932d246307b98b4ff6b4c28bd7b545156cf1539460c593fd5922c88bdaa292b6292334acda6106d669a81848a0060a28c55e405498518aec916328a98a3566282613169ca0c28b7c0d0132618a2bb0c28732a3315930a315d851c09152831448ca2818acd88a930c515d834c55ed51455b34b1d4560f735493f7ea3c281d83daa48b3e80a3c8aca2941c7a7c8f112860f6a924cf9248ca4b249841b39268471af734e20e6e714378983daa20f3e78e3346cda6106d669a19848883462e4c31457600915598a0984a09a62af6a8a2ad9a58ea2b07b9aa49fbf51e3292c926106ce49a9b4c20dacd34281d7b9a71073738a8184ce507b542ffa028127a078978389860924c39aa48c54f0668d91862930c38e312f734e20e6e714078983dcd5241dfbc124e3041671c65253240c926106ce49a3340cda6106d669a340080c24c0e0f49035d088054102b905106a74064a0aca2941cda7a51164764c31457648b44a162c598b74c4b34c55ee6a8a0cdda5a0520e380241af29031910348a464c28c57648b44a162c598b74c4b34c55ed51455b34b1c625ee69c41cdce2a7283daa27fd224093d03c4bc1b925182ab49683d240d7422015040a8388303a030ce264c28c5760c502454a0cea2ad520e0a5d478cd03369841b59a68ce1b28a0c3b34c3a083339460b523fd8220c54c527306cb8860184c527302cb3023946a4e3041671c95a98b9693836b5a6524cc1ed52499f29309244490291728a5071e9e14e360520e3828e2c8ec8a464c31457648b34c566d30836b34d3daa28ab66963a8abdcd51c99ba8f112860f724e4ced248503b3941ed50bfe80a9ca0f6a89ff489024f40f12f71c80acde09071060738a220284835ee39035990338c244e22e16672971b98f8c1ee6247fd828bd13c6c1ed52459f3c51e0260f735493f7f03d28b16616db114670d1984c4c3049261c65254980c527306cb49a0244a4e30416904238d6a907152e714c51d8b9893876b61e5442ce515207aec5519ca5cb398371b8d298167283143df18a86b13392862b706286b0b39460c58ffd58e0cc6cc3b905106a708e1307b9272676e24941583d25257492c84919452838f4f4a22202bca40c6440c3285814838e0a3a4523392883b72448471a220d9c94315b8314198d9b4c20dad30c0699598a0984c08b23b2281930c515d922cd520e0a5da08e612d520e2a5ce28d03a651d398a9cd824165140c166c8141e928eba0892b029071c1491ca35271820b38e83d251d74112560520e382923146acc504c262d130c124987452730ecb0471b230c5260c534c366d30836b34d02616728a900d766083153149cc1b2e2194732d520e0a5d47a4c314576073158a4e60d96734a8859ca2a4035d8aa3c8aca2e5a0e0fbe4789272f71c81acdc4a440b392883b72448331a19819b4c20dad30c06996830c80c926106ce906024c80c24c0dc8288353847097b8e40566e2427817b4a20d6cf1436951a0ac1e928eba28e024a80a14a0d20e0f6a883cf9a38891307a483ae9249071060738a43c6bdcd41c39bbd120834680a81ea37183dcc583fb0517b28a062b36229e31307a4a3ae9e38092b17312306d6904670d618a39a0c3a651b39418a2ef932ce59cc1b8dc68122a031583dcc5941fd94109e05ee69c41cdde2a7283143df26388e12f71c81acdc486b0b162c60ba563a5140c166c8120814281a8388303a031d8a5473275156a907152ea3cc3898b98b3836b61e9a8c2951468d00203098b16605d2604260160b8a4e60d960126566282613022c42c58b316e9896698acda6106d669a51cccd4614a8a350309828a31579014f6a8a4ad9a58730b392862b72639271820b48221c6906260520e3820e094684a05e5206322864102a0e20c0e80c75156a907152ea3c729121c49c99cbce5183168ff43410ca2c5a0db6a0d1188584e728c18b47fa1a0865162d06db50688c4307b98b293fb6121388bdcd38839bb850d6462c594774ac745e26307b98b2ff717c289594503159b1144189814838e0838251af29031914320814281a8388303a0314e25c728223396114888a04a2e6a3125404623351852a18505464c1d48202154120a8685405aa106165069ca3062cdfec0d08805441328414118148c2c50c30041502030a204708183082)
private def tr_234 : List Nat × Nat := ([22,37,42,44,81,82,88], 0x1c828a2500512e4141129413d251c5404a35e92862a286814628b08946c4a262b290178c4b09645cb418572ac50dc660e40c556b87446267120c16cc47454830ad588a0cc0ce49306da986024ca4a05271820b4823a8c98e36513989699cd4cc41cb061d28b54726aea3c239141c4181ce28880a120d9188194881a2620251302728a4056a1d455ec59ca1dace594c3aa6059c1ec5247ff31519ea6726a926d794696a4b39458b49bfb5a62c52c565202f18961ac8ce2c5987bcac70dc460e40c556b874e4f624dbd3cd012652502938c105a4110e34861a41899c48305b241c0699945aa203576820c46ca27306d3886944e605a6604828541c4181d019aa41c54ba8f10e648713289c80b4ce4a7130c16c8430d9c48305b241c188d944e60da710ca3998a90605aaa34f725070e5e19c960e62cc5db5c68f03307b98b397ef81e130ec1cc5945b6b05116267162c80de564a513983699cd0e2167120c16cc470ce560518a2c28e4944c1e918aae48a23d091e26727b124de9e48e31283883039c505844880a120d9c9240db440c938c1059c724c54c92264819c9260db493416019c9ec4877a60694567317730062b159480bc4a0947331520c2b55469312a98899ca293935b8a614cece0c50c5be4c51d8a5ec5a4e1dad8780c0b07316806dac0425918398b28b6d58a231091826727b124de98490f2307a503065ef44180183ca20d5d00c339549c6082ce38722b028c51614729696726a924d79499251224911240c1e918aae48a83dc72832f0d03a6801830c315d903476099ca2f62cffdb0f0a2f62a41856ac451d466728a4e6d6ce68533b39354916bd31444992244ce4d5249af24915495472ae51480ad5458b14b159480bc62586b2338b1661ef2b1c37112186ce24182d920e0c46ca27206d3886814628b039469ca260f71ca0cbce58d03a6801830c315d903476099ca2f62cffdb0f0a6766a30c56e4c51cc35271820b38e7b1672836b2672b393d8b49ffb99e130ec18618aec60a9ca2f62cbfdccb38c35cb418572b8d26256728b16937f714c45a522c4ce517b164fed64a727b124de92482c2307b98b287ef606040c820160e62ca0db600a0518a2c2251b12898aca405e312c25918398b40b6d58a2310ce0c5107be3091d8a6517b1670ff6c3c181183dcc5943f7c03018240c0ac060499483145ec54830ad588a448aca2d41c3abc911d466513983699cd0e2167120c16cc470483481e728bd6727f6096460e62ca2db5628ec133945ec59ffb61e14cecd4618adc98a145ec54830ad588a3a8c9cc35673143719cd0ce55271820b38e814628b0a38a9020315014494189e45e2e0e40c556b87454830ad50ea33289cc1b4ce68711238859c48305b311c220d18b7b9283872f0ce4ae5a0c2b95c688b1338b16406f2b2447a19c9ec4937a7924308c1cc5a01b6b1105805ec314375303060060f28835740324a260f48c5572451c625271820b38e498a99244c903393d8936f4934079903c4bc188e45071060738a944e60da610e66513903699c90e2167152060d76238334282054079878a90615aa1d466513983699cd0e224710b389060b66238441b072062ab46282e1ae0f07354940bbf08e4b39354926bc924b5259ca2c5a4dfdad3012640912938c105a4108e360518a2c18a8944c54830ad588a3a8cca27306d339a2c52962162b290178c4b09645cb418572ac511c65ca29015ab8920e20c0e71415152a0284a34250250e606d520e0a5d47a516a8e4d5c328e98e46513983699cd0e2167130c16cc474548302d551a6986ce0f6b123ff9a380d6338b16606f2c04d301683934c20dacd3409099039ca0f6a43ff009410402c1cc5941b6c014ca06727b0c5dea658722b028c51614724a260f48c5572451c625271820b38e3240c548302d530223cc91e26727b124de9e4a51390169c8108e45071060738a0b08910167249036d10325466726a924d79499262a64919c9260db493416019c9ec4877a60604c2cc1989ce4f62d27fec130ec1cc5945b6b05116948b13159480bc5648712a328979ca3055651c299d9c9aa48b5e98a2a92a8e55ca29015aa8b25c460f72503cbdc9a0e40c5568c519c360e62cc5db5c68f03307a5071e5f03d389060b6623a7249896d249066067249836d4c319e84cf03393d8936f4f340499494081225271820b48231c6ca27312d339a0484ca27202d390299883960c3a516a8e4d5d478472283883039c511014241b231032910344c404a260483154188a0d9528525d05dc828a250882a4289293814628b04146b905144a82c02898398b2836d2829400ce507b521ffa508900b3831441ef902416119c9240db440c718949c6082ce38492224819c9a91075e48a0b1485806727b121de9818131209859c48305b3304188d945a8387578860484ca27202d390211c8a0e20c0e714392141068d01503e262025104622230130b8a90605aa1106626202513120a8c84c04c1d482021541252c2c5cb5201baad5054342a02d50830b2834e4f6247bd48708805441328414118148c2c50c30041502030a204708183082)
private def tr_235 : List Nat × Nat := ([22,35,44,50,73,84,88], 0x1aa49074f0668d934c20dacd3465254984c527306cb49a2442ce24182d98921248c1ed48839f2450a6067283daa17fd3140809838e40567005331072c1870e4167251076e4873ce660f735270f7ef3c47850906c1c7206b320671ca188c0142b8e50446504f28c5160728d38c4c5cb38c1b59c71ca25071060738a1a02c5eb40c1b6a0705635cb398371ac319e05cb3981719814e507b521ff844c2ce517ad48ff66892b533941ed527fe5262c92c5cc4947b5a4b01e162f5a0a0db5e08b20b3945ec597fd9160c54862562e624e1dae218282b029031914320e20c0e80d1731693ed6b4ca61d6a907152ea3c299529c488a45e518a2c28a3146acc504c262d130c12498745eb4141b6818958b9893876b8860a0ac0a40c6450c8388303a0329875aa41c54ba8f14e244522f28c5161451ca35271820b38e8bd682836d0312a1415814818c8a19071060740629c488a45e518a2c28a3946c5cc49c7b59c729875aa41c14ba8f3ca3145810a34851302903191494e517b165ff414cabca3145851419150c4a84a34a1e4d30836b48301a65a0e29398365c430126520ccf020309303814818c81948bca3145851c02890142941ce4f60c5be4c54e4f6287be31510624640b392883b7083a05206322252312059c48305b312512858b16505d312c220d794628b062a451b228193d8a28b7c9169ca2f62c1fec810a606727b142df2628ec5275156a907052ea3c6681934c20dacd35149cc1b2e218093317312306d690517316706d6c3c67810184c58b302e93029c48305b216606707b5892ffd32c06b16a907052ed04551d83daa4973e5162c48c0a40c64524f20583da92873e786024aacc504c2504938c105a41458b316e98961b4a94e34662a3285794628b0a38c3122301934c20dac61436996a9241d3cd1c84917b9aa4a05dfa511949629398365a4d4e2c5989bc895919c18920f7a4924308bd8b4145b6b110a246517ad4817fb11435898bd681836d58e33c0c527302cb3024ad4a92660f6a923cf9498501b0734e20e6f014140d41c4181d0186712f28c5160c51ca35271820b38e8b9693836b5a68b98928f6b0892b3831241ef4924280d83545156d01486118bd8b4176d622794628b0628cd2a65153146c58b316e9316244ace24182d98927b16828b6d06b1317b1681edab1c46219c18920f7a6122a48c1ed49479f24b05035071060740619c4c5cc49c7b59c729875aa41c14ba8f31a06707b5891ffcd64280d794628b0628cd2a628d598a0984c5a7162cc4de44ac8ce0c4907bd24921845ec5a0a2db588851233945ec58bfd88a1ac4c5eb40c1b6ac705035071060740614068ce25e518a2c18a3946c5cc49c7b59c745cc5a4fb5ad329875aa41c14ba8f19e04cd026073831250ef402654092a507393d8a16f8c553941ed50bfe80a04c48261660d20c882b029031914945cc4947b5844959c18920f7a4921406c1aa28ab680a4308c5ec5a0bb6b11110560d51495b1493ca3145831466958b1662dd262c18950a8a84a34a1ccd1b269881b59a69e518a2c0e51a71898b98938f6b38e530eb5483829751e6340ce0f6b121ff9aca727b142df18a8131209859c48305b330483883039c5062448f0a44052070c54c43ccc41cb061d0290319032911942bca3145851c41891902907c0a40c6420a45050af62d0516da82c46219c18920f7a6121406c1cd38839bc0520815071060740619c488835e518a2c18a3946a4e3041671c95898b9693836b5a612488920522d80e2f62062db42310cd86292f861280c4c1ed52479f4071949629398365a4d0a656727b142df2628ec531731270ed6c3c668d618a39a0c38b11258858b1662dd312cd315934c40dacd350734e20e6f01506a8a4ad9a58251b029031914320814281a8388303a031d455aa41c54ba8f14e244522516390590f731692876b08b4a44959c1892077a49204c2ce24182d99825906ce2c5989bcac91624605206322928942c58b282e98969c18928f7a0501af28c5160c548a36727b145df2458132b389060b66609641b38b16626f2b245891814818c8a4a2c598b74c4b01254062a02890142941c527306cb886024cc5cc48c1b5a4141cd38839bc054e4f6287be4870d6162c58c174ac72081507106074063b149d455aa41c54ba8f30e262e62ce0dad87a2c598174981098444c02c16672971b794628b039469c625271820b38e3240c527306cb49a5442ce517b16aff62a8ec52d520e0a5d478cd03269841b59a68e51283883039c50d0162f5a060db50382b52158d72ce60dc6b0d17316736d6c3c67810184b967302e33021b8cccc41cb061c39059c9441db921ce20d70f83dcd49c3df807858bdcb41c1f7bc119e74e6e05206322252312059c48305b312512858a4e60d9710d162ca0ba62580932938c105a4108e34441af28c5160c548a36450327b14516f922c75156a907052ea3c6681934c20dacd353945ec583fd9021c82ce4f6287be4870a606727b142df2628ec12728941c4181ce29880b17b16806dac44f3998bdcb41c1f7bcf45cc59c1b5b0f19e040613162cc0ba4c082c5216016073977136a9241d3c19a364d30836b34d194952613149cc1b2d268910b389060b66248492307b5220e7c91429819ca0f6a85ff4c5020260e390159c014cc41cb061c39059c9441db921cf39983dcd49c3dfbcf11e14241b071c81acc8184e22e1707b9a9387bf00f0b17b968383ef78223ce9c9a904042a824a305928c49514682a1a15016a841859419e6233945ec59bfd79a9ca0f6a89ff3c908805441328414118148c2c50c30041502030a204708183082)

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
private def subArr_12 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_12.1 tr_12.2) (TreeArr.leaf tr_140.1 tr_140.2)) (TreeArr.node (TreeArr.leaf tr_76.1 tr_76.2) (TreeArr.leaf tr_204.1 tr_204.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_44.1 tr_44.2) (TreeArr.leaf tr_172.1 tr_172.2)) (TreeArr.node (TreeArr.leaf tr_108.1 tr_108.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_13 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_13.1 tr_13.2) (TreeArr.leaf tr_141.1 tr_141.2)) (TreeArr.node (TreeArr.leaf tr_77.1 tr_77.2) (TreeArr.leaf tr_205.1 tr_205.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_45.1 tr_45.2) (TreeArr.leaf tr_173.1 tr_173.2)) (TreeArr.node (TreeArr.leaf tr_109.1 tr_109.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_14 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_14.1 tr_14.2) (TreeArr.leaf tr_142.1 tr_142.2)) (TreeArr.node (TreeArr.leaf tr_78.1 tr_78.2) (TreeArr.leaf tr_206.1 tr_206.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_46.1 tr_46.2) (TreeArr.leaf tr_174.1 tr_174.2)) (TreeArr.node (TreeArr.leaf tr_110.1 tr_110.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_15 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_15.1 tr_15.2) (TreeArr.leaf tr_143.1 tr_143.2)) (TreeArr.node (TreeArr.leaf tr_79.1 tr_79.2) (TreeArr.leaf tr_207.1 tr_207.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_47.1 tr_47.2) (TreeArr.leaf tr_175.1 tr_175.2)) (TreeArr.node (TreeArr.leaf tr_111.1 tr_111.2) (TreeArr.leaf tr_0.1 tr_0.2)))
private def subArr_16 : TreeArr := TreeArr.node (TreeArr.node (TreeArr.node (TreeArr.leaf tr_16.1 tr_16.2) (TreeArr.leaf tr_144.1 tr_144.2)) (TreeArr.node (TreeArr.leaf tr_80.1 tr_80.2) (TreeArr.leaf tr_208.1 tr_208.2))) (TreeArr.node (TreeArr.node (TreeArr.leaf tr_48.1 tr_48.2) (TreeArr.leaf tr_176.1 tr_176.2)) (TreeArr.node (TreeArr.leaf tr_112.1 tr_112.2) (TreeArr.leaf tr_0.1 tr_0.2)))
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

private def orbitBST : OrbitBST := OrbitBST.node 28031194712 1 (OrbitBST.node 23742649752 1 (OrbitBST.node 15252204088 41 (OrbitBST.node 15211251352 83 (OrbitBST.node 15152588440 212 (OrbitBST.node 15146305112 139 (OrbitBST.node 15144208024 2 (OrbitBST.node 15140144792 19 (OrbitBST.node 15139097240 4 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 15143160472 50 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 15146239640 171 (OrbitBST.node 15146207896 168 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 15151542872 184 (OrbitBST.node 15151477400 210 (OrbitBST.node 15146436180 124 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 15151540888 102 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 15151673940 44 (OrbitBST.node 15151667864 208 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 15154816596 187 (OrbitBST.node 15154810520 6 (OrbitBST.node 15152715416 1 (OrbitBST.node 15152591416 227 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 15152722484 181 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 15154813496 99 (OrbitBST.node 15154812504 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 15207253592 103 (OrbitBST.node 15154819634 194 (OrbitBST.node 15154817588 136 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 15211219608 108 (OrbitBST.node 15210203800 145 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))))) (OrbitBST.node 15219828308 111 (OrbitBST.node 15218776664 94 (OrbitBST.node 15218584216 162 (OrbitBST.node 15211447892 90 (OrbitBST.node 15211316824 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 15213348440 129 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 15218649688 0 (OrbitBST.node 15218586200 92 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 15219698232 0 (OrbitBST.node 15219697240 0 (OrbitBST.node 15218780756 93 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 15219825208 74 (OrbitBST.node 15219824216 7 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 15243953748 45 (OrbitBST.node 15243725464 42 (OrbitBST.node 15219831346 121 (OrbitBST.node 15219829300 79 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 15221926450 0 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 15243822680 55 (OrbitBST.node 15243757208 55 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 15252137624 43 (OrbitBST.node 15246870104 51 (OrbitBST.node 15244773016 20 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 15252203096 41 (OrbitBST.node 15252140600 43 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))))) (OrbitBST.node 23733086872 61 (OrbitBST.node 15353915956 140 (OrbitBST.node 15255479858 148 (OrbitBST.node 15252337202 51 (OrbitBST.node 15252334164 77 (OrbitBST.node 15252331064 53 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 15252335156 76 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 15253382708 160 (OrbitBST.node 15253251640 10 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 15352803924 202 (OrbitBST.node 15347566164 125 (OrbitBST.node 15345534548 117 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 15353914964 21 (OrbitBST.node 15352867412 201 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 23729023640 4 (OrbitBST.node 15386421812 5 (OrbitBST.node 15381087828 22 (OrbitBST.node 15353918002 164 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 15386358324 11 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 15453467186 23 (OrbitBST.node 15386423858 11 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 23730074168 163 (OrbitBST.node 23730071192 199 (OrbitBST.node 23729025624 4 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23733023384 190 (OrbitBST.node 23732832920 3 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))))) (OrbitBST.node 23736169016 225 (OrbitBST.node 23734137400 2 (OrbitBST.node 23733880472 2 (OrbitBST.node 23733213848 24 (OrbitBST.node 23733088856 115 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 23733219924 3 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 23734134424 2 (OrbitBST.node 23734039192 2 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 23736134296 220 (OrbitBST.node 23734268468 2 (OrbitBST.node 23734261400 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23736166040 235 (OrbitBST.node 23736136280 149 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 23736363572 112 (OrbitBST.node 23736358488 1 (OrbitBST.node 23736232504 118 (OrbitBST.node 23736231512 206 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 23736356504 6 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 23736362580 3 (OrbitBST.node 23736359480 68 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 23741602200 127 (OrbitBST.node 23741475224 106 (OrbitBST.node 23736365618 151 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23742522776 12 (OrbitBST.node 23741606292 213 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))))))) (OrbitBST.node 23834699416 40 (OrbitBST.node 23801377330 217 (OrbitBST.node 23800322648 155 (OrbitBST.node 23797179992 13 (OrbitBST.node 23744750932 64 (OrbitBST.node 23744746840 1 (OrbitBST.node 23742653844 233 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 23744747832 113 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 23744752017 215 (OrbitBST.node 23744750994 197 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 23800130200 224 (OrbitBST.node 23799876248 3 (OrbitBST.node 23797180984 13 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23800195672 0 (OrbitBST.node 23800132184 114 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 23801243224 0 (OrbitBST.node 23801147992 39 (OrbitBST.node 23800989272 234 (OrbitBST.node 23800326740 3 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 23801146008 5 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 23801180728 153 (OrbitBST.node 23801177752 228 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 23801371192 25 (OrbitBST.node 23801370200 7 (OrbitBST.node 23801244216 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23801375284 5 (OrbitBST.node 23801374292 3 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))))) (OrbitBST.node 23811859794 0 (OrbitBST.node 23808715154 39 (OrbitBST.node 23803472434 229 (OrbitBST.node 23803274840 165 (OrbitBST.node 23803243096 39 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 23803275832 177 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 23808711000 39 (OrbitBST.node 23808518552 39 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 23809762644 166 (OrbitBST.node 23809759544 104 (OrbitBST.node 23809631576 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23809763729 182 (OrbitBST.node 23809762706 119 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 23833749080 8 (OrbitBST.node 23833653848 40 (OrbitBST.node 23833495128 60 (OrbitBST.node 23833429656 58 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 23833651864 40 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 23833686584 65 (OrbitBST.node 23833683608 65 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 23833880148 3 (OrbitBST.node 23833877048 26 (OrbitBST.node 23833750072 8 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23833883186 78 (OrbitBST.node 23833881140 45 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))))) (OrbitBST.node 23942736276 232 (OrbitBST.node 23843317137 188 (OrbitBST.node 23837025842 156 (OrbitBST.node 23836796504 40 (OrbitBST.node 23834797624 8 (OrbitBST.node 23834702392 40 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 23834928692 128 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 23836829240 10 (OrbitBST.node 23836797496 40 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 23842268500 40 (OrbitBST.node 23842137432 8 (OrbitBST.node 23842071960 40 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23842269585 40 (OrbitBST.node 23842268562 40 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 23935463986 133 (OrbitBST.node 23935398452 207 (OrbitBST.node 23935206996 3 (OrbitBST.node 23845414225 8 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 23935365716 3 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 23935461940 5 (OrbitBST.node 23935460948 3 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 23937493556 186 (OrbitBST.node 23937492564 3 (OrbitBST.node 23937460820 3 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 23937559090 219 (OrbitBST.node 23937495602 138 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))))) (OrbitBST.node 28024907416 195 (OrbitBST.node 28023859864 0 (OrbitBST.node 23971017266 27 (OrbitBST.node 23943850385 12 (OrbitBST.node 23942801810 203 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 23971015220 5 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 28023796376 4 (OrbitBST.node 28023605912 4 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28023992916 4 (OrbitBST.node 28023986840 4 (OrbitBST.node 28023861848 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28024812184 59 (OrbitBST.node 28024653464 216 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 28029104692 2 (OrbitBST.node 28028050072 200 (OrbitBST.node 28025034392 1 (OrbitBST.node 28024910392 189 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 28025041460 142 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 28029097624 1 (OrbitBST.node 28028056148 185 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28031129240 1 (OrbitBST.node 28031103572 198 (OrbitBST.node 28031097496 191 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28031192728 6 (OrbitBST.node 28031136308 14 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))))))) (OrbitBST.node 30172325528 9 (OrbitBST.node 28098242132 122 (OrbitBST.node 28092143192 7 (OrbitBST.node 28039714132 1 (OrbitBST.node 28036438424 137 (OrbitBST.node 28031201842 218 (OrbitBST.node 28031198804 211 (OrbitBST.node 28031195704 110 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 28031199796 154 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 28031326772 71 (OrbitBST.node 28031325780 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28037490068 14 (OrbitBST.node 28036569492 221 (OrbitBST.node 28036442516 109 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 28037485976 1 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 28039714008 1 (OrbitBST.node 28037617044 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 28091919000 28 (OrbitBST.node 28091665048 72 (OrbitBST.node 28039715124 88 (OrbitBST.node 28039714194 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 28039715217 54 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 28091762264 84 (OrbitBST.node 28091696792 15 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28091953720 205 (OrbitBST.node 28091950744 223 (OrbitBST.node 28091920984 81 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28092017208 0 (OrbitBST.node 28092016216 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))))) (OrbitBST.node 28096140952 7 (OrbitBST.node 28095158872 0 (OrbitBST.node 28092150322 161 (OrbitBST.node 28092147284 196 (OrbitBST.node 28092144184 80 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 28092148276 16 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 28095099476 52 (OrbitBST.node 28095093400 170 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28095956564 105 (OrbitBST.node 28095289940 226 (OrbitBST.node 28095162964 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28096115284 56 (OrbitBST.node 28096109208 15 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 28096337492 7 (OrbitBST.node 28096210516 0 (OrbitBST.node 28096206424 0 (OrbitBST.node 28096148020 29 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 28096207416 0 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 28096213554 0 (OrbitBST.node 28096211508 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28098210388 31 (OrbitBST.node 28098206296 116 (OrbitBST.node 28096338484 30 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28098239032 100 (OrbitBST.node 28098238040 7 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))))) (OrbitBST.node 28128719410 97 (OrbitBST.node 28104598930 0 (OrbitBST.node 28103547224 0 (OrbitBST.node 28098435634 49 (OrbitBST.node 28098245170 62 (OrbitBST.node 28098243124 178 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 28098308658 0 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 28103485844 143 (OrbitBST.node 28103481752 123 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28103678354 87 (OrbitBST.node 28103678292 16 (OrbitBST.node 28103551378 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28104598868 0 (OrbitBST.node 28104595768 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 28128615064 42 (OrbitBST.node 28106823986 0 (OrbitBST.node 28104726836 131 (OrbitBST.node 28104599953 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 28104726929 54 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 28128462420 60 (OrbitBST.node 28106824017 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28128713272 66 (OrbitBST.node 28128653876 85 (OrbitBST.node 28128621140 42 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28128717364 91 (OrbitBST.node 28128716372 130 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))))) (OrbitBST.node 28137105809 41 (OrbitBST.node 28131766834 47 (OrbitBST.node 28131760696 47 (OrbitBST.node 28129669684 75 (OrbitBST.node 28128844340 45 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 28129764916 179 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 28131764788 47 (OrbitBST.node 28131763796 47 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 28137039252 43 (OrbitBST.node 28131862066 159 (OrbitBST.node 28131796532 126 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 28137104786 41 (OrbitBST.node 28137104724 41 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 30171474516 4 (OrbitBST.node 30171279960 4 (OrbitBST.node 30171024024 2 (OrbitBST.node 28138153361 222 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 30171277976 4 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 30171470424 4 (OrbitBST.node 30171343448 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30172137048 183 (OrbitBST.node 30172071576 2 (OrbitBST.node 30172039832 9 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30172295768 59 (OrbitBST.node 30172293784 9 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))))))) (OrbitBST.node 30185100628 1 (OrbitBST.node 30176712276 1 (OrbitBST.node 30175537748 61 (OrbitBST.node 30172522068 95 (OrbitBST.node 30172515992 6 (OrbitBST.node 30172391000 214 (OrbitBST.node 30172328504 57 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 30172391992 230 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 30172518968 32 (OrbitBST.node 30172517976 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30175468184 9 (OrbitBST.node 30172525106 169 (OrbitBST.node 30172523060 135 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30175533656 134 (OrbitBST.node 30175474260 17 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 30176579224 2 (OrbitBST.node 30176490068 2 (OrbitBST.node 30176331348 2 (OrbitBST.node 30175664724 209 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 30176483992 2 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 30176522804 2 (OrbitBST.node 30176515736 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30176585300 2 (OrbitBST.node 30176582200 2 (OrbitBST.node 30176581208 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30176588338 2 (OrbitBST.node 30176586292 2 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))))) (OrbitBST.node 30178810418 49 (OrbitBST.node 30178616916 73 (OrbitBST.node 30178610840 6 (OrbitBST.node 30178581080 63 (OrbitBST.node 30176713268 2 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 30178585172 193 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 30178613816 107 (OrbitBST.node 30178612824 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30178676312 6 (OrbitBST.node 30178619954 33 (OrbitBST.node 30178617908 175 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30178807380 6 (OrbitBST.node 30178683442 34 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 30184969560 1 (OrbitBST.node 30183926162 192 (OrbitBST.node 30183860628 17 (OrbitBST.node 30183856536 147 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 30183922008 150 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 30184053138 46 (OrbitBST.node 30184053076 231 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30184973714 152 (OrbitBST.node 30184973652 64 (OrbitBST.node 30184970552 132 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30185100504 1 (OrbitBST.node 30184974737 204 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))))) (OrbitBST.node 30251161938 176 (OrbitBST.node 30242581076 158 (OrbitBST.node 30239180376 141 (OrbitBST.node 30187197778 1 (OrbitBST.node 30185101620 69 (OrbitBST.node 30185100690 1 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 30185101713 89 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 30187198801 18 (OrbitBST.node 30187198770 18 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30239435320 157 (OrbitBST.node 30239434328 172 (OrbitBST.node 30239402584 82 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30242576984 120 (OrbitBST.node 30239631922 35 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 30243631666 144 (OrbitBST.node 30243625528 101 (OrbitBST.node 30243596884 5 (OrbitBST.node 30243592792 36 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 30243624536 7 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 30243629620 5 (OrbitBST.node 30243628628 146 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30245726770 37 (OrbitBST.node 30243822130 49 (OrbitBST.node 30243695154 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30250969490 174 (OrbitBST.node 30250965336 38 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))))) (OrbitBST.node 30277147192 53 (OrbitBST.node 30276131384 48 (OrbitBST.node 30275880532 58 (OrbitBST.node 30252210482 67 (OrbitBST.node 30252082514 0 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 30252210513 96 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 30276102740 42 (OrbitBST.node 30276098648 42 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30276137522 48 (OrbitBST.node 30276135476 48 (OrbitBST.node 30276134484 48 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30276327986 49 (OrbitBST.node 30276201010 70 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)))) (OrbitBST.node 30279280178 167 (OrbitBST.node 30277183028 98 (OrbitBST.node 30277151284 5 (OrbitBST.node 30277150292 86 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.node 30277153330 51 (OrbitBST.empty) (OrbitBST.empty))) (OrbitBST.node 30279248434 51 (OrbitBST.node 30277248562 173 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))) (OrbitBST.node 30284523921 43 (OrbitBST.node 30284522898 43 (OrbitBST.node 30284522836 43 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty)) (OrbitBST.node 30285636945 180 (OrbitBST.node 30284588370 41 (OrbitBST.empty) (OrbitBST.empty)) (OrbitBST.empty))))))))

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

private theorem orbits_ok_14 : checkY0 14 (degVec 14) pairCands = true := by rfl
private theorem orbits_ok_22 : checkY0 22 (degVec 22) pairCands = true := by rfl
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
    rcases hd with rfl | rfl | rfl | rfl
    · exact orbits_ok_14
    · exact orbits_ok_22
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

namespace R38H3Bridge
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
    ∀ m : Fin 32, pop7 m.val = 3 → m.val.testBit 0 = false →
      (if (3 &&& m.val) == 3 then 1 else 0) +
      (if (5 &&& m.val) == 5 then 1 else 0) +
      (if (10 &&& m.val) == 10 then 1 else 0) +
      (if (20 &&& m.val) == 20 then 1 else 0) ≤ 1 →
      m.val ∈ dCands := by decide

private theorem dCands_complete {s : Finset (Fin 7)} (hs : s ∈ U0.powersetCard 3)
    (h0s : (0 : Fin 7) ∉ s)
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
  have hb0 : (mask7 s).testBit 0 = false := by cases hb : (mask7 s).testBit 0; rfl; exact absurd ((mask7_testBit_iff s 0).mp hb) h0s
  exact dCands_aux ⟨mask7 s, hlt⟩ hpop hb0 hsub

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

private theorem bridge_h3_ordered
    (A D Y Z : Finset (Finset (Fin 7)))
    (hAeq : A = {{0, 5, 6}, {3, 5, 6}})
    (d0 : Finset (Fin 7)) (hDeq : D = {d0}) (hd0_in : d0 ∈ U0.powersetCard 3) (hd0_0 : (0 : Fin 7) ∉ d0)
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

private theorem bridge_h3_canon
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
    (hd0c : (D.filter (fun t => (0 : Fin 7) ∈ t)).card ≠ 1) :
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
  have hd0_0 : (0 : Fin 7) ∉ d0 := by
    rw [hDeq] at hd0c
    intro hin
    have : ({d0} : Finset (Finset (Fin 7))).filter (fun t => (0 : Fin 7) ∈ t) = {d0} := by
      ext x; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hin⟩⟩
    rw [this, card_singleton] at hd0c; exact hd0c rfl
  obtain ⟨y0, y1, y2, hy0, hy1, hy2, hylt, hYeq⟩ :=
    extract_pair_masks 5 (by decide) Y hY (by omega)
  obtain ⟨z0, z1, z2, hz0, hz1, hz2, hzlt, hZeq⟩ :=
    extract_pair_masks 6 (by decide) Z hZ (by omega)
  by_cases hlex : lexKey y0 y1 y2 ≤ lexKey z0 z1 z2
  · exact bridge_h3_ordered A D Y Z hAeq d0 hDeq hd0_in hd0_0 y0 y1 y2 z0 z1 z2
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
    refine bridge_h3_ordered A D Y' Z' hAeq d0 hDeq hd0_in hd0_0 z0 z1 z2 y0 y1 y2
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
    (hd0c : (D.filter (fun t => (0 : Fin 7) ∈ t)).card ≠ 1) :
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
  · exact bridge_h3_canon A D Y Z hD hY hZ hAD hYc hZc hdeg hsub hex hA2 h0in h3in hd0c
  · let f : Finset (Fin 7) → Finset (Fin 7) := fun s => s.image σ12
    have hT_eq : A.image f ∪ D.image f ∪ Y.image f ∪ Z.image f = (A ∪ D ∪ Y ∪ Z).image f := by
      simp only [image_union]
    have h0sym : σ12.symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact σ12_0.symm
    refine bridge_h3_canon (A.image f) (D.image f) (Y.image f) (Z.image f) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

end R38H3Bridge

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYc hZc _hTc hdeg hsub hex hA2 h0in hcond
  exact R38H3Bridge.bridge_main A D Y Z hA hD hY hZ hAD hYc hZc hdeg hsub hex hA2 h0in hcond.1 hcond.2
