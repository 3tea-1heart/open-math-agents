import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1_H1_R1

-- Proof of minimum-matchsticks-for-consecutive-squares.R3.H3.R1.H2.R1.H1.R1.H3
-- Credit: @ordinarybob
-- Disjoint 46-pair bucket [6, 24, 31, 41, 52, 56, 59, 71]: verified via energy-pruned branch-and-bound on ZMod 142.

namespace Stick142

open Finset

def cut (a : Nat) := (a &&& ((a - 1)))
def iso (a : Nat) := ((cut a) ^^^ a)
def posLUT : Nat := 0x4a4b0d4c1e0e444d641f230f7f45754e32650a2007241510868027462e763a4f7a331866000b422173081325381640113e8789815c288b47612f8377703b5e50537b2a346c198d675600490c1d4363227e743109061485262d39791700417212373f3d885b8a60826f5d52296b8c55481c627d3005842c780071363c5a5f6e516a541b7c042b0035596d691a030058680257010000
def topLUT : Nat := 0x131202111801051025170d000004070f09242216280c20001d0014031906260e00080a2329211e151a27000b2a1f1b002b1c2c2d00
def weightLUT : Nat := 0x3e00e601fa037a056607b50a670d6f10d0147e18741ca7211125a82a682f3d342539163e0542e547b04c5b50df552e59455d16609d63d566b469316b506d076e526f316fa06fa06f316e526d076b50693166b463d5609d5d165945552e50df4c5b47b042e53e05391634252f3d2a6825a821111ca71874147e10d00d6f0a6707b50566037a01fa00e6003e0000003e00e601fa037a056607b50a670d6f10d0147e18741ca7211125a82a682f3d342539163e0542e547b04c5b50df552e59455d16609d63d566b469316b506d076e526f316fa06fa06f316e526d076b50693166b463d5609d5d165945552e50df4c5b47b042e53e05391634252f3d2a6825a821111ca71874147e10d00d6f0a6707b50566037a01fa00e6003e0000
def wBitLUT : Nat := 0x3e00e601fa037a056607b50a670d6f10d0147e18741ca7211125a82a682f3d342539163e0542e547b04c5b50df552e59455d16609d63d566b469316b506d076e526f316fa06fa06f316e526d076b50693166b463d5609d5d16

def fstBit (p : Nat) := (((posLUT >>> ((8 * (((iso p) % 149)))))) &&& 255)
def topD (u : Nat) := (((topLUT >>> ((8 * (((iso u) % 53)))))) &&& 255)
def weight (x : Nat) := (((weightLUT >>> ((16 * x)))) &&& 65535)
def wBit (i : Nat) := (((wBitLUT >>> ((16 * i)))) &&& 65535)

def billExceedsAux : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, i, u, e, t, lim, rem =>
    Bool.rec
      (let bit := (u &&& 1)
       let u' := (u >>> 1)
       let i' := (i + 1)
       Bool.rec
         (billExceedsAux fuel i' u' e t lim rem)
         (let s := (e + (wBit i))
          Bool.rec
            (let d := (45 - i)
             Bool.rec
               (let t' := (t + 1)
                billExceedsAux fuel i' u' s t' ((7149 * ((t' * t')))) ((rem - d)))
               true (Nat.blt rem d))
            (billExceedsAux fuel i' u' s t lim rem)
            (Nat.ble s lim))
         (Nat.beq bit 1))
      false (Nat.beq u 0)

def billExceeds (u e t rem : Nat) : Bool :=
  billExceedsAux 45 0 u e t ((7149 * ((t * t)))) rem

def billValAux : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, acc => acc
  | fuel + 1, i, u, e, t, lim, acc =>
    Bool.rec
      (let bit := (u &&& 1)
       let u' := (u >>> 1)
       let i' := (i + 1)
       Bool.rec
         (billValAux fuel i' u' e t lim acc)
         (let s := (e + (wBit i))
          Bool.rec
            (let t' := (t + 1)
             billValAux fuel i' u' s t' ((7149 * ((t' * t')))) ((acc + ((45 - i)))))
            (billValAux fuel i' u' s t lim acc)
            (Nat.ble s lim))
         (Nat.beq bit 1))
      acc (Nat.beq u 0)

def billVal (u e t : Nat) : Nat :=
  billValAux 45 0 u e t ((7149 * ((t * t)))) 0

def allBits : Nat := 0x3fffffffffffffffffffffffffffffffffff
def slide (p d : Nat) : Nat :=
  (((((p ||| ((p <<< 142)))) >>> d)) &&& allBits)
def halo (p d : Nat) := ((slide p d) ||| (slide p ((142 - d))))
def holes (p y k : Nat) : Nat :=
  let a := (p ||| y)
  (allBits ^^^ ((a ||| (slide a k))))

def onlyAux (p thresh j : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, x, _ => x
  | fuel + 1, d, x, v =>
    Bool.rec
      (Bool.rec
        (let bit := (v &&& 1)
         let v' := (v >>> 1)
         let x' := Bool.rec x
           (let a := halo p d
            let a2 := Bool.rec ((a ||| (slide a j))) a (Nat.beq j 0)
            (x &&& a2))
           (Nat.beq bit 1)
         onlyAux p thresh j fuel ((d - 1)) x' v')
        x (Nat.ble d thresh))
      x (Bool.or (Nat.beq v 0) (Nat.beq x 0))

def crossList (x : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc =>
    let diff := Bool.rec ((((x + 142)) - p)) ((x - p)) (Nat.ble p x)
    crossList x ps ((acc + (weight diff)))

def visitAux (f : Nat → Bool) : Nat → Nat → Bool
  | 0, x => Nat.beq x 0
  | fuel + 1, x =>
    Bool.rec
      (Bool.rec false (visitAux f fuel (cut x)) (f (fstBit x)))
      true (Nat.beq x 0)

def mod142 (a : Nat) : Nat := Bool.rec ((a - 142)) a (Nat.blt a 142)

def step1 (next : Nat → Nat → List Nat → Nat → Nat → Nat → Nat → Bool)
    (x p r : Nat) (pl : List Nat) (u e n b : Nat) : Bool :=
  let q := ((slide p (mod142 ((x + 97)))) ||| (slide r (mod142 ((239 - x)))))
  next ((p ||| ((1 <<< x))))
    ((r ||| ((1 <<< (Bool.rec ((142 - x)) 0 (Nat.beq x 0))))))
    (x :: pl)
    ((u ^^^ ((u &&& q))))
    ((e + (crossList x pl 0))) ((n + 1)) b

def step2 (next : Nat → Nat → List Nat → Nat → Nat → Nat → Nat → Bool)
    (x k p r : Nat) (pl : List Nat) (u e n b : Nat) : Bool :=
  let q1 := ((slide p (mod142 ((x + 97)))) ||| (slide r (mod142 ((239 - x)))))
  let p1 := (p ||| ((1 <<< x)))
  let r1 := (r ||| ((1 <<< (Bool.rec ((142 - x)) 0 (Nat.beq x 0)))))
  let pl1 := x :: pl
  let u1 := (u ^^^ ((u &&& q1)))
  let e1 := (e + (crossList x pl 0))
  let x2 := mod142 ((x + k))
  let q2 := ((slide p1 (mod142 ((x2 + 97)))) ||| (slide r1 (mod142 ((239 - x2)))))
  next ((p1 ||| ((1 <<< x2))))
    ((r1 ||| ((1 <<< (Bool.rec ((142 - x2)) 0 (Nat.beq x2 0))))))
    (x2 :: pl1)
    ((u1 ^^^ ((u1 &&& q2))))
    ((e1 + (crossList x2 pl1 0))) ((n + 2)) b

def checkMask : Nat → Nat → Nat → Nat → List Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | fuel + 1, m, p, r, pl, u, e, n, b =>
    Bool.rec
      (let k := topD u
       Bool.rec
         (let b1 := (b - k)
          Bool.rec
            (let y := halo p k
             let v := cut u
             let c2 := billVal u e ((n + 2))
             Bool.rec false
               (Bool.rec
                 (let b2 := (b1 - k)
                  let c3 := billVal u e ((n + 3))
                  visitAux (fun x => step2 (checkMask fuel allBits) x k p r pl v e n b2) 142
                    ((m &&& (onlyAux p ((b2 - c3)) k 45 45 (holes p y k) v))))
                 true (Nat.ble ((b1 + 1)) ((k + c2))))
               (visitAux (fun x => step1 (checkMask fuel allBits) x p r pl v e n b1) 142
                 ((m &&& (onlyAux p ((b1 - c2)) 0 45 45 y v)))))
            true (billExceeds u e ((n + 1)) b1))
         true (Nat.blt b k))
      false (Nat.beq u 0)

def Fits (n a : ℕ) : Prop := ∀ i, a.testBit i = true → i < n

private lemma beq_t {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h
private lemma beq_f {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := fun he => by subst he; simp at h
private lemma ble_t {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
private lemma ble_f {a b : ℕ} (h : Nat.ble a b = false) : ¬ (a ≤ b) := fun hl => by
  have := Nat.ble_eq_true_of_le hl; rw [this] at h; cases h
private lemma blt_t {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
private lemma blt_f {a b : ℕ} (h : Nat.blt a b = false) : ¬ (a < b) := fun hl => by
  have := Nat.ble_eq_true_of_le hl; change Nat.blt a b = true at this; rw [this] at h; cases h

private lemma testBit_mul_pow_two (m i j : ℕ) :
    (m * 2 ^ i).testBit j = (decide (i ≤ j) && m.testBit (j - i)) := by
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]

private lemma exists_testBit_of_ne_zero {a : ℕ} (ha : a ≠ 0) : ∃ i, a.testBit i = true := by
  by_contra h
  push Not at h
  apply ha
  apply Nat.eq_of_testBit_eq
  intro i
  simpa using h i

private lemma low_bit_spec {a : ℕ} (ha : a ≠ 0) :
    ∃ i : ℕ, a.testBit i = true ∧ (∀ j < i, a.testBit j = false) ∧
      iso a = 2 ^ i ∧
      (∀ j, (cut a).testBit j = if j = i then false else a.testBit j) := by
  classical
  have hex := exists_testBit_of_ne_zero ha
  let i := Nat.find hex
  have hi : a.testBit i = true := Nat.find_spec hex
  have hlt : ∀ j < i, a.testBit j = false := by
    intro j hj
    cases h : a.testBit j with
    | false => rfl
    | true => exact (Nat.find_min hex hj h).elim
  have hdiv : 2 ^ i ∣ a := by
    rw [Nat.dvd_iff_mod_eq_zero]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hj : j < i
    · simp [hj, hlt j hj]
    · simp [hj]
  obtain ⟨q, hq⟩ := hdiv
  have hq_odd : q % 2 = 1 := by
    have hbit := hi
    rw [hq, mul_comm, testBit_mul_pow_two] at hbit
    simp only [le_refl, decide_true, Nat.sub_self, Bool.true_and, Nat.testBit_zero] at hbit
    simpa [decide_eq_true_eq] using hbit
  have hq_pos : 0 < q := by omega
  have ha_sub : a - 1 = (q - 1) * 2 ^ i + (2 ^ i - 1) := by
    have hpow : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    rw [hq]
    have : 2 ^ i * q = (q - 1) * 2 ^ i + 2 ^ i := by
      rw [Nat.sub_mul, one_mul, mul_comm]
      exact (Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hq_pos)).symm
    omega
  have hcut_eq : cut a = (q - 1) * 2 ^ i := by
    unfold cut
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land, ha_sub]
    by_cases hj : j < i
    · rw [hlt j hj, Bool.false_and, testBit_mul_pow_two]
      simp [show ¬ (i ≤ j) by omega]
    · have hij : i ≤ j := by omega
      have htb_sub : ((q - 1) * 2 ^ i + (2 ^ i - 1)).testBit j = ((q - 1) * 2 ^ i).testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv_eq : ((q - 1) * 2 ^ i + (2 ^ i - 1)) / 2 ^ j = ((q - 1) * 2 ^ i) / 2 ^ j := by
          obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 hij
          have hpow_pos : 0 < 2 ^ i := Nat.two_pow_pos i
          rw [hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          congr 1
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpow_pos, Nat.mul_div_cancel _ hpow_pos]
          have : (2 ^ i - 1) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          omega
        rw [hdiv_eq]
      rw [htb_sub]
      by_cases hjeq : j = i
      · subst hjeq
        rw [testBit_mul_pow_two]
        simp only [le_refl, decide_true, Nat.sub_self, Bool.true_and, Nat.testBit_zero]
        have h0 : (q - 1) % 2 = 0 := by omega
        rw [h0]; simp
      · have ha_hi : a.testBit j = ((q - 1) * 2 ^ i).testBit j := by
          rw [hq, mul_comm, testBit_mul_pow_two, testBit_mul_pow_two]
          simp only [hij, decide_true, Bool.true_and]
          have hq_div : q / 2 = (q - 1) / 2 := by omega
          have hsub : j - i = (j - i - 1) + 1 := by omega
          rw [hsub, Nat.testBit_succ, Nat.testBit_succ, hq_div]
        rw [ha_hi, Bool.and_self]
  have hcut_bit : ∀ j, (cut a).testBit j = if j = i then false else a.testBit j := by
    intro j
    rw [hcut_eq]
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, testBit_mul_pow_two]
      simp only [le_refl, decide_true, Nat.sub_self, Bool.true_and, Nat.testBit_zero]
      have h0 : (q - 1) % 2 = 0 := by omega
      rw [h0]; rfl
    · simp only [hj, ite_false]
      by_cases hlt' : j < i
      · rw [hlt j hlt', testBit_mul_pow_two]
        simp [show ¬ (i ≤ j) by omega]
      · have hij : i ≤ j := by omega
        rw [hq, mul_comm (2 ^ i) q, testBit_mul_pow_two, testBit_mul_pow_two]
        simp only [hij, decide_true, Bool.true_and]
        have hq_div : q / 2 = (q - 1) / 2 := by omega
        have hsub : j - i = (j - i - 1) + 1 := by omega
        rw [hsub, Nat.testBit_succ, Nat.testBit_succ, hq_div]
  have hiso : iso a = 2 ^ i := by
    unfold iso
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, hcut_bit j, Nat.testBit_two_pow]
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj, Ne.symm hj]
  exact ⟨i, hi, hlt, hiso, hcut_bit⟩

private lemma readPos : ∀ i : Fin 142,
    (((posLUT >>> ((8 * (((2 ^ i.val) % 149)))))) &&& 255) = i.val := by
  decide +kernel

private lemma readTop : ∀ i : Fin 45,
    (((topLUT >>> ((8 * (((2 ^ i.val) % 53)))))) &&& 255) = 45 - i.val := by
  decide +kernel

private lemma readWBit : ∀ i : Fin 45, wBit i.val = weight (45 - i.val) := by
  decide +kernel

private lemma weight_zero : weight 0 = 0 := rfl

private lemma weight_sym : ∀ d : Fin 142, weight d.val = weight ((142 - d.val) % 142) := by
  decide +kernel

private lemma weight_period : ∀ d : Fin 71, weight (d.val + 71) = weight d.val := by
  decide +kernel

private lemma pos_spec {p : ℕ} (hp : Fits 142 p) (hne : p ≠ 0) :
    fstBit p < 142 ∧ p.testBit (fstBit p) = true ∧
      ∀ j, (cut p).testBit j = if j = fstBit p then false else p.testBit j := by
  obtain ⟨i, hi, _, hiso, hcut⟩ := low_bit_spec hne
  have hi142 : i < 142 := hp i hi
  have hf : fstBit p = i := by
    unfold fstBit
    rw [hiso]
    exact readPos ⟨i, hi142⟩
  rw [hf]
  exact ⟨hi142, hi, hcut⟩

private lemma topD_spec {u : ℕ} (hu : Fits 45 u) (hne : u ≠ 0) :
    1 ≤ topD u ∧ topD u ≤ 45 ∧ u.testBit (45 - topD u) = true ∧
      (∀ d, topD u < d → d ≤ 45 → u.testBit (45 - d) = false) ∧
      (∀ j, (cut u).testBit j = if j = 45 - topD u then false else u.testBit j) := by
  obtain ⟨i, hi, hlt, hiso, hcut⟩ := low_bit_spec hne
  have hi45 : i < 45 := hu i hi
  have ht : topD u = 45 - i := by
    unfold topD
    rw [hiso]
    exact readTop ⟨i, hi45⟩
  have h45 : 45 - topD u = i := by omega
  refine ⟨by omega, by omega, by rwa [h45], ?_, ?_⟩
  · intro d hd1 hd2
    exact hlt (45 - d) (by omega)
  · intro j
    rw [h45]
    exact hcut j

private lemma Fits.cut {n a : ℕ} (ha : Fits n a) : Fits n (cut a) := by
  intro i hi
  by_cases hne : a = 0
  · subst hne; change (0 &&& 0).testBit i = true at hi; simp at hi
  · obtain ⟨k, _, _, _, hcut⟩ := low_bit_spec hne
    rw [hcut] at hi
    by_cases h : i = k
    · rw [if_pos h] at hi; cases hi
    · rw [if_neg h] at hi; exact ha i hi

private lemma Fits.land_left {n a b : ℕ} (ha : Fits n a) : Fits n ((a &&& b)) := by
  intro i hi
  rw [Nat.testBit_land, Bool.and_eq_true] at hi
  exact ha i hi.1

private lemma Fits.land_right {n a b : ℕ} (hb : Fits n b) : Fits n ((a &&& b)) := by
  intro i hi
  rw [Nat.testBit_land, Bool.and_eq_true] at hi
  exact hb i hi.2

private lemma Fits.xor_land {n a b : ℕ} (ha : Fits n a) : Fits n ((a ^^^ ((a &&& b)))) := by
  intro i hi
  rw [Nat.testBit_xor, Nat.testBit_land] at hi
  cases h : a.testBit i with
  | false => simp [h] at hi
  | true => exact ha i h

lemma testBit_allBits (i : ℕ) : allBits.testBit i = true ↔ i < 142 := by
  have hall : allBits = 2 ^ 142 - 1 := by decide
  rw [hall, Nat.testBit_two_pow_sub_one]
  simp

private lemma fits_allBits : Fits 142 allBits := fun i hi => (testBit_allBits i).mp hi

private lemma testBit_slide {p d i : ℕ} (hp : Fits 142 p) (hd : d < 142) :
    (slide p d).testBit i = true ↔ i < 142 ∧ p.testBit ((i + d) % 142) = true := by
  unfold slide
  rw [Nat.testBit_land, Bool.and_eq_true, testBit_allBits, Nat.testBit_shiftRight,
    Nat.add_comm d i, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft]
  constructor
  · rintro ⟨h1, hi⟩
    refine ⟨hi, ?_⟩
    rcases h1 with h1 | h1
    · have hlt : i + d < 142 := hp _ h1
      rwa [Nat.mod_eq_of_lt hlt]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hmod : (i + d) % 142 = i + d - 142 := by omega
      rw [hmod]
      exact h1.2
  · rintro ⟨hi, hp'⟩
    refine ⟨?_, hi⟩
    by_cases hlt : i + d < 142
    · left; rwa [Nat.mod_eq_of_lt hlt] at hp'
    · right
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      have hmod : (i + d) % 142 = i + d - 142 := by omega
      rwa [hmod] at hp'

private lemma fits_slide {p d : ℕ} : Fits 142 (slide p d) := by
  unfold slide
  exact fits_allBits.land_right

private lemma fits_halo {p d : ℕ} : Fits 142 (halo p d) := by
  intro i hi
  unfold halo at hi
  rw [Nat.testBit_lor, Bool.or_eq_true] at hi
  rcases hi with h | h
  · exact fits_slide i h
  · exact fits_slide i h

def psiP (t : Nat) : Nat :=
  match t % 71 with
  | 0 => 40
  | 1 => 40
  | 2 => 40
  | 3 => 39
  | 4 => 39
  | 5 => 38
  | 6 => 37
  | 7 => 36
  | 8 => 35
  | 9 => 34
  | 10 => 33
  | 11 => 31
  | 12 => 30
  | 13 => 28
  | 14 => 27
  | 15 => 25
  | 16 => 23
  | 17 => 21
  | 18 => 20
  | 19 => 18
  | 20 => 16
  | 21 => 14
  | 22 => 13
  | 23 => 11
  | 24 => 9
  | 25 => 8
  | 26 => 7
  | 27 => 5
  | 28 => 4
  | 29 => 3
  | 30 => 2
  | 31 => 2
  | 32 => 1
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 1
  | 40 => 2
  | 41 => 2
  | 42 => 3
  | 43 => 4
  | 44 => 5
  | 45 => 7
  | 46 => 8
  | 47 => 9
  | 48 => 11
  | 49 => 13
  | 50 => 14
  | 51 => 16
  | 52 => 18
  | 53 => 20
  | 54 => 21
  | 55 => 23
  | 56 => 25
  | 57 => 27
  | 58 => 28
  | 59 => 30
  | 60 => 31
  | 61 => 33
  | 62 => 34
  | 63 => 35
  | 64 => 36
  | 65 => 37
  | 66 => 38
  | 67 => 39
  | 68 => 39
  | 69 => 40
  | 70 => 40
  | _ => 0
def waveAmp (t : ZMod 71) : ℤ := (psiP t.val : ℤ) - 20

private lemma psiP_mod (n : ℕ) : psiP (n % 71) = psiP n := by
  unfold psiP; rw [Nat.mod_mod]

private def sumRangeN (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, n + 1 => f lo + sumRangeN f (lo + 1) n

private lemma sumRangeN_eq (f : ℕ → ℕ) : ∀ n lo, sumRangeN f lo n = ∑ i ∈ Finset.Ico lo (lo + n), f i
  | 0, lo => by simp [sumRangeN]
  | n + 1, lo => by
    simp only [sumRangeN, sumRangeN_eq f n (lo + 1)]
    have hsplit : Finset.Ico lo (lo + (n + 1)) = insert lo (Finset.Ico (lo + 1) (lo + 1 + n)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]

private def checkCorrRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    Bool.and
      (Nat.beq (sumRangeN (fun t => psiP (t + lo) * psiP t) 0 71 + weight lo) 42618)
      (checkCorrRange (lo + 1) n)

private lemma checkCorrRange_sound : ∀ n lo d, lo ≤ d → d < lo + n → checkCorrRange lo n = true →
    sumRangeN (fun t => psiP (t + d) * psiP t) 0 71 + weight d = 42618
  | 0, _, _, h1, h2, _ => by omega
  | n + 1, lo, d, h1, h2, hchk => by
    simp only [checkCorrRange, Bool.and_eq_true] at hchk
    by_cases heq : d = lo
    · subst heq; exact beq_t hchk.1
    · exact checkCorrRange_sound n (lo + 1) d (by omega) (by omega) hchk.2

private lemma checkCorr_0 : checkCorrRange 0 18 = true := by decide +kernel
private lemma checkCorr_1 : checkCorrRange 18 18 = true := by decide +kernel
private lemma checkCorr_2 : checkCorrRange 36 18 = true := by decide +kernel
private lemma checkCorr_3 : checkCorrRange 54 17 = true := by decide +kernel

private lemma checkCorrNat_sound (d : ℕ) (hd : d < 71) :
    sumRangeN (fun t => psiP (t + d) * psiP t) 0 71 + weight d = 42618 := by
  by_cases h1 : d < 18
  · exact checkCorrRange_sound 18 0 d (by omega) h1 checkCorr_0
  by_cases h2 : d < 36
  · exact checkCorrRange_sound 18 18 d (by omega) h2 checkCorr_1
  by_cases h3 : d < 54
  · exact checkCorrRange_sound 18 36 d (by omega) h3 checkCorr_2
  · exact checkCorrRange_sound 17 54 d (by omega) (by omega) checkCorr_3

private lemma sumPsiP_ok : sumRangeN psiP 0 71 = 1418 := by decide +kernel

private lemma sum_zmod71_nat (f : ZMod 71 → ℕ) :
    ∑ t : ZMod 71, f t = sumRangeN (fun i => f (i : ZMod 71)) 0 71 := by
  rw [sumRangeN_eq, zero_add]
  let e : Fin 71 ≃ ZMod 71 := ZMod.finEquiv 71
  have heq : ∑ i : Fin 71, f (i.val : ZMod 71) = ∑ t : ZMod 71, f t :=
    Fintype.sum_equiv e _ _ (fun i => by
      congr 1
      apply ZMod.val_injective 71
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
      rfl)
  rw [← heq, Fin.sum_univ_eq_sum_range (fun i => f (i : ZMod 71)) 71, Nat.Ico_zero_eq_range]

private lemma sum_psiP_zmod71 : ∑ t : ZMod 71, psiP t.val = 1418 := by
  rw [sum_zmod71_nat (fun t => psiP t.val)]
  have hfn : (fun i : ℕ => psiP ((i : ZMod 71)).val) = psiP := by
    funext i; rw [ZMod.val_natCast, psiP_mod]
  rw [hfn]
  exact sumPsiP_ok

private lemma corr71 (d : ℕ) (hd : d < 71) :
    (14298 : ℤ) - ∑ t : ZMod 71, waveAmp (t + (d : ZMod 71)) * waveAmp t = (weight d : ℤ) := by
  have hnat : ∑ t : ZMod 71, psiP (t + (d : ZMod 71)).val * psiP t.val + weight d = 42618 := by
    rw [sum_zmod71_nat (fun t => psiP (t + (d : ZMod 71)).val * psiP t.val)]
    have hfn : (fun i : ℕ => psiP (((i : ZMod 71) + (d : ZMod 71))).val * psiP ((i : ZMod 71)).val) =
        (fun i : ℕ => psiP (i + d) * psiP i) := by
      funext i
      rw [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast, psiP_mod, psiP_mod]
    rw [hfn]
    exact checkCorrNat_sound d hd
  have hshift : ∑ t : ZMod 71, psiP (t + (d : ZMod 71)).val = 1418 := by
    rw [Fintype.sum_equiv (Equiv.addRight (d : ZMod 71))
      (fun t => psiP (t + (d : ZMod 71)).val) (fun t => psiP t.val) (fun _ => rfl)]
    exact sum_psiP_zmod71
  have hexp : ∑ t : ZMod 71, waveAmp (t + (d : ZMod 71)) * waveAmp t =
      (∑ t : ZMod 71, (psiP (t + (d : ZMod 71)).val * psiP t.val : ℤ))
      - 20 * (∑ t : ZMod 71, (psiP (t + (d : ZMod 71)).val : ℤ))
      - 20 * (∑ t : ZMod 71, (psiP t.val : ℤ)) + 28400 := by
    have hterm : ∀ t : ZMod 71, waveAmp (t + (d : ZMod 71)) * waveAmp t =
        ((psiP (t + (d : ZMod 71)).val * psiP t.val : ℤ)
          - 20 * (psiP (t + (d : ZMod 71)).val : ℤ)
          - 20 * (psiP t.val : ℤ)) + 400 := by
      intro t; unfold waveAmp; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const]
  have h1 : (∑ t : ZMod 71, (psiP (t + (d : ZMod 71)).val * psiP t.val : ℤ)) + (weight d : ℤ) = 42618 := by
    exact_mod_cast hnat
  have h2 : (∑ t : ZMod 71, (psiP (t + (d : ZMod 71)).val : ℤ)) = 1418 := by
    exact_mod_cast hshift
  have h3 : (∑ t : ZMod 71, (psiP t.val : ℤ)) = 1418 := by
    exact_mod_cast sum_psiP_zmod71
  linarith

private lemma corr142 (d : ℕ) (hd : d < 142) :
    (14298 : ℤ) - ∑ t : ZMod 71, waveAmp (t + (d : ZMod 71)) * waveAmp t = (weight d : ℤ) := by
  by_cases h : d < 71
  · exact corr71 d h
  · have hlt : d - 71 < 71 := by omega
    have h71 : (d : ZMod 71) = ((d - 71 : ℕ) : ZMod 71) := by
      have hd_eq : d = (d - 71) + 71 := by omega
      conv_lhs => rw [hd_eq]
      rw [Nat.cast_add]
      have hz : ((71 : ℕ) : ZMod 71) = 0 := by decide
      rw [hz, add_zero]
    rw [h71]
    have hc := corr71 (d - 71) hlt
    have hp := weight_period ⟨d - 71, hlt⟩
    rw [show d - 71 + 71 = d by omega] at hp
    simpa [hp] using hc

private def wavePhase : ZMod 142 →+* ZMod 71 :=
  ZMod.castHom (by decide : 71 ∣ 142) (ZMod 71)

private lemma wavePhase_nat (x : ZMod 142) : wavePhase x = (x.val : ZMod 71) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact map_natCast wavePhase x.val

private lemma waveDot (x y : ZMod 142) :
    (14298 : ℤ) - ∑ t : ZMod 71, waveAmp (t + wavePhase x) * waveAmp (t + wavePhase y) =
      (weight (x - y).val : ℤ) := by
  have hsub : ∑ t : ZMod 71, waveAmp (t + wavePhase x) * waveAmp (t + wavePhase y) =
      ∑ t : ZMod 71, waveAmp (t + wavePhase (x - y)) * waveAmp t := by
    let e : ZMod 71 ≃ ZMod 71 := Equiv.addRight (wavePhase y)
    exact Fintype.sum_equiv e
      (fun t => waveAmp (t + wavePhase x) * waveAmp (t + wavePhase y))
      (fun t => waveAmp (t + wavePhase (x - y)) * waveAmp t)
      (fun t => by
        dsimp only [e]
        have harg : t + wavePhase x = (t + wavePhase y) + wavePhase (x - y) := by
          rw [map_sub]; ring
        rw [harg]; rfl)
  rw [hsub, wavePhase_nat]
  exact corr142 (x - y).val (ZMod.val_lt _)

private lemma weightFlip (x y : ZMod 142) : weight (x - y).val = weight (y - x).val := by
  have h := weight_sym ⟨(x - y).val, ZMod.val_lt _⟩
  have heq : ((142 - (x - y).val) % 142) = (y - x).val := by
    have hsum : ((x - y) + (y - x) : ZMod 142) = 0 := by ring
    have hval := congrArg ZMod.val hsum
    rw [ZMod.val_add, ZMod.val_zero] at hval
    have h1 := ZMod.val_lt (x - y)
    have h2 := ZMod.val_lt (y - x)
    omega
  rw [heq] at h
  exact h

def pairCost (A : Finset (ZMod 142)) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ A, if x.val < y.val then weight (x - y).val else 0

private lemma two_mul_pairCost (A : Finset (ZMod 142)) :
    2 * pairCost A = ∑ x ∈ A, ∑ y ∈ A, weight (x - y).val := by
  have hsplit : ∀ x ∈ A, ∑ y ∈ A, weight (x - y).val =
      (∑ y ∈ A, if x.val < y.val then weight (x - y).val else 0) +
      (∑ y ∈ A, if y.val < x.val then weight (x - y).val else 0) := by
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rcases lt_trichotomy x.val y.val with h | h | h
    · simp [h, not_lt_of_gt h]
    · have hxy : x = y := ZMod.val_injective 142 h
      subst hxy
      simp [weight_zero]
    · simp [h, not_lt_of_gt h]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hswap : (∑ x ∈ A, ∑ y ∈ A, if y.val < x.val then weight (x - y).val else 0) = pairCost A := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : y.val < x.val
    · simp [h, weightFlip]
    · simp [h]
  rw [hswap]
  unfold pairCost
  omega

private lemma pairInsert (P : Finset (ZMod 142)) (x : ZMod 142) (hx : x ∉ P) :
    pairCost (insert x P) = pairCost P + ∑ y ∈ P, weight (x - y).val := by
  have h2 := two_mul_pairCost (insert x P)
  have h2P := two_mul_pairCost P
  rw [Finset.sum_insert hx] at h2
  have hinner : (∑ a ∈ P, ∑ y ∈ insert x P, weight (a - y).val) =
      (∑ a ∈ P, weight (x - a).val) + ∑ a ∈ P, ∑ y ∈ P, weight (a - y).val := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_insert hx, weightFlip a x]
  rw [Finset.sum_insert hx, sub_self, ZMod.val_zero, weight_zero, zero_add, hinner] at h2
  omega

private lemma pairUpper (A : Finset (ZMod 142)) :
    pairCost A ≤ 7149 * A.card ^ 2 := by
  have hsq : (0 : ℤ) ≤ ∑ t : ZMod 71, (∑ x ∈ A, waveAmp (t + wavePhase x)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ t : ZMod 71, (∑ x ∈ A, waveAmp (t + wavePhase x)) ^ 2) =
      ∑ x ∈ A, ∑ y ∈ A, ∑ t : ZMod 71, waveAmp (t + wavePhase x) * waveAmp (t + wavePhase y) := by
    have h1 : ∀ t : ZMod 71, (∑ x ∈ A, waveAmp (t + wavePhase x)) ^ 2 =
        ∑ x ∈ A, ∑ y ∈ A, waveAmp (t + wavePhase x) * waveAmp (t + wavePhase y) := by
      intro t
      rw [sq, Finset.sum_mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
  have hsum : (∑ x ∈ A, ∑ y ∈ A, (weight (x - y).val : ℤ)) =
      14298 * (A.card : ℤ) ^ 2 -
        ∑ x ∈ A, ∑ y ∈ A, ∑ t : ZMod 71, waveAmp (t + wavePhase x) * waveAmp (t + wavePhase y) := by
    have hsub : (∑ x ∈ A, ∑ y ∈ A, (weight (x - y).val : ℤ)) =
        ∑ x ∈ A, ∑ y ∈ A, ((14298 : ℤ) - ∑ t : ZMod 71, waveAmp (t + wavePhase x) * waveAmp (t + wavePhase y)) := by
      apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
      exact (waveDot x y).symm
    rw [hsub]
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    simp [Finset.sum_const]; ring
  have hleZ : (∑ x ∈ A, ∑ y ∈ A, (weight (x - y).val : ℤ)) ≤ 14298 * (A.card : ℤ) ^ 2 := by
    rw [hsum, ← hexp]; linarith
  have hleN : (∑ x ∈ A, ∑ y ∈ A, weight (x - y).val) ≤ 14298 * A.card ^ 2 := by
    exact_mod_cast hleZ
  rw [← two_mul_pairCost] at hleN
  omega

def NoPair (P : Finset (ZMod 142)) (u : ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 45 → u.testBit (45 - d) = true →
    ∀ x ∈ P, (x + (d : ZMod 142)) ∉ P

private lemma shortArc_add (u : ZMod 142) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 45) :
    min (u - (u + (d : ZMod 142))).val ((u + (d : ZMod 142)) - u).val = d := by
  have h1 : (u + (d : ZMod 142)) - u = (d : ZMod 142) := by ring
  have h2 : u - (u + (d : ZMod 142)) = ((142 - d : ℕ) : ZMod 142) := by
    have hsum : ((142 - d : ℕ) : ZMod 142) + (d : ZMod 142) = 0 := by
      rw [← Nat.cast_add, show 142 - d + d = 142 by omega]
      decide
    apply eq_of_sub_eq_zero
    calc (u - (u + (d : ZMod 142))) - ((142 - d : ℕ) : ZMod 142)
        = -(((142 - d : ℕ) : ZMod 142) + (d : ZMod 142)) := by ring
      _ = -0 := by rw [hsum]
      _ = 0 := neg_zero
  rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private lemma energyBound (P A : Finset (ZMod 142)) (D : Finset ℕ)
    (hPA : P ⊆ A) (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ 45)
    (hnew : ∀ d ∈ D, ∃ u ∈ A, u + (d : ZMod 142) ∈ A ∧ ¬ (u ∈ P ∧ u + (d : ZMod 142) ∈ P)) :
    pairCost P + ∑ d ∈ D, weight d ≤ 7149 * A.card ^ 2 := by
  classical
  have hchoose : ∀ d : ℕ, d ∈ D → ∃ ab : ZMod 142 × ZMod 142,
      ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1.val < ab.2.val ∧
      ¬ (ab.1 ∈ P ∧ ab.2 ∈ P) ∧
      min (ab.1 - ab.2).val (ab.2 - ab.1).val = d ∧
      weight (ab.1 - ab.2).val = weight d := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := hD d hd
    obtain ⟨u, huA, hvA, hnotP⟩ := hnew d hd
    let v : ZMod 142 := u + (d : ZMod 142)
    have hne : u ≠ v := by
      intro heq
      have h0 : (d : ZMod 142) = 0 := by
        calc (d : ZMod 142) = v - u := by dsimp only [v]; ring
          _ = 0 := by rw [heq, sub_self]
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have harc : min (u - v).val (v - u).val = d := shortArc_add u d hd1 hd2
    have hwuv : weight (u - v).val = weight d := by
      rw [weightFlip u v]
      have hvu : v - u = (d : ZMod 142) := by dsimp only [v]; ring
      rw [hvu, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rcases lt_or_gt_of_ne (fun h => hne (ZMod.val_injective 142 h)) with hlt | hgt
    · exact ⟨(u, v), huA, hvA, hlt, hnotP, harc, hwuv⟩
    · refine ⟨(v, u), hvA, huA, hgt, fun ⟨h1, h2⟩ => hnotP ⟨h2, h1⟩, ?_, ?_⟩
      · rw [min_comm]; exact harc
      · rw [weightFlip v u]; exact hwuv
  choose f hf using fun d : D => hchoose d.1 d.2
  let E_all : Finset (ZMod 142 × ZMod 142) := (A ×ˢ A).filter fun ab => ab.1.val < ab.2.val
  let E_P : Finset (ZMod 142 × ZMod 142) := (P ×ˢ P).filter fun ab => ab.1.val < ab.2.val
  let E_new : Finset (ZMod 142 × ZMod 142) := D.attach.image f
  have hEP_sub : E_P ⊆ E_all := by
    intro ab hab
    simp only [E_P, E_all, mem_filter, mem_product] at hab ⊢
    exact ⟨⟨hPA hab.1.1, hPA hab.1.2⟩, hab.2⟩
  have hEnew_sub : E_new ⊆ E_all := by
    intro ab hab
    obtain ⟨d, _, rfl⟩ := mem_image.mp hab
    have hfd := hf d
    simp only [E_all, mem_filter, mem_product]
    exact ⟨⟨hfd.1, hfd.2.1⟩, hfd.2.2.1⟩
  have hdisj : Disjoint E_P E_new := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    obtain ⟨d, _, rfl⟩ := mem_image.mp h2
    simp only [E_P, mem_filter, mem_product] at h1
    exact (hf d).2.2.2.1 h1.1
  have hinj : Function.Injective f := by
    intro d1 d2 heq
    have h1 := (hf d1).2.2.2.2.1
    have h2 := (hf d2).2.2.2.2.1
    rw [heq] at h1
    exact Subtype.ext (h1.symm.trans h2)
  have hsum_all : ∑ ab ∈ E_all, weight (ab.1 - ab.2).val = pairCost A := by
    unfold E_all pairCost
    rw [Finset.sum_filter, Finset.sum_product]
  have hsum_P : ∑ ab ∈ E_P, weight (ab.1 - ab.2).val = pairCost P := by
    unfold E_P pairCost
    rw [Finset.sum_filter, Finset.sum_product]
  have hsum_new : ∑ ab ∈ E_new, weight (ab.1 - ab.2).val = ∑ d ∈ D, weight d := by
    unfold E_new
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    calc ∑ d ∈ D.attach, weight ((f d).1 - (f d).2).val
        = ∑ d ∈ D.attach, weight d.1 := Finset.sum_congr rfl fun d _ => (hf d).2.2.2.2.2
      _ = ∑ d ∈ D, weight d := Finset.sum_attach D weight
  have hsub_union : E_P ∪ E_new ⊆ E_all := Finset.union_subset hEP_sub hEnew_sub
  have hle : pairCost P + ∑ d ∈ D, weight d ≤ pairCost A := by
    rw [← hsum_P, ← hsum_new, ← Finset.sum_union hdisj, ← hsum_all]
    exact Finset.sum_le_sum_of_subset hsub_union
  exact hle.trans (pairUpper A)

private lemma billExceedsAux_iff (fuel i u e t lim rem acc : ℕ) :
    billExceedsAux fuel i u e t lim rem = true ↔
      acc + rem < billValAux fuel i u e t lim acc := by
  induction fuel generalizing i u e t lim rem acc with
  | zero => simp [billExceedsAux, billValAux]
  | succ f ih =>
    simp only [billExceedsAux, billValAux]
    cases h0 : Nat.beq u 0 with
    | true => simp
    | false =>
      simp only []
      cases hbit : Nat.beq ((u &&& 1)) 1 with
      | false =>
        simp only []
        exact ih ((i + 1)) ((u >>> 1)) e t lim rem acc
      | true =>
        simp only []
        cases hle : Nat.ble ((e + (wBit i))) lim with
        | true =>
          simp only []
          exact ih ((i + 1)) ((u >>> 1)) ((e + (wBit i))) t lim rem acc
        | false =>
          simp only []
          cases hlt : Nat.blt rem ((45 - i)) with
          | true =>
            have hlt' : rem < 45 - i := blt_t hlt
            have hmono : ∀ (ff ii uu ee tt ll aa : ℕ), aa ≤ billValAux ff ii uu ee tt ll aa := by
              intro ff
              induction ff with
              | zero => intro _ _ _ _ _ aa; exact le_rfl
              | succ ff' ih' =>
                intro ii uu ee tt ll aa
                simp only [billValAux]
                cases Nat.beq uu 0 <;> simp only []
                · cases Nat.beq ((uu &&& 1)) 1 <;> simp only []
                  · exact ih' _ _ _ _ _ _
                  · cases Nat.ble ((ee + (wBit ii))) ll <;> simp only []
                    · exact le_trans (Nat.le_add_right aa _) (ih' _ _ _ _ _ _)
                    · exact ih' _ _ _ _ _ _
                · exact le_rfl
            have hge := hmono f ((i + 1)) ((u >>> 1)) ((e + (wBit i)))
              ((t + 1)) ((7149 * ((((t + 1)) * ((t + 1))))))
              ((acc + ((45 - i))))
            simp only [true_iff]
            omega
          | false =>
            have hge' : 45 - i ≤ rem := by
              have : ¬ (rem < 45 - i) := blt_f hlt
              omega
            rw [ih ((i + 1)) ((u >>> 1)) ((e + (wBit i)))
              ((t + 1)) ((7149 * ((((t + 1)) * ((t + 1))))))
              ((rem - ((45 - i)))) ((acc + ((45 - i))))]
            have heq : (acc + ((45 - i))) + (rem - ((45 - i))) = acc + rem := by omega
            rw [heq]

private lemma billExceeds_iff (u e t rem : ℕ) :
    billExceeds u e t rem = true ↔ rem < billVal u e t := by
  unfold billExceeds billVal
  simpa using billExceedsAux_iff 45 0 u e t ((7149 * ((t * t)))) rem 0

private def sufSet (fuel i u : ℕ) : Finset ℕ :=
  ((Finset.range fuel).filter fun j => u.testBit j = true).image fun j => 45 - (i + j)

private lemma billValAux_le (M : ℕ → ℕ) (hM_anti : ∀ a b, a ≤ b → M b ≤ M a) :
    ∀ (fuel i u e t acc : ℕ), i + fuel = 45 →
      (∀ k, 1 ≤ k → k ≤ fuel →
        e + ∑ d ∈ (sufSet fuel i u).filter (fun d => k ≤ d), weight d ≤ 7149 * (M k) ^ 2) →
      billValAux fuel i u e t ((7149 * ((t * t)))) acc ≤
        acc + ∑ k ∈ Icc 1 fuel, (M k - t)
  | 0, _, _, _, _, acc, _, _ => by simp [billValAux]
  | fuel + 1, i, u, e, t, acc, hif, hbound => by
    simp only [billValAux]
    cases h0 : Nat.beq u 0 with
    | true => exact Nat.le_add_right _ _
    | false =>
      simp only []
      have hstep_set_0 : u.testBit 0 = false →
          sufSet (fuel + 1) i u = sufSet fuel (i + 1) ((u >>> 1)) := by
        intro hb0
        ext d
        simp only [sufSet, mem_image, mem_filter, mem_range]
        constructor
        · rintro ⟨j, ⟨hj, hjb⟩, rfl⟩
          cases j with
          | zero => rw [hb0] at hjb; cases hjb
          | succ j' =>
            refine ⟨j', ⟨by omega, ?_⟩, by omega⟩
            simpa [Nat.testBit_shiftRight, Nat.add_comm] using hjb
        · rintro ⟨j', ⟨hj', hjb'⟩, rfl⟩
          refine ⟨j' + 1, ⟨by omega, ?_⟩, by omega⟩
          simpa [Nat.testBit_shiftRight, Nat.add_comm] using hjb'
      have hstep_set_1 : u.testBit 0 = true →
          sufSet (fuel + 1) i u = insert (45 - i) (sufSet fuel (i + 1) ((u >>> 1))) ∧
          (45 - i) ∉ sufSet fuel (i + 1) ((u >>> 1)) := by
        intro hb0
        constructor
        · ext d
          simp only [sufSet, mem_insert, mem_image, mem_filter, mem_range]
          constructor
          · rintro ⟨j, ⟨hj, hjb⟩, rfl⟩
            cases j with
            | zero => left; omega
            | succ j' =>
              right
              refine ⟨j', ⟨by omega, ?_⟩, by omega⟩
              simpa [Nat.testBit_shiftRight, Nat.add_comm] using hjb
          · rintro (rfl | ⟨j', ⟨hj', hjb'⟩, rfl⟩)
            · exact ⟨0, ⟨by omega, hb0⟩, by omega⟩
            · refine ⟨j' + 1, ⟨by omega, ?_⟩, by omega⟩
              simpa [Nat.testBit_shiftRight, Nat.add_comm] using hjb'
        · simp only [sufSet, mem_image, mem_filter, mem_range, not_exists, not_and]
          intro j' hj' _
          omega
      have hbit_eq : Nat.beq ((u &&& 1)) 1 = u.testBit 0 := by
        rw [Nat.testBit_zero]
        have h1 : (u &&& 1) = u % 2 := Nat.and_one_is_mod u
        rw [h1]
        cases h : u % 2 with
        | zero => rfl
        | succ m =>
          have hm : m = 0 := by have := Nat.mod_lt u (by decide : 0 < 2); omega
          subst hm; rfl
      rw [hbit_eq]
      cases hb0 : u.testBit 0 with
      | false =>
        simp only []
        have hs := hstep_set_0 hb0
        have hih := billValAux_le M hM_anti fuel (i + 1) ((u >>> 1)) e t acc (by omega)
          (fun k hk1 hk2 => by rw [← hs]; exact hbound k hk1 (by omega))
        have htop : ∑ k ∈ Icc 1 fuel, (M k - t) ≤ ∑ k ∈ Icc 1 (fuel + 1), (M k - t) := by
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ fuel + 1)]
          exact Nat.le_add_right _ _
        exact hih.trans (Nat.add_le_add_left htop acc)
      | true =>
        simp only []
        obtain ⟨hs, hnotmem⟩ := hstep_set_1 hb0
        have hwb : wBit i = weight (45 - i) := readWBit ⟨i, by omega⟩
        have htop_bound : e + wBit i ≤ 7149 * (M (fuel + 1)) ^ 2 := by
          have hb := hbound (fuel + 1) (by omega) le_rfl
          have hmem : (45 - i) ∈ (sufSet (fuel + 1) i u).filter (fun d => fuel + 1 ≤ d) := by
            rw [mem_filter, hs]
            exact ⟨mem_insert_self _ _, by omega⟩
          have h1 : weight (45 - i) ≤ ∑ d ∈ (sufSet (fuel + 1) i u).filter (fun d => fuel + 1 ≤ d), weight d :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          rw [hwb]
          omega
        have hnext_bound : ∀ k, 1 ≤ k → k ≤ fuel →
            (e + wBit i) + ∑ d ∈ (sufSet fuel (i + 1) ((u >>> 1))).filter (fun d => k ≤ d), weight d ≤
              7149 * (M k) ^ 2 := by
          intro k hk1 hk2
          have hf_eq : (sufSet (fuel + 1) i u).filter (fun d => k ≤ d) =
              insert (45 - i) ((sufSet fuel (i + 1) ((u >>> 1))).filter (fun d => k ≤ d)) := by
            rw [hs, Finset.filter_insert]
            simp [show k ≤ 45 - i by omega]
          have hnm : (45 - i) ∉ (sufSet fuel (i + 1) ((u >>> 1))).filter (fun d => k ≤ d) :=
            fun h => hnotmem (mem_filter.mp h).1
          have hsum := hbound k hk1 (by omega)
          rw [hf_eq, Finset.sum_insert hnm, ← hwb] at hsum
          omega
        cases hle : Nat.ble ((e + (wBit i))) ((7149 * ((t * t)))) with
        | true =>
          simp only []
          have hih := billValAux_le M hM_anti fuel (i + 1) ((u >>> 1))
            (e + wBit i) t acc (by omega) hnext_bound
          have htop : ∑ k ∈ Icc 1 fuel, (M k - t) ≤ ∑ k ∈ Icc 1 (fuel + 1), (M k - t) := by
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ fuel + 1)]
            exact Nat.le_add_right _ _
          exact hih.trans (Nat.add_le_add_left htop acc)
        | false =>
          simp only []
          have hgt : 7149 * (t * t) < e + wBit i := by
            have : ¬ (e + wBit i ≤ 7149 * (t * t)) := ble_f hle
            omega
          have ht_lt : t < M (fuel + 1) := by
            by_contra hge
            push Not at hge
            have hsq : (M (fuel + 1)) ^ 2 ≤ t * t := by rw [sq]; exact Nat.mul_le_mul hge hge
            have : 7149 * (M (fuel + 1)) ^ 2 ≤ 7149 * (t * t) := Nat.mul_le_mul_left 7149 hsq
            omega
          have hih := billValAux_le M hM_anti fuel (i + 1) ((u >>> 1))
            (e + wBit i) (t + 1) (acc + (45 - i)) (by omega) hnext_bound
          have hsum_drop : (45 - i) + ∑ k ∈ Icc 1 fuel, (M k - (t + 1)) ≤
              ∑ k ∈ Icc 1 (fuel + 1), (M k - t) := by
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ fuel + 1)]
            have hstep : ∀ k ∈ Icc 1 fuel, M k - (t + 1) + 1 = M k - t := by
              intro k hk
              have hk2 := (mem_Icc.mp hk).2
              have hMk : M (fuel + 1) ≤ M k := hM_anti k (fuel + 1) (by omega)
              omega
            have hadd : (∑ k ∈ Icc 1 fuel, (M k - (t + 1))) + fuel = ∑ k ∈ Icc 1 fuel, (M k - t) := by
              calc (∑ k ∈ Icc 1 fuel, (M k - (t + 1))) + fuel
                  = (∑ k ∈ Icc 1 fuel, (M k - (t + 1))) + ∑ _k ∈ Icc 1 fuel, 1 := by
                      simp [Nat.card_Icc]
                _ = ∑ k ∈ Icc 1 fuel, (M k - (t + 1) + 1) := (Finset.sum_add_distrib).symm
                _ = ∑ k ∈ Icc 1 fuel, (M k - t) := Finset.sum_congr rfl hstep
            omega
          exact hih.trans (by omega)

private lemma layer_cake (Q : Finset (ZMod 142)) (w : ZMod 142 → ℕ) :
    ∑ k ∈ Icc 1 45, (Q.filter fun x => k ≤ w x).card ≤ ∑ x ∈ Q, w x := by
  have h1 : ∀ k ∈ Icc 1 45, (Q.filter fun x => k ≤ w x).card =
      ∑ x ∈ Q, if k ≤ w x then 1 else 0 := fun _ _ => by rw [Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  calc (∑ k ∈ Icc 1 45, if k ≤ w x then 1 else 0)
      = ((Icc 1 45).filter fun k => k ≤ w x).card := (Finset.card_filter _ _).symm
    _ ≤ (Icc 1 (w x)).card := Finset.card_le_card (fun k hk => by
        simp only [mem_filter, mem_Icc] at hk ⊢; exact ⟨hk.1.1, hk.2⟩)
    _ = w x := by simp

private lemma billVal_le_sum (w : ZMod 142 → ℕ)
    (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k))
    (P S : Finset (ZMod 142)) (hdisj : Disjoint P S) (u : ℕ) (hno : NoPair P u) :
    billVal u (pairCost P) (P.card + S.card) ≤ ∑ x ∈ univ \ (P ∪ S), w x := by
  let Q := univ \ (P ∪ S)
  let M : ℕ → ℕ := fun k => P.card + S.card + (Q.filter fun x => k ≤ w x).card
  have hM_anti : ∀ a b, a ≤ b → M b ≤ M a := by
    intro a b hab
    dsimp only [M]
    have hsub : Q.filter (fun x => b ≤ w x) ⊆ Q.filter (fun x => a ≤ w x) :=
      fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, hab.trans (mem_filter.mp hx).2⟩
    have := Finset.card_le_card hsub
    omega
  have hbound : ∀ k, 1 ≤ k → k ≤ 45 →
      pairCost P + ∑ d ∈ (sufSet 45 0 u).filter (fun d => k ≤ d), weight d ≤ 7149 * (M k) ^ 2 := by
    intro k hk1 hk2
    let A := (P ∪ S) ∪ (Q.filter fun x => k ≤ w x)
    have hA_card : A.card ≤ M k := by
      calc A.card ≤ (P ∪ S).card + (Q.filter fun x => k ≤ w x).card := Finset.card_union_le _ _
        _ = P.card + S.card + (Q.filter fun x => k ≤ w x).card := by
            rw [Finset.card_union_of_disjoint hdisj]
    have hD : ∀ d ∈ (sufSet 45 0 u).filter (fun d => k ≤ d), 1 ≤ d ∧ d ≤ 45 := by
      intro d hd
      obtain ⟨h1, _⟩ := mem_filter.mp hd
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      omega
    have hnew : ∀ d ∈ (sufSet 45 0 u).filter (fun d => k ≤ d),
        ∃ x ∈ A, x + (d : ZMod 142) ∈ A ∧ ¬ (x ∈ P ∧ x + (d : ZMod 142) ∈ P) := by
      intro d hd
      obtain ⟨h1, hkd⟩ := mem_filter.mp hd
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h1
      obtain ⟨hjr, hjb⟩ := mem_filter.mp hj
      have hjlt := mem_range.mp hjr
      have hd1 : 1 ≤ 45 - (0 + j) := by omega
      have hd2 : 45 - (0 + j) ≤ 45 := by omega
      obtain ⟨x, hx1, hx2⟩ := hw (45 - (0 + j)) hd1 hd2
      have hmemA : ∀ z : ZMod 142, k ≤ w z → z ∈ A := by
        intro z hz
        dsimp only [A, Q]
        by_cases hPS : z ∈ P ∪ S
        · exact mem_union_left _ hPS
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, hPS⟩, hz⟩)
      refine ⟨x, hmemA x (hkd.trans hx1), hmemA _ (hkd.trans hx2), ?_⟩
      rintro ⟨hxP, hxdP⟩
      have hbit : u.testBit (45 - (45 - (0 + j))) = true := by
        rwa [show 45 - (45 - (0 + j)) = j by omega]
      exact hno (45 - (0 + j)) hd1 hd2 hbit x hxP hxdP
    have heb := energyBound P A ((sufSet 45 0 u).filter (fun d => k ≤ d))
      (Finset.subset_union_left.trans Finset.subset_union_left) hD hnew
    have hsq : A.card ^ 2 ≤ (M k) ^ 2 := Nat.pow_le_pow_left hA_card 2
    exact heb.trans (Nat.mul_le_mul_left 7149 hsq)
  have hbill := billValAux_le M hM_anti 45 0 u (pairCost P) (P.card + S.card) 0 rfl hbound
  unfold billVal
  have hsub : ∑ k ∈ Icc 1 45, (M k - (P.card + S.card)) =
      ∑ k ∈ Icc 1 45, (Q.filter fun x => k ≤ w x).card := by
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [M]
    omega
  rw [zero_add, hsub] at hbill
  exact hbill.trans (layer_cake Q w)

structure Rep (p r : ℕ) (pl : List ℕ) (P : Finset (ZMod 142)) : Prop where
  p_bit : ∀ i, p.testBit i = true ↔ i < 142 ∧ (i : ZMod 142) ∈ P
  r_bit : ∀ i, r.testBit i = true ↔ i < 142 ∧ (-(i : ZMod 142)) ∈ P
  pl_nodup : pl.Nodup
  pl_lt : ∀ x ∈ pl, x < 142
  pl_mem : ∀ x : ZMod 142, x ∈ P ↔ x.val ∈ pl

private lemma Rep.fits_p {p r pl P} (h : Rep p r pl P) : Fits 142 p :=
  fun i hi => (h.p_bit i).mp hi |>.1

private lemma Rep.fits_r {p r pl P} (h : Rep p r pl P) : Fits 142 r :=
  fun i hi => (h.r_bit i).mp hi |>.1

private lemma Rep.crossList_eq {p r pl P} (h : Rep p r pl P) (x : ZMod 142) :
    crossList x.val pl 0 = ∑ y ∈ P, weight (x - y).val := by
  have haux : ∀ (l : List ℕ) (acc : ℕ), (∀ y ∈ l, y < 142) →
      crossList x.val l acc = acc + (l.map fun y : ℕ => weight (x - (y : ZMod 142)).val).sum := by
    intro l
    induction l with
    | nil => intro acc _; simp [crossList]
    | cons a as ih =>
      intro acc hlt
      simp only [crossList, List.map_cons, List.sum_cons]
      have ha : a < 142 := hlt a (List.mem_cons_self ..)
      have hx : x.val < 142 := ZMod.val_lt x
      have hdiff : (Bool.rec ((((x.val + 142)) - a)) ((x.val - a)) (Nat.ble a x.val)) =
          (x - (a : ZMod 142)).val := by
        have hcast : ((a : ZMod 142)).val = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
        have hsub : (x - (a : ZMod 142)).val = if a ≤ x.val then x.val - a else x.val + 142 - a := by
          have h1 : (x - (a : ZMod 142)) + (a : ZMod 142) = x := sub_add_cancel _ _
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_add, hcast] at hv
          have hlt2 := ZMod.val_lt (x - (a : ZMod 142))
          split_ifs with hle <;> omega
        rw [hsub]
        cases hble : Nat.ble a x.val with
        | true =>
          have : a ≤ x.val := ble_t hble
          simp [this]
        | false =>
          have : ¬ (a ≤ x.val) := ble_f hble
          simp [this]
      rw [hdiff, ih _ (fun y hy => hlt y (List.mem_cons_of_mem _ hy))]
      exact Nat.add_assoc _ _ _
  rw [haux pl 0 h.pl_lt, zero_add]
  have hfin : P = (pl.map fun y : ℕ => (y : ZMod 142)).toFinset := by
    ext y
    rw [h.pl_mem, List.mem_toFinset, List.mem_map]
    constructor
    · intro hy; exact ⟨y.val, hy, ZMod.natCast_zmod_val y⟩
    · rintro ⟨a, ha, rfl⟩
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (h.pl_lt a ha)]
  have hnd : (pl.map fun y : ℕ => (y : ZMod 142)).Nodup := by
    refine h.pl_nodup.map_on ?_
    intro a ha b hb heq
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (h.pl_lt a ha),
      Nat.mod_eq_of_lt (h.pl_lt b hb)] at hv
  symm
  rw [hfin, List.sum_toFinset _ hnd, List.map_map]
  simp [Function.comp_def]

private lemma Rep.testBit_halo {p r pl P} (h : Rep p r pl P) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 45)
    (x : ZMod 142) :
    (halo p d).testBit x.val = true ↔
      (x + (d : ZMod 142)) ∈ P ∨ (x - (d : ZMod 142)) ∈ P := by
  unfold halo
  rw [Nat.testBit_lor, Bool.or_eq_true,
    testBit_slide h.fits_p (by omega), testBit_slide h.fits_p (by omega)]
  have hx : x.val < 142 := ZMod.val_lt x
  simp only [hx, true_and, h.p_bit, Nat.mod_lt _ (by decide : 0 < 142)]
  have h1 : (((x.val + d) % 142 : ℕ) : ZMod 142) = x + (d : ZMod 142) := by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
  have h2 : (((x.val + (142 - d)) % 142 : ℕ) : ZMod 142) = x - (d : ZMod 142) := by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
    have h142 : ((142 - d : ℕ) : ZMod 142) = -(d : ZMod 142) := by
      apply eq_of_sub_eq_zero
      rw [sub_neg_eq_add, ← Nat.cast_add, show 142 - d + d = 142 by omega]
      decide
    rw [h142, sub_eq_add_neg]
  rw [h1, h2]

private lemma Rep.insert {p r pl P} (h : Rep p r pl P) (x : ZMod 142) (hxP : x ∉ P) :
    Rep ((p ||| ((1 <<< x.val))))
        ((r ||| ((1 <<< (Bool.rec ((142 - x.val)) 0 (Nat.beq x.val 0))))))
        (x.val :: pl) (insert x P) := by
  have hxlt : x.val < 142 := ZMod.val_lt x
  have hneg_val : (-x).val = Bool.rec ((142 - x.val)) 0 (Nat.beq x.val 0) := by
    cases h0 : Nat.beq x.val 0 with
    | true =>
      have hv0 : x.val = 0 := beq_t h0
      have hx0 : x = 0 := ZMod.val_injective 142 (by simpa using hv0)
      subst hx0; simp
    | false =>
      have hvne : x.val ≠ 0 := beq_f h0
      have hsum : x + (-x) = 0 := add_neg_cancel x
      have hv := congrArg ZMod.val hsum
      rw [ZMod.val_add, ZMod.val_zero] at hv
      have hlt2 := ZMod.val_lt (-x)
      have : (-x).val = 142 - x.val := by omega
      simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Nat.testBit_lor, Bool.or_eq_true, h.p_bit, Nat.testBit_shiftLeft,
      Bool.and_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp only [decide_eq_true_eq, mem_insert]
    constructor
    · rintro (⟨hi, hiP⟩ | ⟨hle, hsub⟩)
      · exact ⟨hi, Or.inr hiP⟩
      · have hieq : i = x.val := by omega
        subst hieq
        exact ⟨hxlt, Or.inl (ZMod.natCast_zmod_val x)⟩
    · rintro ⟨hi, heq | hiP⟩
      · right
        have hieq : i = x.val := by
          have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hi] at this
        exact ⟨by omega, by omega⟩
      · left; exact ⟨hi, hiP⟩
  · intro i
    rw [← hneg_val, Nat.testBit_lor, Bool.or_eq_true, h.r_bit, Nat.testBit_shiftLeft,
      Bool.and_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp only [decide_eq_true_eq, mem_insert]
    constructor
    · rintro (⟨hi, hiP⟩ | ⟨hle, hsub⟩)
      · exact ⟨hi, Or.inr hiP⟩
      · have hieq : i = (-x).val := by omega
        subst hieq
        refine ⟨ZMod.val_lt _, Or.inl ?_⟩
        rw [ZMod.natCast_zmod_val, neg_neg]
    · rintro ⟨hi, heq | hiP⟩
      · right
        have hnx : (i : ZMod 142) = -x := by rw [← neg_eq_iff_eq_neg.mp heq]
        have hieq : i = (-x).val := by
          have := congrArg ZMod.val hnx
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hi] at this
        exact ⟨by omega, by omega⟩
      · left; exact ⟨hi, hiP⟩
  · rw [List.nodup_cons]
    exact ⟨fun hm => hxP ((h.pl_mem x).mpr hm), h.pl_nodup⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxlt
    · exact h.pl_lt y hy'
  · intro y
    simp only [mem_insert, List.mem_cons, h.pl_mem]
    constructor
    · rintro (rfl | hy)
      · exact Or.inl rfl
      · exact Or.inr hy
    · rintro (heq | hy)
      · exact Or.inl (ZMod.val_injective 142 heq)
      · exact Or.inr hy

private lemma mod142_eq {a : ℕ} (ha : a < 284) : mod142 a = a % 142 := by
  unfold mod142
  cases h : Nat.blt a 142 with
  | true =>
    have hlt : a < 142 := blt_t h
    simpa using (Nat.mod_eq_of_lt hlt).symm
  | false =>
    have hge : 142 ≤ a := by
      have : ¬ (a < 142) := blt_f h
      omega
    have : a % 142 = a - 142 := by omega
    simpa using this.symm

private lemma noPair_step {p r pl P} (h : Rep p r pl P) {u : ℕ} (hno : NoPair P u)
    (x : ZMod 142) :
    let q := ((slide p (mod142 ((x.val + 97)))) ||| (slide r (mod142 ((239 - x.val)))))
    NoPair (insert x P) ((u ^^^ ((u &&& q)))) := by
  intro q d hd1 hd2 hbit a ha had
  rw [Nat.testBit_xor, Nat.testBit_land] at hbit
  have hu : u.testBit (45 - d) = true := by
    cases h1 : u.testBit (45 - d) with
    | false => simp [h1] at hbit
    | true => rfl
  have hq_false : q.testBit (45 - d) = false := by
    rw [hu, Bool.true_and] at hbit
    cases h2 : q.testBit (45 - d) with
    | false => rfl
    | true => simp [h2] at hbit
  have hq_mem : q.testBit (45 - d) = true ↔ (x - (d : ZMod 142)) ∈ P ∨ (x + (d : ZMod 142)) ∈ P := by
    have hxlt : x.val < 142 := ZMod.val_lt x
    have hm1 : mod142 ((x.val + 97)) = (x.val + 97) % 142 := mod142_eq (by omega)
    have hm2 : mod142 ((239 - x.val)) = (239 - x.val) % 142 := mod142_eq (by omega)
    dsimp only [q]
    rw [Nat.testBit_lor, Bool.or_eq_true, hm1, hm2,
      testBit_slide h.fits_p (Nat.mod_lt _ (by decide)),
      testBit_slide h.fits_r (Nat.mod_lt _ (by decide))]
    have h45lt : 45 - d < 142 := by omega
    simp only [h45lt, true_and, h.p_bit, h.r_bit, Nat.mod_lt _ (by decide : 0 < 142)]
    have hc1 : (((45 - d + (x.val + 97) % 142) % 142 : ℕ) : ZMod 142) = x - (d : ZMod 142) := by
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
      have hsum : ((45 - d : ℕ) : ZMod 142) + ((97 : ℕ) : ZMod 142) = -(d : ZMod 142) := by
        rw [← Nat.cast_add, show 45 - d + 97 = 142 - d by omega]
        apply eq_of_sub_eq_zero
        rw [sub_neg_eq_add, ← Nat.cast_add, show 142 - d + d = 142 by omega]
        decide
      calc ((45 - d : ℕ) : ZMod 142) + (x + ((97 : ℕ) : ZMod 142)) =
            x + (((45 - d : ℕ) : ZMod 142) + ((97 : ℕ) : ZMod 142)) := by ring
        _ = x + -(d : ZMod 142) := by rw [hsum]
        _ = x - (d : ZMod 142) := by ring
    have hc2 : -((((45 - d + (239 - x.val) % 142) % 142 : ℕ) : ZMod 142)) = x + (d : ZMod 142) := by
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod]
      have h239 : ((239 - x.val : ℕ) : ZMod 142) = ((239 : ℕ) : ZMod 142) - x := by
        have hle : x.val ≤ 239 := by omega
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val]
      rw [h239]
      have hsum : ((45 - d : ℕ) : ZMod 142) + ((239 : ℕ) : ZMod 142) = -(d : ZMod 142) := by
        rw [← Nat.cast_add, show 45 - d + 239 = 284 - d by omega]
        apply eq_of_sub_eq_zero
        rw [sub_neg_eq_add, ← Nat.cast_add, show 284 - d + d = 284 by omega]
        decide
      calc -(((45 - d : ℕ) : ZMod 142) + (((239 : ℕ) : ZMod 142) - x)) =
            x - (((45 - d : ℕ) : ZMod 142) + ((239 : ℕ) : ZMod 142)) := by ring
        _ = x - -(d : ZMod 142) := by rw [hsum]
        _ = x + (d : ZMod 142) := by ring
    rw [hc1, hc2]
  have hnot1 : (x - (d : ZMod 142)) ∉ P := fun hm => by
    rw [hq_mem.mpr (Or.inl hm)] at hq_false; cases hq_false
  have hnot2 : (x + (d : ZMod 142)) ∉ P := fun hm => by
    rw [hq_mem.mpr (Or.inr hm)] at hq_false; cases hq_false
  rcases mem_insert.mp ha with hax | haP
  · rw [hax] at had
    rcases mem_insert.mp had with heq | hadP
    · have h0 : (d : ZMod 142) = 0 := by
        calc (d : ZMod 142) = (x + (d : ZMod 142)) - x := by ring
          _ = x - x := by rw [heq]
          _ = 0 := sub_self _
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · exact hnot2 hadP
  · rcases mem_insert.mp had with heq | hadP
    · have haeq : a = x - (d : ZMod 142) := by rw [← heq]; ring
      rw [haeq] at haP
      exact hnot1 haP
    · exact hno d hd1 hd2 hu a haP hadP

private lemma visitAux_sound (f : ℕ → Bool) :
    ∀ (fuel x : ℕ), Fits 142 x → visitAux f fuel x = true →
      ∀ i : ℕ, x.testBit i = true → f i = true
  | 0, x, _, hv, i, hi => by
    simp only [visitAux] at hv
    have hx0 : x = 0 := beq_t hv
    subst hx0; simp at hi
  | fuel + 1, x, hfits, hv, i, hi => by
    simp only [visitAux] at hv
    cases hx0 : Nat.beq x 0 with
    | true =>
      have : x = 0 := beq_t hx0
      subst this; simp at hi
    | false =>
      have hne : x ≠ 0 := beq_f hx0
      simp only [hx0] at hv
      cases hfi : f (fstBit x) with
      | false => simp [hfi] at hv
      | true =>
        simp only [hfi] at hv
        obtain ⟨_, _, hcut⟩ := pos_spec hfits hne
        by_cases hieq : i = fstBit x
        · rwa [hieq]
        · apply visitAux_sound f fuel (cut x) hfits.cut hv i
          rw [hcut i, if_neg hieq]
          exact hi

private lemma onlyAux_mem (p thresh j : ℕ) (hp : Fits 142 p) (hj : j < 142) :
    ∀ (fuel d x v : ℕ), d ≤ 45 →
      (∀ t, 1 ≤ t → t ≤ d → thresh < t → v.testBit (d - t) = true →
        (halo p t).testBit x = true ∨ (j ≠ 0 ∧ (slide (halo p t) j).testBit x = true)) →
      ∀ m : ℕ, m.testBit x = true → (onlyAux p thresh j fuel d m v).testBit x = true
  | 0, _, _, _, _, _, m, hm => hm
  | fuel + 1, d, x, v, hd45, hcond, m, hm => by
    simp only [onlyAux]
    cases hor : Bool.or (Nat.beq v 0) (Nat.beq m 0) with
    | true => exact hm
    | false =>
      simp only []
      cases hble : Nat.ble d thresh with
      | true => exact hm
      | false =>
        simp only []
        have hd_gt : thresh < d := by
          have : ¬ (d ≤ thresh) := ble_f hble
          omega
        have hm' : (Bool.rec (motive := fun _ => ℕ) m
            (let a := halo p d
             let a2 := Bool.rec (motive := fun _ => ℕ) ((a ||| (slide a j))) a (Nat.beq j 0)
             (m &&& a2))
            (Nat.beq ((v &&& 1)) 1)).testBit x = true := by
          cases hb : Nat.beq ((v &&& 1)) 1 with
          | false => exact hm
          | true =>
            have hvb0 : v.testBit 0 = true := by
              rw [Nat.testBit_zero, ← Nat.and_one_is_mod]
              simpa [Nat.beq_eq] using hb
            have h1 : 1 ≤ d := by omega
            have hc := hcond d h1 le_rfl hd_gt (by simpa using hvb0)
            simp only []
            rw [Nat.testBit_land, Bool.and_eq_true]
            refine ⟨hm, ?_⟩
            cases hj0 : Nat.beq j 0 with
            | true =>
              have hjz : j = 0 := beq_t hj0
              rcases hc with h | ⟨hne, _⟩
              · exact h
              · exact (hne hjz).elim
            | false =>
              rw [Nat.testBit_lor, Bool.or_eq_true]
              rcases hc with h | ⟨_, h⟩
              · exact Or.inl h
              · exact Or.inr h
        apply onlyAux_mem p thresh j hp hj fuel ((d - 1)) x ((v >>> 1)) (by omega) _ _ hm'
        intro t ht1 htd hth hv'
        apply hcond t ht1 (by omega) hth
        have hsub : d - t = (d - 1 - t) + 1 := by omega
        rw [hsub]
        simpa [Nat.testBit_shiftRight, Nat.add_comm] using hv'

def MaskOk (m : ℕ) (P : Finset (ZMod 142)) (u : ℕ) (w : ZMod 142 → ℕ) : Prop :=
  u ≠ 0 ∧
  let k := topD u
  (∀ x : ZMod 142, m.testBit x.val = true →
    ((x + (k : ZMod 142)) ∈ P ∨ (x - (k : ZMod 142)) ∈ P) → ¬ (k ≤ w x)) ∧
  (∀ x : ZMod 142, m.testBit x.val = true →
    x ∉ P → (x + (k : ZMod 142)) ∉ P →
    ((x + (k : ZMod 142)) ∉ P ∧ (x - (k : ZMod 142)) ∉ P) →
    ((x + (k : ZMod 142) + (k : ZMod 142)) ∉ P ∧ (x + (k : ZMod 142) - (k : ZMod 142)) ∉ P) →
    ¬ (k ≤ w x ∧ k ≤ w (x + (k : ZMod 142))))

lemma maskOk_or {m1 m2 : ℕ} {P u w}
    (h1 : MaskOk m1 P u w) (h2 : MaskOk m2 P u w) : MaskOk ((m1 ||| m2)) P u w := by
  refine ⟨h1.1, ?_, ?_⟩
  · intro x hx hhalo
    rw [Nat.testBit_lor, Bool.or_eq_true] at hx
    rcases hx with hm | hm
    · exact h1.2.1 x hm hhalo
    · exact h2.2.1 x hm hhalo
  · intro x hx h1P h2P hh1 hh2
    rw [Nat.testBit_lor, Bool.or_eq_true] at hx
    rcases hx with hm | hm
    · exact h1.2.2 x hm h1P h2P hh1 hh2
    · exact h2.2.2 x hm h1P h2P hh1 hh2

lemma false_of_maskOk_all {P : Finset (ZMod 142)} {u : ℕ} {w : ZMod 142 → ℕ}
    (hu : Fits 45 u) (_hno : NoPair P u)
    (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k))
    (hm : MaskOk allBits P u w) : False := by
  obtain ⟨hune, hb1, hb2⟩ := hm
  obtain ⟨hk1, hk45, hkbit, _, _⟩ := topD_spec hu hune
  set k := topD u
  obtain ⟨x, hwx, hwxk⟩ := hw k hk1 hk45
  have hall : ∀ z : ZMod 142, allBits.testBit z.val = true :=
    fun z => (testBit_allBits z.val).mpr (ZMod.val_lt z)
  by_cases hxP : x ∈ P
  · have hhalo : ((x + (k : ZMod 142)) + (k : ZMod 142)) ∈ P ∨ ((x + (k : ZMod 142)) - (k : ZMod 142)) ∈ P :=
      Or.inr (by simpa [add_sub_cancel_right] using hxP)
    exact hb1 (x + (k : ZMod 142)) (hall _) hhalo hwxk
  by_cases hxkP : (x + (k : ZMod 142)) ∈ P
  · exact hb1 x (hall x) (Or.inl hxkP) hwx
  by_cases hxh : (x + (k : ZMod 142)) ∈ P ∨ (x - (k : ZMod 142)) ∈ P
  · exact hb1 x (hall x) hxh hwx
  by_cases hxkh : ((x + (k : ZMod 142)) + (k : ZMod 142)) ∈ P ∨ ((x + (k : ZMod 142)) - (k : ZMod 142)) ∈ P
  · exact hb1 (x + (k : ZMod 142)) (hall _) hxkh hwxk
  push Not at hxh hxkh
  exact hb2 x (hall x) hxP hxkP hxh hxkh ⟨hwx, hwxk⟩

theorem checkMask_sound : ∀ (fuel m p r : ℕ) (pl : List ℕ) (u e n b : ℕ)
    (P : Finset (ZMod 142)) (w : ZMod 142 → ℕ),
    (∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    Rep p r pl P → Fits 45 u → NoPair P u →
    e = pairCost P → n = P.card →
    ∑ x ∈ univ \ P, w x ≤ b →
    checkMask fuel m p r pl u e n b = true →
    MaskOk m P u w
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk => by
    simp [checkMask] at hchk
  | fuel + 1, m, p, r, pl, u, e, n, b, P, w, hw, hrep, hu, hno, he, hn, hb, hchk => by
    simp only [checkMask] at hchk
    cases hu0 : Nat.beq u 0 with
    | true => simp [hu0] at hchk
    | false =>
      have hune : u ≠ 0 := beq_f hu0
      simp only [hu0] at hchk
      set k := topD u
      obtain ⟨hk1, hk45, hkbit, hkmax, hcutu⟩ := topD_spec hu hune
      change 1 ≤ k at hk1
      change k ≤ 45 at hk45
      change u.testBit (45 - k) = true at hkbit
      change ∀ d, k < d → d ≤ 45 → u.testBit (45 - d) = false at hkmax
      change ∀ j, (cut u).testBit j = if j = 45 - k then false else u.testBit j at hcutu
      have hex_one_out : ∃ z : ZMod 142, z ∉ P ∧ k ≤ w z := by
        obtain ⟨x, hx1, hx2⟩ := hw k hk1 hk45
        by_cases hxP : x ∈ P
        · exact ⟨x + (k : ZMod 142), hno k hk1 hk45 hkbit x hxP, hx2⟩
        · exact ⟨x, hxP, hx1⟩
      cases hbk : Nat.blt b k with
      | true =>
        exfalso
        have hlt : b < k := blt_t hbk
        obtain ⟨z, hzP, hkz⟩ := hex_one_out
        have hle : w z ≤ ∑ x ∈ univ \ P, w x :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ z, hzP⟩)
        omega
      | false =>
        simp only [hbk] at hchk
        have hkb : k ≤ b := by
          have : ¬ (b < k) := blt_f hbk
          omega
        cases hbe : billExceeds u e ((n + 1)) ((b - k)) with
        | true =>
          exfalso
          rw [billExceeds_iff] at hbe
          obtain ⟨z, hzP, hkz⟩ := hex_one_out
          have hdisj : Disjoint P {z} := Finset.disjoint_singleton_right.mpr hzP
          have hbv := billVal_le_sum w hw P {z} hdisj u hno
          rw [Finset.card_singleton, ← he, ← hn] at hbv
          have hsplit : ∑ x ∈ univ \ P, w x = w z + ∑ x ∈ univ \ (P ∪ {z}), w x := by
            have heq : univ \ P = insert z (univ \ (P ∪ {z})) := by
              ext y
              simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_union, mem_singleton]
              by_cases hyz : y = z
              · subst hyz; simp [hzP]
              · simp [hyz]
            rw [heq, Finset.sum_insert (by simp)]
          omega
        | false =>
          simp only [hbe] at hchk
          set y := halo p k
          set v := cut u
          set b1 := (b - k)
          set c2 := billVal u e ((n + 2))
          cases hvis1 : visitAux (fun x => step1 (checkMask fuel allBits) x p r pl v e n b1) 142
              ((m &&& (onlyAux p ((b1 - c2)) 0 45 45 y v))) with
          | false => simp [hvis1] at hchk
          | true =>
            simp only [hvis1] at hchk
            have hv_fits : Fits 45 v := hu.cut
            have hv_no : NoPair P v := by
              intro d hd1 hd2 hdbit
              rw [hcutu] at hdbit
              by_cases h : 45 - d = 45 - k
              · rw [if_pos h] at hdbit; cases hdbit
              · rw [if_neg h] at hdbit; exact hno d hd1 hd2 hdbit
            have hforce1 : ∀ (x : ZMod 142), x ∉ P → k ≤ w x →
                ∀ d, 1 ≤ d → d ≤ 45 → (b1 - c2) < d → v.testBit (45 - d) = true →
                  (x + (d : ZMod 142)) ∈ P ∨ (x - (d : ZMod 142)) ∈ P := by
              intro x hxP hwx d hd1 hd45 hdgt hvbit
              by_contra hnone
              push Not at hnone
              obtain ⟨z, hz1, hz2⟩ := hw d hd1 hd45
              have hne_pair : ¬ (z ∈ insert x P ∧ z + (d : ZMod 142) ∈ insert x P) := by
                rintro ⟨hzA, hzdA⟩
                rcases mem_insert.mp hzA with rfl | hzP
                · rcases mem_insert.mp hzdA with heq | hzdP
                  · have h0 : (d : ZMod 142) = 0 := by
                      calc (d : ZMod 142) = (z + (d : ZMod 142)) - z := by ring
                        _ = z - z := by rw [heq]
                        _ = 0 := sub_self _
                    have hv := congrArg ZMod.val h0
                    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
                    omega
                  · exact hnone.1 hzdP
                · rcases mem_insert.mp hzdA with heq | hzdP
                  · have hzeq : z = x - (d : ZMod 142) := by rw [← heq]; ring
                    rw [hzeq] at hzP
                    exact hnone.2 hzP
                  · exact hv_no d hd1 hd45 hvbit z hzP hzdP
              have hex_y : ∃ y' : ZMod 142, y' ∉ insert x P ∧ d ≤ w y' := by
                by_cases h1 : z ∈ insert x P
                · exact ⟨z + (d : ZMod 142), fun h2 => hne_pair ⟨h1, h2⟩, hz2⟩
                · exact ⟨z, h1, hz1⟩
              obtain ⟨y', hy'not, hwy'⟩ := hex_y
              have hxy' : x ≠ y' := fun h => hy'not (mem_insert.mpr (Or.inl h.symm))
              have hy'P : y' ∉ P := fun h => hy'not (mem_insert.mpr (Or.inr h))
              have hdisj : Disjoint P {x, y'} := by
                rw [Finset.disjoint_right]
                intro t ht
                rcases mem_insert.mp ht with rfl | ht'
                · exact hxP
                · rw [mem_singleton.mp ht']; exact hy'P
              have hbv := billVal_le_sum w hw P {x, y'} hdisj u hno
              have hcard2 : ({x, y'} : Finset (ZMod 142)).card = 2 := Finset.card_pair hxy'
              rw [hcard2, ← he, ← hn] at hbv
              have hsplit : ∑ t ∈ univ \ P, w t = w x + w y' + ∑ t ∈ univ \ (P ∪ {x, y'}), w t := by
                have heq : univ \ P = insert x (insert y' (univ \ (P ∪ {x, y'}))) := by
                  ext t
                  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_union, mem_singleton]
                  by_cases ht1 : t = x
                  · subst ht1; simp [hxP]
                  · by_cases ht2 : t = y'
                    · subst ht2; simp [hy'P]
                    · simp [ht1, ht2]
                rw [heq, Finset.sum_insert (by simp [hxy']), Finset.sum_insert (by simp), add_assoc]
              have : k + d + c2 ≤ b := by
                dsimp only [c2]
                omega
              omega
            have hB1 : ∀ x : ZMod 142, m.testBit x.val = true →
                ((x + (k : ZMod 142)) ∈ P ∨ (x - (k : ZMod 142)) ∈ P) → ¬ (k ≤ w x) := by
              intro x hmx hhalo hwx
              have hxP : x ∉ P := by
                intro hxP
                rcases hhalo with h1 | h2
                · exact hno k hk1 hk45 hkbit x hxP h1
                · have h3 : (x - (k : ZMod 142)) + (k : ZMod 142) = x := sub_add_cancel _ _
                  exact hno k hk1 hk45 hkbit (x - (k : ZMod 142)) h2 (by rwa [h3])
              have hyx : y.testBit x.val = true := (hrep.testBit_halo hk1 hk45 x).mpr hhalo
              have honly : (onlyAux p ((b1 - c2)) 0 45 45 y v).testBit x.val = true := by
                apply onlyAux_mem p ((b1 - c2)) 0 hrep.fits_p (by omega) 45 45 x.val v le_rfl _ y hyx
                intro t ht1 ht45 hth hvbit
                left
                exact (hrep.testBit_halo ht1 ht45 x).mpr (hforce1 x hxP hwx t ht1 ht45 hth hvbit)
              have hland : ((m &&& (onlyAux p ((b1 - c2)) 0 45 45 y v))).testBit x.val = true := by
                rw [Nat.testBit_land, hmx, honly]; rfl
              have hfits_only : Fits 142 (onlyAux p ((b1 - c2)) 0 45 45 y v) := by
                have hmon : ∀ (fl dd yy vv : ℕ), Fits 142 yy → Fits 142 (onlyAux p ((b1 - c2)) 0 fl dd yy vv) := by
                  intro fl
                  induction fl with
                  | zero => intro _ yy _ hyf; exact hyf
                  | succ fl' ih' =>
                    intro dd yy vv hyf
                    simp only [onlyAux]
                    cases Bool.or (Nat.beq vv 0) (Nat.beq yy 0) <;> simp only []
                    · cases Nat.ble dd ((b1 - c2)) <;> simp only []
                      · apply ih'
                        cases Nat.beq ((vv &&& 1)) 1 <;> simp only []
                        · exact hyf
                        · exact hyf.land_left
                      · exact hyf
                    · exact hyf
                exact hmon 45 45 y v fits_halo
              have hstep_ok := visitAux_sound _ 142 _ hfits_only.land_right hvis1 x.val hland
              dsimp only [step1] at hstep_ok
              have hrep1 := hrep.insert x hxP
              have hno1 := noPair_step hrep hv_no x
              have he1 : (e + (crossList x.val pl 0)) = pairCost (insert x P) := by
                rw [he, hrep.crossList_eq x, pairInsert P x hxP]
              have hn1 : (n + 1) = (insert x P).card := by
                rw [hn, Finset.card_insert_of_notMem hxP]
              have hb1' : ∑ z ∈ univ \ insert x P, w z ≤ b1 := by
                have hsplit : ∑ z ∈ univ \ P, w z = w x + ∑ z ∈ univ \ insert x P, w z := by
                  have heq : univ \ P = insert x (univ \ insert x P) := by
                    ext z; simp only [mem_sdiff, mem_univ, true_and, mem_insert]
                    by_cases hzx : z = x
                    · subst hzx; simp [hxP]
                    · simp [hzx]
                  rw [heq, Finset.sum_insert (by simp)]
                dsimp only [b1]
                omega
              let q1 := ((slide p (mod142 ((x.val + 97)))) ||| (slide r (mod142 ((239 - x.val)))))
              let p1 := (p ||| ((1 <<< x.val)))
              let r1 := (r ||| ((1 <<< (Bool.rec ((142 - x.val)) 0 (Nat.beq x.val 0)))))
              let u1 := (v ^^^ ((v &&& q1)))
              let e1 := (e + (crossList x.val pl 0))
              have hm1 := checkMask_sound fuel allBits p1 r1 (x.val :: pl) u1 e1 ((n + 1)) b1
                (insert x P) w hw
                hrep1 hv_fits.xor_land hno1 he1 hn1 hb1' hstep_ok
              exact false_of_maskOk_all hv_fits.xor_land hno1 hw hm1
            refine ⟨hune, hB1, ?_⟩
            intro x hmx hxP hxkP hxh hxkh ⟨hwx, hwxk⟩
            change (x + (k : ZMod 142)) ∉ P at hxkP
            change (x + (k : ZMod 142)) ∉ P ∧ (x - (k : ZMod 142)) ∉ P at hxh
            change (x + (k : ZMod 142) + (k : ZMod 142)) ∉ P ∧ (x + (k : ZMod 142) - (k : ZMod 142)) ∉ P at hxkh
            change k ≤ w x at hwx
            change k ≤ w (x + (k : ZMod 142)) at hwxk
            have hx_ne_xk : x ≠ x + (k : ZMod 142) := by
              intro heq
              have h0 : (k : ZMod 142) = 0 := by
                calc (k : ZMod 142) = (x + (k : ZMod 142)) - x := by ring
                  _ = x - x := by rw [← heq]
                  _ = 0 := sub_self _
              have hv := congrArg ZMod.val h0
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
              omega
            cases hble2 : Nat.ble ((b1 + 1)) ((k + c2)) with
            | true =>
              have hgt2 : b1 < k + c2 := by
                have : b1 + 1 ≤ k + c2 := ble_t hble2
                omega
              have hdisj : Disjoint P {x, x + (k : ZMod 142)} := by
                rw [Finset.disjoint_right]
                intro t ht
                rcases mem_insert.mp ht with rfl | ht'
                · exact hxP
                · rw [mem_singleton.mp ht']; exact hxkP
              have hbv := billVal_le_sum w hw P {x, x + (k : ZMod 142)} hdisj u hno
              rw [Finset.card_pair hx_ne_xk, ← he, ← hn] at hbv
              have hsplit : ∑ t ∈ univ \ P, w t =
                  w x + w (x + (k : ZMod 142)) + ∑ t ∈ univ \ (P ∪ {x, x + (k : ZMod 142)}), w t := by
                have heq : univ \ P = insert x (insert (x + (k : ZMod 142)) (univ \ (P ∪ {x, x + (k : ZMod 142)}))) := by
                  ext t
                  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_union, mem_singleton]
                  by_cases ht1 : t = x
                  · subst ht1; simp [hxP]
                  · by_cases ht2 : t = x + (k : ZMod 142)
                    · subst ht2; simp [hxkP]
                    · simp [ht1, ht2]
                rw [heq, Finset.sum_insert (by simp [hx_ne_xk]), Finset.sum_insert (by simp), add_assoc]
              dsimp only [b1, c2] at hgt2 ⊢
              omega
            | false =>
              simp only [hble2] at hchk
              set b2 := (b1 - k)
              set c3 := billVal u e ((n + 3))
              have hk_le_b1 : k ≤ b1 := by
                have : ¬ (b1 + 1 ≤ k + c2) := ble_f hble2
                omega
              have hholes_fits : Fits 142 (holes p y k) := by
                intro i hi
                unfold holes at hi
                rw [Nat.testBit_xor] at hi
                by_contra hge
                have h1 : allBits.testBit i = false := by
                  cases hb' : allBits.testBit i with
                  | false => rfl
                  | true => exact (hge ((testBit_allBits i).mp hb')).elim
                have h2 : ((((p ||| y)) ||| (slide ((p ||| y)) k))).testBit i = false := by
                  cases hb' : ((((p ||| y)) ||| (slide ((p ||| y)) k))).testBit i with
                  | false => rfl
                  | true =>
                    rw [Nat.testBit_lor, Bool.or_eq_true] at hb'
                    rcases hb' with hpy | hsl
                    · rw [Nat.testBit_lor, Bool.or_eq_true] at hpy
                      rcases hpy with hp' | hy'
                      · exact (hge (hrep.fits_p i hp')).elim
                      · exact (hge (fits_halo i hy')).elim
                    · exact (hge (fits_slide i hsl)).elim
                simp [h1, h2] at hi
              have hholes_x : (holes p y k).testBit x.val = true := by
                unfold holes
                rw [Nat.testBit_xor, (testBit_allBits x.val).mpr (ZMod.val_lt x),
                  Bool.true_xor, Bool.not_eq_true', Nat.testBit_lor, Bool.or_eq_false_iff]
                have hpy_fits : Fits 142 ((p ||| y)) := by
                  intro i hi; rw [Nat.testBit_lor, Bool.or_eq_true] at hi
                  rcases hi with h1 | h2
                  · exact hrep.fits_p i h1
                  · exact fits_halo i h2
                have hnot_py : ∀ z : ZMod 142, z ∉ P →
                    ((z + (k : ZMod 142)) ∉ P ∧ (z - (k : ZMod 142)) ∉ P) →
                    ((p ||| y)).testBit z.val = false := by
                  intro z hzP hzh
                  rw [Nat.testBit_lor, Bool.or_eq_false_iff]
                  constructor
                  · cases hb' : p.testBit z.val with
                    | false => rfl
                    | true =>
                      have hz' := ((hrep.p_bit z.val).mp hb').2
                      rw [ZMod.natCast_zmod_val] at hz'
                      exact (hzP hz').elim
                  · cases hb' : y.testBit z.val with
                    | false => rfl
                    | true =>
                      rcases (hrep.testBit_halo hk1 hk45 z).mp hb' with h1 | h2
                      · exact (hzh.1 h1).elim
                      · exact (hzh.2 h2).elim
                refine ⟨hnot_py x hxP hxh, ?_⟩
                cases hbs : (slide ((p ||| y)) k).testBit x.val with
                | false => rfl
                | true =>
                  have hs := ((testBit_slide hpy_fits (by omega)).mp hbs).2
                  have hxk_val : (x + (k : ZMod 142)).val = (x.val + k) % 142 := by
                    have hklt : k % 142 = k := Nat.mod_eq_of_lt (by omega)
                    rw [ZMod.val_add, ZMod.val_natCast, hklt]
                  rw [← hxk_val, hnot_py (x + (k : ZMod 142)) hxkP hxkh] at hs
                  cases hs
              have honly2 : (onlyAux p ((b2 - c3)) k 45 45 (holes p y k) v).testBit x.val = true := by
                apply onlyAux_mem p ((b2 - c3)) k hrep.fits_p (by omega) 45 45 x.val v le_rfl _ (holes p y k) hholes_x
                intro d hd1 hd45 hdgt hvbit
                have hd_lt_k : d < k := by
                  have hne_dk : d ≠ k := by
                    intro heq; subst heq
                    rw [hcutu, if_pos rfl] at hvbit; cases hvbit
                  by_contra hge
                  have hgt : k < d := by omega
                  have hf := hkmax d hgt hd45
                  rw [hcutu] at hvbit
                  by_cases h : 45 - d = 45 - k
                  · rw [if_pos h] at hvbit; cases hvbit
                  · rw [if_neg h] at hvbit; rw [hf] at hvbit; cases hvbit
                by_cases h1 : (x + (d : ZMod 142)) ∈ P ∨ (x - (d : ZMod 142)) ∈ P
                · exact Or.inl ((hrep.testBit_halo hd1 hd45 x).mpr h1)
                by_cases h2 : ((x + (k : ZMod 142)) + (d : ZMod 142)) ∈ P ∨ ((x + (k : ZMod 142)) - (d : ZMod 142)) ∈ P
                · right
                  refine ⟨by omega, ?_⟩
                  rw [testBit_slide fits_halo (by omega)]
                  refine ⟨ZMod.val_lt x, ?_⟩
                  have hxk_val : (x + (k : ZMod 142)).val = (x.val + k) % 142 := by
                    have hklt : k % 142 = k := Nat.mod_eq_of_lt (by omega)
                    rw [ZMod.val_add, ZMod.val_natCast, hklt]
                  rw [← hxk_val]
                  exact (hrep.testBit_halo hd1 hd45 (x + (k : ZMod 142))).mpr h2
                exfalso
                push Not at h1 h2
                obtain ⟨z, hz1, hz2⟩ := hw d hd1 hd45
                let Q2 := insert (x + (k : ZMod 142)) (insert x P)
                have hnotQ2 : ¬ (z ∈ Q2 ∧ z + (d : ZMod 142) ∈ Q2) := by
                  rintro ⟨hzQ, hzdQ⟩
                  have hne_kd1 : x + (k : ZMod 142) ≠ x + (d : ZMod 142) := by
                    intro heq
                    have h0 : ((k - d : ℕ) : ZMod 142) = 0 := by
                      rw [Nat.cast_sub hd_lt_k.le]
                      calc (k : ZMod 142) - d = (x + k) - (x + d) := by ring
                        _ = 0 := by rw [heq, sub_self]
                    have hv := congrArg ZMod.val h0
                    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
                    omega
                  have hne_kd2 : x + (k : ZMod 142) + (d : ZMod 142) ≠ x := by
                    intro heq
                    have h0 : ((k + d : ℕ) : ZMod 142) = 0 := by
                      rw [Nat.cast_add]
                      calc (k : ZMod 142) + d = (x + k + d) - x := by ring
                        _ = 0 := by rw [heq, sub_self]
                    have hv := congrArg ZMod.val h0
                    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
                    omega
                  have hne_d0 : (d : ZMod 142) ≠ 0 := by
                    intro h0
                    have hv := congrArg ZMod.val h0
                    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
                    omega
                  simp only [Q2, mem_insert] at hzQ hzdQ
                  rcases hzQ with hz1 | hz2 | hzP
                  · rw [hz1] at hzdQ
                    rcases hzdQ with heq | heq | hzdP
                    · exact hne_d0 (by calc (d : ZMod 142) = (x + k + d) - (x + k) := by ring
                        _ = 0 := by rw [heq, sub_self])
                    · exact hne_kd2 heq
                    · exact h2.1 hzdP
                  · rw [hz2] at hzdQ
                    rcases hzdQ with heq | heq | hzdP
                    · exact hne_kd1 heq.symm
                    · exact hne_d0 (by calc (d : ZMod 142) = (x + d) - x := by ring
                        _ = 0 := by rw [heq, sub_self])
                    · exact h1.1 hzdP
                  · rcases hzdQ with heq | heq | hzdP
                    · have hzeq : z = x + (k : ZMod 142) - (d : ZMod 142) := by rw [← heq]; ring
                      rw [hzeq] at hzP; exact h2.2 hzP
                    · have hzeq : z = x - (d : ZMod 142) := by rw [← heq]; ring
                      rw [hzeq] at hzP; exact h1.2 hzP
                    · exact hv_no d hd1 hd45 hvbit z hzP hzdP
                have hex_y : ∃ y' : ZMod 142, y' ∉ Q2 ∧ d ≤ w y' := by
                  by_cases h1' : z ∈ Q2
                  · exact ⟨z + (d : ZMod 142), fun h2' => hnotQ2 ⟨h1', h2'⟩, hz2⟩
                  · exact ⟨z, h1', hz1⟩
                obtain ⟨y', hy'not, hwy'⟩ := hex_y
                have hy'xk : y' ≠ x + (k : ZMod 142) := fun h => hy'not (by simp [Q2, h])
                have hy'x : y' ≠ x := fun h => hy'not (by simp [Q2, h])
                have hy'P : y' ∉ P := fun h => hy'not (by simp [Q2, h])
                have hdisj : Disjoint P {x, x + (k : ZMod 142), y'} := by
                  rw [Finset.disjoint_right]
                  intro t ht
                  simp only [mem_insert, mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl
                  · exact hxP
                  · exact hxkP
                  · exact hy'P
                have hcard3 : ({x, x + (k : ZMod 142), y'} : Finset (ZMod 142)).card = 3 := by
                  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                  · simp [Ne.symm hy'xk]
                  · simp [hx_ne_xk, Ne.symm hy'x]
                have hbv := billVal_le_sum w hw P {x, x + (k : ZMod 142), y'} hdisj u hno
                rw [hcard3, ← he, ← hn] at hbv
                have hsplit : ∑ t ∈ univ \ P, w t =
                    w x + w (x + (k : ZMod 142)) + w y' +
                      ∑ t ∈ univ \ (P ∪ {x, x + (k : ZMod 142), y'}), w t := by
                  have heq : univ \ P = insert x (insert (x + (k : ZMod 142))
                      (insert y' (univ \ (P ∪ {x, x + (k : ZMod 142), y'})))) := by
                    ext t
                    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_union, mem_singleton]
                    by_cases ht1 : t = x
                    · subst ht1; simp [hxP]
                    · by_cases ht2 : t = x + (k : ZMod 142)
                      · subst ht2; simp [hxkP]
                      · by_cases ht3 : t = y'
                        · subst ht3; simp [hy'P]
                        · simp [ht1, ht2, ht3]
                  rw [heq, Finset.sum_insert (by simp [hx_ne_xk, Ne.symm hy'x]),
                    Finset.sum_insert (by simp [Ne.symm hy'xk]),
                    Finset.sum_insert (by simp)]
                  omega
                dsimp only [b2, b1, c3] at hdgt ⊢
                omega
              have hfits_only2 : Fits 142 (onlyAux p ((b2 - c3)) k 45 45 (holes p y k) v) := by
                have hmon : ∀ (fl dd yy vv : ℕ), Fits 142 yy → Fits 142 (onlyAux p ((b2 - c3)) k fl dd yy vv) := by
                  intro fl
                  induction fl with
                  | zero => intro _ yy _ hyf; exact hyf
                  | succ fl' ih' =>
                    intro dd yy vv hyf
                    simp only [onlyAux]
                    cases Bool.or (Nat.beq vv 0) (Nat.beq yy 0) <;> simp only []
                    · cases Nat.ble dd ((b2 - c3)) <;> simp only []
                      · apply ih'
                        cases Nat.beq ((vv &&& 1)) 1 <;> simp only []
                        · exact hyf
                        · exact hyf.land_left
                      · exact hyf
                    · exact hyf
                exact hmon 45 45 (holes p y k) v hholes_fits
              have hland2 : ((m &&& (onlyAux p ((b2 - c3)) k 45 45 (holes p y k) v))).testBit x.val = true := by
                rw [Nat.testBit_land, hmx, honly2]; rfl
              have hstep2_ok := visitAux_sound _ 142 _ hfits_only2.land_right hchk x.val hland2
              dsimp only [step2] at hstep2_ok
              have hrep1 := hrep.insert x hxP
              have hno1 := noPair_step hrep hv_no x
              have hxk_not1 : (x + (k : ZMod 142)) ∉ insert x P := by
                simp [Ne.symm hx_ne_xk, hxkP]
              have hx2_eq : mod142 ((x.val + k)) = (x + (k : ZMod 142)).val := by
                have hklt : k % 142 = k := Nat.mod_eq_of_lt (by omega)
                rw [mod142_eq (by have := ZMod.val_lt x; omega),
                  ZMod.val_add, ZMod.val_natCast, hklt]
              rw [hx2_eq] at hstep2_ok
              have hrep2 := hrep1.insert (x + (k : ZMod 142)) hxk_not1
              have hno2 := noPair_step hrep1 hno1 (x + (k : ZMod 142))
              have he1 : (e + (crossList x.val pl 0)) = pairCost (insert x P) := by
                rw [he, hrep.crossList_eq x, pairInsert P x hxP]
              have he2 : (((e + (crossList x.val pl 0))) + (crossList (x + (k : ZMod 142)).val (x.val :: pl) 0)) =
                  pairCost (insert (x + (k : ZMod 142)) (insert x P)) := by
                rw [he1, hrep1.crossList_eq (x + (k : ZMod 142)), pairInsert _ _ hxk_not1]
              have hn2 : (n + 2) = (insert (x + (k : ZMod 142)) (insert x P)).card := by
                rw [hn, Finset.card_insert_of_notMem hxk_not1, Finset.card_insert_of_notMem hxP]
              have hb2' : ∑ z ∈ univ \ insert (x + (k : ZMod 142)) (insert x P), w z ≤ b2 := by
                have hsplit : ∑ z ∈ univ \ P, w z =
                    w x + w (x + (k : ZMod 142)) +
                      ∑ z ∈ univ \ insert (x + (k : ZMod 142)) (insert x P), w z := by
                  have heq : univ \ P = insert x (insert (x + (k : ZMod 142))
                      (univ \ insert (x + (k : ZMod 142)) (insert x P))) := by
                    ext z; simp only [mem_sdiff, mem_univ, true_and, mem_insert]
                    by_cases hz1 : z = x
                    · subst hz1; simp [hxP]
                    · by_cases hz2 : z = x + (k : ZMod 142)
                      · subst hz2; simp [hxkP]
                      · simp [hz1, hz2]
                  rw [heq, Finset.sum_insert (by simp [hx_ne_xk]), Finset.sum_insert (by simp)]
                  omega
                dsimp only [b2, b1]
                omega
              let q1 := ((slide p (mod142 ((x.val + 97)))) ||| (slide r (mod142 ((239 - x.val)))))
              let p1 := (p ||| ((1 <<< x.val)))
              let r1 := (r ||| ((1 <<< (Bool.rec ((142 - x.val)) 0 (Nat.beq x.val 0)))))
              let pl1 := x.val :: pl
              let u1 := (v ^^^ ((v &&& q1)))
              let e1 := (e + (crossList x.val pl 0))
              let x2 := (x + (k : ZMod 142)).val
              let q2 := ((slide p1 (mod142 ((x2 + 97)))) ||| (slide r1 (mod142 ((239 - x2)))))
              let p2 := (p1 ||| ((1 <<< x2)))
              let r2 := (r1 ||| ((1 <<< (Bool.rec ((142 - x2)) 0 (Nat.beq x2 0)))))
              let u2 := (u1 ^^^ ((u1 &&& q2)))
              let e2 := (e1 + (crossList x2 pl1 0))
              have hm2 := checkMask_sound fuel allBits p2 r2 (x2 :: pl1) u2 e2 ((n + 2)) b2
                (insert (x + (k : ZMod 142)) (insert x P)) w hw
                hrep2 hv_fits.xor_land.xor_land hno2 he2 hn2 hb2' hstep2_ok
              exact false_of_maskOk_all hv_fits.xor_land.xor_land hno2 hw hm2

lemma fits_of_lt {n a : ℕ} (h : a < 2 ^ n) : Fits n a := by
  intro i hi
  by_contra hge
  have hle : n ≤ i := by omega
  have hlt : a < 2 ^ i := lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
  rw [Nat.testBit_lt_two_pow hlt] at hi
  cases hi

lemma rep_of_dec (p r : ℕ) (pl : List ℕ) (P : Finset (ZMod 142))
    (hp_lt : p < 2 ^ 142) (hr_lt : r < 2 ^ 142)
    (hp : ∀ i : Fin 142, p.testBit i.val = decide ((i.val : ZMod 142) ∈ P))
    (hr : ∀ i : Fin 142, r.testBit i.val = decide ((-(i.val : ZMod 142)) ∈ P))
    (hnd : pl.Nodup) (hlt : ∀ x ∈ pl, x < 142)
    (hmem : ∀ x : ZMod 142, decide (x ∈ P) = decide (x.val ∈ pl)) :
    Rep p r pl P := by
  refine ⟨?_, ?_, hnd, hlt, ?_⟩
  · intro i
    by_cases hi : i < 142
    · rw [hp ⟨i, hi⟩, decide_eq_true_eq]
      exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
    · have hfalse : p.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hp_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hfalse, hi]
  · intro i
    by_cases hi : i < 142
    · rw [hr ⟨i, hi⟩, decide_eq_true_eq]
      exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
    · have hfalse : r.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hfalse, hi]
  · intro x
    have := hmem x
    simpa [decide_eq_decide] using this

lemma noPair_of_dec (P : Finset (ZMod 142)) (u : ℕ)
    (h : ∀ d : Fin 45, u.testBit (45 - (d.val + 1)) = true →
      ∀ x ∈ P, (x + ((d.val + 1 : ℕ) : ZMod 142)) ∉ P) : NoPair P u := by
  intro d hd1 hd2 hbit x hx
  have hlt : d - 1 < 45 := by omega
  have heq : (d - 1) + 1 = d := by omega
  have := h ⟨d - 1, hlt⟩ (by simpa [heq] using hbit) x hx
  simpa [heq] using this

lemma maskOk_of_eq {m1 m2 : ℕ} {P u w} (heq : m1 = m2) (h : MaskOk m1 P u w) :
    MaskOk m2 P u w :=
  heq ▸ h

lemma maskOk_of_not_le_halo {P : Finset (ZMod 142)} {u : ℕ} {w : ZMod 142 → ℕ}
    (hune : u ≠ 0) (x : ZMod 142)
    (hh : (x + (topD u : ZMod 142)) ∈ P ∨ (x - (topD u : ZMod 142)) ∈ P)
    (hnot : ¬ (topD u ≤ w x)) : MaskOk (1 <<< x.val) P u w := by
  refine ⟨hune, ?_, ?_⟩
  · intro z hz _
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at hz
    have hzx : z = x := ZMod.val_injective 142 (by omega)
    subst hzx; exact hnot
  · intro z hz _ _ hzh _
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at hz
    have hzx : z = x := ZMod.val_injective 142 (by omega)
    subst hzx
    rcases hh with h1 | h2
    · exact (hzh.1 h1).elim
    · exact (hzh.2 h2).elim

lemma maskOk_of_not_le_pair {P : Finset (ZMod 142)} {u : ℕ} {w : ZMod 142 → ℕ}
    (hune : u ≠ 0) (x : ZMod 142)
    (hnh : (x + (topD u : ZMod 142)) ∉ P ∧ (x - (topD u : ZMod 142)) ∉ P)
    (hnot : ¬ (topD u ≤ w x ∧ topD u ≤ w (x + (topD u : ZMod 142)))) :
    MaskOk (1 <<< x.val) P u w := by
  refine ⟨hune, ?_, ?_⟩
  · intro z hz hh
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at hz
    have hzx : z = x := ZMod.val_injective 142 (by omega)
    subst hzx
    rcases hh with h1 | h2
    · exact (hnh.1 h1).elim
    · exact (hnh.2 h2).elim
  · intro z hz _ _ _ _
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at hz
    have hzx : z = x := ZMod.val_injective 142 (by omega)
    subst hzx; exact hnot

end Stick142

namespace LeafProof

open Finset Stick142

private def st_1_P : Finset (ZMod 142) := {0, 47, 6, 52}
private lemma st_1_rep : Rep 0x10800000000041 0x10000000000840000000000000000000001 [0, 47, 6, 52] st_1_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_1_fits : Fits 45 0x1e7fffffffef := fits_of_lt (by decide)
private lemma st_1_noPair : NoPair st_1_P 0x1e7fffffffef := noPair_of_dec _ _ (by decide +kernel)
private lemma st_1_cost : (90820 : ℕ) = pairCost st_1_P := by decide +kernel
private lemma st_1_card : (4 : ℕ) = st_1_P.card := by decide
private lemma st_1_c0 : checkMask 8 0x600000000000008200000000084 0x10800000000041 0x10000000000840000000000000000000001 [0, 47, 6, 52] 0x1e7fffffffef 90820 4 261 = true := rfl
private lemma st_1_c1 : checkMask 6 0x3ffffffff9fffffffffffff7dfffffffff7b 0x10800000000041 0x10000000000840000000000000000000001 [0, 47, 6, 52] 0x1e7fffffffef 90820 4 261 = true := rfl
private lemma st_1_or : (0x600000000000008200000000084 ||| 0x3ffffffff9fffffffffffff7dfffffffff7b) = allBits := rfl
private lemma st_1_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 6) (hpt3 : 46 ≤ w 52) : False := by
  have hb : ∑ x ∈ univ \ st_1_P, w x ≤ 261 := by
    have hsumP : 186 ≤ ∑ x ∈ st_1_P, w x := by
      change 186 ≤ ∑ x ∈ ({0, 47, 6, 52} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_1_P, w x + ∑ x ∈ univ \ st_1_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 8 0x600000000000008200000000084 0x10800000000041 0x10000000000840000000000000000000001 [0, 47, 6, 52] 0x1e7fffffffef 90820 4 261 st_1_P w hw st_1_rep st_1_fits st_1_noPair st_1_cost st_1_card hb st_1_c0)
  have hm1 := maskOk_or hm0 (checkMask_sound 6 0x3ffffffff9fffffffffffff7dfffffffff7b 0x10800000000041 0x10000000000840000000000000000000001 [0, 47, 6, 52] 0x1e7fffffffef 90820 4 261 st_1_P w hw st_1_rep st_1_fits st_1_noPair st_1_cost st_1_card hb st_1_c1)
  exact false_of_maskOk_all st_1_fits st_1_noPair hw (maskOk_of_eq st_1_or hm1)
private def st_2_P : Finset (ZMod 142) := {0, 47, 24, 70}
private lemma st_2_rep : Rep 0x400000800001000001 0x400000800001000000000000000001 [0, 47, 24, 70] st_2_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_2_fits : Fits 45 0x1fffff9fffff := fits_of_lt (by decide)
private lemma st_2_noPair : NoPair st_2_P 0x1fffff9fffff := noPair_of_dec _ _ (by decide +kernel)
private lemma st_2_cost : (107933 : ℕ) = pairCost st_2_P := by decide +kernel
private lemma st_2_card : (4 : ℕ) = st_2_P.card := by decide
private lemma st_2_c0 : checkMask 5 0x3fffffffffffffffffffffffffffffffffff 0x400000800001000001 0x400000800001000000000000000001 [0, 47, 24, 70] 0x1fffff9fffff 107933 4 261 = true := rfl
private lemma st_2_or : 0x3fffffffffffffffffffffffffffffffffff = allBits := rfl
private lemma st_2_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 24) (hpt3 : 46 ≤ w 70) : False := by
  have hb : ∑ x ∈ univ \ st_2_P, w x ≤ 261 := by
    have hsumP : 186 ≤ ∑ x ∈ st_2_P, w x := by
      change 186 ≤ ∑ x ∈ ({0, 47, 24, 70} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_2_P, w x + ∑ x ∈ univ \ st_2_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 5 0x3fffffffffffffffffffffffffffffffffff 0x400000800001000001 0x400000800001000000000000000001 [0, 47, 24, 70] 0x1fffff9fffff 107933 4 261 st_2_P w hw st_2_rep st_2_fits st_2_noPair st_2_cost st_2_card hb st_2_c0)
  exact false_of_maskOk_all st_2_fits st_2_noPair hw (maskOk_of_eq st_2_or hm0)
private def st_3_P : Finset (ZMod 142) := {0, 47, 31, 77}
private lemma st_3_rep : Rep 0x20000000800080000001 0x8000800000020000000000000001 [0, 47, 31, 77] st_3_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_3_fits : Fits 45 0x1fffdfff3fff := fits_of_lt (by decide)
private lemma st_3_noPair : NoPair st_3_P 0x1fffdfff3fff := noPair_of_dec _ _ (by decide +kernel)
private lemma st_3_cost : (113126 : ℕ) = pairCost st_3_P := by decide +kernel
private lemma st_3_card : (4 : ℕ) = st_3_P.card := by decide
private lemma st_3_c0 : checkMask 7 0x1a000000003d00000007 0x20000000800080000001 0x8000800000020000000000000001 [0, 47, 31, 77] 0x1fffdfff3fff 113126 4 261 = true := rfl
private lemma st_3_c1 : checkMask 7 0x3fffffffffffffffe5ffffffffc2fffffff8 0x20000000800080000001 0x8000800000020000000000000001 [0, 47, 31, 77] 0x1fffdfff3fff 113126 4 261 = true := rfl
private lemma st_3_or : (0x1a000000003d00000007 ||| 0x3fffffffffffffffe5ffffffffc2fffffff8) = allBits := rfl
private lemma st_3_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 31) (hpt3 : 46 ≤ w 77) : False := by
  have hb : ∑ x ∈ univ \ st_3_P, w x ≤ 261 := by
    have hsumP : 186 ≤ ∑ x ∈ st_3_P, w x := by
      change 186 ≤ ∑ x ∈ ({0, 47, 31, 77} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_3_P, w x + ∑ x ∈ univ \ st_3_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 7 0x1a000000003d00000007 0x20000000800080000001 0x8000800000020000000000000001 [0, 47, 31, 77] 0x1fffdfff3fff 113126 4 261 st_3_P w hw st_3_rep st_3_fits st_3_noPair st_3_cost st_3_card hb st_3_c0)
  have hm1 := maskOk_or hm0 (checkMask_sound 7 0x3fffffffffffffffe5ffffffffc2fffffff8 0x20000000800080000001 0x8000800000020000000000000001 [0, 47, 31, 77] 0x1fffdfff3fff 113126 4 261 st_3_P w hw st_3_rep st_3_fits st_3_noPair st_3_cost st_3_card hb st_3_c1)
  exact false_of_maskOk_all st_3_fits st_3_noPair hw (maskOk_of_eq st_3_or hm1)
private def st_5_P : Finset (ZMod 142) := {0, 47, 41, 87, 2}
private lemma st_5_rep : Rep 0x8000000000820000000005 0x100000000020800000000080000000000001 [0, 47, 41, 87, 2] st_5_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_5_fits : Fits 45 0x177fffffff8e := fits_of_lt (by decide)
private lemma st_5_noPair : NoPair st_5_P 0x177fffffff8e := noPair_of_dec _ _ (by decide +kernel)
private lemma st_5_cost : (174737 : ℕ) = pairCost st_5_P := by decide +kernel
private lemma st_5_card : (5 : ℕ) = st_5_P.card := by decide
private lemma st_5_c0 : checkMask 7 0x800000000002000000000180000000008 0x8000000000820000000005 0x100000000020800000000080000000000001 [0, 47, 41, 87, 2] 0x177fffffff8e 174737 5 216 = true := rfl
private lemma st_5_c1 : checkMask 4 0x3ff7ffffffffffdfffffffffe7fffffffff7 0x8000000000820000000005 0x100000000020800000000080000000000001 [0, 47, 41, 87, 2] 0x177fffffff8e 174737 5 216 = true := rfl
private lemma st_5_or : (0x800000000002000000000180000000008 ||| 0x3ff7ffffffffffdfffffffffe7fffffffff7) = allBits := rfl
private lemma st_5_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 41) (hpt3 : 46 ≤ w 87) (hpt4 : 45 ≤ w 2) : False := by
  have hb : ∑ x ∈ univ \ st_5_P, w x ≤ 216 := by
    have hsumP : 231 ≤ ∑ x ∈ st_5_P, w x := by
      change 231 ≤ ∑ x ∈ ({0, 47, 41, 87, 2} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_5_P, w x + ∑ x ∈ univ \ st_5_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 7 0x800000000002000000000180000000008 0x8000000000820000000005 0x100000000020800000000080000000000001 [0, 47, 41, 87, 2] 0x177fffffff8e 174737 5 216 st_5_P w hw st_5_rep st_5_fits st_5_noPair st_5_cost st_5_card hb st_5_c0)
  have hm1 := maskOk_or hm0 (checkMask_sound 4 0x3ff7ffffffffffdfffffffffe7fffffffff7 0x8000000000820000000005 0x100000000020800000000080000000000001 [0, 47, 41, 87, 2] 0x177fffffff8e 174737 5 216 st_5_P w hw st_5_rep st_5_fits st_5_noPair st_5_cost st_5_card hb st_5_c1)
  exact false_of_maskOk_all st_5_fits st_5_noPair hw (maskOk_of_eq st_5_or hm1)
private def st_6_P : Finset (ZMod 142) := {0, 47, 41, 87, 42}
private lemma st_6_rep : Rep 0x8000000000860000000001 0x30800000000080000000000001 [0, 47, 41, 87, 42] st_6_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_6_fits : Fits 45 0xe7fffffffc6 := fits_of_lt (by decide)
private lemma st_6_noPair : NoPair st_6_P 0xe7fffffffc6 := noPair_of_dec _ _ (by decide +kernel)
private lemma st_6_cost : (164692 : ℕ) = pairCost st_6_P := by decide +kernel
private lemma st_6_card : (5 : ℕ) = st_6_P.card := by decide
private lemma st_6_c0 : checkMask 7 0x80000000081000000010 0x8000000000860000000001 0x30800000000080000000000001 [0, 47, 41, 87, 42] 0xe7fffffffc6 164692 5 216 = true := rfl
private lemma st_6_c1 : checkMask 7 0x1fffffffffdfffdf7ffffffff7efffffffef 0x8000000000860000000001 0x30800000000080000000000001 [0, 47, 41, 87, 42] 0xe7fffffffc6 164692 5 216 = true := rfl
private lemma st_6_c2 : checkMask 7 0x200000000020002000000000000000000000 0x8000000000860000000001 0x30800000000080000000000001 [0, 47, 41, 87, 42] 0xe7fffffffc6 164692 5 216 = true := rfl
private lemma st_6_or : ((0x80000000081000000010 ||| 0x1fffffffffdfffdf7ffffffff7efffffffef) ||| 0x200000000020002000000000000000000000) = allBits := rfl
private lemma st_6_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 41) (hpt3 : 46 ≤ w 87) (hpt4 : 45 ≤ w 42) : False := by
  have hb : ∑ x ∈ univ \ st_6_P, w x ≤ 216 := by
    have hsumP : 231 ≤ ∑ x ∈ st_6_P, w x := by
      change 231 ≤ ∑ x ∈ ({0, 47, 41, 87, 42} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_6_P, w x + ∑ x ∈ univ \ st_6_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 7 0x80000000081000000010 0x8000000000860000000001 0x30800000000080000000000001 [0, 47, 41, 87, 42] 0xe7fffffffc6 164692 5 216 st_6_P w hw st_6_rep st_6_fits st_6_noPair st_6_cost st_6_card hb st_6_c0)
  have hm1 := maskOk_or hm0 (checkMask_sound 7 0x1fffffffffdfffdf7ffffffff7efffffffef 0x8000000000860000000001 0x30800000000080000000000001 [0, 47, 41, 87, 42] 0xe7fffffffc6 164692 5 216 st_6_P w hw st_6_rep st_6_fits st_6_noPair st_6_cost st_6_card hb st_6_c1)
  have hm2 := maskOk_or hm1 (checkMask_sound 7 0x200000000020002000000000000000000000 0x8000000000860000000001 0x30800000000080000000000001 [0, 47, 41, 87, 42] 0xe7fffffffc6 164692 5 216 st_6_P w hw st_6_rep st_6_fits st_6_noPair st_6_cost st_6_card hb st_6_c2)
  exact false_of_maskOk_all st_6_fits st_6_noPair hw (maskOk_of_eq st_6_or hm2)
private def st_8_P : Finset (ZMod 142) := {0, 47, 41, 87, 45, 43}
private lemma st_8_rep : Rep 0x8000000000aa0000000001 0x2a800000000080000000000001 [0, 47, 41, 87, 45, 43] st_8_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_8_fits : Fits 45 0x157fffffffc0 := fits_of_lt (by decide)
private lemma st_8_noPair : NoPair st_8_P 0x157fffffffc0 := noPair_of_dec _ _ (by decide +kernel)
private lemma st_8_cost : (216008 : ℕ) = pairCost st_8_P := by decide +kernel
private lemma st_8_card : (6 : ℕ) = st_8_P.card := by decide
private lemma st_8_c0 : checkMask 6 0x4000000000050000000100c000000d41 0x8000000000aa0000000001 0x2a800000000080000000000001 [0, 47, 41, 87, 45, 43] 0x157fffffffc0 216008 6 172 = true := rfl
private lemma st_8_c1 : checkMask 5 0x3fffbffffffffffafffffffeff3ffffff2be 0x8000000000aa0000000001 0x2a800000000080000000000001 [0, 47, 41, 87, 45, 43] 0x157fffffffc0 216008 6 172 = true := rfl
private lemma st_8_or : (0x4000000000050000000100c000000d41 ||| 0x3fffbffffffffffafffffffeff3ffffff2be) = allBits := rfl
private lemma st_8_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 41) (hpt3 : 46 ≤ w 87) (hpt4 : 45 ≤ w 45) (hpt5 : 44 ≤ w 43) : False := by
  have hb : ∑ x ∈ univ \ st_8_P, w x ≤ 172 := by
    have hsumP : 275 ≤ ∑ x ∈ st_8_P, w x := by
      change 275 ≤ ∑ x ∈ ({0, 47, 41, 87, 45, 43} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_8_P, w x + ∑ x ∈ univ \ st_8_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 6 0x4000000000050000000100c000000d41 0x8000000000aa0000000001 0x2a800000000080000000000001 [0, 47, 41, 87, 45, 43] 0x157fffffffc0 216008 6 172 st_8_P w hw st_8_rep st_8_fits st_8_noPair st_8_cost st_8_card hb st_8_c0)
  have hm1 := maskOk_or hm0 (checkMask_sound 5 0x3fffbffffffffffafffffffeff3ffffff2be 0x8000000000aa0000000001 0x2a800000000080000000000001 [0, 47, 41, 87, 45, 43] 0x157fffffffc0 216008 6 172 st_8_P w hw st_8_rep st_8_fits st_8_noPair st_8_cost st_8_card hb st_8_c1)
  exact false_of_maskOk_all st_8_fits st_8_noPair hw (maskOk_of_eq st_8_or hm1)
private def st_7_P : Finset (ZMod 142) := {0, 47, 41, 87, 45}
private lemma st_7_rep : Rep 0x8000000000a20000000001 0x22800000000080000000000001 [0, 47, 41, 87, 45] st_7_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_7_fits : Fits 45 0x157fffffffc6 := fits_of_lt (by decide)
private lemma st_7_noPair : NoPair st_7_P 0x157fffffffc6 := noPair_of_dec _ _ (by decide +kernel)
private lemma st_7_cost : (164368 : ℕ) = pairCost st_7_P := by decide +kernel
private lemma st_7_card : (5 : ℕ) = st_7_P.card := by decide
private lemma st_7_c0 : checkMask 7 0x3ffffffffffffffffffffffff7ffffffffff 0x8000000000a20000000001 0x22800000000080000000000001 [0, 47, 41, 87, 45] 0x157fffffffc6 164368 5 216 = true := rfl
private lemma st_7_or : (0x3ffffffffffffffffffffffff7ffffffffff ||| 0x80000000000) = allBits := rfl
private lemma st_7_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 41) (hpt3 : 46 ≤ w 87) (hpt4 : 45 ≤ w 45) : False := by
  have hb : ∑ x ∈ univ \ st_7_P, w x ≤ 216 := by
    have hsumP : 231 ≤ ∑ x ∈ st_7_P, w x := by
      change 231 ≤ ∑ x ∈ ({0, 47, 41, 87, 45} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_7_P, w x + ∑ x ∈ univ \ st_7_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 7 0x3ffffffffffffffffffffffff7ffffffffff 0x8000000000a20000000001 0x22800000000080000000000001 [0, 47, 41, 87, 45] 0x157fffffffc6 164368 5 216 st_7_P w hw st_7_rep st_7_fits st_7_noPair st_7_cost st_7_card hb st_7_c0)
  have hm1 := maskOk_or hm0 (maskOk_of_eq (rfl : (1 <<< (43 : ZMod 142).val) = 0x80000000000) (maskOk_of_not_le_halo (by decide) (43 : ZMod 142) (by decide) (fun hwx => st_8_false w hw hlt hpt0 hpt1 hpt2 hpt3 hpt4 hwx)))
  exact false_of_maskOk_all st_7_fits st_7_noPair hw (maskOk_of_eq st_7_or hm1)
private def st_9_P : Finset (ZMod 142) := {0, 47, 41, 87, 86}
private lemma st_9_rep : Rep 0xc000000000820000000001 0x20800000000180000000000001 [0, 47, 41, 87, 86] st_9_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_9_fits : Fits 45 0xf7fffffff8e := fits_of_lt (by decide)
private lemma st_9_noPair : NoPair st_9_P 0xf7fffffff8e := noPair_of_dec _ _ (by decide +kernel)
private lemma st_9_cost : (175785 : ℕ) = pairCost st_9_P := by decide +kernel
private lemma st_9_card : (5 : ℕ) = st_9_P.card := by decide
private lemma st_9_c0 : checkMask 7 0x4000000000020800000001c0000000008 0xc000000000820000000001 0x20800000000180000000000001 [0, 47, 41, 87, 86] 0xf7fffffff8e 175785 5 216 = true := rfl
private lemma st_9_c1 : checkMask 4 0x3ffbffffffffffdf7fffffffe3fffffffff7 0xc000000000820000000001 0x20800000000180000000000001 [0, 47, 41, 87, 86] 0xf7fffffff8e 175785 5 216 = true := rfl
private lemma st_9_or : (0x4000000000020800000001c0000000008 ||| 0x3ffbffffffffffdf7fffffffe3fffffffff7) = allBits := rfl
private lemma st_9_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 41) (hpt3 : 46 ≤ w 87) (hpt4 : 45 ≤ w 86) : False := by
  have hb : ∑ x ∈ univ \ st_9_P, w x ≤ 216 := by
    have hsumP : 231 ≤ ∑ x ∈ st_9_P, w x := by
      change 231 ≤ ∑ x ∈ ({0, 47, 41, 87, 86} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_9_P, w x + ∑ x ∈ univ \ st_9_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 7 0x4000000000020800000001c0000000008 0xc000000000820000000001 0x20800000000180000000000001 [0, 47, 41, 87, 86] 0xf7fffffff8e 175785 5 216 st_9_P w hw st_9_rep st_9_fits st_9_noPair st_9_cost st_9_card hb st_9_c0)
  have hm1 := maskOk_or hm0 (checkMask_sound 4 0x3ffbffffffffffdf7fffffffe3fffffffff7 0xc000000000820000000001 0x20800000000180000000000001 [0, 47, 41, 87, 86] 0xf7fffffff8e 175785 5 216 st_9_P w hw st_9_rep st_9_fits st_9_noPair st_9_cost st_9_card hb st_9_c1)
  exact false_of_maskOk_all st_9_fits st_9_noPair hw (maskOk_of_eq st_9_or hm1)
private def st_4_P : Finset (ZMod 142) := {0, 47, 41, 87}
private lemma st_4_rep : Rep 0x8000000000820000000001 0x20800000000080000000000001 [0, 47, 41, 87] st_4_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_4_fits : Fits 45 0x1f7fffffffcf := fits_of_lt (by decide)
private lemma st_4_noPair : NoPair st_4_P 0x1f7fffffffcf := noPair_of_dec _ _ (by decide +kernel)
private lemma st_4_cost : (113126 : ℕ) = pairCost st_4_P := by decide +kernel
private lemma st_4_card : (4 : ℕ) = st_4_P.card := by decide
private lemma st_4_c0 : checkMask 6 0x3fffffffffffffbfffffffffdbfffffffffb 0x8000000000820000000001 0x20800000000080000000000001 [0, 47, 41, 87] 0x1f7fffffffcf 113126 4 261 = true := rfl
private lemma st_4_or : ((((0x3fffffffffffffbfffffffffdbfffffffffb ||| 0x4) ||| 0x40000000000) ||| 0x200000000000) ||| 0x4000000000000000000000) = allBits := rfl
private lemma st_4_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 41) (hpt3 : 46 ≤ w 87) : False := by
  have hb : ∑ x ∈ univ \ st_4_P, w x ≤ 261 := by
    have hsumP : 186 ≤ ∑ x ∈ st_4_P, w x := by
      change 186 ≤ ∑ x ∈ ({0, 47, 41, 87} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_4_P, w x + ∑ x ∈ univ \ st_4_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 6 0x3fffffffffffffbfffffffffdbfffffffffb 0x8000000000820000000001 0x20800000000080000000000001 [0, 47, 41, 87] 0x1f7fffffffcf 113126 4 261 st_4_P w hw st_4_rep st_4_fits st_4_noPair st_4_cost st_4_card hb st_4_c0)
  have hm1 := maskOk_or hm0 (maskOk_of_eq (rfl : (1 <<< (2 : ZMod 142).val) = 0x4) (maskOk_of_not_le_halo (by decide) (2 : ZMod 142) (by decide) (fun hwx => st_5_false w hw hlt hpt0 hpt1 hpt2 hpt3 hwx)))
  have hm2 := maskOk_or hm1 (maskOk_of_eq (rfl : (1 <<< (42 : ZMod 142).val) = 0x40000000000) (maskOk_of_not_le_halo (by decide) (42 : ZMod 142) (by decide) (fun hwx => st_6_false w hw hlt hpt0 hpt1 hpt2 hpt3 hwx)))
  have hm3 := maskOk_or hm2 (maskOk_of_eq (rfl : (1 <<< (45 : ZMod 142).val) = 0x200000000000) (maskOk_of_not_le_halo (by decide) (45 : ZMod 142) (by decide) (fun hwx => st_7_false w hw hlt hpt0 hpt1 hpt2 hpt3 hwx)))
  have hm4 := maskOk_or hm3 (maskOk_of_eq (rfl : (1 <<< (86 : ZMod 142).val) = 0x4000000000000000000000) (maskOk_of_not_le_halo (by decide) (86 : ZMod 142) (by decide) (fun hwx => st_9_false w hw hlt hpt0 hpt1 hpt2 hpt3 hwx)))
  exact false_of_maskOk_all st_4_fits st_4_noPair hw (maskOk_of_eq st_4_or hm4)
private def st_10_P : Finset (ZMod 142) := {0, 47, 52, 98}
private lemma st_10_rep : Rep 0x4000000000010800000000001 0x840000000000100000000001 [0, 47, 52, 98] st_10_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_10_fits : Fits 45 0x1efffffffffd := fits_of_lt (by decide)
private lemma st_10_noPair : NoPair st_10_P 0x1efffffffffd := noPair_of_dec _ _ (by decide +kernel)
private lemma st_10_cost : (103776 : ℕ) = pairCost st_10_P := by decide +kernel
private lemma st_10_card : (4 : ℕ) = st_10_P.card := by decide
private lemma st_10_c0 : checkMask 4 0x3fffffffffffffffffffffffffffffffffff 0x4000000000010800000000001 0x840000000000100000000001 [0, 47, 52, 98] 0x1efffffffffd 103776 4 261 = true := rfl
private lemma st_10_or : 0x3fffffffffffffffffffffffffffffffffff = allBits := rfl
private lemma st_10_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 52) (hpt3 : 46 ≤ w 98) : False := by
  have hb : ∑ x ∈ univ \ st_10_P, w x ≤ 261 := by
    have hsumP : 186 ≤ ∑ x ∈ st_10_P, w x := by
      change 186 ≤ ∑ x ∈ ({0, 47, 52, 98} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_10_P, w x + ∑ x ∈ univ \ st_10_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 4 0x3fffffffffffffffffffffffffffffffffff 0x4000000000010800000000001 0x840000000000100000000001 [0, 47, 52, 98] 0x1efffffffffd 103776 4 261 st_10_P w hw st_10_rep st_10_fits st_10_noPair st_10_cost st_10_card hb st_10_c0)
  exact false_of_maskOk_all st_10_fits st_10_noPair hw (maskOk_of_eq st_10_or hm0)
private def st_11_P : Finset (ZMod 142) := {0, 47, 56, 102}
private lemma st_11_rep : Rep 0x40000000000100800000000001 0x804000000000010000000001 [0, 47, 56, 102] st_11_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_11_fits : Fits 45 0x1fefffffffdf := fits_of_lt (by decide)
private lemma st_11_noPair : NoPair st_11_P 0x1fefffffffdf := noPair_of_dec _ _ (by decide +kernel)
private lemma st_11_cost : (99384 : ℕ) = pairCost st_11_P := by decide +kernel
private lemma st_11_card : (4 : ℕ) = st_11_P.card := by decide
private lemma st_11_c0 : checkMask 5 0x70ffffefb7fffffffffeef7fffffffeffe 0x40000000000100800000000001 0x804000000000010000000001 [0, 47, 56, 102] 0x1fefffffffdf 99384 4 261 = true := rfl
private lemma st_11_c1 : checkMask 3 0x3f8f00001048000000000110800000001001 0x40000000000100800000000001 0x804000000000010000000001 [0, 47, 56, 102] 0x1fefffffffdf 99384 4 261 = true := rfl
private lemma st_11_or : (0x70ffffefb7fffffffffeef7fffffffeffe ||| 0x3f8f00001048000000000110800000001001) = allBits := rfl
private lemma st_11_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 56) (hpt3 : 46 ≤ w 102) : False := by
  have hb : ∑ x ∈ univ \ st_11_P, w x ≤ 261 := by
    have hsumP : 186 ≤ ∑ x ∈ st_11_P, w x := by
      change 186 ≤ ∑ x ∈ ({0, 47, 56, 102} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_11_P, w x + ∑ x ∈ univ \ st_11_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 5 0x70ffffefb7fffffffffeef7fffffffeffe 0x40000000000100800000000001 0x804000000000010000000001 [0, 47, 56, 102] 0x1fefffffffdf 99384 4 261 st_11_P w hw st_11_rep st_11_fits st_11_noPair st_11_cost st_11_card hb st_11_c0)
  have hm1 := maskOk_or hm0 (checkMask_sound 3 0x3f8f00001048000000000110800000001001 0x40000000000100800000000001 0x804000000000010000000001 [0, 47, 56, 102] 0x1fefffffffdf 99384 4 261 st_11_P w hw st_11_rep st_11_fits st_11_noPair st_11_cost st_11_card hb st_11_c1)
  exact false_of_maskOk_all st_11_fits st_11_noPair hw (maskOk_of_eq st_11_or hm1)
private def st_12_P : Finset (ZMod 142) := {0, 47, 59, 105}
private lemma st_12_rep : Rep 0x200000000000800800000000001 0x800800000000002000000001 [0, 47, 59, 105] st_12_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_12_fits : Fits 45 0x1ffdfffffeff := fits_of_lt (by decide)
private lemma st_12_noPair : NoPair st_12_P 0x1ffdfffffeff := noPair_of_dec _ _ (by decide +kernel)
private lemma st_12_cost : (96259 : ℕ) = pairCost st_12_P := by decide +kernel
private lemma st_12_card : (4 : ℕ) = st_12_P.card := by decide
private lemma st_12_c0 : checkMask 7 0x182000000009000340001044107 0x200000000000800800000000001 0x800800000000002000000001 [0, 47, 59, 105] 0x1ffdfffffeff 96259 4 261 = true := rfl
private lemma st_12_c1 : checkMask 5 0x3ffffffffe7dffffffff6fffcbfffefbbef8 0x200000000000800800000000001 0x800800000000002000000001 [0, 47, 59, 105] 0x1ffdfffffeff 96259 4 261 = true := rfl
private lemma st_12_or : (0x182000000009000340001044107 ||| 0x3ffffffffe7dffffffff6fffcbfffefbbef8) = allBits := rfl
private lemma st_12_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 59) (hpt3 : 46 ≤ w 105) : False := by
  have hb : ∑ x ∈ univ \ st_12_P, w x ≤ 261 := by
    have hsumP : 186 ≤ ∑ x ∈ st_12_P, w x := by
      change 186 ≤ ∑ x ∈ ({0, 47, 59, 105} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_12_P, w x + ∑ x ∈ univ \ st_12_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 7 0x182000000009000340001044107 0x200000000000800800000000001 0x800800000000002000000001 [0, 47, 59, 105] 0x1ffdfffffeff 96259 4 261 st_12_P w hw st_12_rep st_12_fits st_12_noPair st_12_cost st_12_card hb st_12_c0)
  have hm1 := maskOk_or hm0 (checkMask_sound 5 0x3ffffffffe7dffffffff6fffcbfffefbbef8 0x200000000000800800000000001 0x800800000000002000000001 [0, 47, 59, 105] 0x1ffdfffffeff 96259 4 261 st_12_P w hw st_12_rep st_12_fits st_12_noPair st_12_cost st_12_card hb st_12_c1)
  exact false_of_maskOk_all st_12_fits st_12_noPair hw (maskOk_of_eq st_12_or hm1)
private def st_13_P : Finset (ZMod 142) := {0, 47, 71, 117}
private lemma st_13_rep : Rep 0x200000000000800000800000000001 0x800000800000000002000001 [0, 47, 71, 117] st_13_P :=
  rep_of_dec _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
private lemma st_13_fits : Fits 45 0x1fffffcfffff := fits_of_lt (by decide)
private lemma st_13_noPair : NoPair st_13_P 0x1fffffcfffff := noPair_of_dec _ _ (by decide +kernel)
private lemma st_13_cost : (89380 : ℕ) = pairCost st_13_P := by decide +kernel
private lemma st_13_card : (4 : ℕ) = st_13_P.card := by decide
private lemma st_13_c0 : checkMask 6 0x100002100001000000200004107dfe 0x200000000000800000800000000001 0x800000800000000002000001 [0, 47, 71, 117] 0x1fffffcfffff 89380 4 261 = true := rfl
private lemma st_13_c1 : checkMask 4 0x3fffffeffffdeffffeffffffdffffbef8201 0x200000000000800000800000000001 0x800000800000000002000001 [0, 47, 71, 117] 0x1fffffcfffff 89380 4 261 = true := rfl
private lemma st_13_or : (0x100002100001000000200004107dfe ||| 0x3fffffeffffdeffffeffffffdffffbef8201) = allBits := rfl
private lemma st_13_false (w : ZMod 142 → ℕ) (hw : ∀ k : ℕ, 1 ≤ k → k ≤ 45 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) (hlt : ∑ x, w x < 448) (hpt0 : 47 ≤ w 0) (hpt1 : 47 ≤ w 47) (hpt2 : 46 ≤ w 71) (hpt3 : 46 ≤ w 117) : False := by
  have hb : ∑ x ∈ univ \ st_13_P, w x ≤ 261 := by
    have hsumP : 186 ≤ ∑ x ∈ st_13_P, w x := by
      change 186 ≤ ∑ x ∈ ({0, 47, 71, 117} : Finset (ZMod 142)), w x
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hsplit : ∑ x ∈ st_13_P, w x + ∑ x ∈ univ \ st_13_P, w x = ∑ x : ZMod 142, w x := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    omega
  have hm0 := (checkMask_sound 6 0x100002100001000000200004107dfe 0x200000000000800000800000000001 0x800000800000000002000001 [0, 47, 71, 117] 0x1fffffcfffff 89380 4 261 st_13_P w hw st_13_rep st_13_fits st_13_noPair st_13_cost st_13_card hb st_13_c0)
  have hm1 := maskOk_or hm0 (checkMask_sound 4 0x3fffffeffffdeffffeffffffdffffbef8201 0x200000000000800000800000000001 0x800000800000000002000001 [0, 47, 71, 117] 0x1fffffcfffff 89380 4 261 st_13_P w hw st_13_rep st_13_fits st_13_noPair st_13_cost st_13_card hb st_13_c1)
  exact false_of_maskOk_all st_13_fits st_13_noPair hw (maskOk_of_eq st_13_or hm1)

theorem solve : OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1_H1_R1.H3 := by
  intro a w ha hw0 hw47 hwa hwa46 hw
  by_contra hlt
  push Not at hlt
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact st_1_false w hw hlt hw0 hw47 hwa (by simpa [show (6 : ZMod 142) + 46 = 52 by decide] using hwa46)
  · exact st_2_false w hw hlt hw0 hw47 hwa (by simpa [show (24 : ZMod 142) + 46 = 70 by decide] using hwa46)
  · exact st_3_false w hw hlt hw0 hw47 hwa (by simpa [show (31 : ZMod 142) + 46 = 77 by decide] using hwa46)
  · exact st_4_false w hw hlt hw0 hw47 hwa (by simpa [show (41 : ZMod 142) + 46 = 87 by decide] using hwa46)
  · exact st_10_false w hw hlt hw0 hw47 hwa (by simpa [show (52 : ZMod 142) + 46 = 98 by decide] using hwa46)
  · exact st_11_false w hw hlt hw0 hw47 hwa (by simpa [show (56 : ZMod 142) + 46 = 102 by decide] using hwa46)
  · exact st_12_false w hw hlt hw0 hw47 hwa (by simpa [show (59 : ZMod 142) + 46 = 105 by decide] using hwa46)
  · exact st_13_false w hw hlt hw0 hw47 hwa (by simpa [show (71 : ZMod 142) + 46 = 117 by decide] using hwa46)

end LeafProof

theorem OMA.solution : OMA.R_minimum_matchsticks_for_consecutive_squares_R3_H3_R1_H2_R1_H1_R1.H3 :=
  LeafProof.solve
