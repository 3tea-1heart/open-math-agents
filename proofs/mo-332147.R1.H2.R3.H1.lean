import OMAReductions.R_mo_332147_R1_H2_R3
import Mathlib

-- Step mo-332147.R1.H2.R3.H1: finite simultaneous two-sign test for 48 <= n < 2^20
-- Credit: @benfavre

open Finset

namespace Mo332147H1Proof

private def NBITS : ℕ := 525312
private def ALLONES : ℕ := (1 <<< NBITS) - 1
private def HALF : ℕ := 524288
private def HALF_MASK : ℕ := (1 <<< HALF) - 1
private def TARGET : ℕ := HALF_MASK ^^^ ((1 <<< 24) - 1)

private def forceNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | k + 1 => f (k + 1)

private def foldRangeAux {α : Type} (fuel lo hi : ℕ) (f : α → ℕ → α) (acc : α) : α :=
  if hi ≤ lo then acc
  else match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if lo + 1 = hi then f acc lo
    else
      let mid := (lo + hi) / 2
      foldRangeAux fuel' mid hi f (foldRangeAux fuel' lo mid f acc)

private def oddPrimes1021 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
   521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
   617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
   719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821,
   823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
   929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]

private def pgList : List (ℕ × ℕ) :=
  [(3, 2), (5, 2), (7, 3), (11, 2), (13, 2), (17, 3), (19, 2), (23, 5), (29, 2), (31, 3),
   (37, 2), (41, 3), (43, 2), (47, 5), (53, 2), (59, 2), (61, 2), (67, 2), (71, 7), (73, 5),
   (79, 3), (83, 2), (89, 3), (97, 5), (101, 2), (103, 3), (107, 2), (109, 2), (113, 3), (127, 3),
   (131, 2), (137, 3), (139, 2), (149, 2), (151, 3), (157, 2), (163, 2), (167, 5), (173, 2), (179, 2),
   (181, 2), (191, 7), (193, 5), (197, 2), (199, 3), (211, 2), (223, 3), (227, 2), (229, 2), (233, 3),
   (239, 7), (241, 7), (251, 2), (257, 3), (263, 5), (269, 2), (271, 3), (277, 2), (281, 3), (283, 2),
   (293, 2), (307, 2), (311, 11), (313, 5), (317, 2), (331, 2), (337, 5), (347, 2), (349, 2), (353, 3),
   (359, 7), (367, 3), (373, 2), (379, 2), (383, 5), (389, 2), (397, 2), (401, 3), (409, 7), (419, 2),
   (421, 2), (431, 7), (433, 5), (439, 3), (443, 2), (449, 3), (457, 5), (461, 2), (463, 3), (467, 2),
   (479, 13), (487, 3), (491, 2), (499, 2)]

private def stragPP : List (ℕ × ℕ) :=
  [(544140, 544699), (638292, 638801), (807542, 808153), (814950, 815539)]

private def stragPM : List (ℕ × ℕ) :=
  [(708640, 709151)]

private def stragMP : List (ℕ × ℕ) :=
  [(302222, 302759), (377034, 377543), (426574, 427079), (512012, 512573),
   (629014, 629591), (729876, 730399), (746190, 746743), (853140, 853687),
   (903996, 904511), (960104, 960677), (1000540, 1001303), (1038732, 1039421)]

private def stragMM : List (ℕ × ℕ) :=
  [(446624, 447217), (579920, 580673), (767192, 767707), (866058, 866641), (866154, 866689)]

private def geoMask (p M : ℕ) : ℕ := ((1 <<< (M * p)) - 1) / ((1 <<< p) - 1)

private def multMask (allO p : ℕ) : ℕ :=
  let s := (3 * p - 1) / 2
  let M := (NBITS - s + p - 1) / p
  (geoMask p M <<< s) &&& allO

private def buildSieve (allO : ℕ) : ℕ :=
  oddPrimes1021.foldl (fun acc p => forceNat (acc &&& (allO ^^^ multMask allO p)) id) (allO - 1)

private def myJacobiNatAux (fuel a b : ℕ) : ℤ :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    if b ≤ 1 then 1
    else
      let a' := a % b
      if a' = 0 then 0
      else if a' % 2 = 0 then
        (if b % 8 = 1 ∨ b % 8 = 7 then 1 else -1) * myJacobiNatAux fuel' (a' / 2) b
      else
        (if a' % 4 = 3 ∧ b % 4 = 3 then -1 else 1) * myJacobiNatAux fuel' (b % a') a'

private def myJacobiNat (a b : ℕ) : ℤ := myJacobiNatAux 80 a b

private def sqEvenStep (s acc : ℕ) (n : ℕ) : ℕ :=
  match n with
  | 0 => acc
  | n' + 1 => forceNat (acc ||| (1 <<< (s * s))) fun acc' => sqEvenStep (s + 1) acc' n'

private def sqEvenOuter (s acc : ℕ) (chunks : ℕ) : ℕ :=
  match chunks with
  | 0 => acc
  | c' + 1 => forceNat (sqEvenStep s acc 24) fun acc' => sqEvenOuter (s + 24) acc' c'

private def sqEvenMask : ℕ := sqEvenOuter 5 0 30

private def qrMasksAux (p g x : ℕ) (acc : ℕ × ℕ) (fuel : ℕ) : ℕ × ℕ :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    let r1 := (x * x) % p
    let i1 := if r1 % 2 = 1 then (r1 - 1) / 2 else (r1 + p - 1) / 2
    let r2 := (g * r1) % p
    let i2 := if r2 % 2 = 1 then (r2 - 1) / 2 else (r2 + p - 1) / 2
    forceNat (acc.1 ||| (1 <<< i1)) fun a1 =>
    forceNat (acc.2 ||| (1 <<< i2)) fun a2 =>
    qrMasksAux p g (x + 1) (a1, a2) fuel'

private def primePN (allO sm sm15 sm37 p g : ℕ) : ℕ × ℕ :=
  let (R, NR) := qrMasksAux p g 1 (0, 0) ((p - 1) / 2)
  let reps := (NBITS + p - 1) / p
  forceNat (geoMask p reps) fun gp =>
  forceNat ((R * gp) &&& allO) fun repR =>
  forceNat ((NR * gp) &&& allO) fun repNR =>
  if p % 4 = 1 then
    forceNat (sm &&& repR) fun P =>
    forceNat (sm &&& repNR) fun N => (P, N)
  else
    forceNat ((sm15 &&& repR) ||| (sm37 &&& repNR)) fun P =>
    forceNat ((sm15 &&& repNR) ||| (sm37 &&& repR)) fun N => (P, N)

private def mulPN (a b : ℕ × ℕ) : ℕ × ℕ :=
  forceNat ((a.1 &&& b.1) ||| (a.2 &&& b.2)) fun P =>
  forceNat ((a.1 &&& b.2) ||| (a.2 &&& b.1)) fun N => (P, N)

private def applyShiftsAux (halfM pm m s : ℕ) (cov : ℕ × ℕ) (fuel : ℕ) : ℕ × ℕ :=
  match fuel with
  | 0 => cov
  | fuel' + 1 =>
    let k := m * s * s
    if k ≤ 1000 then
      let t := k / 2
      forceNat ((pm >>> t) &&& halfM) fun sh =>
      if k % 2 = 1 then
        forceNat (cov.1 ||| (sh &&& (halfM ^^^ ((1 <<< (t + 1)) - 1)))) fun c1 =>
        applyShiftsAux halfM pm m (s + 1) (c1, cov.2) fuel'
      else
        forceNat (cov.2 ||| (sh &&& (halfM ^^^ ((1 <<< t) - 1)))) fun c2 =>
        applyShiftsAux halfM pm m (s + 1) (cov.1, c2) fuel'
    else cov

private def applyShifts (halfM pm m : ℕ) (cov : ℕ × ℕ) : ℕ × ℕ :=
  forceNat pm fun pm' =>
  if pm' = 0 then cov else applyShiftsAux halfM pm' m 1 cov 32

private def applyQPN (halfM sm1 sm3 sm5 sm7 sm13 sm57 q : ℕ) (pn : ℕ × ℕ)
    (st : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  let (cPP, cPM, cMP, cMM) := st
  let (Pq, Nq) := pn
  let cPP1 := applyShifts halfM (Pq &&& sm13) q cPP
  let cPM1 := applyShifts halfM (Pq &&& sm57) q cPM
  let cMP1 := applyShifts halfM (Nq &&& sm57) q cMP
  let cMM1 := applyShifts halfM (Nq &&& sm13) q cMM
  if 2 * q ≤ 1000 then
    (applyShifts halfM ((Pq &&& sm1) ||| (Nq &&& sm3)) (2 * q) cPP1,
     applyShifts halfM ((Pq &&& sm7) ||| (Nq &&& sm5)) (2 * q) cPM1,
     applyShifts halfM ((Pq &&& sm5) ||| (Nq &&& sm7)) (2 * q) cMP1,
     applyShifts halfM ((Nq &&& sm1) ||| (Pq &&& sm3)) (2 * q) cMM1)
  else (cPP1, cPM1, cMP1, cMM1)

private def addStrags (L : List (ℕ × ℕ)) (cov : ℕ × ℕ) : ℕ × ℕ :=
  L.foldl (fun c np =>
    if np.1 % 2 = 0 then (c.1 ||| (1 <<< (np.1 / 2)), c.2)
    else (c.1, c.2 ||| (1 <<< (np.1 / 2)))) cov

private def checkStrag (sm : ℕ) (a b : ℤ) (np : ℕ × ℕ) : Bool :=
  let n := np.1
  let p := np.2
  decide (n < p ∧ p < 2 * n ∧ p % 2 = 1 ∧ p / 2 < NBITS ∧
    sm.testBit (p / 2) = true ∧
    (if p % 4 = 1 then (1 : ℤ) else -1) * myJacobiNat n p = a ∧
    (if p % 8 = 1 ∨ p % 8 = 7 then (1 : ℤ) else -1) * myJacobiNat n p = b)

private def checkCov (tgt : ℕ) (c : ℕ × ℕ) : Bool :=
  decide ((c.1 &&& tgt) = tgt ∧ (c.2 &&& tgt) = tgt)

private def mainStep (allO halfM sm sm1 sm3 sm5 sm7 sm13 sm57 sm15 sm37 : ℕ)
    (acc : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × (ℕ × ℕ)) × List (ℕ × (ℕ × ℕ)))
    (pg : ℕ × ℕ) :
    ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × (ℕ × ℕ)) × List (ℕ × (ℕ × ℕ)) :=
  let (st, p1s, p2s) := acc
  let (p, g) := pg
  let pn := primePN allO sm sm15 sm37 p g
  let st1 := applyQPN halfM sm1 sm3 sm5 sm7 sm13 sm57 p pn st
  let (st2, p2s') := p1s.foldl (fun acc2 item =>
    let (s, l2) := acc2
    let (p1, pn1) := item
    let q := p1 * p
    if q ≤ 500 then
      let pnq := mulPN pn1 pn
      let s' := applyQPN halfM sm1 sm3 sm5 sm7 sm13 sm57 q pnq s
      let l2' := if q ≤ 166 then (q, pnq) :: l2 else l2
      (s', l2')
    else (s, l2)) (st1, p2s)
  let st3 := p2s.foldl (fun s item =>
    let (q2, pn2) := item
    let q := q2 * p
    if q ≤ 500 then
      let pnq := mulPN pn2 pn
      applyQPN halfM sm1 sm3 sm5 sm7 sm13 sm57 q pnq s
    else s) st2
  let p1s' := if p ≤ 166 then (p, pn) :: p1s else p1s
  (st3, p1s', p2s')

private def runAllCheckWith (L : List (ℕ × ℕ)) : Bool :=
  forceNat ALLONES fun allO =>
  forceNat HALF_MASK fun halfM =>
  forceNat TARGET fun tgt =>
  forceNat (buildSieve allO) fun sm =>
  forceNat (geoMask 4 ((NBITS + 3) / 4)) fun g4 =>
  forceNat (sm &&& ((1 * g4) &&& allO)) fun sm1 =>
  forceNat (sm &&& ((2 * g4) &&& allO)) fun sm3 =>
  forceNat (sm &&& ((4 * g4) &&& allO)) fun sm5 =>
  forceNat (sm &&& ((8 * g4) &&& allO)) fun sm7 =>
  forceNat (sm1 ||| sm3) fun sm13 =>
  forceNat (sm5 ||| sm7) fun sm57 =>
  forceNat (sm1 ||| sm5) fun sm15 =>
  forceNat (sm3 ||| sm7) fun sm37 =>
  forceNat sqEvenMask fun sqM =>
  let st0 := applyQPN halfM sm1 sm3 sm5 sm7 sm13 sm57 1 (sm, 0) ((0, 0), (sqM, 0), (0, 0), (sqM, 0))
  let resAll := L.foldl (mainStep allO halfM sm sm1 sm3 sm5 sm7 sm13 sm57 sm15 sm37) (st0, [], [])
  let cPP' := addStrags stragPP resAll.1.1
  let cPM' := addStrags stragPM resAll.1.2.1
  let cMP' := addStrags stragMP resAll.1.2.2.1
  let cMM' := addStrags stragMM resAll.1.2.2.2
  checkCov tgt cPP' && checkCov tgt cPM' && checkCov tgt cMP' && checkCov tgt cMM' &&
  stragPP.all (checkStrag sm 1 1) &&
  stragPM.all (checkStrag sm 1 (-1)) &&
  stragMP.all (checkStrag sm (-1) 1) &&
  stragMM.all (checkStrag sm (-1) (-1))

private def runAllCheck : Bool := runAllCheckWith pgList

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_check : runAllCheck = true := by
  decide +kernel

/- Helper lemmas -/

private lemma forceNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceNat x f = f x := by
  cases x <;> rfl

private lemma foldRangeAux_inv {α : Type} {P : α → Prop} (f : α → ℕ → α)
    (fuel lo hi : ℕ) (acc : α)
    (hinv : ∀ x i, lo ≤ i → i < hi → P x → P (f x i)) (h0 : P acc) :
    P (foldRangeAux fuel lo hi f acc) := by
  induction fuel generalizing lo hi acc with
  | zero =>
    unfold foldRangeAux
    split_ifs <;> exact h0
  | succ k ih =>
    unfold foldRangeAux
    split_ifs with hle h1
    · exact h0
    · exact hinv acc lo (le_refl _) (by omega) h0
    · set mid := (lo + hi) / 2
      have hmid1 : lo ≤ mid := by omega
      have hmid2 : mid ≤ hi := by omega
      apply ih mid hi _ (fun x i hi1 hi2 => hinv x i (by omega) hi2)
      exact ih lo mid acc (fun x i hi1 hi2 => hinv x i hi1 (by omega)) h0

private lemma one_shiftLeft_eq (n : ℕ) : (1 : ℕ) <<< n = 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]

private lemma testBit_two_pow_sub_one_aux (m k : ℕ) :
    ((1 <<< m) - 1).testBit k = decide (k < m) := by
  rw [one_shiftLeft_eq]
  exact Nat.testBit_two_pow_sub_one m k

private lemma testBit_allOnes (k : ℕ) : ALLONES.testBit k = decide (k < NBITS) :=
  testBit_two_pow_sub_one_aux NBITS k

private lemma testBit_halfMask (k : ℕ) : HALF_MASK.testBit k = decide (k < HALF) :=
  testBit_two_pow_sub_one_aux HALF k

private lemma testBit_target (j : ℕ) : TARGET.testBit j = decide (24 ≤ j ∧ j < HALF) := by
  unfold TARGET
  rw [Nat.testBit_xor, testBit_halfMask, testBit_two_pow_sub_one_aux]
  unfold HALF
  by_cases h1 : j < 524288 <;> by_cases h2 : j < 24 <;> simp [h1, h2] <;> omega

private lemma testBit_of_lt_two_pow {x K n : ℕ} (hx : x < 2 ^ K) (hn : K ≤ n) :
    x.testBit n = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt : x < 2 ^ n := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hn)
  rw [Nat.div_eq_of_lt hlt]
  rfl

private lemma testBit_one_shiftLeft_eq {idx i : ℕ} (h : ((1 : ℕ) <<< idx).testBit i = true) :
    i = idx := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  cases hsub : i - idx with
  | zero => omega
  | succ d =>
    rw [hsub] at h
    have h0 : (1 : ℕ).testBit (d + 1) = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 1 / 2 ^ (d + 1) = 0 := Nat.div_eq_of_lt (by
        have : 2 ≤ 2 ^ (d + 1) := Nat.le_self_pow (by omega) 2
        omega)
      rw [this]; simp
    rw [h0] at h
    cases h.2

private lemma geoMask_succ {p : ℕ} (hp : 0 < p) (M : ℕ) :
    geoMask p (M + 1) = geoMask p M + 2 ^ (M * p) := by
  unfold geoMask
  rw [one_shiftLeft_eq, one_shiftLeft_eq, one_shiftLeft_eq]
  have hd_pos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := Nat.le_self_pow hp.ne' 2
    omega
  have h1 : 1 ≤ 2 ^ (M * p) := Nat.one_le_two_pow
  have heq : 2 ^ ((M + 1) * p) - 1 = (2 ^ (M * p) - 1) + (2 ^ p - 1) * 2 ^ (M * p) := by
    have hmul : (2 ^ p - 1) * 2 ^ (M * p) + 2 ^ (M * p) = 2 ^ p * 2 ^ (M * p) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos p)
    have hpow : 2 ^ ((M + 1) * p) = 2 ^ p * 2 ^ (M * p) := by
      rw [Nat.add_mul, one_mul, pow_add, mul_comm]
    omega
  rw [heq, Nat.add_mul_div_left _ _ hd_pos]

private lemma geoMask_lt {p : ℕ} (hp : 0 < p) (M : ℕ) :
    geoMask p M < 2 ^ (M * p) := by
  induction M with
  | zero => simp [geoMask]
  | succ M ih =>
    rw [geoMask_succ hp]
    have h2 : 2 ≤ 2 ^ p := Nat.le_self_pow hp.ne' 2
    have hpow : 2 ^ ((M + 1) * p) = 2 ^ p * 2 ^ (M * p) := by
      rw [Nat.add_mul, one_mul, pow_add, mul_comm]
    rw [hpow]
    nlinarith

private lemma testBit_add_of_lt {a b K n : ℕ} (ha : a < 2 ^ K) :
    (a + b * 2 ^ K).testBit n = if n < K then a.testBit n else b.testBit (n - K) := by
  by_cases hn : n < K
  · rw [if_pos hn]
    have hdiv : (a + b * 2 ^ K) / 2 ^ n = a / 2 ^ n + b * 2 ^ (K - n) := by
      have hK : 2 ^ K = 2 ^ (K - n) * 2 ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hn.le]
      rw [hK, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos n)]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
    have hev : 2 ∣ 2 ^ (K - n) := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := hev
    rw [ht, ← mul_assoc, mul_comm b 2, mul_assoc, Nat.add_mul_mod_self_left]
  · rw [if_neg hn]
    have hK : K ≤ n := by omega
    have hdiv : (a + b * 2 ^ K) / 2 ^ n = b / 2 ^ (n - K) := by
      have hpow : 2 ^ n = 2 ^ K * 2 ^ (n - K) := by
        rw [← pow_add, Nat.add_sub_cancel' hK]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos K),
        Nat.div_eq_of_lt ha, zero_add]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private lemma testBit_geoMask {p : ℕ} (hp : 0 < p) (M n : ℕ) :
    (geoMask p M).testBit n = decide (n < M * p ∧ n % p = 0) := by
  induction M with
  | zero => simp [geoMask]
  | succ M ih =>
    rw [geoMask_succ hp]
    have h1 : geoMask p M + 2 ^ (M * p) = geoMask p M + 1 * 2 ^ (M * p) := by ring
    rw [h1, testBit_add_of_lt (geoMask_lt hp M), ih]
    by_cases hn : n < M * p
    · rw [if_pos hn]
      have hlt : n < (M + 1) * p := by nlinarith
      simp [hn, hlt]
    · rw [if_neg hn]
      have hbit : (1 : ℕ).testBit (n - M * p) = decide (n - M * p = 0) := by
        cases h : n - M * p with
        | zero => decide
        | succ d =>
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 1 / 2 ^ (d + 1) = 0 := Nat.div_eq_of_lt (by
            have : 2 ≤ 2 ^ (d + 1) := Nat.le_self_pow (by omega) 2
            omega)
          rw [this]; simp
      rw [hbit]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro h0
        have heq : n = M * p := by omega
        subst heq
        exact ⟨by nlinarith, Nat.mul_mod_left M p⟩
      · rintro ⟨hlt, hmod⟩
        have hge : M * p ≤ n := by omega
        have hlt2 : n < M * p + p := by nlinarith
        have hsub : (n - M * p) % p = 0 := by
          have : n = M * p + (n - M * p) := by omega
          rw [this, Nat.mul_add_mod_self_right] at hmod
          exact hmod
        have hltp : n - M * p < p := by omega
        rw [Nat.mod_eq_of_lt hltp] at hsub
        exact hsub

private lemma geoMask_mul_lt {P M base : ℕ} (hP : 0 < P) (hb : base < 2 ^ P) :
    base * geoMask P M < 2 ^ (M * P) := by
  induction M with
  | zero => simp [geoMask]
  | succ M ih =>
    rw [geoMask_succ hP, mul_add]
    have hpow : 2 ^ ((M + 1) * P) = 2 ^ P * 2 ^ (M * P) := by
      rw [Nat.add_mul, one_mul, pow_add, mul_comm]
    rw [hpow]
    have hstep : base + 1 ≤ 2 ^ P := hb
    have hmul : (base + 1) * 2 ^ (M * P) ≤ 2 ^ P * 2 ^ (M * P) := Nat.mul_le_mul_right _ hstep
    rw [add_mul, one_mul] at hmul
    omega

private lemma testBit_mul_geoMask {P M base n : ℕ} (hP : 0 < P) (hb : base < 2 ^ P)
    (hn : n < M * P) :
    (base * geoMask P M).testBit n = base.testBit (n % P) := by
  induction M with
  | zero => simp at hn
  | succ M ih =>
    rw [geoMask_succ hP, mul_add, testBit_add_of_lt (geoMask_mul_lt hP hb)]
    by_cases hlt : n < M * P
    · rw [if_pos hlt]
      exact ih hlt
    · rw [if_neg hlt]
      have hsub : n - M * P = n % P := by
        have hge : M * P ≤ n := by omega
        have hlt2 : n < M * P + P := by
          have : (M + 1) * P = M * P + P := by ring
          omega
        have hmod : n % P = (n - M * P) % P := by
          have : n = M * P + (n - M * P) := by omega
          conv_lhs => rw [this]
          exact Nat.mul_add_mod_self_right M P (n - M * P)
        rw [hmod, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]

/- Eratosthenes sieve soundness -/

private lemma testBit_multMask {p : ℕ} (hp : 3 ≤ p) (hodd : p % 2 = 1)
    {k : ℕ} (hk : k < NBITS) :
    (multMask ALLONES p).testBit k = true ↔ p ∣ (2 * k + 1) ∧ p < 2 * k + 1 := by
  unfold multMask
  dsimp only
  set s := (3 * p - 1) / 2
  set M := (NBITS - s + p - 1) / p
  have hs2 : 2 * s + 1 = 3 * p := by omega
  have hp0 : 0 < p := by omega
  have hMp : NBITS - s ≤ M * p := by
    have hdiv : p * M + (NBITS - s + p - 1) % p = NBITS - s + p - 1 :=
      Nat.div_add_mod (NBITS - s + p - 1) p
    have hmod := Nat.mod_lt (NBITS - s + p - 1) hp0
    rw [mul_comm] at hdiv
    omega
  rw [Nat.testBit_and, testBit_allOnes, decide_eq_true hk, Bool.and_true,
    Nat.testBit_shiftLeft, testBit_geoMask hp0]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hsk, hlt, hmod⟩
    have hsub : 2 * (k - s) = (2 * k + 1) - 3 * p := by omega
    have hdvd1 : p ∣ k - s := Nat.dvd_of_mod_eq_zero hmod
    have hdvd2 : p ∣ 2 * (k - s) := dvd_mul_of_dvd_right hdvd1 2
    have hle : 3 * p ≤ 2 * k + 1 := by omega
    have hdvd3 : p ∣ 2 * k + 1 := by
      have : 2 * k + 1 = 2 * (k - s) + 3 * p := by omega
      rw [this]
      exact dvd_add hdvd2 (dvd_mul_left p 3)
    exact ⟨hdvd3, by omega⟩
  · rintro ⟨hdvd, hltp⟩
    obtain ⟨q, hq⟩ := hdvd
    have hq3 : 3 ≤ q := by
      have hqodd : q % 2 = 1 := by
        by_contra h
        have hq2 : q % 2 = 0 := by omega
        have : (p * q) % 2 = 0 := by rw [Nat.mul_mod, hq2, mul_zero, Nat.zero_mod]
        omega
      have hq1 : 1 < q := by nlinarith
      omega
    have hsk : s ≤ k := by nlinarith
    have hltM : k - s < M * p := by omega
    have hmod : (k - s) % p = 0 := by
      have h2k : 2 * (k - s) = p * (q - 3) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, ← hq, mul_comm p 3, ← hs2]
        omega
      have h2dvd : p ∣ 2 * (k - s) := ⟨q - 3, h2k⟩
      have hcop : Nat.Coprime p 2 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left h2dvd)
    exact ⟨hsk, hltM, hmod⟩

private def smallPrimes31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma oddPrimes1021_complete_aux :
    ∀ n : Fin 1022,
      (3 ≤ n.val ∧ (n.val ∈ smallPrimes31 ∨ ∀ q ∈ smallPrimes31, n.val % q ≠ 0)) →
      n.val ∈ oddPrimes1021 := by
  decide +kernel

private lemma mem_oddPrimes1021_of_prime {p : ℕ} (hp : p.Prime) (_hne2 : p ≠ 2) (hle : p ≤ 1021) :
    p ∈ oddPrimes1021 := by
  apply oddPrimes1021_complete_aux ⟨p, by omega⟩
  dsimp only
  refine ⟨by have := hp.two_le; omega, ?_⟩
  by_cases hmem : p ∈ smallPrimes31
  · exact Or.inl hmem
  · right
    intro q hq hmod
    have hq_ge2 : 2 ≤ q := by
      have : ∀ x ∈ smallPrimes31, 2 ≤ x := by decide
      exact this q hq
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | heq
    · omega
    · subst heq; exact hmem hq

private lemma testBit_foldl_sieve (L : List ℕ) (init k : ℕ) (hk : k < NBITS) :
    (L.foldl (fun acc p => forceNat (acc &&& (ALLONES ^^^ multMask ALLONES p)) id) init).testBit k = true ↔
      init.testBit k = true ∧ ∀ p ∈ L, (multMask ALLONES p).testBit k = false := by
  induction L generalizing init with
  | nil => simp
  | cons p tl ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih, forceNat_eq, id_eq, Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, decide_eq_true hk]
    simp only [Bool.and_eq_true, Bool.true_xor, Bool.not_eq_true']
    tauto

private lemma two_pow_sub_two_eq (m : ℕ) (hm : 1 ≤ m) :
    ((1 <<< m) - 1) - 1 = ((1 <<< (m - 1)) - 1) * 2 := by
  rw [one_shiftLeft_eq, one_shiftLeft_eq]
  have h1 : 2 ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have h2 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  omega

private lemma testBit_buildSieve_prime {k : ℕ} (hk : k < NBITS)
    (htb : (buildSieve ALLONES).testBit k = true) : (2 * k + 1).Prime := by
  unfold buildSieve at htb
  rw [testBit_foldl_sieve _ _ _ hk] at htb
  obtain ⟨hinit, hno⟩ := htb
  have hk1 : 1 ≤ k := by
    have heq : ALLONES - 1 = (1 <<< (NBITS - 1) - 1) * 2 :=
      two_pow_sub_two_eq NBITS (by decide)
    cases k with
    | zero =>
      rw [heq] at hinit
      simp [Nat.testBit] at hinit
    | succ j => omega
  by_contra hnp
  have hne1 : 2 * k + 1 ≠ 1 := by omega
  set p := (2 * k + 1).minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hdvd : p ∣ 2 * k + 1 := Nat.minFac_dvd (2 * k + 1)
  have hne2 : p ≠ 2 := by
    intro h2; rw [h2] at hdvd; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd; rcases this with h | h <;> omega
  have hsq : p * p ≤ 2 * k + 1 := by
    rw [← sq]
    exact Nat.minFac_sq_le_self (by omega) hnp
  have hplt1031 : p < 1031 := by
    unfold NBITS at hk
    nlinarith
  have hple1021 : p ≤ 1021 := by
    by_contra hgt
    have : p = 1023 ∨ p = 1025 ∨ p = 1027 ∨ p = 1029 := by omega
    rcases this with hp_eq | hp_eq | hp_eq | hp_eq
    · rw [hp_eq] at hp
      have h3 : 3 ∣ 1023 := by decide
      rcases hp.eq_one_or_self_of_dvd 3 h3 with h1 | h1 <;> omega
    · rw [hp_eq] at hp
      have h5 : 5 ∣ 1025 := by decide
      rcases hp.eq_one_or_self_of_dvd 5 h5 with h1 | h1 <;> omega
    · rw [hp_eq] at hp
      have h13 : 13 ∣ 1027 := by decide
      rcases hp.eq_one_or_self_of_dvd 13 h13 with h1 | h1 <;> omega
    · rw [hp_eq] at hp
      have h3 : 3 ∣ 1029 := by decide
      rcases hp.eq_one_or_self_of_dvd 3 h3 with h1 | h1 <;> omega
  have hplt : p < 2 * k + 1 := by nlinarith
  have hmem : p ∈ oddPrimes1021 := mem_oddPrimes1021_of_prime hp hne2 hple1021
  have hfalse := hno p hmem
  have htrue := (testBit_multMask hp3 hodd hk).mpr ⟨hdvd, hplt⟩
  rw [hfalse] at htrue
  cases htrue

/- Jacobi symbol helpers -/

private lemma jacobiSym_at_neg_one_odd {b : ℕ} (hb : b % 2 = 1) :
    jacobiSym (-1) b = if b % 4 = 1 then 1 else -1 := by
  have hodd : Odd b := Nat.odd_iff.mpr hb
  rw [jacobiSym.at_neg_one hodd]
  have h4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
  rcases h4 with h | h
  · rw [if_pos h]
    have hz : (b : ZMod 4) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' b 1 4).mpr (by rw [h])
      simpa using this
    rw [hz]; decide
  · rw [if_neg (by omega)]
    have hz : (b : ZMod 4) = 3 := by
      have := (ZMod.natCast_eq_natCast_iff' b 3 4).mpr (by rw [h])
      simpa using this
    rw [hz]; decide

private lemma jacobiSym_at_two_odd {b : ℕ} (hb : b % 2 = 1) :
    jacobiSym 2 b = if b % 8 = 1 ∨ b % 8 = 7 then 1 else -1 := by
  have hodd : Odd b := Nat.odd_iff.mpr hb
  rw [jacobiSym.at_two hodd]
  have h8 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  rcases h8 with h | h | h | h
  · rw [if_pos (Or.inl h)]
    have hz : (b : ZMod 8) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' b 1 8).mpr (by rw [h])
      simpa using this
    rw [hz]; decide
  · rw [if_neg (by omega)]
    have hz : (b : ZMod 8) = 3 := by
      have := (ZMod.natCast_eq_natCast_iff' b 3 8).mpr (by rw [h])
      simpa using this
    rw [hz]; decide
  · rw [if_neg (by omega)]
    have hz : (b : ZMod 8) = 5 := by
      have := (ZMod.natCast_eq_natCast_iff' b 5 8).mpr (by rw [h])
      simpa using this
    rw [hz]; decide
  · rw [if_pos (Or.inr h)]
    have hz : (b : ZMod 8) = 7 := by
      have := (ZMod.natCast_eq_natCast_iff' b 7 8).mpr (by rw [h])
      simpa using this
    rw [hz]; decide

private lemma jacobiSym_qr_odd {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    jacobiSym (a : ℤ) b = (if a % 4 = 3 ∧ b % 4 = 3 then -1 else 1) * jacobiSym (b : ℤ) a := by
  have hoa : Odd a := Nat.odd_iff.mpr ha
  have hob : Odd b := Nat.odd_iff.mpr hb
  have hqr := jacobiSym.quadratic_reciprocity hoa hob
  have hχ : (-1 : ℤ) ^ (a / 2 * (b / 2)) = if a % 4 = 3 ∧ b % 4 = 3 then -1 else 1 := by
    have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
    have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases ha4 with ha4 | ha4 <;> rcases hb4 with hb4 | hb4
    · rw [if_neg (by omega)]
      have : Even (a / 2 * (b / 2)) := Even.mul_right ⟨a / 4, by omega⟩ _
      exact this.neg_one_pow
    · rw [if_neg (by omega)]
      have : Even (a / 2 * (b / 2)) := Even.mul_right ⟨a / 4, by omega⟩ _
      exact this.neg_one_pow
    · rw [if_neg (by omega)]
      have : Even (a / 2 * (b / 2)) := Even.mul_left ⟨b / 4, by omega⟩ _
      exact this.neg_one_pow
    · rw [if_pos ⟨ha4, hb4⟩]
      have : Odd (a / 2 * (b / 2)) := Odd.mul ⟨a / 4, by omega⟩ ⟨b / 4, by omega⟩
      exact this.neg_one_pow
  rw [hqr, hχ]

private lemma myJacobiNatAux_eq (fuel a b : ℕ) (hb : b % 2 = 1)
    (hne : myJacobiNatAux fuel a b ≠ 0) :
    myJacobiNatAux fuel a b = jacobiSym (a : ℤ) b := by
  induction fuel generalizing a b with
  | zero => simp [myJacobiNatAux] at hne
  | succ fuel' ih =>
    unfold myJacobiNatAux at hne ⊢
    by_cases h1 : b ≤ 1
    · rw [if_pos h1]
      have hb1 : b = 1 := by omega
      subst hb1
      simp [jacobiSym.one_right]
    · rw [if_neg h1] at hne ⊢
      dsimp only at hne ⊢
      by_cases h0 : a % b = 0
      · rw [if_pos h0] at hne; exact absurd rfl hne
      · rw [if_neg h0] at hne ⊢
        by_cases he : (a % b) % 2 = 0
        · rw [if_pos he] at hne ⊢
          have hne' : myJacobiNatAux fuel' (a % b / 2) b ≠ 0 := by
            intro hz; rw [hz, mul_zero] at hne; exact hne rfl
          have ha_mod : jacobiSym (a : ℤ) b = jacobiSym ((a % b : ℕ) : ℤ) b := by
            rw [jacobiSym.mod_left (a : ℤ) b]
            norm_cast
          have heq : a % b = 2 * (a % b / 2) := by omega
          rw [ha_mod]
          conv_rhs => rw [heq, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
            jacobiSym_at_two_odd hb]
          congr 1
          exact ih (a % b / 2) b hb hne'
        · rw [if_neg he] at hne ⊢
          have hne' : myJacobiNatAux fuel' (b % (a % b)) (a % b) ≠ 0 := by
            intro hz; rw [hz, mul_zero] at hne; exact hne rfl
          have ha_mod : jacobiSym (a : ℤ) b = jacobiSym ((a % b : ℕ) : ℤ) b := by
            rw [jacobiSym.mod_left (a : ℤ) b]
            norm_cast
          have ha_odd : (a % b) % 2 = 1 := by omega
          rw [ha_mod, jacobiSym_qr_odd ha_odd hb]
          congr 1
          rw [ih (b % (a % b)) (a % b) ha_odd hne']
          rw [jacobiSym.mod_left (b : ℤ) (a % b)]
          norm_cast

private lemma myJacobiNat_eq (a b : ℕ) (hb : b % 2 = 1) (hne : myJacobiNat a b ≠ 0) :
    myJacobiNat a b = jacobiSym (a : ℤ) b :=
  myJacobiNatAux_eq 80 a b hb hne

private lemma jacobiSym_sq_one_of_prime {p s : ℕ} (hp : p.Prime) (hs0 : 0 < s) (hsp : s < p) :
    jacobiSym ((s : ℤ) ^ 2) p = 1 := by
  have hcop : Nat.Coprime s p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs0 hsp)).symm
  exact jacobiSym.sq_one' (by simpa [Int.gcd] using hcop)

/- Prime-QR and bitwise-product soundness -/

private def PNValid (q : ℕ) (pn : ℕ × ℕ) : Prop :=
  0 < q ∧ q % 2 = 1 ∧
  (∀ idx < NBITS, pn.1.testBit idx = true →
    (2 * idx + 1).Prime ∧ jacobiSym (q : ℤ) (2 * idx + 1) = 1) ∧
  (∀ idx < NBITS, pn.2.testBit idx = true →
    (2 * idx + 1).Prime ∧ jacobiSym (q : ℤ) (2 * idx + 1) = -1)

private lemma mulPN_valid {a b : ℕ} {pna pnb : ℕ × ℕ}
    (ha : PNValid a pna) (hb : PNValid b pnb) :
    PNValid (a * b) (mulPN pna pnb) := by
  unfold mulPN
  simp only [forceNat_eq]
  refine ⟨Nat.mul_pos ha.1 hb.1, by rw [Nat.mul_mod, ha.2.1, hb.2.1], ?_, ?_⟩
  · intro idx hidx htb
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Bool.or_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at htb
    rcases htb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha' := ha.2.2.1 idx hidx h1
      have hb' := hb.2.2.1 idx hidx h2
      refine ⟨ha'.1, ?_⟩
      rw [Nat.cast_mul, jacobiSym.mul_left, ha'.2, hb'.2]; decide
    · have ha' := ha.2.2.2 idx hidx h1
      have hb' := hb.2.2.2 idx hidx h2
      refine ⟨ha'.1, ?_⟩
      rw [Nat.cast_mul, jacobiSym.mul_left, ha'.2, hb'.2]; decide
  · intro idx hidx htb
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Bool.or_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at htb
    rcases htb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha' := ha.2.2.1 idx hidx h1
      have hb' := hb.2.2.2 idx hidx h2
      refine ⟨ha'.1, ?_⟩
      rw [Nat.cast_mul, jacobiSym.mul_left, ha'.2, hb'.2]; decide
    · have ha' := ha.2.2.2 idx hidx h1
      have hb' := hb.2.2.1 idx hidx h2
      refine ⟨ha'.1, ?_⟩
      rw [Nat.cast_mul, jacobiSym.mul_left, ha'.2, hb'.2]; decide

private lemma qrMasksAux_spec {p g : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    (hg : jacobiSym (g : ℤ) p = -1) :
    ∀ fuel x acc, 1 ≤ x → x + fuel ≤ p →
      (acc.1 < 2 ^ p ∧ acc.2 < 2 ^ p ∧
       (∀ i < p, acc.1.testBit i = true → jacobiSym ((2 * i + 1 : ℕ) : ℤ) p = 1) ∧
       (∀ i < p, acc.2.testBit i = true → jacobiSym ((2 * i + 1 : ℕ) : ℤ) p = -1)) →
      let res := qrMasksAux p g x acc fuel
      res.1 < 2 ^ p ∧ res.2 < 2 ^ p ∧
      (∀ i < p, res.1.testBit i = true → jacobiSym ((2 * i + 1 : ℕ) : ℤ) p = 1) ∧
      (∀ i < p, res.2.testBit i = true → jacobiSym ((2 * i + 1 : ℕ) : ℤ) p = -1) := by
  intro fuel
  induction fuel with
  | zero => intro x acc _ _ h; exact h
  | succ fuel' ih =>
    intro x acc hx1 hxle hacc
    unfold qrMasksAux
    simp only [forceNat_eq]
    apply ih (x + 1) _ (by omega) (by omega)
    rcases hacc with ⟨hlt1, hlt2, hok1, hok2⟩
    have hp0 : 0 < p := by omega
    have hxp : x < p := by omega
    set r1 := (x * x) % p
    set i1 := if r1 % 2 = 1 then (r1 - 1) / 2 else (r1 + p - 1) / 2
    set r2 := (g * r1) % p
    set i2 := if r2 % 2 = 1 then (r2 - 1) / 2 else (r2 + p - 1) / 2
    have hr1_lt : r1 < p := Nat.mod_lt _ hp0
    have hr2_lt : r2 < p := Nat.mod_lt _ hp0
    have hi1_lt : i1 < p := by
      dsimp only [i1]; split_ifs <;> omega
    have hi2_lt : i2 < p := by
      dsimp only [i2]; split_ifs <;> omega
    have h2i1 : (2 * i1 + 1) % p = r1 := by
      dsimp only [i1]
      split_ifs with h
      · have : 2 * ((r1 - 1) / 2) + 1 = r1 := by omega
        rw [this, Nat.mod_eq_of_lt hr1_lt]
      · have : 2 * ((r1 + p - 1) / 2) + 1 = r1 + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr1_lt]
    have h2i2 : (2 * i2 + 1) % p = r2 := by
      dsimp only [i2]
      split_ifs with h
      · have : 2 * ((r2 - 1) / 2) + 1 = r2 := by omega
        rw [this, Nat.mod_eq_of_lt hr2_lt]
      · have : 2 * ((r2 + p - 1) / 2) + 1 = r2 + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr2_lt]
    have hor_lt : ∀ u idx, u < 2 ^ p → idx < p → (u ||| (1 <<< idx)) < 2 ^ p := by
      intro u idx hu hidx
      have hbit : (1 <<< idx) < 2 ^ p := by
        rw [one_shiftLeft_eq]
        exact Nat.pow_lt_pow_right (by decide) hidx
      apply Nat.lt_pow_two_of_testBit
      intro k hk
      rw [Nat.testBit_or, testBit_of_lt_two_pow hu hk, testBit_of_lt_two_pow hbit hk]
      rfl
    have hsq1 : jacobiSym ((x : ℤ) ^ 2) p = 1 := jacobiSym_sq_one_of_prime hp (by omega) hxp
    refine ⟨hor_lt _ _ hlt1 hi1_lt, hor_lt _ _ hlt2 hi2_lt, ?_, ?_⟩
    · intro i hi htb
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with htb | htb
      · exact hok1 i hi htb
      · obtain rfl := testBit_one_shiftLeft_eq htb
        have hmod : ((2 * i1 + 1 : ℕ) : ℤ) % (p : ℤ) = ((x : ℤ) ^ 2) % (p : ℤ) := by
          have : (2 * i1 + 1) % p = (x * x) % p := h2i1
          have hcast : (((2 * i1 + 1) % p : ℕ) : ℤ) = (((x * x) % p : ℕ) : ℤ) := by exact_mod_cast this
          simpa [sq] using hcast
        rw [jacobiSym.mod_left' hmod, hsq1]
    · intro i hi htb
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with htb | htb
      · exact hok2 i hi htb
      · obtain rfl := testBit_one_shiftLeft_eq htb
        have hmod : ((2 * i2 + 1 : ℕ) : ℤ) % (p : ℤ) = ((g : ℤ) * (x : ℤ) ^ 2) % (p : ℤ) := by
          have : (2 * i2 + 1) % p = (g * (x * x)) % p := by
            rw [h2i2]; exact Nat.mul_mod_mod g (x * x) p
          have hcast : (((2 * i2 + 1) % p : ℕ) : ℤ) = (((g * (x * x)) % p : ℕ) : ℤ) := by
            exact_mod_cast this
          simpa [sq] using hcast
        rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, hg, hsq1]; decide

private lemma testBit_smMod8 {k : ℕ} (hk : k < 4) {idx : ℕ} (hidx : idx < NBITS)
    (htb : (buildSieve ALLONES &&& (((1 <<< k) * geoMask 4 ((NBITS + 3) / 4)) &&& ALLONES)).testBit idx = true) :
    (2 * idx + 1).Prime ∧ (2 * idx + 1) % 8 = 2 * k + 1 := by
  rw [Nat.testBit_and, Nat.testBit_and, testBit_allOnes, decide_eq_true hidx, Bool.and_true,
    Bool.and_eq_true] at htb
  have hprime := testBit_buildSieve_prime hidx htb.1
  have hreps : NBITS ≤ ((NBITS + 3) / 4) * 4 := by unfold NBITS; omega
  have hbit_lt : (1 <<< k) < 2 ^ 4 := by
    rw [one_shiftLeft_eq]
    exact Nat.pow_lt_pow_right (by decide) hk
  rw [testBit_mul_geoMask (by decide : 0 < 4) hbit_lt (lt_of_lt_of_le hidx hreps)] at htb
  have hmod : idx % 4 = k := testBit_one_shiftLeft_eq htb.2
  exact ⟨hprime, by omega⟩

private lemma primePN_valid {p g : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    (hg : jacobiSym (g : ℤ) p = -1) :
    let sm := buildSieve ALLONES
    let g4 := geoMask 4 ((NBITS + 3) / 4)
    let sm1 := sm &&& ((1 * g4) &&& ALLONES)
    let sm3 := sm &&& ((2 * g4) &&& ALLONES)
    let sm5 := sm &&& ((4 * g4) &&& ALLONES)
    let sm7 := sm &&& ((8 * g4) &&& ALLONES)
    PNValid p (primePN ALLONES sm (sm1 ||| sm5) (sm3 ||| sm7) p g) := by
  dsimp only
  set sm := buildSieve ALLONES
  set g4 := geoMask 4 ((NBITS + 3) / 4)
  set sm1 := sm &&& ((1 * g4) &&& ALLONES)
  set sm3 := sm &&& ((2 * g4) &&& ALLONES)
  set sm5 := sm &&& ((4 * g4) &&& ALLONES)
  set sm7 := sm &&& ((8 * g4) &&& ALLONES)
  have hsm15 : ∀ idx < NBITS, (sm1 ||| sm5).testBit idx = true →
      (2 * idx + 1).Prime ∧ (2 * idx + 1) % 4 = 1 := by
    intro idx hidx htb
    rw [Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with htb | htb
    · have h := testBit_smMod8 (k := 0) (by decide) hidx htb; exact ⟨h.1, by omega⟩
    · have h := testBit_smMod8 (k := 2) (by decide) hidx htb; exact ⟨h.1, by omega⟩
  have hsm37 : ∀ idx < NBITS, (sm3 ||| sm7).testBit idx = true →
      (2 * idx + 1).Prime ∧ (2 * idx + 1) % 4 = 3 := by
    intro idx hidx htb
    rw [Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with htb | htb
    · have h := testBit_smMod8 (k := 1) (by decide) hidx htb; exact ⟨h.1, by omega⟩
    · have h := testBit_smMod8 (k := 3) (by decide) hidx htb; exact ⟨h.1, by omega⟩
  have hqr := qrMasksAux_spec hp hp3 hodd hg ((p - 1) / 2) 1 (0, 0) (by omega) (by omega)
    ⟨Nat.two_pow_pos p, Nat.two_pow_pos p, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  set qr := qrMasksAux p g 1 (0, 0) ((p - 1) / 2)
  have hp0 : 0 < p := by omega
  have hreps : NBITS ≤ ((NBITS + p - 1) / p) * p := by
    have hdiv := Nat.div_add_mod (NBITS + p - 1) p
    have hmod := Nat.mod_lt (NBITS + p - 1) hp0
    have : p * ((NBITS + p - 1) / p) = ((NBITS + p - 1) / p) * p := mul_comm _ _
    omega
  have hrepR : ∀ idx < NBITS, ((qr.1 * geoMask p ((NBITS + p - 1) / p)) &&& ALLONES).testBit idx = true →
      jacobiSym ((2 * idx + 1 : ℕ) : ℤ) p = 1 := by
    intro idx hidx htb
    rw [Nat.testBit_and, testBit_allOnes, decide_eq_true hidx, Bool.and_true,
      testBit_mul_geoMask hp0 hqr.1 (lt_of_lt_of_le hidx hreps)] at htb
    have hres := hqr.2.2.1 (idx % p) (Nat.mod_lt idx hp0) htb
    have hmod : ((2 * idx + 1 : ℕ) : ℤ) % (p : ℤ) = ((2 * (idx % p) + 1 : ℕ) : ℤ) % (p : ℤ) := by
      have hdm := Nat.div_add_mod idx p
      have heq : 2 * idx + 1 = p * (2 * (idx / p)) + (2 * (idx % p) + 1) := by linarith
      have : (2 * idx + 1) % p = (2 * (idx % p) + 1) % p := by
        rw [heq, Nat.mul_add_mod_self_left]
      exact_mod_cast this
    rw [jacobiSym.mod_left' hmod, hres]
  have hrepNR : ∀ idx < NBITS, ((qr.2 * geoMask p ((NBITS + p - 1) / p)) &&& ALLONES).testBit idx = true →
      jacobiSym ((2 * idx + 1 : ℕ) : ℤ) p = -1 := by
    intro idx hidx htb
    rw [Nat.testBit_and, testBit_allOnes, decide_eq_true hidx, Bool.and_true,
      testBit_mul_geoMask hp0 hqr.2.1 (lt_of_lt_of_le hidx hreps)] at htb
    have hres := hqr.2.2.2 (idx % p) (Nat.mod_lt idx hp0) htb
    have hmod : ((2 * idx + 1 : ℕ) : ℤ) % (p : ℤ) = ((2 * (idx % p) + 1 : ℕ) : ℤ) % (p : ℤ) := by
      have hdm := Nat.div_add_mod idx p
      have heq : 2 * idx + 1 = p * (2 * (idx / p)) + (2 * (idx % p) + 1) := by linarith
      have : (2 * idx + 1) % p = (2 * (idx % p) + 1) % p := by
        rw [heq, Nat.mul_add_mod_self_left]
      exact_mod_cast this
    rw [jacobiSym.mod_left' hmod, hres]
  unfold primePN
  dsimp only
  simp only [forceNat_eq]
  split_ifs with hp4
  · refine ⟨hp0, hodd, ?_, ?_⟩
    · intro idx hidx htb
      rw [Nat.testBit_and, Bool.and_eq_true] at htb
      refine ⟨testBit_buildSieve_prime hidx htb.1, ?_⟩
      rw [jacobiSym_qr_odd hodd (by omega), if_neg (by omega), one_mul]
      exact hrepR idx hidx htb.2
    · intro idx hidx htb
      rw [Nat.testBit_and, Bool.and_eq_true] at htb
      refine ⟨testBit_buildSieve_prime hidx htb.1, ?_⟩
      rw [jacobiSym_qr_odd hodd (by omega), if_neg (by omega), one_mul]
      exact hrepNR idx hidx htb.2
  · have hp43 : p % 4 = 3 := by omega
    refine ⟨hp0, hodd, ?_, ?_⟩
    · intro idx hidx htb
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with htb | htb
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        have hs := hsm15 idx hidx htb.1
        refine ⟨hs.1, ?_⟩
        rw [jacobiSym_qr_odd hodd (by omega), if_neg (by omega), one_mul]
        exact hrepR idx hidx htb.2
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        have hs := hsm37 idx hidx htb.1
        refine ⟨hs.1, ?_⟩
        rw [jacobiSym_qr_odd hodd (by omega), if_pos ⟨hp43, hs.2⟩, hrepNR idx hidx htb.2]; decide
    · intro idx hidx htb
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with htb | htb
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        have hs := hsm15 idx hidx htb.1
        refine ⟨hs.1, ?_⟩
        rw [jacobiSym_qr_odd hodd (by omega), if_neg (by omega), one_mul]
        exact hrepNR idx hidx htb.2
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        have hs := hsm37 idx hidx htb.1
        refine ⟨hs.1, ?_⟩
        rw [jacobiSym_qr_odd hodd (by omega), if_pos ⟨hp43, hs.2⟩, hrepR idx hidx htb.2]; decide

/- Soundness of bitmask coverage -/

private def GoodWitness (n p : ℕ) (a b : ℤ) : Prop :=
  p.Prime ∧ n < p ∧ p < 2 * n ∧ jacobiSym (-(n : ℤ)) p = a ∧ jacobiSym (2 * (n : ℤ)) p = b

private def Covered (a b : ℤ) (cov : ℕ × ℕ) : Prop :=
  (∀ j < HALF, cov.1.testBit j = true →
    (b = -1 ∧ IsSquare (2 * (2 * j))) ∨ ∃ p, GoodWitness (2 * j) p a b) ∧
  (∀ j < HALF, cov.2.testBit j = true → ∃ p, GoodWitness (2 * j + 1) p a b)

private lemma testBit_sqEvenStep (n s acc : ℕ)
    (hacc : ∀ k, acc.testBit k = true → IsSquare (2 * (2 * k))) :
    ∀ k, (sqEvenStep s acc n).testBit k = true → IsSquare (2 * (2 * k)) := by
  induction n generalizing s acc with
  | zero => exact hacc
  | succ n' ih =>
    unfold sqEvenStep
    rw [forceNat_eq]
    apply ih (s + 1)
    intro k hk
    rw [Nat.testBit_or, Bool.or_eq_true] at hk
    rcases hk with hk | hk
    · exact hacc k hk
    · obtain rfl := testBit_one_shiftLeft_eq hk
      exact ⟨2 * s, by ring⟩

private lemma testBit_sqEvenOuter (c s acc : ℕ)
    (hacc : ∀ k, acc.testBit k = true → IsSquare (2 * (2 * k))) :
    ∀ k, (sqEvenOuter s acc c).testBit k = true → IsSquare (2 * (2 * k)) := by
  induction c generalizing s acc with
  | zero => exact hacc
  | succ c' ih =>
    unfold sqEvenOuter
    rw [forceNat_eq]
    exact ih (s + 24) _ (testBit_sqEvenStep 24 s acc hacc)

private lemma testBit_sqEvenMask (j : ℕ) (h : sqEvenMask.testBit j = true) :
    IsSquare (2 * (2 * j)) :=
  testBit_sqEvenOuter 30 5 0 (fun _ hk => by simp at hk) j h

private lemma covered_init_pos (a : ℤ) : Covered a 1 (0, 0) := by
  constructor <;> intro j _ h <;> simp at h

private lemma covered_init_neg (a : ℤ) : Covered a (-1) (sqEvenMask, 0) := by
  refine ⟨fun j _ h => Or.inl ⟨rfl, testBit_sqEvenMask j h⟩, fun j _ h => by simp at h⟩

private lemma goodWitness_of_shift {n k m s p : ℕ} {a b : ℤ}
    (hp : p.Prime) (hk_eq : k = m * s * s) (hs0 : 0 < s) (hkn : k < n) (hp_eq : p = n + k)
    (hm_pos : 0 < m)
    (hja : jacobiSym (m : ℤ) p = a) (hjb : jacobiSym (-(2 * (m : ℤ))) p = b) :
    GoodWitness n p a b := by
  have hnp : n < p := by
    have : 0 < k := by rw [hk_eq]; positivity
    omega
  have hp2n : p < 2 * n := by omega
  have hsp : s < p := by
    have h1 : s ≤ m * s := Nat.le_mul_of_pos_left s hm_pos
    have h2 : m * s ≤ m * s * s := Nat.le_mul_of_pos_right (m * s) hs0
    omega
  have hsq1 : jacobiSym ((s : ℤ) ^ 2) p = 1 := jacobiSym_sq_one_of_prime hp hs0 hsp
  have hmod1 : (-(n : ℤ)) % (p : ℤ) = (k : ℤ) % (p : ℤ) := by
    have : (k : ℤ) = (-(n : ℤ)) + 1 * (p : ℤ) := by omega
    rw [this, Int.add_mul_emod_self_right]
  have hmod2 : (2 * (n : ℤ)) % (p : ℤ) = (-(2 * (k : ℤ))) % (p : ℤ) := by
    have : (2 * (n : ℤ)) = (-(2 * (k : ℤ))) + 2 * (p : ℤ) := by omega
    rw [this, Int.add_mul_emod_self_right]
  refine ⟨hp, hnp, hp2n, ?_, ?_⟩
  · rw [jacobiSym.mod_left' hmod1]
    have hkz : (k : ℤ) = (m : ℤ) * (s : ℤ) ^ 2 := by rw [hk_eq]; push_cast; ring
    rw [hkz, jacobiSym.mul_left, hsq1, mul_one, hja]
  · rw [jacobiSym.mod_left' hmod2]
    have hkz : -(2 * (k : ℤ)) = (-(2 * (m : ℤ))) * (s : ℤ) ^ 2 := by rw [hk_eq]; push_cast; ring
    rw [hkz, jacobiSym.mul_left, hsq1, mul_one, hjb]

private lemma applyShiftsAux_sound {pm m : ℕ} {a b : ℤ}
    (hm_pos : 0 < m)
    (hpm : ∀ idx < NBITS, pm.testBit idx = true →
      (2 * idx + 1).Prime ∧ jacobiSym (m : ℤ) (2 * idx + 1) = a ∧
        jacobiSym (-(2 * (m : ℤ))) (2 * idx + 1) = b)
    (fuel s : ℕ) (hs : 0 < s) (cov : ℕ × ℕ) (hcov : Covered a b cov) :
    Covered a b (applyShiftsAux HALF_MASK pm m s cov fuel) := by
  induction fuel generalizing s cov with
  | zero => exact hcov
  | succ fuel' ih =>
    unfold applyShiftsAux
    set k := m * s * s with hk_def
    by_cases hk : k ≤ 1000
    · rw [if_pos hk]
      simp only [forceNat_eq]
      by_cases hodd : k % 2 = 1
      · rw [if_pos hodd]
        apply ih (s + 1) (by omega)
        refine ⟨fun j hj htb => ?_, hcov.2⟩
        rw [Nat.testBit_or, Bool.or_eq_true] at htb
        rcases htb with htb | htb
        · exact hcov.1 j hj htb
        · right
          rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, testBit_halfMask,
            Nat.testBit_xor, testBit_halfMask, testBit_two_pow_sub_one_aux] at htb
          simp only [Bool.and_eq_true, decide_eq_true hj, Bool.and_true, Bool.true_xor,
            Bool.not_eq_true', decide_eq_false_iff_not] at htb
          have hjt_lt : j + k / 2 < NBITS := by unfold HALF at hj; unfold NBITS; omega
          have hpm_hit := hpm (j + k / 2) hjt_lt (by simpa [add_comm] using htb.1)
          refine ⟨2 * (j + k / 2) + 1, goodWitness_of_shift (k := k) hpm_hit.1 hk_def hs
            (by omega) (by omega) hm_pos hpm_hit.2.1 hpm_hit.2.2⟩
      · rw [if_neg hodd]
        apply ih (s + 1) (by omega)
        refine ⟨hcov.1, fun j hj htb => ?_⟩
        rw [Nat.testBit_or, Bool.or_eq_true] at htb
        rcases htb with htb | htb
        · exact hcov.2 j hj htb
        · rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, testBit_halfMask,
            Nat.testBit_xor, testBit_halfMask, testBit_two_pow_sub_one_aux] at htb
          simp only [Bool.and_eq_true, decide_eq_true hj, Bool.and_true, Bool.true_xor,
            Bool.not_eq_true', decide_eq_false_iff_not] at htb
          have hjt_lt : j + k / 2 < NBITS := by unfold HALF at hj; unfold NBITS; omega
          have hpm_hit := hpm (j + k / 2) hjt_lt (by simpa [add_comm] using htb.1)
          refine ⟨2 * (j + k / 2) + 1, goodWitness_of_shift (k := k) hpm_hit.1 hk_def hs
            (by omega) (by omega) hm_pos hpm_hit.2.1 hpm_hit.2.2⟩
    · rw [if_neg hk]
      exact hcov

private lemma applyShifts_sound {pm m : ℕ} {a b : ℤ} {cov : ℕ × ℕ}
    (hm_pos : 0 < m)
    (hpm : ∀ idx < NBITS, pm.testBit idx = true →
      (2 * idx + 1).Prime ∧ jacobiSym (m : ℤ) (2 * idx + 1) = a ∧
        jacobiSym (-(2 * (m : ℤ))) (2 * idx + 1) = b)
    (hcov : Covered a b cov) :
    Covered a b (applyShifts HALF_MASK pm m cov) := by
  unfold applyShifts
  rw [forceNat_eq]
  split_ifs
  · exact hcov
  · exact applyShiftsAux_sound hm_pos hpm 32 1 (by decide) cov hcov

private lemma applyQPN_sound {q : ℕ} {pn : ℕ × ℕ}
    {st : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)}
    (hpn : PNValid q pn)
    (hst : Covered 1 1 st.1 ∧ Covered 1 (-1) st.2.1 ∧
           Covered (-1) 1 st.2.2.1 ∧ Covered (-1) (-1) st.2.2.2) :
    let sm := buildSieve ALLONES
    let g4 := geoMask 4 ((NBITS + 3) / 4)
    let sm1 := sm &&& ((1 * g4) &&& ALLONES)
    let sm3 := sm &&& ((2 * g4) &&& ALLONES)
    let sm5 := sm &&& ((4 * g4) &&& ALLONES)
    let sm7 := sm &&& ((8 * g4) &&& ALLONES)
    let res := applyQPN HALF_MASK sm1 sm3 sm5 sm7 (sm1 ||| sm3) (sm5 ||| sm7) q pn st
    Covered 1 1 res.1 ∧ Covered 1 (-1) res.2.1 ∧
    Covered (-1) 1 res.2.2.1 ∧ Covered (-1) (-1) res.2.2.2 := by
  dsimp only
  set sm := buildSieve ALLONES
  set g4 := geoMask 4 ((NBITS + 3) / 4)
  set sm1 := sm &&& ((1 * g4) &&& ALLONES)
  set sm3 := sm &&& ((2 * g4) &&& ALLONES)
  set sm5 := sm &&& ((4 * g4) &&& ALLONES)
  set sm7 := sm &&& ((8 * g4) &&& ALLONES)
  have hneg2 : ∀ (r : ℕ) (sq : ℤ), r % 2 = 1 → jacobiSym (q : ℤ) r = sq →
      jacobiSym (-(2 * (q : ℤ))) r =
        (if r % 4 = 1 then (1 : ℤ) else -1) * (if r % 8 = 1 ∨ r % 8 = 7 then 1 else -1) * sq := by
    intro r sq hr hq
    have heq : -(2 * (q : ℤ)) = (-1) * 2 * (q : ℤ) := by ring
    rw [heq, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym_at_neg_one_odd hr,
      jacobiSym_at_two_odd hr, hq]
  have h2q : ∀ (r : ℕ) (jq : ℤ), r % 2 = 1 → jacobiSym (q : ℤ) r = jq →
      jacobiSym ((2 * q : ℕ) : ℤ) r = (if r % 8 = 1 ∨ r % 8 = 7 then (1 : ℤ) else -1) * jq ∧
      jacobiSym (-(2 * ((2 * q : ℕ) : ℤ))) r = (if r % 4 = 1 then (1 : ℤ) else -1) * jq := by
    intro r jq hr hq
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym_at_two_odd hr, hq]
    · have heq : -(2 * ((2 * q : ℕ) : ℤ)) = (-1) * (2 ^ 2) * (q : ℤ) := by push_cast; ring
      have h4 : jacobiSym (2 ^ 2 : ℤ) r = 1 := by
        rw [sq, jacobiSym.mul_left, jacobiSym_at_two_odd hr]; split_ifs <;> decide
      rw [heq, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym_at_neg_one_odd hr, h4, mul_one, hq]
  have hsm13 : ∀ idx < NBITS, (sm1 ||| sm3).testBit idx = true →
      (2 * idx + 1) % 8 = 1 ∨ (2 * idx + 1) % 8 = 3 := by
    intro idx hidx htb
    rw [Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with htb | htb
    · exact Or.inl (testBit_smMod8 (k := 0) (by decide) hidx htb).2
    · exact Or.inr (testBit_smMod8 (k := 1) (by decide) hidx htb).2
  have hsm57 : ∀ idx < NBITS, (sm5 ||| sm7).testBit idx = true →
      (2 * idx + 1) % 8 = 5 ∨ (2 * idx + 1) % 8 = 7 := by
    intro idx hidx htb
    rw [Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with htb | htb
    · exact Or.inl (testBit_smMod8 (k := 2) (by decide) hidx htb).2
    · exact Or.inr (testBit_smMod8 (k := 3) (by decide) hidx htb).2
  have hcPP1 : Covered 1 1 (applyShifts HALF_MASK (pn.1 &&& (sm1 ||| sm3)) q st.1) := by
    apply applyShifts_sound hpn.1 _ hst.1
    intro idx hidx htb
    rw [Nat.testBit_and, Bool.and_eq_true] at htb
    have h1 := hpn.2.2.1 idx hidx htb.1
    have h2 := hsm13 idx hidx htb.2
    refine ⟨h1.1, h1.2, ?_⟩
    rw [hneg2 _ _ (by omega) h1.2]
    rcases h2 with h8 | h8
    · rw [if_pos (by omega), if_pos (Or.inl h8)]; decide
    · rw [if_neg (by omega), if_neg (by omega)]; decide
  have hcPM1 : Covered 1 (-1) (applyShifts HALF_MASK (pn.1 &&& (sm5 ||| sm7)) q st.2.1) := by
    apply applyShifts_sound hpn.1 _ hst.2.1
    intro idx hidx htb
    rw [Nat.testBit_and, Bool.and_eq_true] at htb
    have h1 := hpn.2.2.1 idx hidx htb.1
    have h2 := hsm57 idx hidx htb.2
    refine ⟨h1.1, h1.2, ?_⟩
    rw [hneg2 _ _ (by omega) h1.2]
    rcases h2 with h8 | h8
    · rw [if_pos (by omega), if_neg (by omega)]; decide
    · rw [if_neg (by omega), if_pos (Or.inr h8)]; decide
  have hcMP1 : Covered (-1) 1 (applyShifts HALF_MASK (pn.2 &&& (sm5 ||| sm7)) q st.2.2.1) := by
    apply applyShifts_sound hpn.1 _ hst.2.2.1
    intro idx hidx htb
    rw [Nat.testBit_and, Bool.and_eq_true] at htb
    have h1 := hpn.2.2.2 idx hidx htb.1
    have h2 := hsm57 idx hidx htb.2
    refine ⟨h1.1, h1.2, ?_⟩
    rw [hneg2 _ _ (by omega) h1.2]
    rcases h2 with h8 | h8
    · rw [if_pos (by omega), if_neg (by omega)]; decide
    · rw [if_neg (by omega), if_pos (Or.inr h8)]; decide
  have hcMM1 : Covered (-1) (-1) (applyShifts HALF_MASK (pn.2 &&& (sm1 ||| sm3)) q st.2.2.2) := by
    apply applyShifts_sound hpn.1 _ hst.2.2.2
    intro idx hidx htb
    rw [Nat.testBit_and, Bool.and_eq_true] at htb
    have h1 := hpn.2.2.2 idx hidx htb.1
    have h2 := hsm13 idx hidx htb.2
    refine ⟨h1.1, h1.2, ?_⟩
    rw [hneg2 _ _ (by omega) h1.2]
    rcases h2 with h8 | h8
    · rw [if_pos (by omega), if_pos (Or.inl h8)]; decide
    · rw [if_neg (by omega), if_neg (by omega)]; decide
  unfold applyQPN
  dsimp only
  split_ifs with h2q_le
  · have h2q_pos : 0 < 2 * q := by have := hpn.1; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply applyShifts_sound h2q_pos _ hcPP1
      intro idx hidx htb
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with htb | htb
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        have hp1 := hpn.2.2.1 idx hidx htb.1
        have h8 := (testBit_smMod8 (k := 0) (by decide) hidx htb.2).2
        have hres := h2q _ _ (by omega) hp1.2
        refine ⟨hp1.1, ?_, ?_⟩
        · rw [hres.1, if_pos (Or.inl h8)]; decide
        · rw [hres.2, if_pos (by omega)]; decide
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        have hp1 := hpn.2.2.2 idx hidx htb.1
        have h8 := (testBit_smMod8 (k := 1) (by decide) hidx htb.2).2
        have hres := h2q _ _ (by omega) hp1.2
        refine ⟨hp1.1, ?_, ?_⟩
        · rw [hres.1, if_neg (by omega)]; decide
        · rw [hres.2, if_neg (by omega)]; decide
    · apply applyShifts_sound h2q_pos _ hcPM1
      intro idx hidx htb
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with htb | htb
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        have hp1 := hpn.2.2.1 idx hidx htb.1
        have h8 := (testBit_smMod8 (k := 3) (by decide) hidx htb.2).2
        have hres := h2q _ _ (by omega) hp1.2
        refine ⟨hp1.1, ?_, ?_⟩
        · rw [hres.1, if_pos (Or.inr h8)]; decide
        · rw [hres.2, if_neg (by omega)]; decide
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        have hp1 := hpn.2.2.2 idx hidx htb.1
        have h8 := (testBit_smMod8 (k := 2) (by decide) hidx htb.2).2
        have hres := h2q _ _ (by omega) hp1.2
        refine ⟨hp1.1, ?_, ?_⟩
        · rw [hres.1, if_neg (by omega)]; decide
        · rw [hres.2, if_pos (by omega)]; decide
    · apply applyShifts_sound h2q_pos _ hcMP1
      intro idx hidx htb
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with htb | htb
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        have hp1 := hpn.2.2.1 idx hidx htb.1
        have h8 := (testBit_smMod8 (k := 2) (by decide) hidx htb.2).2
        have hres := h2q _ _ (by omega) hp1.2
        refine ⟨hp1.1, ?_, ?_⟩
        · rw [hres.1, if_neg (by omega)]; decide
        · rw [hres.2, if_pos (by omega)]; decide
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        have hp1 := hpn.2.2.2 idx hidx htb.1
        have h8 := (testBit_smMod8 (k := 3) (by decide) hidx htb.2).2
        have hres := h2q _ _ (by omega) hp1.2
        refine ⟨hp1.1, ?_, ?_⟩
        · rw [hres.1, if_pos (Or.inr h8)]; decide
        · rw [hres.2, if_neg (by omega)]; decide
    · apply applyShifts_sound h2q_pos _ hcMM1
      intro idx hidx htb
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with htb | htb
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        have hp1 := hpn.2.2.2 idx hidx htb.1
        have h8 := (testBit_smMod8 (k := 0) (by decide) hidx htb.2).2
        have hres := h2q _ _ (by omega) hp1.2
        refine ⟨hp1.1, ?_, ?_⟩
        · rw [hres.1, if_pos (Or.inl h8)]; decide
        · rw [hres.2, if_pos (by omega)]; decide
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        have hp1 := hpn.2.2.1 idx hidx htb.1
        have h8 := (testBit_smMod8 (k := 1) (by decide) hidx htb.2).2
        have hres := h2q _ _ (by omega) hp1.2
        refine ⟨hp1.1, ?_, ?_⟩
        · rw [hres.1, if_neg (by omega)]; decide
        · rw [hres.2, if_neg (by omega)]; decide
  · exact ⟨hcPP1, hcPM1, hcMP1, hcMM1⟩

private def smallPrimes23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private lemma pgList_props_aux :
    ∀ pg ∈ pgList,
      3 ≤ pg.1 ∧ pg.1 % 2 = 1 ∧ pg.1 < 500 ∧
      (∀ d ∈ smallPrimes23, pg.1 = d ∨ pg.1 % d ≠ 0) ∧
      myJacobiNat pg.2 pg.1 = -1 := by
  decide +kernel

private lemma pgList_props {p g : ℕ} (hmem : (p, g) ∈ pgList) :
    p.Prime ∧ 3 ≤ p ∧ p % 2 = 1 ∧ jacobiSym (g : ℤ) p = -1 := by
  have h := pgList_props_aux (p, g) hmem
  rcases h with ⟨hp3, hodd, hlt, hnd, hjac⟩
  dsimp only at hp3 hodd hlt hnd hjac
  have hprime : p.Prime := by
    by_contra hnp
    set d := p.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hdvd : d ∣ p := Nat.minFac_dvd p
    have hsq : d * d ≤ p := by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hnp
    have hdle : d ≤ 23 := by nlinarith
    have hd_mem : d ∈ smallPrimes23 := by
      have h2 := hd.two_le
      have hcases : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19 ∨ d = 23 ∨
          d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨
          d = 18 ∨ d = 20 ∨ d = 21 ∨ d = 22 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
      all_goals (rw [h] at hd; exfalso; revert hd; decide)
    rcases hnd d hd_mem with heq | hmod
    · rw [heq] at hnp; exact hnp hd
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  refine ⟨hprime, hp3, hodd, ?_⟩
  rw [← myJacobiNat_eq g p hodd (by rw [hjac]; decide)]
  exact hjac

private lemma addStrags_sound {L : List (ℕ × ℕ)} {a b : ℤ} {cov : ℕ × ℕ}
    (ha_ne : a ≠ 0)
    (hok : L.all (checkStrag (buildSieve ALLONES) a b) = true)
    (hcov : Covered a b cov) :
    Covered a b (addStrags L cov) := by
  unfold addStrags
  induction L generalizing cov with
  | nil => exact hcov
  | cons np tl ih =>
    simp only [List.foldl_cons, List.all_cons, Bool.and_eq_true] at hok ⊢
    apply ih hok.2
    have hc := of_decide_eq_true hok.1
    obtain ⟨hlt1, hlt2, hpodd, hplt, hsm, hja, hjb⟩ := hc
    have hpeq : 2 * (np.2 / 2) + 1 = np.2 := by omega
    have hprime : np.2.Prime := by
      rw [← hpeq]
      exact testBit_buildSieve_prime hplt hsm
    have hmj_ne : myJacobiNat np.1 np.2 ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hja; exact ha_ne hja.symm
    have hw : GoodWitness np.1 np.2 a b := by
      refine ⟨hprime, hlt1, hlt2, ?_, ?_⟩
      · rw [show -(np.1 : ℤ) = (-1) * (np.1 : ℤ) by ring, jacobiSym.mul_left,
          jacobiSym_at_neg_one_odd hpodd, ← myJacobiNat_eq np.1 np.2 hpodd hmj_ne]
        exact hja
      · rw [jacobiSym.mul_left, jacobiSym_at_two_odd hpodd, ← myJacobiNat_eq np.1 np.2 hpodd hmj_ne]
        exact hjb
    split_ifs with heven
    · refine ⟨fun j hj htb => ?_, hcov.2⟩
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with htb | htb
      · exact hcov.1 j hj htb
      · right
        have hbit : j = np.1 / 2 := testBit_one_shiftLeft_eq htb
        have hneq : 2 * j = np.1 := by omega
        rw [hneq]
        exact ⟨np.2, hw⟩
    · refine ⟨hcov.1, fun j hj htb => ?_⟩
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with htb | htb
      · exact hcov.2 j hj htb
      · have hbit : j = np.1 / 2 := testBit_one_shiftLeft_eq htb
        have hneq : 2 * j + 1 = np.1 := by omega
        rw [hneq]
        exact ⟨np.2, hw⟩

private lemma testBit_of_and_eq_target {m j : ℕ} (hm : (m &&& TARGET) = TARGET)
    (hj1 : 24 ≤ j) (hj2 : j < HALF) : m.testBit j = true := by
  have h1 := congrArg (fun x => x.testBit j) hm
  rw [Nat.testBit_and, testBit_target, decide_eq_true ⟨hj1, hj2⟩, Bool.and_true] at h1
  exact h1

private lemma extract_of_checkCov {cov : ℕ × ℕ} {a0 b0 : ℤ} {n : ℕ}
    (hn48 : 48 ≤ n) (hn20 : n < 2 ^ 20)
    (hc : Covered a0 b0 cov) (hchk : checkCov TARGET cov = true)
    (hsq0 : b0 = 1 ∨ ¬ IsSquare (2 * n)) :
    ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧
      jacobiSym (-(n : ℤ)) p = a0 ∧ jacobiSym (2 * (n : ℤ)) p = b0 := by
  obtain ⟨he, ho⟩ := of_decide_eq_true hchk
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have hj1 : 24 ≤ j := by omega
    have hj2 : j < HALF := by unfold HALF; omega
    have htb := testBit_of_and_eq_target he hj1 hj2
    rcases hc.1 j hj2 htb with ⟨hb_neg, hisSq⟩ | ⟨p, hp⟩
    · rcases hsq0 with hb1 | hnsq
      · rw [hb1] at hb_neg; omega
      · exact absurd hisSq hnsq
    · exact ⟨p, hp⟩
  · have hj1 : 24 ≤ j := by omega
    have hj2 : j < HALF := by unfold HALF; omega
    have htb := testBit_of_and_eq_target ho hj1 hj2
    exact hc.2 j hj2 htb

set_option maxRecDepth 4000 in
private lemma runAllCheckWith_sound (L : List (ℕ × ℕ))
    (hL : ∀ pg ∈ L, pg.1.Prime ∧ 3 ≤ pg.1 ∧ pg.1 % 2 = 1 ∧ jacobiSym (pg.2 : ℤ) pg.1 = -1)
    (hkc : runAllCheckWith L = true) :
    OMA.R_mo_332147_R1_H2_R3.H1 := by
  unfold runAllCheckWith at hkc
  simp only [forceNat_eq] at hkc
  set sm := buildSieve ALLONES
  set g4 := geoMask 4 ((NBITS + 3) / 4)
  set sm1 := sm &&& ((1 * g4) &&& ALLONES)
  set sm3 := sm &&& ((2 * g4) &&& ALLONES)
  set sm5 := sm &&& ((4 * g4) &&& ALLONES)
  set sm7 := sm &&& ((8 * g4) &&& ALLONES)
  set sm13 := sm1 ||| sm3
  set sm57 := sm5 ||| sm7
  set sm15 := sm1 ||| sm5
  set sm37 := sm3 ||| sm7
  have hPN1 : PNValid 1 (sm, 0) := by
    refine ⟨by decide, by decide, ?_, fun _ _ h => by simp at h⟩
    intro idx hidx htb
    exact ⟨testBit_buildSieve_prime hidx htb, jacobiSym.one_left (2 * idx + 1)⟩
  have hinit : Covered 1 1 (0, 0) ∧ Covered 1 (-1) (sqEvenMask, 0) ∧
      Covered (-1) 1 (0, 0) ∧ Covered (-1) (-1) (sqEvenMask, 0) :=
    ⟨covered_init_pos 1, covered_init_neg 1, covered_init_pos (-1), covered_init_neg (-1)⟩
  have hst0 := applyQPN_sound (st := ((0, 0), (sqEvenMask, 0), (0, 0), (sqEvenMask, 0))) hPN1 hinit
  have hfold_p1s : ∀ (p : ℕ) (pn : ℕ × ℕ) (_ : PNValid p pn) (L : List (ℕ × (ℕ × ℕ)))
      (st : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) (p2s : List (ℕ × (ℕ × ℕ))),
      (∀ item ∈ L, PNValid item.1 item.2) →
      (Covered 1 1 st.1 ∧ Covered 1 (-1) st.2.1 ∧ Covered (-1) 1 st.2.2.1 ∧ Covered (-1) (-1) st.2.2.2) →
      (∀ item ∈ p2s, PNValid item.1 item.2) →
      let res := L.foldl (fun acc2 item =>
        let (s, l2) := acc2
        let (p1, pn1) := item
        let q := p1 * p
        if q ≤ 500 then
          let pnq := mulPN pn1 pn
          let s' := applyQPN HALF_MASK sm1 sm3 sm5 sm7 sm13 sm57 q pnq s
          let l2' := if q ≤ 166 then (q, pnq) :: l2 else l2
          (s', l2')
        else (s, l2)) (st, p2s)
      (Covered 1 1 res.1.1 ∧ Covered 1 (-1) res.1.2.1 ∧
       Covered (-1) 1 res.1.2.2.1 ∧ Covered (-1) (-1) res.1.2.2.2) ∧
      (∀ item ∈ res.2, PNValid item.1 item.2) := by
    intro p pn hpn L
    induction L with
    | nil => intro st p2s _ hst hp2; exact ⟨hst, hp2⟩
    | cons item tl ih =>
      intro st p2s hL hst hp2
      simp only [List.foldl_cons]
      have hitem : PNValid item.1 item.2 := hL item List.mem_cons_self
      have htl : ∀ x ∈ tl, PNValid x.1 x.2 := fun x hx => hL x (List.mem_cons_of_mem _ hx)
      split_ifs with hq500 hq166
      · have hmul := mulPN_valid hitem hpn
        refine ih _ _ htl (applyQPN_sound hmul hst) ?_
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hmul
        · exact hp2 x hx'
      · have hmul := mulPN_valid hitem hpn
        exact ih _ _ htl (applyQPN_sound hmul hst) hp2
      · exact ih _ _ htl hst hp2
  have hfold_p2s : ∀ (p : ℕ) (pn : ℕ × ℕ) (_ : PNValid p pn) (L : List (ℕ × (ℕ × ℕ)))
      (st : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)),
      (∀ item ∈ L, PNValid item.1 item.2) →
      (Covered 1 1 st.1 ∧ Covered 1 (-1) st.2.1 ∧ Covered (-1) 1 st.2.2.1 ∧ Covered (-1) (-1) st.2.2.2) →
      let res := L.foldl (fun s item =>
        let (q2, pn2) := item
        let q := q2 * p
        if q ≤ 500 then
          let pnq := mulPN pn2 pn
          applyQPN HALF_MASK sm1 sm3 sm5 sm7 sm13 sm57 q pnq s
        else s) st
      Covered 1 1 res.1 ∧ Covered 1 (-1) res.2.1 ∧
      Covered (-1) 1 res.2.2.1 ∧ Covered (-1) (-1) res.2.2.2 := by
    intro p pn hpn L
    induction L with
    | nil => intro st _ hst; exact hst
    | cons item tl ih =>
      intro st hL hst
      simp only [List.foldl_cons]
      have hitem : PNValid item.1 item.2 := hL item List.mem_cons_self
      have htl : ∀ x ∈ tl, PNValid x.1 x.2 := fun x hx => hL x (List.mem_cons_of_mem _ hx)
      split_ifs with hq500
      · exact ih _ htl (applyQPN_sound (mulPN_valid hitem hpn) hst)
      · exact ih _ htl hst
  have hfold_main : ∀ (L : List (ℕ × ℕ)),
      (∀ pg ∈ L, pg.1.Prime ∧ 3 ≤ pg.1 ∧ pg.1 % 2 = 1 ∧ jacobiSym (pg.2 : ℤ) pg.1 = -1) →
      ∀ (acc : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × (ℕ × ℕ)) × List (ℕ × (ℕ × ℕ))),
      (Covered 1 1 acc.1.1 ∧ Covered 1 (-1) acc.1.2.1 ∧
       Covered (-1) 1 acc.1.2.2.1 ∧ Covered (-1) (-1) acc.1.2.2.2) →
      (∀ item ∈ acc.2.1, PNValid item.1 item.2) →
      (∀ item ∈ acc.2.2, PNValid item.1 item.2) →
      let res := L.foldl (mainStep ALLONES HALF_MASK sm sm1 sm3 sm5 sm7 sm13 sm57 sm15 sm37) acc
      Covered 1 1 res.1.1 ∧ Covered 1 (-1) res.1.2.1 ∧
      Covered (-1) 1 res.1.2.2.1 ∧ Covered (-1) (-1) res.1.2.2.2 := by
    intro L
    induction L with
    | nil => intro _ acc hst _ _; exact hst
    | cons pg tl ih =>
      intro hL acc hst hp1 hp2
      simp only [List.foldl_cons]
      rcases acc with ⟨st, p1s, p2s⟩
      rcases pg with ⟨p, g⟩
      have hpg := hL (p, g) List.mem_cons_self
      have hpn : PNValid p (primePN ALLONES sm sm15 sm37 p g) :=
        primePN_valid hpg.1 hpg.2.1 hpg.2.2.1 hpg.2.2.2
      have hst1 := applyQPN_sound hpn hst
      have hmid2 := hfold_p1s p _ hpn p1s _ p2s hp1 hst1 hp2
      have hst3 := hfold_p2s p _ hpn p2s _ hp2 hmid2.1
      unfold mainStep
      dsimp only
      apply ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _ hst3 _ hmid2.2
      intro x hx
      split_ifs at hx
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hpn
        · exact hp1 x hx'
      · exact hp1 x hx
  dsimp only at hst0
  set st0 := applyQPN HALF_MASK sm1 sm3 sm5 sm7 sm13 sm57 1 (sm, 0) ((0, 0), (sqEvenMask, 0), (0, 0), (sqEvenMask, 0))
  set resAll := L.foldl (mainStep ALLONES HALF_MASK sm sm1 sm3 sm5 sm7 sm13 sm57 sm15 sm37) (st0, [], [])
  have hmid : Covered 1 1 resAll.1.1 ∧ Covered 1 (-1) resAll.1.2.1 ∧
      Covered (-1) 1 resAll.1.2.2.1 ∧ Covered (-1) (-1) resAll.1.2.2.2 :=
    hfold_main L hL (st0, [], []) hst0
      (fun _ h => nomatch h) (fun _ h => nomatch h)
  change (checkCov TARGET (addStrags stragPP resAll.1.1) &&
    checkCov TARGET (addStrags stragPM resAll.1.2.1) &&
    checkCov TARGET (addStrags stragMP resAll.1.2.2.1) &&
    checkCov TARGET (addStrags stragMM resAll.1.2.2.2) &&
    stragPP.all (checkStrag sm 1 1) &&
    stragPM.all (checkStrag sm 1 (-1)) &&
    stragMP.all (checkStrag sm (-1) 1) &&
    stragMM.all (checkStrag sm (-1) (-1))) = true at hkc
  simp only [Bool.and_eq_true] at hkc
  obtain ⟨⟨⟨⟨⟨⟨⟨hPP_chk, hPM_chk⟩, hMP_chk⟩, hMM_chk⟩, hPP_s⟩, hPM_s⟩, hMP_s⟩, hMM_s⟩ := hkc
  have hPP := addStrags_sound (by decide) hPP_s hmid.1
  have hPM := addStrags_sound (by decide) hPM_s hmid.2.1
  have hMP := addStrags_sound (by decide) hMP_s hmid.2.2.1
  have hMM := addStrags_sound (by decide) hMM_s hmid.2.2.2
  intro n hn48 hn20 a b ha hb hsq
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact extract_of_checkCov hn48 hn20 hMM hMM_chk hsq
  · exact extract_of_checkCov hn48 hn20 hMP hMP_chk hsq
  · exact extract_of_checkCov hn48 hn20 hPM hPM_chk hsq
  · exact extract_of_checkCov hn48 hn20 hPP hPP_chk hsq

private lemma runAllCheck_sound (hkc : runAllCheck = true) :
    OMA.R_mo_332147_R1_H2_R3.H1 :=
  runAllCheckWith_sound pgList (fun _ h => pgList_props h) hkc

end Mo332147H1Proof

theorem OMA.solution : OMA.R_mo_332147_R1_H2_R3.H1 :=
  Mo332147H1Proof.runAllCheck_sound Mo332147H1Proof.kernel_check
