import OMAReductions.R_arxiv_2604_14639_R3_H4_R1

namespace OMA.P_arxiv_2604_14639_R3_H4_R1_H1

open Finset

private def withNat0 (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

private lemma withNat0_eq (n : ℕ) (k : ℕ → α) : withNat0 n k = k n := by
  cases n <;> rfl

private def forceList : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k => withNat0 x fun x' => forceList xs fun xs' => k (x' :: xs')

private lemma forceList_eq (l : List ℕ) (k : List ℕ → α) : forceList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceList, withNat0_eq, ih]

private lemma natBeq_eq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq]

private lemma natBle_eq (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]

private lemma natBlt_eq (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.blt_eq]

private lemma natAdd_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma natSub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma natMul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma natDiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma natMod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma natPow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

private def B : ℕ := 67108864

private def isPrime841 (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 ||
          n == 17 || n == 19 || n == 23 || n == 29 then true
  else
    n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 &&
    n % 11 != 0 && n % 13 != 0 && n % 17 != 0 && n % 19 != 0 &&
    n % 23 != 0 && n % 29 != 0

private lemma isPrime841_iff {n : ℕ} (hn : n < 841) : isPrime841 n = true ↔ n.Prime := by
  unfold isPrime841
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · simp only [h2, ↓reduceIte]
    by_cases hsmall : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨
        n = 13 ∨ n = 17 ∨ n = 19 ∨ n = 23 ∨ n = 29
    · have hb : (n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 ||
          n == 17 || n == 19 || n == 23 || n == 29) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]; tauto
      simp only [hb, ↓reduceIte, true_iff]
      rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · have hb : (n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 ||
          n == 17 || n == 19 || n == 23 || n == 29) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq]
      constructor
      · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm2, hm3⟩, hm5⟩, hm7⟩, hm11⟩, hm13⟩, hm17⟩, hm19⟩, hm23⟩, hm29⟩
        by_contra hnp
        have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
        have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hmin_le : n.minFac ≤ 28 := by nlinarith
        have hmin_ge : 2 ≤ n.minFac := hmin_p.two_le
        have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmin_dvd
        interval_cases q : n.minFac <;> simp_all <;> norm_num at hmin_p
      · intro hp
        have hnd : ∀ q : ℕ, q.Prime → n ≠ q → n % q ≠ 0 := by
          intro q hqp hne hmod
          have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
          rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hEq
          · exact hqp.ne_one h1
          · exact hne hEq.symm
        refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd 2 (by norm_num) (by tauto), hnd 3 (by norm_num) (by tauto)⟩,
          hnd 5 (by norm_num) (by tauto)⟩, hnd 7 (by norm_num) (by tauto)⟩,
          hnd 11 (by norm_num) (by tauto)⟩, hnd 13 (by norm_num) (by tauto)⟩,
          hnd 17 (by norm_num) (by tauto)⟩, hnd 19 (by norm_num) (by tauto)⟩,
          hnd 23 (by norm_num) (by tauto)⟩, hnd 29 (by norm_num) (by tauto)⟩

private def primesDesc : List ℕ :=
  [827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701,
   691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587,
   577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457,
   449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347,
   337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229,
   227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127,
   113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23,
   19, 17, 13, 11, 7, 5, 3, 2]

private def isSortedDesc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt b a && isSortedDesc (b :: rest)

private lemma pairwise_of_isSortedDesc : ∀ L : List ℕ, isSortedDesc L = true → L.Pairwise (· > ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSortedDesc, Bool.and_eq_true, Nat.blt_eq] at h
    have htail := pairwise_of_isSortedDesc (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, htail⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact h.1
    · exact lt_trans ((List.pairwise_cons.mp htail).1 x hxr) h.1

private lemma primesDesc_sorted_bool : isSortedDesc primesDesc = true := by decide +kernel

private lemma primesDesc_sorted : primesDesc.Pairwise (· > ·) :=
  pairwise_of_isSortedDesc primesDesc primesDesc_sorted_bool

private lemma primesDesc_all_bool :
    primesDesc.all (fun p => Nat.blt p 841 && isPrime841 p) = true := by decide +kernel

private lemma primesDesc_complete_bool :
    (List.range 828).all (fun p => !isPrime841 p || primesDesc.contains p) = true := by
  decide +kernel

private lemma primesDesc_all_prime : ∀ p ∈ primesDesc, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp primesDesc_all_bool p hp
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact (isPrime841_iff h.1).mp h.2

private lemma mem_primesDesc_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 827) :
    p ∈ primesDesc := by
  have h := List.all_eq_true.mp primesDesc_complete_bool p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  have his : isPrime841 p = true := (isPrime841_iff (by omega)).mpr hp
  rcases h with hf | hm
  · rw [his] at hf; contradiction
  · exact hm

private def dropGt (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => if Nat.ble p m then p :: ps else dropGt m ps

private def take6S (m n m2 mn : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _, [] => []
  | cnt + 1, p :: ps =>
    if Nat.ble p n then []
    else if Nat.ble p m2 || Nat.blt mn p then
      p :: take6S m n m2 mn cnt ps
    else
      take6S m n m2 mn (cnt + 1) ps

private def prodSuffices (a n P : ℕ) : Bool :=
  withNat0 (Nat.div (Nat.sub (Nat.add n a) 1) a) fun q =>
    Nat.ble (Nat.pow 68 q) (Nat.mul P (Nat.pow 25 q)) ||
    Nat.ble (Nat.pow (Nat.add 1 a) n) (Nat.mul P (Nat.pow a n))

private def buildBasesAux (p r a : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | rem + 1, i, c, ai =>
    withNat0 (Nat.div (Nat.mul c (Nat.sub (Nat.add r 1) i)) i) fun c' =>
    withNat0 (Nat.mod (Nat.mul ai a) p) fun ai' =>
    withNat0 (Nat.mod (Nat.mul (Nat.mod c' p) ai') p) fun b' =>
      b' :: buildBasesAux p r a rem (Nat.add i 1) c' ai'

private def buildBases (p r a : ℕ) : List ℕ := buildBasesAux p r a r 1 1 1

private def evalRowDirectGo (p l : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => Nat.mod acc p
  | b :: rest, acc =>
    withNat0 (Nat.add acc (Nat.mod (Nat.pow b l) p)) fun acc' =>
      evalRowDirectGo p l rest acc'

private def evalRowDirect (p r a l : ℕ) : ℕ :=
  evalRowDirectGo p l (buildBases p r a) 1

private def checkFallbackGo (a n m l : ℕ) : List ℕ → ℕ → Bool
  | [], _ => false
  | p :: rest, acc =>
    withNat0 (Nat.mod m p) fun r =>
    let ok := Nat.beq r 0 || !(Nat.beq (evalRowDirect p r a l) 0)
    if ok then
      withNat0 (Nat.mul acc p) fun acc' =>
        if prodSuffices a n acc' then true else checkFallbackGo a n m l rest acc'
    else
      checkFallbackGo a n m l rest acc

private def checkFallbackOne (a n m l : ℕ) (ts : List ℕ) : Bool :=
  checkFallbackGo a n m l ts 1

private def step8R1 (p pm1 b1 t1 : ℕ) : ℕ :=
  if Nat.beq t1 pm1 then 0 else
  withNat0 (Nat.mod (Nat.mul t1 b1) p) fun a1 =>
  if Nat.beq a1 pm1 then 0 else
  withNat0 (Nat.mod (Nat.mul a1 b1) p) fun a2 =>
  if Nat.beq a2 pm1 then 0 else
  withNat0 (Nat.mod (Nat.mul a2 b1) p) fun a3 =>
  if Nat.beq a3 pm1 then 0 else
  withNat0 (Nat.mod (Nat.mul a3 b1) p) fun a4 =>
  if Nat.beq a4 pm1 then 0 else
  withNat0 (Nat.mod (Nat.mul a4 b1) p) fun a5 =>
  if Nat.beq a5 pm1 then 0 else
  withNat0 (Nat.mod (Nat.mul a5 b1) p) fun a6 =>
  if Nat.beq a6 pm1 then 0 else
  withNat0 (Nat.mod (Nat.mul a6 b1) p) fun a7 =>
  if Nat.beq a7 pm1 then 0 else
  Nat.mod (Nat.mul a7 b1) p

private def loopR1Slow (a n m p pm1 b1 : ℕ) (ts : List ℕ) : ℕ → ℕ → ℕ → (Bool × ℕ)
  | 0, _, t1 => (true, t1)
  | k + 1, l, t1 =>
    if (if Nat.beq t1 pm1 then checkFallbackOne a n m l ts else true) then
      withNat0 (Nat.mod (Nat.mul t1 b1) p) fun a1 =>
      withNat0 (Nat.add l 1) fun l' =>
        loopR1Slow a n m p pm1 b1 ts k l' a1
    else (false, 0)

private def loopR1 (a n m p pm1 b1 : ℕ) (ts : List ℕ) (tail : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, l, t1 => (loopR1Slow a n m p pm1 b1 ts tail l t1).1
  | blks + 1, l, t1 =>
    match step8R1 p pm1 b1 t1 with
    | 0 =>
      match loopR1Slow a n m p pm1 b1 ts 8 l t1 with
      | (true, t8) => withNat0 (Nat.add l 8) fun l' => loopR1 a n m p pm1 b1 ts tail blks l' t8
      | (false, _) => false
    | a8 =>
      withNat0 (Nat.add l 8) fun l' => loopR1 a n m p pm1 b1 ts tail blks l' a8

private structure V10 where
  x0 : ℕ
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
  x4 : ℕ
  x5 : ℕ
  x6 : ℕ
  x7 : ℕ
  x8 : ℕ
  x9 : ℕ

private def zeroV10 : V10 := ⟨0,0,0,0,0,0,0,0,0,0⟩

private def forceV10 (v : V10) (k : V10 → α) : α :=
  match v with
  | ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩ =>
    withNat0 x0 fun x0 => withNat0 x1 fun x1 => withNat0 x2 fun x2 => withNat0 x3 fun x3 =>
    withNat0 x4 fun x4 => withNat0 x5 fun x5 => withNat0 x6 fun x6 => withNat0 x7 fun x7 =>
    withNat0 x8 fun x8 => withNat0 x9 fun x9 =>
      k ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩

private lemma forceV10_eq (v : V10) (k : V10 → α) : forceV10 v k = k v := by
  cases v; simp only [forceV10, withNat0_eq]

private def v10ToList : V10 → List ℕ
  | ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩ => [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]

private def buildC20Aux (p : ℕ) : List ℕ → V10 → V10 → List (ℕ × ℕ) → (V10 × V10 × List (ℕ × ℕ))
  | [], lo, hi, revPairs => (lo, hi, revPairs)
  | b :: bs, ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9⟩, ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9⟩, revPairs =>
    withNat0 (Nat.mod (Nat.mul b b) p) fun b2 =>
    withNat0 (Nat.mod (Nat.mul b2 b) p) fun b3 =>
    withNat0 (Nat.mod (Nat.mul b2 b2) p) fun b4 =>
    withNat0 (Nat.mod (Nat.mul b4 b) p) fun b5 =>
    withNat0 (Nat.mod (Nat.mul b5 b5) p) fun b10 =>
    withNat0 (Nat.mod (Nat.mul b10 b10) p) fun b20 =>
    let b6 := Nat.mod (Nat.mul b4 b2) p
    let b7 := Nat.mod (Nat.mul b4 b3) p
    let b8 := Nat.mod (Nat.mul b4 b4) p
    let b9 := Nat.mod (Nat.mul b5 b4) p
    buildC20Aux p bs
      ⟨Nat.add (Nat.mul c0 B) 1,
       Nat.add (Nat.mul c1 B) b,
       Nat.add (Nat.mul c2 B) b2,
       Nat.add (Nat.mul c3 B) b3,
       Nat.add (Nat.mul c4 B) b4,
       Nat.add (Nat.mul c5 B) b5,
       Nat.add (Nat.mul c6 B) b6,
       Nat.add (Nat.mul c7 B) b7,
       Nat.add (Nat.mul c8 B) b8,
       Nat.add (Nat.mul c9 B) b9⟩
      ⟨Nat.add (Nat.mul d0 B) b10,
       Nat.add (Nat.mul d1 B) (Nat.mod (Nat.mul b10 b) p),
       Nat.add (Nat.mul d2 B) (Nat.mod (Nat.mul b10 b2) p),
       Nat.add (Nat.mul d3 B) (Nat.mod (Nat.mul b10 b3) p),
       Nat.add (Nat.mul d4 B) (Nat.mod (Nat.mul b10 b4) p),
       Nat.add (Nat.mul d5 B) (Nat.mod (Nat.mul b10 b5) p),
       Nat.add (Nat.mul d6 B) (Nat.mod (Nat.mul b10 b6) p),
       Nat.add (Nat.mul d7 B) (Nat.mod (Nat.mul b10 b7) p),
       Nat.add (Nat.mul d8 B) (Nat.mod (Nat.mul b10 b8) p),
       Nat.add (Nat.mul d9 B) (Nat.mod (Nat.mul b10 b9) p)⟩
      ((b4, b20) :: revPairs)

private def buildT10Aux (p : ℕ) : List (ℕ × ℕ) → V10 → V10
  | [], lo => lo
  | (t0, s) :: rest, ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9⟩ =>
    withNat0 (Nat.mod (Nat.mul t0 s) p) fun t1 =>
    withNat0 (Nat.mod (Nat.mul t1 s) p) fun t2 =>
    withNat0 (Nat.mod (Nat.mul t2 s) p) fun t3 =>
    withNat0 (Nat.mod (Nat.mul t3 s) p) fun t4 =>
    withNat0 (Nat.mod (Nat.mul t4 s) p) fun t5 =>
    withNat0 (Nat.mod (Nat.mul t5 s) p) fun t6 =>
    withNat0 (Nat.mod (Nat.mul t6 s) p) fun t7 =>
    withNat0 (Nat.mod (Nat.mul t7 s) p) fun t8 =>
    let t9 := Nat.mod (Nat.mul t8 s) p
    buildT10Aux p rest
      ⟨Nat.add (Nat.mul u0 B) t0,
       Nat.add (Nat.mul u1 B) t1,
       Nat.add (Nat.mul u2 B) t2,
       Nat.add (Nat.mul u3 B) t3,
       Nat.add (Nat.mul u4 B) t4,
       Nat.add (Nat.mul u5 B) t5,
       Nat.add (Nat.mul u6 B) t6,
       Nat.add (Nat.mul u7 B) t7,
       Nat.add (Nat.mul u8 B) t8,
       Nat.add (Nat.mul u9 B) t9⟩

private def buildT20Aux (p : ℕ) : List (ℕ × ℕ) → V10 → V10 → (V10 × V10)
  | [], lo, hi => (lo, hi)
  | (t0, s) :: rest, ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9⟩, ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ =>
    withNat0 (Nat.mod (Nat.mul s s) p) fun s2 =>
    withNat0 (Nat.mod (Nat.mul s2 s) p) fun s3 =>
    withNat0 (Nat.mod (Nat.mul s2 s2) p) fun s4 =>
    withNat0 (Nat.mod (Nat.mul s4 s) p) fun s5 =>
    withNat0 (Nat.mod (Nat.mul s5 s5) p) fun s10 =>
    withNat0 (Nat.mod (Nat.mul t0 s5) p) fun t5 =>
    withNat0 (Nat.mod (Nat.mul t0 s10) p) fun t10 =>
    withNat0 (Nat.mod (Nat.mul t10 s5) p) fun t15 =>
    buildT20Aux p rest
      ⟨Nat.add (Nat.mul u0 B) t0,
       Nat.add (Nat.mul u1 B) (Nat.mod (Nat.mul t0 s) p),
       Nat.add (Nat.mul u2 B) (Nat.mod (Nat.mul t0 s2) p),
       Nat.add (Nat.mul u3 B) (Nat.mod (Nat.mul t0 s3) p),
       Nat.add (Nat.mul u4 B) (Nat.mod (Nat.mul t0 s4) p),
       Nat.add (Nat.mul u5 B) t5,
       Nat.add (Nat.mul u6 B) (Nat.mod (Nat.mul t5 s) p),
       Nat.add (Nat.mul u7 B) (Nat.mod (Nat.mul t5 s2) p),
       Nat.add (Nat.mul u8 B) (Nat.mod (Nat.mul t5 s3) p),
       Nat.add (Nat.mul u9 B) (Nat.mod (Nat.mul t5 s4) p)⟩
      ⟨Nat.add (Nat.mul v0 B) t10,
       Nat.add (Nat.mul v1 B) (Nat.mod (Nat.mul t10 s) p),
       Nat.add (Nat.mul v2 B) (Nat.mod (Nat.mul t10 s2) p),
       Nat.add (Nat.mul v3 B) (Nat.mod (Nat.mul t10 s3) p),
       Nat.add (Nat.mul v4 B) (Nat.mod (Nat.mul t10 s4) p),
       Nat.add (Nat.mul v5 B) t15,
       Nat.add (Nat.mul v6 B) (Nat.mod (Nat.mul t15 s) p),
       Nat.add (Nat.mul v7 B) (Nat.mod (Nat.mul t15 s2) p),
       Nat.add (Nat.mul v8 B) (Nat.mod (Nat.mul t15 s3) p),
       Nat.add (Nat.mul v9 B) (Nat.mod (Nat.mul t15 s4) p)⟩

private def check10Dots (p Brm1 T : ℕ) : V10 → Bool
  | ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9⟩ =>
    Nat.beq (Nat.mod (Nat.add 1 (Nat.mod (Nat.div (Nat.mul T c0) Brm1) B)) p) 0 ||
    Nat.beq (Nat.mod (Nat.add 1 (Nat.mod (Nat.div (Nat.mul T c1) Brm1) B)) p) 0 ||
    Nat.beq (Nat.mod (Nat.add 1 (Nat.mod (Nat.div (Nat.mul T c2) Brm1) B)) p) 0 ||
    Nat.beq (Nat.mod (Nat.add 1 (Nat.mod (Nat.div (Nat.mul T c3) Brm1) B)) p) 0 ||
    Nat.beq (Nat.mod (Nat.add 1 (Nat.mod (Nat.div (Nat.mul T c4) Brm1) B)) p) 0 ||
    Nat.beq (Nat.mod (Nat.add 1 (Nat.mod (Nat.div (Nat.mul T c5) Brm1) B)) p) 0 ||
    Nat.beq (Nat.mod (Nat.add 1 (Nat.mod (Nat.div (Nat.mul T c6) Brm1) B)) p) 0 ||
    Nat.beq (Nat.mod (Nat.add 1 (Nat.mod (Nat.div (Nat.mul T c7) Brm1) B)) p) 0 ||
    Nat.beq (Nat.mod (Nat.add 1 (Nat.mod (Nat.div (Nat.mul T c8) Brm1) B)) p) 0 ||
    Nat.beq (Nat.mod (Nat.add 1 (Nat.mod (Nat.div (Nat.mul T c9) Brm1) B)) p) 0

private def dotZero (p Brm1 T Cj : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.add 1 (Nat.mod (Nat.div (Nat.mul T Cj) Brm1) B)) p) 0

private def checkTailDot (a n m p Brm1 T : ℕ) (ts : List ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | _, _, [] => true
  | k + 1, l, c :: cs =>
    if (if dotZero p Brm1 T c then checkFallbackOne a n m l ts else true) then
      withNat0 (Nat.add l 1) fun l' => checkTailDot a n m p Brm1 T ts k l' cs
    else false

private def checkGiantList (a n m p Brm1 : ℕ) (clo chi : V10) (ts : List ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | rem, l, T :: rest =>
    withNat0 T fun T =>
    if Nat.ble 20 rem then
      let anyBad := check10Dots p Brm1 T clo || check10Dots p Brm1 T chi
      let pass := if anyBad then checkTailDot a n m p Brm1 T ts 20 l (v10ToList clo ++ v10ToList chi) else true
      if pass then
        withNat0 (Nat.sub rem 20) fun rem' =>
        withNat0 (Nat.add l 20) fun l' =>
          checkGiantList a n m p Brm1 clo chi ts rem' l' rest
      else false
    else
      checkTailDot a n m p Brm1 T ts rem l (v10ToList clo ++ v10ToList chi)

private def runBSGS20 (a n m lmax p r : ℕ) (bs ts : List ℕ) : Bool :=
  if !(Nat.blt (Nat.mul (Nat.mul r p) p) B) then false else
  withNat0 (Nat.pow B (Nat.sub r 1)) fun Brm1 =>
  match buildC20Aux p bs zeroV10 zeroV10 [] with
  | (clo, chi, revPairs) =>
    forceV10 clo fun clo =>
    forceV10 chi fun chi =>
    withNat0 (Nat.sub lmax 4) fun rem =>
    if Nat.ble rem 200 then
      let tlo := buildT10Aux p revPairs zeroV10
      checkGiantList a n m p Brm1 clo chi ts rem 4 (v10ToList tlo)
    else
      match buildT20Aux p revPairs zeroV10 zeroV10 with
      | (tlo, thi) =>
        checkGiantList a n m p Brm1 clo chi ts rem 4 (v10ToList tlo ++ v10ToList thi)

private def checkPrimeRange (a n m lmax p : ℕ) (ts : List ℕ) : Bool :=
  withNat0 (Nat.mod m p) fun r =>
  if Nat.beq r 0 then true
  else if Nat.beq r 1 then
    withNat0 (Nat.sub lmax 4) fun rem =>
    withNat0 (Nat.mod a p) fun b1 =>
    withNat0 (Nat.sub p 1) fun pm1 =>
    withNat0 (Nat.mod (Nat.pow b1 4) p) fun t1 =>
      loopR1 a n m p pm1 b1 ts (Nat.mod rem 8) (Nat.div rem 8) 4 t1
  else
    runBSGS20 a n m lmax p r (buildBases p r a) ts

private def checkPrefixGo (a n m lmax : ℕ) (ts : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => false
  | p :: rest, acc =>
    if !checkPrimeRange a n m lmax p ts then false
    else
      withNat0 (Nat.mul acc p) fun acc' =>
      if prodSuffices a n acc' then true
      else checkPrefixGo a n m lmax ts rest acc'

private def checkANWithPtr (a n : ℕ) (ptr : List ℕ) : (Bool × List ℕ) :=
  withNat0 (Nat.add (Nat.sub (Nat.mul 2 n) 1) (Nat.div n a)) fun m =>
  match dropGt m ptr with
  | ptr' =>
    let mIsPrime := match ptr' with | p :: _ => Nat.beq p m | [] => false
    if mIsPrime && !(Nat.blt m (Nat.pow 3 (Nat.div (Nat.sub (Nat.add n a) 1) a))) then
      (true, ptr')
    else
      withNat0 (if Nat.ble n (Nat.mul 16 a) then n else Nat.mul 16 a) fun lmax =>
      if Nat.ble lmax 4 then (true, ptr')
      else
        forceList (take6S m n (Nat.div m 2) (Nat.sub m n) 6 ptr') fun ts =>
        (checkPrefixGo a n m lmax ts ts 1, ptr')

private def checkADown (a : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | rem + 1, n, ptr =>
    match checkANWithPtr a n ptr with
    | (true, ptr') => withNat0 (Nat.sub n 1) fun n' => checkADown a rem n' ptr'
    | (false, _) => false

private def checkA (a : ℕ) : Bool := checkADown a (Nat.sub 399 a) 399 primesDesc

-- =====================================================================
-- SOUNDNESS PROOFS
-- =====================================================================

private abbrev Bad (a m l p : ℕ) : Prop :=
  ((m % p) % 2 = 1 ∧ p ∣ a ^ l + 1) ∨
  (p ≤ ((1 + a) ^ (m % p)) ^ l ∧
    p ∣ ∑ i ∈ range (m % p + 1), ((m % p).choose i * a ^ i) ^ l)

private def GoalAt (a n l : ℕ) : Prop :=
  let m := 2 * n - 1 + n / a
  let S := (range (m + 1)).filter fun p => p.Prime ∧ n < p ∧ (p ≤ m / 2 ∨ m - n < p)
  let T := S.filter fun p => (S.filter fun q => p < q).card < 6
  (1 + a) ^ n ≤ (∏ p ∈ T with ¬ Bad a m l p, p) * a ^ n

-- 1. prodSuffices soundness
private lemma prodSuffices_sound {a n P : ℕ} (ha : 0 < a)
    (h : prodSuffices a n P = true) : (1 + a) ^ n ≤ P * a ^ n := by
  unfold prodSuffices at h
  rw [withNat0_eq] at h
  simp only [natAdd_eq, natSub_eq, natDiv_eq, natMul_eq, natPow_eq, Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with hq | hexact
  · set q := (n + a - 1) / a
    have hle : n ≤ q * a := by
      have h1 := Nat.lt_div_mul_add (a := n + a - 1) ha
      dsimp only [q] at *
      omega
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hexp1 : Real.exp 1 ≤ (68 : ℝ) / 25 := by
      have := Real.exp_one_lt_d9
      linarith
    have h1 : ((1 + a : ℝ) / a) ^ n ≤ ((68 : ℝ) / 25) ^ q := by
      calc ((1 + a : ℝ) / a) ^ n
          = (1 + 1 / (a : ℝ)) ^ n := by
            congr 1; field_simp; ring
        _ ≤ (Real.exp (1 / (a : ℝ))) ^ n := by
            gcongr; linarith [Real.add_one_le_exp (1 / (a : ℝ))]
        _ = Real.exp ((n : ℝ) / a) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (q : ℝ) := by
            apply Real.exp_le_exp.mpr
            rw [div_le_iff₀ haR]
            exact_mod_cast hle
        _ = (Real.exp 1) ^ q := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ ((68 : ℝ) / 25) ^ q := by gcongr
    have h2 : ((68 : ℝ) / 25) ^ q ≤ (P : ℝ) := by
      rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < 25 ^ q)]
      exact_mod_cast hq
    have h3 : ((1 + a : ℝ) / a) ^ n ≤ (P : ℝ) := h1.trans h2
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) ^ n)] at h3
    exact_mod_cast h3
  · exact hexact

-- 2. Bad soundness
private lemma not_bad_of_mod_zero {a m l p : ℕ} (hp : p.Prime) (h0 : m % p = 0) :
    ¬ Bad a m l p := by
  rintro (⟨hodd, _⟩ | ⟨hle, _⟩)
  · rw [h0] at hodd; omega
  · rw [h0, pow_zero, one_pow] at hle
    have := hp.two_le; omega

private lemma not_bad_of_sum_ne_zero {a m l p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hne : (∑ i ∈ range (m % p + 1), ((m % p).choose i * a ^ i) ^ l) % p ≠ 0) :
    ¬ Bad a m l p := by
  rintro (⟨hodd, hdvd⟩ | ⟨_, hdvd⟩)
  · apply hne
    set r := m % p
    have : Fact p.Prime := ⟨hp⟩
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    have ha : ((a : ZMod p) ^ l) = -1 := by
      have h0 : ((a ^ l + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    let f : ℕ → ZMod p := fun i => ((r.choose i : ZMod p) * (a : ZMod p) ^ i) ^ l
    have hcast : ((∑ i ∈ range (r + 1), (r.choose i * a ^ i) ^ l : ℕ) : ZMod p) =
        ∑ i ∈ range (r + 1), f i := by
      push_cast; rfl
    rw [hcast]
    have hsym : ∀ i ∈ range (r + 1), f (r - i) = - f i := by
      intro i hi
      have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
      dsimp only [f]
      rw [Nat.choose_symm hir, mul_pow, mul_pow, ← pow_mul, mul_comm (r - i) l, pow_mul, ha,
        ← pow_mul, mul_comm i l, pow_mul, ha]
      have hneg : (-1 : ZMod p) ^ (r - i) = - ((-1 : ZMod p) ^ i) := by
        rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hro : Odd (r - (k + k)) := by rw [Nat.odd_iff]; omega
          rw [hro.neg_one_pow, Even.neg_one_pow ⟨k, rfl⟩]
        · have hre : Even (r - (2 * k + 1)) := by rw [Nat.even_iff]; omega
          rw [hre.neg_one_pow, Odd.neg_one_pow ⟨k, rfl⟩, neg_neg]
      rw [hneg, mul_neg]
    have hsum : ∑ i ∈ range (r + 1), f i = - ∑ i ∈ range (r + 1), f i := by
      calc ∑ i ∈ range (r + 1), f i
          = ∑ i ∈ range (r + 1), f (r - i) := (Finset.sum_range_reflect f (r + 1)).symm
        _ = ∑ i ∈ range (r + 1), (- f i) := Finset.sum_congr rfl hsym
        _ = - ∑ i ∈ range (r + 1), f i := Finset.sum_neg_distrib f
    have h2 : (2 : ZMod p) * ∑ i ∈ range (r + 1), f i = 0 := by
      rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hsum
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro hz
      have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      have := Nat.le_of_dvd (by decide) h2d
      omega
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

-- 3. dropGt & take6S soundness
private lemma dropGt_eq_filter {m : ℕ} {L : List ℕ} (hsort : L.Pairwise (· > ·)) :
    dropGt m L = L.filter (fun p => decide (p ≤ m)) := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    have hps := List.pairwise_cons.mp hsort
    simp only [dropGt, List.filter_cons, natBle_eq]
    by_cases hpm : p ≤ m
    · simp only [hpm, decide_true, ↓reduceIte]
      congr 1
      symm
      apply List.filter_eq_self.mpr
      intro q hq
      exact decide_eq_true_eq.mpr (le_trans (le_of_lt (hps.1 q hq)) hpm)
    · simp only [hpm, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hps.2

private lemma dropGt_dropGt {m1 m2 : ℕ} (hle : m1 ≤ m2) {L : List ℕ}
    (hsort : L.Pairwise (· > ·)) :
    dropGt m1 (dropGt m2 L) = dropGt m1 L := by
  have h2 := dropGt_eq_filter (m := m2) hsort
  have hs2 : (dropGt m2 L).Pairwise (· > ·) := by rw [h2]; exact hsort.filter _
  rw [dropGt_eq_filter hs2, h2, dropGt_eq_filter hsort, List.filter_filter]
  apply List.filter_congr
  intro q _
  by_cases h1 : q ≤ m1
  · simp [h1, le_trans h1 hle]
  · simp [h1]

private lemma head_dropGt_eq_iff_prime {m : ℕ} (hm : m ≤ 827) :
    (match dropGt m primesDesc with | p :: _ => Nat.beq p m | [] => false) = true ↔ m.Prime := by
  have hdrop := dropGt_eq_filter (m := m) primesDesc_sorted
  have hdsort : (dropGt m primesDesc).Pairwise (· > ·) := by
    rw [hdrop]; exact primesDesc_sorted.filter _
  cases h : dropGt m primesDesc with
  | nil =>
    simp only [Bool.false_eq_true, false_iff]
    intro hmp
    have hmem : m ∈ dropGt m primesDesc := by
      rw [hdrop, List.mem_filter]
      exact ⟨mem_primesDesc_of_prime hmp hm, decide_eq_true_eq.mpr le_rfl⟩
    rw [h] at hmem; cases hmem
  | cons p ps =>
    simp only [Nat.beq_eq]
    constructor
    · rintro rfl
      have hmem : p ∈ primesDesc := by
        have : p ∈ dropGt p primesDesc := by rw [h]; simp
        rw [hdrop, List.mem_filter] at this
        exact this.1
      exact primesDesc_all_prime p hmem
    · intro hmp
      have hmem : m ∈ p :: ps := by
        rw [← h, hdrop, List.mem_filter]
        exact ⟨mem_primesDesc_of_prime hmp hm, decide_eq_true_eq.mpr le_rfl⟩
      have hple : p ≤ m := by
        have : p ∈ dropGt m primesDesc := by rw [h]; simp
        rw [hdrop, List.mem_filter, decide_eq_true_eq] at this
        exact this.2
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · rfl
      · rw [h] at hdsort
        have hgt := (List.pairwise_cons.mp hdsort).1 m htail
        omega

private lemma take6S_eq_take_filter {m n cnt : ℕ} {L : List ℕ} (hsort : L.Pairwise (· > ·)) :
    take6S m n (m / 2) (m - n) cnt L =
      (L.filter (fun p => decide (n < p ∧ (p ≤ m / 2 ∨ m - n < p)))).take cnt := by
  induction L generalizing cnt with
  | nil => cases cnt <;> rfl
  | cons p ps ih =>
    have hps := List.pairwise_cons.mp hsort
    cases cnt with
    | zero => rfl
    | succ c =>
      simp only [take6S, List.filter_cons, natBle_eq, natBlt_eq]
      by_cases hpn : p ≤ n
      · have hnp : ¬ (n < p) := by omega
        simp only [hpn, decide_true, ↓reduceIte, hnp, false_and, decide_false]
        have hempty : ps.filter (fun q => decide (n < q ∧ (q ≤ m / 2 ∨ m - n < q))) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro q hq
          have hqp : q < p := hps.1 q hq
          simp only [decide_eq_true_eq, not_and]; omega
        rw [hempty]; rfl
      · have hnp : n < p := by omega
        simp only [hpn, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hw : p ≤ m / 2 ∨ m - n < p
        · have hb : (decide (p ≤ m / 2) || decide (m - n < p)) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hw
          have hb2 : decide (n < p ∧ (p ≤ m / 2 ∨ m - n < p)) = true :=
            decide_eq_true_eq.mpr ⟨hnp, hw⟩
          simp only [hb, ↓reduceIte, hb2, List.take_succ_cons]
          congr 1
          exact ih hps.2
        · have hb : (decide (p ≤ m / 2) || decide (m - n < p)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
          have hb2 : decide (n < p ∧ (p ≤ m / 2 ∨ m - n < p)) = false :=
            decide_eq_false (by tauto)
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hb2]
          exact ih hps.2

private lemma mem_T_of_mem_take6S {m n p : ℕ} (hm : m ≤ 827)
    (hp : p ∈ take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) :
    let S := (range (m + 1)).filter fun q => q.Prime ∧ n < q ∧ (q ≤ m / 2 ∨ m - n < q)
    p ∈ S.filter fun q => (S.filter fun r => q < r).card < 6 := by
  intro S
  have hdrop : dropGt m primesDesc = primesDesc.filter (fun q => decide (q ≤ m)) :=
    dropGt_eq_filter primesDesc_sorted
  have hdsort : (dropGt m primesDesc).Pairwise (· > ·) := by
    rw [hdrop]; exact primesDesc_sorted.filter _
  rw [take6S_eq_take_filter hdsort] at hp
  set F := (dropGt m primesDesc).filter (fun q => decide (n < q ∧ (q ≤ m / 2 ∨ m - n < q)))
  have hFsort : F.Pairwise (· > ·) := hdsort.filter _
  have hmemF : p ∈ F := List.mem_of_mem_take hp
  have hS_eq : ∀ q, q ∈ S ↔ q ∈ F := by
    intro q
    simp only [S, F, mem_filter, mem_range, hdrop, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hqm, hqp, hqn, hqw⟩
      exact ⟨⟨mem_primesDesc_of_prime hqp (by omega), by omega⟩, hqn, hqw⟩
    · rintro ⟨⟨hqp, hqm⟩, hqn, hqw⟩
      exact ⟨by omega, primesDesc_all_prime q hqp, hqn, hqw⟩
  have hpS : p ∈ S := (hS_eq p).mpr hmemF
  rw [mem_filter]
  refine ⟨hpS, ?_⟩
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp
  have hidx6 : idx < 6 := by
    have := List.length_take_le 6 F
    omega
  have hidxF : idx < F.length := by
    have := List.length_take_le' 6 F
    omega
  have hgetF : F[idx]'hidxF = p := by
    rw [← hget, List.getElem_take]
  have hsub : S.filter (fun q => p < q) ⊆ (F.take idx).toFinset := by
    intro q hq
    rw [mem_filter] at hq
    have hqF : q ∈ F := (hS_eq q).mp hq.1
    obtain ⟨j, hjF, hjget⟩ := List.getElem_of_mem hqF
    have hjlt : j < idx := by
      by_contra hge
      have hge' : idx ≤ j := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hge' with rfl | hlt
      · rw [hgetF] at hjget; omega
      · have hgt := List.pairwise_iff_getElem.mp hFsort idx j hidxF hjF hlt
        rw [hgetF, hjget] at hgt; omega
    rw [List.mem_toFinset]
    rw [← hjget]
    have hjtake : j < (F.take idx).length := by
      rw [List.length_take]; omega
    rw [← List.getElem_take (h := hjtake)]
    exact List.getElem_mem hjtake
  calc (S.filter fun q => p < q).card
      ≤ (F.take idx).toFinset.card := Finset.card_le_card hsub
    _ ≤ (F.take idx).length := List.toFinset_card_le _
    _ ≤ idx := List.length_take_le _ _
    _ < 6 := hidx6

private lemma take6S_nodup {m n : ℕ} :
    (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)).Nodup := by
  have hdsort : (dropGt m primesDesc).Pairwise (· > ·) := by
    rw [dropGt_eq_filter primesDesc_sorted]; exact primesDesc_sorted.filter _
  rw [take6S_eq_take_filter hdsort]
  have htk : ((dropGt m primesDesc).filter (fun p => decide (n < p ∧ (p ≤ m / 2 ∨ m - n < p)))).take 6 |>.Pairwise (· > ·) :=
    (hdsort.filter _).take
  exact htk.imp (fun hgt => ne_of_gt hgt)

private lemma take6S_prime_and_gt {m n p : ℕ}
    (hp : p ∈ take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) :
    p.Prime ∧ n < p := by
  have hdrop := dropGt_eq_filter (m := m) primesDesc_sorted
  have hdsort : (dropGt m primesDesc).Pairwise (· > ·) := by
    rw [hdrop]; exact primesDesc_sorted.filter _
  rw [take6S_eq_take_filter hdsort] at hp
  have hmem := List.mem_of_mem_take hp
  rw [List.mem_filter, hdrop, List.mem_filter] at hmem
  simp only [decide_eq_true_eq] at hmem
  exact ⟨primesDesc_all_prime p hmem.1.1, hmem.2.1⟩

private lemma goalAt_of_good_sublist {a n l : ℕ} {U : List ℕ}
    (ha : 0 < a) (hm : 2 * n - 1 + n / a ≤ 827)
    (hnodup : U.Nodup)
    (hsub : ∀ p ∈ U, p ∈ take6S (2 * n - 1 + n / a) n ((2 * n - 1 + n / a) / 2)
      ((2 * n - 1 + n / a) - n) 6 (dropGt (2 * n - 1 + n / a) primesDesc))
    (hgood : ∀ p ∈ U, ¬ Bad a (2 * n - 1 + n / a) l p)
    (hprod : prodSuffices a n U.prod = true) :
    GoalAt a n l := by
  dsimp only [GoalAt]
  set m := 2 * n - 1 + n / a
  set S := (range (m + 1)).filter fun p => p.Prime ∧ n < p ∧ (p ≤ m / 2 ∨ m - n < p)
  set T := S.filter fun p => (S.filter fun q => p < q).card < 6
  have hle : (1 + a) ^ n ≤ U.prod * a ^ n := prodSuffices_sound ha hprod
  have hfin : U.prod = ∏ p ∈ U.toFinset, p := by
    simpa only [List.map_id, id_eq] using (List.prod_toFinset (f := id) hnodup).symm
  have hsubF : U.toFinset ⊆ T.filter (fun p => ¬ Bad a m l p) := by
    intro p hp
    rw [List.mem_toFinset] at hp
    rw [mem_filter]
    exact ⟨mem_T_of_mem_take6S hm (hsub p hp), hgood p hp⟩
  have hprod_le : ∏ p ∈ U.toFinset, p ≤ ∏ p ∈ T.filter (fun p => ¬ Bad a m l p), p := by
    apply Finset.prod_le_prod_of_subset_of_one_le' hsubF
    intro p hp _
    have hpS : p ∈ S := (mem_filter.mp (mem_filter.mp hp).1).1
    exact (mem_filter.mp hpS).2.1.one_le
  exact hle.trans (Nat.mul_le_mul_right _ (hfin ▸ hprod_le))

-- 4. buildBases & evalRowDirect soundness
private lemma buildBasesAux_spec (p r a rem i c ai : ℕ)
    (hi : 1 ≤ i) (hir : i + rem = r + 1)
    (hc : c = r.choose (i - 1)) (hai : ai = a ^ (i - 1) % p) :
    buildBasesAux p r a rem i c ai =
      (List.range rem).map (fun j => (r.choose (i + j) * a ^ (i + j)) % p) := by
  induction rem generalizing i c ai with
  | zero => rfl
  | succ rem ih =>
    simp only [buildBasesAux, withNat0_eq, natAdd_eq, natSub_eq, natMul_eq, natDiv_eq, natMod_eq,
      List.range_succ_eq_map, List.map_cons]
    have hmul : c * (r + 1 - i) = r.choose i * i := by
      rw [hc]
      have hch := Nat.choose_succ_right_eq r (i - 1)
      have h1 : i - 1 + 1 = i := by omega
      have h2 : r - (i - 1) = r + 1 - i := by omega
      rw [h1, h2] at hch
      exact hch.symm
    have hc' : c * (r + 1 - i) / i = r.choose i := by
      rw [hmul, Nat.mul_div_cancel _ (by omega)]
    have hai' : ai * a % p = a ^ i % p := by
      rw [hai, Nat.mod_mul_mod]
      have h1 : a ^ (i - 1) * a = a ^ i := by
        rw [← pow_succ]; congr 1; omega
      rw [h1]
    have hb' : (c * (r + 1 - i) / i) % p * (ai * a % p) % p = (r.choose i * a ^ i) % p := by
      rw [hc', hai', Nat.mod_mul_mod, Nat.mul_mod_mod]
    rw [hb']
    congr 1
    rw [ih (i + 1) (c * (r + 1 - i) / i) (ai * a % p) (by omega) (by omega)
      (by rw [hc']; rfl) (by rw [hai']; rfl), List.map_map]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    rw [show i + 1 + j = i + j.succ by omega]

private lemma buildBases_spec {p : ℕ} (hp : 1 < p) (r a : ℕ) :
    buildBases p r a = (List.range r).map (fun j => (r.choose (j + 1) * a ^ (j + 1)) % p) := by
  have h := buildBasesAux_spec p r a r 1 1 1 (by omega) (by omega) (by simp)
    (by simp [Nat.mod_eq_of_lt hp])
  rw [buildBases, h]
  apply List.map_congr_left
  intro j _
  rw [Nat.add_comm 1 j]

private lemma list_sum_map_range (f : ℕ → ℕ) (r : ℕ) :
    ((List.range r).map f).sum = ∑ j ∈ range r, f j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

private lemma evalRowDirectGo_eq (p l : ℕ) (bs : List ℕ) (acc : ℕ) :
    evalRowDirectGo p l bs acc = (acc + (bs.map (fun b => b ^ l % p)).sum) % p := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    simp only [evalRowDirectGo, withNat0_eq, List.map_cons, List.sum_cons]
    change evalRowDirectGo p l rest (acc + b ^ l % p) = _
    rw [ih (acc + b ^ l % p), Nat.add_assoc]

private lemma evalRowDirect_spec {p : ℕ} (hp : 1 < p) (r a l : ℕ) :
    evalRowDirect p r a l = (∑ i ∈ range (r + 1), (r.choose i * a ^ i) ^ l) % p := by
  unfold evalRowDirect
  rw [evalRowDirectGo_eq, buildBases_spec hp, List.map_map, list_sum_map_range]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow, add_comm _ 1, Function.comp_apply]
  rw [Nat.add_mod, Nat.add_mod 1]
  congr 1; congr 1
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.mod_mod, ← Nat.pow_mod, Nat.add_comm 1 j]

-- 5. checkFallbackOne soundness
private lemma checkFallbackGo_sound {a n m l : ℕ}
    (ha : 0 < a) (hm_eq : m = 2 * n - 1 + n / a) (hm : m ≤ 827) (hn2 : 2 ≤ n)
    (ps U : List ℕ)
    (hUnodup : U.Nodup) (hpsnodup : ps.Nodup) (hdisj : ∀ p ∈ U, p ∉ ps)
    (hUsub : ∀ p ∈ U, p ∈ take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc))
    (hpssub : ∀ p ∈ ps, p ∈ take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc))
    (hUgood : ∀ p ∈ U, ¬ Bad a m l p)
    (h : checkFallbackGo a n m l ps U.prod = true) :
    GoalAt a n l := by
  induction ps generalizing U with
  | nil => simp [checkFallbackGo] at h
  | cons p rest ih =>
    simp only [checkFallbackGo, withNat0_eq, natBeq_eq] at h
    have hps_nd := List.nodup_cons.mp hpsnodup
    have hp_mem : p ∈ take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc) := hpssub p (by simp)
    have ⟨hp_prime, hp_gt⟩ := take6S_prime_and_gt hp_mem
    have hrest_sub : ∀ q ∈ rest, q ∈ take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc) :=
      fun q hq => hpssub q (by simp [hq])
    have hdisj_rest : ∀ q ∈ U, q ∉ rest := fun q hq hqr => hdisj q hq (by simp [hqr])
    by_cases hok : (decide (m % p = 0) || !decide (evalRowDirect p (m % p) a l = 0)) = true
    · change (if (decide (m % p = 0) || !decide (evalRowDirect p (m % p) a l = 0)) = true then
        if prodSuffices a n (U.prod * p) = true then true
        else checkFallbackGo a n m l rest (U.prod * p)
        else checkFallbackGo a n m l rest U.prod) = true at h
      simp only [hok, ↓reduceIte] at h
      have hp_good : ¬ Bad a m l p := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not] at hok
        rcases hok with h0 | hne
        · exact not_bad_of_mod_zero hp_prime h0
        · rw [evalRowDirect_spec hp_prime.one_lt] at hne
          exact not_bad_of_sum_ne_zero hp_prime (by omega) hne
      have hp_not_U : p ∉ U := fun hpU => hdisj p hpU (by simp)
      have hU'nd : (p :: U).Nodup := List.nodup_cons.mpr ⟨hp_not_U, hUnodup⟩
      have hU'prod : (p :: U).prod = U.prod * p := by rw [List.prod_cons, mul_comm]
      have hU'sub : ∀ q ∈ p :: U, q ∈ take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqU
        · exact hp_mem
        · exact hUsub q hqU
      have hU'good : ∀ q ∈ p :: U, ¬ Bad a m l q := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqU
        · exact hp_good
        · exact hUgood q hqU
      by_cases hsuf : prodSuffices a n (U.prod * p) = true
      · rw [← hU'prod] at hsuf
        subst hm_eq
        exact goalAt_of_good_sublist ha hm hU'nd hU'sub hU'good hsuf
      · have hsuff := Bool.eq_false_iff.mpr hsuf
        simp only [hsuff, Bool.false_eq_true, ↓reduceIte] at h
        rw [← hU'prod] at h
        exact ih (p :: U) hU'nd hps_nd.2
          (fun q hq hqr => by
            rcases List.mem_cons.mp hq with rfl | hqU
            · exact hps_nd.1 hqr
            · exact hdisj_rest q hqU hqr)
          hU'sub hrest_sub hU'good h
    · change (if (decide (m % p = 0) || !decide (evalRowDirect p (m % p) a l = 0)) = true then
        if prodSuffices a n (U.prod * p) = true then true
        else checkFallbackGo a n m l rest (U.prod * p)
        else checkFallbackGo a n m l rest U.prod) = true at h
      have hokf := Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.false_eq_true, ↓reduceIte] at h
      exact ih U hUnodup hps_nd.2 hdisj_rest hUsub hrest_sub hUgood h

private lemma checkFallbackOne_sound {a n m l : ℕ}
    (ha : 0 < a) (hm_eq : m = 2 * n - 1 + n / a) (hm : m ≤ 827) (hn2 : 2 ≤ n)
    (h : checkFallbackOne a n m l (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) = true) :
    GoalAt a n l :=
  checkFallbackGo_sound ha hm_eq hm hn2 _ [] List.nodup_nil take6S_nodup
    (by simp) (by simp) (fun _ hp => hp) (by simp) h

-- 6. loopR1 soundness
private lemma not_bad_of_r1 {a m l p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : m % p = 1) (hne : a ^ l % p ≠ p - 1) : ¬ Bad a m l p := by
  apply not_bad_of_sum_ne_zero hp hp2
  rw [hr]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, pow_zero, mul_one, one_pow, Nat.choose_self, pow_one, one_mul]
  intro h0
  have hlt : a ^ l % p < p := Nat.mod_lt _ hp.pos
  have h1 : (1 + a ^ l % p) % p = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h0
  have h2 : 1 + a ^ l % p ≤ p := by omega
  rcases eq_or_lt_of_le h2 with heq | hlt2
  · exact hne (by omega)
  · rw [Nat.mod_eq_of_lt hlt2] at h1; omega

private lemma step8R1_sound {p a l : ℕ}
    (h : step8R1 p (p - 1) (a % p) (a ^ l % p) ≠ 0) :
    (∀ j < 8, a ^ (l + j) % p ≠ p - 1) ∧
    step8R1 p (p - 1) (a % p) (a ^ l % p) = a ^ (l + 8) % p := by
  have step_eq : ∀ k, (a ^ k % p * (a % p)) % p = a ^ (k + 1) % p := by
    intro k; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, pow_succ]
  unfold step8R1 at h ⊢
  simp only [withNat0_eq, natBeq_eq] at h ⊢
  change (if decide (a ^ l % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p * (a % p) % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p * (a % p) % p * (a % p) % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p = p - 1) = true then 0 else
    a ^ l % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p) ≠ 0 at h
  change _ ∧ (if decide (a ^ l % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p * (a % p) % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p * (a % p) % p * (a % p) % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p = p - 1) = true then 0 else
    if decide (a ^ l % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p = p - 1) = true then 0 else
    a ^ l % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p * (a % p) % p) = _
  simp only [step_eq, decide_eq_true_eq] at h ⊢
  split_ifs at h ⊢ with h0 h1 h2 h3 h4 h5 h6 h7
  all_goals try contradiction
  refine ⟨fun j hj => ?_, ?_⟩
  · interval_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
  · rw [show l + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = l + 8 by omega]

private lemma loopR1Slow_sound {a n m p : ℕ} (ha : 0 < a) (hm_eq : m = 2 * n - 1 + n / a)
    (hm : m ≤ 827) (hn2 : 2 ≤ n) (hp : p.Prime) (hp2 : 2 < p) (hr : m % p = 1)
    (k l : ℕ)
    (h : (loopR1Slow a n m p (p - 1) (a % p)
      (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) k l (a ^ l % p)).1 = true) :
    (∀ j < k, ¬ Bad a m (l + j) p ∨ GoalAt a n (l + j)) ∧
    (loopR1Slow a n m p (p - 1) (a % p)
      (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) k l (a ^ l % p)).2 = a ^ (l + k) % p := by
  set ts := take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)
  induction k generalizing l with
  | zero => simp [loopR1Slow]
  | succ k ih =>
    simp only [loopR1Slow, withNat0_eq, natBeq_eq] at h ⊢
    change (if (if decide (a ^ l % p = p - 1) = true then checkFallbackOne a n m l ts else true) = true then
      loopR1Slow a n m p (p - 1) (a % p) ts k (l + 1) (a ^ l % p * (a % p) % p) else (false, 0)).1 = true at h
    change _ ∧ (if (if decide (a ^ l % p = p - 1) = true then checkFallbackOne a n m l ts else true) = true then
      loopR1Slow a n m p (p - 1) (a % p) ts k (l + 1) (a ^ l % p * (a % p) % p) else (false, 0)).2 = _
    have hstep : a ^ l % p * (a % p) % p = a ^ (l + 1) % p := by
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, pow_succ]
    rw [hstep] at h ⊢
    by_cases hhit : a ^ l % p = p - 1
    · simp only [hhit, decide_true, ↓reduceIte] at h ⊢
      by_cases hfb : checkFallbackOne a n m l ts = true
      · simp only [hfb, ↓reduceIte] at h ⊢
        obtain ⟨ih1, ih2⟩ := ih (l + 1) h
        refine ⟨fun j hj => ?_, ?_⟩
        · cases j with
          | zero => right; exact checkFallbackOne_sound ha hm_eq hm hn2 hfb
          | succ j =>
            have := ih1 j (by omega)
            rwa [show l + 1 + j = l + (j + 1) by omega] at this
        · rw [ih2, show l + 1 + k = l + (k + 1) by omega]
      · have hfbf := Bool.eq_false_iff.mpr hfb
        simp only [hfbf, Bool.false_eq_true, ↓reduceIte] at h
    · simp only [hhit, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨ih1, ih2⟩ := ih (l + 1) h
      refine ⟨fun j hj => ?_, ?_⟩
      · cases j with
        | zero => left; exact not_bad_of_r1 hp hp2 hr hhit
        | succ j =>
          have := ih1 j (by omega)
          rwa [show l + 1 + j = l + (j + 1) by omega] at this
      · rw [ih2, show l + 1 + k = l + (k + 1) by omega]

private lemma loopR1_sound {a n m p : ℕ} (ha : 0 < a) (hm_eq : m = 2 * n - 1 + n / a)
    (hm : m ≤ 827) (hn2 : 2 ≤ n) (hp : p.Prime) (hp2 : 2 < p) (hr : m % p = 1)
    (tail blks l : ℕ)
    (h : loopR1 a n m p (p - 1) (a % p)
      (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) tail blks l (a ^ l % p) = true) :
    ∀ j < blks * 8 + tail, ¬ Bad a m (l + j) p ∨ GoalAt a n (l + j) := by
  set ts := take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)
  induction blks generalizing l with
  | zero =>
    simp only [loopR1, zero_mul, zero_add] at h ⊢
    exact (loopR1Slow_sound ha hm_eq hm hn2 hp hp2 hr tail l h).1
  | succ blks ih =>
    simp only [loopR1, withNat0_eq] at h
    cases hs : step8R1 p (p - 1) (a % p) (a ^ l % p) with
    | zero =>
      rw [hs] at h
      cases hslow : loopR1Slow a n m p (p - 1) (a % p) ts 8 l (a ^ l % p) with
      | mk ok t8 =>
        rw [hslow] at h
        cases ok with
        | false => simp at h
        | true =>
          have hslow1 : (loopR1Slow a n m p (p - 1) (a % p) ts 8 l (a ^ l % p)).1 = true := by
            rw [hslow]
          obtain ⟨h8, ht8⟩ := loopR1Slow_sound ha hm_eq hm hn2 hp hp2 hr 8 l hslow1
          rw [hslow] at ht8; dsimp only at ht8
          rw [ht8] at h
          have hrest := ih (l + 8) h
          intro j hj
          by_cases hj8 : j < 8
          · exact h8 j hj8
          · have := hrest (j - 8) (by omega)
            rwa [show l + 8 + (j - 8) = l + j by omega] at this
    | succ v =>
      rw [hs] at h
      change loopR1 a n m p (p - 1) (a % p) ts tail blks (l + 8) (v + 1) = true at h
      have hne : step8R1 p (p - 1) (a % p) (a ^ l % p) ≠ 0 := by rw [hs]; omega
      obtain ⟨h8, ha8⟩ := step8R1_sound hne
      rw [hs] at ha8
      rw [ha8] at h
      have hrest := ih (l + 8) h
      intro j hj
      by_cases hj8 : j < 8
      · left; exact not_bad_of_r1 hp hp2 hr (h8 j hj8)
      · have := hrest (j - 8) (by omega)
        rwa [show l + 8 + (j - 8) = l + j by omega] at this

-- 7. Carry-free GMP dot product soundness
private def foldBE (init : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x => acc * B + x) init

private def packBEList (xs : List ℕ) : ℕ := foldBE 0 xs

private lemma foldBE_cons (init x : ℕ) (xs : List ℕ) :
    foldBE init (x :: xs) = foldBE (init * B + x) xs := rfl

private lemma foldBE_eq_mul_add (init : ℕ) (xs : List ℕ) :
    foldBE init xs = init * B ^ xs.length + packBEList xs := by
  induction xs generalizing init with
  | nil => simp [foldBE, packBEList]
  | cons x xs ih =>
    rw [foldBE_cons, packBEList, foldBE_cons, zero_mul, zero_add, ih (init * B + x), ih x]
    simp only [List.length_cons, pow_succ']
    ring

private lemma packBEList_eq_sum (xs : List ℕ) :
    packBEList xs = ∑ i ∈ range xs.length, xs.getD i 0 * B ^ (xs.length - 1 - i) := by
  induction xs with
  | nil => simp [packBEList, foldBE]
  | cons x xs ih =>
    rw [packBEList, foldBE_cons, zero_mul, zero_add, foldBE_eq_mul_add, ih]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, List.getD_cons_zero, List.getD_cons_succ, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2; omega

private lemma packBEList_reverse_eq_sum (xs : List ℕ) :
    packBEList xs.reverse = ∑ i ∈ range xs.length, xs.getD i 0 * B ^ i := by
  rw [packBEList_eq_sum, List.length_reverse]
  rw [← Finset.sum_range_reflect (fun i => xs.getD i 0 * B ^ i) xs.length]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i < xs.length := mem_range.mp hi
  have hlt2 : xs.length - 1 - i < xs.length := by omega
  congr 1
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hlt),
      List.getElem?_eq_getElem hlt2, List.getElem_reverse]

private lemma sum_geom_B (m : ℕ) : (∑ s ∈ range m, (B - 1) * B ^ s) + 1 = B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih]
    have hB : 1 ≤ B := by decide
    have hBm : B ^ m ≤ B * B ^ m := Nat.le_mul_of_pos_left _ (by decide)
    rw [pow_succ', Nat.mul_sub_right_distrib, one_mul]
    omega

private lemma packBE_mul_packLE_dot {xs ys : List ℕ} {p : ℕ}
    (hlen : xs.length = ys.length) (hne : 0 < xs.length)
    (hx : ∀ x ∈ xs, x < p) (hy : ∀ y ∈ ys, y < p)
    (hB : xs.length * p * p < B) :
    (packBEList xs.reverse * packBEList ys / B ^ (xs.length - 1)) % B =
      ∑ i ∈ range xs.length, xs.getD i 0 * ys.getD i 0 := by
  set r := xs.length
  set x : ℕ → ℕ := fun i => xs.getD i 0
  set y : ℕ → ℕ := fun j => ys.getD j 0
  have hx_lt : ∀ i < r, x i < p := by
    intro i hi
    have : xs[i]'hi ∈ xs := List.getElem_mem hi
    simpa [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hx _ this
  have hy_lt : ∀ j < r, y j < p := by
    intro j hj
    have hj' : j < ys.length := hlen ▸ hj
    have : ys[j]'hj' ∈ ys := List.getElem_mem hj'
    simpa [y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] using hy _ this
  have hprod : packBEList xs.reverse * packBEList ys =
      ∑ i ∈ range r, ∑ j ∈ range r, (x i * y j) * B ^ (i + (r - 1 - j)) := by
    rw [packBEList_reverse_eq_sum, packBEList_eq_sum, hlen.symm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]; ring
  rw [hprod]
  let low : ℕ := ∑ i ∈ range r, ∑ j ∈ (range r).filter (fun j => i < j), (x i * y j) * B ^ (i + (r - 1 - j))
  let mid : ℕ := ∑ i ∈ range r, x i * y i
  let high : ℕ := ∑ i ∈ range r, ∑ j ∈ (range r).filter (fun j => j < i), (x i * y j) * B ^ (i - 1 - j)
  have hsplit : ∑ i ∈ range r, ∑ j ∈ range r, (x i * y j) * B ^ (i + (r - 1 - j)) =
      low + (mid + high * B) * B ^ (r - 1) := by
    have hinner : ∀ i ∈ range r,
        ∑ j ∈ range r, (x i * y j) * B ^ (i + (r - 1 - j)) =
          (∑ j ∈ (range r).filter (fun j => i < j), (x i * y j) * B ^ (i + (r - 1 - j))) +
          (x i * y i) * B ^ (r - 1) +
          (∑ j ∈ (range r).filter (fun j => j < i), (x i * y j) * B ^ (i - 1 - j)) * B * B ^ (r - 1) := by
      intro i hi
      have hir : i < r := mem_range.mp hi
      have h1 := (Finset.sum_filter_add_sum_filter_not (range r) (fun j => i < j)
        (fun j => (x i * y j) * B ^ (i + (r - 1 - j)))).symm
      rw [h1]
      have h2 := (Finset.sum_filter_add_sum_filter_not ((range r).filter (fun j => ¬ i < j))
        (fun j => j = i) (fun j => (x i * y j) * B ^ (i + (r - 1 - j)))).symm
      rw [h2, add_assoc]
      congr 1
      have hfilt_eq : ((range r).filter (fun j => ¬ i < j)).filter (fun j => j = i) = {i} := by
        ext j; simp only [mem_filter, mem_range, mem_singleton]; omega
      have hfilt_lt : ((range r).filter (fun j => ¬ i < j)).filter (fun j => ¬ j = i) =
          (range r).filter (fun j => j < i) := by
        ext j; simp only [mem_filter, mem_range]; omega
      rw [hfilt_eq, hfilt_lt, Finset.sum_singleton, show i + (r - 1 - i) = r - 1 by omega]
      congr 1
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j < i := (mem_filter.mp hj).2
      have hjr : j < r := mem_range.mp (mem_filter.mp hj).1
      have hpow : B ^ (i + (r - 1 - j)) = B ^ (i - 1 - j) * B * B ^ (r - 1) := by
        rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, add_assoc, ← add_mul]
  rw [hsplit]
  have hmid_lt : mid < B := by
    calc mid = ∑ i ∈ range r, x i * y i := rfl
      _ ≤ ∑ i ∈ range r, (p * p) := by
          apply Finset.sum_le_sum
          intro i hi
          have hir := mem_range.mp hi
          exact le_of_lt (Nat.mul_lt_mul'' (hx_lt i hir) (hy_lt i hir))
      _ = r * (p * p) := by simp
      _ < B := by rwa [← mul_assoc]
  have hlow_lt : low < B ^ (r - 1) := by
    have hlow_le : low ≤ ∑ s ∈ range (r - 1), (B - 1) * B ^ s := by
      have hbound : low ≤ ∑ i ∈ range r, ∑ j ∈ (range r).filter (fun j => i < j),
          (p * p) * B ^ (i + (r - 1 - j)) := by
        apply Finset.sum_le_sum; intro i hi
        apply Finset.sum_le_sum; intro j hj
        have hir := mem_range.mp hi
        have hjr := mem_range.mp (mem_filter.mp hj).1
        exact Nat.mul_le_mul_right _ (le_of_lt (Nat.mul_lt_mul'' (hx_lt i hir) (hy_lt j hjr)))
      refine hbound.trans ?_
      have hstep : ∀ i ∈ range r,
          ∑ j ∈ (range r).filter (fun j => i < j), (p * p) * B ^ (i + (r - 1 - j)) ≤
            ∑ s ∈ range (r - 1), (p * p) * B ^ s := by
        intro i hi
        have hir := mem_range.mp hi
        let φ : ℕ → ℕ := fun j => i + (r - 1 - j)
        have hinj : Set.InjOn φ (((range r).filter (fun j => i < j)) : Set ℕ) := by
          intro j1 hj1 j2 hj2 heq
          simp only [mem_coe, mem_filter, mem_range] at hj1 hj2
          dsimp only [φ] at heq; omega
        have himg : ((range r).filter (fun j => i < j)).image φ ⊆ range (r - 1) := by
          intro s hs
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hs
          rw [mem_filter, mem_range] at hj
          rw [mem_range]; dsimp only [φ]; omega
        rw [← Finset.sum_image (f := fun s => (p * p) * B ^ s) hinj]
        exact Finset.sum_le_sum_of_subset himg
      calc ∑ i ∈ range r, ∑ j ∈ (range r).filter (fun j => i < j), (p * p) * B ^ (i + (r - 1 - j))
          ≤ ∑ i ∈ range r, ∑ s ∈ range (r - 1), (p * p) * B ^ s := Finset.sum_le_sum hstep
        _ = r * ∑ s ∈ range (r - 1), (p * p) * B ^ s := by simp
        _ = ∑ s ∈ range (r - 1), (r * (p * p)) * B ^ s := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
        _ ≤ ∑ s ∈ range (r - 1), (B - 1) * B ^ s := by
            apply Finset.sum_le_sum; intro s _
            apply Nat.mul_le_mul_right
            have : r * (p * p) < B := by rwa [← mul_assoc]
            omega
    have hg := sum_geom_B (r - 1)
    omega
  have hBpos : 0 < B ^ (r - 1) := by unfold B; positivity
  rw [Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hlow_lt, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid_lt]

-- 8. buildC20Aux, buildT10Aux, buildT20Aux specs
private lemma pow_mod_mul_mod (p b i j : ℕ) :
    ((b ^ i % p) * (b ^ j % p)) % p = b ^ (i + j) % p := by
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, pow_add]

private lemma buildC20Aux_spec {p : ℕ} (hp : 1 < p) (bs : List ℕ)
    (hbs : ∀ b ∈ bs, b < p) (lo hi : V10) (revPairs : List (ℕ × ℕ)) :
    let res := buildC20Aux p bs lo hi revPairs
    v10ToList res.1 ++ v10ToList res.2.1 =
      (List.range 20).map (fun j =>
        foldBE ((v10ToList lo ++ v10ToList hi).getD j 0) (bs.map (fun b => b ^ j % p))) ∧
    res.2.2 = (bs.map (fun b => (b ^ 4 % p, b ^ 20 % p))).reverse ++ revPairs := by
  induction bs generalizing lo hi revPairs with
  | nil =>
    cases lo; cases hi
    exact ⟨rfl, rfl⟩
  | cons b rest ih =>
    cases lo with | mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 =>
    cases hi with | mk d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 =>
    have hb : b < p := hbs b (by simp)
    have hrest : ∀ x ∈ rest, x < p := fun x hx => hbs x (by simp [hx])
    have hb1 : b = b ^ 1 % p := by rw [pow_one, Nat.mod_eq_of_lt hb]
    have hb0 : 1 = b ^ 0 % p := by rw [pow_zero, Nat.mod_eq_of_lt hp]
    have hmul : ∀ i j, (b ^ i % p) * (b ^ j % p) % p = b ^ (i + j) % p := pow_mod_mul_mod p b
    have hb2 : b * b % p = b ^ 2 % p := by rw [← sq]
    have hb3 : (b * b % p) * b % p = b ^ 3 % p := by rw [Nat.mod_mul_mod]; congr 1; ring
    have hb4 : (b * b % p) * (b * b % p) % p = b ^ 4 % p := by rw [hb2, hmul 2 2]
    have hb5 : b ^ 4 % p * b % p = b ^ 5 % p := by rw [Nat.mod_mul_mod, ← pow_succ]
    have hb6 : b ^ 4 % p * (b ^ 2 % p) % p = b ^ 6 % p := hmul 4 2
    have hb7 : b ^ 4 % p * (b ^ 3 % p) % p = b ^ 7 % p := hmul 4 3
    have hb8 : b ^ 4 % p * (b ^ 4 % p) % p = b ^ 8 % p := hmul 4 4
    have hb9 : b ^ 5 % p * (b ^ 4 % p) % p = b ^ 9 % p := hmul 5 4
    have hb10 : b ^ 5 % p * (b ^ 5 % p) % p = b ^ 10 % p := hmul 5 5
    have hb20 : b ^ 10 % p * (b ^ 10 % p) % p = b ^ 20 % p := hmul 10 10
    have hstep := ih hrest
      ⟨c0 * B + 1, c1 * B + b, c2 * B + b ^ 2 % p, c3 * B + b ^ 3 % p, c4 * B + b ^ 4 % p,
       c5 * B + b ^ 5 % p, c6 * B + b ^ 6 % p, c7 * B + b ^ 7 % p, c8 * B + b ^ 8 % p, c9 * B + b ^ 9 % p⟩
      ⟨d0 * B + b ^ 10 % p, d1 * B + b ^ 11 % p, d2 * B + b ^ 12 % p, d3 * B + b ^ 13 % p, d4 * B + b ^ 14 % p,
       d5 * B + b ^ 15 % p, d6 * B + b ^ 16 % p, d7 * B + b ^ 17 % p, d8 * B + b ^ 18 % p, d9 * B + b ^ 19 % p⟩
      ((b ^ 4 % p, b ^ 20 % p) :: revPairs)
    -- Rewrite buildC20Aux body to match hstep
    have heq_call : buildC20Aux p (b :: rest)
        ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9⟩ ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9⟩ revPairs =
      buildC20Aux p rest
        ⟨c0 * B + 1, c1 * B + b, c2 * B + b ^ 2 % p, c3 * B + b ^ 3 % p, c4 * B + b ^ 4 % p,
         c5 * B + b ^ 5 % p, c6 * B + b ^ 6 % p, c7 * B + b ^ 7 % p, c8 * B + b ^ 8 % p, c9 * B + b ^ 9 % p⟩
        ⟨d0 * B + b ^ 10 % p, d1 * B + b ^ 11 % p, d2 * B + b ^ 12 % p, d3 * B + b ^ 13 % p, d4 * B + b ^ 14 % p,
         d5 * B + b ^ 15 % p, d6 * B + b ^ 16 % p, d7 * B + b ^ 17 % p, d8 * B + b ^ 18 % p, d9 * B + b ^ 19 % p⟩
        ((b ^ 4 % p, b ^ 20 % p) :: revPairs) := by
      simp only [buildC20Aux, withNat0_eq]
      change buildC20Aux p rest
        ⟨c0 * B + 1, c1 * B + b, c2 * B + (b * b % p), c3 * B + ((b * b % p) * b % p),
         c4 * B + ((b * b % p) * (b * b % p) % p), c5 * B + (((b * b % p) * (b * b % p) % p) * b % p),
         c6 * B + (((b * b % p) * (b * b % p) % p) * (b * b % p) % p),
         c7 * B + (((b * b % p) * (b * b % p) % p) * ((b * b % p) * b % p) % p),
         c8 * B + (((b * b % p) * (b * b % p) % p) * ((b * b % p) * (b * b % p) % p) % p),
         c9 * B + ((((b * b % p) * (b * b % p) % p) * b % p) * ((b * b % p) * (b * b % p) % p) % p)⟩
        ⟨d0 * B + ((((b * b % p) * (b * b % p) % p) * b % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p),
         d1 * B + (((((b * b % p) * (b * b % p) % p) * b % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p) * b % p),
         d2 * B + (((((b * b % p) * (b * b % p) % p) * b % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p) * (b * b % p) % p),
         d3 * B + (((((b * b % p) * (b * b % p) % p) * b % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p) * ((b * b % p) * b % p) % p),
         d4 * B + (((((b * b % p) * (b * b % p) % p) * b % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p) * ((b * b % p) * (b * b % p) % p) % p),
         d5 * B + (((((b * b % p) * (b * b % p) % p) * b % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p),
         d6 * B + (((((b * b % p) * (b * b % p) % p) * b % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p) * (((b * b % p) * (b * b % p) % p) * (b * b % p) % p) % p),
         d7 * B + (((((b * b % p) * (b * b % p) % p) * b % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p) * (((b * b % p) * (b * b % p) % p) * ((b * b % p) * b % p) % p) % p),
         d8 * B + (((((b * b % p) * (b * b % p) % p) * b % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p) * (((b * b % p) * (b * b % p) % p) * ((b * b % p) * (b * b % p) % p) % p) % p),
         d9 * B + (((((b * b % p) * (b * b % p) % p) * b % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p) * ((((b * b % p) * (b * b % p) % p) * b % p) * ((b * b % p) * (b * b % p) % p) % p) % p)⟩
        (((b * b % p) * (b * b % p) % p,
          (((((b * b % p) * (b * b % p) % p) * b % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p) *
           ((((b * b % p) * (b * b % p) % p) * b % p) * (((b * b % p) * (b * b % p) % p) * b % p) % p) % p)) :: revPairs) = _
      rw [hb4, hb3, hb2, hb5, hb6, hb7, hb8, hb9, hb10, hb20]
      have h11 : b ^ 10 % p * b % p = b ^ 11 % p := by rw [Nat.mod_mul_mod, ← pow_succ]
      rw [h11, hmul 10 2, hmul 10 3, hmul 10 4, hmul 10 5, hmul 10 6, hmul 10 7, hmul 10 8, hmul 10 9]
    rw [heq_call]
    refine ⟨?_, ?_⟩
    · rw [hstep.1]
      apply List.map_congr_left
      intro j hj
      have hj20 : j < 20 := List.mem_range.mp hj
      rw [List.map_cons, foldBE_cons]
      interval_cases j <;> simp only [v10ToList, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, ← hb0, ← hb1]
    · rw [hstep.2, List.map_cons, List.reverse_cons, List.append_assoc]
      rfl

private lemma buildT10Aux_spec {p : ℕ} (ps : List (ℕ × ℕ))
    (hps : ∀ q ∈ ps, q.1 < p) (lo : V10) :
    v10ToList (buildT10Aux p ps lo) =
      (List.range 10).map (fun g =>
        foldBE ((v10ToList lo).getD g 0) (ps.map (fun q => (q.1 * q.2 ^ g) % p))) := by
  induction ps generalizing lo with
  | nil =>
    cases lo; rfl
  | cons q rest ih =>
    rcases q with ⟨t0, s⟩
    cases lo with | mk u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 =>
    have ht0 : t0 < p := hps (t0, s) (by simp)
    have hrest : ∀ x ∈ rest, x.1 < p := fun x hx => hps x (by simp [hx])
    have ht0_eq : t0 = (t0 * s ^ 0) % p := by simp [Nat.mod_eq_of_lt ht0]
    have hstep_t : ∀ k, (t0 * s ^ k % p) * s % p = t0 * s ^ (k + 1) % p := by
      intro k; rw [Nat.mod_mul_mod, mul_assoc, ← pow_succ]
    have hstep := ih hrest
      ⟨u0 * B + t0, u1 * B + t0 * s ^ 1 % p, u2 * B + t0 * s ^ 2 % p, u3 * B + t0 * s ^ 3 % p,
       u4 * B + t0 * s ^ 4 % p, u5 * B + t0 * s ^ 5 % p, u6 * B + t0 * s ^ 6 % p, u7 * B + t0 * s ^ 7 % p,
       u8 * B + t0 * s ^ 8 % p, u9 * B + t0 * s ^ 9 % p⟩
    have heq_call : buildT10Aux p ((t0, s) :: rest) ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9⟩ =
      buildT10Aux p rest
        ⟨u0 * B + t0, u1 * B + t0 * s ^ 1 % p, u2 * B + t0 * s ^ 2 % p, u3 * B + t0 * s ^ 3 % p,
         u4 * B + t0 * s ^ 4 % p, u5 * B + t0 * s ^ 5 % p, u6 * B + t0 * s ^ 6 % p, u7 * B + t0 * s ^ 7 % p,
         u8 * B + t0 * s ^ 8 % p, u9 * B + t0 * s ^ 9 % p⟩ := by
      simp only [buildT10Aux, withNat0_eq]
      change buildT10Aux p rest
        ⟨u0 * B + t0,
         u1 * B + (t0 * s % p),
         u2 * B + ((t0 * s % p) * s % p),
         u3 * B + (((t0 * s % p) * s % p) * s % p),
         u4 * B + ((((t0 * s % p) * s % p) * s % p) * s % p),
         u5 * B + (((((t0 * s % p) * s % p) * s % p) * s % p) * s % p),
         u6 * B + ((((((t0 * s % p) * s % p) * s % p) * s % p) * s % p) * s % p),
         u7 * B + (((((((t0 * s % p) * s % p) * s % p) * s % p) * s % p) * s % p) * s % p),
         u8 * B + ((((((((t0 * s % p) * s % p) * s % p) * s % p) * s % p) * s % p) * s % p) * s % p),
         u9 * B + (((((((((t0 * s % p) * s % p) * s % p) * s % p) * s % p) * s % p) * s % p) * s % p) * s % p)⟩ = _
      have h1 : t0 * s % p = t0 * s ^ 1 % p := by simp
      rw [h1, hstep_t 1, hstep_t 2, hstep_t 3, hstep_t 4, hstep_t 5, hstep_t 6, hstep_t 7, hstep_t 8]
    rw [heq_call, hstep]
    apply List.map_congr_left
    intro g hg
    have hg10 : g < 10 := List.mem_range.mp hg
    rw [List.map_cons, foldBE_cons]
    interval_cases g <;> simp only [v10ToList, List.getD_cons_zero, List.getD_cons_succ, ← ht0_eq]

private lemma buildT20Aux_spec {p : ℕ} (ps : List (ℕ × ℕ))
    (hps : ∀ q ∈ ps, q.1 < p) (lo hi : V10) :
    let res := buildT20Aux p ps lo hi
    v10ToList res.1 ++ v10ToList res.2 =
      (List.range 20).map (fun g =>
        foldBE ((v10ToList lo ++ v10ToList hi).getD g 0) (ps.map (fun q => (q.1 * q.2 ^ g) % p))) := by
  induction ps generalizing lo hi with
  | nil =>
    cases lo; cases hi; rfl
  | cons q rest ih =>
    rcases q with ⟨t0, s⟩
    cases lo with | mk u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 =>
    cases hi with | mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 =>
    have ht0 : t0 < p := hps (t0, s) (by simp)
    have hrest : ∀ x ∈ rest, x.1 < p := fun x hx => hps x (by simp [hx])
    have ht0_eq : t0 = (t0 * s ^ 0) % p := by simp [Nat.mod_eq_of_lt ht0]
    have hs2 : s * s % p = s ^ 2 % p := by rw [← sq]
    have hs3 : s ^ 2 % p * s % p = s ^ 3 % p := by rw [Nat.mod_mul_mod, ← pow_succ]
    have hs4 : s ^ 2 % p * (s ^ 2 % p) % p = s ^ 4 % p := pow_mod_mul_mod p s 2 2
    have hs5 : s ^ 4 % p * s % p = s ^ 5 % p := by rw [Nat.mod_mul_mod, ← pow_succ]
    have hs10 : s ^ 5 % p * (s ^ 5 % p) % p = s ^ 10 % p := pow_mod_mul_mod p s 5 5
    have htm : ∀ i j, (t0 * s ^ i % p) * (s ^ j % p) % p = t0 * s ^ (i + j) % p := by
      intro i j; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, mul_assoc, ← pow_add]
    have htm0 : ∀ j, t0 * (s ^ j % p) % p = t0 * s ^ j % p := by
      intro j; rw [Nat.mul_mod_mod]
    have htm1 : ∀ i, (t0 * s ^ i % p) * s % p = t0 * s ^ (i + 1) % p := by
      intro i; rw [Nat.mod_mul_mod, mul_assoc, ← pow_succ]
    have hstep := ih hrest
      ⟨u0 * B + t0, u1 * B + t0 * s ^ 1 % p, u2 * B + t0 * s ^ 2 % p, u3 * B + t0 * s ^ 3 % p,
       u4 * B + t0 * s ^ 4 % p, u5 * B + t0 * s ^ 5 % p, u6 * B + t0 * s ^ 6 % p, u7 * B + t0 * s ^ 7 % p,
       u8 * B + t0 * s ^ 8 % p, u9 * B + t0 * s ^ 9 % p⟩
      ⟨v0 * B + t0 * s ^ 10 % p, v1 * B + t0 * s ^ 11 % p, v2 * B + t0 * s ^ 12 % p, v3 * B + t0 * s ^ 13 % p,
       v4 * B + t0 * s ^ 14 % p, v5 * B + t0 * s ^ 15 % p, v6 * B + t0 * s ^ 16 % p, v7 * B + t0 * s ^ 17 % p,
       v8 * B + t0 * s ^ 18 % p, v9 * B + t0 * s ^ 19 % p⟩
    have heq_call : buildT20Aux p ((t0, s) :: rest) ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9⟩ ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ =
      buildT20Aux p rest
        ⟨u0 * B + t0, u1 * B + t0 * s ^ 1 % p, u2 * B + t0 * s ^ 2 % p, u3 * B + t0 * s ^ 3 % p,
         u4 * B + t0 * s ^ 4 % p, u5 * B + t0 * s ^ 5 % p, u6 * B + t0 * s ^ 6 % p, u7 * B + t0 * s ^ 7 % p,
         u8 * B + t0 * s ^ 8 % p, u9 * B + t0 * s ^ 9 % p⟩
        ⟨v0 * B + t0 * s ^ 10 % p, v1 * B + t0 * s ^ 11 % p, v2 * B + t0 * s ^ 12 % p, v3 * B + t0 * s ^ 13 % p,
         v4 * B + t0 * s ^ 14 % p, v5 * B + t0 * s ^ 15 % p, v6 * B + t0 * s ^ 16 % p, v7 * B + t0 * s ^ 17 % p,
         v8 * B + t0 * s ^ 18 % p, v9 * B + t0 * s ^ 19 % p⟩ := by
      simp only [buildT20Aux, withNat0_eq]
      change buildT20Aux p rest
        ⟨u0 * B + t0,
         u1 * B + (t0 * s % p),
         u2 * B + (t0 * (s * s % p) % p),
         u3 * B + (t0 * ((s * s % p) * s % p) % p),
         u4 * B + (t0 * ((s * s % p) * (s * s % p) % p) % p),
         u5 * B + (t0 * (((s * s % p) * (s * s % p) % p) * s % p) % p),
         u6 * B + ((t0 * (((s * s % p) * (s * s % p) % p) * s % p) % p) * s % p),
         u7 * B + ((t0 * (((s * s % p) * (s * s % p) % p) * s % p) % p) * (s * s % p) % p),
         u8 * B + ((t0 * (((s * s % p) * (s * s % p) % p) * s % p) % p) * ((s * s % p) * s % p) % p),
         u9 * B + ((t0 * (((s * s % p) * (s * s % p) % p) * s % p) % p) * ((s * s % p) * (s * s % p) % p) % p)⟩
        ⟨v0 * B + (t0 * ((((s * s % p) * (s * s % p) % p) * s % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) % p),
         v1 * B + ((t0 * ((((s * s % p) * (s * s % p) % p) * s % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) % p) * s % p),
         v2 * B + ((t0 * ((((s * s % p) * (s * s % p) % p) * s % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) % p) * (s * s % p) % p),
         v3 * B + ((t0 * ((((s * s % p) * (s * s % p) % p) * s % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) % p) * ((s * s % p) * s % p) % p),
         v4 * B + ((t0 * ((((s * s % p) * (s * s % p) % p) * s % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) % p) * ((s * s % p) * (s * s % p) % p) % p),
         v5 * B + ((t0 * ((((s * s % p) * (s * s % p) % p) * s % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p),
         v6 * B + (((t0 * ((((s * s % p) * (s * s % p) % p) * s % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) * s % p),
         v7 * B + (((t0 * ((((s * s % p) * (s * s % p) % p) * s % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) * (s * s % p) % p),
         v8 * B + (((t0 * ((((s * s % p) * (s * s % p) % p) * s % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) * ((s * s % p) * s % p) % p),
         v9 * B + (((t0 * ((((s * s % p) * (s * s % p) % p) * s % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) % p) * (((s * s % p) * (s * s % p) % p) * s % p) % p) * ((s * s % p) * (s * s % p) % p) % p)⟩ = _
      rw [hs2, hs3, hs4, hs5, hs10, htm0 2, htm0 3, htm0 4, htm0 5, htm0 10,
          htm1 5, htm 5 2, htm 5 3, htm 5 4, htm1 10, htm 10 2, htm 10 3, htm 10 4, htm 10 5,
          htm1 15, htm 15 2, htm 15 3, htm 15 4]
      simp only [pow_one]
    dsimp only
    rw [heq_call]
    dsimp only at hstep
    rw [hstep]
    apply List.map_congr_left
    intro g hg
    have hg20 : g < 20 := List.mem_range.mp hg
    rw [List.map_cons, foldBE_cons]
    interval_cases g <;> simp only [v10ToList, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, ← ht0_eq]

-- 9. Connecting dotZero = false to ¬ Bad
private lemma dotZero_false_not_bad {a m p l0 j : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hr_pos : 0 < m % p) (hB : (m % p) * p * p < B) :
    let r := m % p
    let bs := buildBases p r a
    let T := packBEList (bs.map (fun b => b ^ l0 % p)).reverse
    let C := packBEList (bs.map (fun b => b ^ j % p))
    dotZero p (B ^ (r - 1)) T C = false → ¬ Bad a m (l0 + j) p := by
  intro r bs T C hdz
  have hlen_bs : bs.length = r := by
    dsimp only [bs]; rw [buildBases_spec hp.one_lt, List.length_map, List.length_range]
  have hdot : (T * C / B ^ (r - 1)) % B =
      ∑ i ∈ range r, (bs.getD i 0 ^ l0 % p) * (bs.getD i 0 ^ j % p) := by
    have h1 := packBE_mul_packLE_dot
      (xs := bs.map (fun b => b ^ l0 % p)) (ys := bs.map (fun b => b ^ j % p)) (p := p)
      (by simp) (by rw [List.length_map, hlen_bs]; exact hr_pos)
      (by intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact Nat.mod_lt _ hp.pos)
      (by intro y hy; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy; exact Nat.mod_lt _ hp.pos)
      (by rw [List.length_map, hlen_bs]; exact hB)
    rw [List.length_map, hlen_bs] at h1
    rw [h1]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_r : i < bs.length := hlen_bs.symm ▸ mem_range.mp hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi_r,
      Option.map_some, Option.getD_some]
  unfold dotZero at hdz
  rw [natBeq_eq, decide_eq_false_iff_not] at hdz
  change (1 + (T * C / B ^ (r - 1)) % B) % p ≠ 0 at hdz
  rw [hdot] at hdz
  apply not_bad_of_sum_ne_zero hp hp2
  intro hsum0
  apply hdz
  refine Eq.trans ?_ hsum0
  change (1 + ∑ i ∈ range r, (bs.getD i 0 ^ l0 % p) * (bs.getD i 0 ^ j % p)) % p =
    (∑ i ∈ range (r + 1), (r.choose i * a ^ i) ^ (l0 + j)) % p
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow, add_comm _ 1]
  rw [Nat.add_mod, Nat.add_mod 1]
  congr 1; congr 1
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hir : i < r := mem_range.mp hi
  have hbs_i : bs.getD i 0 = (r.choose (i + 1) * a ^ (i + 1)) % p := by
    dsimp only [bs]
    rw [buildBases_spec hp.one_lt, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_range]; exact hir), List.getElem_range]
    rfl
  rw [hbs_i, Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_add, ← Nat.pow_mod, Nat.add_comm 1 i]

-- 10. check10Dots, checkTailDot, checkGiantList, runBSGS20 soundness
private lemma check10Dots_false_all {p Brm1 T : ℕ} {v : V10}
    (h : check10Dots p Brm1 T v = false) :
    ∀ c ∈ v10ToList v, dotZero p Brm1 T c = false := by
  cases v with | mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 =>
  simp only [check10Dots, Bool.or_eq_false_iff] at h
  intro c hc
  simp only [v10ToList, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private lemma checkTailDot_sound {a n m p : ℕ}
    (ha : 0 < a) (hm_eq : m = 2 * n - 1 + n / a) (hm : m ≤ 827) (hn2 : 2 ≤ n)
    (hp : p.Prime) (hp2 : 2 < p) (hr_pos : 0 < m % p) (hB : (m % p) * p * p < B)
    (l0 offset k : ℕ) (cs : List ℕ)
    (hk : k ≤ cs.length)
    (hcs : ∀ j < cs.length, cs.getD j 0 =
      packBEList ((buildBases p (m % p) a).map (fun b => b ^ (offset + j) % p)))
    (h : checkTailDot a n m p (B ^ (m % p - 1))
      (packBEList ((buildBases p (m % p) a).map (fun b => b ^ l0 % p)).reverse)
      (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) k (l0 + offset) cs = true) :
    ∀ j < k, ¬ Bad a m (l0 + offset + j) p ∨ GoalAt a n (l0 + offset + j) := by
  set ts := take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)
  set T := packBEList ((buildBases p (m % p) a).map (fun b => b ^ l0 % p)).reverse
  induction k generalizing offset cs with
  | zero => intro j hj; omega
  | succ k ih =>
    cases cs with
    | nil => simp at hk
    | cons c rest =>
      simp only [checkTailDot, withNat0_eq] at h
      have hc_eq : c = packBEList ((buildBases p (m % p) a).map (fun b => b ^ offset % p)) := by
        simpa using hcs 0 (by simp)
      have hrest_eq : ∀ j < rest.length, rest.getD j 0 =
          packBEList ((buildBases p (m % p) a).map (fun b => b ^ (offset + 1 + j) % p)) := by
        intro j hj
        have := hcs (j + 1) (by simp; omega)
        simpa [show offset + (j + 1) = offset + 1 + j by omega] using this
      by_cases hdz : dotZero p (B ^ (m % p - 1)) T c = true
      · simp only [hdz, ↓reduceIte] at h
        by_cases hfb : checkFallbackOne a n m (l0 + offset) ts = true
        · simp only [hfb, ↓reduceIte] at h
          change checkTailDot a n m p (B ^ (m % p - 1)) T ts k (l0 + offset + 1) rest = true at h
          rw [show l0 + offset + 1 = l0 + (offset + 1) by omega] at h
          have hih := ih (offset + 1) rest (by simp at hk; omega) hrest_eq h
          intro j hj
          cases j with
          | zero => right; exact checkFallbackOne_sound ha hm_eq hm hn2 hfb
          | succ j =>
            have := hih j (by omega)
            rwa [show l0 + (offset + 1) + j = l0 + offset + (j + 1) by omega] at this
        · have hfbf := Bool.eq_false_iff.mpr hfb
          simp only [hfbf, Bool.false_eq_true, ↓reduceIte] at h
      · have hdzf : dotZero p (B ^ (m % p - 1)) T c = false := Bool.eq_false_iff.mpr hdz
        simp only [hdzf, Bool.false_eq_true, ↓reduceIte] at h
        change checkTailDot a n m p (B ^ (m % p - 1)) T ts k (l0 + offset + 1) rest = true at h
        rw [show l0 + offset + 1 = l0 + (offset + 1) by omega] at h
        have hih := ih (offset + 1) rest (by simp at hk; omega) hrest_eq h
        intro j hj
        cases j with
        | zero =>
          left
          rw [hc_eq] at hdzf
          have hnb := dotZero_false_not_bad (l0 := l0) (j := offset) hp hp2 hr_pos hB hdzf
          simpa only [Nat.add_zero] using hnb
        | succ j =>
          have := hih j (by omega)
          rwa [show l0 + (offset + 1) + j = l0 + offset + (j + 1) by omega] at this

private lemma checkGiantList_sound {a n m p : ℕ}
    (ha : 0 < a) (hm_eq : m = 2 * n - 1 + n / a) (hm : m ≤ 827) (hn2 : 2 ≤ n)
    (hp : p.Prime) (hp2 : 2 < p) (hr_pos : 0 < m % p) (hB : (m % p) * p * p < B)
    (clo chi : V10)
    (hC : v10ToList clo ++ v10ToList chi =
      (List.range 20).map (fun j => packBEList ((buildBases p (m % p) a).map (fun b => b ^ j % p))))
    (rem l0 : ℕ) (Ts : List ℕ)
    (hrem : rem ≤ 20 * Ts.length)
    (hTs : ∀ g < Ts.length, Ts.getD g 0 =
      packBEList ((buildBases p (m % p) a).map (fun b => b ^ (l0 + 20 * g) % p)).reverse)
    (h : checkGiantList a n m p (B ^ (m % p - 1)) clo chi
      (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) rem l0 Ts = true) :
    ∀ k < rem, ¬ Bad a m (l0 + k) p ∨ GoalAt a n (l0 + k) := by
  set ts := take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)
  have hClen : (v10ToList clo ++ v10ToList chi).length = 20 := by
    rw [hC, List.length_map, List.length_range]
  have hCget : ∀ j < (v10ToList clo ++ v10ToList chi).length,
      (v10ToList clo ++ v10ToList chi).getD j 0 =
        packBEList ((buildBases p (m % p) a).map (fun b => b ^ (0 + j) % p)) := by
    intro j hj
    rw [hClen] at hj
    rw [hC, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_range]; exact hj), List.getElem_range]
    simp
  induction Ts generalizing rem l0 with
  | nil =>
    simp at hrem
    intro k hk; omega
  | cons T rest ih =>
    simp only [checkGiantList, withNat0_eq, natBle_eq] at h
    have hT0 : T = packBEList ((buildBases p (m % p) a).map (fun b => b ^ l0 % p)).reverse := by
      simpa using hTs 0 (by simp)
    have hrest_Ts : ∀ g < rest.length, rest.getD g 0 =
        packBEList ((buildBases p (m % p) a).map (fun b => b ^ (l0 + 20 + 20 * g) % p)).reverse := by
      intro g hg
      have := hTs (g + 1) (by simp; omega)
      simpa [show l0 + 20 * (g + 1) = l0 + 20 + 20 * g by omega] using this
    by_cases h20 : 20 ≤ rem
    · simp only [h20, decide_true, ↓reduceIte] at h
      have h20_pass : ∀ j < 20, ¬ Bad a m (l0 + j) p ∨ GoalAt a n (l0 + j) := by
        by_cases hany : (check10Dots p (B ^ (m % p - 1)) T clo ||
            check10Dots p (B ^ (m % p - 1)) T chi) = true
        · simp only [hany, ↓reduceIte] at h
          have htail_true : checkTailDot a n m p (B ^ (m % p - 1)) T ts 20 l0
              (v10ToList clo ++ v10ToList chi) = true := by
            cases hc : checkTailDot a n m p (B ^ (m % p - 1)) T ts 20 l0
              (v10ToList clo ++ v10ToList chi)
            · rw [hc] at h; simp at h
            · rfl
          rw [hT0] at htail_true
          have hres := checkTailDot_sound ha hm_eq hm hn2 hp hp2 hr_pos hB l0 0 20
            (v10ToList clo ++ v10ToList chi) (by omega) hCget (by simpa using htail_true)
          simpa using hres
        · have hf := Bool.eq_false_iff.mpr hany
          rw [Bool.or_eq_false_iff] at hf
          have hall_lo := check10Dots_false_all hf.1
          have hall_hi := check10Dots_false_all hf.2
          intro j hj
          left
          have hmem : (v10ToList clo ++ v10ToList chi).getD j 0 ∈ v10ToList clo ++ v10ToList chi := by
            have hj' : j < (v10ToList clo ++ v10ToList chi).length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
            exact List.getElem_mem hj'
          have hdzf : dotZero p (B ^ (m % p - 1)) T ((v10ToList clo ++ v10ToList chi).getD j 0) = false := by
            rcases List.mem_append.mp hmem with h1 | h2
            · exact hall_lo _ h1
            · exact hall_hi _ h2
          rw [hT0, hCget j (by omega), Nat.zero_add] at hdzf
          exact dotZero_false_not_bad hp hp2 hr_pos hB hdzf
      have hrec : checkGiantList a n m p (B ^ (m % p - 1)) clo chi ts (rem - 20) (l0 + 20) rest = true := by
        simp only [natSub_eq, natAdd_eq] at h
        by_cases h1 : (if (check10Dots p (B ^ (m % p - 1)) T clo || check10Dots p (B ^ (m % p - 1)) T chi) = true then
            checkTailDot a n m p (B ^ (m % p - 1)) T ts 20 l0 (v10ToList clo ++ v10ToList chi) else true) = true
        · simpa only [h1, ↓reduceIte] using h
        · have h1f := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h
      have hrest_res := ih (rem - 20) (l0 + 20) (by simp at hrem; omega) hrest_Ts hrec
      intro k hk
      by_cases hk20 : k < 20
      · exact h20_pass k hk20
      · have := hrest_res (k - 20) (by omega)
        rwa [show l0 + 20 + (k - 20) = l0 + k by omega] at this
    · simp only [h20, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      rw [hT0] at h
      have hres := checkTailDot_sound ha hm_eq hm hn2 hp hp2 hr_pos hB l0 0 rem
        (v10ToList clo ++ v10ToList chi) (by omega) hCget (by simpa using h)
      simpa using hres

private lemma runBSGS20_sound {a n m lmax p : ℕ}
    (ha : 0 < a) (hm_eq : m = 2 * n - 1 + n / a) (hm : m ≤ 827) (hn2 : 2 ≤ n)
    (hlmax : lmax ≤ 400) (hp : p.Prime) (hp2 : 2 < p) (hr_pos : 0 < m % p)
    (h : runBSGS20 a n m lmax p (m % p) (buildBases p (m % p) a)
      (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) = true) :
    ∀ l, 4 ≤ l → l < lmax → ¬ Bad a m l p ∨ GoalAt a n l := by
  set r := m % p
  set bs := buildBases p r a
  set ts := take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)
  unfold runBSGS20 at h
  simp only [natMul_eq, natPow_eq, natSub_eq, natBlt_eq] at h
  by_cases hB : r * p * p < B
  · simp only [hB, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, withNat0_eq] at h
    have hbs_lt : ∀ b ∈ bs, b < p := by
      intro b hb
      dsimp only [bs] at hb
      rw [buildBases_spec hp.one_lt] at hb
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      exact Nat.mod_lt _ hp.pos
    have hCspec := buildC20Aux_spec hp.one_lt bs hbs_lt zeroV10 zeroV10 []
    cases hc : buildC20Aux p bs zeroV10 zeroV10 [] with
    | mk clo p2 =>
      cases p2 with
      | mk chi revPairs =>
        rw [hc] at h hCspec
        simp only [forceV10_eq, natBle_eq, List.append_nil] at h hCspec
        have hC_eq : v10ToList clo ++ v10ToList chi =
            (List.range 20).map (fun j => packBEList (bs.map (fun b => b ^ j % p))) := by
          rw [hCspec.1]
          apply List.map_congr_left
          intro j hj
          have hj20 : j < 20 := List.mem_range.mp hj
          have h0 : (v10ToList zeroV10 ++ v10ToList zeroV10).getD j 0 = 0 := by
            interval_cases j <;> rfl
          rw [h0]; rfl
        have hrev_lt : ∀ q ∈ revPairs, q.1 < p := by
          intro q hq
          rw [hCspec.2, List.mem_reverse] at hq
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
          exact Nat.mod_lt _ hp.pos
        have hmap_rev : ∀ g, revPairs.map (fun q => q.1 * q.2 ^ g % p) =
            (bs.map (fun b => b ^ (4 + 20 * g) % p)).reverse := by
          intro g
          rw [hCspec.2, List.map_reverse, List.map_map]
          congr 1
          apply List.map_congr_left
          intro b _
          simp only [Function.comp_apply]
          rw [Nat.mod_mul_mod, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]
        by_cases hrem200 : lmax - 4 ≤ 200
        · simp only [hrem200, decide_true, ↓reduceIte] at h
          have hTspec := buildT10Aux_spec revPairs hrev_lt zeroV10
          have hTlen : (v10ToList (buildT10Aux p revPairs zeroV10)).length = 10 := by
            rw [hTspec, List.length_map, List.length_range]
          have hTget : ∀ g < (v10ToList (buildT10Aux p revPairs zeroV10)).length,
              (v10ToList (buildT10Aux p revPairs zeroV10)).getD g 0 =
                packBEList (bs.map (fun b => b ^ (4 + 20 * g) % p)).reverse := by
            intro g hg
            rw [hTlen] at hg
            rw [hTspec, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem (by rw [List.length_range]; exact hg), List.getElem_range]
            simp only [Option.map_some, Option.getD_some]
            have h0 : (v10ToList zeroV10).getD g 0 = 0 := by interval_cases g <;> rfl
            rw [h0, hmap_rev]; rfl
          have hres := checkGiantList_sound ha hm_eq hm hn2 hp hp2 hr_pos hB clo chi hC_eq
            (lmax - 4) 4 (v10ToList (buildT10Aux p revPairs zeroV10)) (by omega) hTget h
          intro l hl4 hlt
          have := hres (l - 4) (by omega)
          rwa [show 4 + (l - 4) = l by omega] at this
        · simp only [hrem200, decide_false, Bool.false_eq_true, ↓reduceIte] at h
          have hTspec := buildT20Aux_spec revPairs hrev_lt zeroV10 zeroV10
          cases ht20 : buildT20Aux p revPairs zeroV10 zeroV10 with
          | mk tlo thi =>
            rw [ht20] at h hTspec
            dsimp only at h hTspec
            have hTlen : (v10ToList tlo ++ v10ToList thi).length = 20 := by
              rw [hTspec, List.length_map, List.length_range]
            have hTget : ∀ g < (v10ToList tlo ++ v10ToList thi).length,
                (v10ToList tlo ++ v10ToList thi).getD g 0 =
                  packBEList (bs.map (fun b => b ^ (4 + 20 * g) % p)).reverse := by
              intro g hg
              rw [hTlen] at hg
              rw [hTspec, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem (by rw [List.length_range]; exact hg), List.getElem_range]
              simp only [Option.map_some, Option.getD_some]
              have h0 : (v10ToList zeroV10 ++ v10ToList zeroV10).getD g 0 = 0 := by
                interval_cases g <;> rfl
              rw [h0, hmap_rev]; rfl
            have hres := checkGiantList_sound ha hm_eq hm hn2 hp hp2 hr_pos hB clo chi hC_eq
              (lmax - 4) 4 (v10ToList tlo ++ v10ToList thi) (by omega) hTget h
            intro l hl4 hlt
            have := hres (l - 4) (by omega)
            rwa [show 4 + (l - 4) = l by omega] at this
  · simp only [hB, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h

-- 11. checkPrimeRange, checkPrefixGo, checkANWithPtr, checkADown, checkA soundness
private lemma checkPrimeRange_sound {a n m lmax p : ℕ}
    (ha : 0 < a) (hm_eq : m = 2 * n - 1 + n / a) (hm : m ≤ 827) (hn2 : 2 ≤ n)
    (hlmax : lmax ≤ 400) (hp : p.Prime) (hp2 : 2 < p)
    (h : checkPrimeRange a n m lmax p
      (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) = true) :
    ∀ l, 4 ≤ l → l < lmax → ¬ Bad a m l p ∨ GoalAt a n l := by
  unfold checkPrimeRange at h
  simp only [withNat0_eq, natMod_eq, natSub_eq, natDiv_eq, natPow_eq, natBeq_eq] at h
  by_cases hr0 : m % p = 0
  · intro l _ _
    left; exact not_bad_of_mod_zero hp hr0
  · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hr1 : m % p = 1
    · simp only [hr1, decide_true, ↓reduceIte] at h
      have hpow4 : (a % p) ^ 4 % p = a ^ 4 % p := (Nat.pow_mod a 4 p).symm
      change loopR1 a n m p (p - 1) (a % p)
        (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc))
        ((lmax - 4) % 8) ((lmax - 4) / 8) 4 ((a % p) ^ 4 % p) = true at h
      rw [hpow4] at h
      have hres := loopR1_sound ha hm_eq hm hn2 hp hp2 hr1 ((lmax - 4) % 8) ((lmax - 4) / 8) 4 h
      intro l hl4 hlt
      have hdiv : (lmax - 4) / 8 * 8 + (lmax - 4) % 8 = lmax - 4 := by
        rw [mul_comm]; exact Nat.div_add_mod (lmax - 4) 8
      have := hres (l - 4) (by omega)
      rwa [show 4 + (l - 4) = l by omega] at this
    · simp only [hr1, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      exact runBSGS20_sound ha hm_eq hm hn2 hlmax hp hp2 (by omega) h

private lemma checkPrefixGo_sound {a n m lmax : ℕ}
    (ha : 0 < a) (hm_eq : m = 2 * n - 1 + n / a) (hm : m ≤ 827) (hn2 : 2 ≤ n)
    (hlmax : lmax ≤ 400)
    (ps U : List ℕ)
    (hUnodup : U.Nodup) (hpsnodup : ps.Nodup) (hdisj : ∀ p ∈ U, p ∉ ps)
    (hUsub : ∀ p ∈ U, p ∈ take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc))
    (hpssub : ∀ p ∈ ps, p ∈ take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc))
    (hUgood : ∀ l, 4 ≤ l → l < lmax → (∀ p ∈ U, ¬ Bad a m l p) ∨ GoalAt a n l)
    (h : checkPrefixGo a n m lmax
      (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) ps U.prod = true) :
    ∀ l, 4 ≤ l → l < lmax → GoalAt a n l := by
  induction ps generalizing U with
  | nil => simp [checkPrefixGo] at h
  | cons p rest ih =>
    simp only [checkPrefixGo, withNat0_eq] at h
    have hps_nd := List.nodup_cons.mp hpsnodup
    have hp_mem : p ∈ take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc) := hpssub p (by simp)
    have ⟨hp_prime, hp_gt⟩ := take6S_prime_and_gt hp_mem
    have hrest_sub : ∀ q ∈ rest, q ∈ take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc) :=
      fun q hq => hpssub q (by simp [hq])
    have hdisj_rest : ∀ q ∈ U, q ∉ rest := fun q hq hqr => hdisj q hq (by simp [hqr])
    by_cases hpr : checkPrimeRange a n m lmax p
        (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) = true
    · simp only [hpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hp_res := checkPrimeRange_sound ha hm_eq hm hn2 hlmax hp_prime (by omega) hpr
      have hp_not_U : p ∉ U := fun hpU => hdisj p hpU (by simp)
      have hU'nd : (p :: U).Nodup := List.nodup_cons.mpr ⟨hp_not_U, hUnodup⟩
      have hU'prod : (p :: U).prod = U.prod * p := by rw [List.prod_cons, mul_comm]
      have hU'sub : ∀ q ∈ p :: U, q ∈ take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqU
        · exact hp_mem
        · exact hUsub q hqU
      have hU'good : ∀ l, 4 ≤ l → l < lmax → (∀ q ∈ p :: U, ¬ Bad a m l q) ∨ GoalAt a n l := by
        intro l hl4 hlt
        rcases hUgood l hl4 hlt with hUok | hG
        · rcases hp_res l hl4 hlt with hpok | hG
          · left; intro q hq
            rcases List.mem_cons.mp hq with rfl | hqU
            · exact hpok
            · exact hUok q hqU
          · exact Or.inr hG
        · exact Or.inr hG
      by_cases hsuf : prodSuffices a n (U.prod * p) = true
      · intro l hl4 hlt
        rcases hU'good l hl4 hlt with hgood | hG
        · rw [← hU'prod] at hsuf
          subst hm_eq
          exact goalAt_of_good_sublist ha hm hU'nd hU'sub hgood hsuf
        · exact hG
      · change (if prodSuffices a n (U.prod * p) = true then true else
          checkPrefixGo a n m lmax (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc))
            rest (U.prod * p)) = true at h
        have hsuff := Bool.eq_false_iff.mpr hsuf
        simp only [hsuff, Bool.false_eq_true, ↓reduceIte] at h
        rw [← hU'prod] at h
        exact ih (p :: U) hU'nd hps_nd.2
          (fun q hq hqr => by
            rcases List.mem_cons.mp hq with rfl | hqU
            · exact hps_nd.1 hqr
            · exact hdisj_rest q hqU hqr)
          hU'sub hrest_sub hU'good h
    · have hprf : checkPrimeRange a n m lmax p
          (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) = false :=
        Bool.eq_false_iff.mpr hpr
      simp only [hprf, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h

private lemma checkANWithPtr_sound {a n mPrev : ℕ}
    (ha : 13 ≤ a) (han : a < n) (hn400 : n < 400)
    (hmle : 2 * n - 1 + n / a ≤ mPrev)
    (h : (checkANWithPtr a n (dropGt mPrev primesDesc)).1 = true) :
    (checkANWithPtr a n (dropGt mPrev primesDesc)).2 =
      dropGt (2 * n - 1 + n / a) primesDesc ∧
    ∀ l, 4 ≤ l → l < n → l < 16 * a →
      ((2 * n - 1 + n / a).Prime → 2 * n - 1 + n / a < 3 ^ ((n + a - 1) / a)) →
      GoalAt a n l := by
  set m := 2 * n - 1 + n / a
  have hm827 : m ≤ 827 := by
    have hq : n / a < 31 := Nat.div_lt_of_lt_mul (by omega)
    dsimp only [m]; omega
  have hdrop : dropGt m (dropGt mPrev primesDesc) = dropGt m primesDesc :=
    dropGt_dropGt hmle primesDesc_sorted
  unfold checkANWithPtr at h ⊢
  simp only [withNat0_eq, natAdd_eq, natSub_eq, natMul_eq, natDiv_eq, natPow_eq] at h ⊢
  change (if ((match dropGt m (dropGt mPrev primesDesc) with | p :: _ => Nat.beq p m | [] => false) &&
        !Nat.blt m (3 ^ ((n + a - 1) / a))) = true then (true, dropGt m (dropGt mPrev primesDesc))
      else if Nat.ble (if Nat.ble n (16 * a) then n else 16 * a) 4 = true then
        (true, dropGt m (dropGt mPrev primesDesc))
      else forceList (take6S m n (m / 2) (m - n) 6 (dropGt m (dropGt mPrev primesDesc))) fun ts =>
        (checkPrefixGo a n m (if Nat.ble n (16 * a) then n else 16 * a) ts ts 1,
          dropGt m (dropGt mPrev primesDesc))).1 = true at h
  change (if ((match dropGt m (dropGt mPrev primesDesc) with | p :: _ => Nat.beq p m | [] => false) &&
        !Nat.blt m (3 ^ ((n + a - 1) / a))) = true then (true, dropGt m (dropGt mPrev primesDesc))
      else if Nat.ble (if Nat.ble n (16 * a) then n else 16 * a) 4 = true then
        (true, dropGt m (dropGt mPrev primesDesc))
      else forceList (take6S m n (m / 2) (m - n) 6 (dropGt m (dropGt mPrev primesDesc))) fun ts =>
        (checkPrefixGo a n m (if Nat.ble n (16 * a) then n else 16 * a) ts ts 1,
          dropGt m (dropGt mPrev primesDesc))).2 = dropGt m primesDesc ∧ _
  rw [hdrop] at h ⊢
  have hptr_eq : (if ((match dropGt m primesDesc with | p :: _ => Nat.beq p m | [] => false) &&
        !Nat.blt m (3 ^ ((n + a - 1) / a))) = true then (true, dropGt m primesDesc)
      else if Nat.ble (if Nat.ble n (16 * a) then n else 16 * a) 4 = true then
        (true, dropGt m primesDesc)
      else forceList (take6S m n (m / 2) (m - n) 6 (dropGt m primesDesc)) fun ts =>
        (checkPrefixGo a n m (if Nat.ble n (16 * a) then n else 16 * a) ts ts 1,
          dropGt m primesDesc)).2 = dropGt m primesDesc := by
    split_ifs <;> simp [forceList_eq]
  refine ⟨hptr_eq, ?_⟩
  intro l hl4 hln hla htest
  by_cases hskip : ((match dropGt m primesDesc with | p :: _ => Nat.beq p m | [] => false) &&
      !Nat.blt m (3 ^ ((n + a - 1) / a))) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true', natBlt_eq, decide_eq_false_iff_not] at hskip
    have hmp : m.Prime := (head_dropGt_eq_iff_prime hm827).mp hskip.1
    exact absurd (htest hmp) hskip.2
  · have hskipf := Bool.eq_false_iff.mpr hskip
    simp only [hskipf, Bool.false_eq_true, ↓reduceIte, forceList_eq, natBle_eq] at h
    set lmax := if decide (n ≤ 16 * a) = true then n else 16 * a
    have hlmax_le : lmax ≤ 400 := by dsimp only [lmax]; simp only [decide_eq_true_eq]; split_ifs <;> omega
    have hllmax : l < lmax := by dsimp only [lmax]; simp only [decide_eq_true_eq]; split_ifs <;> omega
    have hlmax_gt4 : ¬ lmax ≤ 4 := by omega
    simp only [hlmax_gt4, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    exact checkPrefixGo_sound (by omega) rfl hm827 (by omega) hlmax_le _ []
      List.nodup_nil take6S_nodup (by simp) (by simp) (fun _ hp => hp)
      (fun _ _ _ => Or.inl (by simp)) h l hl4 hllmax

private lemma checkADown_sound {a : ℕ} (ha : 13 ≤ a) (rem n mPrev : ℕ)
    (hn400 : n < 400) (hrem : a + rem ≤ n)
    (hmle : 2 * n - 1 + n / a ≤ mPrev)
    (h : checkADown a rem n (dropGt mPrev primesDesc) = true) :
    ∀ k, n - rem < k → k ≤ n →
      ∀ l, 4 ≤ l → l < k → l < 16 * a →
        ((2 * k - 1 + k / a).Prime → 2 * k - 1 + k / a < 3 ^ ((k + a - 1) / a)) →
        GoalAt a k l := by
  induction rem generalizing n mPrev with
  | zero => intro k hk1 hk2; omega
  | succ rem ih =>
    simp only [checkADown, withNat0_eq, natSub_eq] at h
    cases hc : checkANWithPtr a n (dropGt mPrev primesDesc) with
    | mk ok ptr' =>
      rw [hc] at h
      cases ok with
      | false => simp at h
      | true =>
        have hc1 : (checkANWithPtr a n (dropGt mPrev primesDesc)).1 = true := by rw [hc]
        obtain ⟨hptr', hn_ok⟩ := checkANWithPtr_sound ha (by omega) hn400 hmle hc1
        rw [hc] at hptr'; dsimp only at hptr'
        rw [hptr'] at h
        have hmono : 2 * (n - 1) - 1 + (n - 1) / a ≤ 2 * n - 1 + n / a := by
          have : (n - 1) / a ≤ n / a := Nat.div_le_div_right (by omega)
          omega
        have hrest := ih (n - 1) (2 * n - 1 + n / a) (by omega) (by omega) hmono h
        intro k hk1 hk2 l hl4 hlk hla htest
        rcases eq_or_lt_of_le hk2 with rfl | hlt
        · exact hn_ok l hl4 hlk hla htest
        · exact hrest k (by omega) (by omega) l hl4 hlk hla htest

private lemma checkA_sound {a : ℕ} (ha : 13 ≤ a) (ha399 : a < 399)
    (h : checkA a = true) :
    ∀ n, a < n → n < 400 →
      ∀ l, 4 ≤ l → l < n → l < 16 * a →
        ((2 * n - 1 + n / a).Prime → 2 * n - 1 + n / a < 3 ^ ((n + a - 1) / a)) →
        GoalAt a n l := by
  unfold checkA at h
  rw [natSub_eq] at h
  have hdrop827 : dropGt 827 primesDesc = primesDesc := by decide +kernel
  rw [← hdrop827] at h
  have hm399 : 2 * 399 - 1 + 399 / a ≤ 827 := by
    have : 399 / a < 31 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have hres := checkADown_sound ha (399 - a) 399 827 (by omega) (by omega) hm399 h
  intro n han hn400
  exact hres n (by omega) (by omega)

private def checkABlock : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => checkA a && checkABlock (Nat.add a 2) k

private lemma checkABlock_sound (a0 cnt : ℕ) (h : checkABlock a0 cnt = true) :
    ∀ k < cnt, checkA (a0 + 2 * k) = true := by
  induction cnt generalizing a0 with
  | zero => intro k hk; omega
  | succ cnt ih =>
    simp only [checkABlock, Bool.and_eq_true, natAdd_eq] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := ih (a0 + 2) h.2 k (by omega)
      rwa [show a0 + 2 + 2 * k = a0 + 2 * (k + 1) by omega] at this

private lemma b0 : checkABlock 13 1 = true := by decide +kernel
private lemma b1 : checkABlock 15 1 = true := by decide +kernel
private lemma b2 : checkABlock 17 2 = true := by decide +kernel
private lemma b3 : checkABlock 21 2 = true := by decide +kernel
private lemma b4 : checkABlock 25 3 = true := by decide +kernel
private lemma b5 : checkABlock 31 4 = true := by decide +kernel
private lemma b6 : checkABlock 39 5 = true := by decide +kernel
private lemma b7 : checkABlock 49 5 = true := by decide +kernel
private lemma b8 : checkABlock 59 6 = true := by decide +kernel
private lemma b9 : checkABlock 71 8 = true := by decide +kernel
private lemma b10 : checkABlock 87 8 = true := by decide +kernel
private lemma b11 : checkABlock 103 10 = true := by decide +kernel
private lemma b12 : checkABlock 123 10 = true := by decide +kernel
private lemma b13 : checkABlock 143 10 = true := by decide +kernel
private lemma b14 : checkABlock 163 12 = true := by decide +kernel
private lemma b15 : checkABlock 187 12 = true := by decide +kernel
private lemma b16 : checkABlock 211 14 = true := by decide +kernel
private lemma b17 : checkABlock 239 16 = true := by decide +kernel
private lemma b18 : checkABlock 271 20 = true := by decide +kernel
private lemma b19 : checkABlock 311 22 = true := by decide +kernel
private lemma b20 : checkABlock 355 22 = true := by decide +kernel

private lemma checkA_all {a : ℕ} (ha : 13 ≤ a) (ho : Odd a) (hlt : a < 399) :
    checkA a = true := by
  rcases ho with ⟨m, rfl⟩
  have hm : 6 ≤ m ∧ m < 199 := by omega
  by_cases h0 : m < 7
  · have h := checkABlock_sound 13 1 b0 (m - 6) (by omega)
    rwa [show 13 + 2 * (m - 6) = 2 * m + 1 by omega] at h
  by_cases h1 : m < 8
  · have h := checkABlock_sound 15 1 b1 (m - 7) (by omega)
    rwa [show 15 + 2 * (m - 7) = 2 * m + 1 by omega] at h
  by_cases h2 : m < 10
  · have h := checkABlock_sound 17 2 b2 (m - 8) (by omega)
    rwa [show 17 + 2 * (m - 8) = 2 * m + 1 by omega] at h
  by_cases h3 : m < 12
  · have h := checkABlock_sound 21 2 b3 (m - 10) (by omega)
    rwa [show 21 + 2 * (m - 10) = 2 * m + 1 by omega] at h
  by_cases h4 : m < 15
  · have h := checkABlock_sound 25 3 b4 (m - 12) (by omega)
    rwa [show 25 + 2 * (m - 12) = 2 * m + 1 by omega] at h
  by_cases h5 : m < 19
  · have h := checkABlock_sound 31 4 b5 (m - 15) (by omega)
    rwa [show 31 + 2 * (m - 15) = 2 * m + 1 by omega] at h
  by_cases h6 : m < 24
  · have h := checkABlock_sound 39 5 b6 (m - 19) (by omega)
    rwa [show 39 + 2 * (m - 19) = 2 * m + 1 by omega] at h
  by_cases h7 : m < 29
  · have h := checkABlock_sound 49 5 b7 (m - 24) (by omega)
    rwa [show 49 + 2 * (m - 24) = 2 * m + 1 by omega] at h
  by_cases h8 : m < 35
  · have h := checkABlock_sound 59 6 b8 (m - 29) (by omega)
    rwa [show 59 + 2 * (m - 29) = 2 * m + 1 by omega] at h
  by_cases h9 : m < 43
  · have h := checkABlock_sound 71 8 b9 (m - 35) (by omega)
    rwa [show 71 + 2 * (m - 35) = 2 * m + 1 by omega] at h
  by_cases h10 : m < 51
  · have h := checkABlock_sound 87 8 b10 (m - 43) (by omega)
    rwa [show 87 + 2 * (m - 43) = 2 * m + 1 by omega] at h
  by_cases h11 : m < 61
  · have h := checkABlock_sound 103 10 b11 (m - 51) (by omega)
    rwa [show 103 + 2 * (m - 51) = 2 * m + 1 by omega] at h
  by_cases h12 : m < 71
  · have h := checkABlock_sound 123 10 b12 (m - 61) (by omega)
    rwa [show 123 + 2 * (m - 61) = 2 * m + 1 by omega] at h
  by_cases h13 : m < 81
  · have h := checkABlock_sound 143 10 b13 (m - 71) (by omega)
    rwa [show 143 + 2 * (m - 71) = 2 * m + 1 by omega] at h
  by_cases h14 : m < 93
  · have h := checkABlock_sound 163 12 b14 (m - 81) (by omega)
    rwa [show 163 + 2 * (m - 81) = 2 * m + 1 by omega] at h
  by_cases h15 : m < 105
  · have h := checkABlock_sound 187 12 b15 (m - 93) (by omega)
    rwa [show 187 + 2 * (m - 93) = 2 * m + 1 by omega] at h
  by_cases h16 : m < 119
  · have h := checkABlock_sound 211 14 b16 (m - 105) (by omega)
    rwa [show 211 + 2 * (m - 105) = 2 * m + 1 by omega] at h
  by_cases h17 : m < 135
  · have h := checkABlock_sound 239 16 b17 (m - 119) (by omega)
    rwa [show 239 + 2 * (m - 119) = 2 * m + 1 by omega] at h
  by_cases h18 : m < 155
  · have h := checkABlock_sound 271 20 b18 (m - 135) (by omega)
    rwa [show 271 + 2 * (m - 135) = 2 * m + 1 by omega] at h
  by_cases h19 : m < 177
  · have h := checkABlock_sound 311 22 b19 (m - 155) (by omega)
    rwa [show 311 + 2 * (m - 155) = 2 * m + 1 by omega] at h
  have h := checkABlock_sound 355 22 b20 (m - 177) (by omega)
  rwa [show 355 + 2 * (m - 177) = 2 * m + 1 by omega] at h

private lemma solve_H1 : OMA.R_arxiv_2604_14639_R3_H4_R1.H1 := by
  intro a n l ha ho han hn400 hl4 hln hla
  dsimp only
  intro htest
  have ha399 : a < 399 := by omega
  exact checkA_sound ha ha399 (checkA_all ha ho ha399) n han hn400 l hl4 hln hla htest

end OMA.P_arxiv_2604_14639_R3_H4_R1_H1

theorem OMA.solution : OMA.R_arxiv_2604_14639_R3_H4_R1.H1 := by
  exact OMA.P_arxiv_2604_14639_R3_H4_R1_H1.solve_H1

