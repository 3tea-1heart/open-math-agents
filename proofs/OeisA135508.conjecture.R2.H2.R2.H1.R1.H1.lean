import OMAReductions.R_OeisA135508_conjecture_R2_H2_R2_H1_R1

-- Step OeisA135508.conjecture.R2.H2.R2.H1.R1.H1: hypothesis H1 of reduction OeisA135508.conjecture.R2.H2.R2.H1.R1
-- Credit: @benfavre
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf037e5d61fa1ad946fc98f40a1bee190bb253f6/proofs/OeisA135508.conjecture.R2.H2.R2.H1.R1.H1.lean

namespace OMA.P_OeisA135508_R2_H2_R2_H1_R1_H1

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  decide

set_option maxRecDepth 2048 in
lemma mem_smallPrimes_of_prime_le {p : ℕ} (hp : p.Prime) (hle : p ≤ 114) : p ∈ smallPrimes := by
  have hcheck : (List.range 115).all (fun n => !decide (Nat.Prime n) || smallPrimes.contains n) = true := by
    decide
  have h := List.all_eq_true.mp hcheck p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h with hnp | hmem
  · exact absurd hp hnp
  · exact List.contains_iff_mem.mp hmem

def isPrime13k (n : ℕ) : Bool :=
  if n < 2 then false
  else if n ≤ 113 then smallPrimes.contains n
  else (n ≤ 13033) && smallPrimes.all (fun p => n % p != 0)

lemma prime_of_isPrime13k {n : ℕ} (h : isPrime13k n = true) : n.Prime := by
  unfold isPrime13k at h
  by_cases h2 : n < 2
  · simp [h2] at h
  · simp only [h2, ↓reduceIte] at h
    by_cases h113 : n ≤ 113
    · simp only [h113, ↓reduceIte] at h
      exact smallPrimes_prime n (List.contains_iff_mem.mp h)
    · simp only [h113, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hle, hall⟩ := h
      by_contra hnp
      have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hm_le : n.minFac ≤ 114 := by
        by_contra hgt
        have h115 : 115 ≤ n.minFac := by omega
        have : 115 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h115 2
        omega
      have hmem : n.minFac ∈ smallPrimes := mem_smallPrimes_of_prime_le hm_prime hm_le
      have hnd := List.all_eq_true.mp hall n.minFac hmem
      simp only [bne_iff_ne] at hnd
      exact hnd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

-- Retain the first witness for each reduced residue class modulo 4 through
-- 300. Their union has 700 elements. The checks below verify primality and
-- coverage directly, so the proof needs no assumption about minimality.
def primes0 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541
]

theorem primes0_ok : primes0.all isPrime13k = true := by decide

def primes1 : List ℕ := [
  547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223
]

theorem primes1_ok : primes1.all isPrime13k = true := by decide

def primes2 : List ℕ := [
  1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
  1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
  1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
  1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987
]

theorem primes2_ok : primes2.all isPrime13k = true := by decide

def primes3 : List ℕ := [
  1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
  2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
  2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741
]

theorem primes3_ok : primes3.all isPrime13k = true := by decide

def primes4 : List ℕ := [
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
  2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079,
  3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3191, 3203, 3209, 3217, 3229, 3251, 3253, 3257, 3259, 3271,
  3299, 3301, 3307, 3313, 3319, 3323, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3449, 3457, 3461,
  3463, 3467, 3469, 3491, 3499, 3511, 3517, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3613, 3617, 3623
]

theorem primes4_ok : primes4.all isPrime13k = true := by decide

def primes5 : List ℕ := [
  3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3769, 3779, 3803, 3821,
  3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3907, 3911, 3919, 3923, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007,
  4013, 4019, 4021, 4027, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4159, 4201, 4211, 4217, 4219, 4229,
  4231, 4243, 4253, 4259, 4261, 4271, 4273, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4409, 4421, 4451, 4457, 4463, 4481,
  4493, 4507, 4517, 4519, 4523, 4547, 4549, 4561, 4583, 4591, 4621, 4639, 4643, 4657, 4663, 4691, 4721, 4723, 4729, 4733
]

theorem primes5_ok : primes5.all isPrime13k = true := by decide

def primes6 : List ℕ := [
  4751, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4919, 4931, 4933, 4957, 4967, 4973, 4993, 5009,
  5011, 5039, 5051, 5077, 5099, 5113, 5119, 5153, 5171, 5179, 5197, 5231, 5233, 5279, 5281, 5347, 5413, 5417, 5419, 5431,
  5437, 5443, 5449, 5479, 5483, 5507, 5569, 5573, 5591, 5651, 5683, 5689, 5693, 5743, 5851, 5867, 5897, 5953, 5981, 6029,
  6037, 6043, 6067, 6073, 6079, 6113, 6143, 6217, 6229, 6257, 6277, 6299, 6451, 6521, 6547, 6581, 6691, 6733, 6781, 6917,
  6947, 6961, 6983, 6997, 7019, 7129, 7243, 7489, 7541, 7547, 7583, 7703, 7873, 7993, 8059, 8219, 8363, 8783, 9769, 13033
]

theorem primes6_ok : primes6.all isPrime13k = true := by decide

def allPrimes : List (List ℕ) := [primes0, primes1, primes2, primes3, primes4, primes5, primes6]

lemma allPrimes_prime : ∀ c ∈ allPrimes, ∀ p ∈ c, p.Prime := by
  intro c hc p hp
  simp only [allPrimes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_of_isPrime13k (List.all_eq_true.mp primes0_ok p hp)
  · exact prime_of_isPrime13k (List.all_eq_true.mp primes1_ok p hp)
  · exact prime_of_isPrime13k (List.all_eq_true.mp primes2_ok p hp)
  · exact prime_of_isPrime13k (List.all_eq_true.mp primes3_ok p hp)
  · exact prime_of_isPrime13k (List.all_eq_true.mp primes4_ok p hp)
  · exact prime_of_isPrime13k (List.all_eq_true.mp primes5_ok p hp)
  · exact prime_of_isPrime13k (List.all_eq_true.mp primes6_ok p hp)

def log2Floor (m : ℕ) : ℕ :=
  if m < 8 then 2
  else if m < 16 then 3
  else if m < 32 then 4
  else if m < 64 then 5
  else if m < 128 then 6
  else if m < 256 then 7
  else 8

lemma two_pow_log2Floor_le {m : ℕ} (h4 : 4 ≤ m) : 2 ^ log2Floor m ≤ m := by
  unfold log2Floor
  split_ifs <;> omega

lemma testBit_one_shiftLeft (k r : ℕ) : (1 <<< k).testBit r = true ↔ r = k := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp [eq_comm]

def phiSeg (m lo len : ℕ) : ℕ :=
  (List.range len).foldl (fun acc i => if Nat.gcd m (lo + i) == 1 then acc + 1 else acc) 0

def phiFast (m : ℕ) : ℕ :=
  let h := m / 2
  phiSeg m 0 h + phiSeg m h (m - h)

lemma phiSeg_eq (m lo : ℕ) :
    ∀ len : ℕ, phiSeg m lo len = ((Finset.Ico lo (lo + len)).filter (Nat.Coprime m)).card
  | 0 => by simp [phiSeg]
  | len + 1 => by
    unfold phiSeg
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := phiSeg_eq m lo len
    unfold phiSeg at ih
    rw [ih]
    have hico : Finset.Ico lo (lo + (len + 1)) = insert (lo + len) (Finset.Ico lo (lo + len)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : lo + len ∉ Finset.Ico lo (lo + len) := by simp
    rw [hico, Finset.filter_insert]
    by_cases hc : Nat.Coprime m (lo + len)
    · have hb : (Nat.gcd m (lo + len) == 1) = true := beq_iff_eq.mpr hc
      have hnotmem2 : lo + len ∉ (Finset.Ico lo (lo + len)).filter (Nat.Coprime m) := by simp
      rw [hb, if_pos rfl, if_pos hc, Finset.card_insert_of_notMem hnotmem2]
    · have hb : (Nat.gcd m (lo + len) == 1) = false := beq_false_of_ne hc
      rw [hb, if_neg Bool.false_ne_true, if_neg hc]

lemma phiFast_eq (m : ℕ) : phiFast m = m.totient := by
  dsimp only [phiFast]
  rw [phiSeg_eq, phiSeg_eq, Nat.totient]
  have h1 : 0 + m / 2 = m / 2 := Nat.zero_add _
  have h2 : m / 2 + (m - m / 2) = m := Nat.add_sub_of_le (Nat.div_le_self m 2)
  rw [h1, h2]
  have hdisj : Disjoint ((Finset.Ico 0 (m / 2)).filter (Nat.Coprime m))
      ((Finset.Ico (m / 2) m).filter (Nat.Coprime m)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  omega

def maskSeg (m lo len : ℕ) (acc : ℕ) : ℕ :=
  (List.range len).foldl
    (fun a i => if Nat.gcd m (lo + i) == 1 then a ||| (1 <<< (lo + i)) else a) acc

lemma testBit_maskSeg (m lo : ℕ) :
    ∀ len acc r : ℕ,
      (maskSeg m lo len acc).testBit r = true ↔
        acc.testBit r = true ∨ (lo ≤ r ∧ r < lo + len ∧ Nat.gcd m r = 1)
  | 0, acc, r => by
    unfold maskSeg
    simp only [List.range_zero, List.foldl_nil, Nat.add_zero]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1, h2, _⟩)
      · exact h
      · omega
  | len + 1, acc, r => by
    unfold maskSeg
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := testBit_maskSeg m lo len acc r
    unfold maskSeg at ih
    by_cases hg : Nat.gcd m (lo + len) = 1
    · have hb : (Nat.gcd m (lo + len) == 1) = true := beq_iff_eq.mpr hg
      simp only [hb, ↓reduceIte, Nat.testBit_lor, Bool.or_eq_true, testBit_one_shiftLeft]
      rw [ih]
      constructor
      · rintro ((ha | ⟨h1, h2, h3⟩) | heq)
        · exact Or.inl ha
        · exact Or.inr ⟨h1, by omega, h3⟩
        · subst heq
          exact Or.inr ⟨by omega, by omega, hg⟩
      · rintro (ha | ⟨h1, h2, h3⟩)
        · exact Or.inl (Or.inl ha)
        · by_cases heq : r = lo + len
          · exact Or.inr heq
          · exact Or.inl (Or.inr ⟨h1, by omega, h3⟩)
    · have hb : (Nat.gcd m (lo + len) == 1) = false := beq_false_of_ne hg
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro (ha | ⟨h1, h2, h3⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨h1, by omega, h3⟩
      · rintro (ha | ⟨h1, h2, h3⟩)
        · exact Or.inl ha
        · by_cases heq : r = lo + len
          · subst heq; exact absurd h3 hg
          · exact Or.inr ⟨h1, by omega, h3⟩

def targetMask (m : ℕ) : ℕ :=
  let h := m / 2
  maskSeg m h (m - h) (maskSeg m 0 h 0)

lemma testBit_targetMask {m r : ℕ} (hr : r < m) (hcop : Nat.gcd m r = 1) :
    (targetMask m).testBit r = true := by
  unfold targetMask
  rw [testBit_maskSeg, testBit_maskSeg]
  have hle : m / 2 ≤ m := Nat.div_le_self m 2
  by_cases h : r < m / 2
  · exact Or.inl (Or.inr ⟨Nat.zero_le _, by omega, hcop⟩)
  · exact Or.inr ⟨by omega, by omega, hcop⟩

def covChunk (m B : ℕ) (acc : ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun a p => if p ≤ B then a ||| (1 <<< (p % m)) else a) acc

lemma covChunk_sound (m B : ℕ) :
    ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → ∀ acc r : ℕ,
      (covChunk m B acc l).testBit r = true →
        acc.testBit r = true ∨ ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p % m = r
  | [], _, acc, r, h => Or.inl h
  | p :: ps, hprime, acc, r, h => by
    unfold covChunk at h
    simp only [List.foldl_cons] at h
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    rcases covChunk_sound m B ps hps _ r h with hacc | hex
    · by_cases hle : p ≤ B
      · simp only [hle, ↓reduceIte, Nat.testBit_lor, Bool.or_eq_true, testBit_one_shiftLeft] at hacc
        rcases hacc with ha | heq
        · exact Or.inl ha
        · exact Or.inr ⟨p, hp, hle, heq.symm⟩
      · simp only [hle, ↓reduceIte] at hacc
        exact Or.inl hacc
    · exact Or.inr hex

def covChunks (m B target : ℕ) : ℕ → List (List ℕ) → ℕ
  | acc, [] => acc
  | acc, c :: cs =>
    if (acc &&& target) == target then acc
    else covChunks m B target (covChunk m B acc c) cs

lemma covChunks_sound (m B target : ℕ) :
    ∀ cs : List (List ℕ), (∀ c ∈ cs, ∀ p ∈ c, p.Prime) → ∀ acc r : ℕ,
      (covChunks m B target acc cs).testBit r = true →
        acc.testBit r = true ∨ ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p % m = r
  | [], _, acc, r, h => Or.inl h
  | c :: cs, hprime, acc, r, h => by
    unfold covChunks at h
    by_cases hdone : ((acc &&& target) == target) = true
    · simp only [hdone, ↓reduceIte] at h
      exact Or.inl h
    · simp only [hdone, ↓reduceIte] at h
      have hc := hprime c (List.mem_cons_self ..)
      have hcs : ∀ c2 ∈ cs, ∀ p ∈ c2, p.Prime := fun c2 hc2 => hprime c2 (List.mem_cons_of_mem c hc2)
      rcases covChunks_sound m B target cs hcs _ r h with h1 | h2
      · exact covChunk_sound m B c hc acc r h1
      · exact Or.inr h2

def checkM (m : ℕ) : Bool :=
  let ph := phiFast m
  let k := log2Floor m
  let B := (69 * ph * k) ^ 2 / 10000
  let tgt := targetMask m
  let cov := covChunks m B tgt 0 allPrimes
  (cov &&& tgt) == tgt

def checkRange (lo len : ℕ) : Bool :=
  (List.range len).all (fun i => checkM (lo + i))

set_option maxRecDepth 4096 in
theorem checkR0 : checkRange 4 30 = true := by decide
set_option maxRecDepth 4096 in
theorem checkR1 : checkRange 34 30 = true := by decide
set_option maxRecDepth 4096 in
theorem checkR2 : checkRange 64 30 = true := by decide
set_option maxRecDepth 4096 in
theorem checkR3 : checkRange 94 30 = true := by decide
set_option maxRecDepth 4096 in
theorem checkR4 : checkRange 124 30 = true := by decide
set_option maxRecDepth 4096 in
theorem checkR5 : checkRange 154 30 = true := by decide
set_option maxRecDepth 4096 in
theorem checkR6 : checkRange 184 30 = true := by decide
set_option maxRecDepth 4096 in
theorem checkR7 : checkRange 214 30 = true := by decide
set_option maxRecDepth 4096 in
theorem checkR8 : checkRange 244 30 = true := by decide
set_option maxRecDepth 4096 in
theorem checkR9 : checkRange 274 27 = true := by decide

lemma checkM_true {m : ℕ} (h4 : 4 ≤ m) (hle : m ≤ 300) : checkM m = true := by
  by_cases h0 : m < 34
  · have h := List.all_eq_true.mp checkR0 (m - 4) (List.mem_range.mpr (by omega))
    rwa [show 4 + (m - 4) = m by omega] at h
  · by_cases h1 : m < 64
    · have h := List.all_eq_true.mp checkR1 (m - 34) (List.mem_range.mpr (by omega))
      rwa [show 34 + (m - 34) = m by omega] at h
    · by_cases h2 : m < 94
      · have h := List.all_eq_true.mp checkR2 (m - 64) (List.mem_range.mpr (by omega))
        rwa [show 64 + (m - 64) = m by omega] at h
      · by_cases h3 : m < 124
        · have h := List.all_eq_true.mp checkR3 (m - 94) (List.mem_range.mpr (by omega))
          rwa [show 94 + (m - 94) = m by omega] at h
        · by_cases h4b : m < 154
          · have h := List.all_eq_true.mp checkR4 (m - 124) (List.mem_range.mpr (by omega))
            rwa [show 124 + (m - 124) = m by omega] at h
          · by_cases h5 : m < 184
            · have h := List.all_eq_true.mp checkR5 (m - 154) (List.mem_range.mpr (by omega))
              rwa [show 154 + (m - 154) = m by omega] at h
            · by_cases h6 : m < 214
              · have h := List.all_eq_true.mp checkR6 (m - 184) (List.mem_range.mpr (by omega))
                rwa [show 184 + (m - 184) = m by omega] at h
              · by_cases h7 : m < 244
                · have h := List.all_eq_true.mp checkR7 (m - 214) (List.mem_range.mpr (by omega))
                  rwa [show 214 + (m - 214) = m by omega] at h
                · by_cases h8 : m < 274
                  · have h := List.all_eq_true.mp checkR8 (m - 244) (List.mem_range.mpr (by omega))
                    rwa [show 244 + (m - 244) = m by omega] at h
                  · have h := List.all_eq_true.mp checkR9 (m - 274) (List.mem_range.mpr (by omega))
                    rwa [show 274 + (m - 274) = m by omega] at h

lemma bound_real_le {m s : ℕ} (h4 : 4 ≤ m)
    (hs : s ≤ (69 * m.totient * log2Floor m) ^ 2 / 10000) :
    (s : ℝ) ≤ ((m.totient : ℝ) * Real.log (m : ℝ)) ^ 2 := by
  have h10k : 10000 * s ≤ (69 * m.totient * log2Floor m) ^ 2 := by
    have := Nat.mul_le_mul_left 10000 hs
    exact this.trans (Nat.mul_div_le _ _)
  have h10kR : (10000 : ℝ) * (s : ℝ) ≤ ((69 : ℝ) * (m.totient : ℝ) * (log2Floor m : ℝ)) ^ 2 := by
    exact_mod_cast h10k
  have hpow : ((2 : ℝ) ^ log2Floor m) ≤ (m : ℝ) := by
    exact_mod_cast two_pow_log2Floor_le h4
  have hlog : (log2Floor m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hstep : (69 / 100 : ℝ) * (m.totient : ℝ) * (log2Floor m : ℝ) ≤
      (m.totient : ℝ) * Real.log (m : ℝ) := by
    have h1 : (69 / 100 : ℝ) * (log2Floor m : ℝ) ≤ Real.log (m : ℝ) :=
      le_trans (by nlinarith) hlog
    nlinarith [Nat.cast_nonneg (α := ℝ) m.totient]
  have hsq : ((69 / 100 : ℝ) * (m.totient : ℝ) * (log2Floor m : ℝ)) ^ 2 ≤
      ((m.totient : ℝ) * Real.log (m : ℝ)) ^ 2 := by
    have hnn : 0 ≤ (69 / 100 : ℝ) * (m.totient : ℝ) * (log2Floor m : ℝ) := by positivity
    exact pow_le_pow_left₀ hnn hstep 2
  linarith

end OMA.P_OeisA135508_R2_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R2_H2_R2_H1_R1.H1 := by
  intro m b hmle hmgt hcop
  open OMA.P_OeisA135508_R2_H2_R2_H1_R1_H1 in
  have h4 : 4 ≤ m := by omega
  have hcm : checkM m = true := checkM_true h4 hmle
  unfold checkM at hcm
  simp only [beq_iff_eq] at hcm
  let r := b % m
  have hr_lt : r < m := Nat.mod_lt b (by omega)
  have hcop_r : Nat.gcd m r = 1 := by
    rw [Nat.gcd_comm m (b % m), ← Nat.gcd_rec m b, Nat.gcd_comm]
    exact hcop
  have htgt : (targetMask m).testBit r = true := testBit_targetMask hr_lt hcop_r
  have hbit : (covChunks m ((69 * phiFast m * log2Floor m) ^ 2 / 10000) (targetMask m) 0 allPrimes).testBit r = true := by
    have hland : ((covChunks m ((69 * phiFast m * log2Floor m) ^ 2 / 10000) (targetMask m) 0 allPrimes) &&& targetMask m).testBit r = true := by
      rw [hcm]
      exact htgt
    rw [Nat.testBit_land, Bool.and_eq_true] at hland
    exact hland.1
  rcases covChunks_sound m ((69 * phiFast m * log2Floor m) ^ 2 / 10000) (targetMask m) allPrimes allPrimes_prime 0 r hbit with h0 | ⟨s, hs_prime, hs_le, hs_mod⟩
  · simp at h0
  · rw [phiFast_eq] at hs_le
    refine ⟨s, hs_prime, ?_, bound_real_le h4 hs_le⟩
    exact hs_mod
