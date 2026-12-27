import OMAReductions.R_OeisA210186_conjecture_1_R2_H2_R1

-- Step OeisA210186.conjecture_1.R2.H2.R1.H1: hypothesis H1 of reduction OeisA210186.conjecture_1.R2.H2.R1
-- Credit: @benfavre

namespace OMA.S_OeisA210186_R2_H2_R1_H1

open OeisA210186

private def noDivFuel : ℕ → ℕ → ℕ → Bool
  | 0, p, d => decide (p < d * d)
  | fuel + 1, p, d =>
    if p < d * d then true
    else if p % d == 0 then false
    else noDivFuel fuel p (d + 1)

private lemma noDivFuel_spec :
    ∀ (fuel p d : ℕ), 2 ≤ d → noDivFuel fuel p d = true →
      ∀ k : ℕ, d ≤ k → k * k ≤ p → ¬ k ∣ p
  | 0, p, d, _, hnd => by
    simp only [noDivFuel, decide_eq_true_eq] at hnd
    intro k hdk hkk
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | fuel + 1, p, d, hd, hnd => by
    simp only [noDivFuel] at hnd
    split_ifs at hnd with h1 h2
    · intro k hdk hkk
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · intro k hdk hkk hdiv
      rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
      · exact h2 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdiv))
      · exact noDivFuel_spec fuel p (d + 1) (by omega) hnd k (by omega) hkk hdiv

private lemma not_prime_of_noDivFuel_false :
    ∀ (fuel p d : ℕ), 2 ≤ d → d ≤ p → p < (d + fuel) * (d + fuel) →
      noDivFuel fuel p d = false → ¬ p.Prime
  | 0, p, d, _, _, hlt, hnd => by
    simp only [noDivFuel, decide_eq_false_iff_not] at hnd
    simp only [Nat.add_zero] at hlt
    exact absurd hlt hnd
  | fuel + 1, p, d, hd, hdp, hlt, hnd => by
    simp only [noDivFuel] at hnd
    split_ifs at hnd with h1 h2
    · intro hp
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
      · omega
      · subst h
        have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
        omega
    · have hdp' : d + 1 ≤ p := by
        by_contra h
        have heq : d = p := by omega
        subst heq
        have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
        omega
      have hlt' : p < (d + 1 + fuel) * (d + 1 + fuel) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlt
      exact not_prime_of_noDivFuel_false fuel p (d + 1) (by omega) hdp' hlt' hnd

private def isPrimeFast (p : ℕ) : Bool :=
  decide (2 ≤ p) && noDivFuel 60 p 2

private lemma prime_of_isPrimeFast (p : ℕ) (h : isPrimeFast p = true) : p.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun k hk2 hkp hdiv => ?_⟩
  rcases le_or_gt (k * k) p with hle | hgt
  · exact noDivFuel_spec 60 p 2 (by decide) h.2 k hk2 hle hdiv
  · obtain ⟨q, hq⟩ := hdiv
    have hq2 : 2 ≤ q := by
      by_contra hh
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> nlinarith
    have hqq : q * q ≤ p := by nlinarith
    exact noDivFuel_spec 60 p 2 (by decide) h.2 q hq2 hqq ⟨k, by linarith⟩

private lemma not_prime_of_isPrimeFast_false (p : ℕ) (hp : p < 3000)
    (h : isPrimeFast p = false) : ¬ p.Prime := by
  simp only [isPrimeFast, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  rcases h with hlt | hnd
  · intro hpr
    exact hlt hpr.two_le
  · by_cases hp2 : 2 ≤ p
    · exact not_prime_of_noDivFuel_false 60 p 2 (by decide) hp2 (by omega) hnd
    · intro hpr
      exact hp2 hpr.two_le

private def allNonPrime : ℕ → ℕ → Bool
  | _, 0 => true
  | x, fuel + 1 => !isPrimeFast x && allNonPrime (x + 1) fuel

private lemma allNonPrime_spec :
    ∀ (x fuel : ℕ), x + fuel ≤ 3000 → allNonPrime x fuel = true →
      ∀ y : ℕ, x ≤ y → y < x + fuel → ¬ y.Prime
  | _, 0, _, _, y, h1, h2 => by omega
  | x, fuel + 1, hbd, h, y, h1, h2 => by
    simp only [allNonPrime, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact not_prime_of_isPrimeFast_false x (by omega) h.1
    · exact allNonPrime_spec (x + 1) fuel (by omega) h.2 y (by omega) (by omega)

private def checkPrimeList : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, p :: rest =>
    decide (prev < p ∧ p < 3000) &&
    isPrimeFast p &&
    allNonPrime (prev + 1) (p - (prev + 1)) &&
    checkPrimeList p rest

private lemma count_prime_range_eq (a b : ℕ) (hab : a ≤ b)
    (hnone : ∀ y, a ≤ y → y < b → ¬ y.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · simp [Nat.count_succ, hnone b (by omega) (by omega),
        ih (by omega) (fun y h1 h2 => hnone y h1 (by omega))]

private lemma checkPrimeList_spec :
    ∀ (L : List ℕ) (prev c : ℕ),
      Nat.count Nat.Prime (prev + 1) = c →
      checkPrimeList prev L = true →
      (∀ k : ℕ, (hk : k < L.length) → Nat.nth Nat.Prime (c + k) = L[k]) ∧
      (∀ y : ℕ, prev < y → y ≤ L.getLastD prev → y.Prime → ∃ k : ℕ, ∃ hk : k < L.length, L[k] = y)
  | [], prev, _, _, _ => by
    refine ⟨fun k hk => by simp at hk, fun y h1 h2 _ => by simp [List.getLastD] at h2; omega⟩
  | p :: rest, prev, c, hcnt, hchk => by
    simp only [checkPrimeList, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hlt, hbd⟩, hp_fast⟩, hgap⟩, hrest⟩
    have hp : p.Prime := prime_of_isPrimeFast p hp_fast
    have hnone : ∀ y, prev + 1 ≤ y → y < p → ¬ y.Prime := by
      intro y h1 h2
      exact allNonPrime_spec (prev + 1) (p - (prev + 1)) (by omega) hgap y h1 (by omega)
    have hcnt_p : Nat.count Nat.Prime p = c := by
      rw [count_prime_range_eq (prev + 1) p (by omega) hnone, hcnt]
    have hnth_p : Nat.nth Nat.Prime c = p := by
      rw [← hcnt_p]
      exact Nat.nth_count hp
    have hcnt_p1 : Nat.count Nat.Prime (p + 1) = c + 1 := by
      rw [Nat.count_succ, if_pos hp, hcnt_p]
    have hrec := checkPrimeList_spec rest p (c + 1) hcnt_p1 hrest
    refine ⟨?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simpa using hnth_p
      | succ k' =>
        have hk' : k' < rest.length := by simpa using hk
        have hstep := hrec.1 k' hk'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep
    · intro y h1 h2 hypr
      rcases lt_trichotomy y p with hlt' | rfl | hgt'
      · exact absurd hypr (hnone y (by omega) hlt')
      · exact ⟨0, by simp, rfl⟩
      · have hlast : (p :: rest).getLastD prev = rest.getLastD p := by
          cases rest <;> simp [List.getLastD]
        rw [hlast] at h2
        obtain ⟨k', hk', heq⟩ := hrec.2 y hgt' h2 hypr
        exact ⟨k' + 1, by simpa using hk', by simpa using heq⟩

private def pChunk0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197]
private def pChunk1 : List ℕ := [199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463]
private def pChunk2 : List ℕ := [467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]
private def pChunk3 : List ℕ := [769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069]
private def pChunk4 : List ℕ := [1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427]
private def pChunk5 : List ℕ := [1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733]
private def pChunk6 : List ℕ := [1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087]
private def pChunk7 : List ℕ := [2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423]
private def pChunk8 : List ℕ := [2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777]

private def primes404 : List ℕ :=
  pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8

set_option maxRecDepth 20000 in
private lemma primes404_len : primes404.length = 404 := rfl

set_option maxRecDepth 20000 in
private lemma primes404_last : primes404.getLastD 1 = 2777 := rfl

set_option maxRecDepth 20000 in
private lemma primes404_ok : checkPrimeList 1 primes404 = true := by decide

private lemma primes404_nth (k : ℕ) (hk : k < 404) :
    Nat.nth Nat.Prime k = primes404[k]'(by rw [primes404_len]; exact hk) := by
  have h := (checkPrimeList_spec primes404 1 0 (by decide) primes404_ok).1 k
    (by rw [primes404_len]; exact hk)
  simpa using h

private lemma mem_primes404_of_prime (p : ℕ) (hp : p.Prime) (hbd : p ≤ 2787) :
    ∃ r : ℕ, ∃ hr : r < 404, primes404[r]'(by rw [primes404_len]; exact hr) = p := by
  have hgap : allNonPrime 2778 10 = true := by decide
  have hle : p ≤ 2777 := by
    by_contra hgt
    exact allNonPrime_spec 2778 10 (by decide) hgap p (by omega) (by omega) hp
  have h := (checkPrimeList_spec primes404 1 0 (by decide) primes404_ok).2 p hp.one_lt
    (by rw [primes404_last]; exact hle) hp
  obtain ⟨r, hr, heq⟩ := h
  exact ⟨r, by rw [primes404_len] at hr; exact hr, heq⟩

private def primModGo (m : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0, acc, _ => acc
  | _, acc, [] => acc
  | k + 1, acc, p :: rest => primModGo m k ((acc * p) % m) rest

private lemma primModGo_eq (m : ℕ) :
    ∀ (k start : ℕ) (ps : List ℕ),
      k ≤ ps.length →
      (∀ t : ℕ, (ht : t < ps.length) → ps[t] = Nat.nth Nat.Prime (start + t)) →
      primModGo m k (Nat.kthPrimorial start % m) ps = Nat.kthPrimorial (start + k) % m
  | 0, start, _, _, _ => by simp [primModGo]
  | k + 1, _, [], hk, _ => by simp at hk
  | k + 1, start, p :: rest, hk, hps => by
    simp only [primModGo]
    have hp0 : p = Nat.nth Nat.Prime start := by
      have h0 := hps 0 (by simp)
      simpa using h0
    have hacc : (Nat.kthPrimorial start % m * p) % m = Nat.kthPrimorial (start + 1) % m := by
      rw [Nat.kthPrimorial_succ, hp0, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hacc]
    have hrest : ∀ t : ℕ, (ht : t < rest.length) → rest[t] = Nat.nth Nat.Prime (start + 1 + t) := by
      intro t ht
      have h := hps (t + 1) (by simpa using ht)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    have hrec := primModGo_eq m k (start + 1) rest (by simpa using hk) hrest
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private def primMod (m k : ℕ) : ℕ := primModGo m k (1 % m) primes404

private lemma primMod_eq (m k : ℕ) (hk : k ≤ 404) :
    primMod m k = Nat.kthPrimorial k % m := by
  have h := primModGo_eq m k 0 primes404 (by rw [primes404_len]; exact hk)
    (fun t ht => by
      have ht' : t < 404 := by rw [primes404_len] at ht; exact ht
      simpa using (primes404_nth t ht').symm)
  simpa [primMod, Nat.kthPrimorial_zero] using h

private def avoidBitset (M : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | _ + 1, _, _, [] => false
  | n + 1, acc, seen, p :: rest =>
    let r := (acc * p) % M
    let need := if r = 0 then 0 else M - r
    if seen.testBit need then false
    else avoidBitset M n r (seen ||| (1 <<< r)) rest

private lemma avoidBitset_spec (M : ℕ) (hM : 0 < M) :
    ∀ (n start seen : ℕ) (ps : List ℕ),
      n ≤ ps.length →
      (∀ t : ℕ, (ht : t < ps.length) → ps[t] = Nat.nth Nat.Prime (start + t)) →
      (∀ i : ℕ, 1 ≤ i → i ≤ start → seen.testBit (Nat.kthPrimorial i % M) = true) →
      (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ start → ¬ M ∣ Nat.kthPrimorial i + Nat.kthPrimorial j) →
      avoidBitset M n (Nat.kthPrimorial start % M) seen ps = true →
      ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ start + n → ¬ M ∣ Nat.kthPrimorial i + Nat.kthPrimorial j
  | 0, _, _, _, _, _, _, hprev, _ => by simpa using hprev
  | _ + 1, _, _, [], hn, _, _, _, _ => by simp at hn
  | n + 1, start, seen, p :: rest, hn, hps, hseen, hprev, havoid => by
    simp only [avoidBitset] at havoid
    have hp0 : p = Nat.nth Nat.Prime start := by
      have h0 := hps 0 (by simp)
      simpa using h0
    have hr : (Nat.kthPrimorial start % M * p) % M = Nat.kthPrimorial (start + 1) % M := by
      rw [Nat.kthPrimorial_succ, hp0, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hr] at havoid
    by_cases hbit : seen.testBit (if Nat.kthPrimorial (start + 1) % M = 0 then 0 else M - Nat.kthPrimorial (start + 1) % M) = true
    · simp [hbit] at havoid
    · simp only [hbit] at havoid
      set r := Nat.kthPrimorial (start + 1) % M
      have hr_lt : r < M := Nat.mod_lt _ hM
      have hseen' : ∀ i : ℕ, 1 ≤ i → i ≤ start + 1 →
          (seen ||| (1 <<< r)).testBit (Nat.kthPrimorial i % M) = true := by
        intro i hi1 hist
        rw [Nat.testBit_or]
        rcases lt_or_eq_of_le hist with hlt | rfl
        · rw [hseen i hi1 (by omega)]
          simp
        · simp [Nat.testBit_shiftLeft, r]
      have hprev' : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ start + 1 →
          ¬ M ∣ Nat.kthPrimorial i + Nat.kthPrimorial j := by
        intro i j hi1 hij hjst
        rcases lt_or_eq_of_le hjst with hlt | rfl
        · exact hprev i j hi1 hij (by omega)
        · intro hdvd
          have hmod0 : (Nat.kthPrimorial i + Nat.kthPrimorial (start + 1)) % M = 0 :=
            Nat.mod_eq_zero_of_dvd hdvd
          have hi_lt : Nat.kthPrimorial i % M < M := Nat.mod_lt _ hM
          have hsum_mod : (Nat.kthPrimorial i % M + r) % M = 0 := by
            rw [← Nat.add_mod]
            exact hmod0
          have heq_need : Nat.kthPrimorial i % M = (if r = 0 then 0 else M - r) := by
            split_ifs with hr0
            · rw [hr0, Nat.add_zero, Nat.mod_eq_of_lt hi_lt] at hsum_mod
              exact hsum_mod
            · have hpos : 0 < Nat.kthPrimorial i % M + r := by omega
              have hlt2M : Nat.kthPrimorial i % M + r < 2 * M := by omega
              have hdvd' : M ∣ Nat.kthPrimorial i % M + r := Nat.dvd_of_mod_eq_zero hsum_mod
              obtain ⟨q, hq⟩ := hdvd'
              have hq1 : q = 1 := by nlinarith
              rw [hq1, mul_one] at hq
              omega
          have ht := hseen i hi1 (by omega)
          rw [heq_need] at ht
          exact hbit ht
      have hrest : ∀ t : ℕ, (ht : t < rest.length) → rest[t] = Nat.nth Nat.Prime (start + 1 + t) := by
        intro t ht
        have h := hps (t + 1) (by simpa using ht)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      have hrec := avoidBitset_spec M hM n (start + 1) (seen ||| (1 <<< r)) rest
        (by simpa using hn) hrest hseen' hprev' havoid
      intro i j hi1 hij hjbd
      exact hrec i j hi1 hij (by omega)

private lemma a_le_of_avoid (N M : ℕ) (hN : N ≤ 404) (hM : 1 < M)
    (havoid : avoidBitset M N (1 % M) 0 primes404 = true) :
    ∀ n : ℕ, n ≤ N → a n ≤ M := by
  have hno := avoidBitset_spec M (by omega) N 0 0 primes404
    (by rw [primes404_len]; exact hN)
    (fun t ht => by
      have ht' : t < 404 := by rw [primes404_len] at ht; exact ht
      simpa using (primes404_nth t ht').symm)
    (fun i hi1 hi0 => by omega)
    (fun i j hi1 hij hj0 => by omega)
    (by simpa [Nat.kthPrimorial_zero] using havoid)
  intro n hn
  unfold a
  exact Nat.sInf_le ⟨hM, fun i j hi1 hij hjn => hno i j hi1 hij (by simpa using le_trans hjn hn)⟩

private lemma a_not_dvd (n i j : ℕ) (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n) :
    ¬ a n ∣ Nat.kthPrimorial i + Nat.kthPrimorial j := by
  have hne : {m : ℕ | 1 < m ∧
      ∀ u v : ℕ, 1 ≤ u → u < v → v ≤ n → ¬ m ∣ Nat.kthPrimorial u + Nat.kthPrimorial v}.Nonempty := by
    refine ⟨2 * Nat.kthPrimorial n + 1, ?_, ?_⟩
    · have hpos : 0 < Nat.kthPrimorial n := by
        unfold Nat.kthPrimorial
        exact Finset.prod_pos fun k _ => (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos
      omega
    · intro u v hu huv hvn hdvd
      have hle_u : Nat.kthPrimorial u ≤ Nat.kthPrimorial n := by
        apply Nat.le_of_dvd
        · unfold Nat.kthPrimorial
          exact Finset.prod_pos fun k _ => (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos
        · unfold Nat.kthPrimorial
          apply Finset.prod_dvd_prod_of_subset
          exact Finset.range_mono (by omega)
      have hle_v : Nat.kthPrimorial v ≤ Nat.kthPrimorial n := by
        apply Nat.le_of_dvd
        · unfold Nat.kthPrimorial
          exact Finset.prod_pos fun k _ => (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos
        · unfold Nat.kthPrimorial
          apply Finset.prod_dvd_prod_of_subset
          exact Finset.range_mono hvn
      have hsum_pos : 0 < Nat.kthPrimorial u + Nat.kthPrimorial v := by
        have : 0 < Nat.kthPrimorial u := by
          unfold Nat.kthPrimorial
          exact Finset.prod_pos fun k _ => (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos
        omega
      have := Nat.le_of_dvd hsum_pos hdvd
      omega
  exact (Nat.sInf_mem hne).2 i j hi1 hij hjn

private def stair : List (ℕ × ℕ × ℕ) := [
  (2, 2, 3), (3, 3, 5), (4, 4, 7), (5, 5, 11), (6, 6, 19),
  (7, 9, 23), (10, 10, 47), (11, 11, 59), (12, 12, 61), (13, 15, 71),
  (16, 21, 101), (22, 30, 113), (31, 48, 223), (49, 50, 487), (51, 59, 661),
  (60, 65, 719), (66, 75, 811), (76, 86, 947), (87, 94, 1327), (95, 115, 1621),
  (116, 116, 2039), (117, 125, 2161), (126, 126, 2377), (127, 127, 2381), (128, 139, 2699),
  (140, 142, 2957), (143, 144, 3011), (145, 156, 3607), (157, 178, 3727), (179, 182, 4093),
  (183, 192, 4549), (193, 213, 4649), (214, 235, 5939), (236, 258, 6473), (259, 302, 8363)
]

private def upperGo : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 8363
  | (_, hi, M) :: rest, n => if n ≤ hi then M else upperGo rest n

private def upper (n : ℕ) : ℕ :=
  if n < 2 then 0 else upperGo stair n

private def checkStair : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | prevM, expectLo, [] => decide (expectLo = 303 ∧ prevM ≤ 8363)
  | prevM, expectLo, (lo, hi, M) :: rest =>
    decide (lo = expectLo ∧ 2 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 302 ∧ 1 < M ∧ prevM ≤ M ∧ M ≤ 8363 ∧
      M < 7 * primes404.getD (lo - 1) 0) &&
    avoidBitset M hi (1 % M) 0 primes404 &&
    checkStair M (hi + 1) rest

set_option maxRecDepth 20000 in
private lemma stair_ok : checkStair 0 2 stair = true := by decide

private lemma upperGo_spec :
    ∀ (L : List (ℕ × ℕ × ℕ)) (prevM expectLo : ℕ),
      checkStair prevM expectLo L = true →
      (∀ n : ℕ, expectLo ≤ n → n ≤ 302 →
        a n ≤ upperGo L n ∧ upperGo L n ≤ 8363 ∧
        upperGo L n < 7 * Nat.nth Nat.Prime (n - 1)) ∧
      (∀ n₁ n₂ : ℕ, expectLo ≤ n₁ → n₁ ≤ n₂ → n₂ ≤ 302 → upperGo L n₁ ≤ upperGo L n₂) ∧
      (∀ n : ℕ, expectLo ≤ n → n ≤ 302 → prevM ≤ upperGo L n)
  | [], prevM, expectLo, hchk => by
    simp only [checkStair, decide_eq_true_eq] at hchk
    exact ⟨fun n h1 h2 => by omega, fun n₁ n₂ h1 h2 h3 => by omega, fun n h1 h2 => by omega⟩
  | (lo, hi, M) :: rest, prevM, expectLo, hchk => by
    simp only [checkStair, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨rfl, hlo2, hlohi, hhi302, hM1, hprevM, hM8363, hM7⟩, havoid⟩, hrest⟩
    have hlo_lt404 : lo - 1 < 404 := by omega
    have hgetD : primes404.getD (lo - 1) 0 = Nat.nth Nat.Prime (lo - 1) := by
      have hlen : lo - 1 < primes404.length := by rw [primes404_len]; exact hlo_lt404
      rw [List.getD_eq_getElem _ _ hlen, ← primes404_nth (lo - 1) hlo_lt404]
    rw [hgetD] at hM7
    have haM : ∀ n : ℕ, n ≤ hi → a n ≤ M := a_le_of_avoid hi M (by omega) hM1 havoid
    have hrec := upperGo_spec rest M (hi + 1) hrest
    refine ⟨?_, ?_, ?_⟩
    · intro n hn1 hn2
      simp only [upperGo]
      split_ifs with hnhi
      · have hmono : Nat.nth Nat.Prime (lo - 1) ≤ Nat.nth Nat.Prime (n - 1) :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
        exact ⟨haM n hnhi, hM8363, by omega⟩
      · exact hrec.1 n (by omega) hn2
    · intro n₁ n₂ hn1 h12 hn2
      simp only [upperGo]
      split_ifs with h1 h2
      · exact le_rfl
      · exact hrec.2.2 n₂ (by omega) hn2
      · omega
      · exact hrec.2.1 n₁ n₂ (by omega) h12 hn2
    · intro n hn1 hn2
      simp only [upperGo]
      split_ifs with hnhi
      · exact hprevM
      · exact le_trans hprevM (hrec.2.2 n (by omega) hn2)

private lemma upper_spec (n : ℕ) (hn2 : 2 ≤ n) (hn302 : n ≤ 302) :
    a n ≤ upper n ∧ upper n ≤ 8363 ∧ upper n < 7 * Nat.nth Nat.Prime (n - 1) := by
  have h := (upperGo_spec stair 0 2 stair_ok).1 n hn2 hn302
  simpa [upper, show ¬ n < 2 by omega] using h

private lemma upper_mono (n₁ n₂ : ℕ) (h1 : 2 ≤ n₁) (h12 : n₁ ≤ n₂) (h2 : n₂ ≤ 302) :
    upper n₁ ≤ upper n₂ := by
  have h := (upperGo_spec stair 0 2 stair_ok).2.1 n₁ n₂ h1 h12 h2
  simpa [upper, show ¬ n₁ < 2 by omega, show ¬ n₂ < 2 by omega] using h

private def checkHitEntry (mult r p : ℕ) (h : ℕ × ℕ × ℕ) : Bool :=
  let (nm, i, j) := h
  let m := mult * p
  if nm == 0 then
    decide (upper (min 302 (r + 1)) < m)
  else
    decide (2 ≤ nm ∧ nm ≤ 302 ∧ (nm = 2 ∨ upper (nm - 1) < m) ∧ 1 ≤ i ∧ i < j ∧ j ≤ nm) &&
    ((primMod m i + primMod m j) % m == 0)

private def checkHitChunk (mult : ℕ) : ℕ → List ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [], [] => true
  | r, p :: ps, h :: hs => checkHitEntry mult r p h && checkHitChunk mult (r + 1) ps hs
  | _, _, _ => false

private lemma checkHitChunk_append (mult : ℕ) :
    ∀ (r : ℕ) (ps1 ps2 : List ℕ) (hs1 hs2 : List (ℕ × ℕ × ℕ)),
      checkHitChunk mult r ps1 hs1 = true →
      checkHitChunk mult (r + ps1.length) ps2 hs2 = true →
      checkHitChunk mult r (ps1 ++ ps2) (hs1 ++ hs2) = true
  | r, [], ps2, [], hs2, _, h2 => by simpa using h2
  | _, [], _, _ :: _, _, h1, _ => by simp [checkHitChunk] at h1
  | _, _ :: _, _, [], _, h1, _ => by simp [checkHitChunk] at h1
  | r, p :: ps1, ps2, h :: hs1, hs2, h1, h2 => by
    simp only [checkHitChunk, Bool.and_eq_true] at h1
    simp only [List.cons_append, checkHitChunk, Bool.and_eq_true]
    refine ⟨h1.1, ?_⟩
    have h2' : checkHitChunk mult (r + 1 + ps1.length) ps2 hs2 = true := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2
    exact checkHitChunk_append mult (r + 1) ps1 ps2 hs1 hs2 h1.2 h2'

private lemma checkHitChunk_spec (mult : ℕ) :
    ∀ (r : ℕ) (ps : List ℕ) (hs : List (ℕ × ℕ × ℕ)),
      checkHitChunk mult r ps hs = true →
      ∀ (k : ℕ) (hk : k < ps.length),
        let p := ps[k]
        let m := mult * p
        upper (min 302 (r + k + 1)) < m ∨
        ∃ nm i j : ℕ, 2 ≤ nm ∧ nm ≤ 302 ∧ (nm = 2 ∨ upper (nm - 1) < m) ∧
          1 ≤ i ∧ i < j ∧ j ≤ nm ∧ m ∣ Nat.kthPrimorial i + Nat.kthPrimorial j
  | _, [], [], _, _, hk => by simp at hk
  | _, [], _ :: _, h, _, _ => by simp [checkHitChunk] at h
  | _, _ :: _, [], h, _, _ => by simp [checkHitChunk] at h
  | r, p :: ps, h :: hs, hchk, 0, _ => by
    simp only [checkHitChunk, Bool.and_eq_true] at hchk
    rcases h with ⟨nm, i, j⟩
    simp only [checkHitEntry] at hchk
    have h1 := hchk.1
    split_ifs at h1 with hnm0
    · left
      simp only [decide_eq_true_eq] at h1
      simpa using h1
    · right
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      rcases h1 with ⟨⟨hnm2, hnm302, hup, hi1, hij, hjnm⟩, hmod0⟩
      refine ⟨nm, i, j, hnm2, hnm302, hup, hi1, hij, hjnm, ?_⟩
      rw [primMod_eq (mult * p) i (by omega), primMod_eq (mult * p) j (by omega), ← Nat.add_mod] at hmod0
      exact Nat.dvd_of_mod_eq_zero hmod0
  | r, _ :: ps, _ :: hs, hchk, k + 1, hk => by
    simp only [checkHitChunk, Bool.and_eq_true] at hchk
    have hk' : k < ps.length := by simpa using hk
    have hrec := checkHitChunk_spec mult (r + 1) ps hs hchk.2 k hk'
    have hshift : r + 1 + k + 1 = r + (k + 1) + 1 := by omega
    simpa [hshift] using hrec

private def h3Chunk0 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)
]

set_option maxRecDepth 20000 in
private lemma h3Chunk0_ok : checkHitChunk 3 0 pChunk0 h3Chunk0 = true := by decide

private def h3Chunk1 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)
]

set_option maxRecDepth 20000 in
private lemma h3Chunk1_ok : checkHitChunk 3 45 pChunk1 h3Chunk1 = true := by decide

private def h3Chunk2 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (95,5,40), (95,18,22), (95,2,27), (95,16,27), (95,18,24),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (116,11,19), (116,7,24),
  (116,15,45), (116,5,32), (116,17,31), (116,26,60), (116,13,27), (116,21,24), (117,24,28), (117,4,35), (117,3,17),
  (117,14,25), (117,64,66), (126,15,21), (126,28,38), (126,23,37), (126,6,9), (126,14,38), (126,9,26), (126,26,30)
]

set_option maxRecDepth 20000 in
private lemma h3Chunk2_ok : checkHitChunk 3 90 pChunk2 h3Chunk2 = true := by decide

private def h3Chunk3 : List (ℕ × ℕ × ℕ) := [
  (126,6,22), (126,9,42), (126,15,26), (128,11,27), (128,6,17), (128,66,76), (128,4,46), (128,20,31), (128,14,53),
  (128,21,52), (128,13,24), (128,4,31), (128,14,44), (128,17,71), (128,33,35), (128,28,40), (128,7,49), (128,2,25),
  (128,4,21), (140,9,23), (140,17,64), (140,17,31), (140,38,47), (140,11,30), (140,54,67), (140,33,87), (140,23,28),
  (140,7,46), (140,23,54), (140,8,61), (140,43,53), (143,30,73), (143,8,43), (145,20,37), (145,21,27), (145,7,23),
  (145,23,26), (145,21,72), (145,15,25), (145,8,15), (145,23,48), (145,2,26), (145,55,70), (145,31,55), (145,13,58)
]

set_option maxRecDepth 20000 in
private lemma h3Chunk3_ok : checkHitChunk 3 135 pChunk3 h3Chunk3 = true := by decide

private def h3Chunk4 : List (ℕ × ℕ × ℕ) := [
  (145,47,56), (145,46,86), (145,13,16), (145,15,19), (145,29,40), (145,15,18), (145,32,48), (145,5,9), (145,27,36),
  (145,9,44), (145,25,29), (145,5,47), (145,13,29), (145,23,30), (145,9,24), (145,22,78), (145,9,61), (157,7,56),
  (157,18,44), (157,7,28), (157,16,58), (157,2,49), (157,49,79), (179,7,47), (179,33,42), (179,15,23), (179,23,32),
  (179,34,38), (179,23,45), (179,21,60), (179,20,75), (179,35,53), (179,41,54), (179,3,86), (179,7,40), (179,22,32),
  (179,78,95), (179,63,71), (183,7,38), (183,23,33), (183,18,49), (183,21,92), (183,47,57), (183,25,51), (183,19,31)
]

set_option maxRecDepth 20000 in
private lemma h3Chunk4_ok : checkHitChunk 3 180 pChunk4 h3Chunk4 = true := by decide

private def h3Chunk5 : List (ℕ × ℕ × ℕ) := [
  (183,73,77), (183,46,76), (183,23,25), (183,10,60), (183,35,60), (183,12,37), (183,3,18), (183,9,69), (183,6,21),
  (183,12,51), (183,6,41), (183,11,27), (183,27,92), (183,2,15), (183,39,62), (193,32,45), (193,31,37), (193,55,78),
  (193,5,18), (214,6,24), (214,3,9), (214,16,33), (214,33,64), (214,50,77), (214,12,70), (214,13,26), (214,16,39),
  (214,24,55), (214,55,62), (214,20,92), (214,11,55), (214,26,116), (214,43,68), (214,34,40), (214,8,13), (214,9,23),
  (214,7,20), (214,59,66), (214,6,38), (214,12,27), (214,10,67), (214,86,110), (214,22,81), (214,13,38), (214,31,61)
]

set_option maxRecDepth 20000 in
private lemma h3Chunk5_ok : checkHitChunk 3 225 pChunk5 h3Chunk5 = true := by decide

private def h3Chunk6 : List (ℕ × ℕ × ℕ) := [
  (214,26,29), (214,36,67), (214,10,18), (214,10,65), (214,72,91), (214,71,101), (214,38,77), (214,48,52), (214,3,52),
  (214,13,39), (214,13,51), (214,51,60), (214,22,24), (214,74,76), (214,18,21), (214,34,50), (214,5,19), (214,20,60),
  (214,21,73), (214,12,23), (214,10,49), (214,14,35), (214,37,105), (214,49,52), (214,11,23), (214,13,55), (214,37,54),
  (214,18,39), (214,23,59), (236,32,37), (236,44,68), (236,15,29), (236,24,58), (236,25,37), (236,40,51), (236,37,41),
  (236,2,55), (236,14,60), (236,74,117), (236,28,30), (236,40,44), (236,25,28), (236,13,43), (236,6,46), (236,10,22)
]

set_option maxRecDepth 20000 in
private lemma h3Chunk6_ok : checkHitChunk 3 270 pChunk6 h3Chunk6 = true := by decide

private def h3Chunk7 : List (ℕ × ℕ × ℕ) := [
  (236,15,34), (236,10,43), (236,7,47), (236,76,88), (236,20,92), (236,46,90), (236,34,38), (236,9,16), (236,55,85),
  (236,28,115), (259,16,126), (259,42,76), (259,7,19), (259,28,35), (259,54,65), (259,15,40), (259,41,52), (259,17,71),
  (259,32,109), (259,6,13), (259,49,67), (259,43,64), (259,20,27), (259,36,50), (259,38,54), (259,46,81), (259,20,108),
  (259,36,42), (259,79,97), (259,14,44), (259,22,34), (259,8,71), (259,3,10), (259,26,36), (259,13,37), (259,2,33),
  (259,86,127), (259,10,128), (259,80,101), (259,56,66), (259,35,51), (259,21,39), (259,78,116), (259,43,50), (259,10,33)
]

set_option maxRecDepth 20000 in
private lemma h3Chunk7_ok : checkHitChunk 3 315 pChunk7 h3Chunk7 = true := by decide

private def h3Chunk8 : List (ℕ × ℕ × ℕ) := [
  (259,5,34), (259,70,103), (259,18,32), (259,14,46), (259,13,123), (259,44,99), (259,14,50), (259,2,6), (259,16,42),
  (259,67,76), (259,47,73), (259,60,65), (259,36,123), (259,6,39), (259,86,127), (259,10,110), (259,27,35), (259,10,42),
  (259,48,68), (259,19,85), (259,17,21), (259,20,82), (259,3,28), (259,12,55), (259,40,70), (259,2,49), (259,55,58),
  (259,53,96), (259,9,68), (259,18,64), (259,26,68), (259,17,32), (259,74,140), (259,17,44), (259,52,78), (259,77,112),
  (259,32,49), (259,24,44), (259,7,131), (259,40,50), (259,50,118), (259,19,42), (259,14,133), (259,13,34)
]

set_option maxRecDepth 20000 in
private lemma h3Chunk8_ok : checkHitChunk 3 360 pChunk8 h3Chunk8 = true := by decide

private def h5Chunk0 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)
]

set_option maxRecDepth 20000 in
private lemma h5Chunk0_ok : checkHitChunk 5 0 pChunk0 h5Chunk0 = true := by decide

private def h5Chunk1 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)
]

set_option maxRecDepth 20000 in
private lemma h5Chunk1_ok : checkHitChunk 5 45 pChunk1 h5Chunk1 = true := by decide

private def h5Chunk2 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)
]

set_option maxRecDepth 20000 in
private lemma h5Chunk2_ok : checkHitChunk 5 90 pChunk2 h5Chunk2 = true := by decide

private def h5Chunk3 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)
]

set_option maxRecDepth 20000 in
private lemma h5Chunk3_ok : checkHitChunk 5 135 pChunk3 h5Chunk3 = true := by decide

private def h5Chunk4 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)
]

set_option maxRecDepth 20000 in
private lemma h5Chunk4_ok : checkHitChunk 5 180 pChunk4 h5Chunk4 = true := by decide

private def h5Chunk5 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (259,34,40), (259,8,13), (259,9,23),
  (259,7,20), (259,59,66), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)
]

set_option maxRecDepth 20000 in
private lemma h5Chunk5_ok : checkHitChunk 5 225 pChunk5 h5Chunk5 = true := by decide

private def h5Chunk6 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)
]

set_option maxRecDepth 20000 in
private lemma h5Chunk6_ok : checkHitChunk 5 270 pChunk6 h5Chunk6 = true := by decide

private def h5Chunk7 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)
]

set_option maxRecDepth 20000 in
private lemma h5Chunk7_ok : checkHitChunk 5 315 pChunk7 h5Chunk7 = true := by decide

private def h5Chunk8 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)
]

set_option maxRecDepth 20000 in
private lemma h5Chunk8_ok : checkHitChunk 5 360 pChunk8 h5Chunk8 = true := by decide

private def h3All : List (ℕ × ℕ × ℕ) :=
  h3Chunk0 ++ h3Chunk1 ++ h3Chunk2 ++ h3Chunk3 ++ h3Chunk4 ++ h3Chunk5 ++ h3Chunk6 ++ h3Chunk7 ++ h3Chunk8

private def h5All : List (ℕ × ℕ × ℕ) :=
  h5Chunk0 ++ h5Chunk1 ++ h5Chunk2 ++ h5Chunk3 ++ h5Chunk4 ++ h5Chunk5 ++ h5Chunk6 ++ h5Chunk7 ++ h5Chunk8

set_option maxRecDepth 20000 in
private lemma h3All_ok : checkHitChunk 3 0 primes404 h3All = true := by
  have h1 := checkHitChunk_append 3 0 pChunk0 pChunk1 h3Chunk0 h3Chunk1 h3Chunk0_ok h3Chunk1_ok
  have h2 := checkHitChunk_append 3 0 _ pChunk2 _ h3Chunk2 h1 h3Chunk2_ok
  have h3 := checkHitChunk_append 3 0 _ pChunk3 _ h3Chunk3 h2 h3Chunk3_ok
  have h4 := checkHitChunk_append 3 0 _ pChunk4 _ h3Chunk4 h3 h3Chunk4_ok
  have h5 := checkHitChunk_append 3 0 _ pChunk5 _ h3Chunk5 h4 h3Chunk5_ok
  have h6 := checkHitChunk_append 3 0 _ pChunk6 _ h3Chunk6 h5 h3Chunk6_ok
  have h7 := checkHitChunk_append 3 0 _ pChunk7 _ h3Chunk7 h6 h3Chunk7_ok
  have h8 := checkHitChunk_append 3 0 _ pChunk8 _ h3Chunk8 h7 h3Chunk8_ok
  exact h8

set_option maxRecDepth 20000 in
private lemma h5All_ok : checkHitChunk 5 0 primes404 h5All = true := by
  have h1 := checkHitChunk_append 5 0 pChunk0 pChunk1 h5Chunk0 h5Chunk1 h5Chunk0_ok h5Chunk1_ok
  have h2 := checkHitChunk_append 5 0 _ pChunk2 _ h5Chunk2 h1 h5Chunk2_ok
  have h3 := checkHitChunk_append 5 0 _ pChunk3 _ h5Chunk3 h2 h5Chunk3_ok
  have h4 := checkHitChunk_append 5 0 _ pChunk4 _ h5Chunk4 h3 h5Chunk4_ok
  have h5 := checkHitChunk_append 5 0 _ pChunk5 _ h5Chunk5 h4 h5Chunk5_ok
  have h6 := checkHitChunk_append 5 0 _ pChunk6 _ h5Chunk6 h5 h5Chunk6_ok
  have h7 := checkHitChunk_append 5 0 _ pChunk7 _ h5Chunk7 h6 h5Chunk7_ok
  have h8 := checkHitChunk_append 5 0 _ pChunk8 _ h5Chunk8 h7 h5Chunk8_ok
  exact h8

private lemma contra_mult (mult n r : ℕ) (hn2 : 2 ≤ n) (hn302 : n ≤ 302) (hr : r < 404)
    (hchk : checkHitChunk mult 0 primes404 (if mult = 3 then h3All else h5All) = true)
    (hnr : n - 1 ≤ r) (heq : a n = mult * (primes404[r]'(by rw [primes404_len]; exact hr))) : False := by
  have hup := upper_spec n hn2 hn302
  have hres := checkHitChunk_spec mult 0 primes404 _ hchk r (by rw [primes404_len]; exact hr)
  simp only [Nat.zero_add] at hres
  rcases hres with hlt | ⟨nm, i, j, hnm2, hnm302, hnm_up, hi1, hij, hjnm, hdvd⟩
  · have hle_min : n ≤ min 302 (r + 1) := by omega
    have hmono := upper_mono n (min 302 (r + 1)) hn2 hle_min (Nat.min_le_left _ _)
    omega
  · have hn_ge : nm ≤ n := by
      rcases hnm_up with rfl | hup_lt
      · exact hn2
      · by_contra hlt'
        have hle' : n ≤ nm - 1 := by omega
        have hmono := upper_mono n (nm - 1) hn2 hle' (by omega)
        omega
    rw [← heq] at hdvd
    exact a_not_dvd n i j hi1 hij (le_trans hjnm hn_ge) hdvd

end OMA.S_OeisA210186_R2_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA210186_conjecture_1_R2_H2_R1.H1 := by
  intro n hn2 hn302 hodd ⟨p, hp_mem, hpn, h3p⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hdvd : p ∣ OeisA210186.a n := Nat.dvd_of_mem_primeFactors hp_mem
  obtain ⟨q, hq⟩ := hdvd
  have hup := OMA.S_OeisA210186_R2_H2_R1_H1.upper_spec n hn2 hn302
  have hq3 : 3 ≤ q := by nlinarith [hp.pos]
  have hq_odd : Odd q := by
    rw [hq] at hodd
    exact (Nat.odd_mul.mp hodd).2
  have hq_lt7 : q < 7 := by
    have h1 : p * q ≤ OMA.S_OeisA210186_R2_H2_R1_H1.upper n := by rw [← hq]; exact hup.1
    have h2 : Nat.nth Nat.Prime (n - 1) * q ≤ p * q := Nat.mul_le_mul_right q hpn
    have hpos : 0 < Nat.nth Nat.Prime (n - 1) :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)).pos
    nlinarith [hup.2.2]
  have hq_cases : q = 3 ∨ q = 5 := by
    obtain ⟨t, ht⟩ := hq_odd
    omega
  have hp_bd : p ≤ 2787 := by omega
  obtain ⟨r, hr, hpr⟩ := OMA.S_OeisA210186_R2_H2_R1_H1.mem_primes404_of_prime p hp hp_bd
  have hnr : n - 1 ≤ r := by
    by_contra hlt
    have hstrict : Nat.nth Nat.Prime r < Nat.nth Nat.Prime (n - 1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show r < n - 1 by omega)
    rw [OMA.S_OeisA210186_R2_H2_R1_H1.primes404_nth r hr, hpr] at hstrict
    omega
  rcases hq_cases with rfl | rfl
  · exact OMA.S_OeisA210186_R2_H2_R1_H1.contra_mult 3 n r hn2 hn302 hr
      (by simpa using OMA.S_OeisA210186_R2_H2_R1_H1.h3All_ok) hnr
      (by rw [hq, hpr, mul_comm])
  · exact OMA.S_OeisA210186_R2_H2_R1_H1.contra_mult 5 n r hn2 hn302 hr
      (by simpa using OMA.S_OeisA210186_R2_H2_R1_H1.h5All_ok) hnr
      (by rw [hq, hpr, mul_comm])
