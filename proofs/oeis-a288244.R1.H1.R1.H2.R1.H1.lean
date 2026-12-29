import OMAReductions.R_oeis_a288244_R1_H1_R1_H2_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A288244. The prime index is derived below,
-- using Legendre's counting identity rather than a table of prime ranks.
-- The short factorial gcd test is adapted from my proof in PR #388236.

open Finset OMA.S_oeis_a288244

namespace IndexedGaps

private theorem test_iff {p r : ℕ} (hp : 1 < p) (hr : r < p)
    (hle : p ≤ r ^ 2) : (Nat.gcd p r.factorial == 1) = true ↔ p.Prime := by
  rw [beq_iff_eq]
  change p.Coprime r.factorial ↔ p.Prime
  rw [Nat.coprime_factorial_iff hp.ne']
  constructor
  · intro h
    by_contra hn
    exact (not_lt.mpr ((Nat.minFac_sq_le_self (by omega) hn).trans hle))
      (Nat.pow_lt_pow_left h (by decide : (2 : ℕ) ≠ 0))
  · intro h
    rwa [h.minFac_eq]

/-- Positive integers at most x left after sieving by the primes in ps. -/
private def survivors (ps : List ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun r => ∀ p ∈ ps, ¬ p ∣ r

private theorem mem_surv {ps : List ℕ} {x y : ℕ} :
    y ∈ survivors ps x ↔ 1 ≤ y ∧ y ≤ x ∧ ∀ p ∈ ps, ¬ p ∣ y := by
  simp only [survivors, mem_filter, mem_Icc, and_assoc]

/-- Multiplication by p bijects the shorter sifted interval with
the multiples removed at this step. -/
private theorem legendre (x p : ℕ) (ps : List ℕ) (hp : p.Prime)
    (hs : ∀ q ∈ ps, q.Prime ∧ q < p) :
    (survivors (p :: ps) x).card =
      (survivors ps x).card - (survivors ps (x / p)).card := by
  have hrem : (survivors ps x).filter (fun v => p ∣ v) =
      (survivors ps (x / p)).image (fun v => v * p) := by
    ext v
    rw [mem_filter, mem_surv, mem_image]
    constructor
    · rintro ⟨⟨hv, hx, ha⟩, w, rfl⟩
      rw [mul_comm p w] at *
      refine ⟨w, mem_surv.mpr ⟨?_, (Nat.le_div_iff_mul_le hp.pos).mpr hx, ?_⟩, rfl⟩
      · exact Nat.pos_of_ne_zero (fun h => by simp [h] at hv)
      · exact fun q hq hd => ha q hq (dvd_mul_of_dvd_left hd p)
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hw, hu, ht⟩ := mem_surv.mp hw
      refine ⟨⟨Nat.mul_pos hw hp.pos, (Nat.le_div_iff_mul_le hp.pos).mp hu, ?_⟩,
        dvd_mul_left _ _⟩
      intro q hq hd
      obtain ⟨hprime, hlt⟩ := hs q hq
      rcases hprime.dvd_mul.mp hd with h | h
      · exact ht q hq h
      · exact ((Nat.dvd_prime hp).mp h).elim hprime.ne_one hlt.ne
  have hkeep : (survivors ps x).filter (fun v => ¬ p ∣ v) = survivors (p :: ps) x := by
    ext v
    simp only [mem_filter, mem_surv, List.forall_mem_cons]
    tauto
  have count := card_filter_add_card_filter_not (s := survivors ps x) (fun v => p ∣ v)
  rw [hrem, hkeep, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h)]
    at count
  omega

private theorem short {ps : List ℕ} {r x : ℕ}
    (complete : ∀ q, q ∈ ps ↔ q.Prime ∧ q ≤ r) (hx : x ≤ r) :
    (survivors ps x).card = min x 1 := by
  have e : survivors ps x = Icc 1 (min x 1) := by
    ext y
    rw [mem_surv, mem_Icc, le_min_iff]
    constructor
    · rintro ⟨hy, hxy, h⟩
      refine ⟨hy, hxy, ?_⟩
      by_contra! ht
      exact h y.minFac ((complete _).mpr
        ⟨Nat.minFac_prime ht.ne', (Nat.minFac_le hy).trans (hxy.trans hx)⟩)
        (Nat.minFac_dvd y)
    · rintro ⟨hy, hxy, hu⟩
      obtain rfl : y = 1 := le_antisymm hu hy
      exact ⟨le_rfl, hxy, fun q hq hd =>
        ((complete q).mp hq).1.ne_one (Nat.dvd_one.mp hd)⟩
  rw [e, Nat.card_Icc]
  omega

private def small (p : ℕ) : Bool :=
  if p ≤ 47 then decide p.Prime else Nat.gcd p (Nat.factorial 47) == 1

private def primes : List ℕ := [
    2153, 2143, 2141, 2137, 2131, 2129, 2113, 2111, 2099, 2089, 2087, 2083, 2081, 2069, 2063, 2053, 2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993,
    1987, 1979, 1973, 1951, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879, 1877, 1873, 1871, 1867, 1861, 1847, 1831, 1823, 1811, 1801, 1789, 1787, 1783,
    1777, 1759, 1753, 1747, 1741, 1733, 1723, 1721, 1709, 1699, 1697, 1693, 1669, 1667, 1663, 1657, 1637, 1627, 1621, 1619, 1613, 1609, 1607, 1601, 1597,
    1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543, 1531, 1523, 1511, 1499, 1493, 1489, 1487, 1483, 1481, 1471, 1459, 1453, 1451, 1447, 1439, 1433, 1429,
    1427, 1423, 1409, 1399, 1381, 1373, 1367, 1361, 1327, 1321, 1319, 1307, 1303, 1301, 1297, 1291, 1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229,
    1223, 1217, 1213, 1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097, 1093, 1091, 1087, 1069, 1063, 1061, 1051, 1049,
    1039, 1033, 1031, 1021, 1019, 1013, 1009, 997, 991, 983, 977, 971, 967, 953, 947, 941, 937, 929, 919, 911, 907, 887, 883, 881, 877,
    863, 859, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701,
    691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547,
    541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383,
    379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233,
    229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101,
    97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]

private def phi : List ℕ → ℕ → ℕ
  | [], x => x
  | p :: ps, x => if x ≤ p then min x 1 else phi ps x - phi ps (x / p)

private def removed : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | j+1, p :: ps => phi ps (4652316 / p) + removed j ps
private theorem phi_eq (ps : List ℕ) (x r : ℕ)
    (ord : ps.Pairwise (· > ·))
    (complete : ∀ q, q ∈ ps ↔ q.Prime ∧ q ≤ r) :
    phi ps x = (survivors ps x).card := by
  induction ps generalizing r x with
  | nil =>
    simp [phi, survivors, Nat.card_Icc]
  | cons p ps ih =>
    obtain ⟨hp, hpr⟩ := (complete p).mp (List.mem_cons_self ..)
    obtain ⟨ha, ho⟩ := List.pairwise_cons.mp ord
    have hs (q : ℕ) (hq : q ∈ ps) : q.Prime ∧ q < p :=
      ⟨((complete q).mp (List.mem_cons_of_mem p hq)).1, ha q hq⟩
    have ht (q : ℕ) : q ∈ ps ↔ q.Prime ∧ q ≤ p-1 := by
      constructor
      · intro h
        have e := hs q h
        exact ⟨e.1, by omega⟩
      · rintro ⟨h, hle⟩
        have hpos := hp.pos
        exact (List.mem_cons.mp ((complete q).mpr ⟨h, by omega⟩)).resolve_left (by omega)
    rw [phi]
    split
    · exact (short complete (by omega)).symm
    · rw [ih _ _ ho ht, ih _ _ ho ht, legendre x p ps hp hs]

private theorem peel (ps : List ℕ) (m : ℕ) (h : ∀ p ∈ ps, p < 4652316) :
    phi ps 4652316 = phi (ps.drop m) 4652316 - removed m ps := by
  induction m generalizing ps with
  | zero => simp [removed]
  | succ m ih =>
    cases ps with
    | nil => simp [removed]
    | cons p ps =>
      have hp := h p (List.mem_cons_self ..)
      rw [phi, if_neg (not_le.mpr hp), List.drop_succ_cons, removed,
        ih ps (fun q hq => h q (List.mem_cons_of_mem p hq))]
      omega

set_option maxRecDepth 6000 in
private theorem prime_list : primes = ((List.range 2161).filter small).reverse := by
  decide +kernel

private theorem complete (q : ℕ) : q ∈ primes ↔ q.Prime ∧ q ≤ 2160 := by
  rw [prime_list, List.mem_reverse, List.mem_filter, List.mem_range]
  by_cases h : q < 2161
  · have ht : small q = true ↔ q.Prime := by
      unfold small
      split
      · exact decide_eq_true_iff
      · exact test_iff (by omega) (by omega) (by omega)
    rw [ht]
    exact ⟨fun e => ⟨e.2, by omega⟩, fun e => ⟨h, e.1⟩⟩
  · exact ⟨fun e => (h e.1).elim, fun e => (h (by omega)).elim⟩

private theorem ordered : primes.Pairwise (· > ·) := by
  rw [prime_list, List.pairwise_reverse]
  exact List.pairwise_lt_range.filter _

private theorem step {i m a b : ℕ}
    (h : phi (primes.drop (i + m)) 4652316 = a)
    (v : removed m (primes.drop i) = b) :
    phi (primes.drop i) 4652316 = a - b := by
  rw [peel _ m (fun p hp =>
    lt_of_le_of_lt ((complete p).mp (List.mem_of_mem_drop hp)).2 (by decide)),
    List.drop_drop, h, v]

-- Work in disjoint groups of sieving primes to limit peak memory.
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem base : phi primes 4652316 = 325526 := by
  have b325 : phi (primes.drop 325) 4652316 = 4652316 := by
    rw [show primes.drop 325 = [] by decide +kernel, phi]
  have b309 : phi (primes.drop 309) 4652316 = 632995 :=
    step (i := 309) (a := 4652316) (m := 16) (b := 4019321) b325 (by decide +kernel)
  have b302 : phi (primes.drop 302) 4652316 = 572410 :=
    step (i := 302) (a := 632995) (m := 7) (b := 60585) b309 (by decide +kernel)
  have b296 : phi (primes.drop 296) 4652316 = 540089 :=
    step (i := 296) (a := 572410) (m := 6) (b := 32321) b302 (by decide +kernel)
  have b291 : phi (primes.drop 291) 4652316 = 520205 :=
    step (i := 291) (a := 540089) (m := 5) (b := 19884) b296 (by decide +kernel)
  have b286 : phi (primes.drop 286) 4652316 = 504244 :=
    step (i := 286) (a := 520205) (m := 5) (b := 15961) b291 (by decide +kernel)
  have b280 : phi (primes.drop 280) 4652316 = 487836 :=
    step (i := 280) (a := 504244) (m := 6) (b := 16408) b286 (by decide +kernel)
  have b274 : phi (primes.drop 274) 4652316 = 473830 :=
    step (i := 274) (a := 487836) (m := 6) (b := 14006) b280 (by decide +kernel)
  have b267 : phi (primes.drop 267) 4652316 = 459613 :=
    step (i := 267) (a := 473830) (m := 7) (b := 14217) b274 (by decide +kernel)
  have b259 : phi (primes.drop 259) 4652316 = 445508 :=
    step (i := 259) (a := 459613) (m := 8) (b := 14105) b267 (by decide +kernel)
  have b249 : phi (primes.drop 249) 4652316 = 430711 :=
    step (i := 249) (a := 445508) (m := 10) (b := 14797) b259 (by decide +kernel)
  have b238 : phi (primes.drop 238) 4652316 = 416827 :=
    step (i := 238) (a := 430711) (m := 11) (b := 13884) b249 (by decide +kernel)
  have b225 : phi (primes.drop 225) 4652316 = 402799 :=
    step (i := 225) (a := 416827) (m := 13) (b := 14028) b238 (by decide +kernel)
  have b210 : phi (primes.drop 210) 4652316 = 389450 :=
    step (i := 210) (a := 402799) (m := 15) (b := 13349) b225 (by decide +kernel)
  have b194 : phi (primes.drop 194) 4652316 = 377365 :=
    step (i := 194) (a := 389450) (m := 16) (b := 12085) b210 (by decide +kernel)
  have b176 : phi (primes.drop 176) 4652316 = 366168 :=
    step (i := 176) (a := 377365) (m := 18) (b := 11197) b194 (by decide +kernel)
  have b156 : phi (primes.drop 156) 4652316 = 356005 :=
    step (i := 156) (a := 366168) (m := 20) (b := 10163) b176 (by decide +kernel)
  have b135 : phi (primes.drop 135) 4652316 = 347315 :=
    step (i := 135) (a := 356005) (m := 21) (b := 8690) b156 (by decide +kernel)
  have b113 : phi (primes.drop 113) 4652316 = 340150 :=
    step (i := 113) (a := 347315) (m := 22) (b := 7165) b135 (by decide +kernel)
  have b90 : phi (primes.drop 90) 4652316 = 334503 :=
    step (i := 90) (a := 340150) (m := 23) (b := 5647) b113 (by decide +kernel)
  have b67 : phi (primes.drop 67) 4652316 = 330290 :=
    step (i := 67) (a := 334503) (m := 23) (b := 4213) b90 (by decide +kernel)
  have b45 : phi (primes.drop 45) 4652316 = 327563 :=
    step (i := 45) (a := 330290) (m := 22) (b := 2727) b67 (by decide +kernel)
  have b22 : phi (primes.drop 22) 4652316 = 325971 :=
    step (i := 22) (a := 327563) (m := 23) (b := 1592) b45 (by decide +kernel)
  have b0 : phi (primes.drop 0) 4652316 = 325526 :=
    step (i := 0) (a := 325971) (m := 22) (b := 445) b22 (by decide +kernel)
  exact b0

/-- The integers remaining when r reaches the square root are 1
and the primes greater than r. -/
private theorem count_from_sieve (ps : List ℕ) (r x : ℕ)
    (hpr : ∀ q, q ∈ ps ↔ q.Prime ∧ q ≤ r)
    (ord : ps.Pairwise (· > ·)) (hr : 1 ≤ r) (hx : r ≤ x) (hx' : x ≤ r^2) :
    Nat.count Nat.Prime (x+1) + 1 = phi ps x + ps.length := by
  have sub : ps.toFinset ⊆ x.primesLE := by
    intro p hp
    obtain ⟨hp, he⟩ := (hpr p).mp (List.mem_toFinset.mp hp)
    exact Nat.mem_primesLE.mpr ⟨he.trans hx, hp⟩
  have eq : survivors ps x = insert 1 (x.primesLE \ ps.toFinset) := by
    ext y
    rw [mem_surv, mem_insert, mem_sdiff, Nat.mem_primesLE, List.mem_toFinset]
    constructor
    · rintro ⟨h1, hy, h⟩
      by_cases he : y = 1
      · exact Or.inl he
      have hprime : y.Prime := by
        by_contra hn
        have hsm : y.minFac ≤ r := by
          by_contra! ht
          exact (not_lt.mpr ((Nat.minFac_sq_le_self (by omega) hn).trans
            (hy.trans hx'))) (Nat.pow_lt_pow_left ht (by decide : (2 : ℕ) ≠ 0))
        exact h _ ((hpr _).mpr ⟨Nat.minFac_prime he, hsm⟩) (Nat.minFac_dvd y)
      exact Or.inr ⟨⟨hy, hprime⟩, fun hm => h y hm dvd_rfl⟩
    · rintro (rfl | ⟨⟨hy, hp⟩, hm⟩)
      · exact ⟨le_rfl, hr.trans hx, fun p h hd =>
          ((hpr p).mp h).1.ne_one (Nat.dvd_one.mp hd)⟩
      · refine ⟨hp.pos, hy, ?_⟩
        intro q hq hd
        rcases (Nat.dvd_prime hp).mp hd with h | h
        · exact ((hpr q).mp hq).1.ne_one h
        · exact hm (h ▸ hq)
  have hn : 1 ∉ x.primesLE \ ps.toFinset := by
    exact fun h => Nat.not_prime_one (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have hl := card_le_card sub
  rw [Nat.count_eq_card_filter_range, ← Nat.primesLE_eq_filter_range, phi_eq ps x r ord hpr,
    eq, card_insert_of_notMem hn, card_sdiff_of_subset sub,
    ← List.toFinset_card_of_nodup ord.nodup]
  omega

private theorem count_from_data {ps : List ℕ} {r x : ℕ}
    (hpr : ∀ q, q ∈ ps ↔ q.Prime ∧ q ≤ r) (ord : ps.Pairwise (· > ·))
    (hr : 1 ≤ r) (hx : r ≤ x) (hx' : x ≤ r^2)
    (hs : phi ps x = 325526) (hl : ps.length = 325) :
    Nat.count Nat.Prime (x+1) = 325850 := by
  have e := count_from_sieve ps r x hpr ord hr hx hx'
  omega

set_option maxRecDepth 5000 in
private theorem rank : Nat.count Nat.Prime (4652316+1) = 325850 :=
  count_from_data (ps := primes) (r := 2160) (x := 4652316) complete ordered
    (by decide) (by decide) (by decide) base (by decide +kernel)

private def hit (p : ℕ) : Bool :=
  Nat.gcd p (Nat.factorial 2161) == 1

private def scan (a l : ℕ) : List ℕ :=
  (List.range' a l).filter hit

private def good (a b c d : ℕ) : Prop :=
  2 * ((d-a)*(d-b)*(d-c)) ≤ d

private instance (a b c d : ℕ) : Decidable (good a b c d) := by
  unfold good
  infer_instance

private def windows : List ℕ → Bool
  | a :: b :: c :: d :: xs =>
      decide (good a b c d) && windows (b :: c :: d :: xs)
  | _ => true

private def localPrimes := scan (4652316+1) 15755

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
private theorem run : localPrimes.length = 1003 ∧ windows localPrimes = true := by
  decide +kernel

/-- The rank increases exactly when the scan appends a prime. -/
private theorem alignment (l a : ℕ) (ha : 2161 < a) (hu : a + l ≤ 2161^2 + 1)
    (i : ℕ) (hi : i < (scan a l).length) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime a + i) = (scan a l).getD i 0 := by
  induction l generalizing a i with
  | zero => simp [scan] at hi
  | succ l ih =>
    have t : hit a = true ↔ a.Prime := test_iff (by omega) ha (by omega)
    have hu' : a + 1 + l ≤ 2161^2 + 1 := by omega
    have ha' : 2161 < a+1 := by omega
    by_cases hp : a.Prime
    · have e : scan a (l+1) = a :: scan (a+1) l := by
        simp only [scan, List.range'_succ, List.filter_cons, t.mpr hp, if_true]
      rw [e] at hi ⊢
      cases i with
      | zero => simpa using Nat.nth_count hp
      | succ j =>
        have h := ih (a+1) ha' hu' j (by simp only [List.length_cons] at hi; omega)
        rw [Nat.count_succ, if_pos hp, Nat.add_right_comm (Nat.count Nat.Prime a)] at h
        simpa [Nat.add_assoc] using h
    · have e : scan a (l+1) = scan (a+1) l := by
        simp only [scan, List.range'_succ, List.filter_cons, if_neg (mt t.mp hp)]
      rw [e] at hi ⊢
      have h := ih (a+1) ha' hu' i hi
      simpa only [Nat.count_succ, if_neg hp, Nat.add_zero] using h

private theorem window_at (i : ℕ) (l : List ℕ)
    (h : windows l = true) (hi : i+3 < l.length) :
    good (l.getD i 0) (l.getD (i+1) 0) (l.getD (i+2) 0) (l.getD (i+3) 0) := by
  induction i generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, xs⟩⟩⟩⟩ <;> try simp at hi
    simp only [windows, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | succ i ih =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, xs⟩⟩⟩⟩ <;> try simp at hi
    simp only [windows, Bool.and_eq_true] at h
    exact ih (b :: c :: d :: xs) h.2 (by simp only [List.length_cons] at *; omega)

private theorem from_segment (a l c : ℕ)
    (ha : 2161 < a) (hu' : a + l ≤ 2161^2+1)
    (hc : Nat.count Nat.Prime a = c)
    (xs : List ℕ) (heq : scan a l = xs) (hw : windows xs = true)
    (k : ℕ) (hl : c < k) (hu : k + 3 ≤ c + xs.length) :
    2 * ((prime (k+3) - prime k) * (prime (k+3) - prime (k+1)) *
      (prime (k+3) - prime (k+2))) ≤ prime (k+3) := by
  let i := k - (c+1)
  have hi : i+3 < xs.length := by omega
  have term (j : ℕ) (hj : j ≤ 3) :
      prime (k+j) = xs.getD (i+j) 0 := by
    have he := alignment l a ha hu' (i+j) (by rw [heq]; omega)
    rw [hc, heq] at he
    unfold prime
    rw [show k+j-1 = c + (i+j) by omega]
    exact he
  have h0 := term 0 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, term 1 (by decide), term 2 (by decide), term 3 (by decide)]
  exact window_at i xs hw hi

theorem bound (k : ℕ) (hl : 325850 < k) (hu : k ≤ 326850) :
    2 * ((prime (k+3) - prime k) * (prime (k+3) - prime (k+1)) *
      (prime (k+3) - prime (k+2))) ≤ prime (k+3) := by
  have upper (l : ℕ) (e : l = 1003) : k+3 ≤ 325850+l := by omega
  exact from_segment (4652316+1) 15755 325850 (by decide) (by decide)
    rank localPrimes rfl run.2 k hl (upper _ run.1)

end IndexedGaps

theorem OMA.solution : OMA.R_oeis_a288244_R1_H1_R1_H2_R1.H1 := by
  intro k hl hu _ _
  exact IndexedGaps.bound k hl hu
