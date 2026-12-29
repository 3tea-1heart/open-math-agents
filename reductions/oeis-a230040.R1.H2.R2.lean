import OMAReductions.R_oeis_a230040_R1

-- Reduction oeis-a230040.R1.H2.R2 of step oeis-a230040.R1.H2
-- Source: https://oeis.org/A230040
-- Credit: @gblacher2 for the parent reduction #124502.
-- Credit: @kumagi, building on my bitset and factorial gcd checks in #387522, #387646, #387717, #387795, #387909.
-- Credit: @kumagi for the symmetric sieve and finite cover method in #388020.
-- Credit: @green1052 for the shifted union method in #222656.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a230219.R1.H1.lean

namespace OMA.R_oeis_a230040_R1_H2_R2
open Finset OMA.S_oeis_a230040
open scoped Classical

lemma extract (M i : ℕ) (L : List ℕ)
    (h : (L.foldr (fun b v => (M <<< b) ||| v) 0).testBit i = true) :
    ∃ b ∈ L, b ≤ i ∧ M.testBit (i-b) = true := by
  induction L with
  | nil => simp at h
  | cons b Bs ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨b, by simp, h.1, h.2⟩
    obtain ⟨c,hc,h1,h2⟩ := ih h
    exact ⟨c,by simp [hc],h1,h2⟩

lemma larger_prime (p B : ℕ) (hp : B < p) (hb : 1 < B)
    (h : decide (p ≤ B^2 ∧ p.gcd (Nat.factorial B) = 1) = true) : p.Prime := by
  obtain ⟨hu,hc⟩ := of_decide_eq_true h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have ht := Nat.minFac_prime (show p ≠ 1 by omega)
  have hle : p.minFac ≤ B := by nlinarith
  exact ht.ne_one (Nat.eq_one_of_dvd_coprimes (Nat.coprime_iff_gcd_eq_one.mpr hc)
    (Nat.minFac_dvd _) (Nat.dvd_factorial ht.pos hle))

lemma check_prime (p : ℕ) :
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 3550 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 3550^2 ∧ a.gcd (Nat.factorial 3550) = 1)
    check p = true → p.Prime := by
  intro check ht
  unfold check at ht
  split at ht
  · exact of_decide_eq_true ht
  split at ht
  · exact larger_prime p 60 (by omega) (by decide) ht
  exact larger_prime p 3550 (by omega) (by decide) ht

lemma stride_bit (b k u : ℕ) (hu : u < 2^k) :
    (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (b*2^j))) k).testBit (b*u) = true := by
  induction k generalizing u with
  | zero =>
    have : u=0 := by simpa using hu
    simp [this]
  | succ k ih =>
    dsimp only
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases h : u < 2^k
    · exact Or.inl (ih u h)
    right
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,← Nat.mul_sub]
    rw [pow_succ] at hu
    exact ⟨Nat.mul_le_mul_left _ (by omega),ih _ (by omega)⟩

lemma or_bit {D : List ℕ} (mask : ℕ → ℕ) {i p : ℕ} (hp : p ∈ D)
    (h : (mask p).testBit i = true) :
    (D.foldr (fun p v => mask p ||| v) 0).testBit i = true := by
  induction D with
  | nil => simp at hp
  | cons a D ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl h
    exact Or.inr (ih hp)
/-- A least prime factor of a composite value must lie in D. The
product test checks this for all small factors at once. Divisibility
by a prime passes from the sixth power to the product, and all its
listed factors are themselves certified prime. -/
lemma surviving_prime (D : List ℕ) (i : ℕ) (hi : i < 1048576) (hip : 0 < i)
    (start : ℕ → ℕ) (w : ℕ) (hw : w=6 ∨ w=12) :
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
    let C := D.foldr (fun p v => mask p ||| v) 0
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 3550 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 3550^2 ∧ a.gcd (Nat.factorial 3550) = 1)
    ((List.range 3551).all (fun i =>
      decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0 ∨ i ∣ D.prod^6)) = true ∧
    D.all (fun p => check p && decide (0 < start p ∧ start p < p ∧ p ∣ w*start p-1)) = true) →
    C.testBit i = false → (w*i-1).Prime := by
  intro mask C check hD hC
  by_contra hn
  have hwi : w*i=6*i ∨ w*i=12*i := by rcases hw with rfl|rfl <;> simp
  let d := (w*i-1).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd' : d ∣ w*i-1 := Nat.minFac_dvd _
  have hs : d^2 ≤ w*i-1 := Nat.minFac_sq_le_self (by omega) hn
  have hub : d < 3551 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have ho : d%2 ≠ 0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans hd'
    omega
  have ht : d%3 ≠ 0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans hd'
    omega
  have hc := of_decide_eq_true (List.all_eq_true.mp hD.1 d (List.mem_range.mpr hub))
  have hne := hd.two_le
  have hdD : d ∣ D.prod := hd.dvd_of_dvd_pow
    (((hc.resolve_left (Nat.not_le.mpr hne)).resolve_left ho).resolve_left ht)
  obtain ⟨p,hp,hpd⟩ := (Nat.prime_iff.mp hd).dvd_prod_iff.mp hdD
  have ha := List.all_eq_true.mp hD.2 p hp
  rw [Bool.and_eq_true,decide_eq_true_eq] at ha
  have heq : d=p := ((Nat.dvd_prime (check_prime p ha.1)).mp hpd).resolve_left hd.ne_one
  have hpd' : p ∣ d := dvd_of_eq heq.symm
  have hodd : p%2 = 1 := by omega
  have hthree : p%3 ≠ 0 := by omega
  obtain ⟨hpos,hsmall,hstart⟩ := ha.2
  have he : w*i-1 ≡ w*start p-1 [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr (hpd'.trans hd')).trans
      (Nat.modEq_zero_iff_dvd.mpr hstart).symm
  have hwpos : 1 ≤ w := by omega
  have he' : w*i ≡ w*start p [MOD p] := by
    have hh := he.add_right 1
    rwa [Nat.sub_add_cancel (Nat.mul_pos hwpos hip),
      Nat.sub_add_cancel (Nat.mul_pos hwpos hpos)] at hh
  have hcop : p.Coprime (2*3) := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd),
     (Nat.prime_three.coprime_iff_not_dvd.mpr
       (fun h => hthree (Nat.mod_eq_zero_of_dvd h))).symm⟩
  have hwcop : p.Coprime w := by
    rcases hw with rfl | rfl
    · exact hcop
    exact Nat.coprime_mul_iff_right.mpr
      (show p.Coprime 2 ∧ p.Coprime 6 from
        ⟨Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd),hcop⟩)
  have hm : i ≡ start p [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime hwcop.gcd_eq_one he'
  have he' : i%p=start p := Eq.trans hm (Nat.mod_eq_of_lt hsmall)
  have hv := Nat.div_add_mod i p
  rw [he'] at hv
  have hlim : i/p < 2^(Nat.log2 (1048576/p)+1) :=
    lt_of_le_of_lt (Nat.div_le_div_right hi.le) Nat.lt_log2_self
  have hh : (mask p).testBit i = true := by
    unfold mask
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by omega,?_⟩
    rw [show i-start p=p*(i/p) by omega]
    exact stride_bit _ _ _ hlim
  exact Bool.false_ne_true (hC.symm.trans (or_bit mask hp hh))

lemma from_list (L : List ℕ) (i : ℕ)
    (h : (L.foldr (fun b v => ((1:ℕ) <<< b) ||| v) 0).testBit i = true) :
    i ∈ L := by
  obtain ⟨a,ha,hle,hb⟩ := extract 1 i L h
  rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at hb
  rwa [show i=a by omega]

/- For x = 1 we split n-1 into two parameters t with 6t-1 and
12t-1 both prime. Two sieves mark their forbidden progressions. The
small list L restores prime values removed by their own progressions.
Shift the resulting bitset by L and check coverage outside E. -/
set_option maxHeartbeats 22000000 in
set_option maxRecDepth 24000 in
theorem certificate :
    ∃ L D : List ℕ,
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 3550 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 3550^2 ∧ a.gcd (Nat.factorial 3550) = 1)
    let six := fun p : ℕ => ((6-p%6)*p+1)/6
    let twelve := fun p : ℕ => ((12-p%12)*p+1)/12
    let C := fun (start : ℕ → ℕ) =>
      let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
        (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
      D.foldr (fun p v => mask p ||| v) 0
    let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
    let J := ((2^1048575-1) <<< 1 : ℕ)
    let Z := orL L 1 ||| (J ^^^ ((C six ||| C twelve) &&& J))
    let E : List ℕ := [25,95,105,225,263,288,365,483,547,878,1170]
    let S := orL L Z ||| orL E 1
    let I := ((2^1048574-1) <<< 2 : ℕ)
    let valid := fun (start : ℕ → ℕ) (w : ℕ) =>
      (List.range 3551).all (fun i =>
        decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0 ∨ i ∣ D.prod^6)) = true ∧
      D.all (fun p => check p && decide (0 < start p ∧ start p < p ∧ p ∣ w*start p-1)) = true
    L.all (fun a => decide (0<a ∧ a ≤ 12210) && check (6*a-1) && check (12*a-1)) = true ∧
    valid six 6 ∧ valid twelve 12 ∧ I &&& S = I := by
  refine ⟨([
    [12210,12152,12084,12045,12027,12017,12000,11975,11974,11957,11949,11909,11900,11830,11817,11809,11799,11795,11765,11730,11719,11697,11680,11677],
    [11657,11635,11599,11590,11572,11557,11534,11520,11505,11494,11470,11450,11445,11440,11424,11415,11380,11377,11362,11352,11324,11289,11260,11250],
    [11239,11225,11197,11195,11187,11184,11174,11160,11132,11125,11117,11099,11072,11032,11029,11005,10994,10974,10942,10939,10899,10885,10864,10862],
    [10855,10852,10850,10844,10817,10809,10799,10794,10785,10742,10740,10729,10717,10655,10644,10640,10634,10624,10612,10570,10530,10519,10497,10470],
    [10459,10434,10432,10417,10410,10404,10392,10369,10362,10350,10332,10327,10292,10284,10245,10235,10222,10130,10129,10127,10120,10115,10085,10075],
    [10064,10049,10042,10025,10014,9997,9980,9954,9937,9919,9909,9900,9899,9895,9854,9844,9837,9830,9815,9767,9752,9742,9702,9699],
    [9675,9669,9647,9640,9629,9569,9555,9534,9525,9507,9492,9487,9485,9482,9464,9447,9444,9422,9420,9415,9399,9354,9350,9347],
    [9335,9322,9315,9305,9300,9289,9287,9279,9277,9272,9245,9240,9205,9160,9157,9129,9074,9069,9067,9049,9042,9017,9002,8992],
    [8975,8940,8932,8925,8909,8902,8885,8849,8842,8814,8789,8772,8764,8762,8759,8752,8730,8727,8715,8694,8687,8684,8649,8610],
    [8590,8587,8584,8534,8499,8495,8479,8457,8432,8419,8404,8402,8379,8377,8342,8337,8320,8309,8302,8260,8250,8247,8244,8239],
    [8222,8209,8199,8184,8127,8122,8099,8094,8080,8069,8040,8037,8022,8005,7957,7940,7935,7924,7919,7917,7894,7880,7865,7792],
    [7784,7782,7774,7770,7765,7754,7725,7705,7700,7697,7662,7607,7600,7595,7555,7544,7530,7522,7520,7509,7485,7480,7455,7450],
    [7442,7424,7417,7379,7375,7365,7355,7352,7324,7299,7287,7282,7277,7275,7257,7232,7219,7169,7154,7137,7124,7120,7102,7079],
    [7060,7037,7022,7015,7012,7004,6995,6955,6945,6937,6935,6934,6900,6897,6874,6872,6847,6825,6809,6804,6794,6760,6724,6714],
    [6699,6665,6664,6662,6659,6630,6610,6595,6592,6587,6574,6570,6540,6539,6515,6489,6482,6479,6477,6454,6445,6440,6417,6410],
    [6409,6389,6384,6372,6367,6365,6364,6340,6332,6312,6309,6270,6230,6209,6197,6190,6175,6169,6155,6154,6137,6132,6127,6105],
    [6094,6080,6064,6059,6042,6032,6014,6000,5999,5989,5972,5929,5882,5852,5850,5847,5845,5825,5819,5814,5772,5740,5720,5714],
    [5709,5657,5635,5629,5625,5619,5604,5595,5587,5580,5577,5532,5530,5520,5509,5504,5489,5474,5465,5462,5439,5429,5427,5422],
    [5397,5360,5357,5335,5334,5310,5300,5299,5287,5275,5245,5220,5209,5192,5170,5164,5142,5129,5115,5112,5075,5065,5054,5045],
    [4979,4954,4922,4914,4909,4894,4890,4867,4839,4837,4827,4825,4817,4810,4799,4792,4774,4762,4760,4750,4734,4670,4667,4664],
    [4649,4635,4629,4624,4597,4592,4590,4580,4547,4524,4499,4482,4480,4475,4439,4429,4417,4410,4365,4352,4320,4319,4307,4300],
    [4284,4279,4274,4267,4254,4205,4179,4162,4125,4114,4102,4092,4085,4079,4047,4040,4034,3997,3985,3970,3959,3945,3934,3927],
    [3910,3890,3887,3880,3850,3824,3809,3792,3757,3747,3745,3739,3735,3725,3724,3712,3710,3689,3680,3669,3649,3634,3619,3617],
    [3602,3570,3564,3557,3537,3530,3525,3515,3502,3494,3490,3487,3480,3465,3462,3460,3459,3449,3407,3402,3399,3395,3375,3344],
    [3332,3320,3319,3315,3292,3285,3277,3260,3259,3239,3232,3229,3220,3217,3194,3150,3134,3129,3122,3077,3074,3057,3039,3032],
    [3025,3022,3007,2997,2990,2947,2945,2930,2892,2889,2882,2864,2860,2822,2814,2804,2802,2779,2759,2749,2737,2717,2709,2682],
    [2667,2654,2634,2632,2629,2605,2595,2567,2545,2539,2529,2527,2517,2490,2480,2472,2464,2457,2450,2445,2437,2427,2415,2387],
    [2384,2375,2360,2359,2347,2335,2319,2317,2314,2294,2275,2270,2259,2244,2242,2219,2205,2175,2167,2160,2154,2150,2137,2132],
    [2112,2109,2055,2044,2034,2020,2017,2007,2002,1990,1985,1972,1969,1967,1964,1950,1930,1925,1920,1912,1899,1895,1887,1862],
    [1814,1800,1797,1789,1785,1782,1769,1765,1755,1722,1719,1712,1709,1694,1682,1677,1632,1615,1605,1590,1580,1579,1570,1562],
    [1549,1537,1510,1505,1495,1492,1457,1449,1444,1419,1379,1374,1352,1349,1345,1317,1314,1307,1304,1282,1275,1274,1257,1239],
    [1225,1202,1199,1192,1187,1184,1180,1174,1164,1150,1127,1097,1094,1092,1087,1082,1075,1055,1054,1045,1044,1029,1022,1019],
    [1017,1009,984,975,957,952,940,917,907,900,889,884,880,872,862,847,842,840,834,824,820,812,799,789],
    [747,735,732,729,725,712,702,679,670,652,644,642,637,634,630,627,604,599,590,582,575,569,565,560],
    [555,550,504,495,494,490,484,470,459,457,450,449,425,424,410,400,399,392,390,379,357,355,345,344],
    [340,334,329,322,317,315,302,289,267,264,260,252,250,247,242,240,235,215,205,204,184,175,172,170],
    [169,159,152,135,127,124,120,114,110,109,107,99,85,82,74,72,70,60,49,47,42,40,39,32],
    [30,29,22,19,15,14,9,7,5,4,2,1]] : List (List ℕ)).flatten,
    ([
    [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101],
    [103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229],
    [233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373],
    [379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521],
    [523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673],
    [677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839],
    [853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013],
    [1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181],
    [1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361],
    [1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531],
    [1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699],
    [1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889],
    [1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083],
    [2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273],
    [2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441],
    [2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663],
    [2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819],
    [2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023],
    [3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251],
    [3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449],
    [3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547]] : List (List ℕ)).flatten,?_⟩
  decide +kernel

theorem split_or_exception (m : ℕ) (hl : 2 ≤ m) (hu : m < 1048576) :
    m ∈ ([25,95,105,225,263,288,365,483,547,878,1170] : List ℕ) ∨
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≤ 12210 ∧ a+b=m ∧
      (6*a-1).Prime ∧ (12*a-1).Prime ∧ (6*b-1).Prime ∧ (12*b-1).Prime := by
  obtain ⟨L,D,h⟩ := certificate
  let six := fun p : ℕ => ((6-p%6)*p+1)/6
  let twelve := fun p : ℕ => ((12-p%12)*p+1)/12
  let C := fun (start : ℕ → ℕ) =>
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
    D.foldr (fun p v => mask p ||| v) 0
  let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
  let J := ((2^1048575-1) <<< 1 : ℕ)
  let Z := orL L 1 ||| (J ^^^ ((C six ||| C twelve) &&& J))
  let E : List ℕ := [25,95,105,225,263,288,365,483,547,878,1170]
  let S := orL L Z ||| orL E 1
  let I := ((2^1048574-1) <<< 2 : ℕ)
  obtain ⟨hv,hp,hm,hs⟩ := h
  have good (a : ℕ) (ha : a ∈ L) :
      0 < a ∧ a ≤ 12210 ∧ (6*a-1).Prime ∧ (12*a-1).Prime := by
    have ht := List.all_eq_true.mp hv a ha
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := ht
    exact ⟨h₁,h₂,check_prime _ h₃,check_prime _ h₄⟩
  have hi : I.testBit m = true := by
    unfold I
    rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq]
    omega
  change I &&& S = I at hs
  have hh := congrArg (fun t : ℕ => t.testBit m) hs
  change (I &&& S).testBit m = I.testBit m at hh
  unfold S at hh
  rw [Nat.testBit_and,hi,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at hh
  rcases hh with hh | hh
  · right
    obtain ⟨a,ha,hle,hb⟩ := extract Z m L hh
    obtain ⟨ha₀,ha₁,ha₂,ha₃⟩ := good a ha
    let b := m-a
    have heq : a+b=m := Nat.add_sub_of_le hle
    change Z.testBit b = true at hb
    unfold Z at hb
    rw [Nat.testBit_or,Bool.or_eq_true] at hb
    rcases hb with hb|hb
    · obtain ⟨hb₀,_,hb₁,hb₂⟩ := good b (from_list L b hb)
      exact ⟨a,b,ha₀,hb₀,ha₁,heq,ha₂,ha₃,hb₁,hb₂⟩
    rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or] at hb
    have ht : J.testBit b = true ∧ (C six).testBit b = false ∧
        (C twelve).testBit b = false := by
      exact (by decide : ∀ u v w : Bool, (u ^^ ((v || w) && u)) = true →
        u = true ∧ v = false ∧ w = false) _ _ _ hb
    have hj := ht.1
    unfold J at hj
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hj
    have hb₀ : 0 < b := hj.1
    exact ⟨a,b,ha₀,hb₀,ha₁,heq,ha₂,ha₃,
      surviving_prime D b (by omega) hb₀ six 6 (by decide) hp ht.2.1,
      surviving_prime D b (by omega) hb₀ twelve 12 (by decide) hm ht.2.2⟩
  exact Or.inl (from_list E m hh)

lemma sort_parameters (m a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : a+b=m)
    (pa : (6*a-1).Prime) (qa : (12*a-1).Prime)
    (pb : (6*b-1).Prime) (qb : (12*b-1).Prime) :
    ∃ y z : ℕ, y ≤ a ∧ 1 ≤ y ∧ y ≤ z ∧ y+z=m ∧
      (6*y-1).Prime ∧ (12*y-1).Prime ∧ (6*z-1).Prime ∧ (12*z-1).Prime := by
  rcases le_total a b with h|h
  · exact ⟨a,b,le_rfl,ha,h,hs,pa,qa,pb,qb⟩
  exact ⟨b,a,h,hb,h,by omega,pb,qb,pa,qa⟩

lemma necessary_check (a : ℕ) (hp : (6*a-1).Prime) (hq : (12*a-1).Prime) :
    let ok := fun p : ℕ => if p ≤ 157 then decide p.Prime
      else decide (p.gcd (Nat.factorial 157) = 1)
    let T := fun a : ℕ => ok (6*a-1) && ok (12*a-1)
    T a = true := by
  intro ok T
  have h (p : ℕ) (h : p.Prime) : ok p = true := by
    unfold ok
    split
    · exact decide_eq_true h
    exact decide_eq_true (h.coprime_factorial_of_lt (by omega)).gcd_eq_one
  unfold T
  rw [Bool.and_eq_true]
  exact ⟨h _ hp,h _ hq⟩

set_option maxHeartbeats 4000000 in
theorem no_split (m : ℕ) (h : m ∈ ([25,95,105,225,263,288,365,483,547,878,1170] : List ℕ)) :
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=m ∧
       (6*a-1).Prime ∧ (12*a-1).Prime ∧ (6*b-1).Prime ∧ (12*b-1).Prime := by
  have hc :
    let ok := fun p : ℕ => if p ≤ 157 then decide p.Prime
      else decide (p.gcd (Nat.factorial 157) = 1)
    let T := fun a : ℕ => ok (6*a-1) && ok (12*a-1)
    ([25,95,105,225,263,288,365,483,547,878,1170] : List ℕ).all (fun n =>
      (List.range (n+1)).all fun a => !(T a && T (n-a))) = true := by decide +kernel
  rintro ⟨a,b,ha,hb,hs,pa,qa,pb,qb⟩
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc m h) a (List.mem_range.mpr (by omega))
  rw [show m-a=b by omega] at ht
  rw [Bool.not_eq_true',Bool.eq_false_iff] at ht
  apply ht
  rw [Bool.and_eq_true]
  exact ⟨necessary_check _ pa qa,necessary_check _ pb qb⟩

/-- Exact exceptional list for x = 1, recorded as sums m = n-1. -/
theorem exact_exceptions (m : ℕ) (hl : 2 ≤ m) (hu : m < 1048576) :
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=m ∧ (6*a-1).Prime ∧ (12*a-1).Prime ∧
      (6*b-1).Prime ∧ (12*b-1).Prime) ↔ m ∉ ([25,95,105,225,263,288,365,483,547,878,1170] : List ℕ) := by
  refine ⟨fun h he => no_split _ he h,fun h => ?_⟩
  obtain ⟨a,b,ha,hb,_,ht⟩ := (split_or_exception m hl hu).resolve_left h
  exact ⟨a,b,ha,hb,ht⟩

lemma sg_of_pair (a : ℕ) (hp : (6*a-1).Prime) (hq : (12*a-1).Prime) :
    IsSophieGermain (6*a-1) := by
  have := hp.two_le
  exact ⟨hp,by rwa [show 2*(6*a-1)+1=12*a-1 by omega]⟩

lemma check_five (x y z : ℕ) :
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 3550 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 3550^2 ∧ a.gcd (Nat.factorial 3550) = 1)
    let T := fun a : ℕ => check (6*a-1) && check (12*a-1)
    (T x && T y && T z && T (x*y) && T (x*z)) = true →
    IsSophieGermain (6*x-1) ∧
      IsSophieGermain (6*y-1) ∧ IsSophieGermain (6*z-1) ∧
      IsSophieGermain (6*x*y-1) ∧ IsSophieGermain (6*x*z-1) := by
  intro check T h
  have ok (a : ℕ) (ha : T a = true) : IsSophieGermain (6*a-1) := by
    unfold T at ha
    rw [Bool.and_eq_true] at ha
    exact sg_of_pair _ (check_prime _ ha.1) (check_prime _ ha.2)
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  rw [mul_assoc 6 x y,mul_assoc 6 x z]
  exact ⟨ok x a,ok y b,ok z c,ok _ d,ok _ e⟩

/-- Two choices of a sixth first summand suffice for the entire interval. -/
theorem initial (A : Finset ℕ)
    (hA : 1 ∈ A ∧ 2 ∈ A ∧ 15 ∈ A ∧ 60 ∈ A ∧ 175 ∈ A ∧ (85 ∈ A ∨ 235 ∈ A))
    (n : ℕ) (hn : 3 ≤ n) (hu : n ≤ 1048576) :
    ∃ x y z : ℕ, x ∈ A ∧ y ≤ 12210 ∧ x+y+z=n ∧ y ≤ z ∧ IsSophieGermain (6*x-1) ∧
      IsSophieGermain (6*y-1) ∧ IsSophieGermain (6*z-1) ∧
      IsSophieGermain (6*x*y-1) ∧ IsSophieGermain (6*x*z-1) := by
  obtain ⟨h1,h2,h15,h60,h175,hchoice⟩ := hA
  rcases split_or_exception (n-1) (by omega) (by omega) with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h
    · rw [show n=26 by omega]
      exact ⟨15,2,9,h15,by decide,by decide,by decide,check_five _ _ _ (by decide +kernel)⟩
    · rw [show n=96 by omega]
      exact ⟨60,4,32,h60,by decide,by decide,by decide,check_five _ _ _ (by decide +kernel)⟩
    · rw [show n=106 by omega]
      exact ⟨15,42,49,h15,by decide,by decide,by decide,check_five _ _ _ (by decide +kernel)⟩
    · rw [show n=226 by omega]
      exact ⟨175,22,29,h175,by decide,by decide,by decide,check_five _ _ _ (by decide +kernel)⟩
    · rw [show n=264 by omega]
      exact ⟨2,15,247,h2,by decide,by decide,by decide,check_five _ _ _ (by decide +kernel)⟩
    · rw [show n=289 by omega]
      exact ⟨175,7,107,h175,by decide,by decide,by decide,check_five _ _ _ (by decide +kernel)⟩
    · rw [show n=366 by omega]
      rcases hchoice with h85|h235
      · exact ⟨85,39,242,h85,by decide,by decide,by decide,check_five _ _ _ (by decide +kernel)⟩
      exact ⟨235,32,99,h235,by decide,by decide,by decide,check_five _ _ _ (by decide +kernel)⟩
    · rw [show n=484 by omega]
      exact ⟨2,235,247,h2,by decide,by decide,by decide,check_five _ _ _ (by decide +kernel)⟩
    · rw [show n=548 by omega]
      exact ⟨175,39,334,h175,by decide,by decide,by decide,check_five _ _ _ (by decide +kernel)⟩
    · rw [show n=879 by omega]
      exact ⟨2,30,847,h2,by decide,by decide,by decide,check_five _ _ _ (by decide +kernel)⟩
    · rw [show n=1171 by omega]
      exact ⟨2,322,847,h2,by decide,by decide,by decide,check_five _ _ _ (by decide +kernel)⟩
  obtain ⟨a,b,ha,hb,hle,hs,pa,qa,pb,qb⟩ := h
  obtain ⟨y,z,hy,_,hyz,hs,py,qy,pz,qz⟩ := sort_parameters _ _ _ ha hb hs pa qa pb qb
  have gy := sg_of_pair _ py qy
  have gz := sg_of_pair _ pz qz
  exact ⟨1,y,z,h1,hy.trans hle,by omega,hyz,sg_of_pair _ (by decide) (by decide),gy,gz,gy,gz⟩

lemma filter_sg (a : ℕ) (hp : IsSophieGermain (6*a-1)) :
    let ok := fun p : ℕ => if p ≤ 60 then decide p.Prime
      else if p ≤ 1800 then decide (p.gcd (Nat.factorial 60) = 1)
      else decide (p.gcd (Nat.factorial 1800) = 1)
    let T := fun a : ℕ => ok (6*a-1) && ok (12*a-1)
    T a = true := by
  intro ok T
  have h (p : ℕ) (h : p.Prime) : ok p = true := by
    unfold ok
    split
    · exact decide_eq_true h
    split <;> exact decide_eq_true (h.coprime_factorial_of_lt (by omega)).gcd_eq_one
  obtain ⟨hp,hq⟩ := hp
  have := hp.two_le
  rw [show 2*(6*a-1)+1=12*a-1 by omega] at hq
  unfold T
  rw [Bool.and_eq_true]
  exact ⟨h _ hp,h _ hq⟩

/- Constraints from seven small inputs. It suffices to have a
one-way primality filter here, since we are ruling out witnesses. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma forced (n x y z : ℕ) (hn : n ∈ ([3,26,96,226,264,366,484] : List ℕ))
    (h : x+y+z=n ∧ y ≤ z ∧ IsSophieGermain (6*x-1) ∧
      IsSophieGermain (6*y-1) ∧ IsSophieGermain (6*z-1) ∧
      IsSophieGermain (6*x*y-1) ∧ IsSophieGermain (6*x*z-1)) :
    (n=3 → x=1) ∧ (n=26 → x=15) ∧ (n=96 → x=60) ∧ (n=226 → x=175) ∧
    (n=264 → x=2 ∨ x=9 ∨ x=32 ∨ x=152) ∧ (n=366 → x=85 ∨ x=235) ∧
    (n=484 → x=2 ∨ x=4 ∨ x=14 ∨ x=19 ∨ x=42 ∨ x=109 ∨ x=110 ∨ x=242 ∨ x=400) := by
  have hc :
    let ok := fun p : ℕ => if p ≤ 60 then decide p.Prime
      else if p ≤ 1800 then decide (p.gcd (Nat.factorial 60) = 1)
      else decide (p.gcd (Nat.factorial 1800) = 1)
    let T := fun a : ℕ => ok (6*a-1) && ok (12*a-1)
    let C := (List.range 485).filter T
    ([3,26,96,226,264,366,484] : List ℕ).all (fun n =>
      C.all fun x => C.all fun y =>
        let z := n-x-y
        !(decide (x+y+y ≤ n) && T z && T (x*y) && T (x*z)) ||
        decide ((n=3 → x=1) ∧ (n=26 → x=15) ∧ (n=96 → x=60) ∧ (n=226 → x=175) ∧
          (n=264 → x=2 ∨ x=9 ∨ x=32 ∨ x=152) ∧ (n=366 → x=85 ∨ x=235) ∧
          (n=484 → x=2 ∨ x=4 ∨ x=14 ∨ x=19 ∨ x=42 ∨ x=109 ∨ x=110 ∨ x=242 ∨ x=400))) = true := by decide +kernel
  obtain ⟨hs,hle,hx,hy,hz,hxy,hxz⟩ := h
  have hu : n ≤ 484 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    omega
  have ht := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc n hn) x
    (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),filter_sg _ hx⟩)) y
    (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),filter_sg _ hy⟩)
  rw [show n-x-y=z by omega,Bool.or_eq_true] at ht
  apply of_decide_eq_true
  apply ht.resolve_left
  rw [Bool.not_eq_true',Bool.not_eq_false,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,decide_eq_true_eq]
  rw [mul_assoc 6 x y] at hxy
  rw [mul_assoc 6 x z] at hxz
  exact ⟨⟨⟨by omega,filter_sg _ hz⟩,filter_sg _ hxy⟩,filter_sg _ hxz⟩

/-- Four singleton constraints and two disjoint sets of candidates
fill all six slots. The test at 484 leaves only 2 in the fifth slot. -/
theorem rigidity (A : Finset ℕ) (hcard : A.card ≤ 6)
    (h : ∀ n : ℕ, 3 ≤ n → n ≤ 484 → ∃ x y z : ℕ, x ∈ A ∧ x+y+z=n ∧ y ≤ z ∧ IsSophieGermain (6*x-1) ∧
      IsSophieGermain (6*y-1) ∧ IsSophieGermain (6*z-1) ∧
      IsSophieGermain (6*x*y-1) ∧ IsSophieGermain (6*x*z-1)) :
    A = {1,2,15,60,175,85} ∨ A = {1,2,15,60,175,235} := by
  have get (n : ℕ) (hn : n ∈ ([3,26,96,226,264,366,484] : List ℕ)) :
      ∃ x ∈ A, (n=3 → x=1) ∧ (n=26 → x=15) ∧ (n=96 → x=60) ∧ (n=226 → x=175) ∧
    (n=264 → x=2 ∨ x=9 ∨ x=32 ∨ x=152) ∧ (n=366 → x=85 ∨ x=235) ∧
    (n=484 → x=2 ∨ x=4 ∨ x=14 ∨ x=19 ∨ x=42 ∨ x=109 ∨ x=110 ∨ x=242 ∨ x=400) := by
    have hh := hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    obtain ⟨x,y,z,hx,ht⟩ := h n (by omega) (by omega)
    exact ⟨x,hx,forced n x y z hn ht⟩
  obtain ⟨u,hu,ru⟩ := get 3 (by decide)
  have h1 : 1 ∈ A := (ru.1 rfl) ▸ hu
  clear ru
  obtain ⟨v,hv,rv⟩ := get 26 (by decide)
  have h15 : 15 ∈ A := (rv.2.1 rfl) ▸ hv
  clear rv
  obtain ⟨w,hw,r96⟩ := get 96 (by decide)
  have h60 : 60 ∈ A := (r96.2.2.1 rfl) ▸ hw
  clear r96
  obtain ⟨q,hq,rq⟩ := get 226 (by decide)
  have h175 : 175 ∈ A := (rq.2.2.2.1 rfl) ▸ hq
  clear rq
  obtain ⟨a,ha,ra⟩ := get 264 (by decide)
  have ha' := ra.2.2.2.2.1 rfl
  clear ra
  obtain ⟨b,hb,rb⟩ := get 366 (by decide)
  have hb' := rb.2.2.2.2.2.1 rfl
  clear rb
  obtain ⟨c,hc,rc⟩ := get 484 (by decide)
  have hc' := rc.2.2.2.2.2.2 rfl
  clear rc
  let U : Finset ℕ := {1,a,15,60,175,b}
  have hU : U.card=6 := by
    rcases ha' with rfl|rfl|rfl|rfl <;> rcases hb' with rfl|rfl <;> decide
  have hsub : U ⊆ A := by
    simp only [U,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨h1,ha,h15,h60,h175,hb⟩
  have he : A = U := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hw' : c ∈ U := he ▸ hc
  simp only [U,mem_insert,mem_singleton] at hw'
  have ha2 : a=2 := by omega
  rw [he]
  unfold U
  rcases hb' with rfl|rfl
  · left; rw [ha2]
  right; rw [ha2]

/-- The two minimum covers, for every prefix ending between 484 and 2^20. -/
theorem minimum_covers (A : Finset ℕ) (hc : A.card ≤ 6)
    (N : ℕ) (hl : 484 ≤ N) (hu : N ≤ 1048576) :
    (∀ n : ℕ, 3 ≤ n → n ≤ N → ∃ x y z : ℕ, x ∈ A ∧ x+y+z=n ∧ y ≤ z ∧ IsSophieGermain (6*x-1) ∧
      IsSophieGermain (6*y-1) ∧ IsSophieGermain (6*z-1) ∧
      IsSophieGermain (6*x*y-1) ∧ IsSophieGermain (6*x*z-1)) ↔
      A = {1,2,15,60,175,85} ∨ A = {1,2,15,60,175,235} := by
  constructor
  · exact fun h => rigidity A hc (fun n hn hn' => h n hn (hn'.trans hl))
  intro h n hn hn'
  have ha : 1 ∈ A ∧ 2 ∈ A ∧ 15 ∈ A ∧ 60 ∈ A ∧ 175 ∈ A ∧ (85 ∈ A ∨ 235 ∈ A) := by
    rcases h with rfl | rfl <;> decide
  obtain ⟨x,y,z,hx,_,ht⟩ := initial A ha n hn (hn'.trans hu)
  exact ⟨x,y,z,hx,ht⟩

/-- A composite survivor has exactly two prime factors, counted with
multiplicity, in a factor-of-four window. -/
lemma balanced (B q : ℕ) (hb : 3 ≤ B) (hu : q < 4*(B+1)^2) :
    let R := fun q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ B < d
    let F := fun q : ℕ => ∃ u v : ℕ, u.Prime ∧ v.Prime ∧
      B < u ∧ u ≤ v ∧ v < 4*(B+1) ∧ u*v=q
    R q → (¬ q.Prime ↔ F q) := by
  intro R F hq
  constructor
  · intro hn
    obtain ⟨hq',hr⟩ := hq
    let u := q.minFac
    let v := q/u
    have hp : u.Prime := Nat.minFac_prime (by omega)
    have he : u*v=q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
    have hv : u ≤ v := Nat.minFac_le_div (by omega) hn
    have hB : B < u := (hr u hp.two_le (Nat.minFac_dvd q)).resolve_left
      (fun h => hn (h ▸ hp))
    have hle : v < 4*(B+1) := by
      by_contra! h
      have h' := Nat.mul_le_mul hB h
      nlinarith
    refine ⟨u,v,hp,?_,hB,hv,hle,he⟩
    have hh : 1 < v := hp.two_le.trans hv
    by_contra hc
    have hf := Nat.minFac_sq_le_self (by omega : 0 < v) hc
    have hvp := Nat.minFac_prime (by omega : v ≠ 1)
    have hd : v.minFac ∣ q := (Nat.minFac_dvd v).trans ⟨u,by rw [mul_comm,he]⟩
    have hmin : u ≤ v.minFac := Nat.minFac_le_of_dvd hvp.two_le hd
    have hs := Nat.pow_le_pow_left (hB.trans_le hmin : B+1 ≤ v.minFac) 2
    nlinarith
  rintro ⟨u,v,hp,hv,_,_,_,rfl⟩ h
  rcases (Nat.dvd_prime h).mp (dvd_mul_right u v) with hu|hu
  · exact hp.ne_one hu
  exact hv.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one,← hu]))

/-- Exact symmetric sieve identity. D records a balanced semiprime
on the first side. The intersection term corrects for simultaneous
losses on both sides of the same ordered split. -/
theorem sieve_identity (B m : ℕ) (hb : 3 ≤ B) (hu : 12*m < 4*(B+1)^2) :
    let R := fun q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ B < d
    let A := fun t : ℕ => R (6*t-1) ∧ R (12*t-1)
    let C := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ A t ∧ A (m-t)}
    let F := fun q : ℕ => ∃ u v : ℕ, u.Prime ∧ v.Prime ∧
      B < u ∧ u ≤ v ∧ v < 4*(B+1) ∧ u*v=q
    let bad := fun t : ℕ => F (6*t-1) ∨ F (12*t-1)
    let D := {t ∈ C | bad t}
    let E := {t ∈ C | bad (m-t)}
    let T := fun t : ℕ => (6*t-1).Prime ∧ (12*t-1).Prime
    let W := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ T t ∧ T (m-t)}
    C.ncard + (D ∩ E).ncard = W.ncard + 2*D.ncard := by
  intro R A C F bad D E T W
  have primeR (q : ℕ) (h : q.Prime) : R q := by
    refine ⟨h.one_lt,?_⟩
    intro d hd hdq
    exact Or.inl (((Nat.dvd_prime h).mp hdq).resolve_left (by omega))
  have hc : C.Finite := (Set.finite_Iic m).subset fun t ht =>
    show t ≤ m from Nat.le_of_succ_le ht.2.1
  have hd : D ⊆ C := fun _ h => h.1
  have he : E ⊆ C := fun _ h => h.1
  have flip (t : ℕ) (h : t ∈ C) : m-t ∈ C := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    exact ⟨by omega,by omega,h₄,by rwa [Nat.sub_sub_self (by omega : t ≤ m)]⟩
  have hde : D.ncard = E.ncard := by
    apply Set.ncard_congr (fun t _ => m-t)
    · rintro t ⟨h,hb⟩
      exact ⟨flip _ h,by rwa [Nat.sub_sub_self (Nat.le_of_succ_le h.2.1)]⟩
    · intro a b ha hd' he'
      have h₁ : a+1 ≤ m := ha.1.2.1
      have h₂ : b+1 ≤ m := hd'.1.2.1
      change m-a=m-b at he'
      omega
    rintro b ⟨h,hb⟩
    exact ⟨m-b,⟨flip _ h,hb⟩,Nat.sub_sub_self (Nat.le_of_succ_le h.2.1)⟩
  have ht (t : ℕ) (h : t ≤ m) : T t ↔ A t ∧ ¬ bad t := by
    constructor
    · rintro ⟨p,q⟩
      have p' := primeR _ p
      have q' := primeR _ q
      refine ⟨⟨p',q'⟩,?_⟩
      rintro (hp|hq)
      · exact (balanced B _ hb (by omega : 6*t-1 < 4*(B+1)^2) p').mpr hp p
      exact (balanced B _ hb (by omega : 12*t-1 < 4*(B+1)^2) q').mpr hq q
    rintro ⟨⟨p,q⟩,hbad⟩
    constructor
    · by_contra hn
      exact hbad (Or.inl ((balanced B _ hb (by omega : 6*t-1 < 4*(B+1)^2) p).mp hn))
    by_contra hn
    exact hbad (Or.inr ((balanced B _ hb (by omega : 12*t-1 < 4*(B+1)^2) q).mp hn))
  have hw : C \ (D ∪ E) = W := by
    ext t
    constructor
    · rintro ⟨hc,hne⟩
      exact ⟨hc.1,hc.2.1,(ht t (Nat.le_of_succ_le hc.2.1)).mpr
        ⟨hc.2.2.1,fun h => hne (Or.inl ⟨hc,h⟩)⟩,
        (ht _ (Nat.sub_le m t)).mpr ⟨hc.2.2.2,fun h => hne (Or.inr ⟨hc,h⟩)⟩⟩
    rintro ⟨ha,hb,h₁,h₂⟩
    obtain ⟨p,hp⟩ := (ht _ (Nat.le_of_succ_le hb)).mp h₁
    obtain ⟨q,hq⟩ := (ht _ (Nat.sub_le m t)).mp h₂
    refine ⟨⟨ha,hb,p,q⟩,?_⟩
    rintro (h|h)
    · exact hp h.2
    exact hq h.2
  have h₁ := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset hd he) hc
  rw [hw] at h₁
  have h₂ := Set.ncard_union_add_ncard_inter D E (hc.subset hd) (hc.subset he)
  omega

/-- A lower bound for pairs of parameters surviving trial division
through the square root of 6N, allowing the tested primes themselves. -/
def H1 : Prop :=
  ∀ k : ℕ, 20 ≤ k → ∀ m : ℕ, 2^k ≤ m → m < 2*2^k →
    let N := 2^k
    let B := (6*N).sqrt
    let R := fun q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ B < d
    let A := fun t : ℕ => R (6*t-1) ∧ R (12*t-1)
    let C := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ A t ∧ A (m-t)}
    N.sqrt/3 ≤ C.ncard

/-- Upper bound on the one-sided count with a prime factor in the
remaining window. By symmetry, this controls the other side as well. -/
def H2 : Prop :=
  ∀ k : ℕ, 20 ≤ k → ∀ m : ℕ, 2^k ≤ m → m < 2*2^k →
    let N := 2^k
    let B := (6*N).sqrt
    let R := fun q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ B < d
    let A := fun t : ℕ => R (6*t-1) ∧ R (12*t-1)
    let C := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ A t ∧ A (m-t)}
    let F := fun q : ℕ => ∃ u v : ℕ, u.Prime ∧ v.Prime ∧
      B < u ∧ u ≤ v ∧ v < 4*(B+1) ∧ u*v=q
    let bad := fun t : ℕ => F (6*t-1) ∨ F (12*t-1)
    let D := {t ∈ C | bad t}
    4*D.ncard ≤ C.ncard

/-- Quantitative consequence for ordered splits with x fixed to 1. -/
theorem multiplicity (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 20 ≤ k)
    (m : ℕ) (hl : 2^k ≤ m) (hu : m < 2*2^k) :
    let T := fun t : ℕ => (6*t-1).Prime ∧ (12*t-1).Prime
    let W := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ T t ∧ T (m-t)}
    (2^k : ℕ).sqrt/6 ≤ W.ncard := by
  intro T W
  let N := 2^k
  let B := (6*N).sqrt
  let R := fun q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ B < d
  let A := fun t : ℕ => R (6*t-1) ∧ R (12*t-1)
  let C := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ A t ∧ A (m-t)}
  let F := fun q : ℕ => ∃ u v : ℕ, u.Prime ∧ v.Prime ∧
    B < u ∧ u ≤ v ∧ v < 4*(B+1) ∧ u*v=q
  let bad := fun t : ℕ => F (6*t-1) ∨ F (12*t-1)
  let D := {t ∈ C | bad t}
  let E := {t ∈ C | bad (m-t)}
  have hlo : 2^20 ≤ N := Nat.pow_le_pow_right (by decide) hk
  have hb : 3 ≤ B := Nat.le_sqrt.mpr (by omega)
  have hlim : 12*m < 4*(B+1)^2 := by
    have hs : 6*N < (B+1)*(B+1) := Nat.lt_succ_sqrt _
    rw [sq]
    change m < 2*N at hu
    omega
  have hc : N.sqrt/3 ≤ C.ncard := h₁ k hk m hl hu
  have hd : 4*D.ncard ≤ C.ncard := h₂ k hk m hl hu
  have he : C.ncard + (D ∩ E).ncard = W.ncard + 2*D.ncard :=
    sieve_identity B m hb hlim
  change N.sqrt/6 ≤ W.ncard
  omega

/-- Under the two estimates, any set satisfying the six membership
conditions covers every n from 3 on. The infinite tail uses only x = 1. -/
theorem global_cover (h₁ : H1) (h₂ : H2) (A : Finset ℕ)
    (ha : 1 ∈ A ∧ 2 ∈ A ∧ 15 ∈ A ∧ 60 ∈ A ∧ 175 ∈ A ∧ (85 ∈ A ∨ 235 ∈ A)) (n : ℕ) (hn : 3 ≤ n) :
    ∃ x y z : ℕ, x ∈ A ∧ x+y+z=n ∧ y ≤ z ∧ IsSophieGermain (6*x-1) ∧
      IsSophieGermain (6*y-1) ∧ IsSophieGermain (6*z-1) ∧
      IsSophieGermain (6*x*y-1) ∧ IsSophieGermain (6*x*z-1) := by
  by_cases h : n ≤ 1048576
  · obtain ⟨x,y,z,hx,_,ht⟩ := initial A ha n hn h
    exact ⟨x,y,z,hx,ht⟩
  have h1 := ha.1
  let m := n-1
  let k := Nat.log 2 m
  have hm : 2^20 ≤ m := by unfold m; omega
  have hk : 20 ≤ k := Nat.le_log_of_pow_le (by decide) hm
  have hl : 2^k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hu : m < 2*2^k := by
    rw [mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let T := fun t : ℕ => (6*t-1).Prime ∧ (12*t-1).Prime
  let W := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ T t ∧ T (m-t)}
  have hc : (2^k : ℕ).sqrt/6 ≤ W.ncard := multiplicity h₁ h₂ k hk m hl hu
  have hp : 6 ≤ (2^k : ℕ).sqrt := Nat.le_sqrt.mpr
    ((show 6*6 ≤ 2^20 by decide).trans (Nat.pow_le_pow_right (by decide) hk))
  obtain ⟨a,ha,hb,⟨pa,qa⟩,pb,qb⟩ := Set.nonempty_of_ncard_ne_zero
    (show W.ncard ≠ 0 by omega)
  obtain ⟨y,z,_,_,hyz,hs,py,qy,pz,qz⟩ :=
    sort_parameters m a (m-a) ha (by omega) (by omega) pa qa pb qb
  have gy := sg_of_pair _ py qy
  have gz := sg_of_pair _ pz qz
  exact ⟨1,y,z,h1,by unfold m at hs; omega,hyz,sg_of_pair _ (by decide) (by decide),gy,gz,gy,gz⟩

theorem main : H1 → H2 → OMA.R_oeis_a230040_R1.H2 := by
  intro h₁ h₂ n _ hn
  obtain ⟨x,y,z,_,h⟩ := global_cover h₁ h₂ {1,2,15,60,175,85} (by decide) n hn
  exact ⟨x,y,z,h⟩

end OMA.R_oeis_a230040_R1_H2_R2
