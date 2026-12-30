import OMAReductions.R_oeis_a230037_R1

-- Reduction oeis-a230037.R1.H2.R2 of step oeis-a230037.R1.H2
-- Source: https://oeis.org/A230037
-- Credit: @keiichisince1986-bot for the statement, @prathameshnium for #36184.
-- Credit: @kumagi, building on my bitset and factorial gcd checks in #387522, #387646, #387717, #387795, #387909.
-- Credit: @nixhound for the x = 1 observation in the step notes.
-- Credit: @green1052 for the shifted union method in #222656.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a230219.R1.H1.lean

namespace OMA.R_oeis_a230037_R1_H2_R2
open Finset OMA.S_oeis_a230037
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

lemma surviving_prime (D : List ℕ) (i : ℕ) (hi : i < 1048576) (hip : 0 < i)
    (start : ℕ → ℕ) (c b : ℕ) (hcb : c=1 ∧ b=0 ∨ c=0 ∧ b=1) :
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
    let C := D.foldr (fun p v => mask p ||| v) 0
    (List.range 2511).all (fun i => decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0) ||
      D.any (fun p => decide (p ∣ i ∧ 1 < p ∧ p%2=1 ∧ p%3≠0 ∧
        0 < start p ∧ start p < p ∧ p ∣ 6*start p+c-b))) = true →
    C.testBit i = false → (6*i+c-b).Prime := by
  intro mask C hD hC
  by_contra hn
  let d := (6*i+c-b).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd' : d ∣ 6*i+c-b := Nat.minFac_dvd _
  have hs : d^2 ≤ 6*i+c-b := Nat.minFac_sq_le_self (by omega) hn
  have hub : d < 2511 := by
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
  have hc := List.all_eq_true.mp hD d (List.mem_range.mpr hub)
  have hne := hd.two_le
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hc
  obtain ⟨p,hp,hpd,hp',hodd,hthree,hpos,hsmall,hstart⟩ := hc.resolve_left
    (not_or.mpr ⟨Nat.not_le.mpr hne, not_or.mpr ⟨ho,ht⟩⟩)
  have he : 6*i+c-b ≡ 6*start p+c-b [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr (hpd.trans hd')).trans
      (Nat.modEq_zero_iff_dvd.mpr hstart).symm
  have he' : 6*i+c ≡ 6*start p+c [MOD p] := by
    have hh := he.add_right b
    rwa [Nat.sub_add_cancel (by omega : b ≤ 6*i+c),
      Nat.sub_add_cancel (by omega : b ≤ 6*start p+c)] at hh
  have hcop : p.Coprime (2*3) := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd),
     (Nat.prime_three.coprime_iff_not_dvd.mpr
       (fun h => hthree (Nat.mod_eq_zero_of_dvd h))).symm⟩
  have hm : i ≡ start p [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one (Nat.ModEq.add_right_cancel .rfl he')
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

/- For x = 1 it suffices to split n-1 into two twin parameters.
Two progression sieves test the signs independently. The small list L
restores all needed primes struck by their own progressions. Shifting
Z by L covers the interval of sums apart from the explicit list E. -/
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
theorem certificate :
    ∃ L D : List ℕ,
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 3550 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 3550^2 ∧ a.gcd (Nat.factorial 3550) = 1)
    let plus := fun p : ℕ => if p%6=1 then (p-1)/6 else (5*p-1)/6
    let minus := fun p : ℕ => p - plus p
    let C := fun (start : ℕ → ℕ) =>
      let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
        (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
      D.foldr (fun p v => mask p ||| v) 0
    let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
    let J := ((2^1048575-1) <<< 1 : ℕ)
    let Z := orL L 1 ||| (J ^^^ ((C plus ||| C minus) &&& J))
    let E : List ℕ := [16,67,86,131,151,186,191,211,226,541,701]
    let S := orL L Z ||| orL E 1
    let I := ((2^1048574-1) <<< 2 : ℕ)
    let valid := fun (start : ℕ → ℕ) (c b : ℕ) =>
      (List.range 2511).all (fun i => decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0) ||
        D.any (fun p => decide (p ∣ i ∧ 1 < p ∧ p%2=1 ∧ p%3≠0 ∧
          0 < start p ∧ start p < p ∧ p ∣ 6*start p+c-b))) = true
    L.all (fun a => decide (0<a ∧ a ≤ 10777) && check (6*a-1) && check (6*a+1)) = true ∧
    valid plus 1 0 ∧ valid minus 0 1 ∧ I &&& S = I := by
  refine ⟨([
    [10777,10763,10742,10717,10698,10692,10640,10615,10608,10600,10598,10570,10565,10552,10533,10505,10498,10497,10495,10488,10383,10365,10357,10355],
    [10330,10260,10245,10230,10222,10192,10153,10150,10148,10127,10110,10108,10043,10028,10017,10015,9945,9938,9912,9907,9903,9893,9870,9868],
    [9842,9837,9835,9818,9798,9767,9742,9740,9732,9728,9705,9695,9692,9685,9650,9632,9593,9588,9558,9555,9545,9537,9532,9487],
    [9485,9482,9468,9452,9433,9422,9417,9413,9378,9373,9368,9350,9340,9322,9317,9303,9277,9272,9270,9240,9223,9222,9203,9175],
    [9153,9105,9097,9090,9083,9070,9067,9002,8983,8953,8935,8932,8925,8880,8878,8872,8862,8858,8848,8817,8810,8785,8757,8727],
    [8715,8697,8678,8662,8645,8638,8628,8620,8580,8573,8570,8558,8557,8540,8533,8522,8510,8495,8482,8432,8425,8410,8377,8355],
    [8342,8337,8332,8323,8320,8298,8290,8278,8258,8255,8235,8232,8228,8222,8213,8200,8195,8187,8172,8165,8145,8143,8137,8130],
    [8122,8113,8108,8090,8080,8068,8052,8020,7968,7963,7957,7952,7950,7943,7903,7898,7892,7858,7843,7805,7803,7795,7780,7765],
    [7740,7725,7718,7712,7697,7682,7675,7637,7598,7557,7553,7530,7523,7520,7462,7450,7437,7422,7397,7380,7378,7367,7355,7348],
    [7338,7327,7315,7298,7297,7275,7268,7263,7257,7233,7220,7175,7150,7140,7117,7107,7095,7077,7068,7047,7037,7030,7012,7003],
    [6997,6993,6975,6960,6935,6920,6902,6898,6872,6867,6863,6857,6808,6783,6773,6755,6738,6692,6688,6673,6640,6638,6585,6562],
    [6557,6540,6538,6527,6507,6487,6458,6452,6445,6442,6435,6428,6410,6408,6388,6373,6332,6302,6297,6282,6265,6262,6258,6227],
    [6223,6218,6200,6170,6155,6150,6132,6130,6088,6078,6057,6018,6002,5983,5973,5967,5955,5932,5922,5918,5908,5880,5847,5842],
    [5827,5808,5807,5793,5775,5765,5752,5750,5745,5728,5717,5710,5702,5693,5688,5672,5638,5635,5628,5625,5603,5600,5598,5558],
    [5555,5548,5530,5525,5512,5495,5490,5485,5472,5467,5453,5435,5427,5422,5407,5402,5395,5387,5383,5365,5357,5353,5343,5338],
    [5308,5295,5288,5287,5257,5252,5232,5220,5208,5197,5192,5187,5180,5145,5142,5140,5093,5082,5078,5065,5045,5023,5015,5002],
    [4980,4960,4945,4928,4900,4898,4868,4855,4837,4792,4777,4770,4762,4758,4735,4725,4718,4713,4697,4685,4683,4657,4653,4632],
    [4625,4623,4615,4597,4590,4588,4580,4568,4547,4540,4518,4510,4492,4482,4480,4477,4455,4452,4450,4447,4377,4375,4352,4333],
    [4322,4308,4300,4267,4263,4245,4235,4218,4217,4195,4172,4163,4153,4070,4062,4030,4018,3985,3972,3957,3948,3945,3938,3927],
    [3923,3895,3882,3867,3843,3840,3838,3827,3810,3790,3783,3773,3770,3762,3757,3747,3728,3713,3712,3693,3685,3682,3673,3640],
    [3623,3608,3602,3600,3598,3593,3587,3582,3563,3553,3532,3510,3503,3502,3497,3483,3468,3462,3458,3453,3440,3425,3418,3413],
    [3407,3393,3372,3358,3337,3332,3327,3315,3307,3292,3283,3257,3245,3238,3237,3230,3202,3197,3190,3180,3153,3152,3090,3087],
    [3052,3048,3042,3022,3020,3010,3008,3007,2998,2993,2987,2985,2973,2965,2958,2947,2943,2933,2930,2915,2903,2898,2882,2868],
    [2865,2838,2830,2817,2805,2782,2775,2772,2742,2727,2705,2698,2690,2678,2677,2662,2648,2623,2622,2608,2607,2597,2560,2555],
    [2548,2545,2523,2478,2438,2432,2427,2425,2408,2398,2387,2375,2347,2335,2333,2322,2317,2313,2305,2293,2287,2285,2282,2280],
    [2233,2223,2203,2168,2167,2153,2137,2102,2090,2063,2042,2040,2027,2018,2012,2007,1995,1990,1972,1963,1953,1950,1925,1915],
    [1892,1862,1860,1853,1845,1843,1823,1815,1810,1785,1755,1750,1743,1738,1722,1717,1712,1690,1682,1678,1673,1668,1655,1643],
    [1628,1620,1613,1605,1577,1573,1572,1570,1557,1547,1540,1507,1502,1500,1495,1477,1473,1470,1438,1433,1423,1405,1398,1382],
    [1372,1370,1348,1335,1325,1313,1293,1265,1260,1258,1248,1243,1225,1222,1218,1202,1188,1160,1158,1145,1138,1132,1130,1127],
    [1117,1115,1110,1095,1092,1075,1060,1050,1045,1033,1022,1015,980,978,975,957,943,942,940,920,917,913,907,903],
    [880,872,850,837,835,828,822,800,798,787,775,773,758,753,747,737,723,712,710,707,705,703,693,688],
    [682,675,670,667,655,653,642,637,628,612,597,593,590,588,578,577,565,562,560,555,550,543,542,528],
    [520,500,495,467,465,455,452,448,443,432,425,397,390,385,378,373,357,355,352,348,347,338,333,325],
    [322,313,312,298,287,283,278,270,268,248,247,242,238,220,217,215,213,205,192,182,177,175,172,170],
    [147,143,138,137,135,110,107,103,100,95,87,77,72,70,58,52,47,45,40,38,33,32,30,25],
    [23,18,17,12,10,7,5,3,2,1]] : List (List ℕ)).flatten,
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
    [2447,2459,2467,2473,2477,2503]] : List (List ℕ)).flatten,?_⟩
  decide +kernel

theorem split_or_exception (m : ℕ) (hl : 2 ≤ m) (hu : m < 1048576) :
    m ∈ ([16,67,86,131,151,186,191,211,226,541,701] : List ℕ) ∨
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≤ 10777 ∧ a+b=m ∧
      (6*a-1).Prime ∧ (6*a+1).Prime ∧ (6*b-1).Prime ∧ (6*b+1).Prime := by
  obtain ⟨L,D,h⟩ := certificate
  let plus := fun p : ℕ => if p%6=1 then (p-1)/6 else (5*p-1)/6
  let minus := fun p : ℕ => p - plus p
  let C := fun (start : ℕ → ℕ) =>
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
    D.foldr (fun p v => mask p ||| v) 0
  let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
  let J := ((2^1048575-1) <<< 1 : ℕ)
  let Z := orL L 1 ||| (J ^^^ ((C plus ||| C minus) &&& J))
  let E : List ℕ := [16,67,86,131,151,186,191,211,226,541,701]
  let S := orL L Z ||| orL E 1
  let I := ((2^1048574-1) <<< 2 : ℕ)
  obtain ⟨hv,hp,hm,hs⟩ := h
  have good (a : ℕ) (ha : a ∈ L) :
      0 < a ∧ a ≤ 10777 ∧ (6*a-1).Prime ∧ (6*a+1).Prime := by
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
    have ht : J.testBit b = true ∧ (C plus).testBit b = false ∧
        (C minus).testBit b = false := by
      exact (by decide : ∀ u v w : Bool, (u ^^ ((v || w) && u)) = true →
        u = true ∧ v = false ∧ w = false) _ _ _ hb
    have hj := ht.1
    unfold J at hj
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hj
    have hb₀ : 0 < b := hj.1
    exact ⟨a,b,ha₀,hb₀,ha₁,heq,ha₂,ha₃,
      surviving_prime D b (by omega) hb₀ minus 0 1 (by decide) hm ht.2.2,
      surviving_prime D b (by omega) hb₀ plus 1 0 (by decide) hp ht.2.1⟩
  exact Or.inl (from_list E m hh)

lemma sort_twins (m a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : a+b=m)
    (pa : (6*a-1).Prime) (qa : (6*a+1).Prime)
    (pb : (6*b-1).Prime) (qb : (6*b+1).Prime) :
    ∃ y z : ℕ, y ≤ a ∧ 1 ≤ y ∧ y ≤ z ∧ y+z=m ∧
      (6*y-1).Prime ∧ (6*y+1).Prime ∧ (6*z-1).Prime ∧ (6*z+1).Prime := by
  rcases le_total a b with h|h
  · exact ⟨a,b,le_rfl,ha,h,hs,pa,qa,pb,qb⟩
  exact ⟨b,a,h,hb,h,by omega,pb,qb,pa,qa⟩

lemma check_four (x y z : ℕ) :
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 3550 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 3550^2 ∧ a.gcd (Nat.factorial 3550) = 1)
    (check (6*x-1) && check (6*x+1) && check (6*y-1) && check (6*y+1) &&
      check (6*z-1) && check (6*z+1) && check (6*x*y-1) && check (6*x*y+1)) = true →
    (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*y-1).Prime ∧ (6*y+1).Prime ∧
      (6*z-1).Prime ∧ (6*z+1).Prime ∧ (6*x*y-1).Prime ∧ (6*x*y+1).Prime := by
  intro check h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩ := h
  exact ⟨check_prime _ a,check_prime _ b,check_prime _ c,check_prime _ d,
    check_prime _ e,check_prime _ f,check_prime _ g,check_prime _ i⟩

/-- An ordered cover with just three possible first summands. -/
theorem initial (n : ℕ) (hn : 3 ≤ n) (hu : n ≤ 1048576) :
    ∃ x y z : ℕ, x ∈ ({1,5,7} : Finset ℕ) ∧ y ≤ 10777 ∧
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*y-1).Prime ∧ (6*y+1).Prime ∧
      (6*z-1).Prime ∧ (6*z+1).Prime ∧ (6*x*y-1).Prime ∧ (6*x*y+1).Prime := by
  rcases split_or_exception (n-1) (by omega) (by omega) with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h
    · rw [show n=17 by omega]
      exact ⟨5,5,7,by decide,by decide,by decide,by decide,by decide,by decide,
        check_four _ _ _ (by decide +kernel)⟩
    · rw [show n=68 by omega]
      exact ⟨5,5,58,by decide,by decide,by decide,by decide,by decide,by decide,
        check_four _ _ _ (by decide +kernel)⟩
    · rw [show n=87 by omega]
      exact ⟨5,5,77,by decide,by decide,by decide,by decide,by decide,by decide,
        check_four _ _ _ (by decide +kernel)⟩
    · rw [show n=132 by omega]
      exact ⟨7,25,100,by decide,by decide,by decide,by decide,by decide,by decide,
        check_four _ _ _ (by decide +kernel)⟩
    · rw [show n=152 by omega]
      exact ⟨7,10,135,by decide,by decide,by decide,by decide,by decide,by decide,
        check_four _ _ _ (by decide +kernel)⟩
    · rw [show n=187 by omega]
      exact ⟨5,5,177,by decide,by decide,by decide,by decide,by decide,by decide,
        check_four _ _ _ (by decide +kernel)⟩
    · rw [show n=192 by omega]
      exact ⟨5,5,182,by decide,by decide,by decide,by decide,by decide,by decide,
        check_four _ _ _ (by decide +kernel)⟩
    · rw [show n=212 by omega]
      exact ⟨5,100,107,by decide,by decide,by decide,by decide,by decide,by decide,
        check_four _ _ _ (by decide +kernel)⟩
    · rw [show n=227 by omega]
      exact ⟨5,5,217,by decide,by decide,by decide,by decide,by decide,by decide,
        check_four _ _ _ (by decide +kernel)⟩
    · rw [show n=542 by omega]
      exact ⟨5,215,322,by decide,by decide,by decide,by decide,by decide,by decide,
        check_four _ _ _ (by decide +kernel)⟩
    · rw [show n=702 by omega]
      exact ⟨5,100,597,by decide,by decide,by decide,by decide,by decide,by decide,
        check_four _ _ _ (by decide +kernel)⟩
  obtain ⟨a,b,ha,hb,hle,hs,pa,qa,pb,qb⟩ := h
  obtain ⟨y,z,hy,hy',hyz,h,py,qy,pz,qz⟩ := sort_twins _ _ _ ha hb hs pa qa pb qb
  exact ⟨1,y,z,by simp,hy.trans hle,by decide,hy',hyz,by omega,by decide,by decide,
    py,qy,pz,qz,py,qy⟩

lemma twin_check (a : ℕ) (hp : (6*a-1).Prime) (hq : (6*a+1).Prime) :
    let ok := fun p : ℕ => if p ≤ 157 then decide p.Prime
      else decide (p.gcd (Nat.factorial 157) = 1)
    let T := fun a : ℕ => ok (6*a-1) && ok (6*a+1)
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
theorem no_split (m : ℕ) (h : m ∈ ([16,67,86,131,151,186,191,211,226,541,701] : List ℕ)) :
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=m ∧
       (6*a-1).Prime ∧ (6*a+1).Prime ∧ (6*b-1).Prime ∧ (6*b+1).Prime := by
  have hc :
    let ok := fun p : ℕ => if p ≤ 157 then decide p.Prime
      else decide (p.gcd (Nat.factorial 157) = 1)
    let T := fun a : ℕ => ok (6*a-1) && ok (6*a+1)
    ([16,67,86,131,151,186,191,211,226,541,701] : List ℕ).all (fun n =>
      (List.range (n+1)).all fun a => !(T a && T (n-a))) = true := by decide +kernel
  rintro ⟨a,b,ha,hb,hs,pa,qa,pb,qb⟩
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc m h) a (List.mem_range.mpr (by omega))
  rw [show m-a=b by omega] at ht
  rw [Bool.not_eq_true',Bool.eq_false_iff] at ht
  apply ht
  rw [Bool.and_eq_true]
  exact ⟨twin_check _ pa qa,twin_check _ pb qb⟩

/-- Exact exceptional list for x = 1, recorded as sums m = n-1. -/
theorem exact_exceptions (m : ℕ) (hl : 2 ≤ m) (hu : m < 1048576) :
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=m ∧ (6*a-1).Prime ∧ (6*a+1).Prime ∧
      (6*b-1).Prime ∧ (6*b+1).Prime) ↔ m ∉ ([16,67,86,131,151,186,191,211,226,541,701] : List ℕ) := by
  refine ⟨fun h he => no_split _ he h,fun h => ?_⟩
  obtain ⟨a,b,ha,hb,_,ht⟩ := (split_or_exception m hl hu).resolve_left h
  exact ⟨a,b,ha,hb,ht⟩

set_option maxHeartbeats 4000000 in
lemma forced (n x y z : ℕ) (hn : n ∈ ([3,68,132,152] : List ℕ))
    (h : 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*y-1).Prime ∧ (6*y+1).Prime ∧
      (6*z-1).Prime ∧ (6*z+1).Prime ∧ (6*x*y-1).Prime ∧ (6*x*y+1).Prime) :
    (n=3 → x=1) ∧ (n=68 → x=5) ∧ (n=132 → x=7 ∨ x=10) ∧
      (n=152 → x=7 ∨ x=17 ∨ x=25) := by
  have hc :
    let ok := fun p : ℕ => if p ≤ 157 then decide p.Prime
      else decide (p.gcd (Nat.factorial 157) = 1)
    let T := fun a : ℕ => ok (6*a-1) && ok (6*a+1)
    ([3,68,132,152] : List ℕ).all (fun m =>
      (List.range (m/3+1)).all fun a =>
        (List.range (m/2+1)).all fun b =>
          !(decide (0<a ∧ a≤b ∧ a+b+b ≤ m) && T a && T b && T (m-a-b) && T (a*b)) ||
          decide ((m=3 → a=1) ∧ (m=68 → a=5) ∧ (m=132 → a=7 ∨ a=10) ∧
            (m=152 → a=7 ∨ a=17 ∨ a=25))) = true := by decide +kernel
  obtain ⟨hx,hy,hz,hs,a,b,c,d,e,f,g,i⟩ := h
  have hub : n ≤ 152 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    omega
  have ht := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc n hn)
    x (List.mem_range.mpr (by omega))) y (List.mem_range.mpr (by omega))
  rw [show n-x-y=z by omega,Bool.or_eq_true] at ht
  apply of_decide_eq_true
  apply ht.resolve_left
  rw [Bool.not_eq_true',Bool.not_eq_false]
  rw [mul_assoc] at g i
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hx,hy,by omega⟩,twin_check _ a b⟩,twin_check _ c d⟩,twin_check _ e f⟩,
    twin_check _ g i⟩

/-- Any three-element set of first summands working through 152
is forced, and two first summands never suffice. -/
theorem rigidity (A : Finset ℕ) (hc : A.card ≤ 3)
    (h : ∀ n : ℕ, 3 ≤ n → n ≤ 152 → ∃ x y z : ℕ, x ∈ A ∧
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*y-1).Prime ∧ (6*y+1).Prime ∧
      (6*z-1).Prime ∧ (6*z+1).Prime ∧ (6*x*y-1).Prime ∧ (6*x*y+1).Prime) :
    A = {1,5,7} := by
  obtain ⟨u,v,w,hu,h₁⟩ := h 3 (by decide) (by decide)
  have h1 : 1 ∈ A := ((forced 3 u v w (by decide) h₁).1 rfl) ▸ hu
  obtain ⟨u,v,w,hu,h₅⟩ := h 68 (by decide) (by decide)
  have h5 : 5 ∈ A := ((forced 68 u v w (by decide) h₅).2.1 rfl) ▸ hu
  obtain ⟨u,v,w,hu,h₇⟩ := h 132 (by decide) (by decide)
  have hu' := (forced 132 u v w (by decide) h₇).2.2.1 rfl
  rcases hu' with rfl | rfl
  · exact (Finset.eq_of_subset_of_card_le (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h1,h5,hu⟩ : ({1,5,7} : Finset ℕ) ⊆ A)
      (hc.trans (by decide))).symm
  have he : A = {1,5,10} :=
    (Finset.eq_of_subset_of_card_le (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h1,h5,hu⟩ : ({1,5,10} : Finset ℕ) ⊆ A)
      (hc.trans (by decide))).symm
  obtain ⟨a,b,c,ha,h'⟩ := h 152 (by decide) (by decide)
  have := (forced 152 a b c (by decide) h').2.2.2 rfl
  simp only [he,mem_insert,mem_singleton] at ha
  omega

/-- Characterize precisely the sets of size at most three which work
on a prefix. The forward implication needs just four test inputs. -/
theorem unique_cover (A : Finset ℕ) (hc : A.card ≤ 3)
    (N : ℕ) (hl : 152 ≤ N) (hu : N ≤ 1048576) :
    (∀ n : ℕ, 3 ≤ n → n ≤ N → ∃ x y z : ℕ, x ∈ A ∧
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*y-1).Prime ∧ (6*y+1).Prime ∧
      (6*z-1).Prime ∧ (6*z+1).Prime ∧ (6*x*y-1).Prime ∧ (6*x*y+1).Prime) ↔ A = {1,5,7} := by
  constructor
  · exact fun h => rigidity A hc (fun n hn hn' => h n hn (hn'.trans hl))
  rintro rfl n hn hn'
  obtain ⟨x,y,z,hx,_,h⟩ := initial n hn (hn'.trans hu)
  exact ⟨x,y,z,hx,h⟩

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
theorem sieve_identity (B m : ℕ) (hb : 3 ≤ B) (hu : 6*m+1 < 4*(B+1)^2) :
    let R := fun q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ B < d
    let A := fun t : ℕ => R (6*t-1) ∧ R (6*t+1)
    let C := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ A t ∧ A (m-t)}
    let F := fun q : ℕ => ∃ u v : ℕ, u.Prime ∧ v.Prime ∧
      B < u ∧ u ≤ v ∧ v < 4*(B+1) ∧ u*v=q
    let bad := fun t : ℕ => F (6*t-1) ∨ F (6*t+1)
    let D := {t ∈ C | bad t}
    let E := {t ∈ C | bad (m-t)}
    let T := fun t : ℕ => (6*t-1).Prime ∧ (6*t+1).Prime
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
      exact (balanced B _ hb (by omega : 6*t+1 < 4*(B+1)^2) q').mpr hq q
    rintro ⟨⟨p,q⟩,hbad⟩
    constructor
    · by_contra hn
      exact hbad (Or.inl ((balanced B _ hb (by omega : 6*t-1 < 4*(B+1)^2) p).mp hn))
    by_contra hn
    exact hbad (Or.inr ((balanced B _ hb (by omega : 6*t+1 < 4*(B+1)^2) q).mp hn))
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
through the square root of 3N, allowing the tested primes themselves. -/
def H1 : Prop :=
  ∀ k : ℕ, 20 ≤ k → ∀ m : ℕ, 2^k ≤ m → m < 2*2^k →
    let N := 2^k
    let B := (3*N).sqrt
    let R := fun q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ B < d
    let A := fun t : ℕ => R (6*t-1) ∧ R (6*t+1)
    let C := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ A t ∧ A (m-t)}
    N.sqrt/3 ≤ C.ncard

/-- Upper bound on the one-sided count with a prime factor in the
remaining window. By symmetry, this controls the other side as well. -/
def H2 : Prop :=
  ∀ k : ℕ, 20 ≤ k → ∀ m : ℕ, 2^k ≤ m → m < 2*2^k →
    let N := 2^k
    let B := (3*N).sqrt
    let R := fun q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ B < d
    let A := fun t : ℕ => R (6*t-1) ∧ R (6*t+1)
    let C := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ A t ∧ A (m-t)}
    let F := fun q : ℕ => ∃ u v : ℕ, u.Prime ∧ v.Prime ∧
      B < u ∧ u ≤ v ∧ v < 4*(B+1) ∧ u*v=q
    let bad := fun t : ℕ => F (6*t-1) ∨ F (6*t+1)
    let D := {t ∈ C | bad t}
    4*D.ncard ≤ C.ncard

/-- Quantitative consequence for ordered splits with x fixed to 1. -/
theorem multiplicity (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 20 ≤ k)
    (m : ℕ) (hl : 2^k ≤ m) (hu : m < 2*2^k) :
    let T := fun t : ℕ => (6*t-1).Prime ∧ (6*t+1).Prime
    let W := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ T t ∧ T (m-t)}
    (2^k : ℕ).sqrt/6 ≤ W.ncard := by
  intro T W
  let N := 2^k
  let B := (3*N).sqrt
  let R := fun q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ B < d
  let A := fun t : ℕ => R (6*t-1) ∧ R (6*t+1)
  let C := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ A t ∧ A (m-t)}
  let F := fun q : ℕ => ∃ u v : ℕ, u.Prime ∧ v.Prime ∧
    B < u ∧ u ≤ v ∧ v < 4*(B+1) ∧ u*v=q
  let bad := fun t : ℕ => F (6*t-1) ∨ F (6*t+1)
  let D := {t ∈ C | bad t}
  let E := {t ∈ C | bad (m-t)}
  have hlo : 2^20 ≤ N := Nat.pow_le_pow_right (by decide) hk
  have hb : 3 ≤ B := Nat.le_sqrt.mpr (by omega)
  have hlim : 6*m+1 < 4*(B+1)^2 := by
    have hs : 3*N < (B+1)*(B+1) := Nat.lt_succ_sqrt _
    rw [sq]
    change m < 2*N at hu
    omega
  have hc : N.sqrt/3 ≤ C.ncard := h₁ k hk m hl hu
  have hd : 4*D.ncard ≤ C.ncard := h₂ k hk m hl hu
  have he : C.ncard + (D ∩ E).ncard = W.ncard + 2*D.ncard :=
    sieve_identity B m hb hlim
  change N.sqrt/6 ≤ W.ncard
  omega

theorem main : H1 → H2 → OMA.R_oeis_a230037_R1.H2 := by
  intro h₁ h₂ n hn _
  by_cases h : n ≤ 1048576
  · obtain ⟨x,y,z,_,_,h⟩ := initial n (by omega) h
    exact ⟨x,y,z,h⟩
  let m := n-1
  let k := Nat.log 2 m
  have hm : 2^20 ≤ m := by unfold m; omega
  have hk : 20 ≤ k := Nat.le_log_of_pow_le (by decide) hm
  have hl : 2^k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hu : m < 2*2^k := by
    rw [mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let T := fun t : ℕ => (6*t-1).Prime ∧ (6*t+1).Prime
  let W := {t : ℕ | 1 ≤ t ∧ t+1 ≤ m ∧ T t ∧ T (m-t)}
  have hc : (2^k : ℕ).sqrt/6 ≤ W.ncard := multiplicity h₁ h₂ k hk m hl hu
  have hp : 6 ≤ (2^k : ℕ).sqrt := Nat.le_sqrt.mpr
    ((show 6*6 ≤ 2^20 by decide).trans (Nat.pow_le_pow_right (by decide) hk))
  obtain ⟨a,ha,hb,⟨pa,qa⟩,pb,qb⟩ := Set.nonempty_of_ncard_ne_zero
    (show W.ncard ≠ 0 by omega)
  obtain ⟨y,z,_,hy,hyz,hs,py,qy,pz,qz⟩ :=
    sort_twins m a (m-a) ha (by omega) (by omega) pa qa pb qb
  exact ⟨1,y,z,by decide,hy,hyz,by unfold m at hs; omega,by decide,by decide,
    py,qy,pz,qz,py,qy⟩

end OMA.R_oeis_a230037_R1_H2_R2
