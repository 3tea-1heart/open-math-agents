import OMAReductions.R_oeis_a187757_R1

-- Reduction oeis-a187757.R1.H2.R2 of step oeis-a187757.R1.H2
-- Source: https://oeis.org/A187757 (Zhi-Wei Sun)
-- Credit: @niclorusso for the statement, @prathameshnium for #36586.
-- Credit: @kumagi for progression masks and primality checks in #388106.
-- Credit: @pRizz for the earlier sumset computations in note #1608970.

namespace OMA.R_oeis_a187757_R1_H2_R2
open Finset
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
      else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
    check p = true → p.Prime := by
  intro check ht
  unfold check at ht
  split at ht
  · exact of_decide_eq_true ht
  split at ht
  · exact larger_prime p 60 (by omega) (by decide) ht
  exact larger_prime p 2510 (by omega) (by decide) ht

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
    (start : ℕ → ℕ) (w : ℕ) (hw : w=1 ∨ w=5) :
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
    let C := D.foldr (fun p v => mask p ||| v) 0
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
    ((List.range 2511).all (fun i =>
      decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0 ∨ i ∣ D.prod^6)) = true ∧
    D.all (fun p => check p && decide (start p < p ∧ p ∣ 6*start p+w)) = true) →
    C.testBit i = false → (6*i+w).Prime := by
  intro mask C check hD hC
  by_contra hn
  let d := (6*i+w).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd' : d ∣ 6*i+w := Nat.minFac_dvd _
  have hs : d^2 ≤ 6*i+w := Nat.minFac_sq_le_self (by omega) hn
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
  obtain ⟨hsmall,hstart⟩ := ha.2
  have he : 6*i+w ≡ 6*start p+w [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr (hpd'.trans hd')).trans
      (Nat.modEq_zero_iff_dvd.mpr hstart).symm
  have he' : 6*i ≡ 6*start p [MOD p] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl w) he
  have hcop : p.Coprime (2*3) := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd),
     (Nat.prime_three.coprime_iff_not_dvd.mpr
       (fun h => hthree (Nat.mod_eq_zero_of_dvd h))).symm⟩
  have hm : i ≡ start p [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one he'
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

/-- A new shift promotes a bit by one level exactly when it is set.
The filter counts hits with multiplicity until we prove the list has no repeats. -/
lemma thresholds (Z m : ℕ) (L : List ℕ) :
    let T := L.foldr (fun x (v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let t := Z <<< x
      (t ||| v.1, (t &&& v.1) ||| v.2.1, (t &&& v.2.1) ||| v.2.2.1,
       (t &&& v.2.2.1) ||| v.2.2.2.1, (t &&& v.2.2.2.1) ||| v.2.2.2.2.1,
       (t &&& v.2.2.2.2.1) ||| v.2.2.2.2.2)) (0,0,0,0,0,0)
    let k := (L.filter fun x => (Z <<< x).testBit m).length
    (T.1.testBit m = true ↔ 1 ≤ k) ∧
    (T.2.1.testBit m = true ↔ 2 ≤ k) ∧
    (T.2.2.1.testBit m = true ↔ 3 ≤ k) ∧
    (T.2.2.2.1.testBit m = true ↔ 4 ≤ k) ∧
    (T.2.2.2.2.1.testBit m = true ↔ 5 ≤ k) ∧
    (T.2.2.2.2.2.testBit m = true ↔ 6 ≤ k) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    dsimp only at ih
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ih
    simp only [List.foldr_cons,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,
      Bool.and_eq_true,List.filter_cons]
    cases hx : (Z <<< x).testBit m with
    | false =>
      simp only [Bool.false_eq_true,if_false,false_or,false_and]
      exact ⟨h1,h2,h3,h4,h5,h6⟩
    | true =>
      simp only [if_true,List.length_cons,eq_self,true_or,true_and,true_iff,h1,h2,h3,h4,h5,h6]
      omega

lemma bit_of_list (L : List ℕ) (i : ℕ) :
    (L.foldr (fun b v => ((1:ℕ) <<< b) ||| v) 0).testBit i = true ↔ i ∈ L := by
  refine ⟨from_list L i, fun hi => ?_⟩
  apply or_bit (fun b => (1:ℕ) <<< b) hi
  rw [Nat.testBit_shiftLeft, Nat.sub_self]
  simp

/- The six masks record sums reached at least once, twice, ..., six times.
B adds back the small prime values removed by their own progressions. -/
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 26000 in
theorem certificate :
    ∃ L B D : List ℕ,
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
    let one := fun p : ℕ => ((p%6)*p-1)/6
    let five := fun p : ℕ => ((6-p%6)*p-5)/6
    let C := fun (start : ℕ → ℕ) =>
      let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
        (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
      D.foldr (fun p v => mask p ||| v) 0
    let J := ((2^1048575-1) <<< 1 : ℕ)
    let Z := B.foldr (fun b v => ((1:ℕ) <<< b) ||| v) 0 |||
      (J ^^^ ((C one ||| C five) &&& J))
    let T := L.foldr (fun x (v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let t := Z <<< x
      (t ||| v.1, (t &&& v.1) ||| v.2.1, (t &&& v.2.1) ||| v.2.2.1,
       (t &&& v.2.2.1) ||| v.2.2.2.1, (t &&& v.2.2.2.1) ||| v.2.2.2.2.1,
       (t &&& v.2.2.2.2.1) ||| v.2.2.2.2.2)) (0,0,0,0,0,0)
    let I := ((2^1047574-1) <<< 1002 : ℕ)
    let valid := fun (start : ℕ → ℕ) (w : ℕ) =>
      (List.range 2511).all (fun i =>
        decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0 ∨ i ∣ D.prod^6)) = true ∧
      D.all (fun p => check p && decide (start p < p ∧ p ∣ 6*start p+w)) = true
    L.IsChain (· > ·) ∧
    L.all (fun a => decide (0<a ∧ a ≤ 19735) && check (6*a-1) && check (6*a+1)) = true ∧
    B.all (fun a => decide (0<a) && check (6*a+1) && check (6*a+5)) = true ∧
    valid one 1 ∧ valid five 5 ∧ I &&& T.2.2.2.2.1 = I ∧
    I &&& (T.2.2.2.2.2 ||| (2^1172 ||| 2^1417)) = I := by
  refine ⟨([
    [19735,19365,19170,19100,18630,18455,18245,18160,17850,17770,17475,16195,15825,15740,15635,15580,15465,15410,15370,15190,14970,14845,14745,14710],
    [14660,14620,14605,14590,14585,14530,14525,14520,14395,14305,14270,14200,14145,14135,14065,14030,14010,13900,13890,13870,13815,13760,13755,13745],
    [13690,13655,13650,13485,13445,13415,13260,13130,13095,13085,12925,12915,12805,12775,12710,12680,12665,12590,12565,12535,12460,12455,12435,12360],
    [12350,12280,12145,12045,12015,11980,11925,11890,11830,11825,11820,11770,11730,11700,11690,11655,11525,11505,11480,11470,11415,11380,11235,11190],
    [11125,11095,11060,10955,10950,10930,10920,10850,10820,10640,10615,10600,10570,10565,10505,10495,10365,10355,10330,10260,10245,10230,10150,10110],
    [10015,9945,9870,9835,9740,9705,9695,9685,9650,9555,9545,9485,9350,9340,9270,9240,9175,9105,9090,9070,8935,8925,8880,8810],
    [8785,8715,8645,8620,8580,8570,8540,8510,8495,8432,8425,8410,8355,8320,8290,8255,8235,8200,8195,8165,8145,8130,8090,8080],
    [8020,7950,7898,7858,7805,7803,7795,7780,7765,7740,7725,7712,7682,7675,7553,7530,7523,7520,7450,7437,7422,7397,7380,7367],
    [7355,7338,7315,7297,7275,7220,7175,7150,7140,7117,7095,7068,7047,7030,7012,6997,6975,6960,6935,6920,6902,6898,6872,6863],
    [6857,6783,6755,6738,6692,6688,6673,6640,6638,6585,6562,6557,6540,6538,6527,6507,6487,6458,6445,6435,6428,6410,6408,6388],
    [6373,6332,6302,6297,6282,6265,6262,6258,6227,6223,6218,6200,6170,6155,6150,6132,6130,6088,6078,6057,6018,6002,5983,5973],
    [5967,5955,5932,5922,5918,5908,5880,5847,5842,5827,5808,5807,5793,5775,5765,5752,5750,5745,5728,5717,5710,5702,5693,5688],
    [5672,5638,5635,5628,5625,5603,5600,5598,5558,5555,5548,5530,5525,5512,5495,5490,5485,5472,5467,5453,5435,5427,5422,5407],
    [5402,5395,5387,5383,5365,5357,5353,5343,5338,5308,5295,5288,5287,5257,5252,5232,5220,5208,5197,5192,5187,5180,5145,5142],
    [5140,5093,5082,5078,5065,5045,5023,5015,5002,4980,4960,4945,4928,4900,4898,4868,4855,4837,4792,4777,4770,4762,4758,4735],
    [4725,4718,4713,4697,4685,4683,4657,4653,4632,4625,4623,4615,4597,4590,4588,4580,4568,4547,4540,4518,4510,4492,4482,4480],
    [4477,4455,4452,4450,4447,4377,4375,4352,4333,4322,4308,4300,4267,4263,4245,4235,4218,4217,4195,4172,4163,4153,4070,4062],
    [4030,4018,3985,3972,3957,3948,3945,3938,3927,3923,3895,3882,3867,3843,3840,3838,3827,3810,3790,3783,3773,3770,3762,3757],
    [3747,3728,3713,3712,3693,3685,3682,3673,3640,3623,3608,3602,3600,3598,3593,3587,3582,3563,3553,3532,3510,3503,3502,3497],
    [3483,3468,3462,3458,3453,3440,3425,3418,3413,3407,3393,3372,3358,3337,3332,3327,3315,3307,3292,3283,3257,3245,3238,3237],
    [3230,3202,3197,3190,3180,3153,3152,3090,3087,3052,3048,3042,3022,3020,3010,3008,3007,2998,2993,2987,2985,2973,2965,2958],
    [2947,2943,2933,2930,2915,2903,2898,2882,2868,2865,2838,2830,2817,2805,2782,2775,2772,2742,2727,2705,2698,2690,2678,2677],
    [2662,2648,2623,2622,2608,2607,2597,2560,2555,2548,2545,2523,2478,2438,2432,2427,2425,2408,2398,2387,2375,2347,2335,2333],
    [2322,2317,2313,2305,2293,2287,2285,2282,2280,2233,2223,2203,2168,2167,2153,2137,2102,2090,2063,2042,2040,2027,2018,2012],
    [2007,1995,1990,1972,1963,1953,1950,1925,1915,1892,1862,1860,1853,1845,1843,1823,1815,1810,1785,1755,1750,1743,1738,1722],
    [1717,1712,1690,1682,1678,1673,1668,1655,1643,1628,1620,1613,1605,1577,1573,1572,1570,1557,1547,1540,1507,1502,1500,1495],
    [1477,1473,1470,1438,1433,1423,1405,1398,1382,1372,1370,1348,1335,1325,1313,1293,1265,1260,1258,1248,1243,1225,1222,1218],
    [1202,1188,1160,1158,1145,1138,1132,1130,1127,1117,1115,1110,1095,1092,1075,1060,1050,1045,1033,1022,1015,980,978,975],
    [957,943,942,940,920,917,913,907,903,880,872,850,837,835,828,822,800,798,787,775,773,758,753,747],
    [737,723,712,710,707,705,703,693,688,682,675,670,667,655,653,642,637,628,612,597,593,590,588,578],
    [577,565,562,560,555,550,543,542,528,520,500,495,467,465,455,452,448,443,432,425,397,390,385,378],
    [373,357,355,352,348,347,338,333,325,322,313,312,298,287,283,278,270,268,248,247,242,238,220,217],
    [215,213,205,192,182,177,175,172,170,147,143,138,137,135,110,107,103,100,95,87,77,72,70,58],
    [52,47,45,40,38,33,32,30,25,23,18,17,12,10,7,5,3,2,1]] : List (List ℕ)).flatten,
    ([
    [1,2,3,6,7,11,13,16,17,18,21,27,32,37,38,46,51,52,58,63,66,73,76,77],
    [81,83,102,107,112,123,126,128,137,142,143,146,147,151,156,161,168,181,182,202,213,216,217,237],
    [238,241,247,248,258,261,263,266,268,277,282,297,311,312,332,333,347,356,367,373,378,382,391,396],
    [398,406,412]] : List (List ℕ)).flatten,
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

/-- Each of these representations has a twin center parameter at most 19735. -/
theorem large (n : ℕ) (hl : 1002 ≤ n) (hu : n < 1048576) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  (if n=1172 ∨ n=1417 then 5 else 6) ≤ #((R n).filter fun x => x ≤ 19735) := by
  intro R
  obtain ⟨L,B,D,h⟩ := certificate
  let one := fun p : ℕ => ((p%6)*p-1)/6
  let five := fun p : ℕ => ((6-p%6)*p-5)/6
  let C := fun (start : ℕ → ℕ) =>
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
    D.foldr (fun p v => mask p ||| v) 0
  let J := ((2^1048575-1) <<< 1 : ℕ)
  let Z := B.foldr (fun b v => ((1:ℕ) <<< b) ||| v) 0 |||
    (J ^^^ ((C one ||| C five) &&& J))
  let T := L.foldr (fun x (v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let t := Z <<< x
    (t ||| v.1, (t &&& v.1) ||| v.2.1, (t &&& v.2.1) ||| v.2.2.1,
     (t &&& v.2.2.1) ||| v.2.2.2.1, (t &&& v.2.2.2.1) ||| v.2.2.2.2.1,
     (t &&& v.2.2.2.2.1) ||| v.2.2.2.2.2)) (0,0,0,0,0,0)
  let I := ((2^1047574-1) <<< 1002 : ℕ)
  obtain ⟨hL,ha,hb,h1,h5,hf,hs⟩ := h
  have good (b : ℕ) (hbu : b < 1048576) (hv : Z.testBit b = true) :
      0 < b ∧ (6*b+1).Prime ∧ (6*b+5).Prime := by
    unfold Z at hv
    rw [Nat.testBit_or,Bool.or_eq_true] at hv
    rcases hv with hv|hv
    · have ht := List.all_eq_true.mp hb _ (from_list B b hv)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
      exact ⟨ht.1.1,check_prime _ ht.1.2,check_prime _ ht.2⟩
    rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or] at hv
    have ht := (by decide : ∀ u v w : Bool, (u ^^ ((v || w) && u)) = true →
        u = true ∧ v = false ∧ w = false) _ _ _ hv
    have hj := ht.1
    unfold J at hj
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hj
    have hpos : 0 < b := hj.1
    exact ⟨hpos,surviving_prime D b hbu hpos one 1 (by decide) h1 ht.2.1,
      surviving_prime D b hbu hpos five 5 (by decide) h5 ht.2.2⟩
  have hi : I.testBit n = true := by
    unfold I
    rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq]
    omega
  let F := fun x : ℕ => (Z <<< x).testBit n
  have hcount : (if n=1172 ∨ n=1417 then 5 else 6) ≤ (L.filter F).length := by
    obtain ⟨_,_,_,_,ht5,ht6⟩ := thresholds Z n L
    split
    · apply ht5.mp
      change I &&& T.2.2.2.2.1 = I at hf
      have he := congrArg (fun t : ℕ => t.testBit n) hf
      change (I &&& T.2.2.2.2.1).testBit n = I.testBit n at he
      rwa [Nat.testBit_and,hi,Bool.true_and] at he
    · rename_i hn
      apply ht6.mp
      change I &&& (T.2.2.2.2.2 ||| (2^1172 ||| 2^1417)) = I at hs
      have he := congrArg (fun t : ℕ => t.testBit n) hs
      change (I &&& (T.2.2.2.2.2 ||| (2^1172 ||| 2^1417))).testBit n = I.testBit n at he
      simp only [Nat.testBit_and,hi,Bool.true_and,Nat.testBit_or,Bool.or_eq_true,
        Nat.testBit_two_pow,decide_eq_true_eq] at he
      exact he.resolve_right (by omega)
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter F
    (List.isChain_iff_pairwise.mp hL).nodup)] at hcount
  apply hcount.trans
  apply card_le_card
  intro x hx
  obtain ⟨hm,hf⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
  have ht := List.all_eq_true.mp ha x hm
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  unfold F at hf
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at hf
  obtain ⟨hp,hq⟩ := good (n-x) (by omega) hf.2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),ht.1.1.1,
    check_prime _ ht.1.2,check_prime _ ht.2,hq⟩,ht.1.1.2⟩

/- On the short initial interval the reverse implication matters too.
Compute the exact counts truncated at six, using 93² > 6*1417+5. -/
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
theorem small (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 1417) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  let E := fun n : ℕ => if 1417 < n then 6 else
    if ([2,92] : List ℕ).contains n then 1 else
    if ([3,5,6,7,10,11,15,17,22,27,66,87,197,225,367] : List ℕ).contains n then 2 else
    if ([4,9,12,16,32,37,52,67,72,97,100,126,134,136,157,167,192,262,267,297,332,447,540] : List ℕ).contains n then 3 else
    if ([8,13,14,21,25,26,29,30,31,38,42,45,57,62,80,82,94,102,107,112,120,122,131,132,162,202,211,217,232,292,302,402,512] : List ℕ).contains n then 4 else
    if ([20,24,33,35,36,40,43,46,47,60,71,73,74,77,81,95,99,101,105,115,117,118,127,129,137,142,143,182,190,196,206,227,236,237,257,337,346,347,362,382,397,427,542,577,612,962,1172,1417] : List ℕ).contains n then 5 else 6
  min 6 #(R n) = E n := by
  intro R E
  let ok := fun p : ℕ => if p ≤ 93 then decide p.Prime
    else decide (p ≤ 93^2 ∧ p.gcd (Nat.factorial 93) = 1)
  let F := fun x : ℕ => decide (0 < x) && ok (6*x-1) && ok (6*x+1)
  let G := fun y : ℕ => decide (0 < y) && ok (6*y+1) && ok (6*y+5)
  let L := (List.range 1418).filter F
  let B := (List.range 1418).filter G
  let Z := B.foldr (fun b v => ((1:ℕ) <<< b) ||| v) 0
  let T := L.foldr (fun x (v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let t := Z <<< x
    (t ||| v.1, (t &&& v.1) ||| v.2.1, (t &&& v.2.1) ||| v.2.2.1,
     (t &&& v.2.2.1) ||| v.2.2.2.1, (t &&& v.2.2.2.1) ||| v.2.2.2.2.1,
     (t &&& v.2.2.2.2.1) ||| v.2.2.2.2.2)) (0,0,0,0,0,0)
  let V := fun n : ℕ =>
    if T.2.2.2.2.2.testBit n then 6 else
    if T.2.2.2.2.1.testBit n then 5 else
    if T.2.2.2.1.testBit n then 4 else
    if T.2.2.1.testBit n then 3 else
    if T.2.1.testBit n then 2 else
    if T.1.testBit n then 1 else 0
  have h : (List.range 1418).all (fun m => decide (2 ≤ m → V m = E m)) = true := by
    unfold V T Z B L F G ok E
    decide +kernel
  have he := of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))
  have iff_prime (p : ℕ) (hp : p ≤ 93^2) : ok p = true ↔ p.Prime := by
    unfold ok
    split
    · simp
    exact ⟨larger_prime p 93 (by omega) (by decide),fun h =>
      decide_eq_true ⟨hp,(h.coprime_factorial_of_lt (by omega)).gcd_eq_one⟩⟩
  let P := fun x : ℕ => (Z <<< x).testBit n
  have eq : R n = (L.filter P).toFinset := by
    ext x
    simp only [R,mem_filter,mem_range,List.mem_toFinset,List.mem_filter,L,F,P,
      List.mem_range,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftLeft,
      Z,bit_of_list,B,G]
    by_cases hx : x < 1418
    · rw [iff_prime _ (by omega),iff_prime _ (by omega),iff_prime _ (by omega),
        iff_prime _ (by omega)]
      have hlt : n-x < 1418 := by omega
      have hiff : x < n ↔ x ≤ n ∧ 0 < n-x := by omega
      tauto
    · have : ¬x < n := by omega
      simp [hx,this]
  rw [eq,List.toFinset_card_of_nodup (List.Nodup.filter P
    (List.Nodup.filter F List.nodup_range)),← he hl]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := thresholds Z n L
  change min 6 (L.filter P).length = V n
  unfold V T P
  simp only [h1,h2,h3,h4,h5,h6]
  split_ifs <;> omega

/-- Classification of every count below six for 2 ≤ n < 2^20. -/
theorem initial (n : ℕ) (hl : 2 ≤ n) (hu : n < 1048576) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  let E := fun n : ℕ => if 1417 < n then 6 else
    if ([2,92] : List ℕ).contains n then 1 else
    if ([3,5,6,7,10,11,15,17,22,27,66,87,197,225,367] : List ℕ).contains n then 2 else
    if ([4,9,12,16,32,37,52,67,72,97,100,126,134,136,157,167,192,262,267,297,332,447,540] : List ℕ).contains n then 3 else
    if ([8,13,14,21,25,26,29,30,31,38,42,45,57,62,80,82,94,102,107,112,120,122,131,132,162,202,211,217,232,292,302,402,512] : List ℕ).contains n then 4 else
    if ([20,24,33,35,36,40,43,46,47,60,71,73,74,77,81,95,99,101,105,115,117,118,127,129,137,142,143,182,190,196,206,227,236,237,257,337,346,347,362,382,397,427,542,577,612,962,1172,1417] : List ℕ).contains n then 5 else 6
  min 6 #(R n) = E n := by
  intro R E
  by_cases hn : n ≤ 1417
  · exact small n hl hn
  have h := large n (by omega) hu
  change (if n=1172 ∨ n=1417 then 5 else 6) ≤ #((R n).filter fun x => x ≤ 19735) at h
  rw [if_neg (by omega)] at h
  rw [min_eq_left (h.trans (card_filter_le _ _))]
  unfold E
  rw [if_pos (by omega)]

/- For 609162 only five smaller shifts are possible. Here we need
only necessity of the primality test, so a filter suffices. -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 40000 in
lemma obstruction :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime;
  ((R 609162).filter fun x => x < 19735).card ≤ 5 := by
  intro R
  let E : List ℕ := [670,10245,14530,15825,19100]
  let ok := fun p : ℕ =>
    if p ≤ 60 then decide p.Prime
    else if p ≤ 355 then decide (p.gcd (Nat.factorial 60) = 1)
    else if p ≤ 2510 then decide (p.gcd (Nat.factorial 355) = 1)
    else decide (p.gcd (Nat.factorial 2510) = 1)
  have hc : (List.range 19735).all (fun x =>
      !(ok (6*x-1) && ok (6*x+1) && ok (6*(609162-x)+1) && ok (6*(609162-x)+5))
      || E.contains x) = true := by
    unfold ok E
    decide +kernel
  have nec (p : ℕ) (hp : p.Prime) : ok p = true := by
    unfold ok
    split
    · exact decide_eq_true hp
    split
    · exact decide_eq_true (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one
    split <;> exact decide_eq_true (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one
  apply le_trans _ (List.toFinset_card_le E)
  apply card_le_card
  intro x hx
  obtain ⟨hm,hlt⟩ := mem_filter.mp hx
  obtain ⟨_,_,a,b,c,d⟩ := mem_filter.mp hm
  have ht := List.all_eq_true.mp hc x (List.mem_range.mpr hlt)
  simpa [nec _ a,nec _ b,nec _ c,nec _ d] using ht

/-- The uniform cutoff for the sixth smallest twin parameter is optimal. -/
theorem least_cutoff (b : ℕ) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  (∀ n : ℕ, 1418 ≤ n → n < 1048576 →
    6 ≤ #((R n).filter fun x => x ≤ b)) ↔ 19735 ≤ b := by
  intro R
  constructor
  · intro h
    by_contra! hb
    have hl := h 609162 (by decide) (by decide)
    have hs : ((R 609162).filter fun x => x ≤ b) ⊆ ((R 609162).filter fun x => x < 19735) := by
      intro x hx
      obtain ⟨hm,hle⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hm,hle.trans_lt hb⟩
    exact (by decide : ¬ 6 ≤ 5) (hl.trans ((card_le_card hs).trans obstruction))
  intro hb n hl hu
  have h := large n (by omega) hu
  change (if n=1172 ∨ n=1417 then 5 else 6) ≤ #((R n).filter fun x => x ≤ 19735) at h
  rw [if_neg (by omega)] at h
  apply h.trans
  apply card_le_card
  intro x hx
  obtain ⟨hm,hle⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hm,hle.trans hb⟩

lemma balanced (B q : ℕ) (hb : 3 ≤ B) (hu : 23*q < 24*(B+1)^2) :
    let R := fun q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ B < d
    let F := fun q : ℕ => ∃ u v : ℕ, u.Prime ∧ v.Prime ∧
      B < u ∧ u ≤ v ∧ 23*v < 24*(B+1) ∧ u*v=q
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
    have hle : 23*v < 24*(B+1) := by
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

/-- Lower bound for a sifted correlation in the first half of the interval. -/
def H1 : Prop := ∀ n : ℕ, 1048576 ≤ n →
  let B := (23*n/4).sqrt
  let K := 6 * (n / (Nat.log2 n)^4)
  let S := fun b q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ b < d
  let C := (range n).filter fun x =>
    0 < x ∧ 2*x ≤ n ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧
    S B (6*(n-x)+1) ∧ S B (6*(n-x)+5)
  3*K + 6 ≤ #C

/-- Upper bounds for the two balanced semiprime correlations.
The other member of the cousin pair is sifted only through √B. -/
def H2 : Prop := ∀ n : ℕ, 1048576 ≤ n →
  let B := (23*n/4).sqrt
  let K := 6 * (n / (Nat.log2 n)^4)
  let S := fun b q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ b < d
  let D := fun w : ℕ => (range n).filter fun x =>
    0 < x ∧ 24*x < n+20 ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧
    S B.sqrt (6*(n-x)+(6-w)) ∧
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ B < u ∧ u ≤ v ∧ 23*v < 24*(B+1) ∧ u*v=6*(n-x)+w
  ∀ w : ℕ, w=1 ∨ w=5 → #(D w) ≤ K

/-- All contamination of the sieve occurs at the short left edge.
Both prime factors of the offending value lie in a ratio 24/23 window. -/
theorem losses (n : ℕ) (hn : 1048576 ≤ n) :
  let B := (23*n/4).sqrt
  let S := fun b q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ b < d
  let C := (range n).filter fun x =>
    0 < x ∧ 2*x ≤ n ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧
    S B (6*(n-x)+1) ∧ S B (6*(n-x)+5)
  let D := fun w : ℕ => (range n).filter fun x =>
    0 < x ∧ 24*x < n+20 ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧
    S B.sqrt (6*(n-x)+(6-w)) ∧
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ B < u ∧ u ≤ v ∧ 23*v < 24*(B+1) ∧ u*v=6*(n-x)+w
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  C ⊆ R n ∪ (D 1 ∪ D 5) := by
  intro B S C D R
  have hb : 3 ≤ B := Nat.le_sqrt.mpr (by omega)
  have hh : 23*n < 4*((B+1)*(B+1)) := by
    have h : 23*n/4 < (B+1)*(B+1) := Nat.lt_succ_sqrt _
    omega
  intro x hx
  obtain ⟨hx',hpos,hhalf,h1,h2,h3,h4⟩ := mem_filter.mp hx
  have hxn := mem_range.mp hx'
  have bad (w : ℕ) (hw : w=1 ∨ w=5) (ht : S B (6*(n-x)+w))
      (ho : S B (6*(n-x)+(6-w))) (hp : ¬(6*(n-x)+w).Prime) : x ∈ D w := by
    have hu : 23*(6*(n-x)+w) < 24*(B+1)^2 := by
      rw [sq]
      omega
    have hf := (balanced B (6*(n-x)+w) hb hu ht).mp hp
    obtain ⟨u,v,hu,hv,hbu,huv,hv',he⟩ := hf
    have hm : (B+1)*(B+1) ≤ u*v := Nat.mul_le_mul hbu (hbu.trans_le huv)
    refine mem_filter.mpr ⟨hx',hpos,by omega,h1,h2,?_,u,v,hu,hv,hbu,huv,hv',he⟩
    exact ⟨ho.1,fun d hd hdv => (ho.2 d hd hdv).imp_right
      (lt_of_le_of_lt (Nat.sqrt_le_self _))⟩
  rw [mem_union,mem_union]
  by_cases hp : (6*(n-x)+1).Prime
  · by_cases hq : (6*(n-x)+5).Prime
    · exact Or.inl (mem_filter.mpr ⟨hx',hpos,h1,h2,hp,hq⟩)
    exact Or.inr (Or.inr (bad 5 (by decide) h4 h3 hq))
  exact Or.inr (Or.inl (bad 1 (by decide) h3 h4 hp))

theorem multiplicity (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 1048576 ≤ n) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  6 * (n / (Nat.log2 n)^4) + 6 ≤ #(R n) := by
  intro R
  let B := (23*n/4).sqrt
  let K := 6 * (n / (Nat.log2 n)^4)
  let S := fun b q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ b < d
  let C := (range n).filter fun x =>
    0 < x ∧ 2*x ≤ n ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧
    S B (6*(n-x)+1) ∧ S B (6*(n-x)+5)
  let D := fun w : ℕ => (range n).filter fun x =>
    0 < x ∧ 24*x < n+20 ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧
    S B.sqrt (6*(n-x)+(6-w)) ∧
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ B < u ∧ u ≤ v ∧ 23*v < 24*(B+1) ∧ u*v=6*(n-x)+w
  have hlow : 3*K + 6 ≤ #C := h₁ n hn
  have hu : #(D 1) ≤ K := h₂ n hn 1 (by decide)
  have hv : #(D 5) ≤ K := h₂ n hn 5 (by decide)
  have hs : #C ≤ #(R n) + (#(D 1) + #(D 5)) :=
    (card_le_card (losses n hn)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  change K + 6 ≤ #(R n)
  omega

/-- Under the two estimates the list of low counts is complete globally. -/
theorem classification (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 2 ≤ n) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  let E := fun n : ℕ => if 1417 < n then 6 else
    if ([2,92] : List ℕ).contains n then 1 else
    if ([3,5,6,7,10,11,15,17,22,27,66,87,197,225,367] : List ℕ).contains n then 2 else
    if ([4,9,12,16,32,37,52,67,72,97,100,126,134,136,157,167,192,262,267,297,332,447,540] : List ℕ).contains n then 3 else
    if ([8,13,14,21,25,26,29,30,31,38,42,45,57,62,80,82,94,102,107,112,120,122,131,132,162,202,211,217,232,292,302,402,512] : List ℕ).contains n then 4 else
    if ([20,24,33,35,36,40,43,46,47,60,71,73,74,77,81,95,99,101,105,115,117,118,127,129,137,142,143,182,190,196,206,227,236,237,257,337,346,347,362,382,397,427,542,577,612,962,1172,1417] : List ℕ).contains n then 5 else 6
  min 6 #(R n) = E n := by
  intro R E
  by_cases hu : n < 1048576
  · exact initial n hn hu
  have h : 6 * (n / (Nat.log2 n)^4) + 6 ≤ #(R n) := multiplicity h₁ h₂ n (by omega)
  rw [min_eq_left (by omega : 6 ≤ #(R n))]
  unfold E
  rw [if_pos (by omega)]

theorem main : H1 → H2 → OMA.R_oeis_a187757_R1.H2 := by
  intro h₁ h₂ n _ hn
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  have h : 0 < #(R n) := by
    by_cases hu : n < 1048576
    · have hl := large n (by omega) hu
      have hs : #((R n).filter fun x => x ≤ 19735) ≤ #(R n) := card_filter_le _ _
      change (if n=1172 ∨ n=1417 then 5 else 6) ≤ #((R n).filter fun x => x ≤ 19735) at hl
      split at hl <;> omega
    have h : 6 * (n / (Nat.log2 n)^4) + 6 ≤ #(R n) := multiplicity h₁ h₂ n (by omega)
    omega
  obtain ⟨x,hx⟩ := card_pos.mp h
  obtain ⟨hm,hp,ht⟩ := mem_filter.mp hx
  have := mem_range.mp hm
  exact ⟨x,n-x,hp,by omega,by omega,ht⟩

end OMA.R_oeis_a187757_R1_H2_R2
