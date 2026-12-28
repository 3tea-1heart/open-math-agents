import OMAReductions.R_oeis_a187758_R1

-- Reduction oeis-a187758.R1.H2.R2 of step oeis-a187758.R1.H2
-- Source: https://oeis.org/A187758 (Zhi-Wei Sun)
-- Credit: @niclorusso for the statement, @prathameshnium for #36584.
-- Credit: @kumagi for progression masks and primality checks in #388106.
-- Credit: @kumagi for threshold masks for the companion A187757 in #390733.

namespace OMA.R_oeis_a187758_R1_H2_R2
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
theorem certificate (r : Bool) :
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
    let I := ((2^(1048576-(if r then 17393 else 1388))-1) <<< (if r then 17393 else 1388 : ℕ) : ℕ)
    let valid := fun (start : ℕ → ℕ) (w : ℕ) =>
      (List.range 2511).all (fun i =>
        decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0 ∨ i ∣ D.prod^6)) = true ∧
      D.all (fun p => check p && decide (start p < p ∧ p ∣ 6*start p+w)) = true
    L.IsChain (· > ·) ∧
    L.all (fun a => decide (0<a ∧ a ≤ (if r then 110615 else 27385) ∧
      (r = true → a%7=1 ∨ a%7=6)) && check (2*a-3) && check (2*a+3)) = true ∧
    B.all (fun a => decide (0<a) && check (6*a+1) && check (6*a+5)) = true ∧
    valid one 1 ∧ valid five 5 ∧ I &&& T.2.2.2.2.2 = I := by
  cases r
  · refine ⟨([
      [27385,23920,22915,22310,21895,21700,21230,21200,20975,20945,20755,20510,20245,20215,20140,19940,19865,19685,19550,19090,19025,18980,18925,18830],
      [18785,18680,18655,18560,18500,18395,18320,18235,18155,18035,18005,17900,17875,17800,17770,17765,17660,17440,17345,17335,17305,17270,17150,17135],
      [16930,16885,16810,16745,16675,16555,16400,16355,16345,16325,16250,16150,16040,16030,15980,15830,15785,15695,15665,15625,15590,15575,15490,15380],
      [15355,15350,15320,15155,15100,15050,14935,14860,14785,14720,14665,14650,14585,14575,14515,14510,14465,14420,14405,14350,14330,14300,14195,14140],
      [13975,13910,13885,13870,13825,13640,13535,13495,13475,13390,13360,13345,13315,13210,13195,13090,13055,13000,12935,12835,12790,12730,12725,12685],
      [12625,12620,12575,12460,12340,12265,12205,12100,12055,12050,12040,11945,11915,11885,11875,11815,11780,11665,11600,11585,11530,11470,11390,11320],
      [11285,11225,11140,11075,11035,11000,10970,10885,10807,10780,10760,10745,10690,10660,10640,10595,10580,10510,10450,10438,10375,10240,10198,10175],
      [10165,10090,10063,10060,10055,9932,9842,9800,9790,9743,9740,9730,9715,9713,9710,9635,9605,9580,9542,9517,9400,9395,9358,9295],
      [9260,9215,9155,9113,9110,9107,9065,9062,9023,8992,8987,8953,8855,8788,8743,8740,8737,8723,8695,8693,8690,8665,8648,8603],
      [8560,8548,8525,8515,8495,8492,8470,8413,8372,8348,8327,8285,8282,8275,8245,8242,8225,8215,8207,8183,8168,8135,8110,8095],
      [8093,8050,8047,8035,8033,8032,8030,8002,7958,7955,7952,7942,7910,7903,7900,7897,7885,7882,7868,7867,7865,7832,7823,7822],
      [7802,7735,7732,7690,7658,7655,7637,7633,7615,7598,7595,7567,7552,7540,7477,7463,7447,7412,7378,7375,7372,7367,7360,7318],
      [7315,7312,7280,7277,7273,7270,7217,7202,7172,7162,7123,7078,7073,7042,7027,6955,6952,6940,6938,6880,6877,6863,6847,6845],
      [6842,6815,6808,6797,6733,6730,6727,6707,6667,6647,6590,6587,6562,6553,6548,6523,6520,6503,6502,6488,6485,6478,6460,6457],
      [6448,6413,6380,6350,6328,6325,6322,6308,6293,6290,6275,6272,6257,6250,6247,6238,6227,6188,6163,6133,6100,6080,6073,6058],
      [6055,6052,6023,6020,5992,5978,5968,5965,5953,5950,5918,5915,5912,5905,5902,5893,5890,5795,5750,5747,5743,5720,5698,5657],
      [5638,5627,5587,5558,5545,5495,5488,5453,5443,5432,5428,5425,5417,5368,5363,5330,5327,5305,5302,5230,5228,5215,5170,5167],
      [5135,5128,5125,5083,5068,5048,5032,4985,4963,4952,4927,4918,4907,4892,4873,4868,4823,4813,4808,4768,4747,4738,4735,4732],
      [4718,4717,4708,4700,4697,4687,4673,4670,4640,4612,4603,4592,4577,4565,4553,4523,4505,4502,4483,4463,4445,4432,4417,4375],
      [4372,4367,4358,4355,4348,4333,4322,4313,4270,4262,4232,4213,4183,4157,4147,4145,4133,4120,4117,4082,4060,4057,4045,4042],
      [4028,4007,3965,3952,3940,3938,3935,3913,3910,3878,3860,3842,3823,3793,3790,3772,3763,3760,3742,3727,3707,3625,3620,3608],
      [3605,3595,3562,3553,3508,3497,3490,3487,3482,3457,3433,3430,3415,3413,3353,3338,3328,3287,3283,3275,3212,3188,3185,3182],
      [3178,3170,3163,3160,3157,3137,3133,3130,3107,3100,3038,3035,3025,3020,2992,2950,2932,2927,2923,2912,2905,2902,2873,2870],
      [2857,2843,2828,2827,2825,2822,2783,2780,2762,2752,2740,2737,2723,2720,2717,2708,2705,2698,2695,2692,2653,2650,2638,2617],
      [2615,2575,2558,2555,2552,2542,2503,2498,2495,2485,2477,2470,2467,2453,2437,2398,2395,2393,2363,2338,2330,2327,2323,2320],
      [2300,2297,2282,2260,2258,2255,2230,2227,2222,2197,2180,2143,2128,2107,2078,2068,2065,2048,2038,2027,2012,2008,2005,2002],
      [1963,1960,1957,1925,1900,1882,1868,1865,1847,1837,1820,1817,1810,1805,1772,1768,1765,1757,1733,1732,1730,1705,1663,1658],
      [1655,1652,1628,1627,1603,1592,1583,1543,1532,1483,1480,1453,1450,1427,1420,1400,1397,1358,1355,1348,1345,1343,1340,1337],
      [1330,1277,1273,1235,1222,1210,1207,1198,1193,1190,1187,1177,1172,1168,1145,1142,1135,1120,1105,1070,1067,1043,1042,1033],
      [1007,1000,998,995,988,955,952,938,937,935,932,893,890,878,875,872,848,833,830,812,808,805,802,778],
      [773,748,745,743,742,728,725,718,715,713,685,682,662,652,650,647,643,640,617,613,610,595,592,563],
      [560,553,550,547,545,533,518,508,497,490,487,475,472,442,440,430,428,413,412,377,368,365,340,328],
      [325,322,308,305,302,298,295,287,283,280,272,253,232,230,223,218,193,188,185,178,175,167,157,155],
      [140,137,133,130,127,118,115,113,98,97,88,85,80,77,67,55,53,52,50,43,38,35,32,28],
      [25,22,20,17,13,10,8,7,5,4]] : List (List ℕ)).flatten,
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
  · refine ⟨([
      [110615,104630,98965,96160,94415,93365,92590,91295,89300,87130,86890,86155,84890,84265,84125,84020,83425,82340,80200,79645,79115,78625,78245,78175],
      [77860,77470,77440,76880,76420,76390,76145,76040,73340,73100,73030,72290,72085,71905,71555,71275,70295,69875,69635,69215,68965,68935,68795,68725],
      [68200,68165,67810,67675,67640,67460,67255,67220,67145,67045,66550,66380,66130,65890,65855,65680,65260,64945,64765,64595,64240,63820,63580,63160],
      [62845,62425,62390,62215,62075,61865,61480,61265,61195,60775,60745,60080,59620,59515,59485,59450,58750,58465,58400,58330,58220,57940,57800,57560],
      [57485,57415,57275,57245,57100,57035,56890,56860,56680,56615,56575,56510,56330,56125,56050,55915,55460,55285,55280,54970,54650,54550,54445,54440],
      [54230,54095,53950,53920,53845,53215,53185,53180,53150,52865,52835,52765,52585,52340,52270,52025,51920,51785,51325,51295,50980,50765,50555,50455],
      [50105,49895,49855,49510,49475,49435,49160,48985,48805,48775,48350,48245,47860,47545,47300,46780,46745,46495,46430,46360,46180,46115,46040,45935],
      [45905,45730,45695,45620,45200,45100,44990,44960,44815,44500,44435,44330,43660,43420,43070,43007,42925,42650,42545,42482,42230,42223,42155,42062],
      [41635,41362,41245,41152,41110,41035,41005,40970,40580,40522,40510,40403,40340,40312,39985,39913,39845,39815,39355,39290,39152,39080,38807,38690],
      [38660,38632,38620,38387,38338,38270,38128,38123,37892,37885,37843,37675,37610,37507,37463,37190,36940,36877,36805,36763,36728,36653,36520,36478],
      [36352,36338,36310,36112,35995,35972,35932,35923,35855,35848,35783,35720,35678,35645,35582,35575,35330,35293,35162,35113,35090,34915,34882,34847],
      [34747,34735,34693,34630,34600,34532,34453,34243,34105,34028,33965,33902,33893,33802,33767,33748,33725,33608,33592,33538,33473,33440,33368,33263],
      [33230,33088,33053,32962,32920,32852,32780,32705,32572,32563,32500,32437,32332,32243,32117,32110,32005,31898,31870,31807,31802,31765,31667,31550],
      [31492,31450,31268,31240,31235,31102,31067,31025,30920,30827,30820,30778,30745,30703,30680,30668,30647,30470,30458,30388,30365,30302,30262,30127],
      [30052,30043,29875,29863,29833,29812,29807,29735,29695,29618,29555,29513,29497,29455,29380,29345,29273,29107,29098,29035,29023,28960,28925,28895],
      [28867,28685,28573,28498,28477,28463,28447,28412,28405,28342,28265,28253,28190,28048,27950,27910,27908,27847,27803,27670,27623,27602,27553,27488],
      [27385,27362,27313,27250,27208,27203,27187,27182,27145,27068,26942,26818,26797,26678,26545,26480,26405,26347,26335,26090,26062,26027,25955,25948],
      [25838,25817,25738,25717,25712,25705,25600,25598,25577,25418,25292,25250,25075,25045,24998,24970,24893,24872,24800,24767,24683,24520,24443,24410],
      [24382,24338,24268,24247,24242,24205,24095,23983,23920,23897,23857,23813,23752,23645,23570,23563,23407,23323,23318,23227,23092,22973,22945,22933],
      [22912,22910,22877,22847,22835,22597,22567,22562,22478,22387,22322,22310,22273,22252,22247,22177,22135,22133,22063,22028,21895,21890,21797,21727],
      [21482,21470,21463,21428,21370,21323,21232,21230,21197,21188,21167,21148,21092,21043,21008,20978,20950,20945,20887,20812,20803,20677,20630,20593],
      [20425,20413,20348,20245,20215,20140,20117,20063,19993,19930,19865,19853,19783,19753,19685,19615,19580,19550,19522,19487,19363,19228,19165,19090],
      [19025,18997,18782,18752,18500,18488,18458,18437,18395,18320,18227,18005,17998,17933,17900,17837,17800,17767,17765,17702,17660,17627,17578,17557],
      [17543,17422,17380,17345,17338,17305,17270,17158,17135,17128,17107,17072,17018,16967,16927,16897,16885,16822,16813,16808,16792,16745,16703,16675],
      [16673,16498,16400,16393,16358,16325,16288,16283,16267,16213,16183,16178,16162,16150,16127,16043,16003,15980,15898,15863,15772,15695,15665,15637],
      [15625,15590,15518,15490,15380,15350,15317,15247,15128,15100,15058,14993,14860,14792,14785,14720,14713,14650,14575,14512,14510,14405,14363,14330],
      [14323,14300,14288,14272,14218,14195,14027,13910,13903,13873,13868,13847,13742,13637,13628,13553,13532,13495,13462,13418,13390,13357,13348,13322],
      [13315,13217,13210,13103,13000,12958,12935,12872,12818,12790,12725,12685,12620,12557,12517,12487,12398,12347,12340,12265,12188,12055,12053,12013],
      [11957,11948,11915,11908,11885,11815,11803,11782,11780,11668,11647,11600,11542,11530,11528,11507,11437,11390,11362,11320,11285,11222,11173,11138],
      [11075,11038,11017,10970,10877,10807,10760,10702,10697,10690,10660,10583,10508,10450,10438,10375,10373,10298,10240,10198,10172,10165,10060,9997],
      [9988,9932,9878,9787,9778,9752,9743,9722,9715,9710,9617,9605,9542,9458,9400,9395,9358,9295,9260,9227,9218,9155,9127,9113],
      [9073,9022,8987,8737,8723,8695,8693,8665,8560,8548,8525,8492,8462,8443,8413,8282,8275,8245,8212,8168,8135,8093,8035,8030],
      [8002,7958,7897,7867,7832,7615,7552,7540,7477,7463,7447,7412,7372,7202,7162,7078,7027,6952,6938,6880,6847,6845,6733,6707],
      [6553,6523,6502,6488,6460,6448,6413,6350,6322,6308,6257,6250,6238,6133,5965,5902,5893,5795,5720,5657,5627,5587,5545,5417],
      [5368,5363,5305,5230,5228,5167,5125,5083,5048,5032,4985,4927,4892,4873,4808,4768,4747,4738,4717,4670,4640,4612,4577,4565],
      [4523,4502,4432,4367,4355,4348,4313,4262,4213,4157,4145,4117,4082,4045,3940,3935,3842,3823,3793,3772,3760,3625,3620,3562],
      [3508,3487,3457,3415,3338,3275,3212,3170,3163,3137,3130,3107,3100,3025,2932,2927,2857,2843,2827,2822,2780,2752,2717,2708],
      [2638,2617,2575,2542,2498,2477,2470,2437,2395,2393,2330,2323,2297,2260,2255,2227,2197,2143,2078,2038,2008,1882,1868,1847],
      [1805,1772,1765,1730,1658,1583,1532,1483,1450,1427,1420,1345,1343,1273,1210,1198,1177,1168,1142,1135,1105,1070,1042,1007],
      [1000,995,988,937,932,890,848,778,748,743,715,713,685,652,650,643,617,610,547,545,533,475,442,440],
      [428,412,377,365,328,302,295,272,253,232,230,223,218,188,167,155,127,118,113,97,85,55,50,43],
      [22,20,13,8]] : List (List ℕ)).flatten,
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

/-- Six representations in both modes. In restricted mode the parameter x
is ±1 modulo seven, which rules out the companion twin-prime condition. -/
theorem large (r : Bool) (n : ℕ) (hl : (if r then 17393 else 1388) ≤ n)
    (hu : n < 1048576) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  6 ≤ #((R n).filter fun x => x ≤ (if r then 110615 else 27385) ∧
    (r = true → x%7=1 ∨ x%7=6)) := by
  intro R
  obtain ⟨L,B,D,h⟩ := certificate r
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
  let I := ((2^(1048576-(if r then 17393 else 1388))-1) <<< (if r then 17393 else 1388 : ℕ) : ℕ)
  obtain ⟨hL,ha,hb,h1,h5,hs⟩ := h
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
  have hcount : 6 ≤ (L.filter F).length := by
    obtain ⟨_,_,_,_,_,ht6⟩ := thresholds Z n L
    apply ht6.mp
    change I &&& T.2.2.2.2.2 = I at hs
    have he := congrArg (fun t : ℕ => t.testBit n) hs
    change (I &&& T.2.2.2.2.2).testBit n = I.testBit n at he
    rwa [Nat.testBit_and,hi,Bool.true_and] at he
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
Compute the exact counts truncated at six, using 93² > 6*1387+5. -/
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
theorem small (n : ℕ) (hl : 5 ≤ n) (hu : n ≤ 1387) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  let E := fun n : ℕ => if 1387 < n then 6 else
    if ([5] : List ℕ).contains n then 1 else
    if ([6,7,8,9,12,13,17,32,47,92,97] : List ℕ).contains n then 2 else
    if ([10,14,15,16,18,19,22,27,30,48,67,72,75,77,100,102,107,110,123,177,197,212,247,277,537] : List ℕ).contains n then 3 else
    if ([11,20,25,29,33,36,37,40,43,50,52,58,61,64,79,82,121,122,127,137,141,142,149,152,202,228,292,407,457,782,817,1387] : List ℕ).contains n then 4 else
    if ([21,24,28,34,35,39,42,44,46,51,53,57,60,62,63,65,69,74,76,78,85,95,103,108,112,113,117,138,172,182,183,205,207,208,215,219,229,232,242,272,307,327,347,348,352,362,373,397,487,492,502,532,572,617,711,767,802,905,1062,1202] : List ℕ).contains n then 5 else 6
  min 6 #(R n) = E n := by
  intro R E
  let ok := fun p : ℕ => if p ≤ 93 then decide p.Prime
    else decide (p ≤ 93^2 ∧ p.gcd (Nat.factorial 93) = 1)
  let F := fun x : ℕ => decide (0 < x) && ok (2*x-3) && ok (2*x+3)
  let G := fun y : ℕ => decide (0 < y) && ok (6*y+1) && ok (6*y+5)
  let L := (List.range 1388).filter F
  let B := (List.range 1388).filter G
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
  have h : (List.range 1388).all (fun m => decide (5 ≤ m → V m = E m)) = true := by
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
    by_cases hx : x < 1388
    · rw [iff_prime _ (by omega),iff_prime _ (by omega),iff_prime _ (by omega),
        iff_prime _ (by omega)]
      have hlt : n-x < 1388 := by omega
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

/-- Classification of every count below six for 5 ≤ n < 2^20. -/
theorem initial (n : ℕ) (hl : 5 ≤ n) (hu : n < 1048576) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  let E := fun n : ℕ => if 1387 < n then 6 else
    if ([5] : List ℕ).contains n then 1 else
    if ([6,7,8,9,12,13,17,32,47,92,97] : List ℕ).contains n then 2 else
    if ([10,14,15,16,18,19,22,27,30,48,67,72,75,77,100,102,107,110,123,177,197,212,247,277,537] : List ℕ).contains n then 3 else
    if ([11,20,25,29,33,36,37,40,43,50,52,58,61,64,79,82,121,122,127,137,141,142,149,152,202,228,292,407,457,782,817,1387] : List ℕ).contains n then 4 else
    if ([21,24,28,34,35,39,42,44,46,51,53,57,60,62,63,65,69,74,76,78,85,95,103,108,112,113,117,138,172,182,183,205,207,208,215,219,229,232,242,272,307,327,347,348,352,362,373,397,487,492,502,532,572,617,711,767,802,905,1062,1202] : List ℕ).contains n then 5 else 6
  min 6 #(R n) = E n := by
  intro R E
  by_cases hn : n ≤ 1387
  · exact small n hl hn
  have h := large false n (by simp; omega) hu
  have h6 : 6 ≤ #(R n) := h.trans (card_filter_le _ _)
  rw [min_eq_left h6]
  unfold E
  rw [if_pos (by omega)]

/- Four obstructions witness sharpness. A necessary test is enough here.
For the restricted cases enumerate the two progressions directly. -/
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 48000 in
lemma obstruction (r : Bool) (n b : ℕ)
    (ht : (r=false ∧ n=1387 ∧ b=1387) ∨ (r=false ∧ n=756267 ∧ b=27385) ∨
      (r=true ∧ n=17392 ∧ b=17392) ∨ (r=true ∧ n=744027 ∧ b=110615)) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  Finset.card ((R n).filter fun x => x < b ∧ (r=true → x%7=1 ∨ x%7=6)) ≤ 5 := by
  intro R
  let E : List ℕ := if n=1387 then [5,830,1105,1355] else
    if n=756267 then [715,3025,6350,12055,14860] else
    if n=17392 then [890,5230,9605,11390,14785] else [10690,13315,17900,52865,104630]
  let ok := fun p : ℕ =>
    if p ≤ 60 then decide p.Prime
    else if p ≤ 480 then decide (p.gcd (Nat.factorial 60) = 1)
    else if p ≤ 2510 then decide (p.gcd (Nat.factorial 480) = 1)
    else decide (p.gcd (Nat.factorial 2510) = 1)
  let test := fun x : ℕ =>
    !(decide (x < b) && ok (2*x-3) && ok (2*x+3) &&
      ok (6*(n-x)+1) && ok (6*(n-x)+5)) || E.contains x
  have hc : (if r then
        (List.range (b/7+1)).all (fun j => test (7*j+1) && test (7*j+6))
      else (List.range b).all test) = true := by
    unfold test ok E
    rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      decide +kernel
  have nec (p : ℕ) (hp : p.Prime) : ok p = true := by
    unfold ok
    split
    · exact decide_eq_true hp
    split
    · exact decide_eq_true (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one
    split <;> exact decide_eq_true (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one
  have hE : E.length ≤ 5 := by unfold E; split_ifs <;> decide
  apply le_trans _ ((List.toFinset_card_le E).trans hE)
  apply card_le_card
  intro x hx
  obtain ⟨hm,hlt,hr⟩ := mem_filter.mp hx
  obtain ⟨_,_,a,c,d,e⟩ := mem_filter.mp hm
  have hh : test x = true := by
    split at hc
    · rename_i h
      have hy := List.all_eq_true.mp hc (x/7) (List.mem_range.mpr (by omega))
      rw [Bool.and_eq_true] at hy
      rcases hr h with h|h
      · rw [show x=7*(x/7)+1 by omega]
        exact hy.1
      · rw [show x=7*(x/7)+6 by omega]
        exact hy.2
    exact List.all_eq_true.mp hc x (List.mem_range.mpr hlt)
  simpa [test,hlt,nec _ a,nec _ c,nec _ d,nec _ e] using hh

/-- The two coordinates of the bound are independently sharp. In the
restricted case the last shortfall occurs at 17392 and the sixth
parameter at 744027 first enters at 110615. -/
theorem sharp (r : Bool) (a b : ℕ) (ha : a ≤ 744027) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  (∀ n : ℕ, a ≤ n → n < 1048576 →
    6 ≤ #((R n).filter fun x => x ≤ b ∧ (r=true → x%7=1 ∨ x%7=6))) ↔
    (if r then 17393 else 1388) ≤ a ∧ (if r then 110615 else 27385) ≤ b := by
  intro R
  constructor
  · intro h
    have forbid (m t : ℕ) (hm : a ≤ m) (hu : m < 1048576)
        (ht : t=m ∨ b < t)
        (hb : #((R m).filter fun x => x < t ∧ (r=true → x%7=1 ∨ x%7=6)) ≤ 5) :
        False := by
      have hc := h m hm hu
      apply (by decide : ¬ 6 ≤ 5)
      apply hc.trans
      apply le_trans _ hb
      apply card_le_card
      intro x hx
      obtain ⟨hr,hx,hw⟩ := mem_filter.mp hx
      have hxm := mem_range.mp (mem_filter.mp hr).1
      exact mem_filter.mpr ⟨hr,by omega,hw⟩
    cases r
    · change 1388 ≤ a ∧ 27385 ≤ b
      constructor
      · by_contra! hh
        exact forbid 1387 1387 (by omega) (by decide) (Or.inl rfl)
          (obstruction false 1387 1387 (by decide))
      · by_contra! hh
        exact forbid 756267 27385 (by omega) (by decide) (Or.inr hh)
          (obstruction false 756267 27385 (by decide))
    · change 17393 ≤ a ∧ 110615 ≤ b
      constructor
      · by_contra! hh
        exact forbid 17392 17392 (by omega) (by decide) (Or.inl rfl)
          (obstruction true 17392 17392 (by decide))
      · by_contra! hh
        exact forbid 744027 110615 ha (by decide) (Or.inr hh)
          (obstruction true 744027 110615 (by decide))
  rintro ⟨hl,hb⟩ n hn hu
  apply (large r n (hl.trans hn) hu).trans
  apply card_le_card
  intro x hx
  obtain ⟨hr,hx,hw⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hr,hx.trans hb,hw⟩

/-- Either of these two residues precludes using the same split in A187757. -/
lemma incompatible (x : ℕ) (hp : (2*x-3).Prime) (hr : x%7=1 ∨ x%7=6) :
    ¬ ((6*x-1).Prime ∧ (6*x+1).Prime) := by
  have := hp.two_le
  rintro ⟨h1,h2⟩
  rcases hr with h|h
  · have := (Nat.dvd_prime h2).mp (show 7 ∣ 6*x+1 by omega)
    omega
  · have := (Nat.dvd_prime h1).mp (show 7 ∣ 6*x-1 by omega)
    omega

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

/-- Lower bound on sifted sums with x in the two selected classes. -/
def H1 : Prop := ∀ n : ℕ, 1048576 ≤ n →
  let B := (23*n/4).sqrt
  let K := 2 * (n / (Nat.log2 n)^4)
  let S := fun b q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ b < d
  let C := (range n).filter fun x =>
    0 < x ∧ (x%7=1 ∨ x%7=6) ∧ 2*x ≤ n ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧
    S B (6*(n-x)+1) ∧ S B (6*(n-x)+5)
  3*K + 6 ≤ #C

/-- Upper bounds on prime pairs in a narrow interval. The product
determines the only possible x. We use a weaker sieve on the other
member of the cousin pair. -/
def H2 : Prop := ∀ n : ℕ, 1048576 ≤ n →
  let B := (23*n/4).sqrt
  let K := 2 * (n / (Nat.log2 n)^4)
  let S := fun b q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ b < d
  let X := fun (w : ℕ) (p : ℕ × ℕ) => (6*n+w-p.1*p.2)/6
  let Q := fun w : ℕ => ((range (2*(B+1))) ×ˢ (range (2*(B+1)))).filter fun p =>
    let x := X w p
    p.1.Prime ∧ p.2.Prime ∧ B < p.1 ∧ p.1 ≤ p.2 ∧ 23*p.2 < 24*(B+1) ∧
    6*x+p.1*p.2 = 6*n+w ∧ 24*x < n+20 ∧ (x%7=1 ∨ x%7=6) ∧
    (2*x-3).Prime ∧ (2*x+3).Prime ∧ S B.sqrt (6*(n-x)+(6-w))
  ∀ w : ℕ, w=1 ∨ w=5 → #(Q w) ≤ K

/-- A failed candidate comes from a prime pair with both factors
in (B, 24(B+1)/23). Its parameter satisfies 24x < n+20. -/
theorem losses (n : ℕ) (hn : 1048576 ≤ n) :
  let B := (23*n/4).sqrt
  let S := fun b q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ b < d
  let C := (range n).filter fun x =>
    0 < x ∧ (x%7=1 ∨ x%7=6) ∧ 2*x ≤ n ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧
    S B (6*(n-x)+1) ∧ S B (6*(n-x)+5)
  let X := fun (w : ℕ) (p : ℕ × ℕ) => (6*n+w-p.1*p.2)/6
  let Q := fun w : ℕ => ((range (2*(B+1))) ×ˢ (range (2*(B+1)))).filter fun p =>
    let x := X w p
    p.1.Prime ∧ p.2.Prime ∧ B < p.1 ∧ p.1 ≤ p.2 ∧ 23*p.2 < 24*(B+1) ∧
    6*x+p.1*p.2 = 6*n+w ∧ 24*x < n+20 ∧ (x%7=1 ∨ x%7=6) ∧
    (2*x-3).Prime ∧ (2*x+3).Prime ∧ S B.sqrt (6*(n-x)+(6-w))
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  let A := (R n).filter fun x => x%7=1 ∨ x%7=6
  C ⊆ A ∪ ((Q 1).image (X 1) ∪ (Q 5).image (X 5)) := by
  intro B S C X Q R A
  have hb : 3 ≤ B := Nat.le_sqrt.mpr (by omega)
  have hh : 23*n < 4*((B+1)*(B+1)) := by
    have h : 23*n/4 < (B+1)*(B+1) := Nat.lt_succ_sqrt _
    omega
  intro x hx
  obtain ⟨hx',hpos,hr,hhalf,h1,h2,h3,h4⟩ := mem_filter.mp hx
  have hxn := mem_range.mp hx'
  have bad (w : ℕ) (hw : w=1 ∨ w=5) (ht : S B (6*(n-x)+w))
      (ho : S B (6*(n-x)+(6-w))) (hp : ¬(6*(n-x)+w).Prime) :
      x ∈ (Q w).image (X w) := by
    have hu : 23*(6*(n-x)+w) < 24*(B+1)^2 := by
      rw [sq]
      omega
    have hf := (balanced B (6*(n-x)+w) hb hu ht).mp hp
    obtain ⟨u,v,hu,hv,hbu,huv,hv',he⟩ := hf
    have hm : (B+1)*(B+1) ≤ u*v := Nat.mul_le_mul hbu (hbu.trans_le huv)
    have hX : X w (u,v) = x := by
      change (6*n+w-u*v)/6=x
      omega
    apply mem_image.mpr
    refine ⟨(u,v),mem_filter.mpr ⟨?_,?_⟩,hX⟩
    · exact mem_product.mpr ⟨mem_range.mpr (show u < 2*(B+1) by omega),
        mem_range.mpr (show v < 2*(B+1) by omega)⟩
    dsimp only
    rw [hX]
    refine ⟨hu,hv,hbu,huv,hv',by omega,by omega,hr,h1,h2,?_⟩
    exact ⟨ho.1,fun d hd hdv => (ho.2 d hd hdv).imp_right
      (lt_of_le_of_lt (Nat.sqrt_le_self _))⟩
  rw [mem_union,mem_union]
  by_cases hp : (6*(n-x)+1).Prime
  · by_cases hq : (6*(n-x)+5).Prime
    · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hx',hpos,h1,h2,hp,hq⟩,hr⟩)
    exact Or.inr (Or.inr (bad 5 (by decide) h4 h3 hq))
  exact Or.inr (Or.inl (bad 1 (by decide) h3 h4 hp))

theorem multiplicity (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 1048576 ≤ n) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  let A := (R n).filter fun x => x%7=1 ∨ x%7=6
  2 * (n / (Nat.log2 n)^4) + 6 ≤ #A := by
  intro R A
  let B := (23*n/4).sqrt
  let K := 2 * (n / (Nat.log2 n)^4)
  let S := fun b q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ b < d
  let C := (range n).filter fun x =>
    0 < x ∧ (x%7=1 ∨ x%7=6) ∧ 2*x ≤ n ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧
    S B (6*(n-x)+1) ∧ S B (6*(n-x)+5)
  let X := fun (w : ℕ) (p : ℕ × ℕ) => (6*n+w-p.1*p.2)/6
  let Q := fun w : ℕ => ((range (2*(B+1))) ×ˢ (range (2*(B+1)))).filter fun p =>
    let x := X w p
    p.1.Prime ∧ p.2.Prime ∧ B < p.1 ∧ p.1 ≤ p.2 ∧ 23*p.2 < 24*(B+1) ∧
    6*x+p.1*p.2 = 6*n+w ∧ 24*x < n+20 ∧ (x%7=1 ∨ x%7=6) ∧
    (2*x-3).Prime ∧ (2*x+3).Prime ∧ S B.sqrt (6*(n-x)+(6-w))
  have hlow : 3*K + 6 ≤ #C := h₁ n hn
  have hu : #((Q 1).image (X 1)) ≤ K := card_image_le.trans (h₂ n hn 1 (by decide))
  have hv : #((Q 5).image (X 5)) ≤ K := card_image_le.trans (h₂ n hn 5 (by decide))
  have hs : #C ≤ #A + (#((Q 1).image (X 1)) + #((Q 5).image (X 5))) :=
    (card_le_card (losses n hn)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  change K + 6 ≤ #A
  omega

/-- Six splits disjoint from the corresponding set for A187757. -/
theorem separate (n : ℕ) (hn : 17393 ≤ n) (hu : n < 1048576) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  6 ≤ #((R n).filter fun x => x ≤ 110615 ∧ ¬ ((6*x-1).Prime ∧ (6*x+1).Prime)) := by
  intro R
  apply (large true n hn hu).trans
  apply card_le_card
  intro x hx
  obtain ⟨hr,hx,hw⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hr,hx,incompatible x (mem_filter.mp hr).2.2.1 (hw rfl)⟩

/-- List of all low counts, conditional on the two tail estimates. -/
theorem classification (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 5 ≤ n) :
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  let E := fun n : ℕ => if 1387 < n then 6 else
    if ([5] : List ℕ).contains n then 1 else
    if ([6,7,8,9,12,13,17,32,47,92,97] : List ℕ).contains n then 2 else
    if ([10,14,15,16,18,19,22,27,30,48,67,72,75,77,100,102,107,110,123,177,197,212,247,277,537] : List ℕ).contains n then 3 else
    if ([11,20,25,29,33,36,37,40,43,50,52,58,61,64,79,82,121,122,127,137,141,142,149,152,202,228,292,407,457,782,817,1387] : List ℕ).contains n then 4 else
    if ([21,24,28,34,35,39,42,44,46,51,53,57,60,62,63,65,69,74,76,78,85,95,103,108,112,113,117,138,172,182,183,205,207,208,215,219,229,232,242,272,307,327,347,348,352,362,373,397,487,492,502,532,572,617,711,767,802,905,1062,1202] : List ℕ).contains n then 5 else 6
  min 6 #(R n) = E n := by
  intro R E
  by_cases hu : n < 1048576
  · exact initial n hn hu
  have h : 2 * (n / (Nat.log2 n)^4) + 6 ≤ #(R n) :=
    (multiplicity h₁ h₂ n (by omega)).trans (card_filter_le _ _)
  rw [min_eq_left (by omega : 6 ≤ #(R n))]
  unfold E
  rw [if_pos (by omega)]

theorem main : H1 → H2 → OMA.R_oeis_a187758_R1.H2 := by
  intro h₁ h₂ n hn _
  let R := fun n : ℕ => (range n).filter fun x =>
    0 < x ∧ (2*x-3).Prime ∧ (2*x+3).Prime ∧ (6*(n-x)+1).Prime ∧ (6*(n-x)+5).Prime
  have h : 0 < #(R n) := by
    have ht := classification h₁ h₂ n hn
    change min 6 #(R n) = _ at ht
    dsimp only at ht
    split_ifs at ht <;> omega
  obtain ⟨x,hx⟩ := card_pos.mp h
  obtain ⟨hm,hp,ht⟩ := mem_filter.mp hx
  have := mem_range.mp hm
  exact ⟨x,n-x,hp,by omega,by omega,ht⟩

end OMA.R_oeis_a187758_R1_H2_R2
