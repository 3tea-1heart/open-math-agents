import OMAReductions.R_oeis_a230194_R1

-- Reduction oeis-a230194.R1.H2.R2 of step oeis-a230194.R1.H2
-- Source: https://oeis.org/A230194
-- Credit: @keiichisince1986-bot for the statement, @prathameshnium for #36181.
-- Credit: @kumagi, building on my bitset and factorial gcd checks in #387522, #387646, #387717, #387795.
-- Credit: @green1052 for the shifted union method in #222656.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a230219.R1.H1.lean

namespace OMA.R_oeis_a230194_R1_H2_R2
open Finset OMA.S_oeis_a230194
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

lemma surviving_prime (D : List ℕ) (i : ℕ) (hi : i < 2097153) :
    let start := fun p : ℕ => if p%6=1 then (5*p-5)/6 else (p-5)/6
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (2097153/p)+1)) <<< start p
    let C := D.foldr (fun p v => mask p ||| v) 0
    (List.range 3551).all (fun i => decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0) ||
      D.any (fun p => decide (p ∣ i ∧ 1 < p ∧ p%2=1 ∧ p%3≠0 ∧
        start p < p ∧ p ∣ 6*start p+5))) = true →
    C.testBit i = false → (6*i+5).Prime := by
  intro start mask C hD hC
  by_contra hn
  let d := (6*i+5).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd' : d ∣ 6*i+5 := Nat.minFac_dvd _
  have hs : d^2 ≤ 6*i+5 := Nat.minFac_sq_le_self (by omega) hn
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
  have hc := List.all_eq_true.mp hD d (List.mem_range.mpr hub)
  have hne := hd.two_le
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hc
  obtain ⟨p,hp,hpd,hp',hodd,hthree,hsmall,hstart⟩ := hc.resolve_left
    (not_or.mpr ⟨Nat.not_le.mpr hne, not_or.mpr ⟨ho,ht⟩⟩)
  have he : 6*i+5 ≡ 6*start p+5 [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr (hpd.trans hd')).trans
      (Nat.modEq_zero_iff_dvd.mpr hstart).symm
  have hcop : p.Coprime (2*3) := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd),
     (Nat.prime_three.coprime_iff_not_dvd.mpr
       (fun h => hthree (Nat.mod_eq_zero_of_dvd h))).symm⟩
  have hm : i ≡ start p [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one (Nat.ModEq.add_right_cancel .rfl he)
  have he' : i%p=start p := Eq.trans hm (Nat.mod_eq_of_lt hsmall)
  have hv := Nat.div_add_mod i p
  rw [he'] at hv
  have hlim : i/p < 2^(Nat.log2 (2097153/p)+1) :=
    lt_of_le_of_lt (Nat.div_le_div_right hi.le) Nat.lt_log2_self
  have hh : (mask p).testBit i = true := by
    unfold mask
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by omega,?_⟩
    rw [show i-start p=p*(i/p) by omega]
    exact stride_bit _ _ _ hlim
  exact Bool.false_ne_true (hC.symm.trans (or_bit mask hp hh))

lemma extract_block (B : List (ℕ × List ℕ)) (i : ℕ)
    (h : (B.foldr (fun (w : ℕ × List ℕ) v =>
      ((w.2.foldr (fun b v => ((1 : ℕ) <<< b) ||| v) 0) <<< w.1) ||| v) 0).testBit i = true) :
    ∃ w ∈ B, ∃ t ∈ w.2, w.1+t=i := by
  induction B with
  | nil => simp at h
  | cons w ws ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft] at h
    rcases h with h|h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨t,ht,hle,hb⟩ := extract 1 (i-w.1) w.2 h.2
      rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at hb
      exact ⟨w,by simp,t,ht,by omega⟩
    obtain ⟨u,hu,h⟩ := ih h
    exact ⟨u,by simp [hu],h⟩

/- The bits of Z encode the available middle terms y in blocks
with explicit base offsets to keep the intermediate bitsets small. For each allowed
x, shift this set by x, then keep only sums j with 6j+5 prime. Finally
shift by the available z. E restores the small prime values removed by
the sieve. The list of middle terms is pruned to 2205 entries by
discarding one term at a time as long as every target stays covered.
The proof only needs the final covering identity and prime checks. -/
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 36000 in
theorem certificate :
    ∃ X L : List ℕ, ∃ H : List (ℕ × List ℕ), ∃ D E : List ℕ,
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 3550 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 3550^2 ∧ a.gcd (Nat.factorial 3550) = 1)
    let start := fun p : ℕ => if p%6=1 then (5*p-5)/6 else (p-5)/6
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (2097153/p)+1)) <<< start p
    let C := D.foldr (fun p v => mask p ||| v) 0
    let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
    let Z := ((0,L)::H).foldr (fun w v => (orL w.2 1 <<< w.1) ||| v) 0
    let J := (2^2097153-1 : ℕ)
    let P := orL E 1 ||| (J ^^^ (C &&& J))
    let S := orL L (orL X Z &&& P)
    let I := ((2^2097147 - 1) <<< 6 : ℕ)
    ((0,L)::H).all (fun w => w.2.all (fun t =>
      let a := w.1+t
      decide (0<a) && check (6*a-1) && check (6*a-5) &&
      check (6*a+5))) = true ∧
    X.all (fun a => decide (0<a ∧ a ≤ 149408) && check (6*a-1) && check (6*a+1) &&
      check (6*a-5) && check (6*a+5)) = true ∧
    L.all (fun a => decide (a ≤ 10413)) = true ∧
    E.all (fun s => check (6*s+5)) = true ∧
    (List.range 3551).all (fun i => decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0) ||
      D.any (fun p => decide (p ∣ i ∧ 1 < p ∧ p%2=1 ∧ p%3≠0 ∧
        start p < p ∧ p ∣ 6*start p+5))) = true ∧
    I &&& S = I := by
  refine ⟨([
    [149408,146003,144543,142993,142783,142622,141067,140752,138288,137778,137547,137287,134172,133353,132657,132633,132608,132107,131478,131117,129892,129363,128818,128033],
    [127802,125367,125272,124292,123557,122727,120887,118892,118807,117792,117477,117187,115588,114503,113127,112472,111643,111237,111072,110663,110492,110313,110183,108213],
    [107583,107342,106543,106267,105633,105578,105098,104437,102798,101192,101167,100933,100653,99858,99522,99327,96547,96037,95312,93482,93373,92782,92473,92183],
    [91472,90787,90632,89687,89408,87678,86468,86457,85872,82302,82233,80217,80003,78347,78148,77983,77528,77462,77242,76233,74833,73087,72352,71967],
    [71613,71207,70053,69927,69842,69622,69128,68072,67763,67127,66412,66293,65643,65597,65513,65233,64697,64662,63588,63367,62542,62447,60203,60137],
    [59042,59007,57998,57362,57218,57057,56822,56763,56203,55517,55412,55258,54478,54358,52377,52332,51947,51488,50817,50207,48562,48437,48307,47457],
    [47372,47152,46137,46007,44898,44803,44447,43102,42977,42952,41643,41268,39662,39298,39168,39077,39032,38948,38398,37803,37558,37537,37527,36953],
    [36817,36627,36347,35658,34237,33943,33792,33638,33138,32662,32623,32508,32267,31972,31763,31188,29992,29648,28963,28703,28508,27808,27618,27437],
    [27332,27247,25897,25512,25473,25207,25063,24692,24028,22733,22432,22088,21038,20622,20157,19817,19488,19313,19033,18862,18858,18837,18582,18487],
    [18428,18147,16922,16852,16387,16167,15848,15593,15582,15477,15397,15243,15088,15067,14802,14777,14382,13668,13503,13447,13282,10153,9303,9223],
    [9083,8533,7637,7378,7298,7297,7077,7003,6738,6332,6002,5922,5603,5558,5232,4837,4623,4018,3938,3927,3843,3713,3553,3503],
    [3458,3238,3237,2898,2698,2678,2677,2622,2313,2282,1743,1382,1313,1138,942,872,798,753,577,448,333,312,248,238],
    [217,182,147,143,77,52,38,18,17,7,3,2]] : List (List ℕ)).flatten,
    ([
    [10413,10272,10258,10248,10153,10102,9958,9944,9937,9927,9908,9817,9702,9699,9677,9622,9619,9524,9507,9499,9304,9303,9278,9223],
    [9083,9069,9062,8982,8963,8939,8828,8814,8709,8572,8533,8424,8354,8173,8127,8088,8082,7917,7883,7854,7802,7792,7774,7742],
    [7659,7638,7637,7522,7442,7423,7417,7379,7378,7354,7337,7332,7298,7297,7078,7077,7073,7003,6983,6937,6933,6924,6864,6842],
    [6804,6748,6738,6664,6584,6553,6539,6518,6427,6409,6387,6332,6252,6154,6079,6002,5933,5923,5922,5859,5852,5768,5607,5604],
    [5603,5597,5559,5558,5498,5464,5429,5394,5384,5344,5232,5212,5209,5118,5019,4987,4978,4922,4838,4837,4757,4739,4714,4658],
    [4634,4628,4624,4623,4572,4453,4448,4264,4243,4224,4208,4187,4162,4018,4004,3979,3958,3938,3934,3927,3843,3837,3802,3787],
    [3713,3678,3672,3594,3567,3553,3524,3503,3459,3458,3399,3388,3363,3353,3238,3237,3179,3133,3098,2997,2929,2912,2898,2887],
    [2822,2814,2747,2737,2698,2682,2678,2677,2647,2632,2622,2563,2544,2513,2492,2482,2457,2453,2439,2423,2359,2318,2313,2282],
    [2222,2184,2173,2152,2149,2107,2082,2019,2017,1988,1964,1848,1789,1767,1743,1723,1708,1694,1639,1624,1604,1578,1534,1457],
    [1449,1404,1382,1373,1313,1274,1263,1257,1247,1208,1162,1152,1138,1008,977,974,942,872,847,834,823,799,798,774],
    [753,742,689,668,654,652,633,603,589,577,554,514,493,473,449,448,424,407,399,392,368,333,312,269],
    [267,259,249,248,239,238,217,214,203,183,182,169,162,157,147,143,113,108,84,77,74,64,59,52],
    [39,38,28,22,18,17,14,8,7,4,3,2]] : List (List ℕ)).flatten,
    [(2064384,([[28175,26384,24465,20233,15403,11728,7939,6283,6135,4813,4448,4358,4260,3935,2898,1225,220,3]] : List (List ℕ)).flatten),
     (2031616,([[31467,30167,29516,28326,27896,24491,23651,21751,21592,19461,18491,18041,16741,13647,12577,11113,9991,9396,8587,7701,6731,5126,4708,3607],
        [1642,1598]] : List (List ℕ)).flatten),
     (1998848,([[32489,32016,30340,30256,28705,27201,26596,25611,24349,23826,23264,22769,22094,20646,19624,17954,17804,15664,13949,12010,7734,7566,7381,6144],
        [5129,3776,2354]] : List (List ℕ)).flatten),
     (1966080,([[30979,30519,30272,29987,27692,26383,25277,24507,22883,22487,22054,21713,21312,21277,19942,19107,17209,15172,14497,14157,13502,10849,10174,9569],
        [8182,7459,6614,6339,4434,4267,3993,2957,2827,1848,14]] : List (List ℕ)).flatten),
     (1933312,([[32240,30280,30070,29020,28875,27795,25711,25540,25225,23800,23702,23450,22862,20882,20545,19045,16895,16170,15796,14980,14872,14421,14082,13725],
        [11835,11155,8666,7245,3931,1135,197]] : List (List ℕ)).flatten),
     (1900544,([[31694,30060,29338,28974,28708,28548,28013,23158,22135,18983,18828,17873,17625,17403,16983,11523,11513,9928,7733,7173,6743,6158,6005,5588],
        [5270,3858,855]] : List (List ℕ)).flatten),
     (1867776,([[32272,31762,31363,31191,31181,26837,26523,26341,25881,25728,25371,23536,21986,21672,20572,19621,18948,16593,15626,15416,15088,13376,13246,12887],
        [12418,9438,7541,7336,5841,5351,4902,4213,2977,1143,21]] : List (List ℕ)).flatten),
     (1835008,([[32476,31609,31161,30975,30639,28829,27706,27576,27164,27059,25546,25021,24259,23640,21851,20899,20464,19786,18264,17494,15289,14659,12799,12274],
        [11974,10836,8639,6854,5904,5680,5586,5289,5174,1445]] : List (List ℕ)).flatten),
     (1802240,([[30077,29843,28627,28142,27582,26528,25239,25132,23272,22367,22019,21239,19727,18464,15188,14919,11282,11009,9662,9522,8794,7947,5307,4967],
        [4222,3187,2139,2112,1789,1544,22]] : List (List ℕ)).flatten),
     (1769472,([[32380,29850,29342,27785,27505,26927,26472,24862,24712,22930,22882,21647,18835,16502,14241,13305,12575,11975,10405,9715,8902,6641,4815,4465],
        [3527,2922,1136]] : List (List ℕ)).flatten),
     (1736704,([[30884,30548,28209,28178,27688,27118,26583,25830,24385,24198,21398,20934,17723,17548,15533,14045,11400,11108,10573,10275,9968,9093,7748,6913],
        [5835,4533,3888,2729,2554,2048]] : List (List ℕ)).flatten),
     (1703936,([[32506,32417,31182,31088,30503,30346,29068,28778,28438,28186,27357,26433,25502,25501,24582,24036,23531,23433,22897,22068,21417,21288,20871,18746],
        [16098,15912,15576,13171,12992,12801,12486,12313,10802,10521,8881,7438,4043,1716]] : List (List ℕ)).flatten),
     (1671168,([[32174,32044,31379,30774,30129,28979,28860,27301,27291,25929,24544,24519,21600,20201,20154,16381,14289,13834,13796,13784,12984,12451,10299,9459],
        [8114,7799,7349,7204,6085,5126,4850,4654,1576,1489,925]] : List (List ℕ)).flatten),
     (1638400,([[31724,31667,31264,30457,27699,27337,24132,23802,23502,22644,22297,21343,20337,20162,19284,18412,18392,15512,14777,14702,13888,13839,13167,12112],
        [11699,11143,10034,9222,9134,8484,6953,6477,3947,2407,889]] : List (List ℕ)).flatten),
     (1605632,([[32441,32175,31647,31111,30475,30237,28602,27520,25630,24861,24797,23870,23516,20440,18336,17986,17500,14655,13147,11837,8515,8337,7780,5366],
        [5180,4427,2565,1627,1505,630,200]] : List (List ℕ)).flatten),
     (1572864,([[31434,29908,26364,20420,19679,18715,18569,17005,16619,16529,15269,14929,12373,12090,11825,11408,11400,11128,10523,8248,8040,5688,5303,4344],
        [3795,3453,3308,2598,2319]] : List (List ℕ)).flatten),
     (1540096,([[30546,30368,28566,28181,26742,26291,24316,22616,21341,20716,20488,20348,20236,19917,19228,17607,17202,16091,15731,14968,14391,11986,10041,9771],
        [8206,4871,4616,3751,3211,2432,1431,1353,551,353,292]] : List (List ℕ)).flatten),
     (1507328,([[32136,30659,29544,29284,28584,26004,25606,25199,24679,21406,21216,21109,19534,18785,17611,16604,15600,14144,14014,10496,9820,9624,9356,8809],
        [7354,6640,5575,5359,3619,515]] : List (List ℕ)).flatten),
     (1474560,([[31619,31577,30944,28392,27319,24913,23989,23357,22589,22272,22204,21784,20004,17238,16952,15827,15467,15057,14967,13034,12374,10322,9637,8617],
        [8027,7739,4327,4277,1272,712]] : List (List ℕ)).flatten),
     (1441792,([[32556,32030,31207,30577,29191,29132,26515,25590,25570,24295,21982,20865,20777,20707,20400,19805,19375,19231,18257,18100,16255,15800,15660,15065],
        [14930,13096,8521,5476,4667,4551,4440,2885,667]] : List (List ℕ)).flatten),
     (1409024,([[31094,30758,30683,29703,28230,27978,27953,26193,25539,23975,19728,19663,19390,19238,19189,18693,18648,17153,16558,12070,10108,9610,9393,7653],
        [6684,5474,3885,3768,3614,3583,2543,224]] : List (List ℕ)).flatten),
     (1376256,([[32103,31112,29586,28227,27941,27843,27756,27226,25768,24906,24038,22683,22068,20863,19776,17976,15572,15341,13206,12048,11512,11411,10193,9241],
        [9236,9033,8376,8191,7022,5856,3791,2941,2751,2346,1271,752,256]] : List (List ℕ)).flatten),
     (1343488,([[32414,32271,31530,30669,30606,29990,26716,26045,25601,25589,23969,23949,23874,22034,18166,17151,16836,15489,14954,12170,10554,8880,8674,8516],
        [8234,8101,8089,4811,726,239]] : List (List ℕ)).flatten),
     (1310720,([[32427,31464,30112,30074,28094,26239,25987,23224,21482,20852,20527,19582,18812,18804,18667,17778,16777,16173,15262,15209,14349,13537,13499,13267],
        [11629,8867,8837,8514,6082,4482]] : List (List ℕ)).flatten),
     (1277952,([[32735,32297,32220,31870,31812,30835,28742,26890,26586,25897,23972,23131,22915,20670,19905,18812,16842,14111,13940,12071,5800,2555,2517,970]] : List (List ℕ)).flatten),
     (1245184,([[31883,31493,30713,28708,28378,28278,28025,27563,24739,23713,23520,23343,21939,20853,20755,18620,15985,15730,15628,15170,14498,12968,12243,12110],
        [11635,10760,9870,9773,8673,7763,7120,7049,6928,2860,1583,1520,1244,560]] : List (List ℕ)).flatten),
     (1212416,([[32691,32626,31988,30463,27896,27201,25576,25282,24001,22541,22507,20561,20123,18223,17662,17611,15331,15248,14478,14377,13397,10956,10802,10688],
        [8163,7253,6921,5192,2851,1486]] : List (List ℕ)).flatten),
     (1179648,([[32459,28994,27674,26161,24874,24509,23515,21629,20764,19929,19634,19250,18644,18314,15876,15784,14059,10549,10495,10404,9324,9089,9039,8554],
        [7741,6204,5434,3094,2834,2044,1371,1326,644]] : List (List ℕ)).flatten),
     (1146880,([[32742,31214,28067,27377,26603,26559,26132,25032,24549,23139,23083,21512,21367,19134,18973,18817,17662,14878,13702,13527,11494,9262,7067,6954],
        [4287,4253,2164,577,228]] : List (List ℕ)).flatten),
     (1114112,([[32685,30182,28425,27501,26275,25097,24901,24032,24012,22362,21842,21016,20225,18897,18300,16277,15992,14670,12240,11667,9937,9367,7732,7085],
        [6150,2622,2350,1495,1240]] : List (List ℕ)).flatten),
     (1081344,([[29755,28740,28530,28080,24853,24600,24233,21654,21453,20828,19983,19158,18989,18555,17265,15563,15543,12974,12645,12248,12203,12158,11658,11093],
        [10918,9798,6985,6890,6718,5008,3603,2588]] : List (List ℕ)).flatten),
     (1048576,([[31888,30813,30562,29726,29586,28441,26936,26732,26641,26481,26396,26078,22701,19968,19652,17056,15977,14746,12576,10772,10353,9156,8291,6516],
        [5912,5156,4196,3791,3321,3028,2086,2062,476]] : List (List ℕ)).flatten),
     (1015808,([[32586,32221,30609,30244,26381,25324,24836,23091,21201,18949,17414,16864,16490,16139,15734,12509,11634,10850,10745,8834,7749,5789,3339,2525],
        [2504,1345,1274,729,666,410]] : List (List ℕ)).flatten),
     (983040,([[32584,32264,30857,29063,23588,23127,21979,21729,21348,21243,20462,18747,18527,18052,17942,17627,17109,16407,15884,15478,14867,11642,7474,5447],
        [4912,4072,2868,2802,2613,2179,1017]] : List (List ℕ)).flatten),
     (950272,([[32417,32116,30772,29480,28380,28231,28140,27030,27012,25846,25216,24317,23212,22990,21317,20811,18822,17845,15480,14366,12411,11805,10747,9800],
        [9275,8262,8045,7322,6365,5085,3850,3010,2907,2611,972,835,290,205]] : List (List ℕ)).flatten),
     (917504,([[32449,31420,30864,28623,27975,27968,26043,25070,24048,23748,23643,23425,22323,20913,20224,20198,18544,17643,16143,15820,15065,14623,13738,11575],
        [10899,10350,6895,4998,4894,3823,3774,2705]] : List (List ℕ)).flatten),
     (884736,([[30041,29621,29163,28646,27596,27291,25863,25671,24571,23388,22307,21221,18516,18496,17921,13711,13126,11636,11632,11198,9998,9886,7606,6262],
        [6162,5751,2461,1747]] : List (List ℕ)).flatten),
     (851968,([[31715,31544,30824,30819,30116,29426,27144,27039,25749,23145,22711,22689,22139,21416,19526,18864,18049,18014,13240,12955,12064,11954,11626,11461],
        [10999,10300,8664,8039,2011,849]] : List (List ℕ)).flatten),
     (819200,([[32759,30303,29939,29719,29644,29224,26079,25977,23923,22792,22567,22012,20888,20562,19184,18277,15154,14297,11417,10387,10209,8977,8777,7787],
        [6117,4813,4337,3864,2659,987,658]] : List (List ℕ)).flatten),
     (786432,([[30700,29905,29155,29050,27062,27060,26397,24722,21966,20581,19535,19226,18425,18205,17287,16975,16857,16422,14750,13917,10227,9675,7557,7161],
        [4845,4607,4120,4050,3676,2342,2240,5]] : List (List ℕ)).flatten),
     (753664,([[30738,30353,29959,29234,27928,26629,26465,24963,23823,21603,21580,21478,18103,18033,18005,17110,14848,14800,14285,13848,12360,12258,12160,11829],
        [11768,9123,8128,6308,6208,5543,4618,3915,3690,2330,1063,1044,813,338]] : List (List ℕ)).flatten),
     (720896,([[32741,29871,29308,29148,27716,25902,25507,25256,24621,19396,19071,17537,16768,14702,13453,11966,11487,9331,7797,4517,3451,3366,1246,1206],
        [567]] : List (List ℕ)).flatten),
     (688128,([[30755,30661,29719,28904,28126,26811,26034,24879,24006,22071,21959,18494,16425,14409,13724,13279,12730,11910,11014,10584,10084,8719,7815,7784],
        [7585,6289,5649,4414,3615,2710,2579,984,736,126]] : List (List ℕ)).flatten),
     (655360,([[32552,32162,32027,31497,29527,28499,28064,27427,27109,26602,26164,25932,25807,25342,24242,23959,22612,20802,19622,18239,16713,16328,14677,12807],
        [11618,10558,10547,3928,1699,1534,739,522]] : List (List ℕ)).flatten),
     (622592,([[30322,28832,27165,25972,25800,25080,24565,24475,24225,23460,20627,19465,19302,18405,17930,17727,16726,15612,15452,13921,13747,12267,11342,10132],
        [9355,8662,8420,6487,6295,5687,2967,2400,2222]] : List (List ℕ)).flatten),
     (589824,([[31559,31198,29833,29113,26908,26669,25865,25708,25543,24903,24205,20608,19400,18934,17835,17798,17233,13754,13020,12855,12639,12289,10028,9454],
        [8760,8308,5578,5415,4060,3093,2608,1019]] : List (List ℕ)).flatten),
     (557056,([[30052,28151,27671,26657,22946,22636,21901,21687,19461,16693,16601,14007,12286,12101,10773,7847,7581,5768,5066,4772,3876,3196,3101,3001],
        [1813]] : List (List ℕ)).flatten),
     (524288,([[32034,27575,26479,26199,25591,25289,24494,23640,23494,22595,22559,21799,20274,17774,13704,13469,13266,13189,11824,11780,9669,9284,8821,8574],
        [7719,7414,5839,3039,1506]] : List (List ℕ)).flatten),
     (491520,([[31328,30317,28679,28588,28527,28112,25608,24223,21839,21833,21217,21044,20519,19217,18357,18147,17822,16009,15547,14962,14849,13474,10047,9142],
        [9018,8109,7724,5914,4767,3342,1889,987,552]] : List (List ℕ)).flatten),
     (458752,([[29215,28885,27730,27521,27231,26810,25285,24640,21710,21662,21442,20485,19225,15106,15012,14400,12895,12152,11987,11732,11550,10952,10690,10277],
        [9965,8305,8235,7927,7092,6805,6786,2360]] : List (List ℕ)).flatten),
     (425984,([[30783,30718,30458,30395,29713,29433,26444,24823,23283,21855,21813,20675,20344,19863,19455,19413,19189,18733,13645,12688,12604,12528,11478,10854],
        [10525,5609,5555,4125,2704,1954,1293,93]] : List (List ℕ)).flatten),
     (393216,([[32136,27586,26582,25623,25202,23308,22752,20061,18906,18506,15531,15256,15118,15101,12633,11181,7996,6543,4651,4482,4461,3901,3631,117],
        [17]] : List (List ℕ)).flatten),
     (360448,([[31471,31254,29439,28959,26634,25339,24079,17996,16694,16629,15656,14804,12996,12219,11504,10395,10329,10266,10006,7431,6355,4441,4414,3934],
        [3696,1866,1504,1490,179]] : List (List ℕ)).flatten),
     (327680,([[31932,30497,30199,29684,27528,23392,23014,22747,18939,17374,17144,16332,14852,13832,10287,9672,6727,4592,4527,3802,3162,137]] : List (List ℕ)).flatten),
     (294912,([[32045,31862,30465,29065,28496,26805,26580,20761,20046,19235,18572,18531,16017,15490,11810,8835,8380,7225,7162,6515,5405,3282,3060,1832],
        [331,26]] : List (List ℕ)).flatten),
     (262144,([[32440,30638,30473,30253,30124,30009,28713,27748,26334,25370,24268,21990,20748,17909,16953,15675,15323,13723,13510,12750,11459,10678,10115,9583],
        [9165,8353,8288,4920,3810,3528,2648,429]] : List (List ℕ)).flatten),
     (229376,([[32431,32418,31361,30818,29551,29473,28141,26971,26601,25963,22901,22186,21526,21388,20258,19386,18348,16411,14081,7581,7263,4526,3888,2741],
        [1158]] : List (List ℕ)).flatten),
     (196608,([[32695,31889,31169,30111,29671,29115,29055,28534,27689,27169,27141,26454,24154,23916,23879,21900,21786,21484,20991,18824,18596,17644,17400,17229],
        [17026,16669,15579,14579,14436,14369,13234,12619,10460,10176,7536,6379,4729,1436]] : List (List ℕ)).flatten),
     (163840,([[29864,27789,27607,26553,25987,20292,20177,18702,18562,18038,16722,15854,14698,13667,13572,13488,13277,11434,11352,7037,6667,6113,5962,5939],
        [5182,4699,3342,2917,2652]] : List (List ℕ)).flatten),
     (131072,([[32605,31475,29742,29217,29110,26830,25885,23355,22700,21781,19425,18521,18437,17577,14080,13996,13650,12442,11547,11070,11031,9275,7916,7501],
        [5981,5422,4270,4221,3885,2197,185]] : List (List ℕ)).flatten),
     (98304,([[32030,30128,29083,27410,26839,19489,17798,16429,16303,15953,13339,12768,11795,10948,9875,5818,2415,2035,305,50]] : List (List ℕ)).flatten),
     (65536,([[31053,29728,28716,28181,25957,25712,24151,22853,20411,19146,17996,13246,9476,7058,5931,4377,2521,76]] : List (List ℕ)).flatten),
     (32768,([[30039,26826,26239,24594,21304,20554,17794,17549,14689,14119,12061,11356,6894,5539]] : List (List ℕ)).flatten),
     (0,([[31949,27247,27002,25512,24592]] : List (List ℕ)).flatten)],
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
    [3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547]] : List (List ℕ)).flatten,
    ([
    [1,2,3,4,6,7,8,9,11,13,14,16,17,18,21,22,24,27,28,29,31,32,37,38],
    [39,41,42,43,44,46,48,51,52,57,58,59,63,64,66,69,71,73,74,76,77,79,81,83],
    [84,86,92,93,94,97,98,99,102,106,107,108,109,112,113,116,119,123,126,128,132,134,136,137],
    [139,142,143,146,147,151,154,156,157,158,161,162,163,168,169,171,174,176,181,182,183,184,191,193],
    [196,197,198,202,203,204,209,212,213,214,216,217,219,226,227,228,234,237,238,239,241,246,247,248],
    [249,251,253,258,259,261,263,266,267,268,269,272,277,282,284,286,288,297,301,303,307,311,312,314],
    [316,317,318,321,324,328,329,332,333,337,339,343,344,346,347,349,351,354,356,358,367,368,372,373],
    [377,378,382,384,388,389,391,392,396,398,399,401,402,403,406,407,409,412,421,423,424,429,431,434],
    [436,438,442,443,447,448,449,451,454,456,458,462,464,466,469,472,473,476,479,482,483,484,487,489],
    [492,493,494,499,501,503,506,513,514,519,522,527,531,533,534,536,541,542,549,553,554,557,559,561],
    [564,567,568,574,576,577,581,587,588,589,592,596,598]] : List (List ℕ)).flatten,?_⟩
  decide +kernel

/-- Two summands have fixed small upper bounds on this interval. -/
theorem initial (n : ℕ) (hn : 6 ≤ n) (hu : n ≤ 2097152) :
    ∃ x y z : ℕ, x ≤ 149408 ∧ z ≤ 10413 ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z=n ∧
      (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*x-5).Prime ∧ (6*x+5).Prime ∧
      (6*y-1).Prime ∧ (6*y-5).Prime ∧ (6*y+5).Prime ∧ (6*(x+y)+5).Prime ∧
      (6*z-1).Prime ∧ (6*z-5).Prime ∧ (6*z+5).Prime := by
  obtain ⟨X,L,H,D,E,h⟩ := certificate
  let start := fun p : ℕ => if p%6=1 then (5*p-5)/6 else (p-5)/6
  let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
    (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (2097153/p)+1)) <<< start p
  let C := D.foldr (fun p v => mask p ||| v) 0
  let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
  let Z := ((0,L)::H).foldr (fun w v => (orL w.2 1 <<< w.1) ||| v) 0
  let J := (2^2097153-1 : ℕ)
  let P := orL E 1 ||| (J ^^^ (C &&& J))
  let S := orL L (orL X Z &&& P)
  let I := ((2^2097147 - 1) <<< 6 : ℕ)
  obtain ⟨hv,hw,hl,he,hd,hs⟩ := h
  have good (w : ℕ × List ℕ) (hw : w ∈ (0,L)::H) (t : ℕ) (ht : t ∈ w.2) :
      let a := w.1+t
      0 < a ∧ (6*a-1).Prime ∧ (6*a-5).Prime ∧ (6*a+5).Prime := by
    have ht := List.all_eq_true.mp (List.all_eq_true.mp hv w hw) t ht
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨ha,h₁⟩,h₂⟩,h₃⟩ := ht
    exact ⟨ha,check_prime _ h₁,check_prime _ h₂,check_prime _ h₃⟩
  have small (a : ℕ) (ha : a ∈ L) : a ≤ 10413 :=
    of_decide_eq_true (List.all_eq_true.mp hl a ha)
  have hi : I.testBit n = true := by
    unfold I
    rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq]
    omega
  change I &&& S = I at hs
  have hh := congrArg (fun t : ℕ => t.testBit n) hs
  change (I &&& S).testBit n = I.testBit n at hh
  rw [Nat.testBit_and,hi,Bool.true_and] at hh
  obtain ⟨z,hz,hzn,hb⟩ := extract (orL X Z &&& P) n L hh
  rw [Nat.testBit_and,Bool.and_eq_true] at hb
  obtain ⟨x,hx,hxn,hb'⟩ := extract Z (n-z) X hb.1
  obtain ⟨w,hw',t,ht,heq⟩ := extract_block ((0,L)::H) (n-z-x) hb'
  let y := w.1+t
  change y=n-z-x at heq
  have hsum : n-z = x+y := by omega
  have hx' := List.all_eq_true.mp hw x hx
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hx'
  obtain ⟨⟨⟨⟨⟨hx₀,hx₁⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hx'
  obtain ⟨hy₀,hy₁,hy₂,hy₃⟩ := good w hw' t ht
  have hgz : 0 < z ∧ (6*z-1).Prime ∧ (6*z-5).Prime ∧ (6*z+5).Prime := by
    simpa only [Nat.zero_add] using good (0,L) (by simp) z hz
  obtain ⟨hz₀,hz'⟩ := hgz
  have hprime : (6*(n-z)+5).Prime := by
    have hp := hb.2
    unfold P at hp
    rw [Nat.testBit_or,Bool.or_eq_true] at hp
    rcases hp with hp|hp
    · obtain ⟨s,hs,hle,hb⟩ := extract 1 (n-z) E hp
      rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at hb
      rw [show n-z=s by omega]
      exact check_prime _ (List.all_eq_true.mp he s hs)
    apply surviving_prime D _ (by omega) hd
    change C.testBit (n-z) = false
    have hj : J.testBit (n-z) = true := by
      rw [show J=2^2097153-1 by rfl,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      omega
    rw [Nat.testBit_xor,Nat.testBit_and,hj] at hp
    simpa using hp
  rw [hsum] at hprime
  exact ⟨x,y,z,hx₁,small z hz,hx₀,hy₀,hz₀,by omega,check_prime _ h₁,check_prime _ h₂,
    check_prime _ h₃,check_prime _ h₄,hy₁,hy₂,hy₃,hprime,hz'⟩


lemma avoid5 (m : ℕ) :
    (let F := fun x : ZMod 5 => (6*x-1)*(6*x-5)*(6*x+5)
    ∃ x : ZMod 5, F x * (6*x+1) * F (m-x) ≠ 0) ↔ m%5 ≠ 3 := by
  have h : ∀ t : ZMod 5,
      (let F := fun x : ZMod 5 => (6*x-1)*(6*x-5)*(6*x+5)
       ∃ x : ZMod 5, F x * (6*x+1) * F (t-x) ≠ 0) ↔ t.val ≠ 3 := by decide +kernel
  simpa only [ZMod.val_natCast] using h m

lemma avoid7 (m : ℕ) :
    (let F := fun x : ZMod 7 => (6*x-1)*(6*x-5)*(6*x+5)
    ∃ x : ZMod 7, F x * (6*x+1) * F (m-x) ≠ 0) ↔ m%7 ≠ 2 := by
  have h : ∀ t : ZMod 7,
      (let F := fun x : ZMod 7 => (6*x-1)*(6*x-5)*(6*x+5)
       ∃ x : ZMod 7, F x * (6*x+1) * F (t-x) ≠ 0) ↔ t.val ≠ 2 := by decide +kernel
  simpa only [ZMod.val_natCast] using h m

/-- The only local obstructions to the seven forms in the binary
sumset are one class each at 5 and 7. Avoidance concerns divisibility,
so does not include exceptional prime values equal to the modulus. -/
theorem local_pair (m : ℕ) :
    (∀ r : ℕ, r.Prime →
      let F := fun x : ZMod r => (6*x-1)*(6*x-5)*(6*x+5)
      ∃ x : ZMod r, F x * (6*x+1) * F (m-x) ≠ 0) ↔ m%5 ≠ 3 ∧ m%7 ≠ 2 := by
  constructor
  · intro h
    exact ⟨(avoid5 m).mp (h 5 (by decide)), (avoid7 m).mp (h 7 (by decide))⟩
  rintro ⟨h5,h7⟩ r hr
  by_cases hs : r ≤ 7
  · have hh : r=2 ∨ r=3 ∨ r=5 ∨ r=7 := by
      interval_cases r <;> first | decide | exact absurd hr (by decide)
    rcases hh with h|h|h|h <;> subst r
    · have h : ∀ t : ZMod 2,
        let F := fun x : ZMod 2 => (6*x-1)*(6*x-5)*(6*x+5)
        ∃ x : ZMod 2, F x * (6*x+1) * F (t-x) ≠ 0 := by decide +kernel
      exact h m
    · have h : ∀ t : ZMod 3,
        let F := fun x : ZMod 3 => (6*x-1)*(6*x-5)*(6*x+5)
        ∃ x : ZMod 3, F x * (6*x+1) * F (t-x) ≠ 0 := by decide +kernel
      exact h m
    · exact (avoid5 m).mpr h5
    exact (avoid7 m).mpr h7
  intro F
  have : Fact r.Prime := ⟨hr⟩
  have h6 : (6:ZMod r) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod r) (n:=6)]
    intro he
    have := Nat.le_of_dvd (by decide : 0 < 6) ((ZMod.natCast_eq_zero_iff _ _).mp he)
    omega
  let B : Finset (ZMod r) := {1/6,5/6,-5/6}
  let C := B.image (fun x : ZMod r => m-x)
  have hB : B.card ≤ 3 := by
    unfold B
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  have hU : (insert (-1/6) (B ∪ C)).card < (univ : Finset (ZMod r)).card := by
    have hc : C.card ≤ B.card := card_image_le
    rw [card_univ,ZMod.card]
    apply lt_of_le_of_lt (card_insert_le _ _)
    have := card_union_le B C
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hU
  have hb (a : ZMod r) (ha : F a=0) : a ∈ B := by
    simp only [F,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at ha
    simp only [B,mem_insert,mem_singleton,eq_div_iff h6]
    rw [mul_comm a 6]
    tauto
  refine ⟨x,fun h => hx (mem_insert.mpr ?_)⟩
  simp only [mul_eq_zero] at h
  rcases h with (h|h)|h
  · exact Or.inr (mem_union.mpr (Or.inl (hb x h)))
  · rw [eq_div_iff h6,mul_comm x 6]
    exact Or.inl (add_eq_zero_iff_eq_neg.mp h)
  exact Or.inr (mem_union.mpr (Or.inr (mem_image.mpr ⟨_,hb _ h,sub_sub_cancel _ _⟩)))

/-- An interval contains at least one witness per complete CRT period. -/
lemma crt_count (N : ℕ) (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime)
    (R : ∀ r : ℕ, ZMod r → Prop)
    (hR : ∀ r ∈ S, ∃ a, R r a)
    (P : Set ℕ) (hf : P.Finite)
    (incl : ∀ a : ℕ, 1 ≤ a → a ≤ N → (∀ r ∈ S, R r a) → a ∈ P) :
    N / (∏ r ∈ S, r) ≤ P.ncard := by
  let M := ∏ r ∈ S, r
  have hpos : 0 < M := prod_pos fun r hr => (hS r hr).pos
  have hl : ∀ r ∈ S, ∃ t : ℕ, R r (t+1) := by
    intro r hr
    have : Fact r.Prime := ⟨hS r hr⟩
    obtain ⟨x,hx⟩ := hR r hr
    refine ⟨(x-1).val,?_⟩
    rwa [ZMod.natCast_zmod_val,sub_add_cancel]
  choose! t ht using hl
  have hp : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hr _ hs h => (Nat.coprime_primes (hS _ hr) (hS _ hs)).mpr h
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset t id S (fun _ hr => (hS _ hr).ne_zero) hp
  let f := fun i : ℕ => M*i + u%M + 1
  change N/M ≤ P.ncard
  have hcard : N/M = (↑(range (N/M)) : Set ℕ).ncard := by
    rw [Set.ncard_coe_finset,card_range]
  rw [hcard]
  apply Set.ncard_le_ncard_of_injOn f _ _ hf
  · intro i hi
    have hi' : i+1 ≤ N/M := mem_range.mp hi
    have hk := (Nat.mul_le_mul_left M hi').trans (Nat.mul_div_le N M)
    rw [mul_add,mul_one] at hk
    have := Nat.mod_lt u hpos
    have ha : 1 ≤ f i := by unfold f; omega
    have hb : f i ≤ N := by unfold f; omega
    apply incl _ ha hb
    intro r hr
    have hd : r ∣ M := dvd_prod_of_mem id hr
    have h₁ : M*i+u%M ≡ u [MOD M] := by
      change (M*i+u%M)%M=u%M
      rw [Nat.mul_add_mod,Nat.mod_mod]
    have h₂ : M*i+u%M ≡ t r [MOD r] := (h₁.of_dvd hd).trans (hu r hr)
    have h₃ : (f i : ZMod r) = (t r:ZMod r)+1 := by
      unfold f
      rw [Nat.cast_add,Nat.cast_one,(ZMod.natCast_eq_natCast_iff _ _ _).mpr h₂]
    rw [h₃]
    exact ht r hr
  intro i _ j _ h
  unfold f at h
  exact Nat.eq_of_mul_eq_mul_left hpos (by omega)

lemma cast_three (a r : ℕ) (h : 1 ≤ a) :
    (((6*a-1)*(6*a-5)*(6*a+5) : ℕ) : ZMod r) =
    (6*(a:ZMod r)-1)*(6*(a:ZMod r)-5)*(6*(a:ZMod r)+5) := by
  simp only [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 6*a),Nat.cast_add,
    Nat.cast_sub (by omega : 5 ≤ 6*a),Nat.cast_ofNat,Nat.cast_one]

/-- Lower bound on ordered positive splits avoiding S on the seven forms. -/
theorem binary_sieve (n : ℕ) (h5 : n%5 ≠ 3) (h7 : n%7 ≠ 2)
    (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) :
    let M := ∏ r ∈ S, r
    let G := fun a : ℕ => (6*a-1)*(6*a-5)*(6*a+5)
    let P := {a : ℕ | 1 ≤ a ∧ a+1 ≤ n ∧ ∀ r ∈ S, ¬r ∣ G a * (6*a+1) * G (n-a)}
    (n-1)/M ≤ P.ncard := by
  intro M G P
  let R := fun (r : ℕ) (x : ZMod r) =>
    let F := fun t : ZMod r => (6*t-1)*(6*t-5)*(6*t+5)
    F x * (6*x+1) * F (n-x) ≠ 0
  have hf : P.Finite := (Set.finite_Iic n).subset fun _ h => by
    have := h.2.1
    exact show _ ≤ n by omega
  apply crt_count (n-1) S hS R (fun r hr => (local_pair n).mpr ⟨h5,h7⟩ r (hS r hr)) P hf
  intro a ha hb ht
  refine ⟨ha,by omega,?_⟩
  intro r hr
  unfold G
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_mul,cast_three _ r ha,
    cast_three _ r (by omega),Nat.cast_sub (by omega : a ≤ n),
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  exact ht r hr


/-- For every n, z can avoid the four forbidden roots while the
complement n-z avoids both obstructions from local_pair. -/
lemma local_z (n r : ℕ) (hr : r.Prime) :
    ∃ z : ZMod r, (6*z-1)*(6*z-5)*(6*z+5)*(6*(n-z)+5) ≠ 0 ∧
      (r = 5 → ((n:ZMod r)-z).val ≠ 3) ∧ (r = 7 → ((n:ZMod r)-z).val ≠ 2) := by
  by_cases hs : r ≤ 7
  · have hh : r=2 ∨ r=3 ∨ r=5 ∨ r=7 := by
      interval_cases r <;> first | decide | exact absurd hr (by decide)
    rcases hh with h|h|h|h <;> subst r
    · have h : ∀ t : ZMod 2, ∃ z : ZMod 2,
        (6*z-1)*(6*z-5)*(6*z+5)*(6*(t-z)+5) ≠ 0 ∧
        (2 = 5 → (t-z).val ≠ 3) ∧ (2 = 7 → (t-z).val ≠ 2) := by decide +kernel
      exact h n
    · have h : ∀ t : ZMod 3, ∃ z : ZMod 3,
        (6*z-1)*(6*z-5)*(6*z+5)*(6*(t-z)+5) ≠ 0 ∧
        (3 = 5 → (t-z).val ≠ 3) ∧ (3 = 7 → (t-z).val ≠ 2) := by decide +kernel
      exact h n
    · have h : ∀ t : ZMod 5, ∃ z : ZMod 5,
        (6*z-1)*(6*z-5)*(6*z+5)*(6*(t-z)+5) ≠ 0 ∧
        (5 = 5 → (t-z).val ≠ 3) ∧ (5 = 7 → (t-z).val ≠ 2) := by decide +kernel
      exact h n
    · have h : ∀ t : ZMod 7, ∃ z : ZMod 7,
        (6*z-1)*(6*z-5)*(6*z+5)*(6*(t-z)+5) ≠ 0 ∧
        (7 = 5 → (t-z).val ≠ 3) ∧ (7 = 7 → (t-z).val ≠ 2) := by decide +kernel
      exact h n
  have : Fact r.Prime := ⟨hr⟩
  have small (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 7) : (a:ZMod r) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have h5 : (5:ZMod r) ≠ 0 := small 5 (by decide) (by decide)
  have h6 : (6:ZMod r) ≠ 0 := small 6 (by decide) (by decide)
  by_cases hn : 6*(n:ZMod r)+5 = 0
  · have h2 : (2:ZMod r) ≠ 0 := small 2 (by decide) (by decide)
    have h4 : (4:ZMod r) ≠ 0 := small 4 (by decide) (by decide)
    let z : ZMod r := -1/6
    have hz : 6*z = -1 := by rw [mul_comm]; exact (eq_div_iff h6).mp rfl
    refine ⟨z,?_,by omega,by omega⟩
    rw [mul_sub 6 (n:ZMod r) z,hz,show 6*(n:ZMod r)-(-1)+5=1 by linear_combination hn,
      show (-1:ZMod r)-1 = -2 by ring,show (-1:ZMod r)-5 = -6 by ring,
      show (-1:ZMod r)+5 = 4 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2)
      (neg_ne_zero.mpr h6)) h4) one_ne_zero
  refine ⟨0,?_,by omega,by omega⟩
  simp [h5,hn]

/-- For every n and every fixed finite sieve containing 5 and 7,
at least floor(floor(n/2)/M) choices of z each admit a full period
bound on the number of x. All eleven forms avoid the sieve primes.
This assertion of nondivisibility alone does not imply primality. -/
theorem eleven_sieve (n : ℕ) (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime)
    (s5 : 5 ∈ S) (s7 : 7 ∈ S) :
    let M := ∏ r ∈ S, r
    let G := fun a : ℕ => (6*a-1)*(6*a-5)*(6*a+5)
    let Q := fun j : ℕ => {x : ℕ | 1 ≤ x ∧ x+1 ≤ j ∧
      ∀ r ∈ S, ¬r ∣ G x * (6*x+1) * G (j-x)}
    let P := {z : ℕ | 1 ≤ z ∧ z ≤ n/2 ∧
      (∀ r ∈ S, ¬r ∣ G z * (6*(n-z)+5)) ∧ (n-z-1)/M ≤ (Q (n-z)).ncard}
    n/2/M ≤ P.ncard := by
  intro M G Q P
  let R := fun (r : ℕ) (z : ZMod r) =>
    (6*z-1)*(6*z-5)*(6*z+5)*(6*(n-z)+5) ≠ 0 ∧
      (r = 5 → ((n:ZMod r)-z).val ≠ 3) ∧ (r = 7 → ((n:ZMod r)-z).val ≠ 2)
  have hf : P.Finite := (Set.finite_Iic (n/2)).subset fun _ h => h.2.1
  apply crt_count (n/2) S hS R (fun r hr => local_z n r (hS r hr)) P hf
  intro z hz hzn ht
  have hle : z ≤ n := by omega
  refine ⟨hz,hzn,?_,?_⟩
  · intro r hr
    unfold G
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,cast_three _ r hz,
      Nat.cast_add,Nat.cast_mul,Nat.cast_sub hle,Nat.cast_ofNat,Nat.cast_ofNat]
    exact (ht r hr).1
  have h5 := (ht 5 s5).2.1 rfl
  have h7 := (ht 7 s7).2.2 rfl
  rw [← Nat.cast_sub hle,ZMod.val_natCast] at h5 h7
  exact binary_sieve (n-z) h5 h7 S hS

/-- One exceptional set controls all failures across a dyadic block.
Inject the failed choices z into the missing binary sums via n-z. -/
theorem first_choices {X n : ℕ} (hl : 2*X ≤ n) (hu : n < 4*X) :
    let A := {z : ℕ | z ≤ X ∧ 0 < z ∧ (6*z-1).Prime ∧ (6*z-5).Prime ∧
      (6*z+5).Prime ∧ (6*(n-z)+5).Prime ∧ (n-z)%5 ≠ 3 ∧ (n-z)%7 ≠ 2}
    let G := {j : ℕ | X ≤ j ∧ j < 4*X ∧ (6*j+5).Prime ∧ j%5 ≠ 3 ∧ j%7 ≠ 2 ∧
      ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*x-5).Prime ∧ (6*x+5).Prime ∧
      (6*y-1).Prime ∧ (6*y-5).Prime ∧ (6*y+5).Prime ∧ x+y=j}
    let W := {z ∈ A | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*x-5).Prime ∧ (6*x+5).Prime ∧
      (6*y-1).Prime ∧ (6*y-5).Prime ∧ (6*y+5).Prime ∧ x+y+z=n}
    A.ncard ≤ W.ncard + G.ncard := by
  intro A G W
  have hf : A.Finite := (Set.finite_Iic X).subset fun _ h => h.1
  have hg : G.Finite := (Set.finite_Iio (4*X)).subset fun _ h => h.2.1
  have hm : (A \ W).ncard ≤ G.ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun z => n-z) _ _ hg
    · rintro z ⟨hz,hw⟩
      have hz' : z ≤ X := hz.1
      obtain ⟨hp,h5,h7⟩ := hz.2.2.2.2.2
      refine ⟨by omega,by omega,hp,h5,h7,?_⟩
      rintro ⟨x,y,hx,hy,a,b,c,d,e,f,g,h⟩
      exact hw ⟨hz,x,y,hx,hy,a,b,c,d,e,f,g,by omega⟩
    intro a ha b hb h
    have ha' : a ≤ X := ha.1.1
    have hb' : b ≤ X := hb.1.1
    change n-a=n-b at h
    omega
  have := Set.ncard_sdiff_add_ncard_of_subset (show W ⊆ A from fun _ h => h.1) hf
  omega

/-- Count the eligible choices of z with four prime values. -/
def H1 : Prop :=
  ∀ k : ℕ, 20 ≤ k → ∀ n : ℕ, 2*2^k ≤ n → n < 4*2^k →
    let X := 2^k
    let A := {z : ℕ | z ≤ X ∧ 0 < z ∧ (6*z-1).Prime ∧ (6*z-5).Prime ∧
      (6*z+5).Prime ∧ (6*(n-z)+5).Prime ∧ (n-z)%5 ≠ 3 ∧ (n-z)%7 ≠ 2}
    X.sqrt/4 ≤ A.ncard

/-- Bound exceptions to the binary sumset after imposing the exact
local conditions for the seven forms. -/
def H2 : Prop :=
  ∀ k : ℕ, 20 ≤ k →
    let X := 2^k
    let G := {j : ℕ | X ≤ j ∧ j < 4*X ∧ (6*j+5).Prime ∧ j%5 ≠ 3 ∧ j%7 ≠ 2 ∧
      ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*x-5).Prime ∧ (6*x+5).Prime ∧
      (6*y-1).Prime ∧ (6*y-5).Prime ∧ (6*y+5).Prime ∧ x+y=j}
    G.ncard ≤ X.sqrt/5

theorem multiplicity (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 20 ≤ k)
    (n : ℕ) (hl : 2*2^k ≤ n) (hu : n < 4*2^k) :
    let X := 2^k
    let A := {z : ℕ | z ≤ X ∧ 0 < z ∧ (6*z-1).Prime ∧ (6*z-5).Prime ∧
      (6*z+5).Prime ∧ (6*(n-z)+5).Prime ∧ (n-z)%5 ≠ 3 ∧ (n-z)%7 ≠ 2}
    let W := {z ∈ A | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*x-5).Prime ∧ (6*x+5).Prime ∧
      (6*y-1).Prime ∧ (6*y-5).Prime ∧ (6*y+5).Prime ∧ x+y+z=n}
    X.sqrt/20 ≤ W.ncard := by
  intro X A W
  let G := {j : ℕ | X ≤ j ∧ j < 4*X ∧ (6*j+5).Prime ∧ j%5 ≠ 3 ∧ j%7 ≠ 2 ∧
      ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*x-5).Prime ∧ (6*x+5).Prime ∧
      (6*y-1).Prime ∧ (6*y-5).Prime ∧ (6*y+5).Prime ∧ x+y=j}
  have ha : X.sqrt/4 ≤ A.ncard := h₁ k hk n hl hu
  have hg : G.ncard ≤ X.sqrt/5 := h₂ k hk
  have hh : A.ncard ≤ W.ncard + G.ncard := first_choices hl hu
  omega

theorem main : H1 → H2 → OMA.R_oeis_a230194_R1.H2 := by
  intro h₁ h₂ n hn _
  by_cases h : n ≤ 2097152
  · obtain ⟨x,y,z,_,_,ht⟩ := initial n (by omega) h
    exact ⟨x,y,z,ht⟩
  have ht : 21 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
    (show 2^21 ≤ n by omega)
  let k := Nat.log 2 n - 1
  let X := 2^k
  have hk : 20 ≤ k := by unfold k; omega
  have heq : Nat.log 2 n = k+1 := by unfold k; omega
  have hl := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [heq,pow_succ] at hl
  rw [heq,pow_succ,pow_succ] at hu
  let A := {z : ℕ | z ≤ X ∧ 0 < z ∧ (6*z-1).Prime ∧ (6*z-5).Prime ∧
      (6*z+5).Prime ∧ (6*(n-z)+5).Prime ∧ (n-z)%5 ≠ 3 ∧ (n-z)%7 ≠ 2}
  let W := {z ∈ A | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*x-5).Prime ∧ (6*x+5).Prime ∧
      (6*y-1).Prime ∧ (6*y-5).Prime ∧ (6*y+5).Prime ∧ x+y+z=n}
  have hc : X.sqrt/20 ≤ W.ncard := multiplicity h₁ h₂ k hk n (by omega) (by omega)
  have hp : 20 ≤ X.sqrt := Nat.le_sqrt.mpr
    ((show 20*20 ≤ 2^20 by decide).trans (Nat.pow_le_pow_right (by decide) hk))
  obtain ⟨z,hz,x,y,hx,hy,a,b,c,d,e,f,g,hs⟩ := Set.nonempty_of_ncard_ne_zero
    (show W.ncard ≠ 0 by omega)
  obtain ⟨_,hz',i,j,k',hp,_⟩ := hz
  rw [show n-z=x+y by omega] at hp
  exact ⟨x,y,z,hx,hy,hz',hs,a,b,c,d,e,f,g,hp,i,j,k'⟩

end OMA.R_oeis_a230194_R1_H2_R2
