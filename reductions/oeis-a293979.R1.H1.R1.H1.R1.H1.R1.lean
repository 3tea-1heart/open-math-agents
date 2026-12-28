import OMAReductions.R_oeis_a293979_R1_H1_R1_H1_R1

-- Reduction oeis-a293979.R1.H1.R1.H1.R1.H1.R1 of step oeis-a293979.R1.H1.R1.H1.R1.H1
-- Credit: @Rahpaka

/-!
The orbit from 185 starts at index 2 of M. F. Hasler's table
https://oeis.org/A293979/b293979.txt. Indices below start at 185.
We check the first 122 steps, the 198 steps between the two long
excursions, the final 476 steps to 13, and a full period of 30.
The two excursions themselves are still hypotheses.

The row format is (odd state, next three primes, number of halvings).
A backwards fold checks both the junctions and the exact iteration count.
The factorial sieve and gap argument adapt @ErwinTxp's parent reduction.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389890
namespace OMA.R_oeis_a293979_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a293979

/-- First long excursion, from index 122 to 13688. -/
def H1 : Prop := primeLatz^[13566] 1677013 = 209645

/-- Second long excursion, from index 13886 to 15703. -/
def H2 : Prop := primeLatz^[1817] 1731995 = 433033

lemma join {x y z i j : ℕ} (h : primeLatz^[i] x = y) (g : primeLatz^[j] y = z) :
    primeLatz^[i+j] x = z := by
  rw [Nat.add_comm, Function.iterate_add_apply, h, g]

lemma halve (y a : ℕ) : primeLatz^[a] (y * 2^a) = y := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, Function.iterate_succ_apply, primeLatz,
      if_pos (by omega), Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact ih

/-- A blocked factorial keeps recursion depth small even for a large sieve. -/
lemma blocks (b : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 1
      (fun i p => p * (i*256+1).ascFactorial 256) b = (b*256).factorial := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (Nat.rec (motive := fun _ => ℕ) 1
      (fun i p => p * (i*256+1).ascFactorial 256) b) *
        (b*256+1).ascFactorial 256 = _
    rw [ih, Nat.factorial_mul_ascFactorial, Nat.succ_mul]

lemma sieve (D P : ℕ) (he : P = D.factorial) (x : ℕ) (hu : x ≤ D^2) :
    (if x ≤ D then decide x.Prime else Nat.gcd x P == 1) = true ↔ x.Prime := by
  subst P
  split
  · exact decide_eq_true_iff
  · rename_i hx
    rw [beq_iff_eq]
    change x.Coprime D.factorial ↔ x.Prime
    have h : x ≠ 1 := by
      rintro rfl
      have : D = 0 := by omega
      subst D
      norm_num at hu
    rw [Nat.coprime_factorial_iff h]
    constructor
    · intro hm
      by_contra hn
      exact (not_lt.mpr ((Nat.minFac_sq_le_self (by omega) hn).trans hu))
        (Nat.pow_lt_pow_left hm (by decide : (2 : ℕ) ≠ 0))
    · intro hp
      rw [hp.minFac_eq]
      omega

lemma gap (D : ℕ) (test : ℕ → Bool) (spec : ∀ x ≤ D^2, test x = true ↔ x.Prime)
    (x p : ℕ) (h : x < p ∧ p ≤ D^2 ∧ test p = true ∧
      (List.range (p-x-1)).all (fun i => !test (x+1+i)) = true) :
    nextPrime x = p := by
  obtain ⟨hxp, hp, ht, hall⟩ := h
  apply (Nat.find_eq_iff _).mpr
  refine ⟨⟨hxp, (spec p hp).mp ht⟩, ?_⟩
  rintro m hm ⟨hx, hpr⟩
  have he := List.all_eq_true.mp hall (m-x-1) (List.mem_range.mpr (by omega))
  rw [show x+1+(m-x-1) = m by omega, (spec m (by omega)).mpr hpr] at he
  contradiction

/-- A successful fold certifies a segment with no unverified intermediate steps.
A failed row returns a zero start which propagates back to the first row. -/
lemma chain (D : ℕ) (test : ℕ → Bool) (spec : ∀ x ≤ D^2, test x = true ↔ x.Prime)
    (T : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (x y k : ℕ) (hx : x ≠ 0)
    (check :
      let ok := fun u v : ℕ => u < v ∧ v ≤ D^2 ∧ test v = true ∧
        (List.range (v-u-1)).all (fun i => !test (u+1+i)) = true
      T.foldr (fun (n,p,q,r,a) (z : ℕ × ℕ) =>
        if z.1 ≠ 0 ∧ n % 2 = 1 ∧ ok n p ∧ ok p q ∧ ok q r ∧
            n+p+q+r = z.1 * 2^a then (n, a+1+z.2) else (0,0)) (y,0) = (x,k)) :
    primeLatz^[k] x = y := by
  let ok := fun u v : ℕ => u < v ∧ v ≤ D^2 ∧ test v = true ∧
    (List.range (v-u-1)).all (fun i => !test (u+1+i)) = true
  let step := fun (n,p,q,r,a) (z : ℕ × ℕ) =>
    if z.1 ≠ 0 ∧ n % 2 = 1 ∧ ok n p ∧ ok p q ∧ ok q r ∧
        n+p+q+r = z.1 * 2^a then (n, a+1+z.2) else (0,0)
  change T.foldr step (y,0) = (x,k) at check
  induction T generalizing x k with
  | nil =>
    have : (y,0) = (x,k) := check
    cases this
    rfl
  | cons t ts ih =>
    obtain ⟨n,p,q,r,a⟩ := t
    rw [List.foldr_cons] at check
    generalize hz : ts.foldr step (y,0) = z at check
    obtain ⟨w,j⟩ := z
    dsimp only [step] at check
    split at check
    · rename_i h
      obtain ⟨hw, ho, hp, hq, hr, he⟩ := h
      obtain ⟨ex, ek⟩ := Prod.mk.inj check
      subst x k
      refine join (i := a+1) (y := w) ?_ (ih w j hw hz)
      rw [Function.iterate_succ_apply, primeLatz, if_neg (by omega),
        gap D test spec n p hp, gap D test spec p q hq, gap D test spec q r hr, he]
      exact halve w a
    · cases check
      contradiction

lemma checked (b : ℕ) (T : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (x y k : ℕ) (hx : x ≠ 0)
    (check :
      let D := b * 256
      let P := Nat.rec (motive := fun _ => ℕ) 1
        (fun i p => p * (i*256+1).ascFactorial 256) b
      let test := fun z : ℕ => if z ≤ D then decide z.Prime else Nat.gcd z P == 1
      let ok := fun u v : ℕ => u < v ∧ v ≤ D^2 ∧ test v = true ∧
        (List.range (v-u-1)).all (fun i => !test (u+1+i)) = true
      T.foldr (fun (n,p,q,r,a) (z : ℕ × ℕ) =>
        if z.1 ≠ 0 ∧ n % 2 = 1 ∧ ok n p ∧ ok p q ∧ ok q r ∧
            n+p+q+r = z.1 * 2^a then (n, a+1+z.2) else (0,0)) (y,0) = (x,k)) :
    primeLatz^[k] x = y :=
  chain (b*256) (fun z => if z ≤ b*256 then decide z.Prime else
    Nat.gcd z (Nat.rec (motive := fun _ => ℕ) 1
      (fun i p => p * (i*256+1).ascFactorial 256) b) == 1) (sieve _ _ (blocks b)) T x y k hx check

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section1_1 : primeLatz^[46] 185 = 52215 := by
  refine checked 1
    [(185,191,193,197,1),
     (383,389,397,401,1),
     (785,787,797,809,1),
     (1589,1597,1601,1607,1),
     (3197,3203,3209,3217,1),
     (6413,6421,6427,6449,1),
     (12855,12889,12893,12899,4),
     (3221,3229,3251,3253,1),
     (6477,6481,6491,6521,1),
     (12985,13001,13003,13007,2),
     (12999,13001,13003,13007,1),
     (26005,26017,26021,26029,3),
     (13009,13033,13037,13043,1),
     (26061,26083,26099,26107,1),
     (52175,52177,52181,52183,2),
     (52179,52181,52183,52189,2),
     (52183,52189,52201,52223,2),
     (52199,52201,52223,52237,2)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section1_2 : primeLatz^[49] 52215 = 1676905 := by
  refine checked 8
    [(52215,52223,52237,52249,2),
     (52231,52237,52249,52253,1),
     (104485,104491,104513,104527,5),
     (13063,13093,13099,13103,1),
     (26179,26183,26189,26203,1),
     (52377,52379,52387,52391,1),
     (104767,104773,104779,104789,2),
     (104777,104779,104789,104801,1),
     (209573,209579,209581,209597,1),
     (419165,419171,419183,419189,2),
     (419177,419183,419189,419191,2),
     (419185,419189,419191,419201,1),
     (838383,838391,838393,838399,1),
     (1676783,1676813,1676827,1676833,3),
     (838407,838421,838429,838441,1),
     (1676849,1676869,1676879,1676887,2),
     (1676871,1676879,1676887,1676891,3),
     (838441,838447,838459,838463,1)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section1_3 : primeLatz^[27] 1676905 = 1677013 := by
  refine checked 24
    [(1676905,1676911,1676923,1676947,1),
     (3353843,3353851,3353869,3353881,2),
     (3353861,3353869,3353881,3353891,1),
     (6707751,6707783,6707801,6707803,1),
     (13415569,13415581,13415599,13415617,1),
     (26831183,26831239,26831251,26831263,3),
     (13415617,13415627,13415629,13415659,2),
     (13415633,13415659,13415681,13415683,6),
     (838479,838483,838517,838547,1)]
    _ _ _ (by decide) (by decide +kernel)

theorem start : primeLatz^[122] 185 = 1677013 := by
  have run := (join section1_1 (join section1_2 section1_3))
  simp only [Nat.reduceAdd] at run
  exact run

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section2_1 : primeLatz^[60] 209645 = 3347 := by
  refine checked 8
    [(209645,209647,209659,209669,2),
     (209655,209659,209669,209687,1),
     (419335,419351,419383,419401,1),
     (838735,838751,838757,838769,2),
     (838753,838757,838769,838771,1),
     (1677525,1677527,1677539,1677569,4),
     (419385,419401,419417,419423,1),
     (838813,838837,838853,838889,8),
     (13107,13109,13121,13127,4),
     (3279,3299,3301,3307,1),
     (6593,6599,6607,6619,1),
     (13209,13217,13219,13229,1),
     (26437,26449,26459,26479,5),
     (3307,3313,3319,3323,1),
     (6631,6637,6653,6659,2),
     (6645,6653,6659,6661,1),
     (13309,13313,13327,13331,5),
     (1665,1667,1669,1693,1)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section2_2 : primeLatz^[47] 3347 = 432825 := by
  refine checked 4
    [(3347,3359,3361,3371,1),
     (6719,6733,6737,6761,1),
     (13475,13477,13487,13499,1),
     (26969,26981,26987,26993,1),
     (53965,53987,53993,54001,1),
     (107973,107981,107999,108007,3),
     (53995,54001,54011,54013,2),
     (54005,54011,54013,54037,1),
     (108033,108037,108041,108061,2),
     (108043,108061,108079,108089,4),
     (27017,27031,27043,27059,1),
     (54075,54083,54091,54101,1),
     (108175,108179,108187,108191,2),
     (108183,108187,108191,108193,1),
     (216377,216379,216397,216401,1),
     (432777,432781,432793,432797,2),
     (432787,432793,432797,432799,3),
     (216397,216401,216421,216431,1)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section2_3 : primeLatz^[53] 432825 = 865797 := by
  refine checked 24
    [(432825,432833,432847,432857,1),
     (865681,865687,865717,865721,1),
     (1731403,1731407,1731421,1731437,2),
     (1731417,1731421,1731437,1731449,2),
     (1731431,1731437,1731449,1731479,2),
     (1731449,1731479,1731491,1731493,3),
     (865739,865741,865747,865751,1),
     (1731489,1731491,1731493,1731497,1),
     (3462985,3462989,3463001,3463027,1),
     (6926001,6926011,6926039,6926057,2),
     (6926027,6926039,6926057,6926081,2),
     (6926051,6926057,6926081,6926083,4),
     (1731517,1731539,1731551,1731559,1),
     (3463083,3463099,3463139,3463157,1),
     (6926239,6926251,6926261,6926291,1),
     (13852521,13852529,13852543,13852591,3),
     (6926273,6926291,6926321,6926347,4),
     (1731577,1731589,1731593,1731617,3)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section2_4 : primeLatz^[38] 865797 = 1731995 := by
  refine checked 8
    [(865797,865801,865807,865817,1),
     (1731611,1731617,1731643,1731659,1),
     (3463265,3463277,3463303,3463307,5),
     (432911,432923,432931,432959,2),
     (432931,432959,432961,432979,1),
     (865915,865933,865937,865957,1),
     (1731871,1731887,1731893,1731913,2),
     (1731891,1731893,1731913,1731929,1),
     (3463813,3463819,3463843,3463849,2),
     (3463831,3463843,3463849,3463861,3),
     (1731923,1731929,1731931,1731937,3),
     (865965,865979,865993,866003,2),
     (865985,865993,866003,866009,1)]
    _ _ _ (by decide) (by decide +kernel)

theorem middle : primeLatz^[198] 209645 = 1731995 := by
  have run := (join (join section2_1 section2_2) (join section2_3 section2_4))
  simp only [Nat.reduceAdd] at run
  exact run

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section3_1 : primeLatz^[50] 433033 = 6930525 := by
  refine checked 24
    [(433033,433049,433051,433061,1),
     (866097,866101,866119,866123,3),
     (433055,433061,433073,433079,2),
     (433067,433073,433079,433087,1),
     (866153,866161,866183,866197,1),
     (1732347,1732361,1732369,1732387,3),
     (866183,866197,866213,866221,1),
     (1732407,1732421,1732447,1732457,2),
     (1732433,1732447,1732457,1732463,3),
     (866225,866231,866279,866293,2),
     (866257,866279,866293,866309,1),
     (1732569,1732579,1732597,1732609,1),
     (3465177,3465179,3465199,3465233,2),
     (3465197,3465199,3465233,3465257,1),
     (6930443,6930461,6930463,6930481,3),
     (3465231,3465233,3465257,3465269,1),
     (6930495,6930499,6930503,6930527,3),
     (3465253,3465257,3465269,3465271,1)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section3_2 : primeLatz^[54] 6930525 = 6931545 := by
  refine checked 24
    [(6930525,6930527,6930529,6930541,1),
     (13861061,13861063,13861073,13861087,2),
     (13861071,13861073,13861087,13861109,2),
     (13861085,13861087,13861109,13861121,1),
     (27722201,27722203,27722207,27722221,7),
     (866319,866329,866353,866389,1),
     (1732695,1732697,1732723,1732727,1),
     (3465421,3465463,3465481,3465487,2),
     (3465463,3465481,3465487,3465491,1),
     (6930961,6930977,6931007,6931013,1),
     (13861979,13861993,13861997,13861999,5),
     (1732749,1732763,1732777,1732799,4),
     (433193,433201,433207,433229,1),
     (866415,866417,866431,866443,1),
     (1732853,1732859,1732867,1732873,2),
     (1732863,1732867,1732873,1732879,1),
     (3465741,3465743,3465793,3465797,1),
     (6931537,6931541,6931549,6931553,2)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section3_3 : primeLatz^[6] 6931545 = 55452535 := by
  refine checked 24
    [(6931545,6931549,6931553,6931559,1),
     (13863103,13863119,13863121,13863139,1),
     (27726241,27726253,27726277,27726299,1)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section3_4 : primeLatz^[41] 55452535 = 1732895 := by
  refine checked 168
    [(55452535,55452547,55452571,55452577,1),
     (110905115,110905117,110905129,110905141,1),
     (221810251,221810257,221810273,221810293,1),
     (443620537,443620553,443620603,443620649,1),
     (887241171,887241191,887241209,887241239,1),
     (1774482405,1774482427,1774482431,1774482461,2),
     (1774482431,1774482461,1774482511,1774482517,6),
     (110905155,110905159,110905183,110905189,1),
     (221810343,221810359,221810399,221810419,4),
     (55452595,55452601,55452619,55452637,2),
     (55452613,55452619,55452637,55452641,1),
     (110905255,110905273,110905279,110905313,8)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section3_5 : primeLatz^[62] 1732895 = 6781 := by
  refine checked 8
    [(1732895,1732901,1732903,1732909,3),
     (866451,866461,866471,866477,2),
     (866465,866471,866477,866513,1),
     (1732963,1732967,1732979,1732987,3),
     (866487,866513,866519,866573,2),
     (866523,866573,866581,866623,2),
     (866575,866581,866623,866629,3),
     (433301,433309,433319,433337,1),
     (866633,866639,866641,866653,1),
     (1733283,1733297,1733309,1733311,4),
     (433325,433337,433351,433357,1),
     (866685,866689,866693,866707,1),
     (1733387,1733393,1733399,1733449,2),
     (1733407,1733449,1733519,1733527,1),
     (3466951,3467039,3467053,3467117,7),
     (108345,108347,108359,108377,2),
     (108357,108359,108377,108379,6),
     (6773,6779,6781,6791,2)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section3_6 : primeLatz^[55] 6781 = 3731 := by
  refine checked 1
    [(6781,6791,6793,6803,5),
     (849,853,857,859,1),
     (1709,1721,1723,1733,1),
     (3443,3449,3457,3461,1),
     (6905,6907,6911,6917,3),
     (3455,3457,3461,3463,2),
     (3459,3461,3463,3467,1),
     (6925,6947,6949,6959,2),
     (6945,6947,6949,6959,3),
     (3475,3491,3499,3511,3),
     (1747,1753,1759,1777,2),
     (1759,1777,1783,1787,1),
     (3553,3557,3559,3571,5),
     (445,449,457,461,2),
     (453,457,461,463,1),
     (917,919,929,937,1),
     (1851,1861,1867,1871,1),
     (3725,3727,3733,3739,2)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section3_7 : primeLatz^[50] 3731 = 60505 := by
  refine checked 4
    [(3731,3733,3739,3761,2),
     (3741,3761,3767,3769,1),
     (7519,7523,7529,7537,2),
     (7527,7529,7537,7541,1),
     (15067,15073,15077,15083,2),
     (15075,15077,15083,15091,1),
     (30163,30169,30181,30187,2),
     (30175,30181,30187,30197,2),
     (30185,30187,30197,30203,2),
     (30193,30197,30203,30211,2),
     (30201,30203,30211,30223,1),
     (60419,60427,60443,60449,1),
     (120869,120871,120877,120889,1),
     (241753,241771,241781,241783,4),
     (60443,60449,60457,60493,1),
     (120921,120929,120937,120941,4),
     (30233,30241,30253,30259,1),
     (60493,60497,60509,60521,2)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section3_8 : primeLatz^[54] 60505 = 60925 := by
  refine checked 4
    [(60505,60509,60521,60527,1),
     (121031,121039,121061,121063,1),
     (242097,242101,242119,242129,1),
     (484223,484229,484243,484259,1),
     (968477,968479,968501,968503,3),
     (484245,484259,484283,484301,6),
     (30267,30269,30271,30293,2),
     (30275,30293,30307,30313,2),
     (30297,30307,30313,30319,2),
     (30309,30313,30319,30323,4),
     (7579,7583,7589,7591,1),
     (15171,15173,15187,15193,2),
     (15181,15187,15193,15199,3),
     (7595,7603,7607,7621,1),
     (15213,15217,15227,15233,1),
     (30445,30449,30467,30469,1),
     (60915,60917,60919,60923,1),
     (121837,121843,121853,121867,3)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section3_9 : primeLatz^[62] 60925 = 267 := by
  refine checked 4
    [(60925,60937,60943,60953,1),
     (121879,121883,121889,121909,3),
     (60945,60953,60961,61001,2),
     (60965,61001,61007,61027,5),
     (7625,7639,7643,7649,2),
     (7639,7643,7649,7669,3),
     (3825,3833,3847,3851,2),
     (3839,3847,3851,3853,1),
     (7695,7699,7703,7717,1),
     (15407,15413,15427,15439,1),
     (30843,30851,30853,30859,1),
     (61703,61717,61723,61729,3),
     (30859,30869,30871,30881,3),
     (15435,15439,15443,15451,3),
     (7721,7723,7727,7741,6),
     (483,487,491,499,3),
     (245,251,257,263,3),
     (127,131,137,139,1)]
    _ _ _ (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section3_10 : primeLatz^[42] 267 = 13 := by
  refine checked 1
    [(267,269,271,277,2),
     (271,277,281,283,3),
     (139,149,151,157,2),
     (149,151,157,163,2),
     (155,157,163,167,1),
     (321,331,337,347,3),
     (167,173,179,181,2),
     (175,179,181,191,1),
     (363,367,373,379,1),
     (741,743,751,757,4),
     (187,191,193,197,8),
     (3,5,7,11,1)]
    _ _ _ (by decide) (by decide +kernel)

theorem finish : primeLatz^[476] 433033 = 13 := by
  have run := (join (join (join section3_1 section3_2) (join section3_3 (join section3_4 section3_5))) (join (join section3_6 section3_7) (join section3_8 (join section3_9 section3_10))))
  simp only [Nat.reduceAdd] at run
  exact run

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma section4_1 : primeLatz^[30] 13 = 13 := by
  refine checked 1
    [(13,17,19,23,3),
     (9,11,13,17,1),
     (25,29,31,37,1),
     (61,67,71,73,4),
     (17,19,23,29,3),
     (11,13,17,19,2),
     (15,17,19,23,1),
     (37,41,43,47,3),
     (21,23,29,31,3)]
    _ _ _ (by decide) (by decide +kernel)

theorem period : primeLatz^[30] 13 = 13 :=
  section4_1

/-- Given the two finite excursions, the orbit from 185 reaches the
chosen cycle marker after the indicated number of steps. -/
theorem reach (a : H1) (b : H2) : primeLatz^[16179] 185 = 13 := by
  change primeLatz^[13566] 1677013 = 209645 at a
  change primeLatz^[1817] 1731995 = 433033 at b
  have run := join (join (join (join start a) middle) b) finish
  simp only [Nat.reduceAdd] at run
  exact run

theorem main : H1 → H2 → OMA.R_oeis_a293979_R1_H1_R1_H1_R1.H1 := by
  intro a b
  have arrive := reach a b
  have loop : primeLatz^[16209] 185 = primeLatz^[16179] 185 :=
    (join arrive period).trans arrive.symm
  refine ⟨(Finset.range 16209).sup (fun i => primeLatz^[i] 185), ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 16209
    · exact Finset.le_sup (f := fun i => primeLatz^[i] 185) (Finset.mem_range.mpr hk)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
      rw [Nat.add_comm, Function.iterate_add_apply, loop, ← Function.iterate_add_apply]
      exact ih _ (by omega)

end OMA.R_oeis_a293979_R1_H1_R1_H1_R1_H1_R1
