import OMAReductions.R_oeis_a372457_R1

-- Reduction oeis-a372457.R1.H2.R2 of step oeis-a372457.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a372457_R1_H2_R2

/- Robert Israel, A372457, https://oeis.org/A372457.
The first 10,000,000 levels and a description of a possible first loss.
Credit: @DevinWatson for the parent, @ordinarybob and @theopavlove
for the five-prime comparison, @perturbedmuffin for the digit discussion.
The earlier terminal-valuation and interval argument of @Deldor14 for
31,37,43 verifies levels through 4096.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a372457.R2.H2.R1.lean#L81-L113 (via LTS Wiki)

Here one interval [m,b] suffices whenever both roots modulo p^m
are at least (19065629298411921598 / 10^19) * 10^b.
The integer recurrence y ↦ y(3+3y²)/2 on odd representatives,
reduced modulo twice a power of p, supplies short certificates.
It is Newton iteration for the inverse square root of -3.
The kernel checks every claimed congruence, inequality and coverage
directly. The recurrence need not be trusted. The constant is forced
by 13 at n=19. -/

-- Credit: @ordinarybob for lifting_step and roots_exist.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a372457.R2.lean#L13-L45 (via LTS Wiki)
theorem lifting_step {prime seed correction modulus root : ℕ} (pos : 0 < prime) (short : root < modulus)
    (residue : root ≡ seed [MOD prime]) (divides : modulus ∣ root ^ 2 + root + 1) (factor : prime ∣ modulus)
    (inverse : prime ∣ 1 + correction * (2 * seed + 1)) :
    let digit := correction * ((root ^ 2 + root + 1) / modulus) % prime
    let next := root + modulus * digit
    next < modulus * prime ∧ next ≡ seed [MOD prime] ∧ modulus * prime ∣ next ^ 2 + next + 1 := by
  let quotient := (root ^ 2 + root + 1) / modulus
  let digit := correction * quotient % prime
  have exactQuot : root ^ 2 + root + 1 = modulus * quotient := (Nat.mul_div_cancel' divides).symm
  have dz : prime ∣ modulus * digit := dvd_mul_of_dvd_left factor _
  have dz' : prime ∣ modulus * digit ^ 2 := dvd_mul_of_dvd_left factor _
  have dm : digit ≡ correction * quotient [MOD prime] := Nat.mod_modEq _ _
  have rm : 2 * root + 1 ≡ 2 * seed + 1 [MOD prime] := (Nat.ModEq.rfl.mul residue).add Nat.ModEq.rfl
  have multiple : prime ∣ quotient + correction * quotient * (2 * seed + 1) := by
    rw [show quotient + correction * quotient * (2 * seed + 1) = (1 + correction * (2 * seed + 1)) * quotient by ring]
    exact dvd_mul_of_dvd_left inverse quotient
  have core : prime ∣ quotient + digit * (2 * root + 1) := Nat.modEq_zero_iff_dvd.mp
    ((Nat.ModEq.rfl.add (dm.mul rm)).trans (Nat.modEq_zero_iff_dvd.mpr multiple))
  have larger := dvd_add core dz'
  have shortDigit : digit + 1 ≤ prime := Nat.mod_lt _ pos
  change root + modulus * digit < modulus * prime ∧ root + modulus * digit ≡ seed [MOD prime] ∧
    modulus * prime ∣ (root + modulus * digit) ^ 2 + (root + modulus * digit) + 1
  refine ⟨?_, ?_, ?_⟩
  · calc
      root + modulus * digit < modulus + modulus * digit := Nat.add_lt_add_right short _
      _ = modulus * (digit + 1) := by ring
      _ ≤ modulus * prime := Nat.mul_le_mul_left _ shortDigit
  · simpa using residue.add (Nat.modEq_zero_iff_dvd.mpr dz)
  · rw [show (root + modulus * digit) ^ 2 + (root + modulus * digit) + 1 = modulus * (quotient + digit * (2 * root + 1) + modulus * digit ^ 2) by
      calc
        _ = (root ^ 2 + root + 1) + modulus * (digit * (2 * root + 1) + modulus * digit ^ 2) := by ring
        _ = _ := by rw [exactQuot]; ring]
    exact Nat.mul_dvd_mul_left _ larger

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a372457.R2.lean#L47-L56 (via LTS Wiki)
theorem roots_exist {prime seed correction : ℕ} (pos : 0 < prime) (small : seed < prime)
    (initial : prime ∣ seed ^ 2 + seed + 1) (inverse : prime ∣ 1 + correction * (2 * seed + 1)) (index : ℕ) :
    ∃ root < prime ^ (index + 1), root ≡ seed [MOD prime] ∧ prime ^ (index + 1) ∣ root ^ 2 + root + 1 := by
  induction index with
  | zero => exact ⟨seed, by simpa using small, Nat.ModEq.rfl, by simpa using initial⟩
  | succ index ih =>
    obtain ⟨root, short, residue, divides⟩ := ih
    have next := lifting_step pos short residue divides (dvd_pow_self prime (by omega)) inverse
    rw [pow_succ prime (index + 1)]
    exact ⟨_, next⟩


theorem seven137 {n : ℕ} (hn : 0 < n) :
    ∃ r : ℕ, r < 7^n ∧ 7^n ∣ r^2+r+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨r,hr,_,h⟩ := roots_exist (prime := 7) (seed := 2) (correction := 4)
    (by decide) (by decide) (by decide) (by decide) j
  exact ⟨r,hr,h⟩

theorem rivals137 {p n k : ℕ} (hp : p.Prime) (ne : p ≠ 7) (hn : 2 ≤ n)
    (hit : p^n ∣ k^2+k+1) (small : k < 7^n) : p ∈ [13,19,31,37,43] := by
  have two : 1 < 7^n := Nat.one_lt_pow (by omega) (by decide)
  have bd : k^2+k+1 < 49^n := by
    have e : (49:ℕ)^n = (7^n)^2 := by
      rw [show (49:ℕ) = 7^2 by decide, ← pow_mul, Nat.mul_comm, pow_mul]
    rw [e]
    nlinarith
  have lt : p < 49 := by
    by_contra! h
    exact bd.not_ge ((Nat.pow_le_pow_left h n).trans (Nat.le_of_dvd (by positivity) hit))
  have no3 : p ≠ 3 := by
    rintro rfl
    exact OMA.R_oeis_a372457_R1.not_nine_dvd_sq_add_add_one k
      ((pow_dvd_pow 3 hn).trans hit)
  have h := OMA.R_oeis_a372457_R1.prime_dvd_sq_add_add_one_mod_three hp no3
    ((dvd_pow_self p (by omega : n ≠ 0)).trans hit)
  have table : ∀ q : Fin 49, q.val.Prime → q.val ≠ 7 → q.val % 3 = 1 →
      q.val ∈ [13,19,31,37,43] := by decide
  exact table ⟨p,lt⟩ hp ne h

theorem compare137 {p m k a : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ha : p^m ∣ a^2+a+1) (hk : p^m ∣ k^2+k+1) (lt : k < a) :
    p^m ≤ k+a+1 := by
  by_cases mo : m = 0
  · simp [mo]
  have diff : a^2+a+1 = (a-k)*(k+a+1)+(k^2+k+1) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [Nat.add_sub_cancel_left]
    ring
  have prod : p^m ∣ (a-k)*(k+a+1) := by
    rw [diff] at ha
    exact (Nat.dvd_add_iff_left hk).mpr ha
  by_cases d : p ∣ a-k
  · have nd : ¬p ∣ k+a+1 := by
      intro sum
      have twice : p ∣ 2*k+1 := by
        rw [show 2*k+1 = k+a+1-(a-k) by omega]
        exact Nat.dvd_sub sum d
      have small : p ∣ 3 := by
        have dk : p ∣ k^2+k+1 := (dvd_pow_self p mo).trans hk
        have four : p ∣ 4*(k^2+k+1) := dvd_mul_of_dvd_right dk _
        rw [show 4*(k^2+k+1) = 3+(2*k+1)^2 by ring] at four
        exact (Nat.dvd_add_iff_left (dvd_pow twice (by decide : 2 ≠ 0))).mpr four
      exact hp3.not_ge (Nat.le_of_dvd (by decide) small)
    have h := ((hp.coprime_iff_not_dvd.mpr nd).pow_left m).dvd_of_dvd_mul_right prod
    exact (Nat.le_of_dvd (by omega : 0 < a-k) h).trans (by omega)
  · have h := ((hp.coprime_iff_not_dvd.mpr d).pow_left m).dvd_of_dvd_mul_left prod
    exact Nat.le_of_dvd (by omega) h


/-- If the intervals start at 11 and every unfinished one has a
successor, then no natural number up to N is skipped. -/
theorem cover137 {N n : ℕ} (entries : List (ℕ × ℕ × ℕ))
    (start : ∃ t ∈ entries, t.1 = 11 ∧ t.1 ≤ t.2.1)
    (chain : ∀ t ∈ entries, t.2.1 < N →
      ∃ s ∈ entries, s.1 = t.2.1 + 1 ∧ s.1 ≤ s.2.1)
    (lo : 11 ≤ n) (hi : n ≤ N) : ∃ t ∈ entries, t.1 ≤ n ∧ n ≤ t.2.1 := by
  induction n, lo using Nat.le_induction with
  | base =>
    obtain ⟨t,a,b,c⟩ := start
    exact ⟨t,a,b.le,by omega⟩
  | succ n _ ih =>
    obtain ⟨t,a,b,c⟩ := ih (by omega)
    by_cases h : n+1 ≤ t.2.1
    · exact ⟨t,a,by omega,h⟩
    obtain ⟨s,e,f,g⟩ := chain t a (by omega)
    exact ⟨s,e,by omega,by omega⟩

theorem certified137 {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p) (seed : ℕ)
    (entries : List (ℕ × ℕ × ℕ))
    (check :
      let y := Nat.rec (motive := fun _ => ℕ) seed
        (fun i z => (z*(3+3*z^2)/2)%(2*p^(2^(i+1))))
      (∃ t ∈ entries, t.1 = 11 ∧ t.1 ≤ t.2.1) ∧
      (∀ t ∈ entries, t.2.1 < N →
        ∃ s ∈ entries, s.1 = t.2.1 + 1 ∧ s.1 ≤ s.2.1) ∧
      (∀ t ∈ entries,
        let q := p^t.1
        let a := (3*y t.2.2-1)/2 % q
        let b := 19065629298411921598*10^t.2.1
        q ∣ a^2+a+1 ∧ b ≤ 10000000000000000000*a ∧
          10000000000000000000*(a+1)+b ≤ 10000000000000000000*q)) :
    ∀ n k : ℕ, 11 ≤ n → n ≤ N → p^n ∣ k^2+k+1 → 19065629298411921598*10^n ≤ 10000000000000000000*k := by
  intro n k lo hi hk
  obtain ⟨t,tm,tn,nt⟩ := cover137 entries check.1 check.2.1 lo hi
  obtain ⟨root,lower,upper⟩ := check.2.2 t tm
  by_contra! h
  have sm := h.trans_le (Nat.mul_le_mul_left 19065629298411921598
    (Nat.pow_le_pow_right (by decide : 0 < 10) nt))
  have cmp := compare137 hp hp3 root ((pow_dvd_pow p tn).trans hk) (by omega)
  omega


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem run13 :
    ∀ n k : ℕ, 11 ≤ n → n ≤ 10000000 → 13^n ∣ k^2+k+1 →
    19065629298411921598*10^n ≤ 10000000000000000000*k := by
  exact certified137 (p:=13) (N:=10000000) (by decide) (by decide) 11
    [
      (11,11,4), (12,12,4), (13,13,4), (14,14,4), (15,16,4),
      (17,17,5), (18,19,5), (20,21,5), (22,22,5), (23,24,5),
      (25,27,5), (28,30,5), (31,33,5), (34,37,6), (38,41,6),
      (42,45,6), (46,50,6), (51,55,6), (56,61,6), (62,67,6),
      (68,75,7), (76,83,7), (84,92,7), (93,102,7), (103,113,7),
      (114,125,7), (126,139,7), (140,155,8), (156,172,8), (173,191,8),
      (192,212,8), (213,235,8), (236,259,8), (260,286,9), (287,315,9),
      (316,347,9), (348,382,9), (383,421,9), (422,464,9), (465,511,9),
      (512,563,9), (564,620,10), (621,683,10), (684,752,10), (753,828,10),
      (829,911,10), (912,1003,10), (1004,1104,10), (1105,1215,11), (1216,1337,11),
      (1338,1471,11), (1472,1619,11), (1620,1782,11), (1783,1961,11), (1962,2158,11),
      (2159,2374,12), (2375,2612,12), (2613,2874,12), (2875,3162,12), (3163,3479,12),
      (3480,3828,12), (3829,4211,12), (4212,4633,13), (4634,5097,13), (5098,5607,13),
      (5608,6168,13), (6169,6785,13), (6786,7464,13), (7465,8211,13), (8212,9033,14),
      (9034,9937,14), (9938,10931,14), (10932,12025,14), (12026,13228,14), (13229,14551,14),
      (14552,16007,14), (16008,17608,14), (17609,19369,15), (19370,21307,15), (21308,23438,15),
      (23439,25782,15), (25783,28361,15), (28362,31198,15), (31199,34318,15), (34319,37750,16),
      (37751,41526,16), (41527,45679,16), (45680,50248,16), (50249,55273,16), (55274,60801,16),
      (60802,66882,16), (66883,73571,17), (73572,80929,17), (80930,89023,17), (89024,97926,17),
      (97927,107719,17), (107720,118492,17), (118493,130342,17), (130343,143377,17), (143378,157715,18),
      (157716,173487,18), (173488,190836,18), (190837,209920,18), (209921,230913,18), (230914,254005,18),
      (254006,279406,18), (279407,307347,19), (307348,338082,19), (338083,371891,19), (371892,409081,19),
      (409082,449990,19), (449991,494990,19), (494991,544490,19), (544491,598940,20), (598941,658835,20),
      (658836,724719,20), (724720,797192,20), (797193,876912,20), (876913,964604,20), (964605,1061065,20),
      (1061066,1167172,21), (1167173,1283890,21), (1283891,1412280,21), (1412281,1553509,21), (1553510,1708861,21),
      (1708862,1879748,21), (1879749,2067723,21), (2067724,2274496,21), (2274497,2501946,22), (2501947,2752141,22),
      (2752142,3027356,22), (3027357,3330092,22), (3330093,3663102,22), (3663103,4029413,22), (4029414,4432355,22),
      (4432356,4875591,23), (4875592,5363151,23), (5363152,5899467,23), (5899468,6489414,23), (6489415,7138356,23),
      (7138357,7852192,23), (7852193,8637412,23), (8637413,9501154,24), (9501155,10000000,24)] (by decide +kernel)


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem run19 :
    ∀ n k : ℕ, 11 ≤ n → n ≤ 10000000 → 19^n ∣ k^2+k+1 →
    19065629298411921598*10^n ≤ 10000000000000000000*k := by
  exact certified137 (p:=19) (N:=10000000) (by decide) (by decide) 5
    [
      (11,13,4), (14,17,4), (18,22,5), (23,28,5), (29,36,5),
      (37,46,6), (47,59,6), (60,76,6), (77,97,7), (98,124,7),
      (125,157,7), (158,200,8), (201,256,8), (257,323,9), (324,408,9),
      (409,515,9), (516,650,10), (651,820,10), (821,1034,10), (1035,1304,11),
      (1305,1644,11), (1645,2072,11), (2073,2611,12), (2612,3291,12), (3292,4147,12),
      (4148,5226,13), (5227,6586,13), (6587,8299,13), (8300,10458,14), (10459,13178,14),
      (13179,16605,14), (16606,20923,15), (20924,26364,15), (26365,33219,15), (33220,41857,16),
      (41858,52741,16), (52742,66454,16), (66455,83733,17), (83734,105504,17), (105505,132936,17),
      (132937,167500,18), (167501,211051,18), (211052,265925,18), (265926,335066,19), (335067,422184,19),
      (422185,531953,19), (531954,670262,20), (670263,844531,20), (844532,1064110,20), (1064111,1340779,21),
      (1340780,1689382,21), (1689383,2128622,21), (2128623,2682064,22), (2682065,3379401,22), (3379402,4258046,22),
      (4258047,5365139,23), (5365140,6760076,23), (6760077,8517697,23), (8517698,10000000,24)] (by decide +kernel)


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem run31 :
    ∀ n k : ℕ, 11 ≤ n → n ≤ 10000000 → 31^n ∣ k^2+k+1 →
    19065629298411921598*10^n ≤ 10000000000000000000*k := by
  exact certified137 (p:=31) (N:=10000000) (by decide) (by decide) 17
    [
      (11,15,4), (16,23,4), (24,35,5), (36,52,6), (53,77,6),
      (78,115,7), (116,171,7), (172,255,8), (256,376,8), (377,554,9),
      (555,815,10), (816,1199,10), (1200,1764,11), (1765,2594,11), (2595,3814,12),
      (3815,5608,12), (5609,8245,13), (8246,12121,14), (12122,17819,14), (17820,26195,15),
      (26196,38508,15), (38509,56608,16), (56609,83215,16), (83216,122327,17), (122328,179822,17),
      (179823,264339,18), (264340,388579,19), (388580,571212,19), (571213,839683,20), (839684,1234335,20),
      (1234336,1814473,21), (1814474,2667276,21), (2667277,3920897,22), (3920898,5763720,22), (5763721,8472669,23),
      (8472670,10000000,24)] (by decide +kernel)


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem run37 :
    ∀ n k : ℕ, 11 ≤ n → n ≤ 10000000 → 37^n ∣ k^2+k+1 →
    19065629298411921598*10^n ≤ 10000000000000000000*k := by
  exact certified137 (p:=37) (N:=10000000) (by decide) (by decide) 7
    [
      (11,16,4), (17,25,5), (26,39,5), (40,61,6), (62,95,6),
      (96,149,7), (150,234,8), (235,364,8), (365,565,9), (566,877,10),
      (878,1360,10), (1361,2109,11), (2110,3270,12), (3271,5070,12), (5071,7860,13),
      (7861,12184,13), (12185,18886,14), (18887,29274,15), (29275,45376,15), (45377,70334,16),
      (70335,109019,17), (109020,168981,17), (168982,261922,18), (261923,405980,18), (405981,629270,19),
      (629271,975370,20), (975371,1511825,20), (1511826,2343330,21), (2343331,3632163,22), (3632164,5629854,22),
      (5629855,8726275,23), (8726276,10000000,24)] (by decide +kernel)


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem run43 :
    ∀ n k : ℕ, 11 ≤ n → n ≤ 10000000 → 43^n ∣ k^2+k+1 →
    19065629298411921598*10^n ≤ 10000000000000000000*k := by
  exact certified137 (p:=43) (N:=10000000) (by decide) (by decide) 33
    [
      (11,17,4), (18,28,5), (29,46,5), (47,76,6), (77,125,7),
      (126,205,7), (206,335,8), (336,540,9), (541,871,10), (872,1403,10),
      (1404,2260,11), (2261,3640,12), (3641,5862,12), (5863,9439,13), (9440,15198,14),
      (15199,24470,14), (24471,39398,15), (39399,63432,16), (63433,102127,16), (102128,164426,17),
      (164427,264727,18), (264728,426212,19), (426213,686202,19), (686203,1104786,20), (1104787,1778707,21),
      (1778708,2863719,21), (2863720,4610589,22), (4610590,7423049,23), (7423050,10000000,23)] (by decide +kernel)

theorem gap137 {a b k : ℕ} (h : a ≤ b) (bp : 0 < b) (base : 2^5*a^11 < b^11)
    (hk : 11 ≤ k) : 2^5*a^k < b^k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_add, ← mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h d)).trans_lt
    (Nat.mul_lt_mul_of_pos_right base (by positivity))

theorem wid137 {p n m : ℕ} (hp : 13 ≤ p) (hn : 11 ≤ n) (hm : 4*n ≤ 5*m) :
    2*7^n < p^m := by
  by_contra! h
  apply (Nat.pow_le_pow_left h 5).not_gt
  calc
    (2*7^n)^5 = 2^5*(7^5)^n := by rw [mul_pow, ← pow_mul, Nat.mul_comm n 5, pow_mul]
    _ < (13^4)^n := gap137 (by norm_num) (by positivity) (by norm_num) hn
    _ = 13^(4*n) := (pow_mul _ _ _).symm
    _ ≤ 13^(5*m) := Nat.pow_le_pow_right (by norm_num) hm
    _ ≤ p^(5*m) := Nat.pow_le_pow_left hp _
    _ = (p^m)^5 := by rw [Nat.mul_comm 5 m, pow_mul]

theorem top137 {p n m : ℕ} (hp : 13 ≤ p) (hn : 11 ≤ n) (hm : 5*m ≤ 6*n) :
    2*7^m < p^n := by
  by_contra! h
  apply (Nat.pow_le_pow_left h 5).not_gt
  calc
    (2*7^m)^5 = 2^5*7^(5*m) := by rw [mul_pow, ← pow_mul, Nat.mul_comm m 5]
    _ ≤ 2^5*7^(6*n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hm)
    _ = 2^5*(7^6)^n := by rw [pow_mul]
    _ < (13^5)^n := gap137 (by norm_num) (by positivity) (by norm_num) hn
    _ = (13^n)^5 := by rw [← pow_mul, Nat.mul_comm 5 n, pow_mul]
    _ ≤ (p^n)^5 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hp n) 5

/-- Uniform separation for all five competitors, with an attained constant. -/
def H1 : Prop :=
  ∀ n k p : ℕ, 11 ≤ n → n ≤ 10000000 → p ∈ [13,19,31,37,43] →
    p^n ∣ k^2+k+1 → 19065629298411921598*10^n ≤ 10000000000000000000*k

/-- Only test a jump of the least 7-root across k, where k has already
been the least competing root for the preceding fifth of the levels. -/
def H2 : Prop :=
  ∀ p t k : ℕ, p ∈ [13,19,31,37,43] → 10000000 < t →
    (∃ x ≤ k, 7^(t-1) ∣ x^2+x+1) →
    (∀ m : ℕ, 4*t ≤ 5*m → m ≤ t →
      IsLeast {x : ℕ | p^m ∣ x^2+x+1} k) →
    ∃ y ≤ k, 7^t ∣ y^2+y+1

theorem done137 : H1 := by
  intro n k p lo hi mem h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact run13 n k lo hi h
  · exact run19 n k lo hi h
  · exact run31 n k lo hi h
  · exact run37 n k lo hi h
  · exact run43 n k lo hi h

theorem early137 (finite : H1) {n k p : ℕ} (hn : 11 ≤ n) (le : n ≤ 10000000)
    (mem : p ∈ [13,19,31,37,43]) (hit : p^n ∣ k^2+k+1) : 7^n ≤ k := by
  have b := finite n k p hn le mem hit
  have c := Nat.pow_le_pow_left (show 7 ≤ 10 by decide) n
  omega

theorem plateau137 {p n k : ℕ} (mem : p ∈ [13,19,31,37,43])
    (hn : 11 ≤ n) (hit : p^n ∣ k^2+k+1) (small : k < 7^n)
    (m : ℕ) (lo : 4*n ≤ 5*m) (hi : m ≤ n) :
    IsLeast {x : ℕ | p^m ∣ x^2+x+1} k := by
  have hp : p.Prime ∧ 13 ≤ p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide
  have h := (pow_dvd_pow p hi).trans hit
  refine ⟨h,?_⟩
  intro x hx
  by_contra! hlt
  have cmp := compare137 hp.1 (by omega) h hx hlt
  have gap := wid137 hp.2 hn lo
  omega

theorem all137 (finite : H1) (jump : H2) {n k p : ℕ} (hn : 11 ≤ n)
    (mem : p ∈ [13,19,31,37,43]) (hit : p^n ∣ k^2+k+1) :
    ∃ y ≤ k, 7^n ∣ y^2+y+1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨r,lt,hr⟩ := seven137 (show 0 < 11 by decide)
    exact ⟨r,lt.le.trans (early137 finite le_rfl (by decide) mem hit),hr⟩
  | succ n hn ih =>
    obtain ⟨r,lt,hr⟩ := seven137 (show 0 < n+1 by omega)
    by_cases sm : k < 7^(n+1)
    · have large : 10000000 < n+1 := by
        by_contra! h
        exact sm.not_ge (early137 finite (by omega) h mem hit)
      exact jump p (n+1) k mem large (ih ((pow_dvd_pow p (Nat.le_succ n)).trans hit))
        (plateau137 mem (by omega) hit sm)
    exact ⟨r,by omega,hr⟩

theorem equality137 :
    13^19 ∣ (19065629298411921598:ℕ)^2+19065629298411921598+1 := by decide

theorem reverse137
    (sol : ∀ n k : ℕ, 11 ≤ n →
      IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ n ∣ k ^ 2 + k + 1} k →
      7 ^ n ∣ k ^ 2 + k + 1) : H2 := by
  intro p t k mem large _ plateau
  have hp : p.Prime := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide
  let s := {x : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ t ∣ x ^ 2 + x + 1}
  have hk : k ∈ s := ⟨p,hp,(plateau t (by omega) le_rfl).1⟩
  have least := isLeast_csInf (show s.Nonempty from ⟨k,hk⟩)
  exact ⟨sInf s,least.2 hk,sol t _ (by omega) least⟩

theorem main : H1 → H2 → OMA.R_oeis_a372457_R1.H2 := by
  intro finite jump n k hn least
  obtain ⟨p,hp,hit⟩ := least.1
  by_cases e : p = 7
  · exact e ▸ hit
  obtain ⟨r,lt,hr⟩ := seven137 (show 0 < n by omega)
  have short := lt_of_le_of_lt (least.2 ⟨7,by decide,hr⟩) lt
  have mem := rivals137 hp e (by omega) hit short
  obtain ⟨y,le,hy⟩ := all137 finite jump hn mem hit
  have eq : y = k := le_antisymm le (least.2 ⟨7,by decide,hy⟩)
  exact eq ▸ hy

end OMA.R_oeis_a372457_R1_H2_R2
