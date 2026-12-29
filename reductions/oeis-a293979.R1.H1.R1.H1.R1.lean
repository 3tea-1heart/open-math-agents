import OMAReductions.R_oeis_a293979_R1_H1_R1

/-!
PrimeLatz, starting values 1 mod 4 through 300 (https://oeis.org/A293979).
Keeping only odd states gives a closed set of 160 rows for 68 of the
75 starts. A second set of 57 rows has exits only at 185 and 209.
Both of those starting values are required
by the original statement, so the reduction loses no information.
-/

-- Reduction oeis-a293979.R1.H1.R1.H1.R1 of step oeis-a293979.R1.H1.R1.H1
-- Credit: @ErwinTxp

namespace OMA.R_oeis_a293979_R1_H1_R1_H1_R1

open OMA.S_oeis_a293979

/-- Above 202, one gcd with 202! tests all possible small divisors. -/
private theorem sieve (x : ℕ) (hu : x ≤ 40804) :
    (if x ≤ 202 then decide x.Prime else Nat.gcd x (Nat.factorial 202) == 1) = true ↔
    x.Prime := by
  split
  · exact decide_eq_true_iff
  · rename_i hx
    rw [beq_iff_eq]
    change x.Coprime (Nat.factorial 202) ↔ x.Prime
    rw [Nat.coprime_factorial_iff (by omega : x ≠ 1)]
    constructor
    · intro h
      by_contra hn
      exact (not_lt.mpr ((Nat.minFac_sq_le_self (by omega) hn).trans hu))
        (Nat.pow_lt_pow_left h (by decide : (2 : ℕ) ≠ 0))
    · intro h
      rw [h.minFac_eq]
      omega

private theorem next_eq (test : ℕ → Bool) (spec : ∀ x ≤ 40804, test x = true ↔ x.Prime)
    (x p : ℕ) (h : x < p ∧ p ≤ 40804 ∧ test p = true ∧
      (List.range (p-x-1)).all (fun i => !test (x+1+i)) = true) :
    nextPrime x = p := by
  obtain ⟨hxp, hp, ht, hall⟩ := h
  apply (Nat.find_eq_iff _).mpr
  refine ⟨⟨hxp, (spec p hp).mp ht⟩, ?_⟩
  rintro m hm ⟨hx, hpr⟩
  have he := List.all_eq_true.mp hall (m-x-1) (List.mem_range.mpr (by omega))
  rw [show x+1+(m-x-1) = m by omega, (spec m (by omega)).mpr hpr] at he
  contradiction

/-- Contract any number of consecutive even steps. The initial value
    bounds the omitted intermediate values, even for a short iterate. -/
private theorem halves (y a B k : ℕ) (h : y * 2^a ≤ B)
    (h' : ∀ j ≤ k, primeLatz^[j] y ≤ B) : primeLatz^[k] (y * 2^a) ≤ B := by
  induction a generalizing k with
  | zero => simpa using h' k le_rfl
  | succ a ih =>
    rw [pow_succ, ← mul_assoc] at h ⊢
    cases k with
    | zero => exact h
    | succ k =>
      rw [Function.iterate_succ_apply, primeLatz, if_pos (by omega),
        Nat.mul_div_cancel _ (by decide : 0 < 2)]
      exact ih k (by omega) (fun j hj => h' j (by omega))

/-- A row (n,p,q,r,a,y) supplies the next three primes and the
    identity n+p+q+r = y * 2^a. Verify all intermediate prime gaps
    and check that y is a registered state or one of the exits. -/
private theorem cover (T : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (starts exits : List ℕ) (C B : ℕ)
    (hle : C ≤ B) (hb : ∀ x ∈ exits, ∀ k : ℕ, primeLatz^[k] x ≤ B)
    (test : ℕ → Bool) (spec : ∀ x ≤ 40804, test x = true ↔ x.Prime)
    (hs : starts.all (fun n => (exits ++ T.map Prod.fst).contains n) = true)
    (hv : T.all (fun t =>
      let n := t.1
      let p := t.2.1
      let q := t.2.2.1
      let r := t.2.2.2.1
      let a := t.2.2.2.2.1
      let y := t.2.2.2.2.2
      let ok := fun u v : ℕ => u < v ∧ v ≤ 40804 ∧ test v = true ∧
         (List.range (v-u-1)).all (fun i => !test (u+1+i)) = true
      decide (n % 2 = 1 ∧ ok n p ∧ ok p q ∧ ok q r ∧ n+p+q+r ≤ C ∧
        n+p+q+r = y * 2^a ∧ (exits ++ T.map Prod.fst).contains y = true)) = true) :
    ∀ n ∈ starts, ∀ k : ℕ, primeLatz^[k] n ≤ B := by
  have aux : ∀ k : ℕ, ∀ n ∈ exits ++ T.map Prod.fst, primeLatz^[k] n ≤ B := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n hn
      rcases List.mem_append.mp hn with he | hm
      · exact hb _ he k
      obtain ⟨⟨n,p,q,r,a,y⟩, ht, rfl⟩ := List.mem_map.mp hm
      have h := of_decide_eq_true (List.all_eq_true.mp hv _ ht)
      dsimp only at h
      obtain ⟨ho, h₁, h₂, h₃, hu, he, hy⟩ := h
      change primeLatz^[k] n ≤ B
      cases k with
      | zero =>
        change n ≤ B
        omega
      | succ k =>
        rw [Function.iterate_succ_apply, primeLatz, if_neg (by omega),
          next_eq test spec n p h₁, next_eq test spec p q h₂, next_eq test spec q r h₃, he]
        exact halves y a B k (he ▸ hu.trans hle)
          (fun j hj => ih j (by omega) _ (List.contains_iff_mem.mp hy))
  exact fun n hn k => aux k n (List.contains_iff_mem.mp (List.all_eq_true.mp hs n hn))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem small :
    ∀ n ∈ (List.range' 1 75 4).filter (fun x => decide (x ∉ ([141,161,185,209,277,281,285] : List ℕ))),
      ∀ k : ℕ, primeLatz^[k] n ≤ 23360 := by
  refine cover
    [(1,2,3,5,0,11), (3,5,7,11,1,13), (5,7,11,13,2,9),
     (7,11,13,17,4,3), (9,11,13,17,1,25), (11,13,17,19,2,15),
     (13,17,19,23,3,9), (15,17,19,23,1,37), (17,19,23,29,3,11),
     (21,23,29,31,3,13), (23,29,31,37,3,15), (25,29,31,37,1,61),
     (29,31,37,41,1,69), (33,37,41,43,1,77), (37,41,43,47,3,21),
     (39,41,43,47,1,85), (41,43,47,53,3,23), (45,47,53,59,2,51),
     (49,53,59,61,1,111), (51,53,59,61,5,7), (53,59,61,67,4,15),
     (57,59,61,67,2,61), (59,61,67,71,1,129), (61,67,71,73,4,17),
     (65,67,71,73,2,69), (67,71,73,79,1,145), (69,71,73,79,2,73),
     (71,73,79,83,1,153), (73,79,83,89,2,81), (75,79,83,89,1,163),
     (77,79,83,89,3,41), (81,83,89,97,1,175), (85,89,97,101,2,93),
     (89,97,101,103,1,195), (91,97,101,103,3,49), (93,97,101,103,1,197),
     (95,97,101,103,2,99), (97,101,103,107,3,51), (99,101,103,107,1,205),
     (101,103,107,109,2,105), (105,107,109,113,1,217), (109,113,127,131,5,15),
     (111,113,127,131,1,241), (113,127,131,137,2,127), (117,127,131,137,9,1),
     (121,127,131,137,2,129), (125,127,131,137,3,65), (127,131,137,139,1,267),
     (129,131,137,139,3,67), (133,137,139,149,1,279), (137,139,149,151,6,9),
     (139,149,151,157,2,149), (145,149,151,157,1,301), (149,151,157,163,2,155),
     (153,157,163,167,7,5), (155,157,163,167,1,321), (157,163,167,173,2,165),
     (163,167,173,179,1,341), (165,167,173,179,2,171), (167,173,179,181,2,175),
     (169,173,179,181,1,351), (171,173,179,181,6,11), (173,179,181,191,2,181),
     (175,179,181,191,1,363), (177,179,181,191,3,91), (181,191,193,197,1,381),
     (187,191,193,197,8,3), (189,191,193,197,1,385), (193,197,199,211,5,25),
     (195,197,199,211,1,401), (197,199,211,223,1,415), (201,211,223,227,1,431),
     (205,211,223,227,1,433), (213,223,227,229,2,223), (217,223,227,229,7,7),
     (221,223,227,229,2,225), (223,227,229,233,4,57), (225,227,229,233,1,457),
     (227,229,233,239,5,29), (229,233,239,241,1,471), (231,233,239,241,4,59),
     (233,239,241,251,2,241), (237,239,241,251,3,121), (241,251,257,263,2,253),
     (245,251,257,263,3,127), (249,251,257,263,2,255), (253,257,263,269,1,521),
     (255,257,263,269,2,261), (257,263,269,271,2,265), (261,263,269,271,3,133),
     (265,269,271,277,1,541), (267,269,271,277,2,271), (269,271,277,281,1,549),
     (271,277,281,283,3,139), (273,277,281,283,1,557), (279,281,283,293,4,71),
     (289,293,307,311,4,75), (293,307,311,313,3,153), (297,307,311,313,2,307),
     (301,307,311,313,4,77), (307,311,313,317,5,39), (321,331,337,347,3,167),
     (341,347,349,353,1,695), (351,353,359,367,1,715), (353,359,367,373,2,363),
     (363,367,373,379,1,741), (365,367,373,379,2,371), (371,373,379,383,1,753),
     (381,383,389,397,1,775), (385,389,397,401,2,393), (393,397,401,409,6,25),
     (401,409,419,421,1,825), (415,419,421,431,1,843), (429,431,433,439,2,433),
     (431,433,439,443,1,873), (433,439,443,449,2,441), (441,443,449,457,1,895),
     (447,449,457,461,1,907), (457,461,463,467,3,231), (463,467,479,487,3,237),
     (471,479,487,491,3,241), (521,523,541,547,2,533), (533,541,547,557,1,1089),
     (541,547,557,563,5,69), (549,557,563,569,1,1119), (557,563,569,571,2,565),
     (565,569,571,577,1,1141), (585,587,593,599,2,591), (591,593,599,601,4,149),
     (695,701,709,719,3,353), (715,719,727,733,1,1447), (741,743,751,757,4,187),
     (753,757,761,769,5,95), (775,787,797,809,5,99), (825,827,829,839,3,415),
     (843,853,857,859,2,853), (853,857,859,863,3,429), (873,877,881,883,1,1757),
     (895,907,911,919,4,227), (907,911,919,929,1,1833), (1089,1091,1093,1097,1,2185),
     (1101,1103,1109,1117,1,2215), (1119,1123,1129,1151,1,2261), (1137,1151,1153,1163,2,1151),
     (1141,1151,1153,1163,9,9), (1151,1153,1163,1171,1,2319), (1447,1451,1453,1459,1,2905),
     (1757,1759,1777,1783,2,1769), (1769,1777,1783,1787,2,1779), (1779,1783,1787,1789,1,3569),
     (1833,1847,1861,1867,4,463), (2185,2203,2207,2213,3,1101), (2215,2221,2237,2239,4,557),
     (2261,2267,2269,2273,1,4535), (2319,2333,2339,2341,2,2333), (2333,2339,2341,2347,4,585),
     (2905,2909,2917,2927,1,5829), (3569,3571,3581,3583,5,447), (4535,4547,4549,4561,4,1137),
     (5829,5839,5843,5849,6,365)]
    _ [] 23360 23360 le_rfl (by simp)
    (fun x => if x ≤ 202 then decide x.Prime else Nat.gcd x (Nat.factorial 202) == 1) sieve ?_ ?_
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem other (B : ℕ) (hle : 162480 ≤ B)
    (ha : ∀ k : ℕ, primeLatz^[k] 185 ≤ B)
    (hb : ∀ k : ℕ, primeLatz^[k] 209 ≤ B) :
    ∀ n ∈ ([141,161,185,209,277,281,285] : List ℕ), ∀ k : ℕ, primeLatz^[k] n ≤ B := by
  refine cover
    [(83,89,97,101,1,185), (141,149,151,157,1,299), (161,163,167,173,3,83),
     (277,281,283,293,1,567), (281,283,293,307,2,291), (285,293,307,311,2,299),
     (291,293,307,311,1,601), (299,307,311,313,1,615), (323,331,337,347,1,669),
     (361,367,373,379,3,185), (567,569,571,577,2,571), (571,577,587,593,3,291),
     (601,607,613,617,1,1219), (615,617,619,631,1,1241), (669,673,677,683,1,1351),
     (709,719,727,733,3,361), (1219,1223,1229,1231,1,2451), (1241,1249,1259,1277,1,2513),
     (1263,1277,1279,1283,1,2551), (1351,1361,1367,1373,2,1363), (1363,1367,1373,1381,2,1371),
     (1371,1373,1381,1399,2,1381), (1381,1399,1409,1423,2,1403), (1403,1409,1423,1427,1,2831),
     (2451,2459,2467,2473,1,4925), (2469,2473,2477,2503,1,4961), (2487,2503,2521,2531,1,5021),
     (2513,2521,2531,2539,3,1263), (2545,2549,2551,2557,1,5101), (2551,2557,2579,2591,1,5139),
     (2555,2557,2579,2591,1,5141), (2831,2833,2837,2843,4,709), (4925,4931,4933,4937,1,9863),
     (4961,4967,4969,4973,1,9935), (5021,5023,5039,5051,1,10067), (5053,5059,5077,5081,1,10135),
     (5101,5107,5113,5119,3,2555), (5139,5147,5153,5167,1,10303), (5141,5147,5153,5167,7,161),
     (9863,9871,9883,9887,4,2469), (9935,9941,9949,9967,4,2487), (10067,10069,10079,10091,1,20153),
     (10083,10091,10093,10099,1,20183), (10135,10139,10141,10151,1,20283), (10155,10159,10163,10169,1,20323),
     (10169,10177,10181,10193,4,2545), (10303,10313,10321,10331,2,10317), (10317,10321,10331,10333,1,20651),
     (20153,20161,20173,20177,3,10083), (20183,20201,20219,20231,1,40417), (20283,20287,20297,20323,1,40595),
     (20323,20327,20333,20341,2,20331), (20331,20333,20341,20347,3,10169), (20651,20663,20681,20693,8,323),
     (40417,40423,40427,40429,5,5053), (40595,40597,40609,40627,2,40607), (40607,40609,40627,40637,4,10155)]
    _ [185,209] 162480 B hle ?_
    (fun x => if x ≤ 202 then decide x.Prime else Nat.gcd x (Nat.factorial 202) == 1) sieve ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact ha
    · exact hb
  · decide +kernel
  · decide +kernel

private theorem initial (n : ℕ) (hn : n ≤ 300) (he : n % 4 = 1) :
    n ∈ List.range' 1 75 4 :=
  List.mem_range'.mpr ⟨n/4, by omega, by omega⟩

def H1 : Prop := ∃ B : ℕ, ∀ k : ℕ, primeLatz^[k] 185 ≤ B

def H2 : Prop := ∃ B : ℕ, ∀ k : ℕ, primeLatz^[k] 209 ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a293979_R1_H1_R1.H1 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ n hn he
  by_cases hm : n ∈ ([141,161,185,209,277,281,285] : List ℕ)
  · refine ⟨max 162480 (max a b), other _ (by omega) ?_ ?_ n hm⟩
    · exact fun k => (ha k).trans (by omega)
    · exact fun k => (hb k).trans (by omega)
  · exact ⟨23360, small n (List.mem_filter.mpr ⟨initial n hn he, decide_eq_true hm⟩)⟩

end OMA.R_oeis_a293979_R1_H1_R1_H1_R1
