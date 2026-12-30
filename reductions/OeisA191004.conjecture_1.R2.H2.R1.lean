import OMAReductions.R_OeisA191004_conjecture_1_R2
import Mathlib

-- Reduction OeisA191004.conjecture_1.R2.H2.R1
-- Credit: @xterLeVrai
-- Credit: @kkvirani for the candidate set and abundance hypothesis (#378894).
-- Credit: @TheBeems for the cutoff at 512 (#384990).
-- Source: https://oeis.org/A191004
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385645 (prime table)
-- Credit: @TheBeems for the dyadic reduction and @kkvirani for the candidate count.

/-!
The character sum is nonnegative for square moduli. Otherwise, a one-sided
bound at -3/4 of the candidate count suffices: at most one symbol can be
zero, and the abundance hypothesis supplies at least four candidates.
The finite range is unconditional. Each row records n, a witness q and a
square root modulo the Jacobi denominator, or 0 for a direct calculation.
-/

namespace OMA.R_OeisA191004_conjecture_1_R2_H2_R1

open Finset

private theorem witness {n q : ℕ} (hq : q ∈
    (range (n / 2 + 1)).filter fun q =>
      q.Prime ∧ 2*q ≤ n ∧ (if n % 2 = 1 then n - 2*q else n - q).Prime ∧
        (if n % 2 = 1 then n - 2*q else n - q) ≠ 2) (h : jacobiSym ((if n % 2 = 1 then q else (q+1)/2 : ℕ) : ℤ) (if n % 2 = 1 then n else n+1) = 1) :
    0 < OeisA191004.a n := by
  obtain ⟨hm,hp,hl,hr,ht⟩ := mem_filter.mp hq
  unfold OeisA191004.a
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨q,hm,?_⟩
  dsimp only
  rw [if_pos ⟨hp,hl⟩, if_pos ⟨hr,ht⟩]
  by_cases he : n % 2 = 1 <;> simp [he] at h ⊢ <;> simp [h]

theorem small {n : ℕ} (lo : 5 < n) (hi : n < 512) : 0 < OeisA191004.a n := by
  let num (n q : ℕ) := if n % 2 = 1 then q else (q+1)/2
  let den (n : ℕ) := if n % 2 = 1 then n else n+1
  let marked (p : ℕ) : Prop :=
    p < 512 ∧ Nat.testBit 0x208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac p = true

  have sound : ∀ {p : ℕ}, marked p → p.Prime := by
    intro p h
    have table : ∀ x ∈ List.range 512, marked x →
        2 ≤ x ∧ ∀ d ∈ List.range' 2 21, d*d ≤ x → x % d ≠ 0 := by decide +kernel
    obtain ⟨hp, divs⟩ := table p (List.mem_range.mpr h.1) h
    refine Nat.prime_def_le_sqrt.mpr ⟨hp, fun d lo hi hd => ?_⟩
    have hsq := Nat.le_sqrt.mp hi
    have hu : d < 23 := by nlinarith [h.1]
    exact divs d (List.mem_range'_1.mpr (by omega)) hsq (Nat.mod_eq_zero_of_dvd hd)

  let direct : List (ℕ × ℕ) :=
    [(2,9),(2,15),(5,21),(2,33),(5,39),(7,55),(2,63),(2,105),(2,153),(37,247),(2,255)]

  have actual : ∀ {u b : ℕ}, (u,b) ∈ direct → jacobiSym (u : ℤ) b = 1 := by
    intro u b h
    simp only [direct, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ <;> norm_num

  let rows : List (ℕ × ℕ × ℕ) :=
    [(6,3,3),(7,2,3),(8,3,0),(9,2,0),(10,5,5),(11,3,5),(12,5,4),
     (13,3,4),(14,7,2),(15,2,0),(16,3,6),(17,2,6),(18,7,2),(19,7,8),
     (20,7,2),(21,5,0),(22,3,5),(23,2,5),(24,7,2),(25,11,6),(26,7,2),
     (27,7,13),(28,11,8),(29,5,11),(30,7,2),(31,7,10),(32,3,0),(33,2,0),
     (34,17,3),(35,11,9),(36,5,15),(37,3,15),(38,7,2),(39,5,0),(40,3,17),
     (41,2,17),(42,11,7),(43,13,20),(44,7,2),(45,19,8),(46,3,7),(47,2,7),
     (48,7,2),(49,23,11),(50,7,2),(51,19,11),(52,11,18),(53,11,8),(54,7,2),
     (55,7,0),(56,13,8),(57,7,8),(58,5,11),(59,3,11),(60,7,2),(61,19,18),
     (62,31,4),(63,2,0),(64,17,3),(65,29,17),(66,7,2),(67,19,32),(68,7,2),
     (69,13,17),(70,3,12),(71,2,12),(72,5,21),(73,3,21),(74,7,2),(75,19,13),
     (76,17,3),(77,23,10),(78,7,2),(79,13,31),(80,7,2),(81,7,13),(82,23,26),
     (83,11,29),(84,17,3),(85,19,23),(86,7,2),(87,7,23),(88,17,3),(89,5,19),
     (90,7,2),(91,43,15),(92,13,10),(93,7,10),(94,11,14),(95,11,26),(96,7,2),
     (97,43,25),(98,31,4),(99,31,25),(100,11,39),(101,17,44),(102,13,25),(103,7,25),
     (104,7,2),(105,2,0),(106,5,18),(107,3,18),(108,5,49),(109,3,49),(110,7,2),
     (111,7,28),(112,3,51),(113,2,51),(114,7,2),(115,31,36),(116,7,2),(117,43,41),
     (118,17,3),(119,53,23),(120,7,2),(121,31,47),(122,19,16),(123,31,20),(124,11,16),
     (125,11,56),(126,17,3),(127,13,34),(128,19,28),(129,13,20),(130,17,3),(131,11,50),
     (132,31,4),(133,43,29),(134,7,2),(135,19,17),(136,29,17),(137,17,47),(138,7,2),
     (139,13,41),(140,13,17),(141,7,17),(142,5,17),(143,3,17),(144,7,2),(145,71,19),
     (146,7,2),(147,37,25),(148,11,30),(149,5,68),(150,19,37),(151,19,64),(152,3,0),
     (153,13,25),(154,17,3),(155,41,14),(156,5,72),(157,3,72),(158,7,2),(159,43,19),
     (160,3,18),(161,2,18),(162,11,13),(163,61,77),(164,7,2),(165,31,14),(166,3,13),
     (167,2,13),(168,5,61),(169,3,61),(170,7,2),(171,7,49),(172,41,59),(173,23,14),
     (174,7,2),(175,79,52),(176,13,19),(177,7,19),(178,5,19),(179,3,19),(180,7,2),
     (181,37,47),(182,31,4),(183,13,14),(184,17,3),(185,11,14),(186,7,2),(187,67,21),
     (188,7,2),(189,43,50),(190,11,31),(191,5,14),(192,11,44),(193,7,59),(194,31,4),
     (195,61,16),(196,17,3),(197,23,90),(198,7,2),(199,13,49),(200,7,2),(201,19,32),
     (202,71,6),(203,23,38),(204,7,2),(205,61,26),(206,7,2),(207,13,29),(208,17,3),
     (209,5,29),(210,11,46),(211,19,21),(212,19,62),(213,37,26),(214,17,3),(215,11,21),
     (216,17,3),(217,67,37),(218,7,2),(219,19,26),(220,71,6),(221,101,72),(222,29,98),
     (223,37,86),(224,31,4),(225,31,16),(226,53,77),(227,23,93),(228,5,71),(229,3,71),
     (230,7,2),(231,37,31),(232,3,85),(233,2,85),(234,7,2),(235,61,69),(236,7,2),
     (237,13,31),(238,5,106),(239,3,106),(240,7,2),(241,67,84),(242,13,68),(243,7,68),
     (244,17,3),(245,11,16),(246,7,2),(247,37,0),(248,7,2),(249,61,71),(250,17,3),
     (251,5,16),(252,23,32),(253,31,36),(254,31,4),(255,2,0),(256,17,3),(257,17,70),
     (258,7,2),(259,127,41),(260,31,4),(261,67,61),(262,5,23),(263,3,23),(264,7,2),
     (265,131,101),(266,43,17),(267,79,41),(268,11,116),(269,23,125),(270,7,2),(271,7,121),
     (272,31,4),(273,127,20),(274,17,3),(275,59,53),(276,5,130),(277,3,130),(278,7,2),
     (279,19,53),(280,3,132),(281,2,132),(282,11,17),(283,7,63),(284,7,2),(285,61,59),
     (286,3,17),(287,2,17),(288,7,2),(289,13,59),(290,7,2),(291,31,82),(292,11,42),
     (293,71,86),(294,17,3),(295,19,73),(296,67,67),(297,37,35),(298,5,30),(299,3,30),
     (300,7,2),(301,67,72),(302,31,4),(303,13,35),(304,71,6),(305,41,84),(306,13,43),
     (307,7,43),(308,31,4),(309,13,61),(310,3,66),(311,2,66),(312,5,83),(313,3,83),
     (314,7,2),(315,79,32),(316,47,138),(317,23,96),(318,7,2),(319,103,112),(320,7,2),
     (321,19,74),(322,59,26),(323,47,60),(324,7,2),(325,79,27),(326,13,94),(327,7,94),
     (328,17,3),(329,53,37),(330,17,3),(331,19,130),(332,19,26),(333,67,20),(334,17,3),
     (335,29,37),(336,5,45),(337,3,45),(338,7,2),(339,13,37),(340,71,6),(341,5,37),
     (342,29,155),(343,37,123),(344,7,2),(345,31,56),(346,53,62),(347,53,20),(348,17,3),
     (349,19,42),(350,19,19),(351,61,68),(352,3,167),(353,2,167),(354,7,2),(355,19,27),
     (356,7,2),(357,43,20),(358,5,163),(359,3,163),(360,7,2),(361,7,27),(362,31,4),
     (363,67,34),(364,11,131),(365,41,121),(366,7,2),(367,7,47),(368,19,98),(369,31,20),
     (370,17,3),(371,11,61),(372,5,131),(373,3,131),(374,7,2),(375,19,113),(376,17,3),
     (377,23,20),(378,11,147),(379,61,151),(380,7,2),(381,37,52),(382,3,137),(383,2,137),
     (384,17,3),(385,191,24),(386,7,2),(387,79,49),(388,71,6),(389,5,86),(390,7,2),
     (391,127,124),(392,13,20),(393,7,20),(394,41,69),(395,11,66),(396,7,2),(397,19,49),
     (398,31,4),(399,43,29),(400,3,53),(401,2,53),(402,19,45),(403,103,138),(404,7,2),
     (405,19,152),(406,5,126),(407,3,126),(408,7,2),(409,109,157),(410,13,125),(411,7,125),
     (412,29,29),(413,53,135),(414,17,3),(415,31,106),(416,7,2),(417,67,22),(418,17,3),
     (419,5,41),(420,23,148),(421,31,118),(422,13,77),(423,7,77),(424,41,36),(425,59,22),
     (426,7,2),(427,127,148),(428,7,2),(429,103,31),(430,11,128),(431,5,181),(432,11,114),
     (433,37,125),(434,67,47),(435,139,38),(436,17,3),(437,197,144),(438,7,2),(439,19,89),
     (440,7,2),(441,37,73),(442,23,101),(443,17,76),(444,71,6),(445,109,38),(446,7,2),
     (447,7,56),(448,17,3),(449,5,118),(450,7,2),(451,31,102),(452,19,37),(453,37,43),
     (454,71,6),(455,29,22),(456,7,2),(457,7,98),(458,37,91),(459,13,43),(460,11,103),
     (461,41,218),(462,29,101),(463,31,53),(464,7,2),(465,211,26),(466,5,166),(467,3,166),
     (468,7,2),(469,151,33),(470,7,2),(471,19,31),(472,29,31),(473,47,127),(474,7,2),
     (475,61,131),(476,13,22),(477,7,22),(478,11,49),(479,11,58),(480,17,3),(481,127,33),
     (482,199,10),(483,127,55),(484,17,3),(485,11,134),(486,7,2),(487,19,186),(488,31,4),
     (489,61,77),(490,23,226),(491,17,80),(492,31,4),(493,13,77),(494,7,2),(495,31,74),
     (496,17,3),(497,29,132),(498,7,2),(499,73,155),(500,13,95),(501,7,95),(502,3,157),
     (503,2,157),(504,17,3),(505,19,177),(506,7,2),(507,43,115),(508,17,3),(509,5,243),
     (510,7,2),(511,79,88)]

  have cert : ∀ t ∈ rows, let n := t.1; let q := t.2.1; let r := t.2.2
      let p := if n % 2 = 1 then n - 2*q else n - q
      marked q ∧ 2*q ≤ n ∧ marked p ∧ p ≠ 2 ∧
      ((num n q, den n) ∈ direct ∨
        (r^2 % den n = num n q % den n ∧ r.Coprime (den n))) := by decide +kernel

  have mem : n ∈ rows.map Prod.fst := by
    rw [show rows.map Prod.fst = List.range' 6 506 by decide +kernel]
    exact List.mem_range'_1.mpr (by omega)
  obtain ⟨⟨m,q,r⟩,hm,e⟩ := List.mem_map.mp mem
  change m = n at e
  subst m
  obtain ⟨a,b,c,d,h⟩ := cert (n,q,r) hm
  change 2*q ≤ n at b
  refine witness (q := q) (mem_filter.mpr ⟨mem_range.mpr (by omega), sound a, b, sound c, d⟩) ?_
  rcases h with h | ⟨he,hc⟩
  · exact actual h
  change r^2 % den n = num n q % den n at he
  have hm : (num n q : ℤ) % (den n : ℤ) = (r:ℤ)^2 % (den n : ℤ) := by exact_mod_cast he.symm
  change jacobiSym (num n q : ℤ) (den n) = 1
  rw [jacobiSym.mod_left' hm]
  exact jacobiSym.sq_one' (by simpa [Int.gcd_eq_natAbs] using hc)

-- Among odd candidates, zero forces p = q, hence n = 3q.
-- In the even case p is odd, q is odd, and p cannot divide q+1.
private theorem nonzero {n q : ℕ} (h : q ∈
    (range (n / 2 + 1)).filter fun q =>
      q.Prime ∧ 2*q ≤ n ∧ (if n % 2 = 1 then n - 2*q else n - q).Prime ∧
        (if n % 2 = 1 then n - 2*q else n - q) ≠ 2) (hne : q ≠ n/3) : jacobiSym ((if n % 2 = 1 then q else (q+1)/2 : ℕ) : ℤ) (if n % 2 = 1 then n else n+1) ≠ 0 := by
  obtain ⟨_,hq,hl,hp,ht⟩ := mem_filter.mp h
  apply jacobiSym.ne_zero
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_natCast]
  change Nat.Coprime (if n % 2 = 1 then q else (q+1)/2) (if n % 2 = 1 then n else n+1)
  by_cases he : n % 2 = 1
  · simp only [he, if_true] at hp ⊢
    apply hq.coprime_iff_not_dvd.mpr
    intro hdiv
    have eq := (hp.dvd_iff_eq hq.ne_one).mp (Nat.dvd_sub hdiv (dvd_mul_left q 2))
    omega
  simp only [he, if_false] at hp ht ⊢
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two ht
  have hq2 := hq.two_le
  have hdiv : (q+1)/2 ∣ q+1 := ⟨2, by omega⟩
  refine Nat.Coprime.of_dvd_left hdiv ?_
  rw [show n+1 = n-q + (q+1) by omega, Nat.coprime_add_self_right]
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨k,hk⟩
  have htwo : 2 ≤ k := by
    by_contra! hh
    interval_cases k <;> simp at hk <;> omega
  have := Nat.mul_le_mul_left (n-q) htwo
  omega

private theorem rich {n c : ℕ} (hn : 512 ≤ n)
    (h : (n : ℝ) / (4 * Real.log n ^ 2) ≤ (c : ℝ)) : 4 ≤ c := by
  have hN : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hx := Real.sq_sqrt (Nat.cast_nonneg n)
  have hb : (112:ℝ)/5 ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have hs : 0 < Real.sqrt n := by linarith
  have t := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt n / 16 by positivity)
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt (Nat.cast_nonneg n),
    show (16:ℝ) = 2^4 by norm_num, Real.log_pow] at t
  norm_num at t
  have hl : 7 * Real.log n ≤ 2 * Real.sqrt n := by linarith [Real.log_two_lt_d9]
  have hpos := Real.log_pos (show (1 : ℝ) < n by linarith)
  have bound := pow_le_pow_left₀ (by positivity) hl 2
  have h3 : (3:ℝ) < c := by
    apply lt_of_lt_of_le _ h
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  exact_mod_cast h3

/-- Odd nonsquare moduli: a one-sided estimate for a Jacobi-twisted prime representation sum. -/
def H1 : Prop :=
  ∀ n : ℕ, 512 ≤ n → n % 2 = 1 → ¬ IsSquare n →
    let C := (range (n / 2 + 1)).filter fun q =>
      q.Prime ∧ 2*q ≤ n ∧ (n - 2*q).Prime ∧ n - 2*q ≠ 2
    (-3) * (C.card : ℤ) < 4 * ∑ q ∈ C, jacobiSym (q : ℤ) n

/-- Even n: the character is shifted in both arguments. -/
def H2 : Prop :=
  ∀ n : ℕ, 512 ≤ n → n % 2 ≠ 1 → ¬ IsSquare (n+1) →
    let C := (range (n / 2 + 1)).filter fun q =>
      q.Prime ∧ 2*q ≤ n ∧ (n - q).Prime ∧ n - q ≠ 2
    (-3) * (C.card : ℤ) < 4 * ∑ q ∈ C, jacobiSym (((q+1)/2 : ℕ) : ℤ) (n+1)

theorem main : H1 → H2 → OMA.R_OeisA191004_conjecture_1_R2.H2 := by
  intro odd even n hn hab
  by_cases lo : n < 512
  · exact small hn lo
  have hi := Nat.le_of_not_gt lo
  let cand (n : ℕ) : Finset ℕ :=
    (range (n / 2 + 1)).filter fun q =>
      q.Prime ∧ 2*q ≤ n ∧ (if n % 2 = 1 then n - 2*q else n - q).Prime ∧
        (if n % 2 = 1 then n - 2*q else n - q) ≠ 2

  let num (n q : ℕ) := if n % 2 = 1 then q else (q+1)/2
  let den (n : ℕ) := if n % 2 = 1 then n else n+1
  let chi (n q : ℕ) := jacobiSym (num n q : ℤ) (den n)

  have count : 4 ≤ (cand n).card := rich hi hab
  have lower : -3 * ((cand n).card : ℤ) < 4 * ∑ q ∈ cand n, chi n q := by
    by_cases sq : IsSquare (den n)
    · obtain ⟨m,hm⟩ := sq
      have hpos : 0 ≤ ∑ q ∈ cand n, chi n q := by
        apply sum_nonneg
        intro q _
        change 0 ≤ jacobiSym (num n q : ℤ) (den n)
        rw [hm, ← pow_two, jacobiSym.pow_right]
        exact sq_nonneg _
      omega
    by_cases par : n % 2 = 1
    · simp only [den, par, if_true] at sq
      simpa only [cand, chi, num, den, par, if_true] using odd n hi par sq
    simp only [den, par, if_false] at sq
    simpa only [cand, chi, num, den, par, if_false] using even n hi par sq
  by_contra bad
  have upper : (∑ q ∈ cand n, chi n q) ≤
      ∑ q ∈ cand n, ((if q = n/3 then 1 else 0 : ℤ) - 1) := by
    refine sum_le_sum fun q hq => ?_
    have no : chi n q ≠ 1 := fun h => bad (witness hq h)
    have tri : chi n q = 0 ∨ chi n q = 1 ∨ chi n q = -1 := jacobiSym.trichotomy _ _
    split_ifs with he
    · omega
    · have : chi n q ≠ 0 := nonzero hq he
      omega
  rw [sum_sub_distrib, sum_ite_eq', sum_const, nsmul_eq_mul, mul_one] at upper
  split_ifs at upper <;> omega

end OMA.R_OeisA191004_conjecture_1_R2_H2_R1
