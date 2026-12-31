import OMAReductions.R_oeis_a241927_R2

-- Reduction oeis-a241927.R2.H2.R1 of step oeis-a241927.R2.H2
-- Source: https://oeis.org/A241927 (V. Shevelev), A050376, A109136, A306394.
-- Credit: @QYshen-0521 for #225854 and the FD prime dichotomy.
-- Credit: @kumagi for the progression sieve in #388106.
-- Credit: @green1052 for the shifted union method in #222656.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a230219.R1.H1.lean

namespace OMA.R_oeis_a241927_R2_H2_R1
open OMA.S_oeis_a241927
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
    (start : ℕ → ℕ) :
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
    let C := D.foldr (fun p v => mask p ||| v) 0
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
    ((List.range 2511).all (fun i =>
      decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0 ∨ i ∣ D.prod^6)) = true ∧
    D.all (fun p => check p && decide (0 < start p ∧ start p < p ∧ p ∣ 6*start p-1)) = true) →
    C.testBit i = false → (6*i-1).Prime := by
  intro mask C check hD hC
  by_contra hn
  let d := (6*i-1).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd' : d ∣ 6*i-1 := Nat.minFac_dvd _
  have hs : d^2 ≤ 6*i-1 := Nat.minFac_sq_le_self (by omega) hn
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
  obtain ⟨hpos,hsmall,hstart⟩ := ha.2
  have he : 6*i-1 ≡ 6*start p-1 [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr (hpd'.trans hd')).trans
      (Nat.modEq_zero_iff_dvd.mpr hstart).symm
  have hwpos : 1 ≤ 6 := by omega
  have he' : 6*i ≡ 6*start p [MOD p] := by
    have hh := he.add_right 1
    rwa [Nat.sub_add_cancel (Nat.mul_pos hwpos hip),
      Nat.sub_add_cancel (Nat.mul_pos hwpos hpos)] at hh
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

/- A set bit at t records a representation of 6t. Shift the prime
mask for 6i−1 by (q²−1)/6. Handle the squares and the exceptional
indices separately by a sparse list of ordinary prime shifts. -/
set_option maxHeartbeats 22000000 in
set_option maxRecDepth 24000 in
theorem certificate :
    ∃ A B D P : List ℕ,
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
    let start := fun p : ℕ => ((6-p%6)*p+1)/6
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
    let C := D.foldr (fun p v => mask p ||| v) 0
    let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
    let J := ((2^1048575-1) <<< 1 : ℕ)
    let Z := orL B 1 ||| (J ^^^ (C &&& J))
    let E : List ℕ := [2,3,4,194,2509,3629]
    let U := E ++ ((List.range 418).map fun j => 6*(j+1)^2)
    let L := A.map fun q => (q^2-1)/6
    let S := orL L Z ||| orL U 1
    let I := ((2^1048574-1) <<< 2 : ℕ)
    A.all (fun q => check q && decide (5 ≤ q ∧ q ≤ 827 ∧ q^2%6=1)) = true ∧
    B.all (fun b => decide (0 < b) && check (6*b-1)) = true ∧
    ((List.range 2511).all (fun i =>
      decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0 ∨ i ∣ D.prod^6)) = true ∧
    D.all (fun p => check p && decide (0 < start p ∧ start p < p ∧ p ∣ 6*start p-1)) = true) ∧
    U.all (fun m => P.any fun p =>
      decide (p ≤ 227 ∧ p%3=2 ∧ p < 6*m) && check p && check (6*m-p)) = true ∧
    I &&& S = I := by
  refine ⟨([
    [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101],
    [103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229],
    [233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373],
    [379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521],
    [523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673],
    [677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]] : List (List ℕ)).flatten,
    ([
    [1,2,3,4,5,7,8,9,10,12,14,15,17,18,19,22,23,25,28,29,30,32,33,38],
    [39,40,42,43,44,45,47,49,52,53,58,59,60,64,65,67,70,72,74,75,77,78,80,82],
    [84,85,87,93,94,95,98,99,100,103,107,108,109,110,113,114,117,120,124,127,129,133,135,137],
    [138,140,143,144,147,148,152,155,157,158,159,162,163,164,169,170,172,175,177,182,183,184,185,192],
    [194,197,198,199,203,204,205,210,213,214,215,217,218,220,227,228,229,235,238,239,240,242,247,248],
    [249,250,252,254,259,260,262,264,267,268,269,270,273,278,283,285,287,289,298,302,304,308,312,313],
    [315,317,318,319,322,325,329,330,333,334,338,340,344,345,347,348,350,352,355,357,359,368,369,373],
    [374,378,379,383,385,389,390,392,393,397,399,400,402,403,404,407,408,410,413]] : List (List ℕ)).flatten,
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
    [2447,2459,2467,2473,2477,2503]] : List (List ℕ)).flatten,
    ([
    [5,11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,179,227]] : List (List ℕ)).flatten,?_⟩
  decide +kernel

/-- Two certificates for multiples of six. The first uses a bounded prime
square on every nonsquare outside the six listed indices. The second
uses an ordinary prime of residue two on the complementary inputs. -/
theorem cover (t : ℕ) (hl : 2 ≤ t) (hu : t < 1048576) :
    let U := [2,3,4,194,2509,3629] ++ ((List.range 418).map fun j => 6*(j+1)^2)
    (t ∉ U → ∃ p q : ℕ, p.Prime ∧ p%3=2 ∧ q.Prime ∧ 5 ≤ q ∧ q ≤ 827 ∧
      q^2%3=1 ∧ 6*t=p+q^2) ∧
    (t ∈ U → ∃ p b : ℕ, p.Prime ∧ p%3=2 ∧ p ≤ 227 ∧ b.Prime ∧ b%3=1 ∧ 6*t=p+b) := by
  intro U
  obtain ⟨A,B,D,P,h⟩ := certificate
  let start := fun p : ℕ => ((6-p%6)*p+1)/6
  let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
    (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
  let C := D.foldr (fun p v => mask p ||| v) 0
  let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
  let J := ((2^1048575-1) <<< 1 : ℕ)
  let Z := orL B 1 ||| (J ^^^ (C &&& J))
  let L := A.map fun q => (q^2-1)/6
  let S := orL L Z ||| orL U 1
  let I := ((2^1048574-1) <<< 2 : ℕ)
  obtain ⟨ha,hb,hd,hp,hs⟩ := h
  constructor
  · intro hnot
    have hi : I.testBit t = true := by
      unfold I
      rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
        decide_eq_true_eq,decide_eq_true_eq]
      omega
    change I &&& S = I at hs
    have hh := congrArg (fun w : ℕ => w.testBit t) hs
    change (I &&& S).testBit t = I.testBit t at hh
    unfold S at hh
    rw [Nat.testBit_and,hi,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at hh
    have ht := hh.resolve_right (fun h => hnot (from_list U t h))
    obtain ⟨a,hm,hle,hb'⟩ := extract Z t L ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    have hq' := List.all_eq_true.mp ha q hq
    rw [Bool.and_eq_true,decide_eq_true_eq] at hq'
    obtain ⟨hqc,hq5,hq8,hq6⟩ := hq'
    let i := t-(q^2-1)/6
    change Z.testBit i = true at hb'
    have hi' : i < 1048576 := by unfold i; omega
    have hgood : 0 < i ∧ (6*i-1).Prime := by
      unfold Z at hb'
      rw [Nat.testBit_or,Bool.or_eq_true] at hb'
      rcases hb' with hb'|hb'
      · have hx := List.all_eq_true.mp hb _ (from_list B i hb')
        rw [Bool.and_eq_true,decide_eq_true_eq] at hx
        exact ⟨hx.1,check_prime _ hx.2⟩
      rw [Nat.testBit_xor,Nat.testBit_and] at hb'
      have hg := (by decide : ∀ u v : Bool, (u ^^ (v && u)) = true →
        u=true ∧ v=false) _ _ hb'
      have hj := hg.1
      unfold J at hj
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hj
      exact ⟨hj.1,surviving_prime D i hi' hj.1 start hd hg.2⟩
    obtain ⟨hi0,hpr⟩ := hgood
    refine ⟨6*i-1,q,hpr,by omega,check_prime _ hqc,hq5,hq8,by omega,?_⟩
    unfold i at *
    omega
  · intro hm
    have ha := List.all_eq_true.mp hp t hm
    obtain ⟨p,_,hh⟩ := List.any_eq_true.mp ha
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨⟨hle,hr,hlt⟩,hc⟩,hc'⟩ := hh
    exact ⟨p,6*t-p,check_prime _ hc,hr,hle,check_prime _ hc',by omega,by omega⟩

lemma fd (p : ℕ) (hp : p.Prime) : IsFermiDiracPrime p :=
  ⟨p,0,hp,by simp⟩

lemma square_fd (p : ℕ) (hp : p.Prime) : IsFermiDiracPrime (p^2) :=
  ⟨p,1,hp,rfl⟩

lemma cases_fd {a : ℕ} (h : IsFermiDiracPrime a) :
    a.Prime ∨ ∃ u : ℕ, IsFermiDiracPrime u ∧ a=u^2 := by
  obtain ⟨p,k,hp,rfl⟩ := h
  cases k with
  | zero => exact Or.inl (by simpa)
  | succ k => exact Or.inr ⟨p^(2^k),⟨p,k,hp,rfl⟩,by rw [pow_succ 2 k,pow_mul]⟩

lemma sq3 (a : ℕ) : a^2%3=0 ∨ a^2%3=1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt a (by decide : 0 < 3)
  interval_cases a%3 <;> decide

lemma sq4 (a : ℕ) : a^2%4=0 ∨ a^2%4=1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt a (by decide : 0 < 4)
  interval_cases a%4 <;> decide

lemma ordinary {a : ℕ} (h : IsFermiDiracPrime a) (ha : a%3=2) : a.Prime := by
  rcases cases_fd h with hp|⟨u,_,rfl⟩
  · exact hp
  have := sq3 u
  omega

lemma no_six {a : ℕ} (ha : IsFermiDiracPrime a) (h2 : 2 ∣ a) (h3 : 3 ∣ a) : False := by
  obtain ⟨p,k,hp,rfl⟩ := ha
  have := (Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)
  have := (Nat.dvd_prime hp).mp (Nat.prime_three.dvd_of_dvd_pow h3)
  omega

/-- The difference of the two squares cannot have a nontrivial factor. -/
lemma rigid (m p q : ℕ) (hm : 6 ≤ m) (h3 : m%3=0)
    (hp : p.Prime) (hq : IsFermiDiracPrime q) (he : m^2=p+q^2) :
    q=m-1 ∧ p=2*m-1 ∧ q.Prime := by
  have ht : (m+q)*(m-q)=p := by rw [← Nat.sq_sub_sq,he]; omega
  have hd := (Nat.dvd_prime hp).mp (show m+q ∣ p from ⟨m-q,ht.symm⟩)
  have heq : m+q=p := by omega
  have hq1 : m-q=1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m+q) (by rw [mul_one,ht,heq])
  exact ⟨by omega,by omega,ordinary hq (by omega)⟩

lemma square_construction (m : ℕ) (hm : 6 ≤ m) :
    m^2 = 2*m-1+(m-1)^2 := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m)
  rw [ht,show 2*(1+t)-1=1+2*t by omega,show 1+t-1=t by omega]
  ring

/-- On squares of multiples of six, FD Goldbach is exactly ordinary
Goldbach with a single additional Sophie Germain possibility. -/
theorem fd_square_iff (m : ℕ) (hm : 6 ≤ m) (hd : 6 ∣ m) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ m^2=a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m^2=p+q) ∨
      ((m-1).Prime ∧ (2*m-1).Prime) := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    have step (p u : ℕ) (hp : p.Prime) (hu : IsFermiDiracPrime u) (he : m^2=p+u^2) :
        (m-1).Prime ∧ (2*m-1).Prime := by
      obtain ⟨hs,ht,hq⟩ := rigid m p u hm (by omega) hp hu he
      rwa [← hs,← ht, and_iff_left hp]
    rcases cases_fd ha with pa|⟨u,hu,rfl⟩ <;> rcases cases_fd hb with pb|⟨v,hv,rfl⟩
    · exact Or.inl ⟨a,b,pa,pb,h⟩
    · exact Or.inr (step a v pa hv h)
    · exact Or.inr (step b u pb hu (h.trans (add_comm ..)))
    have h12 : 12 ∣ m^2 := by
      obtain ⟨k,rfl⟩ := hd
      exact ⟨3*k^2,by ring⟩
    have := sq3 u
    have := sq3 v
    have := sq4 u
    have := sq4 v
    exact (no_six ha (by omega) (by omega)).elim
  rintro (⟨p,q,hp,hq,he⟩|⟨hp,hq⟩)
  · exact ⟨p,q,fd _ hp,fd _ hq,he⟩
  exact ⟨2*m-1,(m-1)^2,fd _ hq,square_fd _ hp,square_construction m hm⟩


lemma root_dvd (m : ℕ) (h : m^2%6=0) : 6 ∣ m := by
  rw [Nat.pow_mod] at h
  apply Nat.dvd_of_mod_eq_zero
  have := Nat.mod_lt m (by decide : 0 < 6)
  interval_cases m%6 <;> first | rfl | contradiction

lemma square_index (t : ℕ) (hl : 2 ≤ t) (hu : t < 1048576) :
    IsSquare (6*t) ↔ t ∈ ((List.range 418).map fun j => 6*(j+1)^2) := by
  rw [List.mem_map]
  constructor
  · intro h
    obtain ⟨m,hm⟩ := h.exists_sq
    obtain ⟨k,rfl⟩ := root_dvd m (by omega)
    have he : 6*k^2=t := by nlinarith
    have hk : k ≤ 418 := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      nlinarith
    have hp : 0 < k := by by_contra! h; interval_cases k; omega
    exact ⟨k-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hp,he]⟩
  rintro ⟨k,_,rfl⟩
  exact ⟨6*(k+1),by ring⟩

/-- Necessary conditions can certify failure even though the mask
construction only uses sufficient tests for primality. -/
lemma impossible (n p q : ℕ)
    (hn : n ∈ ([6,12,18,24,1164,15054,21774,5550906] : List ℕ))
    (hp : p.Prime) (hq : q.Prime) (hl : 5 ≤ q) (he : n=p+q^2) :
    827 ≤ q := by
  let ok := fun p : ℕ =>
    if p ≤ 60 then decide p.Prime
    else if p ≤ 2510 then decide (p.gcd (Nat.factorial 60) = 1)
    else decide (p.gcd (Nat.factorial 2510) = 1)
  have nec (p : ℕ) (hp : p.Prime) : ok p = true := by
    unfold ok
    split
    · exact decide_eq_true hp
    split <;> exact decide_eq_true (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one
  have hc : ([6,12,18,24,1164,15054,21774,5550906] : List ℕ).all (fun m =>
      (List.range 827).all fun x => !(decide (5 ≤ x) && ok x && ok (m-x^2))) = true := by
    unfold ok
    decide +kernel
  by_contra! h
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hc n hn) q (List.mem_range.mpr h)
  have eq : n-q^2=p := by omega
  simp [eq,hl,nec _ hp,nec _ hq] at hh

/-- The second uniform bound is necessary even if the second summand
can be any FD prime in the indicated representation. -/
theorem sharp_ordinary (p b : ℕ) (hp : p.Prime) (hr : p%3=2)
    (hb : IsFermiDiracPrime b) (he : 171396=p+b) : 227 ≤ p := by
  rcases cases_fd hb with hb|⟨u,hu,rfl⟩
  · by_contra! h
    have hc : (List.range 227).all (fun x => !(decide (x.Prime ∧ x%3=2) &&
        decide ((171396-x).gcd (Nat.factorial 420)=1))) = true := by decide +kernel
    have hh := List.all_eq_true.mp hc p (List.mem_range.mpr h)
    have hg := (hb.coprime_factorial_of_lt (show 420 < b by omega)).gcd_eq_one
    simp [hp,hr,show 171396-p=b by omega,hg] at hh
  obtain ⟨_,ht,_⟩ := rigid 414 p u (by decide) (by decide) hp hu he
  omega

/-- Only 6 and 12 can use a square of a prime below five. -/
lemma tiny (n p q : ℕ) (h6 : 6 ∣ n) (hp : p.Prime) (hq : q.Prime)
    (he : n=p+q^2) (hl : q < 5) : n=6 ∨ n=12 := by
  have hq2 := hq.two_le
  interval_cases q
  · norm_num at he
    have := (Nat.dvd_prime hp).mp (show 2 ∣ p by omega)
    omega
  · norm_num at he
    have := (Nat.dvd_prime hp).mp (show 3 ∣ p by omega)
    omega
  · exact absurd hq (by decide)

/-- The exact nonsquare exceptions in the zero residue class of A109136
below 6·2²⁰. The stronger bounded-square formulation also holds. -/
theorem exact_exceptions (n : ℕ) (hl : 6 ≤ n) (hu : n < 6291456)
    (hd : 6 ∣ n) (hs : ¬IsSquare n) :
    ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+q^2) ↔
      n ∉ ([18,24,1164,15054,21774] : List ℕ)) ∧
    ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ q ∧ q ≤ 827 ∧ n=p+q^2) ↔
      n ∉ ([6,12,18,24,1164,15054,21774] : List ℕ)) := by
  have aux : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ q ∧ q ≤ 827 ∧ n=p+q^2) ↔
      n ∉ ([6,12,18,24,1164,15054,21774] : List ℕ) := by
    constructor
    · rintro ⟨p,q,hp,hq,h5,_,he⟩ hn
      have he' : n ≤ 21774 := by simp at hn; omega
      have h := impossible n p q (by simp at hn ⊢; tauto) hp hq h5 he
      have := Nat.pow_le_pow_left h 2
      omega
    intro hn
    obtain ⟨t,rfl⟩ := hd
    simp at hn
    have ht : 2 ≤ t := by omega
    have ht' : t < 1048576 := by omega
    have hnot := mt (square_index t ht ht').mpr hs
    have hmem : t ∉ ([2,3,4,194,2509,3629] : List ℕ) := by simp; omega
    obtain ⟨p,q,hp,_,hq,h5,h8,_,he⟩ := (cover t ht ht').1
      (fun h => (List.mem_append.mp h).elim hmem hnot)
    exact ⟨p,q,hp,hq,h5,h8,he⟩
  refine ⟨⟨?_,?_⟩,aux⟩
  · rintro ⟨p,q,hp,hq,he⟩ hn
    by_cases h5 : q < 5
    · have := tiny n p q hd hp hq he h5
      simp at hn
      omega
    have h := impossible n p q (by simp at hn ⊢; tauto) hp hq (by omega) he
    have := Nat.pow_le_pow_left h 2
    simp at hn
    omega
  intro hn
  by_cases h6 : n=6
  · exact ⟨2,2,by decide,by decide,h6⟩
  by_cases h12 : n=12
  · exact ⟨3,3,by decide,by decide,h12⟩
  obtain ⟨p,q,hp,hq,_,_,he⟩ := aux.mpr (by simp [h6,h12]; simpa using hn)
  exact ⟨p,q,hp,hq,he⟩

theorem sharp_square_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (he : 5550906=p+q^2) : 827 ≤ q := by
  by_cases h5 : q < 5
  · have := tiny 5550906 p q (by decide) hp hq he h5
    omega
  exact impossible _ p q (by decide) hp hq (by omega) he

theorem attain :
    (5550906-827^2 : ℕ).Prime ∧ Nat.Prime 827 ∧
    (171396-227 : ℕ).Prime ∧ Nat.Prime 227 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply check_prime <;> decide +kernel

theorem nonsquare_witness : ¬ IsSquare (5550906 : ℕ) := by
  intro h
  obtain ⟨m,hm⟩ := h.exists_sq
  by_cases hx : m ≤ 2356
  · have := Nat.pow_le_pow_left hx 2
    omega
  have := Nat.pow_le_pow_left (by omega : 2357 ≤ m) 2
  omega


/-- The least uniform q bound for nonsquares after deleting the five exceptions. -/
theorem least_q (B : ℕ) :
    (∀ n : ℕ, 6 ≤ n → n < 6291456 → 6 ∣ n → ¬IsSquare n →
      n ∉ ([18,24,1164,15054,21774] : List ℕ) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ B ∧ n=p+q^2) ↔ 827 ≤ B := by
  constructor
  · intro h
    obtain ⟨p,q,hp,hq,hB,he⟩ := h 5550906 (by decide) (by decide) (by decide)
      nonsquare_witness (by decide)
    exact (sharp_square_prime p q hp hq he).trans hB
  intro hB n hl hu hd hs hnot
  by_cases h6 : n=6
  · exact ⟨2,2,by decide,by decide,by omega,h6⟩
  by_cases h12 : n=12
  · exact ⟨3,3,by decide,by decide,by omega,h12⟩
  obtain ⟨p,q,hp,hq,_,hle,he⟩ := (exact_exceptions n hl hu hd hs).2.mpr
    (by simp [h6,h12]; simpa using hnot)
  exact ⟨p,q,hp,hq,hle.trans hB,he⟩

/-- On the squares, 227 is optimal for the prime in residue two.
The lower bound even allows an arbitrary FD partner. -/
theorem least_p (B : ℕ) :
    (∀ n : ℕ, 12 ≤ n → n < 6291456 → 6 ∣ n → IsSquare n →
      ∃ p b : ℕ, p.Prime ∧ p%3=2 ∧ p ≤ B ∧ b.Prime ∧ b%3=1 ∧ n=p+b) ↔ 227 ≤ B := by
  constructor
  · intro h
    obtain ⟨p,b,hp,hr,hB,hb,_,he⟩ :=
      h 171396 (by decide) (by decide) (by decide) ⟨414,rfl⟩
    exact (sharp_ordinary p b hp hr (fd b hb) he).trans hB
  intro hB n hl hu hd hs
  obtain ⟨t,rfl⟩ := hd
  have ht : 2 ≤ t := by omega
  have ht' : t < 1048576 := by omega
  obtain ⟨p,b,hp,hr,hle,hb,hs',he⟩ :=
    (cover t ht ht').2 (List.mem_append.mpr (Or.inr ((square_index t ht ht').mp hs)))
  exact ⟨p,b,hp,hr,hle.trans hB,hb,hs',he⟩

/-- A109136 on large nonsquares divisible by six. -/
def H1 : Prop := ∀ n : ℕ, 6291456 ≤ n → 6 ∣ n → ¬IsSquare n →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+q^2

/-- Ordinary Goldbach only for the remaining large square arguments. -/
def H2 : Prop := ∀ m : ℕ, 6291456 ≤ m^2 → 6 ∣ m →
  ¬ ((m-1).Prime ∧ (2*m-1).Prime) →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m^2=p+q

/-- The square branch is necessary even for the parent step alone. -/
theorem necessary (h : OMA.R_oeis_a241927_R2.H2) : H2 := by
  intro m hu hd hnot
  have hm : 6 ≤ m := by
    by_contra! hh
    have := Nat.pow_le_pow_left (by omega : m ≤ 5) 2
    omega
  have h6 : 6 ∣ m^2 := dvd_pow hd (by decide)
  apply Or.resolve_right _ hnot
  apply (fd_square_iff m hm hd).mp
  by_cases hs : ∃ k t : ℕ, IsFermiDiracPrime t ∧ m^2=3^(2^k)+t
  · obtain ⟨k,t,ht,he⟩ := hs
    exact ⟨_,t,⟨3,k,Nat.prime_three,rfl⟩,ht,he⟩
  obtain ⟨p,b,hp,_,hb,_,he⟩ := h (m^2) (Nat.even_iff.mpr (by omega)) (by omega)
    (by omega) hs
  exact ⟨p,b,fd _ hp,hb,he⟩

/-- Full bounded part of the step, including the sharp alternative
of a small ordinary prime for square arguments and exceptions. -/
theorem bounded (n : ℕ) (hn : 12 ≤ n) (hd : 6 ∣ n) (hu : n < 6291456) :
    ∃ p b : ℕ, p.Prime ∧ p%3=2 ∧ IsFermiDiracPrime b ∧ b%3=1 ∧ n=p+b ∧
      ((b.Prime ∧ p ≤ 227) ∨ (∃ q : ℕ, q.Prime ∧ q ≤ 827 ∧ b=q^2)) := by
  obtain ⟨t,rfl⟩ := hd
  let U := [2,3,4,194,2509,3629] ++ ((List.range 418).map fun j => 6*(j+1)^2)
  have h := cover t (by omega) (by omega)
  by_cases ht : t ∈ U
  · obtain ⟨p,b,hp,hr,hl,hb,hs,he⟩ := h.2 ht
    exact ⟨p,b,hp,hr,fd _ hb,hs,he,Or.inl ⟨hb,hl⟩⟩
  obtain ⟨p,q,hp,hr,hq,_,hl,hs,he⟩ := h.1 ht
  exact ⟨p,q^2,hp,hr,square_fd _ hq,hs,he,Or.inr ⟨q,hq,hl,rfl⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a241927_R2.H2 := by
  intro h₁ h₂ n he hn h3 hnot
  rw [Nat.even_iff] at he
  have hd : 6 ∣ n := by omega
  have hl : 12 ≤ n := by
    by_contra! hh
    exact hnot ⟨0,3,fd _ Nat.prime_three,by norm_num; omega⟩
  by_cases hu : n < 6291456
  · obtain ⟨p,b,hp,hr,hb,hs,ht,_⟩ := bounded n hl hd hu
    exact ⟨p,b,hp,hr,hb,hs,ht⟩
  by_cases hs : IsSquare n
  · obtain ⟨m,rfl⟩ := hs.exists_sq
    have hm := root_dvd m (by omega)
    have hml : 6 ≤ m := by
      by_contra! hh
      have := Nat.pow_le_pow_left (by omega : m ≤ 5) 2
      omega
    by_cases hg : (m-1).Prime ∧ (2*m-1).Prime
    · have hr : (m-1)^2%3=1 := by
        rw [Nat.pow_mod,show (m-1)%3=2 by omega]
      exact ⟨2*m-1,(m-1)^2,hg.2,by omega,square_fd _ hg.1,hr,square_construction m hml⟩
    obtain ⟨p,q,hp,hq,ht⟩ := h₂ m (by omega) hm hg
    have hne : p%3 ≠ 0 := by
      intro hx
      have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hx)
      exact hnot ⟨0,q,fd _ hq,by norm_num; omega⟩
    rcases (show p%3=2 ∨ q%3=2 by omega) with hx|hx
    · exact ⟨p,q,hp,hx,fd _ hq,by omega,ht⟩
    exact ⟨q,p,hq,hx,fd _ hp,by omega,ht.trans (add_comm ..)⟩
  obtain ⟨p,q,hp,hq,ht⟩ := h₁ n (by omega) hd hs
  have hq3 : q^2%3=1 := by
    rcases sq3 q with hx|hx
    · have hdq : 3 ∣ q := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hx)
      have := (Nat.dvd_prime hq).mp hdq
      have := (Nat.dvd_prime hp).mp (show 3 ∣ p by omega)
      have : q=3 := by omega
      rw [this] at ht
      norm_num at ht
      omega
    exact hx
  exact ⟨p,q^2,hp,by omega,square_fd _ hq,hq3,ht⟩

end OMA.R_oeis_a241927_R2_H2_R1
