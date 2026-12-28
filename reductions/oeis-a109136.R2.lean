import OMAStatements.S_oeis_a109136

-- Reduction oeis-a109136.R2 of A109136
-- Source: https://oeis.org/A109136 (D. Taranovsky), A306394.
-- Credit: @Dugongue for the statement, @kumagi for #390733, #390776 and #390816.
-- Credit: @green1052 for the shifted union method in #222656.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a230219.R1.H1.lean

namespace OMA.R_oeis_a109136_R2
open Finset Filter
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
by a prime passes from the eighth power to the product, and all its
listed factors are themselves certified prime. -/
lemma surviving_prime (D : List ℕ) (i : ℕ) (hi : i < 3145728) (hip : 0 < i)
    (start : ℕ → ℕ) :
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (3145728/p)+1)) <<< start p
    let C := D.foldr (fun p v => mask p ||| v) 0
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
    ((List.range 2511).all (fun i =>
      decide (i ≤ 1 ∨ i%2=0 ∨ i ∣ D.prod^8)) = true ∧
    D.all (fun p => check p && decide (0 < start p ∧ start p < p ∧ p ∣ 2*start p+1)) = true) →
    C.testBit i = false → (2*i+1).Prime := by
  intro mask C check hD hC
  by_contra hn
  let d := (2*i+1).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd' : d ∣ 2*i+1 := Nat.minFac_dvd _
  have hs : d^2 ≤ 2*i+1 := Nat.minFac_sq_le_self (by omega) hn
  have hub : d < 2511 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have ho : d%2 ≠ 0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans hd'
    omega
  have hc := of_decide_eq_true (List.all_eq_true.mp hD.1 d (List.mem_range.mpr hub))
  have hne := hd.two_le
  have hdD : d ∣ D.prod := hd.dvd_of_dvd_pow
    ((hc.resolve_left (Nat.not_le.mpr hne)).resolve_left ho)
  obtain ⟨p,hp,hpd⟩ := (Nat.prime_iff.mp hd).dvd_prod_iff.mp hdD
  have ha := List.all_eq_true.mp hD.2 p hp
  rw [Bool.and_eq_true,decide_eq_true_eq] at ha
  have heq : d=p := ((Nat.dvd_prime (check_prime p ha.1)).mp hpd).resolve_left hd.ne_one
  have hpd' : p ∣ d := dvd_of_eq heq.symm
  have hodd : p%2 = 1 := by omega
  obtain ⟨hpos,hsmall,hstart⟩ := ha.2
  have he : 2*i+1 ≡ 2*start p+1 [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr (hpd'.trans hd')).trans
      (Nat.modEq_zero_iff_dvd.mpr hstart).symm
  have he' : 2*i ≡ 2*start p [MOD p] := Nat.ModEq.add_right_cancel' 1 he
  have hcop : p.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)
  have hm : i ≡ start p [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one he'
  have he' : i%p=start p := Eq.trans hm (Nat.mod_eq_of_lt hsmall)
  have hv := Nat.div_add_mod i p
  rw [he'] at hv
  have hlim : i/p < 2^(Nat.log2 (3145728/p)+1) :=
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

/-- With distinct shifts the second mask counts hits from two
different summands, even if their shifted masks overlap completely. -/
lemma double_hit (Z t : ℕ) (L : List ℕ) (h : L.Nodup) :
    let T := L.foldr (fun b (v : ℕ × ℕ) =>
      let z := Z <<< b
      (z ||| v.1,(z &&& v.1) ||| v.2)) (0,0)
    (T.1.testBit t = true → ∃ b ∈ L, (Z <<< b).testBit t = true) ∧
    (T.2.testBit t = true → ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧
      (Z <<< a).testBit t = true ∧ (Z <<< b).testBit t = true) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp h
    obtain ⟨one,two⟩ := ih hn
    simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
    constructor
    · rintro (h|h)
      · exact ⟨x,by simp,h⟩
      obtain ⟨b,hb,ht⟩ := one h
      exact ⟨b,by simp [hb],ht⟩
    rintro (⟨h1,h2⟩|h2)
    · obtain ⟨b,hb,ht⟩ := one h2
      exact ⟨x,by simp,b,by simp [hb],fun e => hx (e ▸ hb),h1,ht⟩
    obtain ⟨a,ha,b,hb,hn,ht⟩ := two h2
    exact ⟨a,by simp [ha],b,by simp [hb],hn,ht⟩

/- Index t corresponds to n=2t. A prime p=2i+1 contributes to
t=i+(q²+1)/2. I selects precisely the two admissible residue
classes. The first coverage test allows only q ≤ 827. The second
uses all shifts, but requires two hits outside the initial segment. -/
set_option maxHeartbeats 26000000 in
set_option maxRecDepth 24000 in
theorem certificate :
    ∃ A B D : List ℕ,
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
    let start := fun p : ℕ => (p-1)/2
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (3145728/p)+1)) <<< start p
    let C := D.foldr (fun p v => mask p ||| v) 0
    let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
    let J := ((2^3145727-1) <<< 1 : ℕ)
    let Z := orL B 1 ||| (J ^^^ (C &&& J))
    let E : List ℕ := [1,3,4,9,12,37,85,307,352,505,582,7527,10887,12238]
    let W := (List.range 1255).map fun j => 2*j^2
    let L := A.map fun q => (q^2+1)/2
    let F := (A.filter (fun q => decide (q ≤ 827))).map fun q => (q^2+1)/2
    let T := L.foldr (fun b (v : ℕ × ℕ) =>
      let z := Z <<< b
      (z ||| v.1,(z &&& v.1) ||| v.2)) (0,0)
    let X := Nat.rec (motive := fun _ => ℕ) 1 (fun j z => z ||| (z <<< (3*2^j))) 20
    let I := X ||| (X <<< 1)
    let S := orL F Z ||| orL E 1 ||| orL W 1
    let U := T.2 ||| (2^101783-1) ||| orL W 1
    A.all (fun q => check q && decide (q ≤ 859 ∧ q^2%2=1)) = true ∧
    B.all (fun b => decide (0 < b) && check (2*b+1)) = true ∧
    ((List.range 2511).all (fun i =>
      decide (i ≤ 1 ∨ i%2=0 ∨ i ∣ D.prod^8)) = true ∧
    D.all (fun p => check p && decide (0 < start p ∧ start p < p ∧ p ∣ 2*start p+1)) = true) ∧
    L.IsChain (· < ·) ∧ I &&& S = I ∧ I &&& U = I := by
  refine ⟨([
    [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73],
    [79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179],
    [181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283],
    [293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419],
    [421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547],
    [557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661],
    [673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811],
    [821,823,827,829,839,853,857,859]] : List (List ℕ)).flatten,
    ([
    [1,2,3,5,6,8,9,11,14,15,18,20,21,23,26,29,30,33,35,36],
    [39,41,44,48,50,51,53,54,56,63,65,68,69,74,75,78,81,83,86,89],
    [90,95,96,98,99,105,111,113,114,116,119,120,125,128,131,134,135,138,140,141],
    [146,153,155,156,158,165,168,173,174,176,179,183,186,189,191,194,198,200,204,209],
    [210,215,216,219,221,224,228,230,231,233,239,243,245,249,251,254,260,261,270,273],
    [278,281,284,285,288,293,296,299,300,303,306,308,309,315,320,321,323,326,329,330],
    [336,338,341,345,350,354,359,363,366,369,371,375,378,380,384,386,393,398,404,405],
    [410,411,413,414,419,426,428,429,431,438,440,441,443,453,455,459,464,468,470,473],
    [476,483,485,488,491,495,498,504,506,509,510,515,516,519,524,525,530,531,534,543],
    [545,546,548,551,554,558,561,564,575,576,581,585,590,593,596,600,606,608,611,614],
    [615,618,624,629,638,639,641,644,645,648,650,651,653,659,660,663,680,683,686,690],
    [699,704,711,713,714,716,719,723,725,726,729,735,740,741,743,744,746,749,755,761],
    [765,771,774,776,779,783,785,789,791,798,800,803,804,806,809,810,813,818,828,831],
    [833,834,846,848,849,854,860,861,866,870,873,876,879,888,891,893,894,900,905,911],
    [915,923,930,933,935,936,938,939,944,950,953,956,965,966,974,975,986,989,993,996],
    [998,999,1001,1005,1008,1013,1014,1019,1026,1031,1034,1040,1041,1043,1044,1049,1055,1056,1064,1065],
    [1068,1070,1071,1076,1080,1089,1101,1103,1106,1110,1118,1119,1121,1125,1133,1134,1136,1140,1143,1146],
    [1148,1154,1155,1166,1169,1170,1173,1175,1178,1185,1188,1190,1191,1194,1196,1199,1205,1208,1211,1218],
    [1220,1223,1229,1233,1236,1238,1251]] : List (List ℕ)).flatten,
    ([
    [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73],
    [79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179],
    [181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283],
    [293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419],
    [421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547],
    [557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661],
    [673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811],
    [821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947],
    [953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087],
    [1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229],
    [1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381],
    [1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523],
    [1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663],
    [1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823],
    [1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993],
    [1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131],
    [2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293],
    [2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437],
    [2441,2447,2459,2467,2473,2477,2503]] : List (List ℕ)).flatten,?_⟩
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem cover (t : ℕ) (hu : t < 3145728) (hr : (2*t)%3 ≠ 1)
    (hn : ¬ IsSquare (2*t)) :
    let G := fun q : ℕ => q.Prime ∧ ∃ p : ℕ, p.Prime ∧ 2*t=p+q^2
    (2*t ∈ ([2,8,18,24,74,170,614,704,1010,1164,15054,21774,24476] : List ℕ) ∨
      ∃ q ≤ 827, G q) ∧
    (203564 < 2*t → ∃ q ≤ 859, ∃ r ≤ 859, q ≠ r ∧ G q ∧ G r) := by
  intro G
  obtain ⟨A,B,D,h⟩ := certificate
  let start := fun p : ℕ => (p-1)/2
  let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
    (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (3145728/p)+1)) <<< start p
  let C := D.foldr (fun p v => mask p ||| v) 0
  let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
  let J := ((2^3145727-1) <<< 1 : ℕ)
  let Z := orL B 1 ||| (J ^^^ (C &&& J))
  let E : List ℕ := [1,3,4,9,12,37,85,307,352,505,582,7527,10887,12238]
  let W := (List.range 1255).map fun j => 2*j^2
  let L := A.map fun q => (q^2+1)/2
  let F := (A.filter (fun q => decide (q ≤ 827))).map fun q => (q^2+1)/2
  let T := L.foldr (fun b (v : ℕ × ℕ) =>
    let z := Z <<< b
    (z ||| v.1,(z &&& v.1) ||| v.2)) (0,0)
  let X := Nat.rec (motive := fun _ => ℕ) 1 (fun j z => z ||| (z <<< (3*2^j))) 20
  let I := X ||| (X <<< 1)
  let S := orL F Z ||| orL E 1 ||| orL W 1
  let U := T.2 ||| (2^101783-1) ||| orL W 1
  obtain ⟨ha,hb,hd,hL,hs,hu'⟩ := h
  have hi : I.testBit t = true := by
    have ht : X.testBit (3*(t/3)) = true := stride_bit 3 20 _ (by omega)
    unfold I
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases he : t%3=0
    · left
      rwa [show 3*(t/3)=t by omega] at ht
    right
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega, by rwa [show t-1=3*(t/3) by omega]⟩
  have get (M : ℕ) (h : I &&& (M ||| orL W 1) = I) : M.testBit t = true := by
    have hh := congrArg (fun w : ℕ => w.testBit t) h
    change (I &&& (M ||| orL W 1)).testBit t = I.testBit t at hh
    rw [Nat.testBit_and,hi,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at hh
    apply hh.resolve_right
    intro h'
    obtain ⟨j,_,hj⟩ := List.mem_map.mp (from_list W t h')
    apply hn
    rw [← hj]
    exact ⟨2*j, by ring⟩
  have good (q : ℕ) (hq : q ∈ A) (hz : (Z <<< ((q^2+1)/2)).testBit t = true) :
      q ≤ 859 ∧ G q := by
    have hq' := List.all_eq_true.mp ha q hq
    rw [Bool.and_eq_true,decide_eq_true_eq] at hq'
    obtain ⟨hqc,hq8,hq2⟩ := hq'
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hz
    obtain ⟨hle,hb'⟩ := hz
    let i := t-(q^2+1)/2
    change Z.testBit i = true at hb'
    have hi' : i < 3145728 := by unfold i; omega
    have hgood : 0 < i ∧ (2*i+1).Prime := by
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
    refine ⟨hq8,check_prime _ hqc,2*i+1,hpr,?_⟩
    unfold i
    omega
  constructor
  · have hh := get (orL F Z ||| orL E 1) hs
    rw [Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with h|h
    · obtain ⟨a,hm,hle,hb'⟩ := extract Z t F h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hq,hq8⟩ := List.mem_filter.mp hq
      exact Or.inr ⟨q,of_decide_eq_true hq8,(good q hq (by
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨hle,hb'⟩)).2⟩
    have he := from_list E t h
    by_cases he' : t=3
    · exact Or.inr ⟨2,by decide,Nat.prime_two,2,Nat.prime_two,by omega⟩
    left
    simp [E] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction
  intro ht
  have hh := get (T.2 ||| (2^101783-1)) hu'
  have skip (a b m : ℕ) (h : m ≤ b)
      (h' : (a ||| (2^m-1)).testBit b = true) : a.testBit b = true := by
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h'
    exact h'.resolve_right (by omega)
  obtain ⟨a,ha',b,hb',hne,h1,h2⟩ :=
    (double_hit Z t L (List.isChain_iff_pairwise.mp hL).nodup).2
      (skip T.2 t 101783 (by omega) hh)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb'
  obtain ⟨hq8,hg⟩ := good q hq h1
  obtain ⟨hr8,hg'⟩ := good r hr h2
  exact ⟨q,hq8,r,hr8,by rintro rfl; exact hne rfl,hg,hg'⟩

/- The thirteen exceptions have no representation. The optimal
bounds and the cutoff for two representations have separate witnesses. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 18000 in
lemma obstruction (n p q : ℕ)
    (hn : n ∈ ([2,8,18,24,74,170,614,704,1010,1164,15054,21774,24476,
      5550906,203564,5347274] : List ℕ))
    (hp : p.Prime) (hq : q.Prime) (he : n=p+q^2) :
    (n=5550906 ∧ 827 ≤ q) ∨ (n=203564 ∧ q=269) ∨
      (n=5347274 ∧ (q=229 ∨ 859 ≤ q)) := by
  let ok := fun p : ℕ =>
    if p ≤ 60 then decide p.Prime
    else if p ≤ 2510 then decide (p.gcd (Nat.factorial 60) = 1)
    else decide (p.gcd (Nat.factorial 2510) = 1)
  have nec (p : ℕ) (hp : p.Prime) : ok p = true := by
    unfold ok
    split
    · exact decide_eq_true hp
    split <;> exact decide_eq_true (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one
  have hc : ([2,8,18,24,74,170,614,704,1010,1164,15054,21774,24476,
      5550906,203564,5347274] : List ℕ).all (fun m =>
      (List.range 859).all fun x => !(ok x && ok (m-x^2)) ||
        decide ((m=5550906 ∧ 827 ≤ x) ∨ (m=203564 ∧ x=269) ∨
          (m=5347274 ∧ x=229))) = true := by
    unfold ok
    decide +kernel
  by_cases h : q < 859
  · have hh := List.all_eq_true.mp (List.all_eq_true.mp hc n hn) q (List.mem_range.mpr h)
    have eq : n-q^2=p := by omega
    simp [eq,nec _ hp,nec _ hq] at hh
    omega
  have hh := Nat.pow_le_pow_left (Nat.le_of_not_lt h) 2
  simp at hn
  omega

/-- Exact exception test on the finite interval. -/
theorem finite_classification (n : ℕ) (hu : n < 6291456) (he : Even n)
    (hr : n%3 ≠ 1) (hs : ¬ IsSquare n) :
    let G := fun q : ℕ => q.Prime ∧ ∃ p : ℕ, p.Prime ∧ n=p+q^2
    (n ∈ ([2,8,18,24,74,170,614,704,1010,1164,15054,21774,24476] : List ℕ)
      ↔ ¬ ∃ q, G q) ∧
    ((∃ q, G q) → ∃ q ≤ 827, G q) ∧
    (203564 < n → ∃ q ≤ 859, ∃ r ≤ 859, q ≠ r ∧ G q ∧ G r) := by
  obtain ⟨t,ht⟩ := he
  rw [← two_mul] at ht
  subst n
  intro G
  obtain ⟨h1,h2⟩ := cover t (by omega) hr hs
  have hn : 2*t ∈ ([2,8,18,24,74,170,614,704,1010,1164,15054,21774,24476] : List ℕ)
      → ¬ ∃ q, G q := by
    rintro h ⟨q,hq,p,hp,he⟩
    have hb := obstruction _ p q (List.mem_append_left [5550906,203564,5347274] h) hp hq he
    simp at h
    omega
  refine ⟨⟨hn,?_⟩,fun h => h1.resolve_left (fun he => hn he h),h2⟩
  intro h
  exact h1.resolve_right fun ⟨q,_,hg⟩ => h ⟨q,hg⟩

/-- Explicit attaining witnesses for the two caps. At the second
witness only 229 works below 859. At the cutoff only 269 works at all. -/
theorem sharp :
    let G := fun n q : ℕ => q.Prime ∧ ∃ p : ℕ, p.Prime ∧ n=p+q^2
    IsLeast {q | G 5550906 q} 827 ∧
    IsLeast {r | G 5347274 r ∧ ∃ q < r, G 5347274 q} 859 ∧
    (∀ q, G 203564 q ↔ q=269) := by
  intro G
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact ⟨check_prime _ (by decide +kernel),4866977,check_prime _ (by decide +kernel),by decide⟩
  · rintro q ⟨hq,p,hp,he⟩
    have := obstruction 5550906 p q (by decide) hp hq he
    omega
  · exact ⟨⟨check_prime _ (by decide +kernel),4609393,check_prime _ (by decide +kernel),by decide⟩,
      229,by decide,check_prime _ (by decide +kernel),5294833,check_prime _ (by decide +kernel),by decide⟩
  · rintro r ⟨⟨hr,p,hp,he⟩,q,hqr,hq,b,hb,hb'⟩
    have := obstruction 5347274 p r (by decide) hp hr he
    have := obstruction 5347274 b q (by decide) hb hq hb'
    omega
  intro q
  constructor
  · rintro ⟨hq,p,hp,he⟩
    have := obstruction 203564 p q (by decide) hp hq he
    omega
  rintro rfl
  exact ⟨check_prime _ (by decide +kernel),131203,check_prime _ (by decide +kernel),by decide⟩

lemma balanced (B q : ℕ) (hb : 3 ≤ B) (hu : q < 2*(B+1)^2) :
    let R := fun q : ℕ => 1 < q ∧ ∀ d : ℕ, 2 ≤ d → d ∣ q → d=q ∨ B < d
    let F := fun q : ℕ => ∃ u v : ℕ, u.Prime ∧ v.Prime ∧
      B < u ∧ u ≤ v ∧ v < 2*(B+1) ∧ u*v=q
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
    have hle : v < 2*(B+1) := by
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

/-- Exact identity for every n ≥ 18. Sieving n−q² to √(n/2)
allows just one type of composite, confined to q² < n/2. -/
lemma count_identity (n : ℕ) (hn : 18 ≤ n) :
    let B := (n/2).sqrt
    let C := (range (n.sqrt+1)).filter fun q =>
      q.Prime ∧ 1 < n-q^2 ∧ ∀ d : ℕ, 2 ≤ d → d ∣ n-q^2 → d=n-q^2 ∨ B < d
    let D := (range (n.sqrt+1)).filter fun q =>
      q.Prime ∧ 2*q^2 < n ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ B < u ∧
        u ≤ v ∧ v < 2*(B+1) ∧ u*v+q^2=n
    let R := (range (n.sqrt+1)).filter fun q => q.Prime ∧ (n-q^2).Prime
    C.card = R.card + D.card := by
  intro B C D R
  have hb : 3 ≤ B := Nat.le_sqrt.mpr (by omega)
  have hh : n < 2*(B+1)^2 := by
    have h : n/2 < (B+1)*(B+1) := Nat.lt_succ_sqrt _
    rw [sq]
    omega
  have hR : C.filter (fun q => (n-q^2).Prime) = R := by
    ext q
    simp only [C,R,mem_filter]
    constructor
    · rintro ⟨⟨h,hq,_⟩,hp⟩
      exact ⟨h,hq,hp⟩
    rintro ⟨h,hq,hp⟩
    refine ⟨⟨h,hq,hp.one_lt,?_⟩,hp⟩
    intro d hd hd'
    exact Or.inl (((Nat.dvd_prime hp).mp hd').resolve_left (by omega))
  have hD : C.filter (fun q => ¬ (n-q^2).Prime) = D := by
    ext q
    simp only [C,D,mem_filter]
    have hlim : n-q^2 < 2*(B+1)^2 := by omega
    constructor
    · rintro ⟨⟨h,hq,hg⟩,hp⟩
      obtain ⟨u,v,hu,hv,hbu,huv,hv',he⟩ := (balanced B (n-q^2) hb hlim hg).mp hp
      have hl : (B+1)*(B+1) ≤ u*v := Nat.mul_le_mul hbu (hbu.trans_le huv)
      have hpos := hg.1
      rw [sq] at hh
      exact ⟨h,hq,by omega,u,v,hu,hv,hbu,huv,hv',by omega⟩
    rintro ⟨h,hq,_,u,v,hu,hv,hbu,huv,hv',he⟩
    have eq : u*v = n-q^2 := by omega
    have hg : 1 < n-q^2 ∧ ∀ d : ℕ, 2 ≤ d → d ∣ n-q^2 → d=n-q^2 ∨ B < d := by
      rw [← eq]
      have hl : 2*2 ≤ u*v := Nat.mul_le_mul hu.two_le hv.two_le
      refine ⟨by omega,?_⟩
      intro d hd hd'
      have hp := Nat.minFac_prime (by omega : d ≠ 1)
      have hle := Nat.minFac_le (by omega : 0 < d)
      have hf := hp.dvd_mul.mp ((Nat.minFac_dvd d).trans hd')
      right
      rcases hf with hf | hf
      · have := ((Nat.dvd_prime hu).mp hf).resolve_left hp.ne_one
        omega
      have := ((Nat.dvd_prime hv).mp hf).resolve_left hp.ne_one
      omega
    exact ⟨⟨h,hq,hg⟩,(balanced B (n-q^2) hb hlim hg).mpr ⟨u,v,hu,hv,hbu,huv,hv',eq⟩⟩
  rw [← hR,← hD,card_filter_add_card_filter_not]

/-- Lower bound after removing residues for small proper divisors. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, Even n → n%3 ≠ 1 → ¬ IsSquare n →
  let B := (n/2).sqrt
  let K := n.sqrt / ((Nat.log2 n)^2 * (Nat.log2 n).sqrt)
  let C := (range (n.sqrt+1)).filter fun q =>
    q.Prime ∧ 1 < n-q^2 ∧ ∀ d : ℕ, 2 ≤ d → d ∣ n-q^2 → d=n-q^2 ∨ B < d
  K + 2 ≤ #C

/-- Upper bound counting only prime roots giving balanced products. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, Even n → n%3 ≠ 1 → ¬ IsSquare n →
  let B := (n/2).sqrt
  let K := n.sqrt / ((Nat.log2 n)^2 * (Nat.log2 n).sqrt)
  let D := (range (n.sqrt+1)).filter fun q =>
    q.Prime ∧ 2*q^2 < n ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ B < u ∧
      u ≤ v ∧ v < 2*(B+1) ∧ u*v+q^2=n
  D.card ≤ K

theorem two_roots (h1 : H1) (h2 : H2) :
    ∀ᶠ n : ℕ in atTop, Even n → n%3 ≠ 1 → ¬ IsSquare n →
    2 ≤ #((range (n.sqrt+1)).filter fun q => q.Prime ∧ (n-q^2).Prime) := by
  filter_upwards [h1,h2,eventually_ge_atTop 18] with n h1n h2n hn
  intro he hr hs
  have hc := h1n he hr hs
  have hd := h2n he hr hs
  have ht := count_identity n hn
  dsimp only at hc hd ht
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109136.main := by
  intro h1 h2
  filter_upwards [two_roots h1 h2] with n h
  intro he
  refine or_iff_not_imp_left.mpr fun hr => or_iff_not_imp_left.mpr fun hs => ?_
  obtain ⟨q,hq⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h he hr hs))
  obtain ⟨_,hq,hp⟩ := mem_filter.mp hq
  have := hp.one_lt
  exact ⟨n-q^2,q,hp,hq,by omega⟩

end OMA.R_oeis_a109136_R2
