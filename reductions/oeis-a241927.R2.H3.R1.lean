import OMAReductions.R_oeis_a241927_R2

-- Reduction oeis-a241927.R2.H3.R1 of step oeis-a241927.R2.H3
-- Source: https://oeis.org/A241927 (V. Shevelev), A050376, A109136, A306394.
-- Credit: @kumagi for the threshold and square-shift arguments in #390776 and #390816.
-- Credit: @QYshen-0521 for #225854 and the FD prime dichotomy.
-- Credit: @kumagi for the progression sieve in #388106.
-- Credit: @green1052 for the shifted union method in #222656.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a230219.R1.H1.lean

namespace OMA.R_oeis_a241927_R2_H3_R1
open OMA.S_oeis_a241927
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

/- A new shift promotes a bit by one level exactly when it is set.
The filter counts hits with multiplicity until we prove the list has no repeats. -/

lemma thresholds (Z m : ℕ) (A : List ℕ) :
    let T := A.foldr (fun q (v : ℕ × ℕ) =>
      let t := Z <<< ((q^2-1)/6)
      (t ||| v.1, (t &&& v.1) ||| v.2)) (0,0)
    let k := (A.filter fun q => (Z <<< ((q^2-1)/6)).testBit m).length
    (T.1.testBit m = true ↔ 1 ≤ k) ∧ (T.2.testBit m = true ↔ 2 ≤ k) := by
  induction A with
  | nil => simp
  | cons q L ih =>
    dsimp only at ih
    obtain ⟨h1,h2⟩ := ih
    simp only [List.foldr_cons,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,
      Bool.and_eq_true,List.filter_cons]
    cases hx : (Z <<< ((q^2-1)/6)).testBit m with
    | false =>
      simp only [Bool.false_eq_true,if_false,false_or,false_and]
      exact ⟨h1,h2⟩
    | true =>
      simp only [if_true,List.length_cons,eq_self,true_or,true_and,true_iff,h1,h2]
      omega

/- For p = 6i+1 and q prime at least five, p+q² = 6t+2 exactly
when t is i shifted by (q²-1)/6. B restores the small primes which
would otherwise be crossed out by their own sieve progression. -/
set_option maxHeartbeats 22000000 in
set_option maxRecDepth 24000 in
theorem certificate (r : Bool) :
    ∃ A B D : List ℕ,
    let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
    let E : List ℕ := (if r then [0,1,2,3,4,5,6,7,8,12,13,16,17,18,19,23,24,28,32,42,47,48,52,56,57,68,79,82,102,108,112,117,137,152,168,227,257,259,264,292,322,334,412,477,502,567,628,1022,1062,1377,1384,1454,1744,1817,1832,1884,2644,2807,2952,3577,3841,3962,4079,4662,5262,6812,7812,9247,10332,33927] else [0,1,2,3,4,8,12,28,102,117,168,4079])
    let start := fun p : ℕ => ((p%6)*p-1)/6
    let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
      (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
    let C := D.foldr (fun p v => mask p ||| v) 0
    let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
    let J := ((2^1048575-1) <<< 1 : ℕ)
    let Z := orL B 1 ||| (J ^^^ (C &&& J))
    let T := A.foldr (fun q (v : ℕ × ℕ) =>
      let t := Z <<< ((q^2-1)/6)
      (t ||| v.1, (t &&& v.1) ||| v.2)) (0,0)
    let S := (if r then T.2 else T.1) ||| orL E 1
    let I := (2^1048576-1 : ℕ)
    A.Nodup ∧
    A.all (fun q => check q && decide (5 ≤ q ∧ q ≤ (if r then 859 else 641) ∧ q^2%6=1)) = true ∧
    B.all (fun b => decide (0 < b) && check (6*b+1)) = true ∧
    ((List.range 2511).all (fun i =>
      decide (i ≤ 1 ∨ i%2=0 ∨ i%3=0 ∨ i ∣ D.prod^6)) = true ∧
    D.all (fun p => check p && decide (start p < p ∧ p ∣ 6*start p+1)) = true) ∧
    I &&& S = I := by
  refine ⟨(if r then ([
    [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101],
    [103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229],
    [233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373],
    [379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521],
    [523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673],
    [677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839],
    [853,857,859]] : List (List ℕ)).flatten else ([
    [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101],
    [103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229],
    [233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373],
    [379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521],
    [523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641]] : List (List ℕ)).flatten),
    ([
    [1,2,3,5,6,7,10,11,12,13,16,17,18,21,23,25,26,27,30,32,33,35,37,38],
    [40,45,46,47,51,52,55,56,58,61,62,63,66,68,70,72,73,76,77,81,83,87,90,91],
    [95,96,100,101,102,103,105,107,110,112,115,118,121,122,123,125,126,128,131,135,137,138,142,143],
    [146,147,151,153,156,161,165,166,168,170,172,173,175,177,178,181,182,186,187,188,192,195,200,202],
    [205,206,208,213,215,216,217,220,221,230,233,237,238,241,242,243,245,247,248,255,257,258,261,263],
    [266,268,270,271,276,277,278,282,283,287,290,291,292,293,296,297,298,300,305,310,311,312,313,322],
    [325,331,332,333,335,336,338,342,347,348,352,355,356,357,360,363,367,370,373,375,378,380,381,382],
    [385,390,391,395,396,397,398,406,411,412,417]] : List (List ℕ)).flatten,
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
  cases r <;> decide +kernel


/-- The false branch counts one representation, the true branch two,
with distinct prime square roots q in each case. -/
theorem cover (r : Bool) (t : ℕ) (hu : t < 1048576)
    (hne : t ∉ ((if r then [0,1,2,3,4,5,6,7,8,12,13,16,17,18,19,23,24,28,32,42,47,48,52,56,57,68,79,82,102,108,112,117,137,152,168,227,257,259,264,292,322,334,412,477,502,567,628,1022,1062,1377,1384,1454,1744,1817,1832,1884,2644,2807,2952,3577,3841,3962,4079,4662,5262,6812,7812,9247,10332,33927] else [0,1,2,3,4,8,12,28,102,117,168,4079]) : List ℕ)) : (if r then 2 else 1) ≤ ((range ((if r then 859 else 641)+1)).filter (fun q : ℕ =>
      5 ≤ q ∧ q.Prime ∧ Nat.Prime (6*t+2-q^2))).card := by
  obtain ⟨A,B,D,h⟩ := certificate r
  let E : List ℕ := (if r then [0,1,2,3,4,5,6,7,8,12,13,16,17,18,19,23,24,28,32,42,47,48,52,56,57,68,79,82,102,108,112,117,137,152,168,227,257,259,264,292,322,334,412,477,502,567,628,1022,1062,1377,1384,1454,1744,1817,1832,1884,2644,2807,2952,3577,3841,3962,4079,4662,5262,6812,7812,9247,10332,33927] else [0,1,2,3,4,8,12,28,102,117,168,4079])
  let start := fun p : ℕ => ((p%6)*p-1)/6
  let mask := fun p : ℕ => (Nat.rec (motive := fun _ => ℕ) 1
    (fun j z => z ||| (z <<< (p*2^j))) (Nat.log2 (1048576/p)+1)) <<< start p
  let C := D.foldr (fun p v => mask p ||| v) 0
  let orL := fun (A : List ℕ) (M : ℕ) => A.foldr (fun b v => (M <<< b) ||| v) 0
  let J := ((2^1048575-1) <<< 1 : ℕ)
  let Z := orL B 1 ||| (J ^^^ (C &&& J))
  let T := A.foldr (fun q (v : ℕ × ℕ) =>
    let t := Z <<< ((q^2-1)/6)
    (t ||| v.1, (t &&& v.1) ||| v.2)) (0,0)
  let S := (if r then T.2 else T.1) ||| orL E 1
  let I := (2^1048576-1 : ℕ)
  obtain ⟨hnd,ha,hb,hd,hs⟩ := h
  have hi : I.testBit t = true := by
    unfold I
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hu
  change I &&& S = I at hs
  have hh := congrArg (fun w : ℕ => w.testBit t) hs
  change (I &&& S).testBit t = I.testBit t at hh
  unfold S at hh
  rw [Nat.testBit_and,hi,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at hh
  have ht := hh.resolve_right (fun h => hne (from_list E t h))
  let R := A.filter (fun q => (Z <<< ((q^2-1)/6)).testBit t)
  have hr : (if r then 2 else 1) ≤ R.length := by
    have H := thresholds Z t A
    split at ht
    · rw [if_pos (by assumption)]
      exact H.2.mp ht
    · rw [if_neg (by assumption)]
      exact H.1.mp ht
  rw [← List.toFinset_card_of_nodup (show R.Nodup from hnd.filter _)] at hr
  refine hr.trans (card_le_card ?_)
  intro q hq
  obtain ⟨hm,hq'⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hq'
  have qa := List.all_eq_true.mp ha q hm
  rw [Bool.and_eq_true,decide_eq_true_eq] at qa
  obtain ⟨hqc,hq5,hq8,hq6⟩ := qa
  let i := t-(q^2-1)/6
  have hb' : Z.testBit i = true := hq'.2
  have hi' : i < 1048576 := by unfold i; omega
  have hgood : (6*i+1).Prime := by
    unfold Z at hb'
    rw [Nat.testBit_or,Bool.or_eq_true] at hb'
    rcases hb' with hb'|hb'
    · have hx := List.all_eq_true.mp hb _ (from_list B i hb')
      rw [Bool.and_eq_true,decide_eq_true_eq] at hx
      exact check_prime _ hx.2
    rw [Nat.testBit_xor,Nat.testBit_and] at hb'
    have hg := (by decide : ∀ u v : Bool, (u ^^ (v && u)) = true →
      u=true ∧ v=false) _ _ hb'
    have hj := hg.1
    unfold J at hj
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hj
    exact surviving_prime D i hi' hj.1 start 1 (Or.inl rfl) hd hg.2
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hq8),hq5,check_prime _ hqc,?_⟩
  rwa [show 6*t+2-q^2=6*i+1 by unfold i; omega]


lemma monotone_count (t a b : ℕ) (hab : a ≤ b) :
    ((range (a+1)).filter (fun q : ℕ =>
      5 ≤ q ∧ q.Prime ∧ Nat.Prime (6*t+2-q^2))).card ≤ ((range (b+1)).filter (fun q : ℕ =>
      5 ≤ q ∧ q.Prime ∧ Nat.Prime (6*t+2-q^2))).card := by
  refine card_le_card ?_
  intro q h
  exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp
    (mem_filter.mp h).1) (Nat.add_le_add_right hab 1)),(mem_filter.mp h).2⟩

/- The same check proves the exact exception lists and the two
obstructions to improving the uniform square-root bounds. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem obstruction (r : Bool) (t B : ℕ)
    (hc : (t ∈ ((if r then [0,1,2,3,4,5,6,7,8,12,13,16,17,18,19,23,24,28,32,42,47,48,52,56,57,68,79,82,102,108,112,117,137,152,168,227,257,259,264,292,322,334,412,477,502,567,628,1022,1062,1377,1384,1454,1744,1817,1832,1884,2644,2807,2952,3577,3841,3962,4079,4662,5262,6812,7812,9247,10332,33927] else [0,1,2,3,4,8,12,28,102,117,168,4079]) : List ℕ) ∧ B ≤ 2510) ∨
      (t = (if r then 891212 else 820107) ∧ B < (if r then 859 else 641))) :
    ((range (B+1)).filter (fun q : ℕ =>
      5 ≤ q ∧ q.Prime ∧ Nat.Prime (6*t+2-q^2))).card < (if r then 2 else 1) := by
  let ok := fun p : ℕ =>
    if p ≤ 60 then decide p.Prime
    else if p ≤ 2510 then decide (p.gcd (Nat.factorial 60) = 1)
    else decide (p.gcd (Nat.factorial 2510) = 1)
  have nec (p : ℕ) (hp : p.Prime) : ok p = true := by
    unfold ok
    split
    · exact decide_eq_true hp
    split <;> exact decide_eq_true (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one

  let L (i m : ℕ) := (List.range m).filter fun q =>
    decide (5 ≤ q) && ok q && ok (6*i+2-q^2)
  have data :
      (∀ i ∈ ((if r then [0,1,2,3,4,5,6,7,8,12,13,16,17,18,19,23,24,28,32,42,47,48,52,56,57,68,79,82,102,108,112,117,137,152,168,227,257,259,264,292,322,334,412,477,502,567,628,1022,1062,1377,1384,1454,1744,1817,1832,1884,2644,2807,2952,3577,3841,3962,4079,4662,5262,6812,7812,9247,10332,33927] else [0,1,2,3,4,8,12,28,102,117,168,4079]) : List ℕ), i ≤ 33927 ∧ (L i 452).length < (if r then 2 else 1)) ∧
      (L (if r then 891212 else 820107) (if r then 859 else 641)).length < (if r then 2 else 1) := by
    unfold L ok
    cases r <;> decide +kernel
  obtain ⟨m,hlim,hsize⟩ : ∃ m : ℕ, (∀ q ≤ B, q^2 ≤ 6*t+2 → q < m) ∧
      (L t m).length < (if r then 2 else 1) := by
    rcases hc with ⟨hm,_⟩|⟨he,hl⟩
    · have hh := data.1 t hm
      refine ⟨452,?_,hh.2⟩
      intro q _ hs
      by_contra! hn
      have := Nat.pow_le_pow_left hn 2
      omega
    · exact ⟨(if r then 859 else 641),fun q h _ => lt_of_le_of_lt h hl,he.symm ▸ data.2⟩
  refine lt_of_le_of_lt ((card_le_card ?_).trans (L t m).toFinset_card_le) hsize
  intro q hq
  obtain ⟨hq,h5,hpr,hp⟩ := mem_filter.mp hq
  have := hp.two_le
  have hm := hlim q (Nat.le_of_lt_succ (mem_range.mp hq)) (by omega)
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hm,
    by simp only [decide_eq_true h5,nec _ hpr,nec _ hp,Bool.and_self]⟩)

theorem exact_exceptions (r : Bool) (t : ℕ) (ht : t < 1048576) :
    ((range (2510+1)).filter (fun q : ℕ =>
      5 ≤ q ∧ q.Prime ∧ Nat.Prime (6*t+2-q^2))).card < (if r then 2 else 1) ↔ t ∈ ((if r then [0,1,2,3,4,5,6,7,8,12,13,16,17,18,19,23,24,28,32,42,47,48,52,56,57,68,79,82,102,108,112,117,137,152,168,227,257,259,264,292,322,334,412,477,502,567,628,1022,1062,1377,1384,1454,1744,1817,1832,1884,2644,2807,2952,3577,3841,3962,4079,4662,5262,6812,7812,9247,10332,33927] else [0,1,2,3,4,8,12,28,102,117,168,4079]) : List ℕ) := by
  constructor
  · intro h
    by_contra hn
    exact (not_le.mpr h) ((cover r t ht hn).trans (monotone_count _ _ _ (by split <;> decide)))
  · intro h
    exact obstruction r t _ (Or.inl ⟨h,le_rfl⟩)

/-- Sharp bounds for the first and second distinct q, respectively.
The extremizers in n-coordinates are 4920644 and 5347274. -/
theorem optimal (r : Bool) (B : ℕ) :
    (∀ t : ℕ, t < 1048576 → (if r then 33927 else 4079) < t →
      (if r then 2 else 1) ≤ ((range (B+1)).filter (fun q : ℕ =>
      5 ≤ q ∧ q.Prime ∧ Nat.Prime (6*t+2-q^2))).card) ↔ (if r then 859 else 641) ≤ B := by
  constructor
  · intro h
    by_contra! hh
    have ha := h (if r then 891212 else 820107) (by cases r <;> decide)
      (by cases r <;> decide)
    exact (not_le.mpr (obstruction r _ B (Or.inr ⟨rfl,hh⟩))) ha
  intro h t ht hl
  have he : ∀ i ∈ ((if r then [0,1,2,3,4,5,6,7,8,12,13,16,17,18,19,23,24,28,32,42,47,48,52,56,57,68,79,82,102,108,112,117,137,152,168,227,257,259,264,292,322,334,412,477,502,567,628,1022,1062,1377,1384,1454,1744,1817,1832,1884,2644,2807,2952,3577,3841,3962,4079,4662,5262,6812,7812,9247,10332,33927] else [0,1,2,3,4,8,12,28,102,117,168,4079]) : List ℕ), i ≤ (if r then 33927 else 4079) := by
    cases r <;> decide +kernel
  exact (cover r t ht (fun ht => (not_le.mpr hl) (he t ht))).trans (monotone_count t _ _ h)


/-- In this progression q = 2 cannot work, while q = 3 gives exactly
one additional representation when n - 9 is prime. -/
lemma extra (t : ℕ) (ht : t < 1048576) :
    ((range (6*t+3)).filter (fun q : ℕ => q.Prime ∧ Nat.Prime (6*t+2-q^2))).card =
      ((range (2510+1)).filter (fun q : ℕ =>
      5 ≤ q ∧ q.Prime ∧ Nat.Prime (6*t+2-q^2))).card + if Nat.Prime (6*t+2-9) then 1 else 0 := by
  let S := (range (6*t+3)).filter (fun q : ℕ => q.Prime ∧ Nat.Prime (6*t+2-q^2))
  let M := ((range (2510+1)).filter (fun q : ℕ =>
      5 ≤ q ∧ q.Prime ∧ Nat.Prime (6*t+2-q^2)))
  have sub : M ⊆ S := by
    intro q h
    obtain ⟨_,h5,hp,hq⟩ := mem_filter.mp h
    have := hq.two_le
    have hh : q^2 ≤ 6*t+2 := by omega
    exact mem_filter.mpr ⟨mem_range.mpr (by nlinarith),hp,hq⟩
  have small (q : ℕ) (h : q ∈ S) : q ∈ M ∨ (q=3 ∧ Nat.Prime (6*t+2-9)) := by
    obtain ⟨_,hp,hq⟩ := mem_filter.mp h
    have := hq.two_le
    have hh : q^2 ≤ 6*t+2 := by omega
    by_cases ha : q=3
    · subst q
      exact Or.inr ⟨rfl,hq⟩
    have h5 : 5 ≤ q := by
      rcases hp.eq_two_or_odd with he|he
      · subst q
        norm_num at hh hq
        rcases hq.eq_two_or_odd with h|h <;> omega
      · have := hp.two_le
        omega
    left
    refine mem_filter.mpr ⟨mem_range.mpr ?_,h5,hp,hq⟩
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  change S.card = M.card + _
  split
  next h =>
    have eq : S = insert 3 M := by
      ext q
      rw [mem_insert]
      constructor
      · intro hq
        exact (small q hq).elim Or.inr (fun e => Or.inl e.1)
      rintro (rfl|hq)
      · apply mem_filter.mpr
        refine ⟨mem_range.mpr ?_,Nat.prime_three,h⟩
        have := h.two_le
        omega
      exact sub hq
    have h3 : 3 ∉ M := fun h => (by decide : ¬ 5 ≤ 3) (mem_filter.mp h).2.1
    rw [eq,card_insert_of_notMem h3]
  next h =>
    have he : S = M := Subset.antisymm (fun q hq =>
      (small q hq).resolve_right (fun e => h e.2)) sub
    rw [he,add_zero]

/- With q unrestricted there are eight omissions and 45 singletons.
The lists consist of indices t, where the input is 6t+2. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted (t : ℕ) (ht : t < 1048576) :
    let R := (range (6*t+3)).filter (fun q : ℕ => q.Prime ∧ Nat.Prime (6*t+2-q^2))
    (R.card < 1 ↔ t ∈ ([0,1,12,28,102,117,168,4079] : List ℕ)) ∧
    (R.card < 2 ↔ t ∈ ([0,1,2,3,4,7,8,12,17,28,32,42,47,52,56,57,82,102,112,117,137,152,168,227,257,259,264,292,322,412,477,502,567,1022,1062,1377,1454,1817,1832,1884,2644,2807,2952,3577,3962,4079,4662,5262,6812,7812,9247,10332,33927] : List ℕ)) := by
  dsimp only
  rw [extra t ht]
  let E : List ℕ := [0,1,2,3,4,5,6,7,8,12,13,16,17,18,19,23,24,28,32,42,47,48,52,56,57,68,79,82,102,108,112,117,137,152,168,227,257,259,264,292,322,334,412,477,502,567,628,1022,1062,1377,1384,1454,1744,1817,1832,1884,2644,2807,2952,3577,3841,3962,4079,4662,5262,6812,7812,9247,10332,33927]
  let Z : List ℕ := [0,1,2,3,4,8,12,28,102,117,168,4079]
  let E' : List ℕ := [0,1,2,3,4,7,8,12,17,28,32,42,47,52,56,57,82,102,112,117,137,152,168,227,257,259,264,292,322,412,477,502,567,1022,1062,1377,1454,1817,1832,1884,2644,2807,2952,3577,3962,4079,4662,5262,6812,7812,9247,10332,33927]
  let Z' : List ℕ := [0,1,12,28,102,117,168,4079]
  have he : ((range (2510+1)).filter (fun q : ℕ =>
      5 ≤ q ∧ q.Prime ∧ Nat.Prime (6*t+2-q^2))).card < 2 ↔ t ∈ E := exact_exceptions true t ht
  have hz : ((range (2510+1)).filter (fun q : ℕ =>
      5 ≤ q ∧ q.Prime ∧ Nat.Prime (6*t+2-q^2))).card < 1 ↔ t ∈ Z := exact_exceptions false t ht
  by_cases h : t ∈ E
  · let check := fun a : ℕ =>
      if a ≤ 60 then decide a.Prime
      else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
      else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
    have test : ∀ i ∈ E,
        (i ∈ Z' ↔ i ∈ Z ∧ check (6*i+2-9) ≠ true) ∧
        (i ∈ E' ↔ i ∈ Z ∨ check (6*i+2-9) ≠ true) := by
      dsimp [Z,E,Z',E',check]
      decide +kernel
    have good : check (6*t+2-9) = true ↔ Nat.Prime (6*t+2-9) := by
      refine ⟨check_prime _,?_⟩
      intro hp
      unfold check
      split
      · exact decide_eq_true hp
      split <;> exact decide_eq_true ⟨by omega,(hp.coprime_factorial_of_lt (by omega)).gcd_eq_one⟩
    obtain ⟨h1,h2⟩ := test t h
    simp only [ne_eq,good,← hz] at h1 h2
    rw [show t ∈ ([0,1,12,28,102,117,168,4079] : List ℕ) ↔ _ from h1,show t ∈ ([0,1,2,3,4,7,8,12,17,28,32,42,47,52,56,57,82,102,112,117,137,152,168,227,257,259,264,292,322,412,477,502,567,1022,1062,1377,1454,1817,1832,1884,2644,2807,2952,3577,3962,4079,4662,5262,6812,7812,9247,10332,33927] : List ℕ) ↔ _ from h2]
    have := he.mpr h
    by_cases hp : Nat.Prime (6*t+2-9)
    · rw [if_pos hp]; simp only [hp,not_true_eq_false,and_false,or_false]
      exact ⟨iff_of_false (not_lt.mpr (Nat.le_add_left 1 _)) id,Nat.succ_lt_succ_iff⟩
    · rw [if_neg hp]; simp only [hp,not_false_eq_true,and_true,or_true]
      exact ⟨Iff.rfl,iff_true_intro this⟩
  · have hs : (∀ i ∈ Z', i ∈ E) ∧ (∀ i ∈ E', i ∈ E) := by
      dsimp [E,Z',E']
      decide +kernel
    have h1 : t ∉ ([0,1,12,28,102,117,168,4079] : List ℕ) := fun e => h (hs.1 _ e)
    have h2 : t ∉ ([0,1,2,3,4,7,8,12,17,28,32,42,47,52,56,57,82,102,112,117,137,152,168,227,257,259,264,292,322,412,477,502,567,1022,1062,1377,1454,1817,1832,1884,2644,2807,2952,3577,3962,4079,4662,5262,6812,7812,9247,10332,33927] : List ℕ) := fun e => h (hs.2 _ e)
    have := mt he.mp h
    exact ⟨iff_of_false (by omega) h1,iff_of_false (by omega) h2⟩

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


lemma square_fermi {a : ℕ} (ha : IsFermiDiracPrime a) : IsFermiDiracPrime (a^2) := by
  obtain ⟨p,k,hp,rfl⟩ := ha
  exact ⟨p,k+1,hp,by rw [pow_succ 2 k,pow_mul]⟩

open Filter
open scoped Topology

/-- Both summands composite forces an FD square pair. Each root of
size at most m is either prime or a square with root at most √m. -/
theorem pair_bound (N : ℕ) :
    ((range (N+1)).filter (fun n => (∃ u v : ℕ, IsFermiDiracPrime u ∧ IsFermiDiracPrime v ∧ n=u^2+v^2))).card ≤
      (N.sqrt.primeCounting+N.sqrt.sqrt+1)^2 := by
  let m := N.sqrt
  let T := m.primesLE ∪ (range (m.sqrt+1)).image (fun t => t^2)
  have mem (a : ℕ) (ha : IsFermiDiracPrime a) (hu : a^2 ≤ N) : a ∈ T := by
    have h : a ≤ m := Nat.le_sqrt.mpr (by rwa [← pow_two])
    rcases cases_fd ha with hp|⟨b,_,rfl⟩
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h,hp⟩)
    exact mem_union_right _ (mem_image.mpr ⟨b,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_sqrt.mpr (by rwa [← pow_two]))),rfl⟩)
  have size : T.card ≤ m.primeCounting+m.sqrt+1 := by
    refine (card_union_le ..).trans ?_
    rw [Nat.primesLE_card_eq_primeCounting,add_assoc]
    exact Nat.add_le_add_left (card_image_le.trans (card_range _).le) _
  let S := (T ×ˢ T).image (fun z : ℕ × ℕ => z.1^2+z.2^2)
  have bd : S.card ≤ (m.primeCounting+m.sqrt+1)^2 := by
    refine card_image_le.trans ?_
    rw [card_product,pow_two]
    exact Nat.mul_le_mul size size
  refine (card_le_card ?_).trans bd
  intro n hn
  obtain ⟨hl,u,v,hu,hv,rfl⟩ := mem_filter.mp hn
  have := mem_range.mp hl
  exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨mem u hu (by omega),mem v hv (by omega)⟩,rfl⟩

/-- The relative size of the possible root set tends to zero. -/
lemma roots_sparse :
    Tendsto (fun m : ℕ => ((m.primeCounting+m.sqrt+1 : ℕ) : ℝ)/m) atTop (𝓝 0) := by
  let C : ℝ := Real.log 4 + 1
  have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hc
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp hc
  have h1 : Tendsto (fun n : ℕ => C / Real.log n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hl.inv_tendsto_atTop.const_mul C
  have h2 : Tendsto (fun n : ℕ => 2 / Real.sqrt n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hs.inv_tendsto_atTop.const_mul 2
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ (by simpa using h1.add h2)
  have hcheb := hc.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  filter_upwards [hcheb,hc.eventually_gt_atTop 0,hs.eventually_ge_atTop 1,
    hl.eventually_gt_atTop 0] with n hp hn hsq hlog
  rw [Nat.floor_natCast] at hp
  have hnat : (n.sqrt : ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hroot : (n.sqrt : ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by positivity) hn.le).mpr hnat
  change (n.primeCounting : ℝ) ≤ C*n/Real.log n at hp
  calc
    _ ≤ (C*n/Real.log n + 2*Real.sqrt n)/n := by
      apply (div_le_div_iff_of_pos_right hn).mpr
      push_cast
      linarith
    _ = _ := by
      have hs0 : 0 < Real.sqrt n := by linarith
      rw [add_div]
      congr 1
      · field_simp
      · field_simp
        nlinarith [Real.sq_sqrt hn.le]

theorem pair_density :
    Tendsto (fun N : ℕ => (((range (N+1)).filter (fun n => (∃ u v : ℕ, IsFermiDiracPrime u ∧ IsFermiDiracPrime v ∧ n=u^2+v^2))).card : ℝ)/N)
      atTop (𝓝 0) := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b*b)] with n hn
    exact Nat.le_sqrt.mpr hn
  have h := (roots_sparse.comp hs).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ h
  filter_upwards [hs.eventually_ge_atTop 1] with N hn
  have hs' : 0 < (N.sqrt : ℝ) := by exact_mod_cast (show 0 < N.sqrt by omega)
  have hsq : (N.sqrt : ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  simp only [Function.comp_apply,div_pow]
  exact div_le_div₀ (by positivity) (by exact_mod_cast pair_bound N) (by positivity) hsq


/-- All exceptional inputs removed before requiring an ordinary prime
form a set of natural density zero, even without a residue restriction. -/
theorem discarded_density :
    Tendsto (fun N : ℕ => (((range (N+1)).filter (fun n => (∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) ∨ (∃ u v : ℕ, IsFermiDiracPrime u ∧ IsFermiDiracPrime v ∧ n=u^2+v^2))).card : ℝ)/N)
      atTop (𝓝 0) := by
  have h := FDThreeSparse.shifted_set_density.add pair_density
  rw [zero_add] at h
  apply squeeze_zero (fun _ => by positivity) _ h
  intro N
  simp only [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [filter_or]
  exact card_union_le ..

lemma square_cases (a : ℕ) :
    (a%2=0 ∧ (a^2%8=0 ∨ a^2%8=4)) ∨ (a%2=1 ∧ a^2%8=1) := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt a (by decide : 0 < 8)
  rw [show a%2=(a%8)%2 by omega]
  interval_cases a%8 <;> decide

lemma even_fermi {a : ℕ} (ha : IsFermiDiracPrime a) (he : a%2=0) :
    ∃ j : ℕ, a=2^(2^j) := by
  obtain ⟨p,k,hp,rfl⟩ := ha
  have hd := Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero he)
  have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
  exact ⟨k,by rw [h]⟩

lemma binary_iff (n : ℕ) (hn : n%4=0) :
    (∃ u v : ℕ, IsFermiDiracPrime u ∧ IsFermiDiracPrime v ∧ n=u^2+v^2) ↔ (∃ j k : ℕ, n = (2^(2^j))^2 + (2^(2^k))^2) := by
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    have := square_cases u
    have := square_cases v
    obtain ⟨j,rfl⟩ := even_fermi hu (by omega)
    obtain ⟨k,rfl⟩ := even_fermi hv (by omega)
    exact ⟨j,k,rfl⟩
  · rintro ⟨j,k,rfl⟩
    exact ⟨_,_,⟨2,j,Nat.prime_two,rfl⟩,⟨2,k,Nat.prime_two,rfl⟩,rfl⟩

lemma no_pair (n : ℕ) (hn : n%24=14) : ¬ (∃ u v : ℕ, IsFermiDiracPrime u ∧ IsFermiDiracPrime v ∧ n=u^2+v^2) := by
  rintro ⟨u,v,_,_,rfl⟩
  have := square_cases u
  have := square_cases v
  omega

lemma use_pair (n : ℕ) (hn : n%3=2) (h : (∃ u v : ℕ, IsFermiDiracPrime u ∧ IsFermiDiracPrime v ∧ n=u^2+v^2)) : (∃ a b : ℕ, IsFermiDiracPrime a ∧ a%3=1 ∧ IsFermiDiracPrime b ∧ b%3=1 ∧ n=a+b) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  have := sq3 u
  have := sq3 v
  exact ⟨_,_,square_fermi hu,by omega,square_fermi hv,by omega,rfl⟩


lemma odd_prime {p : ℕ} (hp : p.Prime) (hr : p%3=1) : p%2=1 := by
  rcases hp.eq_two_or_odd with h|h
  · omega
  exact h

/-- If there is a nonprime it must be an odd square and hence one
modulo eight. When both are primes we can choose either orientation. -/
lemma orient (n : ℕ) (he : n%2=0) (h : (∃ a b : ℕ, IsFermiDiracPrime a ∧ a%3=1 ∧ IsFermiDiracPrime b ∧ b%3=1 ∧ n=a+b)) (hs : ¬ (∃ u v : ℕ, IsFermiDiracPrime u ∧ IsFermiDiracPrime v ∧ n=u^2+v^2))
    (R : ℕ → Prop)
    (both : ∀ a b : ℕ, a%3=1 → a%2=1 → b%3=1 → b%2=1 → n=a+b → R a ∨ R b)
    (one : ∀ a b : ℕ, a%3=1 → a%2=1 → b%8=1 → n=a+b → R a) :
    ∃ p b : ℕ, p.Prime ∧ R p ∧ IsFermiDiracPrime b ∧ n=p+b := by
  obtain ⟨a,b,ha,ha3,hb,hb3,hn⟩ := h
  rcases cases_fd ha with hpa|⟨u,hu,hu'⟩ <;>
    rcases cases_fd hb with hpb|⟨v,hv,hv'⟩
  · rcases both a b ha3 (odd_prime hpa ha3) hb3 (odd_prime hpb hb3) hn with h|h
    · exact ⟨a,b,hpa,h,hb,hn⟩
    · exact ⟨b,a,hpb,h,ha,by omega⟩
  · have hodd := odd_prime hpa ha3
    have := square_cases v
    exact ⟨a,b,hpa,one a b ha3 hodd (by omega) hn,hb,hn⟩
  · have hodd := odd_prime hpb hb3
    have := square_cases u
    exact ⟨b,a,hpb,one b a hb3 hodd (by omega) (by omega),ha,by omega⟩
  · exact (hs ⟨u,v,hu,hv,by omega⟩).elim

/-- The only possible all-composite escape here is a sum of
two even Fermi-Dirac powers of two. -/
def H1 : Prop :=
  ∀ n : ℕ, 6291458 ≤ n → (n%24=8 ∨ n%24=20) →
    ¬ (∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) → ¬ (∃ j k : ℕ, n = (2^(2^j))^2 + (2^(2^k))^2) →
    ∃ p b : ℕ, p.Prime ∧ p%12=7 ∧ IsFermiDiracPrime b ∧ n=p+b

/-- No two squares sum to six modulo eight. -/
def H2 : Prop :=
  ∀ n : ℕ, 6291458 ≤ n → n%24=14 → ¬ (∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) →
    ∃ p b : ℕ, p.Prime ∧ (p%24=7 ∨ p%24=13 ∨ p%24=19) ∧ IsFermiDiracPrime b ∧ n=p+b

/-- Here an odd square pair may also resolve the input directly. -/
def H3 : Prop :=
  ∀ n : ℕ, 6291458 ≤ n → n%24=2 → ¬ (∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) → ¬ (∃ u v : ℕ, IsFermiDiracPrime u ∧ IsFermiDiracPrime v ∧ n=u^2+v^2) →
    ∃ p b : ℕ, p.Prime ∧ (p%24=1 ∨ p%24=7 ∨ p%24=13) ∧ IsFermiDiracPrime b ∧ n=p+b

theorem necessary (h : OMA.R_oeis_a241927_R2.H3) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · intro n hl hn h3 hb
    have hw := h n (Nat.even_iff.mpr (by omega)) (by omega) (by omega) h3
    refine orient n (by omega) hw (fun e => hb ((binary_iff n (by omega)).mp e))
      (fun p => p%12=7) ?_ ?_ <;> intros <;> omega
  · intro n hl hn h3
    have hw := h n (Nat.even_iff.mpr (by omega)) (by omega) (by omega) h3
    refine orient n (by omega) hw (no_pair n hn)
      (fun p => p%24=7 ∨ p%24=13 ∨ p%24=19) ?_ ?_ <;> intros <;> omega
  · intro n hl hn h3 hs
    have hw := h n (Nat.even_iff.mpr (by omega)) (by omega) (by omega) h3
    refine orient n (by omega) hw hs
      (fun p => p%24=1 ∨ p%24=7 ∨ p%24=13) ?_ ?_ <;> intros <;> omega


/-- Recover the two residues in the original target. -/
lemma use_prime (n p b : ℕ) (hn : n%3=2) (hp : p.Prime) (hr : p%3=1)
    (hb : IsFermiDiracPrime b) (he : n=p+b) : (∃ a b : ℕ, IsFermiDiracPrime a ∧ a%3=1 ∧ IsFermiDiracPrime b ∧ b%3=1 ∧ n=a+b) :=
  ⟨p,b,fd _ hp,hr,hb,by omega,he⟩

/- Of the twelve missing inputs for the first square representation,
2 lies outside the problem, 8 is 4+4 and every other one admits an
ordinary Goldbach representation with 7 or 13. -/
set_option maxRecDepth 24000 in
lemma small_exceptions (n : ℕ) (hn : 4 ≤ n) (hm : n%3=2) (t : ℕ) (he : n=6*t+2)
    (ht : t ∈ ([0,1,2,3,4,8,12,28,102,117,168,4079] : List ℕ)) : (∃ a b : ℕ, IsFermiDiracPrime a ∧ a%3=1 ∧ IsFermiDiracPrime b ∧ b%3=1 ∧ n=a+b) := by
  by_cases h : t=1
  · exact use_pair n hm ⟨2,2,fd _ Nat.prime_two,fd _ Nat.prime_two,by omega⟩
  let check := fun a : ℕ =>
    if a ≤ 60 then decide a.Prime
    else if a ≤ 2510 then decide (a ≤ 60^2 ∧ a.gcd (Nat.factorial 60) = 1)
    else decide (a ≤ 2510^2 ∧ a.gcd (Nat.factorial 2510) = 1)
  have data : ∀ i ∈ ([0,1,2,3,4,8,12,28,102,117,168,4079] : List ℕ), 2 ≤ i →
      ∃ p ∈ ([7,13] : List ℕ), p.Prime ∧ p%3=1 ∧ p ≤ 6*i+2 ∧ check (6*i+2-p) = true := by
    unfold check
    decide +kernel
  obtain ⟨p,_,hp,hr,hp',hp''⟩ := data _ ht (by omega)
  exact use_prime n p _ hm hp hr (fd _ (check_prime _ hp'')) (by omega)

theorem bounded (n : ℕ) (hn : 4 ≤ n) (h6 : n%6=2) (hu : n < 6291458) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ a%3=1 ∧ IsFermiDiracPrime b ∧ b%3=1 ∧ n=a+b) := by
  let t := n/6
  have he : n=6*t+2 := by dsimp [t]; omega
  have hm : n%3=2 := by omega
  by_cases ht : t ∈ ([0,1,2,3,4,8,12,28,102,117,168,4079] : List ℕ)
  · exact small_exceptions n hn hm t he ht
  have h := cover false t (by omega) ht
  obtain ⟨q,hq⟩ := card_pos.mp h
  obtain ⟨_,h5,hq',hp⟩ := mem_filter.mp hq
  rw [← he] at hp
  have h2 := hp.two_le
  have h3 := sq3 q
  have hnd : ¬ 3 ∣ q := Nat.prime_three.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes Nat.prime_three hq').mpr (by omega))
  have hs : q^2%3 ≠ 0 := fun h => hnd (Nat.prime_three.dvd_of_dvd_pow
    (Nat.dvd_of_mod_eq_zero h))
  exact use_prime n (n-q^2) (q^2) hm hp (by omega) (square_fd _ hq') (by omega)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a241927_R2.H3 := by
  intro h₁ h₂ h₃ n he hn hm h3
  rw [Nat.even_iff] at he
  by_cases hl : n < 6291458
  · exact bounded n hn (by omega) hl
  by_cases hs : (∃ u v : ℕ, IsFermiDiracPrime u ∧ IsFermiDiracPrime v ∧ n=u^2+v^2)
  · exact use_pair n hm hs
  rcases (show (n%24=8 ∨ n%24=20) ∨ n%24=14 ∨ n%24=2 by omega) with h|h|h
  · obtain ⟨p,b,hp,hr,hb,heq⟩ := h₁ n (by omega) h h3
      (fun e => hs ((binary_iff n (by omega)).mpr e))
    exact use_prime n p b hm hp (by omega) hb heq
  · obtain ⟨p,b,hp,hr,hb,heq⟩ := h₂ n (by omega) h h3
    exact use_prime n p b hm hp (by omega) hb heq
  · obtain ⟨p,b,hp,hr,hb,heq⟩ := h₃ n (by omega) h h3 hs
    exact use_prime n p b hm hp (by omega) hb heq

theorem exact_reduction : OMA.R_oeis_a241927_R2.H3 ↔ H1 ∧ H2 ∧ H3 :=
  ⟨necessary,fun ⟨h₁,h₂,h₃⟩ => main h₁ h₂ h₃⟩

end OMA.R_oeis_a241927_R2_H3_R1
