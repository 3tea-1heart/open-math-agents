import OMAReductions.R_oeis_a341883_R1

-- Reduction oeis-a341883.R1.H2.R1 of step oeis-a341883.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a341883_R1_H2_R1

open OMA.S_oeis_a341883 OMA.R_oeis_a341883_R1
open Finset
/-
Divide the odd diagonal entries by two, rounding down. The target
in these coordinates is n−1. Monotonicity shows that the first t+w
entries suffice to find every normalized entry below t+w.

A contains these values, and B is their set of distinct pair sums.
Each row R x records the positions hit by x+B in the interval of w
consecutive targets beginning at t. At scale b the intervals start
at b^8 and advance by w=b+2 until the next eighth power.

The first estimate is a count over the whole interval. The second
controls overlap across distinct rows relative to the product of
their sizes. If one position were uncovered, Cauchy–Schwarz on the
other w−1 positions would force more overlap. No cyclic wrap occurs.

The initial interval is certified separately. Each positive entry
in the trace must equal the current stride. A zero ends the pass
only after the next stride is too large to affect the retained
prefix. Completing enough passes identifies these entries with
the diagonal. Three rounds of shifting and union of bits certify
all sums up to the first interval needed in the tail.
-/
/-- Bulk count of distinct pair sums in the translated intervals. -/
def H1 : Prop :=
  ∀ b q : ℕ, 3≤b →
    let w := b+2
    let t := b^8+w*q
    63056≤t → t<(b+1)^8 →
    let A := ((range (t+w)).image (fun i => generation i i/2)).filter (fun x => x<t+w)
    let B := (A ×ˢ A).image (fun p => p.1+p.2)
    let R := fun x : ℕ => (range w).filter (fun j => t+j ∈ B.image (fun y => x+y))
    A.card+w^2 ≤ ∑ a ∈ A, (R a).card

/-- Bound on excess intersections of distinct translated rows. -/
def H2 : Prop :=
  ∀ b q : ℕ, 3≤b →
    let w := b+2
    let t := b^8+w*q
    63056≤t → t<(b+1)^8 →
    let A := ((range (t+w)).image (fun i => generation i i/2)).filter (fun x => x<t+w)
    let B := (A ×ˢ A).image (fun p => p.1+p.2)
    let R := fun x : ℕ => (range w).filter (fun j => t+j ∈ B.image (fun y => x+y))
    w^2 * (∑ a ∈ A, ∑ b ∈ A.erase a, (R a ∩ R b).card) ≤
      w * (∑ a ∈ A, ∑ b ∈ A.erase a, (R a).card * (R b).card) +
      A.card * ∑ a ∈ A, (R a).card


lemma rank_lt {k n i : ℕ} (hk : 1<k) (hi : i<n-n/k) :
    i+i/(k-1)<n := by
  have h : n<(n/k+1)*k := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have b : i/(k-1)<n/k+1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have e : (n/k+1)*(k-1)+(n/k+1)=(n/k+1)*k := by
      rw [←Nat.mul_succ, show (k-1).succ=k by omega]
    omega
  omega

lemma rounds_add (a : ℕ → ℕ) (s i j : ℕ) :
    sieveRounds a s (i+j) = sieveRounds (sieveRounds a s i) (s+i) j := by
  induction i generalizing a s with
  | zero => simp [sieveRounds]
  | succ i ih =>
    rw [Nat.succ_add,sieveRounds,sieveRounds,ih]
    rw [show s+1+i=s+i.succ by omega]

lemma rounds_mono (a : ℕ → ℕ) (s r : ℕ) (ha : StrictMono a) :
    StrictMono (sieveRounds a s r) := by
  induction r generalizing s a with
  | zero => exact ha
  | succ r ih =>
    rw [sieveRounds]
    apply ih
    intro i j hij
    apply ha
    exact Nat.add_lt_add_of_lt_of_le hij (Nat.div_le_div_right hij.le)

lemma prefix_rounds (g i r : ℕ) (hr : i < r) :
    sieveRounds (generation g) (g+1) r i = generation (g+1) i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [rounds_add]
  exact sieveRounds_eq_of_lt _ _ _ _ (sieveRounds_ge _ _ _ (generation_ge g)) (by omega)

lemma gen_mono (g : ℕ) : StrictMono (generation g) := by
  induction g with
  | zero => exact fun i j h => Nat.succ_lt_succ h
  | succ g ih =>
    intro i j h
    rw [←prefix_rounds g i (j+1) (by omega),←prefix_rounds g j (j+1) (by omega)]
    exact rounds_mono _ _ _ ih h

lemma no_change {a : ℕ → ℕ} (ha : StrictMono a) (s n : ℕ)
    (i : ℕ) (hi : i+1 < a s) : sieveRounds a s n i = a i := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    have hm : StrictMono (deleteEvery a (a s)) := rounds_mono a s 1 ha
    have hl : a s < deleteEvery a (a s) (s+1) := by
      exact ha ((Nat.lt_succ_self s).trans_le (Nat.le_add_right _ _))
    rw [sieveRounds,ih hm _ (hi.trans hl),deleteEvery_eq_of_lt hi]

lemma finish_round {g r i : ℕ}
    (h : i+1 < sieveRounds (generation g) (g+1) r (g+1+r)) :
    sieveRounds (generation g) (g+1) r i = generation (g+1) i := by
  rw [←prefix_rounds g i (r+(i+1)) (by omega),rounds_add]
  exact (no_change (rounds_mono _ _ _ (gen_mono g)) _ _ _ h).symm
lemma fold_property {α β : Type} (P : α → Prop) (op : α → β → α)
    (step : ∀ a b, P a → P (op a b)) (L : List β) (a : α) (ha : P a) :
    P (L.foldl op a) := by
  induction L generalizing a with
  | nil => exact ha
  | cons x xs ih => exact ih _ (step a x ha)

lemma trace_ok (M : ℕ) (data : List ℕ) :
  let go := fun (state : Option ((ℕ → ℕ) × ℕ × ℕ × ℕ)) (p : ℕ) =>
    match state with
    | none => none
    | some (f,g,j,v) =>
      if p=0 then
        if v≤j ∨ v<f j then some (f,g+1,g+2,v) else none
      else
        if j<v ∧ f j=p then some (deleteEvery f p,g,j+1,v-v/p) else none
  let P := fun (st : Option ((ℕ → ℕ) × ℕ × ℕ × ℕ)) =>
    match st with
    | none => True
    | some (f,g,j,v) =>
      ∃ r : ℕ, j=g+1+r ∧
      ∀ i, i<v → f i=sieveRounds (generation g) (g+1) r i
  P (data.foldl go (some (fun i : ℕ => i+1,0,1,M))) := by
  intro go P
  apply fold_property
  · rintro (_ | ⟨f,g,j,v⟩) p good
    · exact True.intro
    change ∃ r : ℕ, j=g+1+r ∧ ∀ i, i<v → f i=sieveRounds (generation g) (g+1) r i at good
    obtain ⟨r,rfl,hf⟩ := good
    let a := sieveRounds (generation g) (g+1) r
    let s := g+1+r
    have hs : s+1 ≤ a s := sieveRounds_ge _ _ _ (generation_ge g) _
    dsimp only [go]
    split
    · split
      next end_pass =>
        have more : v<a s := by
          by_cases h : s<v
          · have e : f s=a s := hf _ h
            exact e ▸ end_pass.resolve_left (by exact Nat.not_le.mpr h)
          · omega
        refine ⟨0,rfl,?_⟩
        intro i hi
        exact (hf i hi).trans (finish_round (by exact Nat.lt_of_le_of_lt hi more))
      next => exact True.intro
    · split
      next valid =>
        have small : s<v := valid.1
        have e : a s=p := (hf s small).symm.trans valid.2
        have hp : 1<p := by unfold s at *; omega
        refine ⟨r+1,by omega,?_⟩
        intro i hi
        rw [rounds_add]
        change f (i+i/(p-1)) = a (i+i/(a s-1))
        rw [e]
        exact hf _ (rank_lt hp hi)
      next => exact True.intro
  · exact ⟨0,rfl,fun _ _ => rfl⟩
lemma odd_diag (i : ℕ) : generation i i%2=1 := by
  by_cases h : i=0
  · subst i
    rfl
  obtain ⟨j,e⟩ := generation_mem_range_of_le (show 1 ≤ i by omega) i
  rw [←e]
  change sieveRounds (deleteEvery (generation 0) 2) 2 j j%2=1
  obtain ⟨k,ek⟩ := sieveRounds_mem_range j (deleteEvery (generation 0) 2) 2 j
  rw [←ek]
  change (k+k/1+1)%2=1
  rw [Nat.div_one]
  omega

lemma diag_mono : StrictMono (fun i => generation i i/2) := by
  intro i j h
  have lt := gen_mono j h
  rw [generation_eq_diag h.le] at lt
  have oi := odd_diag i
  have oj := odd_diag j
  dsimp
  omega

lemma shift_hit (f : ℕ → ℕ) (v a n : ℕ)
    (h : ((List.range v).foldl (fun b i => b ||| (a <<< (f i/2))) 0).testBit n) :
    ∃ i < v, ∃ u, u+f i/2=n ∧ a.testBit u := by
  induction v with
  | zero => simp at h
  | succ v ih =>
    rw [List.range_succ,List.foldl_append] at h
    simp only [List.foldl_cons,List.foldl_nil,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨h,e⟩
    · obtain ⟨i,hi,u,hu,b⟩ := ih h
      exact ⟨i,by omega,u,hu,b⟩
    · exact ⟨v,by omega,_,Nat.sub_add_cancel h,e⟩

lemma sound_bits (v n : ℕ) (f : ℕ → ℕ)
    (ok : ∀ i, i<v → f i=generation i i)
    (h : let c := fun (a : ℕ) => (List.range v).foldl (fun b i => b ||| (a <<< (f i/2))) 0
         (c (c (c 1))).testBit n) :
    ∃ i j k : ℕ, generation i i/2+generation j j/2+generation k k/2=n := by
  dsimp only at h
  obtain ⟨k,hk,m,em,hm⟩ := shift_hit _ _ _ _ h
  obtain ⟨j,hj,l,el,hl⟩ := shift_hit _ _ _ _ hm
  obtain ⟨i,hi,o,eo,ho⟩ := shift_hit _ _ _ _ hl
  change (2^0 : ℕ).testBit o=true at ho
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at ho
  refine ⟨i,j,k,?_⟩
  rw [←ok i hi,←ok j hj,←ok k hk]
  omega

lemma certify (M L B : ℕ) (data : List ℕ)
    (checked :
      let go := fun (state : Option ((ℕ → ℕ) × ℕ × ℕ × ℕ)) (p : ℕ) =>
        match state with
        | none => none
        | some (f,g,j,v) =>
          if p=0 then
            if v≤j ∨ v<f j then some (f,g+1,g+2,v) else none
          else
            if j<v ∧ f j=p then some (deleteEvery f p,g,j+1,v-v/p) else none
      let combine := fun (f : ℕ → ℕ) (v : ℕ) (a : ℕ) =>
        (List.range v).foldl (fun b i => b ||| (a <<< (f i/2))) 0
      let initial := some (fun i : ℕ => i+1,0,1,M)
      (match data.foldl go initial with
      | none => false
      | some (f,g,j,v) =>
        let c := combine f v
        decide (v=L ∧ v≤g ∧ j=g+1 ∧ c (c (c 1)) % 2^B=2^B-1)) = true) :
    ∀ n<B, ∃ i j k : ℕ, generation i i/2+generation j j/2+generation k k/2=n := by
  intro n hn
  have valid := trace_ok M data
  dsimp only at checked valid
  split at checked
  next => contradiction
  next f g j v he =>
    rw [he] at valid
    rw [decide_eq_true_eq] at checked
    obtain ⟨_,vg,hj,bits⟩ := checked
    have same : ∀ i, i<v → f i=generation i i := by
      obtain ⟨r,e,hf⟩ := valid
      have hr : r=0 := by omega
      subst r
      intro i hi
      exact (hf i hi).trans (generation_eq_diag (by omega : i≤g))
    apply sound_bits v n f same
    have h := congrArg (fun t : ℕ => t.testBit n) bits
    rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true hn,
        Bool.true_and] at h
    exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma initial_segment :
    ∀ n<63060, ∃ i j k : ℕ, generation i i/2+generation j j/2+generation k k/2=n := by
  exact certify 65535 234 63060 [
    2,5,7,11,13,17,21,23,25,31,35,41,43,45,47,55,57,63,65,73,
    75,83,87,95,97,101,105,107,113,123,127,131,133,141,143,147,151,153,161,175,
    177,183,185,197,201,211,213,215,217,227,233,235,237,251,255,265,267,271,273,275,
    281,301,305,311,315,321,323,325,333,335,337,355,357,363,367,385,387,391,395,397,
    407,421,423,425,431,443,447,451,461,463,467,473,475,483,485,497,501,503,515,527,
    531,545,551,555,561,565,571,577,583,587,597,603,623,625,631,633,635,651,653,657,
    665,673,675,677,683,691,695,711,713,723,725,737,741,747,753,757,763,777,781,795,
    805,811,813,815,823,841,843,847,851,861,865,877,885,887,893,911,917,923,931,941,
    945,947,951,955,963,965,973,981,983,985,987,993,1011,1017,1021,1041,1043,1045,1063,1067,
    1071,1081,1085,1097,1105,1111,1127,1131,1133,1137,1141,1147,1157,1173,1177,1191,1193,1195,1197,1213,
    1217,1221,1225,1227,1235,1243,1251,1263,1265,1273,1277,1285,1297,1317,1321,1337,1341,1347,1351,1355,
    1361,1367,1373,1377,1391,1401,1405,1417,1423,1425,1431,1443,1445,1457,1465,1477,1481,1483,1491,1497,
    1501,1515,1517,1531,1533,1543,1547,1551,1565,1577,1585,1593,1603,1613,1615,1623,1627,1631,1641,1645,
    1653,1655,1671,1691,1701,1711,1717,1721,1723,1735,1737,1753,1757,1771,1777,1781,1797,1803,1805,1821,
    1837,1841,1843,1845,1847,1861,1865,1875,1877,1893,1895,1901,1903,1907,1917,1925,1927,1935,1937,1961,
    1967,1977,1981,1991,1995,2001,2013,2023,2025,2033,2035,2043,2047,2055,2065,2067,2071,2073,2085,2093,
    2103,2127,2135,2143,2153,2157,2165,2171,2173,2175,2187,2197,2201,2225,2227,2253,2257,2263,2265,2283,
    2285,2293,2295,2301,2313,2315,2323,2335,2347,2357,2363,2367,2381,2385,2387,2401,2405,2411,2425,2433,
    2437,2445,2451,2453,2457,2477,2481,2485,2493,2505,2507,2511,2513,2523,2525,2545,2555,2561,2565,2573,
    2583,2591,2597,2607,2611,2615,2625,2635,2643,2663,2673,2681,2687,2697,2701,2721,2737,2741,2751,2761,
    2767,2775,2785,2793,2795,2803,2807,2813,2817,2837,2841,2845,2847,2855,2863,2871,2875,2877,2881,2897,
    2901,2907,2917,2961,2965,2967,2971,2975,2977,2987,2995,3003,3011,3015,3033,3035,3051,3053,3055,3067,
    3071,3081,3085,3087,3097,3117,3121,3137,3143,3155,3161,3175,3177,3181,3193,3195,3203,3211,3213,3231,
    3241,3255,3257,3265,3273,3281,3293,3297,3307,3311,3313,3321,3337,3353,3355,3363,3367,3385,3391,3395,
    3401,3423,3433,3441,3443,3447,3451,3457,3471,3473,3485,3487,3503,3511,3513,3527,3535,3563,3565,3575,
    3587,3595,3605,3607,3613,3615,3617,3627,3641,3667,3675,3681,3683,3695,3701,3703,3721,3723,3731,3733,
    3745,3757,3767,3771,3775,3787,3801,3805,3817,3837,3843,3851,3857,3861,3863,3871,3875,3881,3885,3891,
    3895,3897,3903,3921,3923,3927,3931,3947,3963,3977,3981,3983,3985,3995,4015,4017,4027,4051,4053,4063,
    4065,4073,4081,4087,4097,4105,4113,4115,4121,4133,4147,4153,4155,4161,4171,4203,4205,4211,4213,4223,
    4225,4235,4243,4265,4275,4287,4301,4313,4315,4317,4323,4341,4343,4347,4353,4377,4381,4383,4385,4403,
    4413,4421,4431,4463,4465,4467,4473,4475,4481,4485,4493,4497,4503,4507,4511,4517,4523,4533,4555,4557,
    4573,4595,4605,4621,4631,4633,4637,4645,4667,4677,4691,4697,4701,4727,4737,4743,4755,4761,4763,4771,
    4773,4783,4785,4795,4797,4803,4813,4815,4817,4831,4835,4857,4861,4865,4871,4885,4891,4901,4907,4913,
    4921,4923,4927,4943,4975,4977,4981,4991,4993,5005,5007,5013,5025,5035,5051,5061,5067,5077,5081,5087,
    5095,5127,5133,5141,5145,5147,5151,5165,5171,5183,5197,5201,5215,5227,5233,5235,5237,5241,5243,5255,
    5263,5273,5275,5281,5285,5287,5295,5297,5303,5313,5327,5365,5373,5377,5383,5397,5403,5411,5425,5445,
    5447,5455,5465,5473,5485,5503,5517,5523,5537,5543,5553,5557,5571,5575,5583,5593,5595,5601,5603,5631,
    5641,5645,5655,5671,5677,5683,5693,5713,5715,5727,5733,5747,5765,5767,5775,5781,5797,5801,5813,5815,
    5817,5823,5827,5837,5841,5847,5851,5857,5865,5883,5887,5891,5893,5897,5911,5927,5941,5943,5951,5977,
    5987,5991,5997,6005,6011,6013,6015,6025,6037,6045,6047,6051,6065,6081,6085,6101,6103,6107,6121,6143,
    6147,6151,6153,6177,6181,6183,6191,6201,6205,6215,6223,6265,6275,6287,6291,6295,6301,6303,6305,6307,
    6325,6337,6343,6345,6357,6361,6383,6387,6391,6393,6405,6415,6423,6435,0,5,7,13,17,23,
    31,35,41,43,47,63,73,75,83,101,105,107,123,127,131,151,153,175,177,185,
    201,211,213,235,237,265,267,281,301,305,315,321,323,337,367,397,407,421,423,447,
    451,463,467,475,497,501,503,527,531,565,571,577,587,631,633,651,657,675,683,691,
    695,711,741,753,757,795,805,813,841,847,877,885,893,945,947,965,973,985,987,993,
    1021,1043,1045,1067,1071,1111,1131,1147,1157,1177,1191,1193,1195,1221,1225,1235,1251,1277,1321,1347,
    1355,1361,1373,1405,1425,1431,1443,1445,1477,1481,1501,1543,1547,1577,1585,1615,1623,1627,1631,1655,
    1701,1753,1757,1781,1797,1821,1837,1843,1847,1875,1893,1895,1903,1917,1961,1977,1981,2013,2023,2033,
    2043,2065,2067,2103,2157,2171,2175,2197,2201,2253,2257,2285,2293,2313,2323,2357,2363,2367,2381,2387,
    2401,0,7,13,17,31,35,41,43,47,63,83,101,105,107,131,151,153,175,177,
    185,211,235,237,265,267,301,305,315,323,397,407,423,451,467,475,497,501,503,565,
    571,631,633,675,683,695,711,753,757,795,805,841,877,885,893,947,965,987,993,1021,
    1043,1111,1131,1157,1177,1193,1195,1221,1225,1235,1251,0,13,17,31,35,41,43,47,63,
    101,105,107,131,153,175,177,185,211,235,237,267,301,305,315,323,397,407,451,475,
    497,503,571,631,633,675,683,695,753,757,841,877,893,0,17,31,35,41,43,47,
    63,101,105,107,131,175,177,185,211,235,237,267,301,305,315,323,397,407,451,497,
    571,631,633,0,31,35,41,43,47,63,101,105,107,131,175,177,185,211,235,237,
    267,301,305,315,323,397,407,451,0,35,41,43,47,63,101,105,107,131,175,177,
    185,211,235,237,267,301,305,315,323,397,407,451,0,41,43,47,63,101,105,107,
    131,175,177,185,211,235,237,267,301,305,315,323,0,43,47,63,101,105,107,131,
    175,177,185,211,235,237,267,301,305,315,323,0,47,63,101,105,107,131,175,177,
    185,211,235,237,267,301,305,315,0,63,101,105,107,131,175,177,185,211,235,237,
    267,0,101,105,107,131,175,177,185,211,235,237,267,0,105,107,131,175,177,185,
    211,235,237,267,0,107,131,175,177,185,211,235,237,0,131,175,177,185,211,235,
    237,0,175,177,185,211,235,237,0,177,185,211,235,237,0,185,211,235,0,211,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)


lemma occurrences (V A : Finset ℕ) (R : ℕ → Finset ℕ) (sub : ∀ a ∈ A, R a ⊆ V) :
    let r := fun j => ∑ a ∈ A, if j ∈ R a then 1 else (0 : ℕ)
    (∑ j ∈ V, r j) = (∑ a ∈ A, (R a).card) ∧
    (∑ j ∈ V, (r j)^2) = ∑ a ∈ A, ∑ b ∈ A, (R a ∩ R b).card := by
  dsimp only
  have set (U : Finset ℕ) (h : U ⊆ V) : (V.filter fun i => i ∈ U) = U := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun p => ⟨h p,p⟩⟩
  constructor
  · rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [←card_filter, set _ (sub a ha)]
  · simp only [sq,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    apply sum_congr rfl
    intro b hb
    have inc : R a ∩ R b ⊆ V := fun _ h => sub a ha (mem_inter.mp h).1
    conv => rhs; rw [←set _ inc,card_filter]
    apply sum_congr rfl
    intro i _
    by_cases p : i ∈ R a <;> by_cases q : i ∈ R b <;> simp [p,q]

lemma uncovered (w : ℕ) (A : Finset ℕ) (R : ℕ → Finset ℕ)
    (sub : ∀ a ∈ A, R a ⊆ range w) {i : ℕ} (hi : i<w) (miss : ∀ a ∈ A, i ∉ R a) :
    (∑ a ∈ A, (R a).card)^2 ≤ (w-1)*(∑ a ∈ A, ∑ b ∈ A, (R a ∩ R b).card) := by
  let V := (range w).erase i
  have sub' (a) (ha : a ∈ A) : R a ⊆ V := by
    intro j hj
    exact mem_erase.mpr ⟨fun e => miss a ha (e ▸ hj),sub a ha hj⟩
  obtain ⟨mass,second⟩ := occurrences V A R sub'
  rw [←mass,←second]
  have card : V.card=w-1 := (card_erase_of_mem (mem_range.mpr hi)).trans (by rw [card_range])
  simpa [card] using sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℕ))
    (fun j => ∑ a ∈ A, if j ∈ R a then 1 else (0 : ℕ))
lemma diagonal_part (A : Finset ℕ) (R : ℕ → Finset ℕ) :
    (∑ a ∈ A, ∑ b ∈ A, (R a ∩ R b).card) =
    (∑ a ∈ A, ∑ b ∈ A.erase a, (R a ∩ R b).card) + ∑ a ∈ A, (R a).card := by
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  simpa using (sum_erase_add A (fun b => (R a ∩ R b).card) ha).symm

lemma separate {w K M P Q : ℕ} (hw : 0<w) (mass : K+w^2 ≤ M)
    (off : w^2*Q ≤ w*P+K*M) (pairs : P ≤ M^2) :
    (w-1)*(Q+M) < M^2 := by
  have p : 0 < M := by
    have : 0<w^2 := by positivity
    omega
  have e : w*((w-1)*(Q+M)) + w*(Q+M) = w^2*Q+w^2*M := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hw
    rw [ht,show 1+t-1=t by omega]
    ring
  have bound : w*((w-1)*(Q+M)) + w*(Q+M) ≤ w*M^2+M^2 := by
    rw [e]
    have f := Nat.mul_le_mul_right M mass
    rw [Nat.add_mul] at f
    have g := Nat.mul_le_mul_left w pairs
    rw [sq M] at g ⊢
    omega
  by_contra! h
  have bigger := Nat.mul_le_mul_left w h
  have strict : M^2 < w*(Q+M) := h.trans_lt
    (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  omega

lemma full_window (w : ℕ) (A : Finset ℕ) (R : ℕ → Finset ℕ)
    (sub : ∀ a ∈ A, R a ⊆ range w)
    (bulk : A.card+w^2 ≤ ∑ a ∈ A, (R a).card)
    (corr : w^2 * (∑ a ∈ A, ∑ b ∈ A.erase a, (R a ∩ R b).card) ≤
       w * (∑ a ∈ A, ∑ b ∈ A.erase a, (R a).card * (R b).card) +
       A.card * ∑ a ∈ A, (R a).card)
    (i : ℕ) (hi : i<w) : ∃ a ∈ A, i ∈ R a := by
  by_contra! miss
  have small := uncovered w A R sub hi miss
  rw [diagonal_part] at small
  refine (not_lt_of_ge small) (separate (by omega) bulk corr ?_)
  rw [sq,sum_mul_sum]
  apply sum_le_sum
  intro a ha
  exact sum_le_sum_of_subset (erase_subset _ _)


lemma via_rows (hm : H1) (hc : H2) (b q : ℕ) (hb : 3≤b)
    (t : ℕ) (eqt : t=b^8+(b+2)*q) (ht : 63056≤t) (up : t<(b+1)^8)
    (j : ℕ) (hj : j<b+2) :
    ∃ i k l : ℕ, generation i i/2+generation k k/2+generation l l/2=t+j := by
  subst t
  let w := b+2
  let t := b^8+w*q
  let A := ((range (t+w)).image (fun i => generation i i/2)).filter (fun x => x<t+w)
  let B := (A ×ˢ A).image (fun p => p.1+p.2)
  let R := fun x : ℕ => (range w).filter (fun j => t+j ∈ B.image (fun y => x+y))
  have sub (a) (_ : a ∈ A) : R a ⊆ range w := filter_subset _ _
  obtain ⟨a,ha,hit⟩ := full_window w A R sub (hm b q hb ht up) (hc b q hb ht up) j hj
  obtain ⟨y,hy,eq⟩ := mem_image.mp (mem_filter.mp hit).2
  obtain ⟨⟨b,c⟩,hbc,rfl⟩ := mem_image.mp hy
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  obtain ⟨i,_,vi⟩ := mem_image.mp (mem_filter.mp hb).1
  obtain ⟨k,_,vk⟩ := mem_image.mp (mem_filter.mp hc).1
  obtain ⟨l,_,vl⟩ := mem_image.mp (mem_filter.mp ha).1
  exact ⟨i,k,l,by rw [vi,vk,vl,add_comm]; exact eq⟩

lemma lift_odd (n : ℕ)
    (h : ∃ i j k : ℕ, generation i i/2+generation j j/2+generation k k/2=n-1)
    (hp : 0<n) :
    ∃ i j k : ℕ, generation i i+generation j j+generation k k=2*n+1 := by
  obtain ⟨i,j,k,e⟩ := h
  have a := odd_diag i
  have b := odd_diag j
  have c := odd_diag k
  exact ⟨i,j,k,by omega⟩

lemma block_index (n : ℕ) (hn : 63060≤n) :
    ∃ b q : ℕ, 3≤b ∧
      let w := b+2
      let t := b^8+w*q
      63056≤t ∧ t<(b+1)^8 ∧ t≤n ∧ n<t+w := by
  let b := n.sqrt.sqrt.sqrt
  have low : b^8≤n := by
    rw [show b^8=(b*b*(b*b))*(b*b*(b*b)) by ring, ←Nat.le_sqrt, ←Nat.le_sqrt, ←Nat.le_sqrt]
  have high : n<(b+1)^8 := by
    rw [show (b+1)^8=(((b+1)^2)^2)^2 by ring, ←Nat.sqrt_lt', ←Nat.sqrt_lt', ←Nat.sqrt_lt']
    exact Nat.lt_succ_self _
  have hb : 3≤b := by
    by_contra! small
    have le := Nat.pow_le_pow_left small 8
    norm_num at le
    omega
  let w := b+2
  let q := (n-b^8)/w
  let t := b^8+w*q
  have a : t+(n-b^8)%w=n := by
    dsimp [t,q]
    rw [Nat.add_assoc,Nat.div_add_mod,Nat.add_sub_of_le low]
  have hv := Nat.mod_lt (n-b^8) (show 0<w by unfold w; omega)
  have min : 63056≤t := by
    rcases eq_or_lt_of_le hb with e|he
    · have : w=5 := by unfold w; omega
      omega
    · have le := Nat.pow_le_pow_left he 8
      norm_num at le
      dsimp [t]
      omega
  exact ⟨b,q,hb,min,by change t < _; omega,by change t ≤ _; omega,by change n<t+w; omega⟩

lemma whole (h₁ : H1) (h₂ : H2) (n : ℕ) :
    ∃ i k l : ℕ, generation i i/2+generation k k/2+generation l l/2=n := by
  by_cases small : n<63060
  · exact initial_segment n small
  obtain ⟨b,q,hb,low,high,le,lt⟩ := block_index n (by omega)
  let t := b^8+(b+2)*q
  have ht : t≤n := le
  have hu : n<t+(b+2) := lt
  have h := via_rows h₁ h₂ b q hb t rfl low high (n-t) (by omega)
  rwa [Nat.add_sub_of_le ht] at h

theorem main : H1 → H2 → OMA.R_oeis_a341883_R1.H2 := by
  intro h₁ h₂ n hn
  exact lift_odd n (whole h₁ h₂ (n-1)) (by omega)

end OMA.R_oeis_a341883_R1_H2_R1
