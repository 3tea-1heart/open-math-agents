import OMAReductions.R_mse_2615963_R3_H2_R1
import Mathlib

-- Reduction mse-2615963.R3.H2.R1.H1.R3 of step mse-2615963.R3.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_mse_2615963_R3_H2_R1_H1_R3

open Finset
open scoped Classical BigOperators

variable {n p q : ℕ}

private def Local (n p : ℕ) : Prop :=
  (p-1 ∣ n-1 ∧ ¬ p+1 ∣ n-1 ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
  (p+1 ∣ n-1 ∧ ¬ p-1 ∣ n-1 ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))

private def eps (n p : ℕ) : ℤ := if p-1 ∣ n-1 then 1 else -1

/-!
Group the primes by the sign in the shifted divisibility test. A single sign
would need at least 1723 prime factors. For mixed signs, write a > b for the
two products. The proper fractional parts of the reciprocal sums have
determinant ±1. Of the two possible neighbor denominators only one is odd.
Consequently a alone determines b and the sign on each side.

The weight estimate builds on the reciprocal bounds by @e-zl and @kumagi.
The certificates charge each of the eight primes from 5 through 29 to a
disjoint list of incompatible primes below 10000. Either the center is absent
or the leaves are all absent. Each alternative loses at least the weight of
the center. All comparisons and the duplicate checks run in the kernel.
-/

/-- The exclusions come both from the opposite divisibility test and from n being coprime to n-1. -/

private def allowed (neg : Bool) (p q : ℕ) : Prop :=
  if neg then ¬ p ∣ q+1 ∧ ¬ p-1 ∣ q+1
  else ¬ p ∣ q-1 ∧ ¬ p+1 ∣ q-1

private def side (n : ℕ) (neg : Bool) :=
  n.primeFactors.filter fun p => if neg then ¬p-1 ∣ n-1 else p-1 ∣ n-1

private theorem no_self (hn : 1 < n) (hp : p ∈ n.primeFactors) : ¬p ∣ n-1 := by
  intro h
  have hd := Nat.dvd_of_mem_primeFactors hp
  have h₁ := Nat.dvd_sub hd h
  rw [show n-(n-1) = 1 by omega] at h₁
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h₁

private theorem side_allowed (hn : 1 < n) (hl : ∀ p ∈ n.primeFactors, Local n p)
    (b : Bool) (hp : p ∈ side n b) (hq : q ∈ side n b) : allowed b p q := by
  obtain ⟨a,h⟩ := mem_filter.mp hp
  obtain ⟨c,g⟩ := mem_filter.mp hq
  have hn₁ := no_self hn a
  cases b
  · simp only [Bool.false_eq_true,if_false,allowed] at h g ⊢
    have hf := ((hl p a).resolve_right (fun t => t.2.1 h)).2.1
    exact ⟨fun d => hn₁ (d.trans g),fun d => hf (d.trans g)⟩
  · simp only [if_true,allowed] at h g ⊢
    have ht := ((hl q c).resolve_left (fun t => g t.1)).1
    exact ⟨fun d => hn₁ (d.trans ht),fun d => h (d.trans ht)⟩

/-- Duplicate detection for lists of nonnegative integers. -/

private def stamp : List ℕ → Bool × ℕ
  | [] => (true,0)
  | a::l =>
    let t := stamp l
    (t.1 && !(t.2.testBit a), t.2 ||| (2^a))

private theorem stamp_mem {l : List ℕ} (h : p ∈ l) : (stamp l).2.testBit p = true := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [stamp,Nat.testBit_or,Nat.testBit_two_pow]
    rcases List.mem_cons.mp h with e|g
    · simp [e]
    · simp [ih g]

private theorem stamp_ok {l : List ℕ} (h : (stamp l).1 = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons p l ih =>
    simp only [stamp,Bool.and_eq_true,Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨fun m => by have e := stamp_mem m; simp [e] at h,ih h.1⟩

private abbrev Star := ℕ × List ℕ

private def vertices (a : Star) : List ℕ := a.1::a.2

private def certKeys : List Star → List ℕ
  | [] => []
  | a::l => vertices a ++ certKeys l

private def screen (p : ℕ) : Bool :=
  if p ≤ 100 then decide p.Prime else decide (p.gcd 2305567963945518424753102147331756070 = 1)

private theorem prime_screen (h : p.Prime) : screen p = true := by
  by_cases hp : p ≤ 100
  · simp [screen,hp,h]
  · have hw : 2305567963945518424753102147331756070 ∣ Nat.factorial 100 := by decide +kernel
    have hc := (h.coprime_factorial_of_lt (by omega : 100 < p)).coprime_dvd_right hw
    simpa [screen,hp] using hc

private def weight (p : ℕ) : ℕ :=
  if 5 ≤ p ∧ p < 10000 ∧ screen p = true then 100000000 / p + 1 - 10000 else 0

private def chunk (i : ℕ) : ℕ := ((List.range' (100*i) 100).map weight).sum

private def raw : ℕ := ((List.range 100).map chunk).sum

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in

private theorem total_raw : raw = 152703265 := by decide +kernel

private theorem total_chunk (k : ℕ) :
    (∑ p ∈ range (100*k), weight p) = ∑ i ∈ range k, chunk i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ chunk k]
    congr 1

private theorem total_weight : (∑ p ∈ range 10000, weight p) = 152703265 := by
  rw [show (10000:ℕ)=100*100 from rfl,total_chunk,← total_raw]
  unfold raw
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

private def conflict (b : Bool) (p q : ℕ) : Bool :=
  if b then decide (p ∣ q+1 ∨ p-1 ∣ q+1 ∨ q ∣ p+1 ∨ q-1 ∣ p+1)
  else decide (p ∣ q-1 ∨ p+1 ∣ q-1 ∨ q ∣ p-1 ∨ q+1 ∣ p-1)

private theorem conflict_false {b : Bool} (hp : allowed b p q) (hq : allowed b q p) :
    conflict b p q = false := by
  cases b <;> simp [conflict,allowed] at hp hq ⊢ <;> tauto

private def valid (b : Bool) (a : Star) : Bool :=
  (a.2.all (conflict b a.1)) && decide (weight a.1 ≤ (a.2.map weight).sum)

private def checkList (b : Bool) (l : List Star) : Bool :=
  (stamp (certKeys l)).1 && l.all (valid b) && decide ((l.map (fun a => weight a.1)).sum = 69930548)

private def missed (S : Finset ℕ) (p : ℕ) := if p ∈ S then 0 else weight p

private theorem star_bound {S : Finset ℕ} {b : Bool}
    (hS : ∀ p ∈ S, ∀ q ∈ S, allowed b p q) (a : Star) (h : valid b a = true) :
    weight a.1 ≤ ((vertices a).map (missed S)).sum := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h₁,he⟩ := h
  simp only [vertices,List.map_cons,List.sum_cons]
  by_cases hp : a.1 ∈ S
  · have eq : a.2.map (missed S) = a.2.map weight := by
      apply List.map_congr_left
      intro q hq
      have h₀ : q ∉ S := by
        intro hq'
        have h' := List.all_eq_true.mp h₁ q hq
        rw [conflict_false (hS _ hp _ hq') (hS _ hq' _ hp)] at h'
        contradiction
      exact if_neg h₀
    rw [eq]
    exact he.trans (Nat.le_add_left _ _)
  · rw [show missed S a.1 = weight a.1 from if_neg hp]
    exact Nat.le_add_right _ _

private theorem list_loss {S : Finset ℕ} {b : Bool}
    (hS : ∀ p ∈ S, ∀ q ∈ S, allowed b p q) (l : List Star) (h : l.all (valid b) = true) :
    (l.map (fun a => weight a.1)).sum ≤ ((certKeys l).map (missed S)).sum := by
  induction l with
  | nil => simp [certKeys]
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [certKeys,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    exact Nat.add_le_add (star_bound hS a h.1) (ih h.2)

private theorem weight_limit {S : Finset ℕ} {b : Bool}
    (hS : ∀ p ∈ S, ∀ q ∈ S, allowed b p q) (l : List Star) (h : checkList b l = true) :
    (∑ p ∈ S, weight p) ≤ 82772717 := by
  simp only [checkList,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hs,hv⟩,hw⟩ := h
  have hl := list_loss hS l hv
  rw [hw,← List.sum_toFinset _ (stamp_ok hs)] at hl
  let T := (certKeys l).toFinset.filter fun q => q ∉ S
  have ha : 69930548 ≤ ∑ q ∈ T, weight q := by
    unfold T
    rw [sum_filter]
    simp only [ite_not]
    exact hl
  have hd : Disjoint S T :=
    disjoint_left.mpr fun _ hp hq => (mem_filter.mp hq).2 hp
  have total : (∑ p ∈ S ∪ T, weight p) ≤ 152703265 := by
    have hsub : (S ∪ T).filter (fun p => p < 10000) ⊆ range 10000 :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    have he : (∑ p ∈ (S ∪ T).filter (fun p => p < 10000), weight p) =
        ∑ p ∈ S ∪ T, weight p := by
      apply sum_subset (filter_subset _ _)
      intro p hp hq
      have hg : ¬p < 10000 := fun a => hq (mem_filter.mpr ⟨hp,a⟩)
      simp [weight,hg]
    rw [← he,← total_weight]
    exact sum_le_sum_of_subset hsub
  rw [sum_union hd] at total
  omega

private theorem per_term (hp : p.Prime) (hd : p ∣ n) (hl : 5 ≤ p) :
    100000000*(n/p) ≤ (10000+weight p)*n := by
  have h : 100000000 ≤ (10000+weight p)*p := by
    by_cases hlt : p < 10000
    · have hw : 100000000/p+1 ≤ 10000+weight p := by
        simp only [weight,if_pos (show 5 ≤ p ∧ p < 10000 ∧ screen p = true from
          ⟨hl,hlt,prime_screen hp⟩)]
        omega
      rw [mul_comm]
      exact (Nat.lt_mul_div_succ _ hp.pos).le.trans (Nat.mul_le_mul_left _ hw)
    · exact le_trans (show 100000000 ≤ 10000*p by omega)
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have a := Nat.mul_le_mul_right (n/p) h
  rwa [mul_assoc,Nat.mul_div_cancel' hd] at a

private theorem counted {S : Finset ℕ} (hs : S ⊆ n.primeFactors)
    (h5 : ∀ p ∈ S, 5 ≤ p) (hw : (∑ p ∈ S, weight p) ≤ 82772717) :
    100000000 * (∑ p ∈ S, n/p) ≤ (10000*S.card + 82772717)*n := by
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, (10000+weight p)*n := sum_le_sum fun p h =>
      per_term (Nat.prime_of_mem_primeFactors (hs h)) (Nat.dvd_of_mem_primeFactors (hs h)) (h5 p h)
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 10000]
      exact Nat.mul_le_mul_right n (Nat.add_le_add_left hw _)

private theorem at_least_five (ho : Odd n) (h3 : ¬3 ∣ n)
    (hp : p ∈ n.primeFactors) : 5 ≤ p := by
  have h := Nat.prime_of_mem_primeFactors hp
  have a := h.two_le
  have b := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have e : p ≠ 3 := fun eq => h3 (eq ▸ Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨t,ht⟩ := b
  omega

private theorem many (hsq : Squarefree n) (ho : Odd n) (h3 : ¬3 ∣ n) :
    5^n.primeFactors.card ≤ n := by
  calc
    _ = ∏ _p ∈ n.primeFactors, (5:ℕ) := (prod_const _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod' (fun _ h => at_least_five ho h3 h)
    _ = n := Nat.prod_primeFactors_of_squarefree hsq

private theorem quota {j : ℕ} {S : Finset ℕ}
    (hs : S ⊆ n.primeFactors) (hk : 5 ≤ n.primeFactors.card)
    (hn : 5^n.primeFactors.card ≤ n)
    (hc : 100000000 * (∑ p ∈ S, n/p) ≤ (10000*S.card + 82772717)*n)
    (he : n*(j+1) ≤ (∑ p ∈ S, n/p)+1) :
    1723 + 10000*j ≤ S.card := by
  by_contra! h
  have h₁ := Nat.mul_le_mul_left 100000000 he
  by_cases t : 6 ≤ n.primeFactors.card
  · have h₂ : 15625 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 5) t).trans hn
    have h₃ : S.card ≤ 1722+10000*j := by omega
    nlinarith only [hc,h₁,h₂,Nat.mul_le_mul_right n h₃]
  · have h₂ : 3125 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 5) hk).trans hn
    have h₃ : S.card ≤ 5 := (card_le_card hs).trans (by omega)
    nlinarith only [hc,h₁,h₂,Nat.mul_le_mul_right n h₃,Nat.zero_le (n*j)]

private def posCert : List Star :=
[(5,[31,71,131,139,151,157,181,199,211,223,241,251,281,283,311,349,367,397,431,433,439,499,521,523,
    577,607,619,643,673,769,787,811,823,859,883,907,971,1031,1039,1063,1087,1091,1093,1117,1123,1129,
    1153,1231,1279,1327,1381,1399,1423,1429,1447,1451,1511,1543,1549,1567,1571,1579,1597,1609,1627,
    1663,1693,1699,1741,1747,1759,1801,1811,1831,1861,1867,1871,1879,1931,1987,1999,2011,2029,2083,
    2111,2137,2179,2203,2239,2251,2269,2281,2287,2311,2351,2371,2377,2383,2411,2467,2473,2539,2557,
    2647,2659,2671,2683,2689,2711,2719,2767,2791,2801,2803,2861,2917,2953,3019,3049,3169,3187,3259,
    3301,3313,3343,3371,3391,3463,3469,3491,3541,3559,3571,3583,3607,3631,3637,3643,3671,3691,3793,
    3847,3853,3889,3919,3931,3943,3967,4021,4051,4091,4099,4111,4153,4159,4177,4211,4261,4357,4363,
    4391,4441,4451,4481,4483,4507,4519,4567,4591,4639,4657,4723,4729,4783,4789,4871,4933,4969,4987,
    5011,5051,5059,5077,5113,5119,5167,5179,5209,5231,5281,5323,5347,5351,5407,5419,5431,5437,5441,
    5443,5471,5521,5563,5581,5623,5647,5651,5683,5689,5711,5737,5779,5827,5857,5869,5923,5981,6011,
    6067,6079,6131,6151,6199,6229,6271,6311,6361,6367,6373,6379,6397,6421,6451,6547,6551,6577,6607,
    6619,6673,6691,6703,6709,6763,6823,6883,6907,6911,6949,6961,6971,6991,7001,7027,7151,7159,7177,
    7207,7219,7297,7331,7333,7369,7451,7481,7507,7541,7591,7669,7681,7691,7699,7741,7753,7759,7927,
    7963,8017,8059,8089,8111,8167,8179,8191,8221,8231,8263,8287,8291,8311,8317,8389,8431,8521,8539,
    8563,8581,8599,8623,8677,8681,8707,8719,8731,8779,8831,8839,8887,8923,8929,8941,8951,9011,9067,
    9091,9103,9127,9187,9199,9283,9319,9343,9371,9391,9403,9421,9511,9521,9547,9551,9601,9643,9679,
    9781,9817,9829,9851,9859,9883,9901,9931,9941]),
(7,[41,73,89,113,127,197,233,239,257,449,491,547,569,593,617,659,701,743,761,809,827,857,881,911,929,
    953,977,1049,1051,1097,1163,1193,1217,1303,1321,1361,1373,1409,1433,1481,1499,1553,1583,1601,1667,
    1697,1709,1723,1753,1877,1889,1913,1993,2003,2087,2089,2113,2129,2153,2161,2213,2273,2297,2339,
    2417,2423,2441,2549,2591,2609,2617,2633,2657,2713,2729,2753,2777,2843,2857,2897,2927,2969,3011,
    3067,3089,3137,3209,3217,3257,3319,3329,3347,3389,3449,3557,3593,3613,3617,3739,3761,3767,3823,
    3833,3881,3907,3929,4001,4019,4073,4217,4229,4243,4271,4273,4289,4297,4327,4337,4397,4457,4523,
    4561,4649,4673,4691,4721,4733,4793,4801,4817,4889,4937,4943,4999,5009,5081,5233,5273,5279,5297,
    5393,5417,5449,5503,5531,5573,5641,5657,5783,5801,5839,5849,5867,5897,6007,6089,6091,6113,6203,
    6287,6329,6343,6353,6427,6449,6473,6569,6581,6737,6761,6791,6833,6857,6917,6959,6977,7043,7121,
    7127,7193,7211,7253,7321,7351,7433,7457,7529,7537,7547,7577,7589,7603,7649,7673,7757,7793,7817,
    7841,7873,7883,7937,8009,8093,8209,8219,8273,8297,8329,8369,8387,8429,8513,8527,8537,8597,8609,
    8689,8753,8761,8807,8849,8863,8969,9059,9137,9161,9209,9227,9257,9281,9377,9437,9473,9479,9497,
    9619,9689,9697,9769,9787,9833,9857,9871,9929]),
(11,[37,67,193,313,353,373,419,421,457,683,709,727,733,853,877,947,997,1013,1033,1069,1213,1237,1277,
    1297,1453,1489,1607,1657,1669,1777,1789,2069,2221,2267,2293,2333,2389,2399,2437,2663,2677,2707,
    2749,2797,2833,3061,3109,3229,3253,3323,3361,3373,3499,3517,3673,3719,3733,3769,3917,4027,4093,
    4129,4423,4513,4549,4597,4643,4813,4861,4909,4957,4973,5039,5171,5197,5237,5303,5413,5479,5557,
    5569,5749,5953,6029,6037,6073,6277,6359,6469,6491,6529,6793,6829,6997,7019,7213,7237,7283,7309,
    7349,7417,7459,7477,7573,7621,7717,7789,7877,7933,8053,8101,8269,8293,8353,8377,8629,8647,8669,
    8737,8867,8999,9013,9043,9133,9157,9277,9337,9433,9439,9613,9733,9791,9923,9949,9967,9973]),
(13,[43,53,79,337,443,463,599,631,677,937,967,1223,1249,1613,1847,1873,1933,2081,2143,2237,2341,2731,
    2887,2939,3121,3221,3251,3407,3433,3511,3797,3851,4057,4447,4603,4621,4663,4759,4967,4993,5227,
    5591,5669,5741,5851,5903,6133,6163,6217,6553,6637,7057,7229,7307,7393,7411,7723,7853,7879,8087,
    8233,8243,8443,8893,8971,9049,9311,9413,9491,9803,9907]),
(17,[103,109,137,163,307,379,409,487,613,739,757,829,919,1009,1171,1259,1459,1531,1621,1783,1973,2017,
    2053,2381,2503,2551,2687,2789,2971,3163,3299,3331,3457,3529,3547,3709,3877,4013,4339,4421,4931,
    4951,5023,5101,5527,5653,5743,6053,6121,6211,6247,6301,6337,6563,6679,6733,6869,6967,7243,7489,
    7549,7583,7687,7867,7993,8467,8803,9109,9181,9397,9419,9623,9631,9739]),
(19,[61,101,191,229,401,461,571,641,647,821,941,1061,1103,1181,1301,1483,1559,1721,1787,1901,2141,
    2243,2357,2621,2699,2741,2851,3041,3079,3307,3461,3581,3701,3821,4219,4241,4409,4637,4751,4903,
    5021,5261,5381,5501,5861,6043,6101,6221,6521,6689,6701,6803,7069,7487,7639,7829,7901,8081,8171,
    8501,8627,8861,9007,9041,9221,9341,9349,9461,9463,9539,9767]),
(23,[47,97,277,601,691,1151,1289,1427,1979,2347,2393,2531,2593,3037,3083,3359,3697,3727,3911,4003,
    4049,4463,4877,5107,5153,5659,5843,6257,6947,7039,7129,7499,8419,8713,8741,9293,9431,9649]),
(29,[59,271,331,541,661,751,991,1021,1201,1291,1471,1951,2131,3001,3181,3191,3271,3539,4231,4583,4651,
    4831,5701,5791,5821,6323,6571,6661,6781,6871,7951,8011,8237,8461,8933,9151,9629,9811])]

private def negCert : List Star :=
[(5,[59,79,83,107,127,149,151,163,179,191,211,223,229,271,283,331,347,359,367,379,383,419,439,487,509,
    523,547,587,607,631,683,691,751,787,809,811,823,887,907,919,929,983,991,1031,1039,1049,1051,1087,
    1091,1123,1171,1229,1289,1303,1307,1327,1423,1429,1447,1483,1523,1531,1543,1567,1571,1667,1723,
    1747,1759,1783,1787,1811,1831,1867,1889,1951,1987,2003,2011,2029,2083,2143,2203,2251,2311,2347,
    2371,2383,2411,2423,2467,2503,2531,2549,2647,2663,2671,2707,2711,2731,2767,2789,2791,2803,2843,
    2887,2909,2971,2999,3083,3089,3163,3187,3209,3271,3307,3323,3329,3347,3371,3391,3463,3467,3511,
    3539,3547,3571,3607,3623,3631,3643,3719,3727,3767,3823,3907,3911,3923,3929,3931,3947,3967,4007,
    4027,4051,4111,4159,4229,4243,4259,4327,4339,4363,4423,4447,4483,4523,4549,4567,4583,4603,4649,
    4651,4663,4723,4729,4831,4871,4889,4903,4931,4951,4969,5009,5011,5023,5087,5107,5179,5189,5227,
    5309,5323,5347,5431,5443,5503,5527,5531,5623,5647,5669,5683,5743,5783,5791,5827,5867,5923,5987,
    6007,6043,6067,6079,6091,6143,6151,6211,6247,6271,6311,6323,6367,6427,6449,6451,6491,6547,6563,
    6571,6607,6689,6691,6703,6763,6823,6827,6869,6871,6883,6971,7027,7069,7103,7151,7207,7211,7219,
    7229,7243,7283,7349,7351,7369,7411,7489,7507,7529,7547,7603,7643,7669,7687,7723,7867,7883,7907,
    7927,7949,8011,8039,8069,8087,8123,8167,8171,8191,8231,8263,8287,8311,8387,8429,8431,8443,8539,
    8543,8563,8627,8689,8707,8731,8803,8839,8863,8867,8887,8971,9007,9011,9029,9067,9091,9103,9127,
    9187,9209,9227,9283,9311,9319,9343,9349,9391,9403,9463,9479,9551,9631,9643,9739,9769,9787,9811,
    9851,9859,9871,9883,9887,9907,9923,9929,9949,9967]),
(7,[41,97,113,131,197,227,257,281,293,317,353,401,433,449,521,557,601,617,641,647,653,677,727,761,773,
    797,821,853,881,937,941,953,971,977,1021,1061,1097,1181,1193,1277,1301,1361,1373,1433,1487,1493,
    1499,1553,1601,1613,1697,1709,1721,1777,1861,1877,1901,1949,1973,1997,2081,2113,2153,2213,2237,
    2273,2281,2297,2309,2333,2357,2381,2393,2477,2543,2617,2633,2657,2693,2741,2777,2801,2819,2861,
    2897,2953,3037,3121,3137,3203,3221,3257,3331,3373,3413,3461,3491,3533,3557,3581,3583,3593,3617,
    3677,3701,3793,3797,3833,3851,3877,3881,3917,4001,4013,4019,4073,4211,4217,4241,4253,4271,4297,
    4337,4373,4397,4451,4457,4481,4493,4517,4591,4637,4673,4721,4733,4801,4877,4919,4937,4943,4973,
    5021,5153,5237,5261,5273,5297,5303,5333,5417,5441,5501,5557,5573,5651,5717,5801,5861,5897,5981,
    6011,6053,6089,6101,6113,6173,6197,6257,6287,6353,6397,6481,6521,6569,6581,6653,6701,6737,6857,
    6917,6947,6977,7001,7013,7109,7121,7247,7321,7433,7517,7541,7573,7577,7673,7741,7757,7793,7817,
    7823,7841,7901,7937,7951,7993,8081,8093,8147,8237,8243,8273,8297,8369,8513,8537,8573,8581,8597,
    8681,8693,8741,8747,8753,8837,8861,8933,8963,9001,9137,9161,9257,9293,9337,9341,9377,9413,9421,
    9431,9461,9473,9491,9497,9521,9533,9677,9749,9803,9857,9941]),
(11,[89,109,139,199,239,241,269,349,373,389,409,461,479,499,599,619,709,739,769,829,859,967,1009,1069,
    1109,1129,1249,1399,1409,1459,1489,1549,1559,1579,1627,1669,1693,1789,1879,1913,1999,2129,2179,
    2269,2389,2441,2459,2539,2683,2689,2729,2749,2837,3019,3049,3109,3169,3229,3259,3319,3389,3469,
    3499,3529,3541,3559,3659,3709,3889,3989,4099,4129,4157,4219,4349,4421,4519,4597,4639,4789,4817,
    4861,4909,4999,5059,5081,5209,5419,5449,5477,5479,5569,5639,5659,5689,5749,5869,6029,6199,6229,
    6329,6359,6469,6529,6577,6619,6679,6709,6829,6907,6949,7039,7079,7129,7159,7193,7237,7457,7459,
    7499,7549,7639,7789,7879,7963,8009,8089,8161,8179,8209,8219,8269,8329,8389,8419,8599,8609,8629,
    8669,8779,8849,8929,9041,9049,9059,9109,9173,9437,9613,9629,9649,9829,9833]),
(13,[71,103,167,181,233,263,311,337,443,467,491,563,701,743,857,883,947,1013,1117,1163,1283,1367,1481,
    1607,1637,1741,1907,2027,2053,2063,2131,2417,2521,2579,2677,2833,2927,3011,3041,3067,3251,3301,
    3407,3457,3613,3691,3769,3803,3821,3847,4127,4133,4391,4547,4643,5051,5171,5231,5351,5381,5387,
    5483,5563,5591,5641,5693,5843,5953,6131,6317,6343,6421,6473,6733,6779,6791,6967,6983,7043,7187,
    7253,7331,7583,7591,7607,7691,7877,8059,8111,8291,8363,8501,8663,8761,8807,8951,9203,9419,9587,
    9619,9623,9697,9931]),
(17,[47,67,101,431,463,577,1279,1291,1471,1597,1663,1699,1733,1801,2141,2719,2753,2957,3433,3637,3943,
    4657,4793,5119,5167,5407,5779,5813,5839,5881,6221,6833,7309,7717,7759,8527,8719,8737,8941,9281,
    9439]),
(19,[37,53,251,569,1063,2089,2963,3001,3761,4049,4409,5003,5281,5737,5927,6389,7333,7561,7703,8017,8117,8423,9157,9467]),
(23,[43,137,307,571,593,643,1033,1297,1609,2161,2221,2437,2551,2621,2713,2851,3449,3673,3739,4093,
    4201,4231,4507,4783,4993,5197,5521,5653,5657,6163,6301,6379,6761,6841,6991,7589,7681,7853,8233,
    8293,8647,8821,8923,9199,9679]),
(29,[31,173,1217,2377,4813,4987,5393,5857,6553,7481,8467,8641,9221,9511])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in

private theorem pos_ok : checkList false posCert = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in

private theorem neg_ok : checkList true negCert = true := by decide +kernel

private theorem side_limit (hn : 1 < n) (sq : Squarefree n) (ho : Odd n)
    (hk : 5 ≤ n.primeFactors.card) (h3 : ¬3 ∣ n) (hl : ∀ p ∈ n.primeFactors, Local n p)
    (b : Bool) {j : ℕ} (he : n*(j+1) ≤ (∑ p ∈ side n b, n/p) + 1) :
    1723 + 10000*j ≤ (side n b).card := by
  have hS : side n b ⊆ n.primeFactors := filter_subset _ _
  have h₀ : ∀ p ∈ side n b, ∀ q ∈ side n b, allowed b p q :=
    fun _ hp _ hq => side_allowed hn hl b hp hq
  have bound : (∑ p ∈ side n b, weight p) ≤ 82772717 := by
    cases b
    · exact weight_limit h₀ _ pos_ok
    · exact weight_limit h₀ _ neg_ok
  exact quota hS hk (many sq ho h3)
    (counted hS (fun p hp => at_least_five ho h3 (hS hp)) bound) he

private def signedSum (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, eps n p * (↑(n/p:ℕ):ℤ)

private theorem split (n : ℕ) :
    signedSum n = (↑(∑ p ∈ side n false, n/p) : ℤ) - ↑(∑ p ∈ side n true, n/p) := by
  unfold signedSum side
  rw [Nat.cast_sum,Nat.cast_sum,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : p-1 ∣ n-1 <;> simp [eps,h]

private theorem carry_limit {c : ℤ} (hn : 1 < n) (sq : Squarefree n) (ho : Odd n)
    (hk : 5 ≤ n.primeFactors.card) (h3 : ¬3 ∣ n) (hl : ∀ p ∈ n.primeFactors, Local n p)
    (he : signedSum n = 1 + n*c) :
    (0 < c → 1723 + 10000*(c.natAbs-1) ≤ (side n false).card) ∧
    (c < 0 → 1723 + 10000*(c.natAbs-1) ≤ (side n true).card) := by
  rw [split] at he
  constructor
  · intro hc
    apply side_limit hn sq ho hk h3 hl
    rw [Nat.sub_add_cancel (by omega : 1 ≤ c.natAbs)]
    have e : (↑(n*c.natAbs) : ℤ) = ↑n*c := by
      rw [Nat.cast_mul,Int.natAbs_of_nonneg hc.le]
    omega
  · intro hc
    apply side_limit hn sq ho hk h3 hl
    rw [Nat.sub_add_cancel (by omega : 1 ≤ c.natAbs)]
    have e : (↑(n*c.natAbs) : ℤ) = -(↑n*c) := by
      rw [Nat.cast_mul,show (↑c.natAbs : ℤ) = -c by omega,mul_neg]
    omega

private theorem sign_data (hp : 2 ≤ p) (hn : 1 < n) (h : Local n p) :
    (eps n p = 1 ∨ eps n p = -1) ∧
    ((p:ℤ) - eps n p) ∣ (n:ℤ) - 1 ∧
    ¬ ((p:ℤ) + eps n p) ∣ (n:ℤ) - 1 ∧
    (p:ℤ) ∣ (↑(n/p : ℕ) : ℤ) - eps n p := by
  have ep : (p:ℤ)-1 = ↑(p-1:ℕ) := by omega
  have en : (n:ℤ)-1 = ↑(n-1:ℕ) := by omega
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩
  · rw [eps, if_pos a]
    refine ⟨Or.inl rfl,?_,?_,Int.modEq_iff_dvd.mp c.symm⟩
    · rw [ep,en]
      exact_mod_cast a
    · rw [en]
      exact_mod_cast b
  · rw [eps, if_neg b, sub_neg_eq_add, ← sub_eq_add_neg]
    refine ⟨Or.inr rfl,?_,?_,Int.modEq_iff_dvd.mp c.symm⟩
    · rw [en]
      exact_mod_cast a
    · rw [ep,en]
      exact_mod_cast b

private theorem local_multiple (hn : 1 < n) (hp : p ∈ n.primeFactors) (h : Local n p) :
    (p:ℤ) * ((p:ℤ) - eps n p) ∣ (↑(n/p : ℕ) : ℤ) - eps n p := by
  obtain ⟨he,⟨z,hz⟩,_,hd⟩ := sign_data (Nat.prime_of_mem_primeFactors hp).two_le hn h
  have hv : (p:ℤ) * ↑(n/p : ℕ) = n := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have cp : IsCoprime (p:ℤ) ((p:ℤ)-eps n p) := by
    rcases he with h'|h' <;> rw [h']
    · exact ⟨1,-1,by ring⟩
    · exact ⟨-1,1,by ring⟩
  apply cp.mul_dvd hd
  refine ⟨eps n p * (z - ↑(n/p:ℕ)),?_⟩
  have hs : eps n p ^ 2 = 1 := by rcases he with e|e <;> rw [e] <;> norm_num
  linear_combination eps n p * hz + eps n p * hv - (↑(n/p:ℕ):ℤ)*hs

private theorem cofactor_lower (hn : 1 < n) (np : ¬n.Prime)
    (hp : p ∈ n.primeFactors) (h : Local n p) : p*(p-1) < n/p := by
  have pri := Nat.prime_of_mem_primeFactors hp
  have le := pri.two_le
  have hprod := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have hr : 1 < n/p := by
    by_contra! ht
    have hv : 0 < n/p :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) pri.pos
    rw [show n/p=1 from le_antisymm ht hv,mul_one] at hprod
    exact np (hprod ▸ pri)
  obtain ⟨z,hz⟩ := local_multiple hn hp h
  have e := (sign_data le hn h).1
  have hpz : 0 < (p:ℤ)*((p:ℤ)-eps n p) := mul_pos (by omega) (by omega)
  have he : (p:ℤ)*((p:ℤ)-eps n p) ≤ (↑(n/p:ℕ):ℤ)-eps n p := by
    rw [hz]
    have t : 0 < z := pos_of_mul_pos_right (by rw [← hz]; omega) hpz.le
    exact le_mul_of_one_le_right hpz.le (by omega)
  have ep : (p:ℤ)-1 = ↑(p-1:ℕ) := by omega
  have hs : (p:ℤ) * ((p:ℤ)-1) < ↑(n/p : ℕ) := by
    rcases e with e|e <;> rw [e] at he <;> linarith
  rw [ep] at hs
  exact_mod_cast hs

/-- For a squarefree argument this is the arithmetic derivative. -/
private def deriv (a : ℕ) := ∑ p ∈ a.primeFactors, a/p

/-- Numerator of the fractional part of the reciprocal sum over the prime divisors. -/
private def remD (a : ℕ) := deriv a % a

/-- Residue solving the oriented determinant congruence when the numerator is a unit. -/
private def mate (a : ℕ) (s : ℤ) :=
  ((s : ZMod a) * ((remD a : ZMod a)⁻¹)).val

private def block (T : Finset ℕ) := ∏ p ∈ T, p

variable {a b : ℕ} {s c : ℤ}

private theorem adjacent (ha : 1 < a) (hb : 1 < b) (hs : s = 1 ∨ s = -1)
    (he : (b:ℤ)*deriv a - (a:ℤ)*deriv b = s+(a:ℤ)*b*c) :
    (b:ℤ)*remD a - (a:ℤ)*remD b = s ∧
    c = (↑(deriv a / a : ℕ):ℤ) - ↑(deriv b / b : ℕ) := by
  have h₁ : (a:ℤ)*↑(deriv a / a:ℕ) + remD a = deriv a := by
    exact_mod_cast Nat.div_add_mod (deriv a) a
  have h₂ : (b:ℤ)*↑(deriv b / b:ℕ) + remD b = deriv b := by
    exact_mod_cast Nat.div_add_mod (deriv b) b
  let t := c - ↑(deriv a / a : ℕ) + (↑(deriv b / b : ℕ):ℤ)
  have h : (b:ℤ)*remD a - (a:ℤ)*remD b = s + a*b*t := by
    unfold t
    linear_combination he + (b:ℤ)*h₁ - (a:ℤ)*h₂
  have h₃ : (remD a:ℤ) ≤ (a:ℤ)-1 := by
    have e := Nat.mod_lt (deriv a) (by omega : 0 < a)
    unfold remD; omega
  have h₄ : (remD b:ℤ) ≤ (b:ℤ)-1 := by
    have e := Nat.mod_lt (deriv b) (by omega : 0 < b)
    unfold remD; omega
  have ht : t = 0 := by
    have ht₁ : 1 < (a:ℤ) := by omega
    have ht₂ : 1 < (b:ℤ) := by omega
    have h₀ : 0 ≤ (a:ℤ)*b := by positivity
    rcases lt_trichotomy t 0 with hl|hl|hl
    · linarith only [h,ht₁, (show s ≤ 1 by omega), mul_le_mul_of_nonneg_left
        (show t ≤ -1 by omega) h₀, mul_le_mul_of_nonneg_left h₄ (Int.natCast_nonneg a),
        show 0 ≤ (b:ℤ)*remD a by positivity]
    · exact hl
    · linarith only [h,ht₂, (show -1 ≤ s by omega), mul_le_mul_of_nonneg_left
        (show 1 ≤ t by omega) h₀, mul_le_mul_of_nonneg_left h₃ (Int.natCast_nonneg b),
        show 0 ≤ (a:ℤ)*remD b by positivity]
  rw [ht,mul_zero,add_zero] at h
  exact ⟨h,by unfold t at ht;omega⟩

private theorem recover (hb : b < a) (hs : s = 1 ∨ s = -1)
    (he : (b:ℤ)*remD a - (a:ℤ)*remD b = s) : mate a s = b := by
  have hv := congrArg (Int.cast : ℤ → ZMod a) he
  push_cast at hv
  rw [ZMod.natCast_self,zero_mul,sub_zero] at hv
  have hu : IsUnit (s:ZMod a) := by
    rcases hs with h|h <;> simp [h]
  have h₀ : IsUnit (remD a:ZMod a) :=
    isUnit_of_mul_isUnit_right (hv.symm ▸ hu : IsUnit ((b:ZMod a)*remD a))
  unfold mate
  rw [← hv,mul_assoc,ZMod.mul_inv_of_unit _ h₀,mul_one,ZMod.val_natCast_of_lt hb]

/-- The odd denominator selects one of the two orientations. -/
private def direction (a : ℕ) : ℤ := if Odd (mate a 1) then 1 else -1

private def partner (a : ℕ) : ℕ := if Odd (mate a 1) then mate a 1 else a - mate a 1

private theorem recover_odd (ha : Odd a) (hb : Odd b) (h₁ : 1 < b) (h₂ : b < a)
    (hs : s = 1 ∨ s = -1) (he : (b:ℤ)*remD a - (a:ℤ)*remD b = s) :
    partner a = b ∧ direction a = s := by
  unfold partner direction
  rcases hs with h|h
  · rw [h] at he ⊢
    rw [recover h₂ (Or.inl rfl) he,if_pos hb,if_pos hb]
    exact ⟨rfl,rfl⟩
  · rw [h] at he ⊢
    have h₃ : mate a 1 = a-b := by
      have h₄ : (a:ZMod a) = 0 := ZMod.natCast_self _
      have hv := congrArg (Int.cast : ℤ → ZMod a) he
      push_cast at hv
      rw [h₄,zero_mul,sub_zero] at hv
      have e : ((a-b:ℕ):ZMod a)*remD a = 1 := by
        rw [Nat.cast_sub h₂.le,h₄,zero_sub,neg_mul,hv,neg_neg]
      have u := isUnit_of_mul_isUnit_right (e.symm ▸ isUnit_one :
        IsUnit (((a-b:ℕ):ZMod a)*remD a))
      unfold mate
      rw [Int.cast_one,← e,mul_assoc,ZMod.mul_inv_of_unit _ u,mul_one,
        ZMod.val_natCast_of_lt (by omega : a-b < a)]
    have h₄ : ¬Odd (a-b) := by
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      rintro ⟨z,hz⟩
      omega
    rw [h₃,if_neg h₄,if_neg h₄]
    exact ⟨by omega,rfl⟩

private theorem amgm_small {x y z : ℕ} (h : x ≤ y) (g : x ≤ z) :
    27*(x*y*z) ≤ (x+y+z)^3 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le g
  have h : 0 ≤ ((u:ℤ)-v)^2 := sq_nonneg _
  have h₁ : 0 ≤ (u:ℤ)^2 - u*v + v^2 := by
    nlinarith only [h,sq_nonneg (u:ℤ),sq_nonneg (v:ℤ)]
  zify
  nlinarith only [mul_nonneg (Int.natCast_nonneg x) h₁,show 0 ≤ ((u:ℤ)+v)^3 by positivity]

private theorem amgm (x y z : ℕ) : 27*(x*y*z) ≤ (x+y+z)^3 := by
  rcases le_total x y with h|h
  · rcases le_total x z with g|g
    · exact amgm_small h g
    · linarith only [amgm_small g (g.trans h)]
  · rcases le_total y z with g|g
    · linarith only [amgm_small h g]
    · linarith only [amgm_small (g.trans h) g]

private theorem three_sum (hb : 1 < b) (sq : Squarefree b)
    (hc : 3 ≤ b.primeFactors.card) (h : b ≤ p^3) : 3*b ≤ p*deriv b := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hc
  let T := ({x,y,z} : Finset ℕ)
  have hT : T ⊆ b.primeFactors := by
    intro t ht
    simp only [T,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  have h₁ := prod_dvd_prod_of_subset T b.primeFactors (fun i => i) hT
  rw [Nat.prod_primeFactors_of_squarefree sq] at h₁
  have h₂ := sum_le_sum_of_subset (f := fun i => b/i) hT
  simp [T,hxy,hxz,hyz] at h₁ h₂
  have hv : x*y*z ≤ b := by
    rw [mul_assoc]
    exact Nat.le_of_dvd (by omega) h₁
  have hs : b/x + b/y + b/z ≤ deriv b := by
    rw [add_assoc]
    exact h₂
  have hmul : b^2 ≤ (b/x)*(b/y)*(b/z) := by
    apply le_of_mul_le_mul_left _ (show 0 < b by omega)
    calc
      _ = (x*y*z) * (b/x*(b/y)*(b/z)) := by
        rw [show x*y*z * (b/x*(b/y)*(b/z)) = (x*(b/x))*(y*(b/y))*(z*(b/z)) by ring,
          Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hx),
          Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hy),
          Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hz)]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ hv
  have h₃ := (Nat.mul_le_mul_left 27 hmul).trans
    ((amgm _ _ _).trans (Nat.pow_le_pow_left hs 3))
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow p]
  calc
    _ = b * (27*b^2) := by ring
    _ ≤ _ := Nat.mul_le_mul h h₃

private theorem dominant_two (hn : 1 < n) (np : ¬n.Prime)
    (hl : ∀ p ∈ n.primeFactors, Local n p)
    (ha : Squarefree a) (hb : Squarefree b) (hb' : 1 < b)
    (hab : b < a) (hprod : n = a*b) (hk : a.primeFactors.card = 2)
    (ht : 3 ≤ b.primeFactors.card) :
    b*deriv a + 1 < a*deriv b := by
  have hor : ∃ p q, p < q ∧ a.primeFactors = {p,q} := by
    obtain ⟨p,q,h,e⟩ := card_eq_two.mp hk
    rcases lt_or_gt_of_ne h with h'|h'
    · exact ⟨p,q,h',e⟩
    · exact ⟨q,p,h',by rw [e];ext x;simp [or_comm]⟩
  obtain ⟨p,q,hpq,h⟩ := hor
  have hp : p ∈ a.primeFactors := by simp [h]
  have hq : q ∈ a.primeFactors := by simp [h]
  have hpn := (Nat.prime_of_mem_primeFactors hp).pos
  have hqn := (Nat.prime_of_mem_primeFactors hq).pos
  have eq : a = p*q := by
    have e := Nat.prod_primeFactors_of_squarefree ha
    simpa [h,hpq.ne] using e.symm
  have hqn' : q ∈ n.primeFactors := by
    rw [hprod,Nat.primeFactors_mul (by omega) (by omega)]
    exact mem_union_left _ hq
  have e := cofactor_lower hn np hqn' (hl q hqn')
  rw [hprod,eq,show p*q*b=p*b*q by ring,Nat.mul_div_cancel _ hqn] at e
  have hle : q ≤ p^2 := by
    have h₁ := Nat.mul_lt_mul_of_pos_left hab hpn
    rw [eq,show p*(p*q)=q*(p^2) by ring] at h₁
    have h₂ := lt_of_mul_lt_mul_left (e.trans h₁) (Nat.zero_le q)
    omega
  have he : b ≤ p^3 := by
    rw [eq] at hab
    exact hab.le.trans (by rw [show p^3=p*p^2 by ring];exact Nat.mul_le_mul_left p hle)
  have h₃ := three_sum hb' hb ht he
  have h₄ : deriv a = q+p := by
    unfold deriv
    rw [h,sum_pair hpq.ne,eq,Nat.mul_div_cancel_left _ hpn,Nat.mul_div_cancel _ hqn]
  rw [h₄,eq]
  nlinarith only [Nat.mul_le_mul_right q h₃, Nat.mul_le_mul_left b hpq.le,
    Nat.mul_le_mul_right q (show 2 ≤ b by omega),hqn]

private theorem dominant_count (hn : 1 < n) (np : ¬n.Prime)
    (hl : ∀ p ∈ n.primeFactors, Local n p)
    (ha : Squarefree a) (hb : Squarefree b) (hb' : 1 < b)
    (hab : b < a) (hprod : n = a*b)
    (ht : 5 ≤ a.primeFactors.card + b.primeFactors.card)
    (hf : a*deriv b ≤ b*deriv a + 1) :
    3 ≤ a.primeFactors.card := by
  by_contra! h
  have h₁ : a.primeFactors.card ≠ 0 := by
    intro e
    have hh := Nat.prod_primeFactors_of_squarefree ha
    rw [card_eq_zero.mp e,prod_empty] at hh
    omega
  have h₃ : 3 ≤ b.primeFactors.card := by omega
  by_cases h₂ : a.primeFactors.card = 2
  · exact (not_lt_of_ge hf) (dominant_two hn np hl ha hb hb' hab hprod h₂ h₃)
  have hi : a.primeFactors.card = 1 := by omega
  obtain ⟨p,hp⟩ := card_eq_one.mp hi
  have e := Nat.prod_primeFactors_of_squarefree ha
  rw [hp,prod_singleton] at e
  have h₄ : deriv a = 1 := by
    unfold deriv
    rw [hp,sum_singleton,e,Nat.div_self (by omega)]
  have h₅ : 3 ≤ deriv b := by
    have t := three_sum hb' hb h₃ (show b ≤ b^3 from Nat.le_pow (by decide))
    rw [mul_comm 3] at t
    exact le_of_mul_le_mul_left t (by omega)
  rw [h₄,mul_one] at hf
  nlinarith

private def Shift (a n : ℕ) (s : ℤ) : Prop :=
  ∀ p ∈ a.primeFactors, (p:ℤ)-s ∣ (n:ℤ)-1 ∧ ¬ (p:ℤ)+s ∣ (n:ℤ)-1

/-- At equal integer parts the larger product needs at least three prime factors. -/
private def SizeRule (a b : ℕ) : Prop :=
  let t := (↑(deriv a / a : ℕ) : ℤ) - ↑(deriv b / b : ℕ)
  if t = 0 then 3 ≤ a.primeFactors.card
  else 1723 + 10000*(t.natAbs-1) ≤ (if 0 < t then a else b).primeFactors.card

/-- A single sign would require many primes and a nonzero integer part. -/

private def Pure : Prop :=
  ∀ a : ℕ, Squarefree a → Odd a → ¬ 3 ∣ a →
    ∀ s : ℤ, (s = 1 ∨ s = -1) → Shift a a s →
    ∀ j : ℕ, 1723 + 10000*j ≤ a.primeFactors.card →
    (deriv a : ℤ) = s + a*((j:ℤ)+1) → False

/-- For mixed signs the larger product fixes its odd neighbor, including the orientation. -/

private def Mixed : Prop :=
  ∀ a : ℕ,
    let b := partner a
    let s := direction a
    1 < b → b < a → Squarefree (a*b) → Odd (a*b) → ¬3 ∣ a*b →
    5 ≤ a.primeFactors.card + b.primeFactors.card →
    Shift a (a*b) s → Shift b (a*b) (-s) → SizeRule a b →
    (b:ℤ)*remD a - (a:ℤ)*remD b = s → False

private structure SplitData (n a b : ℕ) (s c : ℤ) : Prop where
  posA : 0 < a
  posB : 0 < b
  prod : n = a*b
  size : 5 ≤ a.primeFactors.card + b.primeFactors.card
  sign : s = 1 ∨ s = -1
  left : Shift a n s
  right : Shift b n (-s)
  eqn : (b:ℤ)*deriv a - (a:ℤ)*deriv b = s + (n:ℤ)*c
  up : 0 < c → 1723 + 10000*(c.natAbs-1) ≤ a.primeFactors.card
  down : c < 0 → 1723 + 10000*(c.natAbs-1) ≤ b.primeFactors.card

private theorem SplitData.swap (h : SplitData n a b s c) : SplitData n b a (-s) (-c) := by
  refine ⟨h.posB,h.posA, h.prod.trans (mul_comm _ _),?_,?_,h.right,?_,?_,?_,?_⟩
  · rw [add_comm];exact h.size
  · have := h.sign;omega
  · rw [neg_neg];exact h.left
  · linear_combination -h.eqn
  · intro e
    rw [Int.natAbs_neg]
    exact h.down (by omega)
  · intro e
    rw [Int.natAbs_neg]
    exact h.up (by omega)

private theorem pure_case (h₁ : Pure) (sq : Squarefree n) (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (hn : 1 < n) (h : SplitData n a 1 s c) : False := by
  have ea := h.prod
  rw [mul_one] at ea
  subst n
  have hk := h.size
  rw [Nat.primeFactors_one,card_empty,add_zero] at hk
  have hm := three_sum hn sq (by omega) (show a ≤ a^3 from Nat.le_pow (by decide))
  rw [mul_comm 3] at hm
  have he : 3 ≤ deriv a := le_of_mul_le_mul_left hm (by omega)
  have hf := h.eqn
  have hz : deriv 1 = 0 := by simp [deriv]
  rw [Nat.cast_one,one_mul,hz,Nat.cast_zero,mul_zero,sub_zero] at hf
  have hc : 0 < c := by
    by_contra! ht
    have hs := h.sign
    have hneg := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) ht
    omega
  apply h₁ a sq ho h3 s h.sign h.left _ (h.up hc)
  rwa [show (↑(c.natAbs-1:ℕ):ℤ)+1 = c by omega]

private theorem ordered_case (h₁ : Pure) (h₂ : Mixed)
    (hn : 1 < n) (np : ¬n.Prime) (sq : Squarefree n) (ho : Odd n)
    (h3 : ¬ 3 ∣ n) (hl : ∀ p ∈ n.primeFactors, Local n p)
    (h : SplitData n a b s c) (hab : b ≤ a) : False := by
  have hb := h.posB
  by_cases eq : b = 1
  · subst b
    exact pure_case h₁ sq ho h3 hn h
  have hb' : 1 < b := by omega
  have ha' : 1 < a := by omega
  have had : a ∣ n := ⟨b,h.prod⟩
  have hbd : b ∣ n := ⟨a,h.prod.trans (mul_comm a b)⟩
  have h₀ : (b:ℤ)*deriv a - (a:ℤ)*deriv b = s + (a:ℤ)*b*c := by
    rw [h.eqn,h.prod,Nat.cast_mul]
  obtain ⟨det,ft⟩ := adjacent ha' hb' h.sign h₀
  have hab' : b < a := by
    apply lt_of_le_of_ne hab
    intro e
    rw [e,sub_self] at det
    have := h.sign
    omega
  obtain ⟨hp,hd⟩ := recover_odd (ho.of_dvd_nat had) (ho.of_dvd_nat hbd)
    hb' hab' h.sign det
  have hs : SizeRule a b := by
    unfold SizeRule
    dsimp only
    rw [← ft]
    by_cases hc : c = 0
    · rw [if_pos hc]
      have h₅ : a*deriv b ≤ b*deriv a + 1 := by
        have hz := h.eqn
        rw [hc,mul_zero,add_zero] at hz
        have hsg := h.sign
        have e : (a:ℤ)*deriv b ≤ (b:ℤ)*deriv a + 1 := by omega
        exact_mod_cast e
      exact dominant_count hn np hl (Squarefree.squarefree_of_dvd had sq)
        (Squarefree.squarefree_of_dvd hbd sq) hb' hab' h.prod h.size h₅
    · rw [if_neg hc]
      split_ifs with hg
      · exact h.up hg
      · exact h.down (by omega)
  have hmain := h₂ a
  dsimp only at hmain
  rw [hp,hd,← h.prod] at hmain
  exact hmain hb' hab' sq ho h3 h.size h.left h.right hs det

private theorem block_primes (n : ℕ) (v : Bool) :
    (block (side n v)).primeFactors = side n v :=
  Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)

private theorem block_pos (n : ℕ) (v : Bool) : 0 < block (side n v) :=
  prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos)

private theorem factor_pair (sq : Squarefree n) :
    n = block (side n false) * block (side n true) := by
  simp only [block,side,Bool.false_eq_true,if_false,if_true]
  rw [prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree sq]

private theorem block_sum (h : n = b*a) :
    (∑ p ∈ a.primeFactors, n/p) = b*deriv a := by
  unfold deriv
  rw [mul_sum]
  exact sum_congr rfl fun p hp => by
    rw [h,Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hp)]

private theorem assemble (hn : 1 < n) (sq : Squarefree n)
    (hk : 5 ≤ n.primeFactors.card) (hl : ∀ p ∈ n.primeFactors, Local n p)
    (he : signedSum n = 1 + (n:ℤ)*c)
    (hup : 0 < c → 1723 + 10000*(c.natAbs-1) ≤ (side n false).card)
    (hdn : c < 0 → 1723 + 10000*(c.natAbs-1) ≤ (side n true).card) :
    SplitData n (block (side n false)) (block (side n true)) 1 c := by
  have h := factor_pair sq
  refine ⟨block_pos _ _,block_pos _ _,h,?_,Or.inl rfl,?_,?_,?_,?_,?_⟩
  · rw [block_primes,block_primes]
    simp only [side,Bool.false_eq_true,if_false,if_true]
    rwa [card_filter_add_card_filter_not]
  · intro p hp
    rw [block_primes] at hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    have e : eps n p = 1 := if_pos (by simpa using b)
    have t := sign_data (Nat.prime_of_mem_primeFactors a).two_le hn (hl p a)
    rw [e] at t
    exact ⟨t.2.1,t.2.2.1⟩
  · intro p hp
    rw [block_primes] at hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    have e : eps n p = -1 := if_neg (by simpa using b)
    have t := sign_data (Nat.prime_of_mem_primeFactors a).two_le hn (hl p a)
    rw [e] at t
    exact ⟨t.2.1,t.2.2.1⟩
  · have h₁ := block_sum (h.trans (mul_comm _ _))
    have h₂ := block_sum h
    rw [block_primes] at h₁ h₂
    rw [split,h₁,h₂,Nat.cast_mul,Nat.cast_mul] at he
    exact he
  · rw [block_primes];exact hup
  · rw [block_primes];exact hdn

def H1 : Prop :=
  ∀ a : ℕ, Squarefree a → Odd a → ¬ 3 ∣ a →
    ∀ s : ℤ, (s = 1 ∨ s = -1) →
    (∀ p ∈ a.primeFactors, (p : ℤ) - s ∣ (a : ℤ) - 1 ∧ ¬ (p : ℤ) + s ∣ (a : ℤ) - 1) →
    ∀ j : ℕ, 1723 + 10000 * j ≤ a.primeFactors.card →
    (↑(∑ p ∈ a.primeFactors, a / p) : ℤ) = s + a * ((j : ℤ) + 1) → False

def H2 : Prop :=
  ∀ a : ℕ,
    let D := fun k : ℕ => ∑ p ∈ k.primeFactors, k / p
    let x := D a % a
    let r := (((1 : ℤ) : ZMod a) * (x : ZMod a)⁻¹).val
    let b := if Odd r then r else a - r
    let s : ℤ := if Odd r then 1 else -1
    let shift := fun (k : ℕ) (u : ℤ) => ∀ p ∈ k.primeFactors,
      (p : ℤ) - u ∣ (↑(a * b : ℕ) : ℤ) - 1 ∧ ¬ (p : ℤ) + u ∣ (↑(a * b : ℕ) : ℤ) - 1
    1 < b → b < a → Squarefree (a * b) → Odd (a * b) → ¬ 3 ∣ a * b →
    5 ≤ a.primeFactors.card + b.primeFactors.card →
    shift a s → shift b (-s) →
    (let t := (↑(D a / a : ℕ) : ℤ) - ↑(D b / b : ℕ)
     if t = 0 then 3 ≤ a.primeFactors.card
     else 1723 + 10000 * (t.natAbs - 1) ≤ (if 0 < t then a else b).primeFactors.card) →
    (b : ℤ) * x - (a : ℤ) * ↑(D b % b) = s → False

theorem main : H1 → H2 → OMA.R_mse_2615963_R3_H2_R1.H1 := by
  intro h₁ h₂ n hn np sq ho hk hl h3 hd _
  change (n:ℤ) ∣ signedSum n - 1 at hd
  obtain ⟨c,hc⟩ := hd
  have he : signedSum n = 1 + (n:ℤ)*c := by omega
  obtain ⟨up,down⟩ := carry_limit hn sq ho hk h3 hl he
  change Pure at h₁
  change Mixed at h₂
  have h := assemble hn sq hk hl he up down
  rcases le_total (block (side n true)) (block (side n false)) with hle|hle
  · exact ordered_case h₁ h₂ hn np sq ho h3 hl h hle
  · exact ordered_case h₁ h₂ hn np sq ho h3 hl h.swap hle

end OMA.R_mse_2615963_R3_H2_R1_H1_R3
