import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3: v_3=5, 5∤b, 7∤b, 11∣b
-- Adapted under Apache-2.0 from merged upstream proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3
-- Credit: @para1lel
-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean

/- The sorted prime estimates adapt AndrewRegnier's PR #15985 and the
   high-valuation and repeated-maximum branches of this problem. Deficiency
   at n/3 bounds the excess by n/4. For each possible first pair p,q after
   3, lift a quarter interval of subset sums from 243*p*q, retaining a fixed
   finite set of gaps. For prefixes m below 220000000000, check a lower
   bound for 2*m - σ(m) by bounding the next prime from abundance. This
   gives enough width even for the last prime, whose exponent here is one.
   Exclude each remaining excess z by the congruence σ(m) ∣ 2*m*y+z for the
   suffix y, ending in the exact equation (2*m - σ(m))*y = σ(m) - z. -/
namespace OMA.ThreeHighSingle
open Finset
abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

def LastSingle : Coordinates → Prop
  | [] => True
  | [x] => x.2 = 1
  | _ :: y :: ys => LastSingle (y :: ys)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      simpa [tailMinimum, number] using hpq.trans (Nat.le_self_pow he.ne' q)
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht)
      exact Nat.mul_le_mul first rest

def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, p => decide (n%p ≠ 0) && trial n fuel (p+1)

theorem trial_true (n fuel p : ℕ) : trial n fuel p = true ↔
    ∀ d, p ≤ d → d < p+fuel → ¬ d ∣ n := by
  induction fuel generalizing p with
  | zero =>
    simp only [trial,true_iff,Nat.add_zero]
    intro d lo hi
    omega
  | succ fuel ih =>
    have noFactor : n%p ≠ 0 ↔ ¬ p ∣ n := not_congr Nat.dvd_iff_mod_eq_zero.symm
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,noFactor,ih]
    constructor
    · rintro ⟨first,rest⟩ d lo hi
      by_cases same : d=p
      · exact same ▸ first
      · exact rest d (by omega) (by omega)
    · intro all
      exact ⟨all p (by omega) (by omega),fun d lo hi => all d (by omega) (by omega)⟩

def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && trial n (Nat.sqrt n-1) 2

theorem primeTest_true (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_true,Nat.prime_def_le_sqrt]
  constructor
  · exact fun ⟨minimum,trialPass⟩ => ⟨minimum,fun d lo hi => trialPass d lo (by omega)⟩
  · exact fun ⟨minimum,noDivisor⟩ => ⟨minimum,fun d lo hi => noDivisor d lo (by omega)⟩

def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if primeTest p then p else advance fuel (p+1)

theorem advance_ge (p fuel : ℕ) : p ≤ advance fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [advance]
    split
    · rfl
    · exact (Nat.le_succ p).trans (ih _)

theorem advance_le {p q : ℕ} (bound : p ≤ q) (prime : Nat.Prime q) (fuel : ℕ) :
    advance fuel p ≤ q := by
  induction fuel generalizing p with
  | zero => exact bound
  | succ fuel ih =>
    rw [advance]
    split
    · exact bound
    · rename_i composite
      have different : p ≠ q := by
        rintro rfl
        exact composite ((primeTest_true p).mpr prime)
      exact ih (by omega)

theorem weaken {p q : ℕ} {xs : Coordinates} (bound : p ≤ q) (fit : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    rcases x with ⟨r,e⟩
    exact ⟨bound.trans fit.1,fit.2⟩

def pMin : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q*pMin (q+1) r

theorem pMin_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    pMin p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [pMin,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have base := lower.trans (Nat.le_self_pow positive.ne' q)
    have tail := ih (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact Nat.mul_le_mul base tail

def pCeil : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; limitingIndex q*pCeil (q+1) r

theorem pCeil_nonneg {p : ℕ} (positive : 1 < p) (r : ℕ) : 0 ≤ pCeil p r := by
  induction r generalizing p with
  | zero => simp [pCeil]
  | succ r ih =>
    have qpos := positive.trans_le (advance_ge p 32)
    exact mul_nonneg (limitingIndex_nonneg qpos) (ih (by omega))

theorem prod_le_pCeil {p : ℕ} {xs : Coordinates} (positive : 1 < p) (fit : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ pCeil p xs.length := by
  induction xs generalizing p with
  | nil => simp [pCeil]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,_,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have qpos := positive.trans_le (advance_ge p 32)
    have first := (index_le_limitingIndex (e:=e) prime.one_lt).trans (limitingIndex_antitone qpos lower)
    have tail := ih (by omega : 1 < advance 32 p+1) (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact mul_le_mul first tail (coordinate_prod_nonneg xs) (limitingIndex_nonneg qpos)

def pNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q * pNum (q+1) r

def pDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; (q-1) * pDen (q+1) r

theorem pDen_pos {p : ℕ} (pPos : 1<p) (r : ℕ) : 0<pDen p r := by
  induction r generalizing p with
  | zero => simp [pDen]
  | succ r ih =>
    have lower := advance_ge p 32
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem pCeil_eq {p : ℕ} (pPos : 1<p) (r : ℕ) :
    pCeil p r = (pNum p r : ℚ) / pDen p r := by
  induction r generalizing p with
  | zero => simp [pCeil,pNum,pDen]
  | succ r ih =>
    have lower := advance_ge p 32
    simp only [pCeil,pNum,pDen]
    rw [ih (by omega), limitingIndex, div_mul_div_comm]
    push_cast [Nat.cast_sub (show 1 ≤ advance 32 p by omega)]; rfl


theorem pMin_mono_length {p : ℕ} (hp : 1 ≤ p) : Monotone (pMin p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r generalizing p with
  | zero =>
    simp only [pMin, mul_one]
    exact hp.trans (advance_ge p 32)
  | succ r ih =>
    simp only [pMin]
    exact Nat.mul_le_mul_left _ (ih (by omega))

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem lastSingle_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : e=1) : LastSingle xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastSingle,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

private theorem beq_false_iff {a b : ℕ} : (Nat.beq a b = false) ↔ a ≠ b :=
  ⟨fun h hab => by subst hab; exact Bool.noConfusion (h.symm.trans (Nat.beq_refl a)),
   fun h => Bool.eq_false_iff.mpr (fun ht => h (Nat.beq_eq.mp ht))⟩

def multiplier (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if Nat.beq (m%n) 0 then 1 else
    let u := multiplier (m%n) n k
    m - m*u/n

def sieve (m s z : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  !(Nat.beq (z % Nat.gcd (2*m) s) 0) ||
  (let c := multiplier (2*m) s 105
   let a := (c*(2*m))%s
   let b := (c*z)%s
   (Nat.blt 0 a && Nat.blt 0 b) && next a b ((a*(10^21/m)+b)/s))


def powLoop (p cap : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, m, s, s₀ =>
    let x := m*p
    let y := s*p+s₀
    Nat.ble cap x || (f x y && powLoop p cap f k x y s₀)

def powers (p cap m s : ℕ) (f : ℕ → ℕ → Bool) : Bool := powLoop p cap f 30 m s s

theorem powers_split {p cap m s : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s)) = true)
    (h2 : powLoop p cap f 29 (m*p) (s*p + s) s = true) :
    powers p cap m s f = true := by
  rw [powers, powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with hcap | hf
  · exact Or.inl hcap
  · exact Or.inr ⟨hf, h2⟩
def ceiling (m u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if Nat.blt (m*(i*u)^(i+1)) (10^21) then (i+1)*u else ceiling m u i

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]

def hasSmallFactor (lim y : ℕ) : Bool :=
  smallPrimes.any fun q => Nat.ble q lim && Nat.beq (y % q) 0

def rough (p : ℕ) : Bool :=
  !(Nat.beq (p % 3) 0) && !(Nat.beq (p % 5) 0) && !(Nat.beq (p % 7) 0) &&
  (Nat.ble p 101 ||
    (!(Nat.beq (p % 11) 0) && !(Nat.beq (p % 13) 0) && !(Nat.beq (p % 17) 0) &&
     !(Nat.beq (p % 19) 0) && !(Nat.beq (p % 23) 0) && !(Nat.beq (p % 29) 0) &&
     !(Nat.beq (p % 31) 0) && !(Nat.beq (p % 37) 0) && !(Nat.beq (p % 41) 0) &&
     !(Nat.beq (p % 43) 0) && !(Nat.beq (p % 47) 0) && !(Nat.beq (p % 53) 0) &&
     !(Nat.beq (p % 59) 0) && !(Nat.beq (p % 61) 0) && !(Nat.beq (p % 67) 0) &&
     !(Nat.beq (p % 71) 0) && !(Nat.beq (p % 73) 0) && !(Nat.beq (p % 79) 0) &&
     !(Nat.beq (p % 83) 0) && !(Nat.beq (p % 89) 0) && !(Nat.beq (p % 97) 0) &&
     !(Nat.beq (p % 101) 0)))

def testOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, t => f t && testOdd f k (t + 2)

def testRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  let s := if Nat.beq (lo % 2) 1 then lo else lo + 1
  testOdd f ((hi - s + 1) / 2) s

def noSuffix (s lo a b top : ℕ) : Bool :=
  Nat.ble top 4 && (List.range top).all fun j =>
    let y := (s*(j+1)-b)/a
    Nat.blt y (lo*lo) || hasSmallFactor (min (lo-1) 101) y

def step (z minRem : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2*m) s ||
  (let d := 2*m-s
   let a := s/d+1
   let lo := max q a
   (Nat.blt 1 minRem || !(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d))) &&
   (Nat.ble (10^21) (m*(lo*lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k+1, minRem, q, m, s => step z minRem (walk z k (minRem - 1)) q m s

structure Case where
  p : ℕ
  q : ℕ
  gaps : List ℕ

def bootstrap (minM mult : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/C.q+1
  powLoop 5 cap (fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap 13365 48 8 (C.q+2) m s) 13 75 124 4

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  powLoop 5 cap (fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 1 (C.q+2) m s) 13 75 124 4

def ScanOK (C : Case) : Prop :=
  scanBoot C = true ∧ ∀ z ∈ C.gaps, scanGap C z = true

theorem powLoop_split {p cap k m s s₀ : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s₀)) = true)
    (h2 : powLoop p cap f k (m*p) (s*p + s₀) s₀ = true) :
    powLoop p cap f (k + 1) m s s₀ = true := by
  rw [powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

theorem powLoop_split_eq {p cap k k1 m s s₀ m1 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hk : k + 1 = k1) (hm : m * p = m1) (hs : s * p + s₀ = s1)
    (h1 : (Nat.ble cap m1 || f m1 s1) = true)
    (h2 : powLoop p cap f k m1 s1 s₀ = true) :
    powLoop p cap f k1 m s s₀ = true := by
  subst hk; subst hm; subst hs; exact powLoop_split h1 h2

theorem or_right_true {a b : Bool} (hb : b = true) : (a || b) = true := by
  simp [hb]

theorem testOdd_split {f : ℕ → Bool} {a b s : ℕ}
    (h1 : testOdd f a s = true) (h2 : testOdd f b (s + 2 * a) = true) :
    testOdd f (a + b) s = true := by
  induction a generalizing s with
  | zero => simpa [testOdd] using h2
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, testOdd]
    rw [testOdd, Bool.and_eq_true] at h1
    rw [Bool.and_eq_true]
    exact ⟨h1.1, ih h1.2 (by simpa [show s + 2 + 2 * a = s + 2 * (a + 1) by omega] using h2)⟩

theorem testOdd_split_eq {f : ℕ → Bool} {a b c s s2 : ℕ}
    (hc : a + b = c) (hs : s + 2 * a = s2)
    (h1 : testOdd f a s = true) (h2 : testOdd f b s2 = true) :
    testOdd f c s = true := by
  subst hc; subst hs; exact testOdd_split h1 h2

theorem testOdd_one {f : ℕ → Bool} {s : ℕ} (h : f s = true) :
    testOdd f 1 s = true := by
  simp [testOdd, h]

def bootBody2 (C : Case) (m s : ℕ) : Bool :=
  bootstrap 13365 48 8 (C.q+2) m s

def bootQ2 (C : Case) (m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/C.q+1) m s (bootBody2 C)

def bootP2 (C : Case) (m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/C.q+1) m s (bootQ2 C)

def gapBody2 (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 1 (C.q+2) m s

def gapQ2 (C : Case) (z m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/C.q+1) m s (gapBody2 C z)

def gapP2 (C : Case) (z m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/C.q+1) m s (gapQ2 C z)

def bootStepPred (minM mult i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2))

theorem boot_from_testOdd {minM mult i b m s count start : ℕ}
    (hpre : (Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12) - start + 1) / 2) = count)
    (hodd : testOdd (bootStepPred minM mult i m s) count start = true) :
    bootstrap minM mult (i + 1) b m s = true := by
  have hr : testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12))
      (fun t => !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold bootstrap
  rw [hpre, hr]
  simp

def walkStepPred (z k minRem m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))

theorem walk_from_testOdd {z k minRem q m s count start : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hst : (if Nat.beq ((max q (s/(2*m-s)+1)) % 2) 1 then max q (s/(2*m-s)+1) else max q (s/(2*m-s)+1) + 1) = start)
    (hcnt : ((ceiling m (s/(2*m-s)+1+1) 12 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z k minRem m s) count start = true) :
    walk z (k + 1) minRem q m s = true := by
  have hr : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 12)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold walk step
  dsimp only
  rw [hhead, hr]
  simp

theorem sieve_sound {m s z y : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (ob : sieve m s z next = true)
    (hm : 0 < m) (hs : 0 < s) (lt : m*y < 10^21) (dv : s ∣ 2*(m*y)+z) :
    ∃ a b top j : ℕ, next a b top = true ∧ j < top ∧ (s*(j+1)-b)/a = y := by
  simp only [sieve,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_false_iff,Nat.blt_eq] at ob
  rcases ob with bad|⟨⟨ap,bp⟩,rest⟩
  · exfalso
    apply bad
    have aux := (Nat.gcd_dvd_right (2*m) s).trans dv
    rw [← mul_assoc 2] at aux
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*m) s) y)).mpr aux)
  let c := multiplier (2*m) s 105
  let a := (c*(2*m))%s
  let b := (c*z)%s
  change 0 < a at ap
  change 0 < b at bp
  have hm' : s ∣ a*y+b := by
    have h := dvd_mul_of_dvd_right dv c
    rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
      Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod] at h
    rw [Nat.dvd_iff_mod_eq_zero]
    exact h
  obtain ⟨j,ej⟩ := hm'
  have xu : y ≤ 10^21/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact lt.le)
  have jl : 1 ≤ j := by by_contra! hj; rw [show j=0 by omega,mul_zero] at ej; omega
  have ju : j ≤ (a*(10^21/m)+b)/s := (Nat.le_div_iff_mul_le hs).mpr (by
    rw [mul_comm,← ej]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ xu) _)
  refine ⟨a,b,(a*(10^21/m)+b)/s,j-1,rest,by omega,?_⟩
  rw [show j-1+1=j by omega,← ej, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ap]

theorem sPos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; exact Nat.add_pos_right _ (pow_pos hp _)
theorem pow_le_sum (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => exact le_rfl
  | succ e => exact Nat.le_add_left ..

theorem tail_pos {b : ℕ} {xs : Coordinates} (fit : TailFits b xs) : 0 < number xs := by
  induction xs generalizing b with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    obtain ⟨p,e⟩ := x
    exact Nat.mul_pos (pow_pos fit.2.2.1.pos _) (ih fit.2.2.2.2.2)

theorem sum_large (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact Nat.mul_le_mul (pow_le_sum x.1 x.2) ih

theorem strict_sum {p e b : ℕ} {xs : Coordinates} (fit : TailFits b ((p,e)::xs)) :
    number ((p,e)::xs) < divisorSum ((p,e)::xs) := by
  obtain ⟨_,_,pr,_,ep,tl⟩ := fit
  cases e with
  | zero => omega
  | succ e =>
    have lt : p^(e+1) < powerSum p (e+1) := Nat.lt_add_of_pos_left (sPos pr.pos e)
    exact (Nat.mul_lt_mul_of_pos_right lt (tail_pos tl)).trans_le
      (Nat.mul_le_mul_left _ (sum_large xs))

/-- Compare each geometric factor with p/(p-1), then sum the losses. -/
theorem slope {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
  induction xs generalizing p with
  | nil => simp [number, divisorSum]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨pt,_,_,_,_,tl⟩ := fit
    have h : p * powerSum t e ≤ p*t^e + powerSum t e := by
      have eq := powerSum_succ_mul t e
      rw [powerSum,pow_succ] at eq
      obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le pt
      nlinarith only [eq, Nat.mul_le_mul_left k (pow_le_sum t e),
        congrArg (fun v => v * powerSum t e) ek,congrArg (fun v => v * t^e) ek]
    have ht : p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
      have sub : TailFits p xs := by
        cases xs with
        | nil => trivial
        | cons x xs => obtain ⟨u,f⟩ := x; exact ⟨by have := tl.1; omega,tl.2⟩
      exact ih sub
    change p*(powerSum t e*divisorSum xs) ≤ p*(t^e*number xs) + (xs.length+1)*(powerSum t e*divisorSum xs)
    nlinarith only [Nat.mul_le_mul_right (divisorSum xs) h, Nat.mul_le_mul_left (t^e) ht,
      Nat.mul_le_mul_right (xs.length*divisorSum xs) (pow_le_sum t e)]

theorem next_bound {m s b t e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (defic : s < 2*m)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) :
    (2*m-s)*t < 2*m*(xs.length+1) := by
  have r := slope (p:=t) (xs:=(t,e)::xs) ⟨le_rfl,fit.2⟩
  rw [List.length_cons] at r
  have h := Nat.mul_lt_mul_of_pos_left ab fit.2.2.1.pos
  have hs := Nat.mul_le_mul_left (2*m) r
  suffices hb : (2*m-s)*t*divisorSum ((t,e)::xs)<2*m*(xs.length+1)*divisorSum ((t,e)::xs) from
    Nat.lt_of_mul_lt_mul_right hb
  nlinarith only [h,hs,congrArg (fun x => x*t*divisorSum ((t,e)::xs)) (Nat.sub_add_cancel defic.le)]

theorem pow_loop {k p cap s₀ m₀ d e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) (low : d<e) (hi : e≤d+k) (bound : m₀*p^e < cap)
    (ok : powLoop p cap f k (m₀*p^d) (s₀*powerSum p d) s₀ = true) :
    f (m₀*p^e) (s₀*powerSum p e) = true := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have lt : m₀*p^(d+1) < cap :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp low)).trans_lt bound
    rw [powLoop, mul_assoc m₀, ← pow_succ, show s₀*powerSum p d*p+s₀ = s₀*powerSum p (d+1) by
      rw [powerSum_succ_mul]; ring] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,not_le.mpr lt,false_or] at ok
    rcases (show d+1≤e from low).eq_or_lt with h|h
    · simpa only [h] using ok.1
    · exact ih h (by omega) ok.2

theorem powers_sound {p cap m s e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 5≤p) (ep : 0<e) (mp : 0 < m) (capH : cap≤10^21) (ub : m*p^e<cap)
    (ok : powers p cap m s f = true) : f (m*p^e) (s*powerSum p e) = true := by
  have eu : e ≤ 30 := by
    by_contra! bad
    have lt : 5^31 ≤ m*p^e := (Nat.pow_le_pow_left hp _).trans
      ((Nat.pow_le_pow_right (by omega : 0<p) bad).trans (Nat.le_mul_of_pos_left _ mp))
    exact (by decide : ¬5^31<10^21) (lt.trans_lt (ub.trans_le capH))
  apply pow_loop (k:=30) (d:=0) (f:=f) (by omega) ep eu ub
  simpa [powers, powerSum] using ok


theorem powers3_sound {p cap : ℕ} {f : ℕ → ℕ → Bool} {m s s₀ j : ℕ}
    (_pl : 5 ≤ p) (jp : 3 ≤ j) (_mp : 0 < m) (_hcap : cap ≤ 10^21)
    (lt : m * p ^ j < cap)
    (ok : powLoop p cap f 13 (m * p ^ 2) (s * powerSum p 2) s₀ = true)
    (hs₀ : s = s₀) (hj15 : j ≤ 15) :
    f (m * p ^ j) (s * powerSum p j) = true := by
  subst hs₀
  have h1 : ∀ t, 1 ≤ t → t ≤ 13 → m * p ^ (t + 2) < cap →
      powLoop p cap f 13 (m * p ^ 2) (s * powerSum p 2) s = true →
      f (m * p ^ (t + 2)) (s * powerSum p (t + 2)) = true := by
    intro t ht ht13 hlt hok
    have go : ∀ k u m0 s0, 1 ≤ u → u ≤ k → m0 * p ^ u < cap →
        powLoop p cap f k m0 s0 s = true →
        f (m0 * p ^ u) (s0 * p ^ u + s * powerSum p (u - 1)) = true := by
      intro k
      induction k with
      | zero => intro u _ _ hu hle; omega
      | succ k ih =>
        intro u m0 s0 hu hle hlt' hok'
        simp only [powLoop, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok'
        have hstep : m0 * p < cap := by
          have hp1 : p ≤ p ^ u := Nat.le_self_pow (by omega) p
          exact lt_of_le_of_lt (Nat.mul_le_mul_left m0 hp1) hlt'
        have hok2 := hok'.resolve_left (by omega)
        rcases eq_or_lt_of_le hu with rfl | hgt
        · simpa [powerSum] using hok2.1
        · have hu1 : 1 ≤ u - 1 := by omega
          have hlt2 : (m0 * p) * p ^ (u - 1) < cap := by
            rw [mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega]; exact hlt'
          have hres := ih (u - 1) (m0 * p) (s0 * p + s) hu1 (by omega) hlt2 hok2.2
          have hm_eq : m0 * p * p ^ (u - 1) = m0 * p ^ u := by
            rw [mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega]
          have hs_eq : (s0 * p + s) * p ^ (u - 1) + s * powerSum p (u - 1 - 1) =
              s0 * p ^ u + s * powerSum p (u - 1) := by
            have hps : powerSum p (u - 1) = p ^ (u - 1) + powerSum p (u - 1 - 1) := by
              cases hu' : u - 1 with
              | zero => omega
              | succ r =>
                simp only [Nat.add_sub_cancel]
                rw [powerSum, add_comm]
            rw [hps, add_mul, mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega, mul_add]
            ring
          rw [hm_eq, hs_eq] at hres
          exact hres
    have hres := go 13 t (m * p ^ 2) (s * powerSum p 2) ht ht13
      (by rw [mul_assoc, ← pow_add, show 2 + t = t + 2 by omega]; exact hlt) hok
    have hm_eq : m * p ^ 2 * p ^ t = m * p ^ (t + 2) := by rw [mul_assoc, ← pow_add, add_comm]
    have hs_eq : s * powerSum p 2 * p ^ t + s * powerSum p (t - 1) = s * powerSum p (t + 2) := by
      have hkey : ∀ r, 1 ≤ r → powerSum p (r + 2) = powerSum p 2 * p ^ r + powerSum p (r - 1) := by
        intro r hr
        induction r with
        | zero => omega
        | succ r ih =>
          rcases r with _ | r
          · simp [powerSum]; ring
          · rw [show r + 1 + 1 + 2 = (r + 1 + 2) + 1 by omega, powerSum_succ_mul, ih (by omega)]
            simp only [Nat.add_sub_cancel]
            rw [powerSum_succ_mul p r, pow_succ]
            ring
      rw [hkey t ht]; ring
    rw [hm_eq, hs_eq] at hres
    exact hres
  have ht1 : 1 ≤ j - 2 := by omega
  have ht13 : j - 2 ≤ 13 := by omega
  have hj_eq : j - 2 + 2 = j := by omega
  have res := h1 (j - 2) ht1 ht13 (by rwa [hj_eq]) ok
  rwa [hj_eq] at res

theorem hasSmallFactor_sound {lim y : ℕ} (h : hasSmallFactor lim y = true) :
    ¬ y.Coprime lim.factorial := by
  simp only [hasSmallFactor, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨q, hqm, hqle, hqmod⟩ := h
  have hqp : q.Prime := by
    revert hqm
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  have hqd1 : q ∣ y := Nat.dvd_of_mod_eq_zero hqmod
  have hqd2 : q ∣ lim.factorial := hqp.dvd_factorial.mpr hqle
  intro hcop
  have h1 := Nat.dvd_gcd hqd1 hqd2
  rw [hcop.gcd_eq_one] at h1
  exact hqp.not_dvd_one h1

theorem not_mod_zero_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    (!(Nat.beq (p % q) 0)) = true := by
  simp only [Bool.not_eq_true', beq_false_iff]
  intro h
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h)
  omega

theorem rough_sound {p : ℕ} (hp : p.Prime) (lb : 7 < p) : rough p = true := by
  unfold rough
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  refine ⟨⟨⟨not_mod_zero_of_prime hp (by decide) (by omega),
            not_mod_zero_of_prime hp (by decide) (by omega)⟩,
            not_mod_zero_of_prime hp (by decide) (by omega)⟩, ?_⟩
  by_cases h101 : p ≤ 101
  · exact Or.inl h101
  · right
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      not_mod_zero_of_prime hp (by decide) (by omega),
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩

theorem ceiling_bound {t m u l k : ℕ} (lk : l≤k)
    (tp : 0 < t) (size : m*t^l<10^21) (lt : t<l*u) : t<ceiling m u k := by
  induction k generalizing l with
  | zero => simp only [show l=0 by omega,zero_mul] at lt;omega
  | succ k ih =>
    rw [ceiling]
    simp only [Nat.blt_eq]
    split
    · exact lt.trans_le (Nat.mul_le_mul_right u lk)
    · rename_i bad
      by_cases h : l≤k
      · exact ih h size lt
      have eq : l=k+1 := by omega
      subst l
      have hl : t<k*u := by
        by_contra! h
        exact bad ((Nat.mul_le_mul_left m (Nat.pow_le_pow_left h _)).trans_lt size)
      apply ih (l:=k) le_rfl _ hl
      exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right tp (Nat.le_succ _))).trans_lt size

theorem power_lower {p e b : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ []) :
    (p+1)*p^e*number xs < divisorSum ((p,e+1)::xs) := by
  change _ < powerSum p (e+1)*divisorSum xs
  have le : (p+1)*p^e ≤ powerSum p (e+1) := by
    rw [powerSum, pow_succ];nlinarith only [pow_le_sum p e]
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨q,f⟩ := x
    exact (Nat.mul_lt_mul_of_pos_left (strict_sum fit.2.2.2.2.2) (by have := fit.2.2.1.pos; positivity : 0<(p+1)*p^e)).trans_le (Nat.mul_le_mul_right _ le)

theorem first_lower {p e b s m z : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ [])
    (sz : z<s) (eq : s*divisorSum ((p,e+1)::xs) = 2*(m*number ((p,e+1)::xs))+z) :
    s<2*m ∧ s/(2*m-s)+1≤p := by
  have lower := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (power_lower fit ne))
  rw [eq,Nat.succ_eq_add_one,mul_add,mul_one, number_cons] at lower
  dsimp only at lower
  have pl : s*(p+1)<2*m*p := by
    by_contra! bad
    have v := Nat.mul_le_mul_right (p^e*number xs) bad
    rw [pow_succ] at lower
    nlinarith only [lower,sz,v]
  have lt : s<2*m := by nlinarith only [pl, Nat.zero_le s]
  refine ⟨lt, (Nat.div_lt_iff_lt_mul (by omega : 0<2*m-s)).mpr ?_⟩
  nlinarith only [pl, congrArg (fun x => p*x) (Nat.sub_add_cancel lt.le)]

theorem power_min {b p e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e)::xs)) :
    p^(xs.length+1) ≤ number ((p,e)::xs) := by
  induction xs generalizing b p e with
  | nil => simpa [number] using Nat.le_self_pow fit.2.2.2.2.1.ne' p
  | cons x xs ih =>
    obtain ⟨t,k⟩ := x
    have ht := fit.2.2.2.2.2
    have tb := ht.1
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.le_self_pow fit.2.2.2.2.1.ne' p)
      ((Nat.pow_le_pow_left (by omega : p≤t) _).trans (ih ht))

theorem single_upper {m s t b e r : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs))
    (df : s<2*m) (er : r=xs.length+1) : t < r*(s/(2*m-s)+1+1) ∧ (r=1 → t ≤ s / (2*m-s)+1) := by
  have bound := next_bound fit df ab
  rw [←er] at bound
  have dp : 0<2*m-s := by omega
  have v : s < (s/(2*m-s)+1)*(2*m-s) := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have q : 2*m < (s/(2*m-s)+1+1)*(2*m-s) := by rw [add_mul,one_mul];omega
  have u := bound.trans (Nat.mul_lt_mul_of_pos_right q (by omega : 0<r))
  have l : t < r*(s/(2*m-s)+1+1) := by
    have e : (s/(2*m-s)+1+1)*(2*m-s)*r=(2*m-s)*(r*(s/(2*m-s)+1+1)) := by ring
    rw [e] at u
    exact Nat.lt_of_mul_lt_mul_left u
  exact ⟨l,fun hr => by rw [hr,one_mul] at l;omega⟩

theorem testOdd_sound {f : ℕ → Bool} {k s t : ℕ} (ok : testOdd f k s = true)
    (hs : s % 2 = 1) (ht : t % 2 = 1) (lb : s ≤ t) (ub : t < s + 2 * k) : f t = true := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [testOdd, Bool.and_eq_true] at ok
    by_cases heq : t = s
    · exact heq ▸ ok.1
    · exact ih ok.2 (by omega) (by omega) (by omega)

theorem range_sound {lo hi t : ℕ} {f : ℕ → Bool} (ok : testRange lo hi f = true)
    (ht : Odd t) (lb : lo ≤ t) (ub : t < hi) : f t = true := by
  obtain ⟨m, hm⟩ := ht
  have htm : t % 2 = 1 := by omega
  unfold testRange at ok
  dsimp only at ok
  split at ok
  · rename_i h
    have hsm : lo % 2 = 1 := Nat.beq_eq.mp h
    exact testOdd_sound ok hsm htm lb (by omega)
  · rename_i h
    have hsm : lo % 2 ≠ 1 := fun h1 => h (Nat.beq_eq.mpr h1)
    exact testOdd_sound ok (by omega) htm (by omega) (by omega)

theorem coprime_suffix {b d : ℕ} {xs : Coordinates} (fit : TailFits b xs) (lt : d < b) :
    (number xs).Coprime d.factorial := by
  induction xs generalizing b with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨bt,_,tp,_,_,tl⟩ := fit
    have cp := tp.coprime_iff_not_dvd.mpr (fun dv : t ∣ d.factorial => (lt.trans_le bt).not_ge (tp.dvd_factorial.mp dv))
    rw [number_cons]
    exact (cp.pow_left _).mul_left (ih tl (by omega))

theorem walk_sound {z k minRem b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k minRem b m s = true) (hmin : minRem ≤ xs.length+1) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing minRem b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
    simp only [walk,step,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.blt_eq,beq_false_iff] at ok
    cases xs with
    | nil =>
      have ep1 : e=1 := rep
      subst e
      simp only [divisorSum,number,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,pow_one,powerSum,zero_add] at eq lt
      have df : s<2*m := by
        by_contra! bad
        nlinarith only [eq,sz,Nat.mul_le_mul_right t bad]
      have prod : s-z = t*(2*m-s) := by
        have h := congrArg (fun x => t*x) (Nat.sub_add_cancel df.le)
        nlinarith only [eq, h, Nat.sub_add_cancel sz.le]
      have div : (s-z)/(2*m-s) = t := by rw [prod,Nat.mul_div_cancel _ (by omega : 0<2*m-s)]
      have rem : (s-z)%(2*m-s) = 0 := Nat.mod_eq_zero_of_dvd ⟨t, by rw [prod,mul_comm]⟩
      simp only [List.length_nil] at hmin
      rw [div] at ok
      omega
    | cons x xs =>
      obtain ⟨p,j⟩ := x
      obtain ⟨df,low⟩ : s<2*m ∧ s/(2*m-s)+1≤t := by
        cases e with
        | zero => omega
        | succ e => exact first_lower fit (by simp) sz eq
      have us := single_upper fit ab df (r:=((p,j)::xs).length+1) rfl
      have many := (ok.resolve_left (by omega)).2
      simp only [List.length_cons] at minpow len fuel us
      have ll : max b (s/(2*m-s)+1) ≤ t := max_le bt low
      have powlim : m*t^(xs.length+1+1)<10^21 := (Nat.mul_le_mul_left _ minpow).trans_lt lt
      have square : m * (max b (s/(2*m-s)+1) * max b (s/(2*m-s)+1)) < 10^21 := by
        rw [← sq]
        exact (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left ll 2).trans
          (Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)))).trans_lt powlim
      rcases many with (bad|inv)|ok
      · omega
      · obtain ⟨a,c,top,v,h,hv,he⟩ := sieve_sound inv mp (by omega) lt (dvd_of_mul_right_eq _ eq)
        simp only [noSuffix,Bool.and_eq_true] at h
        have w := List.all_eq_true.mp h.2 v (List.mem_range.mpr hv)
        simp only [Bool.or_eq_true, Nat.blt_eq, he] at w
        have low2 : (max b (s/(2*m-s)+1)) * (max b (s/(2*m-s)+1)) ≤ number ((t,e)::(p,j)::xs) := by
          rw [← sq]
          exact (Nat.pow_le_pow_left ll 2).trans ((Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)).trans minpow)
        exact hasSmallFactor_sound (w.resolve_left low2.not_gt) (coprime_suffix (b:=t) ⟨le_refl _,fit.2⟩ (by omega))
      have up := ceiling_bound len tp powlim us.1
      have next := range_sound ok fit.2.2.2.1 ll up
      simp only [Bool.or_eq_true,rough_sound fit.2.2.1 (by omega)] at next
      replace next := next.resolve_left (by decide)
      have limit : (10^21-1)/t+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) t;omega
      have lt' : m*t^e*number ((p,j)::xs)<10^21 := by simpa only [number_cons,mul_assoc] using lt
      have pt := tl.1
      have power : t ≤ number ((p,j)::xs) := (show t≤p by omega).trans
        ((Nat.le_self_pow (by omega : xs.length+1≠0) p).trans (power_min tl))
      have l : m*t^e<(10^21-1)/t+1 := by
        apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le tp).mpr
        have := (Nat.mul_le_mul_left (m*t^e) power).trans_lt lt'
        omega
      have child := powers_sound (by omega) ep mp limit l next
      exact ih child (by simp only [List.length_cons] at hmin ⊢; omega) (by omega) (Nat.mul_pos mp (pow_pos tp _))
        (sz.trans_le (Nat.le_mul_of_pos_right _ (sPos tp e))) tl rep (by omega) (by omega) lt'
        (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using eq)

/-- The prefix has exactly this divisor sum and contains only primes below b. -/
structure Prefix (b m s : ℕ) : Prop where
  eq : s = ∑ d ∈ m.divisors, d
  lt : ∀ t : ℕ, t.Prime → t ∣ m → t<b

theorem Prefix.extend {m s b p j : ℕ} (h : Prefix b m s) (bp : b≤p) (hp : p.Prime) :
    Prefix (p+2) (m*p^j) (s*powerSum p j) := by
  have cp : m.Coprime (p^j) := (hp.coprime_iff_not_dvd.mpr (fun d => (not_lt.mpr bp) (h.lt _ hp d))).symm.pow_right _
  constructor
  · rw [cp.sum_divisors_mul,h.eq, ← ArithmeticFunction.sigma_one_apply (p^j),
      ArithmeticFunction.sigma_one_apply_prime_pow hp,powerSum_eq_sum]
  · intro t tp dv
    rcases tp.dvd_mul.mp dv with d|d
    · have := h.lt _ tp d; omega
    · have := (Nat.prime_dvd_prime_iff_eq tp hp).mp (tp.dvd_of_dvd_pow d);omega

theorem Prefix.small {m s b n : ℕ} (h : Prefix b m s)
    (prim : ∀ d∈n.properDivisors,d.Deficient) (dv : m ∣ n) (lt : m<n) : s<2*m := by
  have defic := prim m (Nat.mem_properDivisors.mpr ⟨dv,lt⟩)
  rw [h.eq,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at defic
  omega

theorem bootstrap_bound {minM mult b m s i : ℕ} (ok : bootstrap minM mult i b m s = true) (df : s<2*m)
    (h : m<220000000000) : minM ≤ m ∧ (s+1152≤2*m ∨ mult * ceiling m (s/(2*m-s)+1+1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {minM mult b m s i t e : ℕ} (ok : bootstrap minM mult i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12)
    (le : m*t^e<220000000000) : bootstrap minM mult (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    have ub : t≤220000000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp];decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)
def Case.base (C : Case) := 375*C.p*C.q

def Covers (C : Case) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ C.gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled (C : Case) (m : ℕ) := ∃ n : ℕ, m ≤ 4*n ∧ Covers C m.properDivisors n

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def grow (g m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+g ≤ n) && grow g m t (n+d) d L

private theorem enlarge {C : Case} {g : ℕ} (gb : ∀ z ∈ C.gaps, z ≤ g) {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers C S n) (h : grow g m t n last L = true) : Covers C m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow,decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T,ht,e⟩ := cov z (hz.trans h) ok
    exact ⟨T,ht.trans sub,e⟩
  | cons a L ih =>
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨la,dv,lt,gap⟩,h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv,lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T,ht,e⟩ := cov z hz₀ ok
        exact ⟨T,ht.trans (subset_insert ..),e⟩
      obtain ⟨T,ht,e⟩ := cov (z-a) (by omega) (fun hz => by have := gb _ hz; omega)
      refine ⟨insert a T,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))),e]; omega

private def bank (B : List ℕ) (p : ℕ) := B.filter (fun d => decide (¬p ∣ d))

private def bankOK (B : List ℕ) (m p : ℕ) :=
  (bank B p).Nodup ∧ (∀ d ∈ bank B p, d ∣ m ∧ d < m ∧ ¬p ∣ d) ∧
  ∀ r ∈ List.range p, ∃ j ∈ List.range 9, possible (bank B p) (r+j*p) = true

private instance (B : List ℕ) (m p : ℕ) : Decidable (bankOK B m p) := by
  unfold bankOK; infer_instance

structure Seeded (C : Case) : Prop where
  lower : 13 ≤ C.p ∧ 17 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,5,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,5,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (13 ≤ C.p ∧ 17 ≤ C.q) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [3,5,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [3,5,C.p,C.q], bankOK ((L++D).take 14) C.base p

private instance (C : Case) (g k n last : ℕ) (L D : List ℕ) :
    Decidable (seedCheck C g k n last L D) := by unfold seedCheck; infer_instance

private theorem start {C : Case} {g k n last : ℕ} {L D : List ℕ}
    (check : seedCheck C g k n last L D) : Seeded C := by
  obtain ⟨low,gg,gb,safe,tiny,sparse,nd,h,ok,cert,le,bank⟩ := check
  have init : Covers C L.toFinset k := by
    intro z hz s
    have a := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    exact possible_sound nd (a.resolve_left s)
  refine ⟨low,fun z hz => (gb z hz).trans gg,safe,tiny,sparse,⟨n,le,enlarge gb ?_ ?_ init cert⟩,⟨_,bank⟩⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

def Reserve (C : Case) (B p : ℕ) : Prop :=
  ∀ z : ℕ, B ≤ 4*z → ∃ v : ℕ, v ≤ z/p ∧ z/p-v ∉ C.gaps ∧
    ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬p ∣ d) ∧ ∑ d ∈ T, d = z%p+v*p

private theorem small_reserve {C : Case} {p : ℕ} (hm : Seeded C) (hp : p.Prime)
    (mem : p ∈ [3,5,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · calc 36 * 3 ≤ 375 * 13 * 17 := by decide
        _ ≤ 375 * C.p * C.q := by gcongr
    · calc 36 * 5 ≤ 375 * 13 * 17 := by decide
        _ ≤ 375 * C.p * C.q := by gcongr
    · calc 36 * C.p ≤ 375 * C.p * 17 := by omega
        _ ≤ 375 * C.p * C.q := by gcongr
    · calc 36 * C.q ≤ 375 * 13 * C.q := by omega
        _ ≤ 375 * C.p * C.q := by gcongr
  have ub : 9≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨B,bb⟩ := hm.bank
  obtain ⟨nd,facts,sh⟩ := bb p mem
  obtain ⟨v,hv,c⟩ := sh (z%p) (List.mem_range.mpr (Nat.mod_lt _ hp.pos))
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  have := List.mem_range.mp hv
  refine ⟨v,by omega,?_,T,?_,?_,eT⟩
  · intro h
    have w := hm.safe _ h p mem
    have x : z/p-v+9 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    omega
  · intro d hd
    obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd dv => (facts d (List.mem_toFinset.mp (hT hd))).2.2 dv

private theorem reserve_at {C : Case} {p B a : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (size : 4*((a+10)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+10 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 10, z/p-(a+9)+i ∉ C.gaps := by
    by_cases h : z/p-(a+9) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+9-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+9-i≤a+9 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+10*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+9-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+9-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+9-i)=z/p-(a+9)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : 13365 ≤ B ∧ 48*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases h : 155 < p
  · exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz;omega)
  · exact reserve_at (a:=11) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz;omega)

private theorem lift {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) : Scaled C (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc 4]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  have lb := Nat.le_of_dvd np dv
  obtain ⟨v,vb,out,T,hT,rsv,eT⟩ := reserve z (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) out
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem lift_powers {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) (e : ℕ) : Scaled C (A*p^e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ,←mul_assoc]
    exact lift (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

def case13_17 : Case := ⟨13,17,[2, 7, 10, 11, 12, 27]⟩
def case13_19 : Case := ⟨13,19,[2, 7, 10, 11, 12]⟩
def case13_23 : Case := ⟨13,23,[2, 7, 10, 11, 12, 35, 50]⟩
def case13_29 : Case := ⟨13,29,[2, 7, 10, 11, 12, 27]⟩
def case13_31 : Case := ⟨13,31,[2, 7, 10, 11, 12, 27]⟩
def case13_37 : Case := ⟨13,37,[2, 7, 10, 11, 12, 27, 35]⟩
def case13_41 : Case := ⟨13,41,[2, 7, 10, 11, 12, 27, 35, 51]⟩
def case13_43 : Case := ⟨13,43,[2, 7, 10, 11, 12, 27, 35, 50]⟩
def case13_47 : Case := ⟨13,47,[2, 7, 10, 11, 12, 27, 35]⟩
def case13_53 : Case := ⟨13,53,[2, 7, 10, 11, 12, 27, 35, 50, 51]⟩
def case13_59 : Case := ⟨13,59,[2, 7, 10, 11, 12, 27, 35, 50, 51]⟩
def case13_61 : Case := ⟨13,61,[2, 7, 10, 11, 12, 27, 35, 50, 51]⟩
def case13_67 : Case := ⟨13,67,[2, 7, 10, 11, 12, 27, 35, 50, 51]⟩
def casesList := [case13_17, case13_19, case13_23, case13_29, case13_31, case13_37, case13_41, case13_43, case13_47, case13_53, case13_59, case13_61, case13_67]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap 13365 48 i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 13365 ≤ m ∧ 48*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 13365 ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 48 t1))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    nlinarith only [slope',bad,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 48 * t ≤ 48 * ceiling m (s/(2*m-s)+1+1) 12 := Nat.mul_le_mul_left 48 cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap 13365 48 i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower.2
    have tlow := ql.trans bt
    have powL : 9≤t^e := (show 9≤t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t,e)::xs) from (show 1<t^e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 220000000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (9^j) powL)
        have h2 : m*(9*9^j) = m*9^(j+1) := by rw [pow_succ']
        have h3 : m*(t^e*9^j) = m*t^e*9^j := by ring
        simp only [Nat.add_sub_cancel]
        omega
    have safe : m*t^e<220000000000 → bootstrap 13365 48 (i-1) (t+2) (m*t^e) (s*powerSum t e)=true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim

def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 12, 1 ≤ r ∧
    a*b*pMin c r ≤ 2666666666666666666 ∧
    6*((a-1)*(b-1)*pDen c r) < 5*(a*b*pNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 1 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : number ((p,i)::(q,j)::xs) ≤ 2666666666666666666)
    (hi : 6*number ((p,i)::(q,j)::xs) < 5*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*number xs) ≤ _ at cap
    rw [← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (pMin_le fit)) cap
  let ys := (p,i)::(q,j)::xs
  have low : (6:ℚ)/5 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 5]; exact hi : 6*number ys < divisorSum ys*5)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans (limitingIndex_antitone ap pl))
    (mul_le_mul ((index_le_limitingIndex (e:=j) qp.one_lt).trans (limitingIndex_antitone aq ql))
      (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg aq))
    (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs)) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [← mul_assoc, pCeil_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(b-1)*↑(pDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0<a-1) (by omega : 0<b-1)) (pDen_pos ac xs.length)
  have ub : (6:ℚ)/5 < (↑a*↑b*↑(pNum c xs.length))/(↑(a-1)*↑(b-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (5:ℚ)] at ub
  exact_mod_cast ub

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def candidates_pl : PLift (∀ q ∈ List.range 68, 17 ≤ q → q.Prime →
    possiblePair 13 q (q+2) → ∃ C ∈ casesList, 13 = C.p ∧ q = C.q) := ⟨by decide +kernel⟩

theorem candidates : ∀ q ∈ List.range 68, 17 ≤ q → q.Prime →
    possiblePair 13 q (q+2) → ∃ C ∈ casesList, 13 = C.p ∧ q = C.q := candidates_pl.down

theorem chooseCase {p q : ℕ} (hp_eq : p = 13) (pq : p+2 ≤ q) (qp : q.Prime)
    (poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c) :
    ∃ C ∈ casesList, p = C.p ∧ q = C.q := by
  subst hp_eq
  have ql : 17 ≤ q := by
    have : q ≠ 15 := fun h => by subst h; exact absurd qp (by decide)
    have : q ≠ 16 := fun h => by subst h; exact absurd qp (by decide)
    omega
  have qu : q < 68 := by
    by_contra! bad
    exact (by decide +kernel : ¬possiblePair 13 68 70)
      (poss 13 68 70 (by decide) (by decide) (by decide) le_rfl bad (by omega))
  exact candidates q (List.mem_range.mpr qu) ql qp
    (poss 13 q _ (by decide) (by omega) (by omega) le_rfl le_rfl le_rfl)

theorem powerSum_five (a : ℕ) : 4*powerSum 5 a+1=5^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih => rw [powerSum_succ_mul,pow_succ]; omega

theorem cofactor_facts {n v5 : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (he3 : n.factorization 3 = 1) (he5 : 3 ≤ v5) {xs : Coordinates}
    (coords : primeCoordinates n = (3, n.factorization 3) :: (5, v5) :: xs) :
    n = 3 * 5^v5 * number xs ∧
    0 < number xs ∧ number xs ≤ 2666666666666666666 ∧ 6 * number xs < 5 * divisorSum xs ∧
    (∑ d ∈ n.divisors, d) = 4 * powerSum 5 v5 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords, he3] at valid
  have valid5 : PrimeCoordinates ((5, v5) :: xs) :=
    ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp valid.2).2⟩
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid5.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp valid5.2).2⟩
  have validPrev5 : PrimeCoordinates ((3, 1) :: (5, v5 - 1) :: xs) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.prime_three
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.prime_five
        · exact validTail.1 x hx
    · exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · exact (List.pairwise_cons.mp valid.2).1 y (List.mem_cons_of_mem _ hy),
        List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp valid5.2).1 y hy, validTail.2⟩⟩
  have validNo5 : PrimeCoordinates ((3, 1) :: xs) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.prime_three
      · exact validTail.1 x hx
    · exact List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp valid.2).1 y (List.mem_cons_of_mem _ hy), validTail.2⟩
  have mp : 0 < number xs := number_pos validTail.1
  have nEq : n = 3 * 5^v5 * number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, he3, number_cons, number_cons, pow_one] at h
    linarith [show 3 * (5^v5 * number xs) = 3 * 5^v5 * number xs by ring]
  have sigmaEq : (∑ d ∈ n.divisors, d) = 4 * powerSum 5 v5 * divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 1 * (powerSum 5 v5 * divisorSum xs) = ∑ d ∈ (3^1 * (5^v5 * number xs)).divisors, d at h
    have hn' : 3^1 * (5^v5 * number xs) = n := by rw [nEq]; ring
    rw [hn', show powerSum 3 1 = 4 by decide] at h
    linarith [show 4 * (powerSum 5 v5 * divisorSum xs) = 4 * powerSum 5 v5 * divisorSum xs by ring]
  have abundant : 2 * (3 * 5^v5 * number xs) < 4 * powerSum 5 v5 * divisorSum xs := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    rwa [sigmaEq, nEq] at h
  have g5 := powerSum_five v5
  rw [pow_succ] at g5
  have low : 6 * number xs < 5 * divisorSum xs := by
    by_contra! bad
    have h1 : 4 * powerSum 5 v5 < 5 * 5^v5 := by omega
    have h2 : 4 * powerSum 5 v5 * divisorSum xs ≤ 5 * 5^v5 * divisorSum xs :=
      Nat.mul_le_mul_right _ h1.le
    have h3 : 5 * 5^v5 * divisorSum xs ≤ 6 * 5^v5 * number xs := by
      have := Nat.mul_le_mul_left (5^v5) bad; linarith
    linarith [show 2 * (3 * 5^v5 * number xs) = 6 * 5^v5 * number xs by ring]
  have powCap : 125 ≤ 5^v5 := Nat.pow_le_pow_right (by decide : 0 < 5) he5
  have mBound : 375 * number xs ≤ n := by
    rw [nEq]
    have := Nat.mul_le_mul_right (number xs) (Nat.mul_le_mul_left 3 powCap)
    linarith [show 3 * 125 * number xs = 375 * number xs by ring]
  -- Prove 4 * z ≤ n via d5 = n / 5 (5^v5 vs 5^(v5-1)) and c' = 3 * number xs!
  have powRel : 5^v5 = 5 * 5^(v5 - 1) := by rw [← pow_succ']; congr 1; omega
  let d5 := number ((3, 1) :: (5, v5 - 1) :: xs)
  have nPrev5 : n = 5 * d5 := by
    rw [nEq, powRel]
    dsimp [d5, number_cons]; ring
  have prop5 : d5 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, nPrev5]
    exact ⟨dvd_mul_left d5 5, by have : 0 < d5 := number_pos validPrev5.1; omega⟩
  have def5 := (deficient_iff_divisorSum_lt validPrev5).mp (hprim d5 prop5)
  change powerSum 3 1 * (powerSum 5 (v5 - 1) * divisorSum xs) < 2 * (3^1 * (5^(v5 - 1) * number xs)) at def5
  rw [show powerSum 3 1 = 4 by decide, pow_one] at def5
  let c' := number ((3, 1) :: xs)
  have hc'_eq : c' = 3 * number xs := by dsimp [c', number_cons]
  have hnc' : n = 5^v5 * c' := by rw [nEq, hc'_eq]; ring
  have propc' : c' ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hnc']
    exact ⟨dvd_mul_left c' (5^v5), by have : 0 < c' := number_pos validNo5.1; nlinarith⟩
  have defc' := (deficient_iff_divisorSum_lt validNo5).mp (hprim c' propc')
  change powerSum 3 1 * divisorSum xs < 2 * (3^1 * number xs) at defc'
  rw [show powerSum 3 1 = 4 by decide, pow_one] at defc'
  have e5_step : powerSum 5 v5 = 5 * powerSum 5 (v5 - 1) + 1 := by
    rw [← powerSum_succ_mul, show v5 - 1 + 1 = v5 by omega]
  have ex : 4 * powerSum 5 v5 * divisorSum xs < 2 * n + 4 * divisorSum xs := by
    rw [e5_step, nEq, powRel]
    nlinarith
  refine ⟨nEq, mp, by norm_num at hn; omega, low, sigmaEq, ?_⟩
  rw [sigmaEq]
  have h4s : 4 * divisorSum xs < 6 * number xs := by omega
  omega

theorem first_lift {C : Case} {v5 i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (hv5 : 3 ≤ v5) (ip : 0 < i) (jp : 0 < j) : Scaled C (3 * 5^v5 * C.p^i * C.q^j) := by
  have bp : 0 < C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have s5 := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 5)
    (small_reserve hm (by decide) (by simp)) (v5 - 3)
  have sp := lift_powers (dvd_mul_right C.base (5^(v5 - 3))) (Nat.mul_pos bp (by positivity)) s5 pp
    (small_reserve hm pp (by simp)) (i - 1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (5^(v5 - 3))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by simp)) (j - 1)
  have e5 : 5^v5 = 125 * 5^(v5 - 3) := by
    rw [show (125 : ℕ) = 5^3 by decide, ← pow_add, show 3 + (v5 - 3) = v5 by omega]
  have ep : C.p^i = C.p * C.p^(i - 1) := by rw [← pow_succ', show i - 1 + 1 = i by omega]
  have eq : C.q^j = C.q * C.q^(j - 1) := by rw [← pow_succ', show j - 1 + 1 = j by omega]
  rw [e5, ep, eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {v5 i j : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (hv5_lo : 3 ≤ v5) (hv5_hi : v5 ≤ 15) (ip : 0 < i) (jp : 0 < j)
    (lt : 3 * 5^v5 * C.p^i * C.q^j * C.q < 10^21) :
    let m := 3 * 5^v5 * C.p^i * C.q^j
    let s := 4 * powerSum 5 v5 * powerSum C.p i * powerSum C.q j
    bootstrap 13365 48 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 1 (C.q+2) m s = true := by
  obtain ⟨pl, ql⟩ := hm.lower
  have cap : (10^21-1)/C.q+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) C.q; omega
  have small : 3 * 5^v5 * C.p^i * C.q^j < (10^21-1)/C.q+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < C.q)).mpr (by omega))
  have pp' : 0 < C.p^i := by positivity
  have pq' : 0 < C.q^j := by positivity
  have ok1' : powLoop 5 ((10^21-1)/C.q+1) (fun m s => powers C.p ((10^21-1)/C.q+1) m s fun m s =>
      powers C.q ((10^21-1)/C.q+1) m s fun m s => bootstrap 13365 48 8 (C.q+2) m s) 13 (3 * 5^2) (4 * powerSum 5 2) 4 = true := by
    have h0 := ok.1; unfold scanBoot at h0
    simpa only [show (3 * 5^2 : ℕ) = 75 by decide, show 4 * powerSum 5 2 = 124 by decide] using h0
  have b1 := powers3_sound (by decide : 5 ≤ 5) hv5_lo (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pp' pq')).trans_lt (by rw [← Nat.mul_assoc]; exact small)) ok1' rfl hv5_hi
  have b2 := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pq').trans_lt small) b1
  have b3 := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap small b2
  refine ⟨b3, ?_⟩
  intro z hz mod4 dvd
  have ok2' : powLoop 5 ((10^21-1)/C.q+1) (fun m s => powers C.p ((10^21-1)/C.q+1) m s fun m s =>
      powers C.q ((10^21-1)/C.q+1) m s fun m s =>
        ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 1 (C.q+2) m s)
      13 (3 * 5^2) (4 * powerSum 5 2) 4 = true := by
    have h0 := ok.2 z hz; unfold scanGap at h0
    simpa only [show (3 * 5^2 : ℕ) = 75 by decide, show 4 * powerSum 5 2 = 124 by decide] using h0
  have g1 := powers3_sound (by decide : 5 ≤ 5) hv5_lo (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pp' pq')).trans_lt (by rw [← Nat.mul_assoc]; exact small)) ok2' rfl hv5_hi
  have g2 := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pq').trans_lt small) g1
  have x := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap small g2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h, u⟩ | v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {v5 i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p + 2 ≤ C.q) (hv5_lo : 3 ≤ v5) (hv5_hi : v5 ≤ 15) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q + 2) ((t, e) :: xs)) (rep : LastSingle ((t, e) :: xs))
    (lu : xs.length + 1 ≤ 12) (zp : 0 < z) (odd : Odd (3 * 5^v5 * C.p^i * C.q^j * number ((t, e) :: xs))) :
    let m := 3 * 5^v5 * C.p^i * C.q^j
    let s := 4 * powerSum 5 v5 * powerSum C.p i * powerSum C.q j
    let n := m * number ((t, e) :: xs)
    n < 10^21 → (∀ d ∈ n.properDivisors, d.Deficient) → s * divisorSum ((t, e) :: xs) = 2 * n + z →
    4 * z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl, ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m]; positivity
  have inv : Prefix (C.q + 2) m s := by
    have h : Prefix 3 1 1 := ⟨by decide, fun t _ td => by have := Nat.eq_one_of_dvd_one td; omega⟩
    have h3 := h.extend (j := 1) le_rfl Nat.prime_three
    have h5 := h3.extend (j := v5) (by decide : 3 + 2 ≤ 5) Nat.prime_five
    have hp := h5.extend (j := i) (by omega : 5 + 2 ≤ C.p) pp
    have hq := hp.extend (j := j) pq qp
    simpa only [one_mul, pow_one, show powerSum 3 1 = 4 by decide] using hq
  have cap : m * C.q < 10^21 := by
    have lb := fit.1
    have pc : C.q ≤ number ((t, e) :: xs) :=
      (by omega : C.q ≤ t).trans ((Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot, checks⟩ := scan_extract hm scanOK hv5_lo hv5_hi ip jp cap
  have init := first_lift hm pp qp hv5_lo ip jp
  have enough : 220000000000 ≤ m * 9^8 := by
    have h : 82875 ≤ m := by
      dsimp only [m]
      have h5 : 125 ≤ 5^v5 := Nat.pow_le_pow_right (by decide : 0 < 5) hv5_lo
      have hp' := pl.trans (Nat.le_self_pow ip.ne' _)
      have hq' := ql.trans (Nat.le_self_pow jp.ne' _)
      calc 82875 = 3 * 125 * 13 * 17 := by decide
        _ ≤ 3 * 5^v5 * C.p^i * C.q^j := by gcongr
    omega
  have ab : 2 * n < s * divisorSum ((t, e) :: xs) := by omega
  obtain ⟨u, uh, cov⟩ := scale_tail hm init mp inv le_rfl fit (by simp only [List.length_cons]; omega) enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4 * u := uh; omega)
  intro gap
  have sz : z < s := by
    have p0 : 125 ≤ powerSum 5 v5 := (Nat.pow_le_pow_right (by decide : 0 < 5) hv5_lo).trans (pow_le_sum _ _)
    have p1 : 500 * 13 ≤ 4 * powerSum 5 v5 * powerSum C.p i := by
      have hp' := (pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _)
      have : 500 ≤ 4 * powerSum 5 v5 := by omega
      exact Nat.mul_le_mul this hp'
    have p2 := Nat.le_mul_of_pos_right (4 * powerSum 5 v5 * powerSum C.p i) (sPos qp.pos j)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2 * m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2 * m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [← mul_assoc 2 m (number ((t, e) :: xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z % 4 = 2 := by
    intro h
    obtain ⟨v', hv'⟩ := dvd_mul_of_dvd_left h (divisorSum ((t, e) :: xs))
    obtain ⟨u', hu'⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) (by omega) (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {n v5 p q t i j e : ℕ} {xs : Coordinates} (he3 : n.factorization 3 = 1)
    (hv5_lo : 3 ≤ v5) (hv5_hi : v5 ≤ 15)
    (hn : n < 10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (coords : primeCoordinates n = (3, n.factorization 3) :: (5, v5) :: (p, i) :: (q, j) :: (t, e) :: xs)
    (fit : TailFits 7 ((p, i) :: (q, j) :: (t, e) :: xs)) (hp_eq : p = 13) (rep : LastSingle ((t, e) :: xs)) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n := by
  obtain ⟨ne, positive, cap, high, sv, half⟩ := cofactor_facts hn odd ha prim he3 hv5_lo coords
  have lu : xs.length + 1 < 12 := by
    by_contra! bad
    have fit13 : TailFits 13 ((p, i) :: (q, j) :: (t, e) :: xs) := ⟨by omega, fit.2⟩
    have ub := pMin_le fit13
    have ld : 13 ≤ ((p, i) :: (q, j) :: (t, e) :: xs).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1 ≤ 13) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ pMin 13 13 ≤ 2666666666666666666) h
  obtain ⟨pl, _, pp, _, ip, pq, _, qp, _, jp, tl⟩ := fit
  have poss : ∀ a b c : ℕ, 1 < a → 1 < b → 1 < c → a ≤ p → b ≤ q → c ≤ q + 2 → possiblePair a b c := by
    intro a b c ha' hb' hc' ap bq cq
    exact window (xs := (t, e) :: xs) pp qp ip jp (by simp) lu positive cap high ha' hb' hc' ap bq
      ⟨cq.trans tl.1, tl.2⟩
  obtain ⟨C, mem, rfl, rfl⟩ := chooseCase hp_eq pq qp poss
  obtain ⟨hm, hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors, d) - 2 * n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0 < z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors, d) = 2 * n + z := (Nat.add_sub_of_le ab.le).symm
  have nform : n = 3 * 5^v5 * C.p^i * C.q^j * number ((t, e) :: xs) := by
    simpa only [number_cons, mul_assoc] using ne
  have r := apply_case hm hc pp qp pq hv5_lo hv5_hi ip jp tl rep (by omega) zp (by rwa [← nform])
  dsimp only at r
  rw [← nform] at r
  exact r hn prim (by rw [← eq, sv]; simp only [divisorSum, List.map_cons, List.prod_cons, mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (h3 : b.factorization 3 ≤ 1) (h5b : 5 ∣ b)
    (hv5_lo : 3 ≤ b.factorization 5) (hv5_hi : b.factorization 5 < 16) (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (h13b : 13 ∣ b)
    (hb : 1 < b) (hq : q.Prime) (largest : ∀ p ∈ b.primeFactors, p < q)
    (bound : b * q < 10^21) (odd : Odd (b * q))
    (abundant : (b * q).Abundant) (primitive : ∀ d ∈ (b * q).properDivisors, d.Deficient)
    (three_n : 3 ∣ b * q) (many : 4 < (b * q).primeFactors.card) :
    let n := b * q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n := by
  let n := b * q
  change 4 < n.primeFactors.card at many
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h3b : 3 ∣ b := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.three_dvd_b b q h5b hb hq largest three_n
  have hv3_eq : b.factorization 3 = 1 := by
    have := (Nat.prime_three.dvd_iff_one_le_factorization bp).mp h3b; omega
  have q3 : 3 < q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3b, bp⟩)
  have q5 : 5 < q := largest 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5b, bp⟩)
  obtain ⟨xs, coords, hfive⟩ := primeCoordinates_three odd three_n
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q ∣ b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq, h, bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no, hq.factorization]
    simp
  have qmem : (q, n.factorization q) ∈ xs := by
    have h : (q, n.factorization q) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr factorQ.ge, np.ne'⟩, rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h | h
    · have := congrArg Prod.fst h; change q = 3 at this; linarith
    · exact h
  have xmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h | h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime, h, bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise n; rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have single_all := lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4 ≤ xs.length := by
    have h := primeCoordinates_length n; rw [coords, List.length_cons] at h; omega
  have hn3 : n.factorization 3 = 1 := by
    dsimp [n]; rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    simpa [q3.ne, q3.ne'] using hv3_eq
  have hn5 : n.factorization 5 = b.factorization 5 := by
    dsimp [n]; rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    simp [q5.ne]
  obtain _ | ⟨⟨p5, v5⟩, xs1⟩ := xs
  · simp at len
  have hp5_eq : p5 = 5 ∧ v5 = b.factorization 5 := by
    have h5mem : (5, b.factorization 5) ∈ (p5, v5) :: xs1 := by
      have h : (5, n.factorization 5) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_five, dvd_mul_of_dvd_left h5b _, np.ne'⟩, rfl⟩
      rw [coords, hn5] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · exact h
    rcases List.mem_cons.mp h5mem with h | h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact ⟨h1.symm, h2.symm⟩
    · have hlt : p5 < 5 := (List.pairwise_cons.mp sorted).1 _ h
      have := tail.1; omega
  rcases hp5_eq with ⟨rfl, rfl⟩
  have hv5_lo_n : 3 ≤ b.factorization 5 := hv5_lo
  have hv5_hi_n : b.factorization 5 ≤ 15 := by omega
  have sorted1 : xs1.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp sorted).2
  have tail1 : TailFits 7 xs1 := tail.2.2.2.2.2
  obtain _ | ⟨⟨p, i⟩, xs2⟩ := xs1
  · simp at len
  obtain _ | ⟨⟨v, l⟩, xs3⟩ := xs2
  · simp at len
  obtain _ | ⟨⟨t, e⟩, ys⟩ := xs3
  · simp at len
  have single : LastSingle ((t, e) :: ys) := single_all
  have hp_eq : p = 13 := by
    have h13n : 13 ∣ n := dvd_mul_of_dvd_left h13b _
    have hq13 : 13 < q := largest 13 (Nat.mem_primeFactors.mpr ⟨by decide, h13b, bp⟩)
    have h7n : ¬ 7 ∣ n := by
      intro h; rcases (show Nat.Prime 7 by decide).dvd_mul.mp h with h1 | h2
      · exact hn7b h1
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h2; omega
    have h11n : ¬ 11 ∣ n := by
      intro h; rcases (show Nat.Prime 11 by decide).dvd_mul.mp h with h1 | h2
      · exact hn11b h1
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h2; omega
    have h13mem : (13, n.factorization 13) ∈ (p, i) :: (v, l) :: (t, e) :: ys := by
      have h : (13, n.factorization 13) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h13n, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · exact h
    rcases List.mem_cons.mp h13mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hp7 : 7 ≤ p := tail1.1
      have hpmem : (p, i) ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpmem).1
      have hlt : p < 13 := (List.pairwise_cons.mp sorted1).1 _ h
      have hppr : p.Prime := tail1.2.2.1
      have hodd : Odd p := tail1.2.2.2.1
      obtain ⟨k, hk⟩ := hodd
      have : p ≠ 7 := fun h => h7n (h ▸ hpdvd)
      have : p ≠ 9 := fun h => by subst h; exact absurd hppr (by decide)
      have : p ≠ 11 := fun h => h11n (h ▸ hpdvd)
      clear h13b; omega
  exact select_case certificate hn3 hv5_lo_n hv5_hi_n bound odd abundant primitive coords tail1 hp_eq single

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_17_pl : PLift (Seeded case13_17) := ⟨
  start (g:=27) (k:=90) (n:=23770) (last:=39)
    (L:=[1, 3, 5, 13, 15, 17, 25, 39]) (D:=[51, 65, 75, 85, 125, 195, 221, 255, 325, 375, 425, 663, 975, 1105, 1275, 1625, 2125, 3315, 4875, 5525]) (by decide +kernel)⟩
theorem seed13_17 : Seeded case13_17 := seed13_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_8_pl : PLift (testOdd (bootStepPred 13365 48 7 82875 157248) 2 19 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_8 : testOdd (bootStepPred 13365 48 7 82875 157248) 2 19 = true := boot13_17_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_13_pl : PLift (testOdd (bootStepPred 13365 48 6 1906125 3773952) 86 25 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_13 : testOdd (bootStepPred 13365 48 6 1906125 3773952) 86 25 = true := boot13_17_bo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_14_pl : PLift (testOdd (bootStepPred 13365 48 6 1906125 3773952) 152 197 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_14 : testOdd (bootStepPred 13365 48 6 1906125 3773952) 152 197 = true := boot13_17_bo_14_pl.down

theorem boot13_17_bc_15 : testOdd (bootStepPred 13365 48 6 1906125 3773952) 238 25 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bo_13 boot13_17_bo_14

theorem boot13_17_bt_12 : bootstrap 13365 48 7 (23+2) 1906125 3773952 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_17_bc_15

theorem boot13_17_bh1_11 : (Nat.ble 220000000000 1906125 || bootstrap 13365 48 7 (23+2) 1906125 3773952) = true := or_right_true boot13_17_bt_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bh2_16_pl : PLift (powLoop 23 220000000000 (bootstrap 13365 48 7 (23+2)) 29 1906125 3773952 157248 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bh2_16 : powLoop 23 220000000000 (bootstrap 13365 48 7 (23+2)) 29 1906125 3773952 157248 = true := boot13_17_bh2_16_pl.down

theorem boot13_17_bp23_10 : powLoop 23 220000000000 (bootstrap 13365 48 7 (23+2)) 30 82875 157248 157248 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_17_bh1_11 boot13_17_bh2_16

theorem boot13_17_bo_9 : testOdd (bootStepPred 13365 48 7 82875 157248) 1 23 = true := testOdd_one (or_right_true boot13_17_bp23_10)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_17_pl : PLift (testOdd (bootStepPred 13365 48 7 82875 157248) 2 25 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_17 : testOdd (bootStepPred 13365 48 7 82875 157248) 2 25 = true := boot13_17_bo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_22_pl : PLift (testOdd (bootStepPred 13365 48 6 2403375 4717440) 63 31 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_22 : testOdd (bootStepPred 13365 48 6 2403375 4717440) 63 31 = true := boot13_17_bo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_23_pl : PLift (testOdd (bootStepPred 13365 48 6 2403375 4717440) 84 157 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_23 : testOdd (bootStepPred 13365 48 6 2403375 4717440) 84 157 = true := boot13_17_bo_23_pl.down

theorem boot13_17_bc_24 : testOdd (bootStepPred 13365 48 6 2403375 4717440) 147 31 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bo_22 boot13_17_bo_23

theorem boot13_17_bt_21 : bootstrap 13365 48 7 (29+2) 2403375 4717440 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_17_bc_24

theorem boot13_17_bh1_20 : (Nat.ble 220000000000 2403375 || bootstrap 13365 48 7 (29+2) 2403375 4717440) = true := or_right_true boot13_17_bt_21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bh2_25_pl : PLift (powLoop 29 220000000000 (bootstrap 13365 48 7 (29+2)) 29 2403375 4717440 157248 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bh2_25 : powLoop 29 220000000000 (bootstrap 13365 48 7 (29+2)) 29 2403375 4717440 157248 = true := boot13_17_bh2_25_pl.down

theorem boot13_17_bp29_19 : powLoop 29 220000000000 (bootstrap 13365 48 7 (29+2)) 30 82875 157248 157248 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_17_bh1_20 boot13_17_bh2_25

theorem boot13_17_bo_18 : testOdd (bootStepPred 13365 48 7 82875 157248) 1 29 = true := testOdd_one (or_right_true boot13_17_bp29_19)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_30_pl : PLift (testOdd (bootStepPred 13365 48 6 2569125 5031936) 80 33 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_30 : testOdd (bootStepPred 13365 48 6 2569125 5031936) 80 33 = true := boot13_17_bo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_31_pl : PLift (testOdd (bootStepPred 13365 48 6 2569125 5031936) 51 193 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_31 : testOdd (bootStepPred 13365 48 6 2569125 5031936) 51 193 = true := boot13_17_bo_31_pl.down

theorem boot13_17_bc_32 : testOdd (bootStepPred 13365 48 6 2569125 5031936) 131 33 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bo_30 boot13_17_bo_31

theorem boot13_17_bt_29 : bootstrap 13365 48 7 (31+2) 2569125 5031936 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_17_bc_32

theorem boot13_17_bh1_28 : (Nat.ble 220000000000 2569125 || bootstrap 13365 48 7 (31+2) 2569125 5031936) = true := or_right_true boot13_17_bt_29

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bh2_33_pl : PLift (powLoop 31 220000000000 (bootstrap 13365 48 7 (31+2)) 29 2569125 5031936 157248 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bh2_33 : powLoop 31 220000000000 (bootstrap 13365 48 7 (31+2)) 29 2569125 5031936 157248 = true := boot13_17_bh2_33_pl.down

theorem boot13_17_bp31_27 : powLoop 31 220000000000 (bootstrap 13365 48 7 (31+2)) 30 82875 157248 157248 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_17_bh1_28 boot13_17_bh2_33

theorem boot13_17_bo_26 : testOdd (bootStepPred 13365 48 7 82875 157248) 1 31 = true := testOdd_one (or_right_true boot13_17_bp31_27)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_34_pl : PLift (testOdd (bootStepPred 13365 48 7 82875 157248) 4 33 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_34 : testOdd (bootStepPred 13365 48 7 82875 157248) 4 33 = true := boot13_17_bo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_35_pl : PLift (testOdd (bootStepPred 13365 48 7 82875 157248) 1 41 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_35 : testOdd (bootStepPred 13365 48 7 82875 157248) 1 41 = true := boot13_17_bo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_36_pl : PLift (testOdd (bootStepPred 13365 48 7 82875 157248) 3 43 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_36 : testOdd (bootStepPred 13365 48 7 82875 157248) 3 43 = true := boot13_17_bo_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_37_pl : PLift (testOdd (bootStepPred 13365 48 7 82875 157248) 6 49 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_37 : testOdd (bootStepPred 13365 48 7 82875 157248) 6 49 = true := boot13_17_bo_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_38_pl : PLift (testOdd (bootStepPred 13365 48 7 82875 157248) 20 61 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_38 : testOdd (bootStepPred 13365 48 7 82875 157248) 20 61 = true := boot13_17_bo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_39_pl : PLift (testOdd (bootStepPred 13365 48 7 82875 157248) 20 101 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_39 : testOdd (bootStepPred 13365 48 7 82875 157248) 20 101 = true := boot13_17_bo_39_pl.down

theorem boot13_17_bc_40 : testOdd (bootStepPred 13365 48 7 82875 157248) 3 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bo_8 boot13_17_bo_9

theorem boot13_17_bc_41 : testOdd (bootStepPred 13365 48 7 82875 157248) 5 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_40 boot13_17_bo_17

theorem boot13_17_bc_42 : testOdd (bootStepPred 13365 48 7 82875 157248) 6 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_41 boot13_17_bo_18

theorem boot13_17_bc_43 : testOdd (bootStepPred 13365 48 7 82875 157248) 7 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_42 boot13_17_bo_26

theorem boot13_17_bc_44 : testOdd (bootStepPred 13365 48 7 82875 157248) 11 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_43 boot13_17_bo_34

theorem boot13_17_bc_45 : testOdd (bootStepPred 13365 48 7 82875 157248) 12 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_44 boot13_17_bo_35

theorem boot13_17_bc_46 : testOdd (bootStepPred 13365 48 7 82875 157248) 15 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_45 boot13_17_bo_36

theorem boot13_17_bc_47 : testOdd (bootStepPred 13365 48 7 82875 157248) 21 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_46 boot13_17_bo_37

theorem boot13_17_bc_48 : testOdd (bootStepPred 13365 48 7 82875 157248) 41 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_47 boot13_17_bo_38

theorem boot13_17_bc_49 : testOdd (bootStepPred 13365 48 7 82875 157248) 61 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_48 boot13_17_bo_39

theorem boot13_17_b8_7 : bootstrap 13365 48 8 (case13_17.q+2) 82875 157248 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_17_bc_49

theorem boot13_17_BL2h1_6 : (Nat.ble ((10^21-1)/case13_17.q+1) 82875 || (bootBody2 case13_17) 82875 157248) = true := or_right_true boot13_17_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_BL2h2_50_pl : PLift (powLoop case13_17.q ((10^21-1)/case13_17.q+1) (bootBody2 case13_17) 29 82875 157248 8736 = true) := ⟨by decide +kernel⟩
theorem boot13_17_BL2h2_50 : powLoop case13_17.q ((10^21-1)/case13_17.q+1) (bootBody2 case13_17) 29 82875 157248 8736 = true := boot13_17_BL2h2_50_pl.down

theorem boot13_17_BL2_5 : powLoop case13_17.q ((10^21-1)/case13_17.q+1) (bootBody2 case13_17) 30 4875 8736 8736 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_17_BL2h1_6 boot13_17_BL2h2_50

theorem boot13_17_BL1h1_4 : (Nat.ble ((10^21-1)/case13_17.q+1) 4875 || (bootQ2 case13_17) 4875 8736) = true := or_right_true boot13_17_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_BL1h1_52_pl : PLift ((Nat.ble ((10^21-1)/case13_17.q+1) 63375 || (bootQ2 case13_17) 63375 114192) = true) := ⟨by decide +kernel⟩
theorem boot13_17_BL1h1_52 : (Nat.ble ((10^21-1)/case13_17.q+1) 63375 || (bootQ2 case13_17) 63375 114192) = true := boot13_17_BL1h1_52_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_BL1h2_53_pl : PLift (powLoop case13_17.p ((10^21-1)/case13_17.q+1) (bootQ2 case13_17) 28 63375 114192 624 = true) := ⟨by decide +kernel⟩
theorem boot13_17_BL1h2_53 : powLoop case13_17.p ((10^21-1)/case13_17.q+1) (bootQ2 case13_17) 28 63375 114192 624 = true := boot13_17_BL1h2_53_pl.down

theorem boot13_17_BL1h2_51 : powLoop case13_17.p ((10^21-1)/case13_17.q+1) (bootQ2 case13_17) 29 4875 8736 624 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_17_BL1h1_52 boot13_17_BL1h2_53

theorem boot13_17_BL1_3 : powLoop case13_17.p ((10^21-1)/case13_17.q+1) (bootQ2 case13_17) 30 375 624 624 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_17_BL1h1_4 boot13_17_BL1h2_51

theorem boot13_17_BL0h1_2 : (Nat.ble ((10^21-1)/case13_17.q+1) 375 || (bootP2 case13_17) 375 624) = true := or_right_true boot13_17_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_65_pl : PLift (testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 21 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_65 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 21 = true := boot13_17_bo_65_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_66_pl : PLift (testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 2421 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_66 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 2421 = true := boot13_17_bo_66_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_67_pl : PLift (testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 4821 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_67 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 4821 = true := boot13_17_bo_67_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_68_pl : PLift (testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 7221 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_68 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 7221 = true := boot13_17_bo_68_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_69_pl : PLift (testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 9621 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_69 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 9621 = true := boot13_17_bo_69_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_70_pl : PLift (testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 12021 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_70 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 12021 = true := boot13_17_bo_70_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_71_pl : PLift (testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 14421 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_71 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 14421 = true := boot13_17_bo_71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_72_pl : PLift (testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 16821 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_72 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 16821 = true := boot13_17_bo_72_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_73_pl : PLift (testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 19221 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_73 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 19221 = true := boot13_17_bo_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_74_pl : PLift (testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 21621 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_74 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 21621 = true := boot13_17_bo_74_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_75_pl : PLift (testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 24021 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_75 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 1200 24021 = true := boot13_17_bo_75_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_76_pl : PLift (testOdd (bootStepPred 13365 48 6 7873125 15744960) 762 26421 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_76 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 762 26421 = true := boot13_17_bo_76_pl.down

theorem boot13_17_bc_77 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 2400 21 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bo_65 boot13_17_bo_66

theorem boot13_17_bc_78 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 3600 21 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_77 boot13_17_bo_67

theorem boot13_17_bc_79 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 4800 21 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_78 boot13_17_bo_68

theorem boot13_17_bc_80 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 6000 21 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_79 boot13_17_bo_69

theorem boot13_17_bc_81 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 7200 21 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_80 boot13_17_bo_70

theorem boot13_17_bc_82 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 8400 21 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_81 boot13_17_bo_71

theorem boot13_17_bc_83 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 9600 21 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_82 boot13_17_bo_72

theorem boot13_17_bc_84 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 10800 21 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_83 boot13_17_bo_73

theorem boot13_17_bc_85 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 12000 21 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_84 boot13_17_bo_74

theorem boot13_17_bc_86 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 13200 21 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_85 boot13_17_bo_75

theorem boot13_17_bc_87 : testOdd (bootStepPred 13365 48 6 7873125 15744960) 13962 21 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_86 boot13_17_bo_76

theorem boot13_17_bt_64 : bootstrap 13365 48 7 (19+2) 7873125 15744960 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_17_bc_87

theorem boot13_17_bh1_63 : (Nat.ble 220000000000 7873125 || bootstrap 13365 48 7 (19+2) 7873125 15744960) = true := or_right_true boot13_17_bt_64

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bh2_88_pl : PLift (powLoop 19 220000000000 (bootstrap 13365 48 7 (19+2)) 29 7873125 15744960 787248 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bh2_88 : powLoop 19 220000000000 (bootstrap 13365 48 7 (19+2)) 29 7873125 15744960 787248 = true := boot13_17_bh2_88_pl.down

theorem boot13_17_bp19_62 : powLoop 19 220000000000 (bootstrap 13365 48 7 (19+2)) 30 414375 787248 787248 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_17_bh1_63 boot13_17_bh2_88

theorem boot13_17_bo_61 : testOdd (bootStepPred 13365 48 7 414375 787248) 1 19 = true := testOdd_one (or_right_true boot13_17_bp19_62)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_89_pl : PLift (testOdd (bootStepPred 13365 48 7 414375 787248) 10 21 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_89 : testOdd (bootStepPred 13365 48 7 414375 787248) 10 21 = true := boot13_17_bo_89_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_90_pl : PLift (testOdd (bootStepPred 13365 48 7 414375 787248) 24 41 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_90 : testOdd (bootStepPred 13365 48 7 414375 787248) 24 41 = true := boot13_17_bo_90_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_bo_91_pl : PLift (testOdd (bootStepPred 13365 48 7 414375 787248) 26 89 = true) := ⟨by decide +kernel⟩
theorem boot13_17_bo_91 : testOdd (bootStepPred 13365 48 7 414375 787248) 26 89 = true := boot13_17_bo_91_pl.down

theorem boot13_17_bc_92 : testOdd (bootStepPred 13365 48 7 414375 787248) 11 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bo_61 boot13_17_bo_89

theorem boot13_17_bc_93 : testOdd (bootStepPred 13365 48 7 414375 787248) 35 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_92 boot13_17_bo_90

theorem boot13_17_bc_94 : testOdd (bootStepPred 13365 48 7 414375 787248) 61 19 = true := testOdd_split_eq (by decide) (by decide) boot13_17_bc_93 boot13_17_bo_91

theorem boot13_17_b8_60 : bootstrap 13365 48 8 (case13_17.q+2) 414375 787248 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_17_bc_94

theorem boot13_17_BL2h1_59 : (Nat.ble ((10^21-1)/case13_17.q+1) 414375 || (bootBody2 case13_17) 414375 787248) = true := or_right_true boot13_17_b8_60

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_BL2h2_95_pl : PLift (powLoop case13_17.q ((10^21-1)/case13_17.q+1) (bootBody2 case13_17) 29 414375 787248 43736 = true) := ⟨by decide +kernel⟩
theorem boot13_17_BL2h2_95 : powLoop case13_17.q ((10^21-1)/case13_17.q+1) (bootBody2 case13_17) 29 414375 787248 43736 = true := boot13_17_BL2h2_95_pl.down

theorem boot13_17_BL2_58 : powLoop case13_17.q ((10^21-1)/case13_17.q+1) (bootBody2 case13_17) 30 24375 43736 43736 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_17_BL2h1_59 boot13_17_BL2h2_95

theorem boot13_17_BL1h1_57 : (Nat.ble ((10^21-1)/case13_17.q+1) 24375 || (bootQ2 case13_17) 24375 43736) = true := or_right_true boot13_17_BL2_58

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_BL1h2_96_pl : PLift (powLoop case13_17.p ((10^21-1)/case13_17.q+1) (bootQ2 case13_17) 29 24375 43736 3124 = true) := ⟨by decide +kernel⟩
theorem boot13_17_BL1h2_96 : powLoop case13_17.p ((10^21-1)/case13_17.q+1) (bootQ2 case13_17) 29 24375 43736 3124 = true := boot13_17_BL1h2_96_pl.down

theorem boot13_17_BL1_56 : powLoop case13_17.p ((10^21-1)/case13_17.q+1) (bootQ2 case13_17) 30 1875 3124 3124 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_17_BL1h1_57 boot13_17_BL1h2_96

theorem boot13_17_BL0h1_55 : (Nat.ble ((10^21-1)/case13_17.q+1) 1875 || (bootP2 case13_17) 1875 3124) = true := or_right_true boot13_17_BL1_56

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_BL0h1_98_pl : PLift ((Nat.ble ((10^21-1)/case13_17.q+1) 9375 || (bootP2 case13_17) 9375 15624) = true) := ⟨by decide +kernel⟩
theorem boot13_17_BL0h1_98 : (Nat.ble ((10^21-1)/case13_17.q+1) 9375 || (bootP2 case13_17) 9375 15624) = true := boot13_17_BL0h1_98_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_17_BL0h2_99_pl : PLift (powLoop 5 ((10^21-1)/case13_17.q+1) (bootP2 case13_17) 10 9375 15624 4 = true) := ⟨by decide +kernel⟩
theorem boot13_17_BL0h2_99 : powLoop 5 ((10^21-1)/case13_17.q+1) (bootP2 case13_17) 10 9375 15624 4 = true := boot13_17_BL0h2_99_pl.down

theorem boot13_17_BL0h2_97 : powLoop 5 ((10^21-1)/case13_17.q+1) (bootP2 case13_17) 11 1875 3124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_17_BL0h1_98 boot13_17_BL0h2_99

theorem boot13_17_BL0h2_54 : powLoop 5 ((10^21-1)/case13_17.q+1) (bootP2 case13_17) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_17_BL0h1_55 boot13_17_BL0h2_97

theorem boot13_17_btop_1 : powLoop 5 ((10^21-1)/case13_17.q+1) (bootP2 case13_17) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_17_BL0h1_2 boot13_17_BL0h2_54

theorem boot13_17 : scanBoot case13_17 = true := boot13_17_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_2_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case13_17.q+1) 375 || (gapP2 case13_17 2) 375 624) = true) := ⟨by decide +kernel⟩
theorem gap13_17_2_GL0h1_2 : (Nat.ble ((10^21-1)/case13_17.q+1) 375 || (gapP2 case13_17 2) 375 624) = true := gap13_17_2_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_2_GL2h1_8_pl : PLift ((Nat.ble ((10^21-1)/case13_17.q+1) 414375 || (gapBody2 case13_17 2) 414375 787248) = true) := ⟨by decide +kernel⟩
theorem gap13_17_2_GL2h1_8 : (Nat.ble ((10^21-1)/case13_17.q+1) 414375 || (gapBody2 case13_17 2) 414375 787248) = true := gap13_17_2_GL2h1_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_2_wo_12_pl : PLift (testOdd (walkStepPred 2 11 1 7044375 13426952) 38 21 = true) := ⟨by decide +kernel⟩
theorem gap13_17_2_wo_12 : testOdd (walkStepPred 2 11 1 7044375 13426952) 38 21 = true := gap13_17_2_wo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_2_wo_13_pl : PLift (testOdd (walkStepPred 2 11 1 7044375 13426952) 18 97 = true) := ⟨by decide +kernel⟩
theorem gap13_17_2_wo_13 : testOdd (walkStepPred 2 11 1 7044375 13426952) 18 97 = true := gap13_17_2_wo_13_pl.down

theorem gap13_17_2_wc_14 : testOdd (walkStepPred 2 11 1 7044375 13426952) 56 21 = true := testOdd_split_eq (by decide) (by decide) gap13_17_2_wo_12 gap13_17_2_wo_13

theorem gap13_17_2_w12_11 : walk 2 12 1 (case13_17.q+2) 7044375 13426952 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap13_17_2_wc_14

theorem gap13_17_2_GL2h1_10 : (Nat.ble ((10^21-1)/case13_17.q+1) 7044375 || (gapBody2 case13_17 2) 7044375 13426952) = true := or_right_true (or_right_true gap13_17_2_w12_11)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_2_GL2h2_15_pl : PLift (powLoop case13_17.q ((10^21-1)/case13_17.q+1) (gapBody2 case13_17 2) 28 7044375 13426952 43736 = true) := ⟨by decide +kernel⟩
theorem gap13_17_2_GL2h2_15 : powLoop case13_17.q ((10^21-1)/case13_17.q+1) (gapBody2 case13_17 2) 28 7044375 13426952 43736 = true := gap13_17_2_GL2h2_15_pl.down

theorem gap13_17_2_GL2h2_9 : powLoop case13_17.q ((10^21-1)/case13_17.q+1) (gapBody2 case13_17 2) 29 414375 787248 43736 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_17_2_GL2h1_10 gap13_17_2_GL2h2_15

theorem gap13_17_2_GL2_7 : powLoop case13_17.q ((10^21-1)/case13_17.q+1) (gapBody2 case13_17 2) 30 24375 43736 43736 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_17_2_GL2h1_8 gap13_17_2_GL2h2_9

theorem gap13_17_2_GL1h1_6 : (Nat.ble ((10^21-1)/case13_17.q+1) 24375 || (gapQ2 case13_17 2) 24375 43736) = true := or_right_true gap13_17_2_GL2_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_2_GL1h2_16_pl : PLift (powLoop case13_17.p ((10^21-1)/case13_17.q+1) (gapQ2 case13_17 2) 29 24375 43736 3124 = true) := ⟨by decide +kernel⟩
theorem gap13_17_2_GL1h2_16 : powLoop case13_17.p ((10^21-1)/case13_17.q+1) (gapQ2 case13_17 2) 29 24375 43736 3124 = true := gap13_17_2_GL1h2_16_pl.down

theorem gap13_17_2_GL1_5 : powLoop case13_17.p ((10^21-1)/case13_17.q+1) (gapQ2 case13_17 2) 30 1875 3124 3124 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_17_2_GL1h1_6 gap13_17_2_GL1h2_16

theorem gap13_17_2_GL0h1_4 : (Nat.ble ((10^21-1)/case13_17.q+1) 1875 || (gapP2 case13_17 2) 1875 3124) = true := or_right_true gap13_17_2_GL1_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_2_GL0h2_17_pl : PLift (powLoop 5 ((10^21-1)/case13_17.q+1) (gapP2 case13_17 2) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem gap13_17_2_GL0h2_17 : powLoop 5 ((10^21-1)/case13_17.q+1) (gapP2 case13_17 2) 11 1875 3124 4 = true := gap13_17_2_GL0h2_17_pl.down

theorem gap13_17_2_GL0h2_3 : powLoop 5 ((10^21-1)/case13_17.q+1) (gapP2 case13_17 2) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_17_2_GL0h1_4 gap13_17_2_GL0h2_17

theorem gap13_17_2_gtop_1 : powLoop 5 ((10^21-1)/case13_17.q+1) (gapP2 case13_17 2) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_17_2_GL0h1_2 gap13_17_2_GL0h2_3

theorem gap13_17_2 : scanGap case13_17 2 = true := gap13_17_2_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_7_pl : PLift (scanGap case13_17 7 = true) := ⟨by decide +kernel⟩
theorem gap13_17_7 : scanGap case13_17 7 = true := gap13_17_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_10_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case13_17.q+1) 375 || (gapP2 case13_17 10) 375 624) = true) := ⟨by decide +kernel⟩
theorem gap13_17_10_GL0h1_2 : (Nat.ble ((10^21-1)/case13_17.q+1) 375 || (gapP2 case13_17 10) 375 624) = true := gap13_17_10_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_10_GL2h1_8_pl : PLift ((Nat.ble ((10^21-1)/case13_17.q+1) 414375 || (gapBody2 case13_17 10) 414375 787248) = true) := ⟨by decide +kernel⟩
theorem gap13_17_10_GL2h1_8 : (Nat.ble ((10^21-1)/case13_17.q+1) 414375 || (gapBody2 case13_17 10) 414375 787248) = true := gap13_17_10_GL2h1_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_10_wo_12_pl : PLift (testOdd (walkStepPred 10 11 1 7044375 13426952) 10 21 = true) := ⟨by decide +kernel⟩
theorem gap13_17_10_wo_12 : testOdd (walkStepPred 10 11 1 7044375 13426952) 10 21 = true := gap13_17_10_wo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_10_wo_13_pl : PLift (testOdd (walkStepPred 10 11 1 7044375 13426952) 46 41 = true) := ⟨by decide +kernel⟩
theorem gap13_17_10_wo_13 : testOdd (walkStepPred 10 11 1 7044375 13426952) 46 41 = true := gap13_17_10_wo_13_pl.down

theorem gap13_17_10_wc_14 : testOdd (walkStepPred 10 11 1 7044375 13426952) 56 21 = true := testOdd_split_eq (by decide) (by decide) gap13_17_10_wo_12 gap13_17_10_wo_13

theorem gap13_17_10_w12_11 : walk 10 12 1 (case13_17.q+2) 7044375 13426952 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap13_17_10_wc_14

theorem gap13_17_10_GL2h1_10 : (Nat.ble ((10^21-1)/case13_17.q+1) 7044375 || (gapBody2 case13_17 10) 7044375 13426952) = true := or_right_true (or_right_true gap13_17_10_w12_11)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_10_GL2h2_15_pl : PLift (powLoop case13_17.q ((10^21-1)/case13_17.q+1) (gapBody2 case13_17 10) 28 7044375 13426952 43736 = true) := ⟨by decide +kernel⟩
theorem gap13_17_10_GL2h2_15 : powLoop case13_17.q ((10^21-1)/case13_17.q+1) (gapBody2 case13_17 10) 28 7044375 13426952 43736 = true := gap13_17_10_GL2h2_15_pl.down

theorem gap13_17_10_GL2h2_9 : powLoop case13_17.q ((10^21-1)/case13_17.q+1) (gapBody2 case13_17 10) 29 414375 787248 43736 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_17_10_GL2h1_10 gap13_17_10_GL2h2_15

theorem gap13_17_10_GL2_7 : powLoop case13_17.q ((10^21-1)/case13_17.q+1) (gapBody2 case13_17 10) 30 24375 43736 43736 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_17_10_GL2h1_8 gap13_17_10_GL2h2_9

theorem gap13_17_10_GL1h1_6 : (Nat.ble ((10^21-1)/case13_17.q+1) 24375 || (gapQ2 case13_17 10) 24375 43736) = true := or_right_true gap13_17_10_GL2_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_10_GL1h2_16_pl : PLift (powLoop case13_17.p ((10^21-1)/case13_17.q+1) (gapQ2 case13_17 10) 29 24375 43736 3124 = true) := ⟨by decide +kernel⟩
theorem gap13_17_10_GL1h2_16 : powLoop case13_17.p ((10^21-1)/case13_17.q+1) (gapQ2 case13_17 10) 29 24375 43736 3124 = true := gap13_17_10_GL1h2_16_pl.down

theorem gap13_17_10_GL1_5 : powLoop case13_17.p ((10^21-1)/case13_17.q+1) (gapQ2 case13_17 10) 30 1875 3124 3124 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_17_10_GL1h1_6 gap13_17_10_GL1h2_16

theorem gap13_17_10_GL0h1_4 : (Nat.ble ((10^21-1)/case13_17.q+1) 1875 || (gapP2 case13_17 10) 1875 3124) = true := or_right_true gap13_17_10_GL1_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_10_GL0h2_17_pl : PLift (powLoop 5 ((10^21-1)/case13_17.q+1) (gapP2 case13_17 10) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem gap13_17_10_GL0h2_17 : powLoop 5 ((10^21-1)/case13_17.q+1) (gapP2 case13_17 10) 11 1875 3124 4 = true := gap13_17_10_GL0h2_17_pl.down

theorem gap13_17_10_GL0h2_3 : powLoop 5 ((10^21-1)/case13_17.q+1) (gapP2 case13_17 10) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_17_10_GL0h1_4 gap13_17_10_GL0h2_17

theorem gap13_17_10_gtop_1 : powLoop 5 ((10^21-1)/case13_17.q+1) (gapP2 case13_17 10) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_17_10_GL0h1_2 gap13_17_10_GL0h2_3

theorem gap13_17_10 : scanGap case13_17 10 = true := gap13_17_10_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_11_pl : PLift (scanGap case13_17 11 = true) := ⟨by decide +kernel⟩
theorem gap13_17_11 : scanGap case13_17 11 = true := gap13_17_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_12_pl : PLift (scanGap case13_17 12 = true) := ⟨by decide +kernel⟩
theorem gap13_17_12 : scanGap case13_17 12 = true := gap13_17_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_17_27_pl : PLift (scanGap case13_17 27 = true) := ⟨by decide +kernel⟩
theorem gap13_17_27 : scanGap case13_17 27 = true := gap13_17_27_pl.down

theorem scan13_17 : ScanOK case13_17 := ⟨boot13_17, fun z hz => by
  simp only [case13_17, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap13_17_2
  · exact gap13_17_7
  · exact gap13_17_10
  · exact gap13_17_11
  · exact gap13_17_12
  · exact gap13_17_27
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_19_pl : PLift (Seeded case13_19) := ⟨
  start (g:=12) (k:=68) (n:=25557) (last:=25)
    (L:=[1, 3, 5, 13, 15, 19, 25]) (D:=[39, 57, 65, 75, 95, 125, 195, 247, 285, 325, 375, 475, 741, 975, 1235, 1425, 1625, 2375, 3705, 4875, 6175]) (by decide +kernel)⟩
theorem seed13_19 : Seeded case13_19 := seed13_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_8_pl : PLift (testOdd (bootStepPred 13365 48 7 92625 174720) 1 21 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_8 : testOdd (bootStepPred 13365 48 7 92625 174720) 1 21 = true := boot13_19_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_13_pl : PLift (testOdd (bootStepPred 13365 48 6 2130375 4193280) 57 25 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_13 : testOdd (bootStepPred 13365 48 6 2130375 4193280) 57 25 = true := boot13_19_bo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_14_pl : PLift (testOdd (bootStepPred 13365 48 6 2130375 4193280) 91 139 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_14 : testOdd (bootStepPred 13365 48 6 2130375 4193280) 91 139 = true := boot13_19_bo_14_pl.down

theorem boot13_19_bc_15 : testOdd (bootStepPred 13365 48 6 2130375 4193280) 148 25 = true := testOdd_split_eq (by decide) (by decide) boot13_19_bo_13 boot13_19_bo_14

theorem boot13_19_bt_12 : bootstrap 13365 48 7 (23+2) 2130375 4193280 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_19_bc_15

theorem boot13_19_bh1_11 : (Nat.ble 220000000000 2130375 || bootstrap 13365 48 7 (23+2) 2130375 4193280) = true := or_right_true boot13_19_bt_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bh2_16_pl : PLift (powLoop 23 220000000000 (bootstrap 13365 48 7 (23+2)) 29 2130375 4193280 174720 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bh2_16 : powLoop 23 220000000000 (bootstrap 13365 48 7 (23+2)) 29 2130375 4193280 174720 = true := boot13_19_bh2_16_pl.down

theorem boot13_19_bp23_10 : powLoop 23 220000000000 (bootstrap 13365 48 7 (23+2)) 30 92625 174720 174720 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_19_bh1_11 boot13_19_bh2_16

theorem boot13_19_bo_9 : testOdd (bootStepPred 13365 48 7 92625 174720) 1 23 = true := testOdd_one (or_right_true boot13_19_bp23_10)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_17_pl : PLift (testOdd (bootStepPred 13365 48 7 92625 174720) 2 25 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_17 : testOdd (bootStepPred 13365 48 7 92625 174720) 2 25 = true := boot13_19_bo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_22_pl : PLift (testOdd (bootStepPred 13365 48 6 2686125 5241600) 74 31 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_22 : testOdd (bootStepPred 13365 48 6 2686125 5241600) 74 31 = true := boot13_19_bo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_23_pl : PLift (testOdd (bootStepPred 13365 48 6 2686125 5241600) 37 179 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_23 : testOdd (bootStepPred 13365 48 6 2686125 5241600) 37 179 = true := boot13_19_bo_23_pl.down

theorem boot13_19_bc_24 : testOdd (bootStepPred 13365 48 6 2686125 5241600) 111 31 = true := testOdd_split_eq (by decide) (by decide) boot13_19_bo_22 boot13_19_bo_23

theorem boot13_19_bt_21 : bootstrap 13365 48 7 (29+2) 2686125 5241600 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_19_bc_24

theorem boot13_19_bh1_20 : (Nat.ble 220000000000 2686125 || bootstrap 13365 48 7 (29+2) 2686125 5241600) = true := or_right_true boot13_19_bt_21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bh2_25_pl : PLift (powLoop 29 220000000000 (bootstrap 13365 48 7 (29+2)) 29 2686125 5241600 174720 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bh2_25 : powLoop 29 220000000000 (bootstrap 13365 48 7 (29+2)) 29 2686125 5241600 174720 = true := boot13_19_bh2_25_pl.down

theorem boot13_19_bp29_19 : powLoop 29 220000000000 (bootstrap 13365 48 7 (29+2)) 30 92625 174720 174720 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_19_bh1_20 boot13_19_bh2_25

theorem boot13_19_bo_18 : testOdd (bootStepPred 13365 48 7 92625 174720) 1 29 = true := testOdd_one (or_right_true boot13_19_bp29_19)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_26_pl : PLift (testOdd (bootStepPred 13365 48 7 92625 174720) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_26 : testOdd (bootStepPred 13365 48 7 92625 174720) 3 31 = true := boot13_19_bo_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_27_pl : PLift (testOdd (bootStepPred 13365 48 7 92625 174720) 3 37 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_27 : testOdd (bootStepPred 13365 48 7 92625 174720) 3 37 = true := boot13_19_bo_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_28_pl : PLift (testOdd (bootStepPred 13365 48 7 92625 174720) 8 43 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_28 : testOdd (bootStepPred 13365 48 7 92625 174720) 8 43 = true := boot13_19_bo_28_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_29_pl : PLift (testOdd (bootStepPred 13365 48 7 92625 174720) 34 59 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_29 : testOdd (bootStepPred 13365 48 7 92625 174720) 34 59 = true := boot13_19_bo_29_pl.down

theorem boot13_19_bc_30 : testOdd (bootStepPred 13365 48 7 92625 174720) 2 21 = true := testOdd_split_eq (by decide) (by decide) boot13_19_bo_8 boot13_19_bo_9

theorem boot13_19_bc_31 : testOdd (bootStepPred 13365 48 7 92625 174720) 4 21 = true := testOdd_split_eq (by decide) (by decide) boot13_19_bc_30 boot13_19_bo_17

theorem boot13_19_bc_32 : testOdd (bootStepPred 13365 48 7 92625 174720) 5 21 = true := testOdd_split_eq (by decide) (by decide) boot13_19_bc_31 boot13_19_bo_18

theorem boot13_19_bc_33 : testOdd (bootStepPred 13365 48 7 92625 174720) 8 21 = true := testOdd_split_eq (by decide) (by decide) boot13_19_bc_32 boot13_19_bo_26

theorem boot13_19_bc_34 : testOdd (bootStepPred 13365 48 7 92625 174720) 11 21 = true := testOdd_split_eq (by decide) (by decide) boot13_19_bc_33 boot13_19_bo_27

theorem boot13_19_bc_35 : testOdd (bootStepPred 13365 48 7 92625 174720) 19 21 = true := testOdd_split_eq (by decide) (by decide) boot13_19_bc_34 boot13_19_bo_28

theorem boot13_19_bc_36 : testOdd (bootStepPred 13365 48 7 92625 174720) 53 21 = true := testOdd_split_eq (by decide) (by decide) boot13_19_bc_35 boot13_19_bo_29

theorem boot13_19_b8_7 : bootstrap 13365 48 8 (case13_19.q+2) 92625 174720 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_19_bc_36

theorem boot13_19_BL2h1_6 : (Nat.ble ((10^21-1)/case13_19.q+1) 92625 || (bootBody2 case13_19) 92625 174720) = true := or_right_true boot13_19_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_BL2h2_37_pl : PLift (powLoop case13_19.q ((10^21-1)/case13_19.q+1) (bootBody2 case13_19) 29 92625 174720 8736 = true) := ⟨by decide +kernel⟩
theorem boot13_19_BL2h2_37 : powLoop case13_19.q ((10^21-1)/case13_19.q+1) (bootBody2 case13_19) 29 92625 174720 8736 = true := boot13_19_BL2h2_37_pl.down

theorem boot13_19_BL2_5 : powLoop case13_19.q ((10^21-1)/case13_19.q+1) (bootBody2 case13_19) 30 4875 8736 8736 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_19_BL2h1_6 boot13_19_BL2h2_37

theorem boot13_19_BL1h1_4 : (Nat.ble ((10^21-1)/case13_19.q+1) 4875 || (bootQ2 case13_19) 4875 8736) = true := or_right_true boot13_19_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_BL1h1_39_pl : PLift ((Nat.ble ((10^21-1)/case13_19.q+1) 63375 || (bootQ2 case13_19) 63375 114192) = true) := ⟨by decide +kernel⟩
theorem boot13_19_BL1h1_39 : (Nat.ble ((10^21-1)/case13_19.q+1) 63375 || (bootQ2 case13_19) 63375 114192) = true := boot13_19_BL1h1_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_BL1h2_40_pl : PLift (powLoop case13_19.p ((10^21-1)/case13_19.q+1) (bootQ2 case13_19) 28 63375 114192 624 = true) := ⟨by decide +kernel⟩
theorem boot13_19_BL1h2_40 : powLoop case13_19.p ((10^21-1)/case13_19.q+1) (bootQ2 case13_19) 28 63375 114192 624 = true := boot13_19_BL1h2_40_pl.down

theorem boot13_19_BL1h2_38 : powLoop case13_19.p ((10^21-1)/case13_19.q+1) (bootQ2 case13_19) 29 4875 8736 624 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_19_BL1h1_39 boot13_19_BL1h2_40

theorem boot13_19_BL1_3 : powLoop case13_19.p ((10^21-1)/case13_19.q+1) (bootQ2 case13_19) 30 375 624 624 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_19_BL1h1_4 boot13_19_BL1h2_38

theorem boot13_19_BL0h1_2 : (Nat.ble ((10^21-1)/case13_19.q+1) 375 || (bootP2 case13_19) 375 624) = true := or_right_true boot13_19_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_48_pl : PLift (testOdd (bootStepPred 13365 48 7 463125 874720) 8 21 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_48 : testOdd (bootStepPred 13365 48 7 463125 874720) 8 21 = true := boot13_19_bo_48_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_49_pl : PLift (testOdd (bootStepPred 13365 48 7 463125 874720) 15 37 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_49 : testOdd (bootStepPred 13365 48 7 463125 874720) 15 37 = true := boot13_19_bo_49_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_bo_50_pl : PLift (testOdd (bootStepPred 13365 48 7 463125 874720) 30 67 = true) := ⟨by decide +kernel⟩
theorem boot13_19_bo_50 : testOdd (bootStepPred 13365 48 7 463125 874720) 30 67 = true := boot13_19_bo_50_pl.down

theorem boot13_19_bc_51 : testOdd (bootStepPred 13365 48 7 463125 874720) 23 21 = true := testOdd_split_eq (by decide) (by decide) boot13_19_bo_48 boot13_19_bo_49

theorem boot13_19_bc_52 : testOdd (bootStepPred 13365 48 7 463125 874720) 53 21 = true := testOdd_split_eq (by decide) (by decide) boot13_19_bc_51 boot13_19_bo_50

theorem boot13_19_b8_47 : bootstrap 13365 48 8 (case13_19.q+2) 463125 874720 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_19_bc_52

theorem boot13_19_BL2h1_46 : (Nat.ble ((10^21-1)/case13_19.q+1) 463125 || (bootBody2 case13_19) 463125 874720) = true := or_right_true boot13_19_b8_47

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_BL2h2_53_pl : PLift (powLoop case13_19.q ((10^21-1)/case13_19.q+1) (bootBody2 case13_19) 29 463125 874720 43736 = true) := ⟨by decide +kernel⟩
theorem boot13_19_BL2h2_53 : powLoop case13_19.q ((10^21-1)/case13_19.q+1) (bootBody2 case13_19) 29 463125 874720 43736 = true := boot13_19_BL2h2_53_pl.down

theorem boot13_19_BL2_45 : powLoop case13_19.q ((10^21-1)/case13_19.q+1) (bootBody2 case13_19) 30 24375 43736 43736 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_19_BL2h1_46 boot13_19_BL2h2_53

theorem boot13_19_BL1h1_44 : (Nat.ble ((10^21-1)/case13_19.q+1) 24375 || (bootQ2 case13_19) 24375 43736) = true := or_right_true boot13_19_BL2_45

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_BL1h2_54_pl : PLift (powLoop case13_19.p ((10^21-1)/case13_19.q+1) (bootQ2 case13_19) 29 24375 43736 3124 = true) := ⟨by decide +kernel⟩
theorem boot13_19_BL1h2_54 : powLoop case13_19.p ((10^21-1)/case13_19.q+1) (bootQ2 case13_19) 29 24375 43736 3124 = true := boot13_19_BL1h2_54_pl.down

theorem boot13_19_BL1_43 : powLoop case13_19.p ((10^21-1)/case13_19.q+1) (bootQ2 case13_19) 30 1875 3124 3124 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_19_BL1h1_44 boot13_19_BL1h2_54

theorem boot13_19_BL0h1_42 : (Nat.ble ((10^21-1)/case13_19.q+1) 1875 || (bootP2 case13_19) 1875 3124) = true := or_right_true boot13_19_BL1_43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_BL0h1_56_pl : PLift ((Nat.ble ((10^21-1)/case13_19.q+1) 9375 || (bootP2 case13_19) 9375 15624) = true) := ⟨by decide +kernel⟩
theorem boot13_19_BL0h1_56 : (Nat.ble ((10^21-1)/case13_19.q+1) 9375 || (bootP2 case13_19) 9375 15624) = true := boot13_19_BL0h1_56_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_19_BL0h2_57_pl : PLift (powLoop 5 ((10^21-1)/case13_19.q+1) (bootP2 case13_19) 10 9375 15624 4 = true) := ⟨by decide +kernel⟩
theorem boot13_19_BL0h2_57 : powLoop 5 ((10^21-1)/case13_19.q+1) (bootP2 case13_19) 10 9375 15624 4 = true := boot13_19_BL0h2_57_pl.down

theorem boot13_19_BL0h2_55 : powLoop 5 ((10^21-1)/case13_19.q+1) (bootP2 case13_19) 11 1875 3124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_19_BL0h1_56 boot13_19_BL0h2_57

theorem boot13_19_BL0h2_41 : powLoop 5 ((10^21-1)/case13_19.q+1) (bootP2 case13_19) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_19_BL0h1_42 boot13_19_BL0h2_55

theorem boot13_19_btop_1 : powLoop 5 ((10^21-1)/case13_19.q+1) (bootP2 case13_19) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_19_BL0h1_2 boot13_19_BL0h2_41

theorem boot13_19 : scanBoot case13_19 = true := boot13_19_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_2_pl : PLift (scanGap case13_19 2 = true) := ⟨by decide +kernel⟩
theorem gap13_19_2 : scanGap case13_19 2 = true := gap13_19_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_7_pl : PLift (scanGap case13_19 7 = true) := ⟨by decide +kernel⟩
theorem gap13_19_7 : scanGap case13_19 7 = true := gap13_19_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case13_19.q+1) 375 || (gapP2 case13_19 10) 375 624) = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_GL0h1_2 : (Nat.ble ((10^21-1)/case13_19.q+1) 375 || (gapP2 case13_19 10) 375 624) = true := gap13_19_10_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_wo_10_pl : PLift (testOdd (walkStepPred 10 11 1 463125 874720) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_wo_10 : testOdd (walkStepPred 10 11 1 463125 874720) 5 21 = true := gap13_19_10_wo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_wo_15_pl : PLift (testOdd (walkStepPred 10 10 0 14356875 27991040) 59 39 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_wo_15 : testOdd (walkStepPred 10 10 0 14356875 27991040) 59 39 = true := gap13_19_10_wo_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_wo_16_pl : PLift (testOdd (walkStepPred 10 10 0 14356875 27991040) 42 157 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_wo_16 : testOdd (walkStepPred 10 10 0 14356875 27991040) 42 157 = true := gap13_19_10_wo_16_pl.down

theorem gap13_19_10_wc_17 : testOdd (walkStepPred 10 10 0 14356875 27991040) 101 39 = true := testOdd_split_eq (by decide) (by decide) gap13_19_10_wo_15 gap13_19_10_wo_16

theorem gap13_19_10_wk_14 : walk 10 11 0 (31+2) 14356875 27991040 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap13_19_10_wc_17

theorem gap13_19_10_wh1_13 : (Nat.ble ((10^21-1)/31+1) 14356875 || walk 10 11 0 (31+2) 14356875 27991040) = true := or_right_true gap13_19_10_wk_14

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_wh2_18_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 10 11 0 (31+2)) 29 14356875 27991040 874720 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_wh2_18 : powLoop 31 ((10^21-1)/31+1) (walk 10 11 0 (31+2)) 29 14356875 27991040 874720 = true := gap13_19_10_wh2_18_pl.down

theorem gap13_19_10_wp31_12 : powLoop 31 ((10^21-1)/31+1) (walk 10 11 0 (31+2)) 30 463125 874720 874720 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_19_10_wh1_13 gap13_19_10_wh2_18

theorem gap13_19_10_wo_11 : testOdd (walkStepPred 10 11 1 463125 874720) 1 31 = true := testOdd_one (or_right_true gap13_19_10_wp31_12)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_wo_19_pl : PLift (testOdd (walkStepPred 10 11 1 463125 874720) 14 33 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_wo_19 : testOdd (walkStepPred 10 11 1 463125 874720) 14 33 = true := gap13_19_10_wo_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_wo_20_pl : PLift (testOdd (walkStepPred 10 11 1 463125 874720) 33 61 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_wo_20 : testOdd (walkStepPred 10 11 1 463125 874720) 33 61 = true := gap13_19_10_wo_20_pl.down

theorem gap13_19_10_wc_21 : testOdd (walkStepPred 10 11 1 463125 874720) 6 21 = true := testOdd_split_eq (by decide) (by decide) gap13_19_10_wo_10 gap13_19_10_wo_11

theorem gap13_19_10_wc_22 : testOdd (walkStepPred 10 11 1 463125 874720) 20 21 = true := testOdd_split_eq (by decide) (by decide) gap13_19_10_wc_21 gap13_19_10_wo_19

theorem gap13_19_10_wc_23 : testOdd (walkStepPred 10 11 1 463125 874720) 53 21 = true := testOdd_split_eq (by decide) (by decide) gap13_19_10_wc_22 gap13_19_10_wo_20

theorem gap13_19_10_w12_9 : walk 10 12 1 (case13_19.q+2) 463125 874720 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap13_19_10_wc_23

theorem gap13_19_10_GL2h1_8 : (Nat.ble ((10^21-1)/case13_19.q+1) 463125 || (gapBody2 case13_19 10) 463125 874720) = true := or_right_true (or_right_true gap13_19_10_w12_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_GL2h2_24_pl : PLift (powLoop case13_19.q ((10^21-1)/case13_19.q+1) (gapBody2 case13_19 10) 29 463125 874720 43736 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_GL2h2_24 : powLoop case13_19.q ((10^21-1)/case13_19.q+1) (gapBody2 case13_19 10) 29 463125 874720 43736 = true := gap13_19_10_GL2h2_24_pl.down

theorem gap13_19_10_GL2_7 : powLoop case13_19.q ((10^21-1)/case13_19.q+1) (gapBody2 case13_19 10) 30 24375 43736 43736 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_19_10_GL2h1_8 gap13_19_10_GL2h2_24

theorem gap13_19_10_GL1h1_6 : (Nat.ble ((10^21-1)/case13_19.q+1) 24375 || (gapQ2 case13_19 10) 24375 43736) = true := or_right_true gap13_19_10_GL2_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_GL1h2_25_pl : PLift (powLoop case13_19.p ((10^21-1)/case13_19.q+1) (gapQ2 case13_19 10) 29 24375 43736 3124 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_GL1h2_25 : powLoop case13_19.p ((10^21-1)/case13_19.q+1) (gapQ2 case13_19 10) 29 24375 43736 3124 = true := gap13_19_10_GL1h2_25_pl.down

theorem gap13_19_10_GL1_5 : powLoop case13_19.p ((10^21-1)/case13_19.q+1) (gapQ2 case13_19 10) 30 1875 3124 3124 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_19_10_GL1h1_6 gap13_19_10_GL1h2_25

theorem gap13_19_10_GL0h1_4 : (Nat.ble ((10^21-1)/case13_19.q+1) 1875 || (gapP2 case13_19 10) 1875 3124) = true := or_right_true gap13_19_10_GL1_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_GL0h1_27_pl : PLift ((Nat.ble ((10^21-1)/case13_19.q+1) 9375 || (gapP2 case13_19 10) 9375 15624) = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_GL0h1_27 : (Nat.ble ((10^21-1)/case13_19.q+1) 9375 || (gapP2 case13_19 10) 9375 15624) = true := gap13_19_10_GL0h1_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_wo_35_pl : PLift (testOdd (walkStepPred 10 11 1 11578125 21874720) 38 21 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_wo_35 : testOdd (walkStepPred 10 11 1 11578125 21874720) 38 21 = true := gap13_19_10_wo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_wo_36_pl : PLift (testOdd (walkStepPred 10 11 1 11578125 21874720) 9 97 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_wo_36 : testOdd (walkStepPred 10 11 1 11578125 21874720) 9 97 = true := gap13_19_10_wo_36_pl.down

theorem gap13_19_10_wc_37 : testOdd (walkStepPred 10 11 1 11578125 21874720) 47 21 = true := testOdd_split_eq (by decide) (by decide) gap13_19_10_wo_35 gap13_19_10_wo_36

theorem gap13_19_10_w12_34 : walk 10 12 1 (case13_19.q+2) 11578125 21874720 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap13_19_10_wc_37

theorem gap13_19_10_GL2h1_33 : (Nat.ble ((10^21-1)/case13_19.q+1) 11578125 || (gapBody2 case13_19 10) 11578125 21874720) = true := or_right_true (or_right_true gap13_19_10_w12_34)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_GL2h2_38_pl : PLift (powLoop case13_19.q ((10^21-1)/case13_19.q+1) (gapBody2 case13_19 10) 29 11578125 21874720 1093736 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_GL2h2_38 : powLoop case13_19.q ((10^21-1)/case13_19.q+1) (gapBody2 case13_19 10) 29 11578125 21874720 1093736 = true := gap13_19_10_GL2h2_38_pl.down

theorem gap13_19_10_GL2_32 : powLoop case13_19.q ((10^21-1)/case13_19.q+1) (gapBody2 case13_19 10) 30 609375 1093736 1093736 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_19_10_GL2h1_33 gap13_19_10_GL2h2_38

theorem gap13_19_10_GL1h1_31 : (Nat.ble ((10^21-1)/case13_19.q+1) 609375 || (gapQ2 case13_19 10) 609375 1093736) = true := or_right_true gap13_19_10_GL2_32

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_GL1h2_39_pl : PLift (powLoop case13_19.p ((10^21-1)/case13_19.q+1) (gapQ2 case13_19 10) 29 609375 1093736 78124 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_GL1h2_39 : powLoop case13_19.p ((10^21-1)/case13_19.q+1) (gapQ2 case13_19 10) 29 609375 1093736 78124 = true := gap13_19_10_GL1h2_39_pl.down

theorem gap13_19_10_GL1_30 : powLoop case13_19.p ((10^21-1)/case13_19.q+1) (gapQ2 case13_19 10) 30 46875 78124 78124 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_19_10_GL1h1_31 gap13_19_10_GL1h2_39

theorem gap13_19_10_GL0h1_29 : (Nat.ble ((10^21-1)/case13_19.q+1) 46875 || (gapP2 case13_19 10) 46875 78124) = true := or_right_true gap13_19_10_GL1_30

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_10_GL0h2_40_pl : PLift (powLoop 5 ((10^21-1)/case13_19.q+1) (gapP2 case13_19 10) 9 46875 78124 4 = true) := ⟨by decide +kernel⟩
theorem gap13_19_10_GL0h2_40 : powLoop 5 ((10^21-1)/case13_19.q+1) (gapP2 case13_19 10) 9 46875 78124 4 = true := gap13_19_10_GL0h2_40_pl.down

theorem gap13_19_10_GL0h2_28 : powLoop 5 ((10^21-1)/case13_19.q+1) (gapP2 case13_19 10) 10 9375 15624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_19_10_GL0h1_29 gap13_19_10_GL0h2_40

theorem gap13_19_10_GL0h2_26 : powLoop 5 ((10^21-1)/case13_19.q+1) (gapP2 case13_19 10) 11 1875 3124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_19_10_GL0h1_27 gap13_19_10_GL0h2_28

theorem gap13_19_10_GL0h2_3 : powLoop 5 ((10^21-1)/case13_19.q+1) (gapP2 case13_19 10) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_19_10_GL0h1_4 gap13_19_10_GL0h2_26

theorem gap13_19_10_gtop_1 : powLoop 5 ((10^21-1)/case13_19.q+1) (gapP2 case13_19 10) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_19_10_GL0h1_2 gap13_19_10_GL0h2_3

theorem gap13_19_10 : scanGap case13_19 10 = true := gap13_19_10_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_11_pl : PLift (scanGap case13_19 11 = true) := ⟨by decide +kernel⟩
theorem gap13_19_11 : scanGap case13_19 11 = true := gap13_19_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_19_12_pl : PLift (scanGap case13_19 12 = true) := ⟨by decide +kernel⟩
theorem gap13_19_12 : scanGap case13_19 12 = true := gap13_19_12_pl.down

theorem scan13_19 : ScanOK case13_19 := ⟨boot13_19, fun z hz => by
  simp only [case13_19, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap13_19_2
  · exact gap13_19_7
  · exact gap13_19_10
  · exact gap13_19_11
  · exact gap13_19_12
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_23_pl : PLift (Seeded case13_23) := ⟨
  start (g:=50) (k:=138) (n:=29063) (last:=65)
    (L:=[1, 3, 5, 13, 15, 23, 25, 39, 65]) (D:=[69, 75, 115, 125, 195, 299, 325, 345, 375, 575, 897, 975, 1495, 1625, 1725, 2875, 4485, 4875, 7475]) (by decide +kernel)⟩
theorem seed13_23 : Seeded case13_23 := seed13_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_23_bo_8_pl : PLift (testOdd (bootStepPred 13365 48 7 112125 209664) 3 25 = true) := ⟨by decide +kernel⟩
theorem boot13_23_bo_8 : testOdd (bootStepPred 13365 48 7 112125 209664) 3 25 = true := boot13_23_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_23_bo_9_pl : PLift (testOdd (bootStepPred 13365 48 7 112125 209664) 6 31 = true) := ⟨by decide +kernel⟩
theorem boot13_23_bo_9 : testOdd (bootStepPred 13365 48 7 112125 209664) 6 31 = true := boot13_23_bo_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_23_bo_10_pl : PLift (testOdd (bootStepPred 13365 48 7 112125 209664) 24 43 = true) := ⟨by decide +kernel⟩
theorem boot13_23_bo_10 : testOdd (bootStepPred 13365 48 7 112125 209664) 24 43 = true := boot13_23_bo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_23_bo_11_pl : PLift (testOdd (bootStepPred 13365 48 7 112125 209664) 11 91 = true) := ⟨by decide +kernel⟩
theorem boot13_23_bo_11 : testOdd (bootStepPred 13365 48 7 112125 209664) 11 91 = true := boot13_23_bo_11_pl.down

theorem boot13_23_bc_12 : testOdd (bootStepPred 13365 48 7 112125 209664) 9 25 = true := testOdd_split_eq (by decide) (by decide) boot13_23_bo_8 boot13_23_bo_9

theorem boot13_23_bc_13 : testOdd (bootStepPred 13365 48 7 112125 209664) 33 25 = true := testOdd_split_eq (by decide) (by decide) boot13_23_bc_12 boot13_23_bo_10

theorem boot13_23_bc_14 : testOdd (bootStepPred 13365 48 7 112125 209664) 44 25 = true := testOdd_split_eq (by decide) (by decide) boot13_23_bc_13 boot13_23_bo_11

theorem boot13_23_b8_7 : bootstrap 13365 48 8 (case13_23.q+2) 112125 209664 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_23_bc_14

theorem boot13_23_BL2h1_6 : (Nat.ble ((10^21-1)/case13_23.q+1) 112125 || (bootBody2 case13_23) 112125 209664) = true := or_right_true boot13_23_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_23_BL2h2_15_pl : PLift (powLoop case13_23.q ((10^21-1)/case13_23.q+1) (bootBody2 case13_23) 29 112125 209664 8736 = true) := ⟨by decide +kernel⟩
theorem boot13_23_BL2h2_15 : powLoop case13_23.q ((10^21-1)/case13_23.q+1) (bootBody2 case13_23) 29 112125 209664 8736 = true := boot13_23_BL2h2_15_pl.down

theorem boot13_23_BL2_5 : powLoop case13_23.q ((10^21-1)/case13_23.q+1) (bootBody2 case13_23) 30 4875 8736 8736 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_23_BL2h1_6 boot13_23_BL2h2_15

theorem boot13_23_BL1h1_4 : (Nat.ble ((10^21-1)/case13_23.q+1) 4875 || (bootQ2 case13_23) 4875 8736) = true := or_right_true boot13_23_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_23_BL1h2_16_pl : PLift (powLoop case13_23.p ((10^21-1)/case13_23.q+1) (bootQ2 case13_23) 29 4875 8736 624 = true) := ⟨by decide +kernel⟩
theorem boot13_23_BL1h2_16 : powLoop case13_23.p ((10^21-1)/case13_23.q+1) (bootQ2 case13_23) 29 4875 8736 624 = true := boot13_23_BL1h2_16_pl.down

theorem boot13_23_BL1_3 : powLoop case13_23.p ((10^21-1)/case13_23.q+1) (bootQ2 case13_23) 30 375 624 624 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_23_BL1h1_4 boot13_23_BL1h2_16

theorem boot13_23_BL0h1_2 : (Nat.ble ((10^21-1)/case13_23.q+1) 375 || (bootP2 case13_23) 375 624) = true := or_right_true boot13_23_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_23_bo_24_pl : PLift (testOdd (bootStepPred 13365 48 7 560625 1049664) 9 25 = true) := ⟨by decide +kernel⟩
theorem boot13_23_bo_24 : testOdd (bootStepPred 13365 48 7 560625 1049664) 9 25 = true := boot13_23_bo_24_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_23_bo_25_pl : PLift (testOdd (bootStepPred 13365 48 7 560625 1049664) 35 43 = true) := ⟨by decide +kernel⟩
theorem boot13_23_bo_25 : testOdd (bootStepPred 13365 48 7 560625 1049664) 35 43 = true := boot13_23_bo_25_pl.down

theorem boot13_23_bc_26 : testOdd (bootStepPred 13365 48 7 560625 1049664) 44 25 = true := testOdd_split_eq (by decide) (by decide) boot13_23_bo_24 boot13_23_bo_25

theorem boot13_23_b8_23 : bootstrap 13365 48 8 (case13_23.q+2) 560625 1049664 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_23_bc_26

theorem boot13_23_BL2h1_22 : (Nat.ble ((10^21-1)/case13_23.q+1) 560625 || (bootBody2 case13_23) 560625 1049664) = true := or_right_true boot13_23_b8_23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_23_BL2h2_27_pl : PLift (powLoop case13_23.q ((10^21-1)/case13_23.q+1) (bootBody2 case13_23) 29 560625 1049664 43736 = true) := ⟨by decide +kernel⟩
theorem boot13_23_BL2h2_27 : powLoop case13_23.q ((10^21-1)/case13_23.q+1) (bootBody2 case13_23) 29 560625 1049664 43736 = true := boot13_23_BL2h2_27_pl.down

theorem boot13_23_BL2_21 : powLoop case13_23.q ((10^21-1)/case13_23.q+1) (bootBody2 case13_23) 30 24375 43736 43736 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_23_BL2h1_22 boot13_23_BL2h2_27

theorem boot13_23_BL1h1_20 : (Nat.ble ((10^21-1)/case13_23.q+1) 24375 || (bootQ2 case13_23) 24375 43736) = true := or_right_true boot13_23_BL2_21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_23_BL1h2_28_pl : PLift (powLoop case13_23.p ((10^21-1)/case13_23.q+1) (bootQ2 case13_23) 29 24375 43736 3124 = true) := ⟨by decide +kernel⟩
theorem boot13_23_BL1h2_28 : powLoop case13_23.p ((10^21-1)/case13_23.q+1) (bootQ2 case13_23) 29 24375 43736 3124 = true := boot13_23_BL1h2_28_pl.down

theorem boot13_23_BL1_19 : powLoop case13_23.p ((10^21-1)/case13_23.q+1) (bootQ2 case13_23) 30 1875 3124 3124 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_23_BL1h1_20 boot13_23_BL1h2_28

theorem boot13_23_BL0h1_18 : (Nat.ble ((10^21-1)/case13_23.q+1) 1875 || (bootP2 case13_23) 1875 3124) = true := or_right_true boot13_23_BL1_19

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_23_BL0h2_29_pl : PLift (powLoop 5 ((10^21-1)/case13_23.q+1) (bootP2 case13_23) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem boot13_23_BL0h2_29 : powLoop 5 ((10^21-1)/case13_23.q+1) (bootP2 case13_23) 11 1875 3124 4 = true := boot13_23_BL0h2_29_pl.down

theorem boot13_23_BL0h2_17 : powLoop 5 ((10^21-1)/case13_23.q+1) (bootP2 case13_23) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_23_BL0h1_18 boot13_23_BL0h2_29

theorem boot13_23_btop_1 : powLoop 5 ((10^21-1)/case13_23.q+1) (bootP2 case13_23) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_23_BL0h1_2 boot13_23_BL0h2_17

theorem boot13_23 : scanBoot case13_23 = true := boot13_23_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_2_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case13_23.q+1) 375 || (gapP2 case13_23 2) 375 624) = true) := ⟨by decide +kernel⟩
theorem gap13_23_2_GL0h1_2 : (Nat.ble ((10^21-1)/case13_23.q+1) 375 || (gapP2 case13_23 2) 375 624) = true := gap13_23_2_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_2_GL0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case13_23.q+1) 1875 || (gapP2 case13_23 2) 1875 3124) = true) := ⟨by decide +kernel⟩
theorem gap13_23_2_GL0h1_4 : (Nat.ble ((10^21-1)/case13_23.q+1) 1875 || (gapP2 case13_23 2) 1875 3124) = true := gap13_23_2_GL0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_2_GL0h2_5_pl : PLift (powLoop 5 ((10^21-1)/case13_23.q+1) (gapP2 case13_23 2) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem gap13_23_2_GL0h2_5 : powLoop 5 ((10^21-1)/case13_23.q+1) (gapP2 case13_23 2) 11 1875 3124 4 = true := gap13_23_2_GL0h2_5_pl.down

theorem gap13_23_2_GL0h2_3 : powLoop 5 ((10^21-1)/case13_23.q+1) (gapP2 case13_23 2) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_23_2_GL0h1_4 gap13_23_2_GL0h2_5

theorem gap13_23_2_gtop_1 : powLoop 5 ((10^21-1)/case13_23.q+1) (gapP2 case13_23 2) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_23_2_GL0h1_2 gap13_23_2_GL0h2_3

theorem gap13_23_2 : scanGap case13_23 2 = true := gap13_23_2_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_7_pl : PLift (scanGap case13_23 7 = true) := ⟨by decide +kernel⟩
theorem gap13_23_7 : scanGap case13_23 7 = true := gap13_23_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_10_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case13_23.q+1) 375 || (gapP2 case13_23 10) 375 624) = true) := ⟨by decide +kernel⟩
theorem gap13_23_10_GL0h1_2 : (Nat.ble ((10^21-1)/case13_23.q+1) 375 || (gapP2 case13_23 10) 375 624) = true := gap13_23_10_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_10_GL0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case13_23.q+1) 1875 || (gapP2 case13_23 10) 1875 3124) = true) := ⟨by decide +kernel⟩
theorem gap13_23_10_GL0h1_4 : (Nat.ble ((10^21-1)/case13_23.q+1) 1875 || (gapP2 case13_23 10) 1875 3124) = true := gap13_23_10_GL0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_10_GL0h2_5_pl : PLift (powLoop 5 ((10^21-1)/case13_23.q+1) (gapP2 case13_23 10) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem gap13_23_10_GL0h2_5 : powLoop 5 ((10^21-1)/case13_23.q+1) (gapP2 case13_23 10) 11 1875 3124 4 = true := gap13_23_10_GL0h2_5_pl.down

theorem gap13_23_10_GL0h2_3 : powLoop 5 ((10^21-1)/case13_23.q+1) (gapP2 case13_23 10) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_23_10_GL0h1_4 gap13_23_10_GL0h2_5

theorem gap13_23_10_gtop_1 : powLoop 5 ((10^21-1)/case13_23.q+1) (gapP2 case13_23 10) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_23_10_GL0h1_2 gap13_23_10_GL0h2_3

theorem gap13_23_10 : scanGap case13_23 10 = true := gap13_23_10_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_11_pl : PLift (scanGap case13_23 11 = true) := ⟨by decide +kernel⟩
theorem gap13_23_11 : scanGap case13_23 11 = true := gap13_23_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_12_pl : PLift (scanGap case13_23 12 = true) := ⟨by decide +kernel⟩
theorem gap13_23_12 : scanGap case13_23 12 = true := gap13_23_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_35_pl : PLift (scanGap case13_23 35 = true) := ⟨by decide +kernel⟩
theorem gap13_23_35 : scanGap case13_23 35 = true := gap13_23_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_50_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case13_23.q+1) 375 || (gapP2 case13_23 50) 375 624) = true) := ⟨by decide +kernel⟩
theorem gap13_23_50_GL0h1_2 : (Nat.ble ((10^21-1)/case13_23.q+1) 375 || (gapP2 case13_23 50) 375 624) = true := gap13_23_50_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_50_GL0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case13_23.q+1) 1875 || (gapP2 case13_23 50) 1875 3124) = true) := ⟨by decide +kernel⟩
theorem gap13_23_50_GL0h1_4 : (Nat.ble ((10^21-1)/case13_23.q+1) 1875 || (gapP2 case13_23 50) 1875 3124) = true := gap13_23_50_GL0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_23_50_GL0h2_5_pl : PLift (powLoop 5 ((10^21-1)/case13_23.q+1) (gapP2 case13_23 50) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem gap13_23_50_GL0h2_5 : powLoop 5 ((10^21-1)/case13_23.q+1) (gapP2 case13_23 50) 11 1875 3124 4 = true := gap13_23_50_GL0h2_5_pl.down

theorem gap13_23_50_GL0h2_3 : powLoop 5 ((10^21-1)/case13_23.q+1) (gapP2 case13_23 50) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_23_50_GL0h1_4 gap13_23_50_GL0h2_5

theorem gap13_23_50_gtop_1 : powLoop 5 ((10^21-1)/case13_23.q+1) (gapP2 case13_23 50) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_23_50_GL0h1_2 gap13_23_50_GL0h2_3

theorem gap13_23_50 : scanGap case13_23 50 = true := gap13_23_50_gtop_1

theorem scan13_23 : ScanOK case13_23 := ⟨boot13_23, fun z hz => by
  simp only [case13_23, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap13_23_2
  · exact gap13_23_7
  · exact gap13_23_10
  · exact gap13_23_11
  · exact gap13_23_12
  · exact gap13_23_35
  · exact gap13_23_50
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_29_pl : PLift (Seeded case13_29) := ⟨
  start (g:=27) (k:=102) (n:=45277) (last:=39)
    (L:=[1, 3, 5, 13, 15, 25, 29, 39]) (D:=[65, 75, 87, 125, 145, 195, 325, 375, 377, 435, 725, 975, 1131, 1625, 1885, 2175, 3625, 4875, 5655, 9425, 10875]) (by decide +kernel)⟩
theorem seed13_29 : Seeded case13_29 := seed13_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_29_bo_8_pl : PLift (testOdd (bootStepPred 13365 48 7 141375 262080) 14 31 = true) := ⟨by decide +kernel⟩
theorem boot13_29_bo_8 : testOdd (bootStepPred 13365 48 7 141375 262080) 14 31 = true := boot13_29_bo_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_29_bo_9_pl : PLift (testOdd (bootStepPred 13365 48 7 141375 262080) 20 59 = true) := ⟨by decide +kernel⟩
theorem boot13_29_bo_9 : testOdd (bootStepPred 13365 48 7 141375 262080) 20 59 = true := boot13_29_bo_9_pl.down

theorem boot13_29_bc_10 : testOdd (bootStepPred 13365 48 7 141375 262080) 34 31 = true := testOdd_split_eq (by decide) (by decide) boot13_29_bo_8 boot13_29_bo_9

theorem boot13_29_b8_7 : bootstrap 13365 48 8 (case13_29.q+2) 141375 262080 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot13_29_bc_10

theorem boot13_29_BL2h1_6 : (Nat.ble ((10^21-1)/case13_29.q+1) 141375 || (bootBody2 case13_29) 141375 262080) = true := or_right_true boot13_29_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_29_BL2h2_11_pl : PLift (powLoop case13_29.q ((10^21-1)/case13_29.q+1) (bootBody2 case13_29) 29 141375 262080 8736 = true) := ⟨by decide +kernel⟩
theorem boot13_29_BL2h2_11 : powLoop case13_29.q ((10^21-1)/case13_29.q+1) (bootBody2 case13_29) 29 141375 262080 8736 = true := boot13_29_BL2h2_11_pl.down

theorem boot13_29_BL2_5 : powLoop case13_29.q ((10^21-1)/case13_29.q+1) (bootBody2 case13_29) 30 4875 8736 8736 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_29_BL2h1_6 boot13_29_BL2h2_11

theorem boot13_29_BL1h1_4 : (Nat.ble ((10^21-1)/case13_29.q+1) 4875 || (bootQ2 case13_29) 4875 8736) = true := or_right_true boot13_29_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_29_BL1h2_12_pl : PLift (powLoop case13_29.p ((10^21-1)/case13_29.q+1) (bootQ2 case13_29) 29 4875 8736 624 = true) := ⟨by decide +kernel⟩
theorem boot13_29_BL1h2_12 : powLoop case13_29.p ((10^21-1)/case13_29.q+1) (bootQ2 case13_29) 29 4875 8736 624 = true := boot13_29_BL1h2_12_pl.down

theorem boot13_29_BL1_3 : powLoop case13_29.p ((10^21-1)/case13_29.q+1) (bootQ2 case13_29) 30 375 624 624 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_29_BL1h1_4 boot13_29_BL1h2_12

theorem boot13_29_BL0h1_2 : (Nat.ble ((10^21-1)/case13_29.q+1) 375 || (bootP2 case13_29) 375 624) = true := or_right_true boot13_29_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_29_BL1h1_16_pl : PLift ((Nat.ble ((10^21-1)/case13_29.q+1) 24375 || (bootQ2 case13_29) 24375 43736) = true) := ⟨by decide +kernel⟩
theorem boot13_29_BL1h1_16 : (Nat.ble ((10^21-1)/case13_29.q+1) 24375 || (bootQ2 case13_29) 24375 43736) = true := boot13_29_BL1h1_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_29_BL1h2_17_pl : PLift (powLoop case13_29.p ((10^21-1)/case13_29.q+1) (bootQ2 case13_29) 29 24375 43736 3124 = true) := ⟨by decide +kernel⟩
theorem boot13_29_BL1h2_17 : powLoop case13_29.p ((10^21-1)/case13_29.q+1) (bootQ2 case13_29) 29 24375 43736 3124 = true := boot13_29_BL1h2_17_pl.down

theorem boot13_29_BL1_15 : powLoop case13_29.p ((10^21-1)/case13_29.q+1) (bootQ2 case13_29) 30 1875 3124 3124 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_29_BL1h1_16 boot13_29_BL1h2_17

theorem boot13_29_BL0h1_14 : (Nat.ble ((10^21-1)/case13_29.q+1) 1875 || (bootP2 case13_29) 1875 3124) = true := or_right_true boot13_29_BL1_15

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_29_BL0h2_18_pl : PLift (powLoop 5 ((10^21-1)/case13_29.q+1) (bootP2 case13_29) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem boot13_29_BL0h2_18 : powLoop 5 ((10^21-1)/case13_29.q+1) (bootP2 case13_29) 11 1875 3124 4 = true := boot13_29_BL0h2_18_pl.down

theorem boot13_29_BL0h2_13 : powLoop 5 ((10^21-1)/case13_29.q+1) (bootP2 case13_29) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_29_BL0h1_14 boot13_29_BL0h2_18

theorem boot13_29_btop_1 : powLoop 5 ((10^21-1)/case13_29.q+1) (bootP2 case13_29) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_29_BL0h1_2 boot13_29_BL0h2_13

theorem boot13_29 : scanBoot case13_29 = true := boot13_29_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_29_2_pl : PLift (scanGap case13_29 2 = true) := ⟨by decide +kernel⟩
theorem gap13_29_2 : scanGap case13_29 2 = true := gap13_29_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_29_7_pl : PLift (scanGap case13_29 7 = true) := ⟨by decide +kernel⟩
theorem gap13_29_7 : scanGap case13_29 7 = true := gap13_29_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_29_10_pl : PLift (scanGap case13_29 10 = true) := ⟨by decide +kernel⟩
theorem gap13_29_10 : scanGap case13_29 10 = true := gap13_29_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_29_11_pl : PLift (scanGap case13_29 11 = true) := ⟨by decide +kernel⟩
theorem gap13_29_11 : scanGap case13_29 11 = true := gap13_29_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_29_12_pl : PLift (scanGap case13_29 12 = true) := ⟨by decide +kernel⟩
theorem gap13_29_12 : scanGap case13_29 12 = true := gap13_29_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_29_27_pl : PLift (scanGap case13_29 27 = true) := ⟨by decide +kernel⟩
theorem gap13_29_27 : scanGap case13_29 27 = true := gap13_29_27_pl.down

theorem scan13_29 : ScanOK case13_29 := ⟨boot13_29, fun z hz => by
  simp only [case13_29, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap13_29_2
  · exact gap13_29_7
  · exact gap13_29_10
  · exact gap13_29_11
  · exact gap13_29_12
  · exact gap13_29_27
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_31_pl : PLift (Seeded case13_31) := ⟨
  start (g:=27) (k:=169) (n:=47799) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 31, 39, 65]) (D:=[75, 93, 125, 155, 195, 325, 375, 403, 465, 775, 975, 1209, 1625, 2015, 2325, 3875, 4875, 6045, 10075, 11625]) (by decide +kernel)⟩
theorem seed13_31 : Seeded case13_31 := seed13_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_31_BL2h1_6_pl : PLift ((Nat.ble ((10^21-1)/case13_31.q+1) 151125 || (bootBody2 case13_31) 151125 279552) = true) := ⟨by decide +kernel⟩
theorem boot13_31_BL2h1_6 : (Nat.ble ((10^21-1)/case13_31.q+1) 151125 || (bootBody2 case13_31) 151125 279552) = true := boot13_31_BL2h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_31_BL2h2_7_pl : PLift (powLoop case13_31.q ((10^21-1)/case13_31.q+1) (bootBody2 case13_31) 29 151125 279552 8736 = true) := ⟨by decide +kernel⟩
theorem boot13_31_BL2h2_7 : powLoop case13_31.q ((10^21-1)/case13_31.q+1) (bootBody2 case13_31) 29 151125 279552 8736 = true := boot13_31_BL2h2_7_pl.down

theorem boot13_31_BL2_5 : powLoop case13_31.q ((10^21-1)/case13_31.q+1) (bootBody2 case13_31) 30 4875 8736 8736 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_31_BL2h1_6 boot13_31_BL2h2_7

theorem boot13_31_BL1h1_4 : (Nat.ble ((10^21-1)/case13_31.q+1) 4875 || (bootQ2 case13_31) 4875 8736) = true := or_right_true boot13_31_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_31_BL1h2_8_pl : PLift (powLoop case13_31.p ((10^21-1)/case13_31.q+1) (bootQ2 case13_31) 29 4875 8736 624 = true) := ⟨by decide +kernel⟩
theorem boot13_31_BL1h2_8 : powLoop case13_31.p ((10^21-1)/case13_31.q+1) (bootQ2 case13_31) 29 4875 8736 624 = true := boot13_31_BL1h2_8_pl.down

theorem boot13_31_BL1_3 : powLoop case13_31.p ((10^21-1)/case13_31.q+1) (bootQ2 case13_31) 30 375 624 624 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_31_BL1h1_4 boot13_31_BL1h2_8

theorem boot13_31_BL0h1_2 : (Nat.ble ((10^21-1)/case13_31.q+1) 375 || (bootP2 case13_31) 375 624) = true := or_right_true boot13_31_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_31_BL0h1_10_pl : PLift ((Nat.ble ((10^21-1)/case13_31.q+1) 1875 || (bootP2 case13_31) 1875 3124) = true) := ⟨by decide +kernel⟩
theorem boot13_31_BL0h1_10 : (Nat.ble ((10^21-1)/case13_31.q+1) 1875 || (bootP2 case13_31) 1875 3124) = true := boot13_31_BL0h1_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_31_BL0h2_11_pl : PLift (powLoop 5 ((10^21-1)/case13_31.q+1) (bootP2 case13_31) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem boot13_31_BL0h2_11 : powLoop 5 ((10^21-1)/case13_31.q+1) (bootP2 case13_31) 11 1875 3124 4 = true := boot13_31_BL0h2_11_pl.down

theorem boot13_31_BL0h2_9 : powLoop 5 ((10^21-1)/case13_31.q+1) (bootP2 case13_31) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_31_BL0h1_10 boot13_31_BL0h2_11

theorem boot13_31_btop_1 : powLoop 5 ((10^21-1)/case13_31.q+1) (bootP2 case13_31) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_31_BL0h1_2 boot13_31_BL0h2_9

theorem boot13_31 : scanBoot case13_31 = true := boot13_31_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_31_2_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case13_31.q+1) 375 || (gapP2 case13_31 2) 375 624) = true) := ⟨by decide +kernel⟩
theorem gap13_31_2_GL0h1_2 : (Nat.ble ((10^21-1)/case13_31.q+1) 375 || (gapP2 case13_31 2) 375 624) = true := gap13_31_2_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_31_2_GL0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case13_31.q+1) 1875 || (gapP2 case13_31 2) 1875 3124) = true) := ⟨by decide +kernel⟩
theorem gap13_31_2_GL0h1_4 : (Nat.ble ((10^21-1)/case13_31.q+1) 1875 || (gapP2 case13_31 2) 1875 3124) = true := gap13_31_2_GL0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_31_2_GL0h2_5_pl : PLift (powLoop 5 ((10^21-1)/case13_31.q+1) (gapP2 case13_31 2) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem gap13_31_2_GL0h2_5 : powLoop 5 ((10^21-1)/case13_31.q+1) (gapP2 case13_31 2) 11 1875 3124 4 = true := gap13_31_2_GL0h2_5_pl.down

theorem gap13_31_2_GL0h2_3 : powLoop 5 ((10^21-1)/case13_31.q+1) (gapP2 case13_31 2) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_31_2_GL0h1_4 gap13_31_2_GL0h2_5

theorem gap13_31_2_gtop_1 : powLoop 5 ((10^21-1)/case13_31.q+1) (gapP2 case13_31 2) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_31_2_GL0h1_2 gap13_31_2_GL0h2_3

theorem gap13_31_2 : scanGap case13_31 2 = true := gap13_31_2_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_31_7_pl : PLift (scanGap case13_31 7 = true) := ⟨by decide +kernel⟩
theorem gap13_31_7 : scanGap case13_31 7 = true := gap13_31_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_31_10_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case13_31.q+1) 375 || (gapP2 case13_31 10) 375 624) = true) := ⟨by decide +kernel⟩
theorem gap13_31_10_GL0h1_2 : (Nat.ble ((10^21-1)/case13_31.q+1) 375 || (gapP2 case13_31 10) 375 624) = true := gap13_31_10_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_31_10_GL0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case13_31.q+1) 1875 || (gapP2 case13_31 10) 1875 3124) = true) := ⟨by decide +kernel⟩
theorem gap13_31_10_GL0h1_4 : (Nat.ble ((10^21-1)/case13_31.q+1) 1875 || (gapP2 case13_31 10) 1875 3124) = true := gap13_31_10_GL0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_31_10_GL0h2_5_pl : PLift (powLoop 5 ((10^21-1)/case13_31.q+1) (gapP2 case13_31 10) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem gap13_31_10_GL0h2_5 : powLoop 5 ((10^21-1)/case13_31.q+1) (gapP2 case13_31 10) 11 1875 3124 4 = true := gap13_31_10_GL0h2_5_pl.down

theorem gap13_31_10_GL0h2_3 : powLoop 5 ((10^21-1)/case13_31.q+1) (gapP2 case13_31 10) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_31_10_GL0h1_4 gap13_31_10_GL0h2_5

theorem gap13_31_10_gtop_1 : powLoop 5 ((10^21-1)/case13_31.q+1) (gapP2 case13_31 10) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_31_10_GL0h1_2 gap13_31_10_GL0h2_3

theorem gap13_31_10 : scanGap case13_31 10 = true := gap13_31_10_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_31_11_pl : PLift (scanGap case13_31 11 = true) := ⟨by decide +kernel⟩
theorem gap13_31_11 : scanGap case13_31 11 = true := gap13_31_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_31_12_pl : PLift (scanGap case13_31 12 = true) := ⟨by decide +kernel⟩
theorem gap13_31_12 : scanGap case13_31 12 = true := gap13_31_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_31_27_pl : PLift (scanGap case13_31 27 = true) := ⟨by decide +kernel⟩
theorem gap13_31_27 : scanGap case13_31 27 = true := gap13_31_27_pl.down

theorem scan13_31 : ScanOK case13_31 := ⟨boot13_31, fun z hz => by
  simp only [case13_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap13_31_2
  · exact gap13_31_7
  · exact gap13_31_10
  · exact gap13_31_11
  · exact gap13_31_12
  · exact gap13_31_27
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_37_pl : PLift (Seeded case13_37) := ⟨
  start (g:=35) (k:=102) (n:=55357) (last:=39)
    (L:=[1, 3, 5, 13, 15, 25, 37, 39]) (D:=[65, 75, 111, 125, 185, 195, 325, 375, 481, 555, 925, 975, 1443, 1625, 2405, 2775, 4625, 4875, 7215, 12025, 13875]) (by decide +kernel)⟩
theorem seed13_37 : Seeded case13_37 := seed13_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_37_BL1h1_4_pl : PLift ((Nat.ble ((10^21-1)/case13_37.q+1) 4875 || (bootQ2 case13_37) 4875 8736) = true) := ⟨by decide +kernel⟩
theorem boot13_37_BL1h1_4 : (Nat.ble ((10^21-1)/case13_37.q+1) 4875 || (bootQ2 case13_37) 4875 8736) = true := boot13_37_BL1h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_37_BL1h2_5_pl : PLift (powLoop case13_37.p ((10^21-1)/case13_37.q+1) (bootQ2 case13_37) 29 4875 8736 624 = true) := ⟨by decide +kernel⟩
theorem boot13_37_BL1h2_5 : powLoop case13_37.p ((10^21-1)/case13_37.q+1) (bootQ2 case13_37) 29 4875 8736 624 = true := boot13_37_BL1h2_5_pl.down

theorem boot13_37_BL1_3 : powLoop case13_37.p ((10^21-1)/case13_37.q+1) (bootQ2 case13_37) 30 375 624 624 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_37_BL1h1_4 boot13_37_BL1h2_5

theorem boot13_37_BL0h1_2 : (Nat.ble ((10^21-1)/case13_37.q+1) 375 || (bootP2 case13_37) 375 624) = true := or_right_true boot13_37_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_37_BL0h2_6_pl : PLift (powLoop 5 ((10^21-1)/case13_37.q+1) (bootP2 case13_37) 12 375 624 4 = true) := ⟨by decide +kernel⟩
theorem boot13_37_BL0h2_6 : powLoop 5 ((10^21-1)/case13_37.q+1) (bootP2 case13_37) 12 375 624 4 = true := boot13_37_BL0h2_6_pl.down

theorem boot13_37_btop_1 : powLoop 5 ((10^21-1)/case13_37.q+1) (bootP2 case13_37) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_37_BL0h1_2 boot13_37_BL0h2_6

theorem boot13_37 : scanBoot case13_37 = true := boot13_37_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_37_2_pl : PLift (scanGap case13_37 2 = true) := ⟨by decide +kernel⟩
theorem gap13_37_2 : scanGap case13_37 2 = true := gap13_37_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_37_7_pl : PLift (scanGap case13_37 7 = true) := ⟨by decide +kernel⟩
theorem gap13_37_7 : scanGap case13_37 7 = true := gap13_37_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_37_10_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case13_37.q+1) 375 || (gapP2 case13_37 10) 375 624) = true) := ⟨by decide +kernel⟩
theorem gap13_37_10_GL0h1_2 : (Nat.ble ((10^21-1)/case13_37.q+1) 375 || (gapP2 case13_37 10) 375 624) = true := gap13_37_10_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_37_10_GL0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case13_37.q+1) 1875 || (gapP2 case13_37 10) 1875 3124) = true) := ⟨by decide +kernel⟩
theorem gap13_37_10_GL0h1_4 : (Nat.ble ((10^21-1)/case13_37.q+1) 1875 || (gapP2 case13_37 10) 1875 3124) = true := gap13_37_10_GL0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_37_10_GL0h2_5_pl : PLift (powLoop 5 ((10^21-1)/case13_37.q+1) (gapP2 case13_37 10) 11 1875 3124 4 = true) := ⟨by decide +kernel⟩
theorem gap13_37_10_GL0h2_5 : powLoop 5 ((10^21-1)/case13_37.q+1) (gapP2 case13_37 10) 11 1875 3124 4 = true := gap13_37_10_GL0h2_5_pl.down

theorem gap13_37_10_GL0h2_3 : powLoop 5 ((10^21-1)/case13_37.q+1) (gapP2 case13_37 10) 12 375 624 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_37_10_GL0h1_4 gap13_37_10_GL0h2_5

theorem gap13_37_10_gtop_1 : powLoop 5 ((10^21-1)/case13_37.q+1) (gapP2 case13_37 10) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap13_37_10_GL0h1_2 gap13_37_10_GL0h2_3

theorem gap13_37_10 : scanGap case13_37 10 = true := gap13_37_10_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_37_11_pl : PLift (scanGap case13_37 11 = true) := ⟨by decide +kernel⟩
theorem gap13_37_11 : scanGap case13_37 11 = true := gap13_37_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_37_12_pl : PLift (scanGap case13_37 12 = true) := ⟨by decide +kernel⟩
theorem gap13_37_12 : scanGap case13_37 12 = true := gap13_37_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_37_27_pl : PLift (scanGap case13_37 27 = true) := ⟨by decide +kernel⟩
theorem gap13_37_27 : scanGap case13_37 27 = true := gap13_37_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_37_35_pl : PLift (scanGap case13_37 35 = true) := ⟨by decide +kernel⟩
theorem gap13_37_35 : scanGap case13_37 35 = true := gap13_37_35_pl.down

theorem scan13_37 : ScanOK case13_37 := ⟨boot13_37, fun z hz => by
  simp only [case13_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap13_37_2
  · exact gap13_37_7
  · exact gap13_37_10
  · exact gap13_37_11
  · exact gap13_37_12
  · exact gap13_37_27
  · exact gap13_37_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_41_pl : PLift (Seeded case13_41) := ⟨
  start (g:=51) (k:=155) (n:=60385) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 39, 41, 65]) (D:=[75, 123, 125, 195, 205, 325, 375, 533, 615, 975, 1025, 1599, 1625, 2665, 3075, 4875, 5125, 7995, 13325, 15375]) (by decide +kernel)⟩
theorem seed13_41 : Seeded case13_41 := seed13_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_41_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case13_41.q+1) 375 || (bootP2 case13_41) 375 624) = true) := ⟨by decide +kernel⟩
theorem boot13_41_BL0h1_2 : (Nat.ble ((10^21-1)/case13_41.q+1) 375 || (bootP2 case13_41) 375 624) = true := boot13_41_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_41_BL0h2_3_pl : PLift (powLoop 5 ((10^21-1)/case13_41.q+1) (bootP2 case13_41) 12 375 624 4 = true) := ⟨by decide +kernel⟩
theorem boot13_41_BL0h2_3 : powLoop 5 ((10^21-1)/case13_41.q+1) (bootP2 case13_41) 12 375 624 4 = true := boot13_41_BL0h2_3_pl.down

theorem boot13_41_btop_1 : powLoop 5 ((10^21-1)/case13_41.q+1) (bootP2 case13_41) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_41_BL0h1_2 boot13_41_BL0h2_3

theorem boot13_41 : scanBoot case13_41 = true := boot13_41_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_41_2_pl : PLift (scanGap case13_41 2 = true) := ⟨by decide +kernel⟩
theorem gap13_41_2 : scanGap case13_41 2 = true := gap13_41_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_41_7_pl : PLift (scanGap case13_41 7 = true) := ⟨by decide +kernel⟩
theorem gap13_41_7 : scanGap case13_41 7 = true := gap13_41_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_41_10_pl : PLift (scanGap case13_41 10 = true) := ⟨by decide +kernel⟩
theorem gap13_41_10 : scanGap case13_41 10 = true := gap13_41_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_41_11_pl : PLift (scanGap case13_41 11 = true) := ⟨by decide +kernel⟩
theorem gap13_41_11 : scanGap case13_41 11 = true := gap13_41_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_41_12_pl : PLift (scanGap case13_41 12 = true) := ⟨by decide +kernel⟩
theorem gap13_41_12 : scanGap case13_41 12 = true := gap13_41_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_41_27_pl : PLift (scanGap case13_41 27 = true) := ⟨by decide +kernel⟩
theorem gap13_41_27 : scanGap case13_41 27 = true := gap13_41_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_41_35_pl : PLift (scanGap case13_41 35 = true) := ⟨by decide +kernel⟩
theorem gap13_41_35 : scanGap case13_41 35 = true := gap13_41_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_41_51_pl : PLift (scanGap case13_41 51 = true) := ⟨by decide +kernel⟩
theorem gap13_41_51 : scanGap case13_41 51 = true := gap13_41_51_pl.down

theorem scan13_41 : ScanOK case13_41 := ⟨boot13_41, fun z hz => by
  simp only [case13_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap13_41_2
  · exact gap13_41_7
  · exact gap13_41_10
  · exact gap13_41_11
  · exact gap13_41_12
  · exact gap13_41_27
  · exact gap13_41_35
  · exact gap13_41_51
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_43_pl : PLift (Seeded case13_43) := ⟨
  start (g:=50) (k:=158) (n:=62908) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 39, 43, 65]) (D:=[75, 125, 129, 195, 215, 325, 375, 559, 645, 975, 1075, 1625, 1677, 2795, 3225, 4875, 5375, 8385, 13975, 16125]) (by decide +kernel)⟩
theorem seed13_43 : Seeded case13_43 := seed13_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_43_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case13_43.q+1) 375 || (bootP2 case13_43) 375 624) = true) := ⟨by decide +kernel⟩
theorem boot13_43_BL0h1_2 : (Nat.ble ((10^21-1)/case13_43.q+1) 375 || (bootP2 case13_43) 375 624) = true := boot13_43_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_43_BL0h2_3_pl : PLift (powLoop 5 ((10^21-1)/case13_43.q+1) (bootP2 case13_43) 12 375 624 4 = true) := ⟨by decide +kernel⟩
theorem boot13_43_BL0h2_3 : powLoop 5 ((10^21-1)/case13_43.q+1) (bootP2 case13_43) 12 375 624 4 = true := boot13_43_BL0h2_3_pl.down

theorem boot13_43_btop_1 : powLoop 5 ((10^21-1)/case13_43.q+1) (bootP2 case13_43) 13 75 124 4 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot13_43_BL0h1_2 boot13_43_BL0h2_3

theorem boot13_43 : scanBoot case13_43 = true := boot13_43_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_43_2_pl : PLift (scanGap case13_43 2 = true) := ⟨by decide +kernel⟩
theorem gap13_43_2 : scanGap case13_43 2 = true := gap13_43_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_43_7_pl : PLift (scanGap case13_43 7 = true) := ⟨by decide +kernel⟩
theorem gap13_43_7 : scanGap case13_43 7 = true := gap13_43_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_43_10_pl : PLift (scanGap case13_43 10 = true) := ⟨by decide +kernel⟩
theorem gap13_43_10 : scanGap case13_43 10 = true := gap13_43_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_43_11_pl : PLift (scanGap case13_43 11 = true) := ⟨by decide +kernel⟩
theorem gap13_43_11 : scanGap case13_43 11 = true := gap13_43_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_43_12_pl : PLift (scanGap case13_43 12 = true) := ⟨by decide +kernel⟩
theorem gap13_43_12 : scanGap case13_43 12 = true := gap13_43_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_43_27_pl : PLift (scanGap case13_43 27 = true) := ⟨by decide +kernel⟩
theorem gap13_43_27 : scanGap case13_43 27 = true := gap13_43_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_43_35_pl : PLift (scanGap case13_43 35 = true) := ⟨by decide +kernel⟩
theorem gap13_43_35 : scanGap case13_43 35 = true := gap13_43_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_43_50_pl : PLift (scanGap case13_43 50 = true) := ⟨by decide +kernel⟩
theorem gap13_43_50 : scanGap case13_43 50 = true := gap13_43_50_pl.down

theorem scan13_43 : ScanOK case13_43 := ⟨boot13_43, fun z hz => by
  simp only [case13_43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap13_43_2
  · exact gap13_43_7
  · exact gap13_43_10
  · exact gap13_43_11
  · exact gap13_43_12
  · exact gap13_43_27
  · exact gap13_43_35
  · exact gap13_43_50
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_47_pl : PLift (Seeded case13_47) := ⟨
  start (g:=35) (k:=177) (n:=67967) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 39, 47, 65]) (D:=[75, 125, 141, 195, 235, 325, 375, 611, 705, 975, 1175, 1625, 1833, 3055, 3525, 4875, 5875, 9165, 15275, 17625]) (by decide +kernel)⟩
theorem seed13_47 : Seeded case13_47 := seed13_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_47_pl : PLift (scanBoot case13_47 = true) := ⟨by decide +kernel⟩
theorem boot13_47 : scanBoot case13_47 = true := boot13_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_47_2_pl : PLift (scanGap case13_47 2 = true) := ⟨by decide +kernel⟩
theorem gap13_47_2 : scanGap case13_47 2 = true := gap13_47_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_47_7_pl : PLift (scanGap case13_47 7 = true) := ⟨by decide +kernel⟩
theorem gap13_47_7 : scanGap case13_47 7 = true := gap13_47_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_47_10_pl : PLift (scanGap case13_47 10 = true) := ⟨by decide +kernel⟩
theorem gap13_47_10 : scanGap case13_47 10 = true := gap13_47_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_47_11_pl : PLift (scanGap case13_47 11 = true) := ⟨by decide +kernel⟩
theorem gap13_47_11 : scanGap case13_47 11 = true := gap13_47_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_47_12_pl : PLift (scanGap case13_47 12 = true) := ⟨by decide +kernel⟩
theorem gap13_47_12 : scanGap case13_47 12 = true := gap13_47_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_47_27_pl : PLift (scanGap case13_47 27 = true) := ⟨by decide +kernel⟩
theorem gap13_47_27 : scanGap case13_47 27 = true := gap13_47_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_47_35_pl : PLift (scanGap case13_47 35 = true) := ⟨by decide +kernel⟩
theorem gap13_47_35 : scanGap case13_47 35 = true := gap13_47_35_pl.down

theorem scan13_47 : ScanOK case13_47 := ⟨boot13_47, fun z hz => by
  simp only [case13_47, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap13_47_2
  · exact gap13_47_7
  · exact gap13_47_10
  · exact gap13_47_11
  · exact gap13_47_12
  · exact gap13_47_27
  · exact gap13_47_35
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_53_pl : PLift (Seeded case13_53) := ⟨
  start (g:=51) (k:=167) (n:=75517) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 39, 53, 65]) (D:=[75, 125, 159, 195, 265, 325, 375, 689, 795, 975, 1325, 1625, 2067, 3445, 3975, 4875, 6625, 10335, 17225, 19875]) (by decide +kernel)⟩
theorem seed13_53 : Seeded case13_53 := seed13_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_53_pl : PLift (scanBoot case13_53 = true) := ⟨by decide +kernel⟩
theorem boot13_53 : scanBoot case13_53 = true := boot13_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_53_2_pl : PLift (scanGap case13_53 2 = true) := ⟨by decide +kernel⟩
theorem gap13_53_2 : scanGap case13_53 2 = true := gap13_53_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_53_7_pl : PLift (scanGap case13_53 7 = true) := ⟨by decide +kernel⟩
theorem gap13_53_7 : scanGap case13_53 7 = true := gap13_53_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_53_10_pl : PLift (scanGap case13_53 10 = true) := ⟨by decide +kernel⟩
theorem gap13_53_10 : scanGap case13_53 10 = true := gap13_53_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_53_11_pl : PLift (scanGap case13_53 11 = true) := ⟨by decide +kernel⟩
theorem gap13_53_11 : scanGap case13_53 11 = true := gap13_53_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_53_12_pl : PLift (scanGap case13_53 12 = true) := ⟨by decide +kernel⟩
theorem gap13_53_12 : scanGap case13_53 12 = true := gap13_53_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_53_27_pl : PLift (scanGap case13_53 27 = true) := ⟨by decide +kernel⟩
theorem gap13_53_27 : scanGap case13_53 27 = true := gap13_53_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_53_35_pl : PLift (scanGap case13_53 35 = true) := ⟨by decide +kernel⟩
theorem gap13_53_35 : scanGap case13_53 35 = true := gap13_53_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_53_50_pl : PLift (scanGap case13_53 50 = true) := ⟨by decide +kernel⟩
theorem gap13_53_50 : scanGap case13_53 50 = true := gap13_53_50_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_53_51_pl : PLift (scanGap case13_53 51 = true) := ⟨by decide +kernel⟩
theorem gap13_53_51 : scanGap case13_53 51 = true := gap13_53_51_pl.down

theorem scan13_53 : ScanOK case13_53 := ⟨boot13_53, fun z hz => by
  simp only [case13_53, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap13_53_2
  · exact gap13_53_7
  · exact gap13_53_10
  · exact gap13_53_11
  · exact gap13_53_12
  · exact gap13_53_27
  · exact gap13_53_35
  · exact gap13_53_50
  · exact gap13_53_51
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_59_pl : PLift (Seeded case13_59) := ⟨
  start (g:=51) (k:=173) (n:=83083) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 39, 59, 65]) (D:=[75, 125, 177, 195, 295, 325, 375, 767, 885, 975, 1475, 1625, 2301, 3835, 4425, 4875, 7375, 11505, 19175, 22125]) (by decide +kernel)⟩
theorem seed13_59 : Seeded case13_59 := seed13_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_59_pl : PLift (scanBoot case13_59 = true) := ⟨by decide +kernel⟩
theorem boot13_59 : scanBoot case13_59 = true := boot13_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_59_2_pl : PLift (scanGap case13_59 2 = true) := ⟨by decide +kernel⟩
theorem gap13_59_2 : scanGap case13_59 2 = true := gap13_59_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_59_7_pl : PLift (scanGap case13_59 7 = true) := ⟨by decide +kernel⟩
theorem gap13_59_7 : scanGap case13_59 7 = true := gap13_59_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_59_10_pl : PLift (scanGap case13_59 10 = true) := ⟨by decide +kernel⟩
theorem gap13_59_10 : scanGap case13_59 10 = true := gap13_59_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_59_11_pl : PLift (scanGap case13_59 11 = true) := ⟨by decide +kernel⟩
theorem gap13_59_11 : scanGap case13_59 11 = true := gap13_59_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_59_12_pl : PLift (scanGap case13_59 12 = true) := ⟨by decide +kernel⟩
theorem gap13_59_12 : scanGap case13_59 12 = true := gap13_59_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_59_27_pl : PLift (scanGap case13_59 27 = true) := ⟨by decide +kernel⟩
theorem gap13_59_27 : scanGap case13_59 27 = true := gap13_59_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_59_35_pl : PLift (scanGap case13_59 35 = true) := ⟨by decide +kernel⟩
theorem gap13_59_35 : scanGap case13_59 35 = true := gap13_59_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_59_50_pl : PLift (scanGap case13_59 50 = true) := ⟨by decide +kernel⟩
theorem gap13_59_50 : scanGap case13_59 50 = true := gap13_59_50_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_59_51_pl : PLift (scanGap case13_59 51 = true) := ⟨by decide +kernel⟩
theorem gap13_59_51 : scanGap case13_59 51 = true := gap13_59_51_pl.down

theorem scan13_59 : ScanOK case13_59 := ⟨boot13_59, fun z hz => by
  simp only [case13_59, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap13_59_2
  · exact gap13_59_7
  · exact gap13_59_10
  · exact gap13_59_11
  · exact gap13_59_12
  · exact gap13_59_27
  · exact gap13_59_35
  · exact gap13_59_50
  · exact gap13_59_51
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_61_pl : PLift (Seeded case13_61) := ⟨
  start (g:=51) (k:=175) (n:=85605) (last:=65)
    (L:=[1, 3, 5, 13, 15, 25, 39, 61, 65]) (D:=[75, 125, 183, 195, 305, 325, 375, 793, 915, 975, 1525, 1625, 2379, 3965, 4575, 4875, 7625, 11895, 19825, 22875]) (by decide +kernel)⟩
theorem seed13_61 : Seeded case13_61 := seed13_61_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_61_pl : PLift (scanBoot case13_61 = true) := ⟨by decide +kernel⟩
theorem boot13_61 : scanBoot case13_61 = true := boot13_61_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_61_2_pl : PLift (scanGap case13_61 2 = true) := ⟨by decide +kernel⟩
theorem gap13_61_2 : scanGap case13_61 2 = true := gap13_61_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_61_7_pl : PLift (scanGap case13_61 7 = true) := ⟨by decide +kernel⟩
theorem gap13_61_7 : scanGap case13_61 7 = true := gap13_61_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_61_10_pl : PLift (scanGap case13_61 10 = true) := ⟨by decide +kernel⟩
theorem gap13_61_10 : scanGap case13_61 10 = true := gap13_61_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_61_11_pl : PLift (scanGap case13_61 11 = true) := ⟨by decide +kernel⟩
theorem gap13_61_11 : scanGap case13_61 11 = true := gap13_61_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_61_12_pl : PLift (scanGap case13_61 12 = true) := ⟨by decide +kernel⟩
theorem gap13_61_12 : scanGap case13_61 12 = true := gap13_61_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_61_27_pl : PLift (scanGap case13_61 27 = true) := ⟨by decide +kernel⟩
theorem gap13_61_27 : scanGap case13_61 27 = true := gap13_61_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_61_35_pl : PLift (scanGap case13_61 35 = true) := ⟨by decide +kernel⟩
theorem gap13_61_35 : scanGap case13_61 35 = true := gap13_61_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_61_50_pl : PLift (scanGap case13_61 50 = true) := ⟨by decide +kernel⟩
theorem gap13_61_50 : scanGap case13_61 50 = true := gap13_61_50_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_61_51_pl : PLift (scanGap case13_61 51 = true) := ⟨by decide +kernel⟩
theorem gap13_61_51 : scanGap case13_61 51 = true := gap13_61_51_pl.down

theorem scan13_61 : ScanOK case13_61 := ⟨boot13_61, fun z hz => by
  simp only [case13_61, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap13_61_2
  · exact gap13_61_7
  · exact gap13_61_10
  · exact gap13_61_11
  · exact gap13_61_12
  · exact gap13_61_27
  · exact gap13_61_35
  · exact gap13_61_50
  · exact gap13_61_51
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed13_67_pl : PLift (Seeded case13_67) := ⟨
  start (g:=51) (k:=181) (n:=93171) (last:=67)
    (L:=[1, 3, 5, 13, 15, 25, 39, 65, 67]) (D:=[75, 125, 195, 201, 325, 335, 375, 871, 975, 1005, 1625, 1675, 2613, 4355, 4875, 5025, 8375, 13065, 21775, 25125]) (by decide +kernel)⟩
theorem seed13_67 : Seeded case13_67 := seed13_67_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot13_67_pl : PLift (scanBoot case13_67 = true) := ⟨by decide +kernel⟩
theorem boot13_67 : scanBoot case13_67 = true := boot13_67_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_67_2_pl : PLift (scanGap case13_67 2 = true) := ⟨by decide +kernel⟩
theorem gap13_67_2 : scanGap case13_67 2 = true := gap13_67_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_67_7_pl : PLift (scanGap case13_67 7 = true) := ⟨by decide +kernel⟩
theorem gap13_67_7 : scanGap case13_67 7 = true := gap13_67_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_67_10_pl : PLift (scanGap case13_67 10 = true) := ⟨by decide +kernel⟩
theorem gap13_67_10 : scanGap case13_67 10 = true := gap13_67_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_67_11_pl : PLift (scanGap case13_67 11 = true) := ⟨by decide +kernel⟩
theorem gap13_67_11 : scanGap case13_67 11 = true := gap13_67_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_67_12_pl : PLift (scanGap case13_67 12 = true) := ⟨by decide +kernel⟩
theorem gap13_67_12 : scanGap case13_67 12 = true := gap13_67_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_67_27_pl : PLift (scanGap case13_67 27 = true) := ⟨by decide +kernel⟩
theorem gap13_67_27 : scanGap case13_67 27 = true := gap13_67_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_67_35_pl : PLift (scanGap case13_67 35 = true) := ⟨by decide +kernel⟩
theorem gap13_67_35 : scanGap case13_67 35 = true := gap13_67_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_67_50_pl : PLift (scanGap case13_67 50 = true) := ⟨by decide +kernel⟩
theorem gap13_67_50 : scanGap case13_67 50 = true := gap13_67_50_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap13_67_51_pl : PLift (scanGap case13_67 51 = true) := ⟨by decide +kernel⟩
theorem gap13_67_51 : scanGap case13_67 51 = true := gap13_67_51_pl.down

theorem scan13_67 : ScanOK case13_67 := ⟨boot13_67, fun z hz => by
  simp only [case13_67, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap13_67_2
  · exact gap13_67_7
  · exact gap13_67_10
  · exact gap13_67_11
  · exact gap13_67_12
  · exact gap13_67_27
  · exact gap13_67_35
  · exact gap13_67_50
  · exact gap13_67_51
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed13_17, scan13_17⟩, ⟨⟨seed13_19, scan13_19⟩, ⟨⟨seed13_23, scan13_23⟩, ⟨⟨seed13_29, scan13_29⟩, ⟨⟨seed13_31, scan13_31⟩, ⟨⟨seed13_37, scan13_37⟩, ⟨⟨seed13_41, scan13_41⟩, ⟨⟨seed13_43, scan13_43⟩, ⟨⟨seed13_47, scan13_47⟩, ⟨⟨seed13_53, scan13_53⟩, ⟨⟨seed13_59, scan13_59⟩, ⟨⟨seed13_61, scan13_61⟩, ⟨⟨seed13_67, scan13_67⟩, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem filtered {n : ℕ} (ha : n.Abundant)
    (h : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n) :
    let E : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2*(n:ℤ)
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T, sub, s⟩ := h
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have val : (∑ d ∈ T, (d:ℤ)) = (ArithmeticFunction.sigma 1 n:ℤ) - 2*(n:ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply, ← Nat.cast_sum, s, Nat.cast_sub ab.le]
    push_cast
    rfl
  refine ⟨T, ?_, val⟩
  intro d hd
  refine mem_filter.mpr ⟨sub hd, ?_⟩
  rw [← val]
  exact single_le_sum (fun x _ => Int.natCast_nonneg x) hd

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro b q h3 h5b hv5_lo hv5_hi hn7b hn11b h13b hb hq _hq3 _hcop largest _n bound odd abundant primitive three_n many _E _P _R _G _gap _dvd _pos _emod4 _hno _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q h3 h5b hv5_lo hv5_hi hn7b hn11b h13b hb hq largest bound odd abundant primitive three_n card)
