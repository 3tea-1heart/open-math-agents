import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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

def isTight (C : Case) : Bool :=
  C.gaps.all fun z => decide (z < 2 * (C.q + 2) ∧ z + 1 ∉ C.gaps)

def caseMult (_C : Case) : ℕ := 6

def caseMinM (_C : Case) : ℕ := 1485

def bootstrap (minM mult : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2)))

def scanBoot (C : Case) :=
  let h := 3^3
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 3) fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanBoot1 (C : Case) :=
  let h := 3^3
  let cap := (10^21-1)/(C.q^2)+1
  Nat.ble cap (h*C.p) ||
    powers C.q cap (h*C.p) (powerSum 3 3*C.p + powerSum 3 3) fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanBoot2 (C : Case) :=
  let h := 3^3
  let cap := (10^21-1)/(C.q^2)+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s) 29 (h*C.p) (powerSum 3 3*C.p + powerSum 3 3) (powerSum 3 3)

def scanGap (C : Case) (z : ℕ) :=
  let h := 3^3
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 3) fun m s =>
  powers C.q cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let h := 3^3
  let cap := (10^21-1)/(C.q^2)+1
  Nat.ble cap (h*C.p) ||
    powers C.q cap (h*C.p) (powerSum 3 3*C.p + powerSum 3 3) fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let h := 3^3
  let cap := (10^21-1)/(C.q^2)+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s) 29 (h*C.p) (powerSum 3 3*C.p + powerSum 3 3) (powerSum 3 3)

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

def bootBody (C : Case) (m s : ℕ) : Bool :=
  bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def bootQ (C : Case) (m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/(C.q^2)+1) m s (bootBody C)

def gapBody (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def gapQ (C : Case) (z m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/(C.q^2)+1) m s (gapBody C z)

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
def Case.base (C : Case) := 27*C.p*C.q

def Covers (C : Case) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ C.gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled (C : Case) (m : ℕ) := ∃ n : ℕ, m ≤ 2*n ∧ Covers C m.properDivisors n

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
  lower : 5 ≤ C.p ∧ 11 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 22
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 2*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 2, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (5 ≤ C.p ∧ 11 ≤ C.q) ∧ g ≤ 22 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 2*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 2, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 2*n ∧
  ∀ p ∈ [3,C.p,C.q], bankOK ((L++D).take 10) C.base p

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
  ∀ z : ℕ, B ≤ 2*z → ∃ v : ℕ, v ≤ z/p ∧ z/p-v ∉ C.gaps ∧
    ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬p ∣ d) ∧ ∑ d ∈ T, d = z%p+v*p

private theorem small_reserve {C : Case} {p : ℕ} (hm : Seeded C) (hp : p.Prime)
    (mem : p ∈ [3,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 18*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> nlinarith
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
    (hp : p.Prime) (size : 2*((a+2)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+2 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 2, z/p-(a+1)+i ∉ C.gaps := by
    by_cases h : z/p-(a+1) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+1-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+1-i≤a+1 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+2*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+1-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+1-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+1-i)=z/p-(a+1)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : caseMinM C ≤ B ∧ caseMult C * p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  simp only [caseMinM, caseMult] at size
  by_cases h : 22 < p
  · exact reserve_at (a:=1) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz; omega)
  · exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz; have := hm.lower.2; omega)

private theorem lift {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) : Scaled C (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc 2]; exact Nat.mul_le_mul_right _ le,?_⟩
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

def case5_11 : Case := ⟨5,11,[2, 7, 22]⟩
def casesList := [case5_11]


theorem width {minM mult m s t e b i : ℕ} {xs : Coordinates}
    (hmin : minM ≤ 13365) (hmult : mult ≤ 48)
    (ok : m<220000000000 → bootstrap minM mult i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : minM ≤ m ∧ mult*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : minM ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans ((Nat.mul_le_mul_right t hmult).trans (Nat.mul_le_mul_left 48 t1)))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    have h48 : m < 48 * t := bad.trans_le (Nat.mul_le_mul_right t hmult)
    nlinarith only [slope',h48,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : mult * t ≤ mult * ceiling m (s/(2*m-s)+1+1) 12 := Nat.mul_le_mul_left mult cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 220000000000 ≤ m*11^i) (ok : m<220000000000 → bootstrap (caseMinM C) (caseMult C) i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower.2
    have tlow := ql.trans bt
    have powL : 11≤t^e := (show 11≤t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t,e)::xs) from (show 1<t^e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have hminC : caseMinM C ≤ 13365 := by unfold caseMinM; decide
    have hmultC : caseMult C ≤ 48 := by unfold caseMult; decide
    have w := width hminC hmultC ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 220000000000 ≤ m*t^e*11^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (11^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<220000000000 → bootstrap (caseMinM C) (caseMult C) (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim
def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 12, 2 ≤ r ∧
    a*b*pMin c r ≤ 37037037037037037037 ∧
    27*((a-1)*(b-1)*pDen c r) < 20*(a*b*pNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 2 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : number ((p,i)::(q,j)::xs) ≤ 37037037037037037037)
    (hi : 27*number ((p,i)::(q,j)::xs) < 20*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*number xs) ≤ _ at cap
    rw [← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (pMin_le fit)) cap
  let ys := (p,i)::(q,j)::xs
  have low : (27:ℚ)/20 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 20]; exact hi : 27*number ys < divisorSum ys*20)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans
    (limitingIndex_antitone ap pl))
    (mul_le_mul ((index_le_limitingIndex (e:=j) qp.one_lt).trans (limitingIndex_antitone aq ql))
      (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg aq))
    (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs)) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [← mul_assoc, pCeil_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(b-1)*↑(pDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0<a-1) (by omega : 0<b-1)) (pDen_pos ac xs.length)
  have ub : (27:ℚ)/20 < (↑a*↑b*↑(pNum c xs.length))/(↑(a-1)*↑(b-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (20:ℚ)] at ub
  exact_mod_cast ub

theorem chooseCase {p' q' : ℕ} (hcond : p' = 5) (hq_eq : q' = 11) :
    ∃ C ∈ casesList, p' = C.p ∧ q' = C.q :=
  ⟨case5_11, List.mem_cons_self, hcond, hq_eq⟩

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega
theorem cofactor_facts {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : n.factorization 3 = 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    n = 3^(n.factorization 3)*number xs ∧
    0 < number xs ∧ number xs ≤ 37037037037037037037 ∧ 27*number xs < 20*divisorSum xs ∧
    (∑ d ∈ n.divisors,d) = powerSum 3 (n.factorization 3)*divisorSum xs ∧
    4*((∑ d ∈ n.divisors,d) - 2*n) ≤ n := by
  let a := n.factorization 3
  have a9 : a = 3 := hexp
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
  have validPrev : PrimeCoordinates ((3,a-1)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=3^a*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=powerSum 3 a*divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 a*divisorSum xs=(∑ d∈(3^a*number xs).divisors,d) at h
    rw [←nEq] at h
    exact h.symm
  have abundant : 2*(3^a*number xs)<powerSum 3 a*divisorSum xs := by
    have h := (Nat.abundant_iff_sum_divisors).mp ha
    rwa [sigmaEq,nEq] at h
  have powRel : 3^a=3*3^(a-1) := by
    rw [←pow_succ']
    congr 1
    omega
  let d := number ((3,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=3*d := by
    rw [nEq,powRel]
    dsimp [d,number_cons]
    ring
  have proper : d∈n.properDivisors := by
    rw [Nat.mem_properDivisors,nPrev]
    exact ⟨dvd_mul_left d 3,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change powerSum 3 (a-1)*divisorSum xs<2*(3^(a-1)*number xs) at deficient
  have g := powerSum_three a
  have gp := powerSum_three (a-1)
  rw [show a-1+1=a by omega] at gp
  rw [pow_succ] at g
  rw [powRel] at gp
  have low : 27*number xs<20*divisorSum xs := by
    rw [a9] at abundant
    rw [show powerSum 3 3 = 40 by decide, show 3^3 = 27 by decide] at abundant
    omega
  have powCap : 27 ≤ 3^a := by rw [a9]; decide
  have mBound := Nat.mul_le_mul_right (number xs) powCap
  rw [←nEq] at mBound
  have small : divisorSum xs < 2*number xs := by
    apply (deficient_iff_divisorSum_lt validTail).mp
    apply hprim
    rw [Nat.mem_properDivisors,nEq]
    exact ⟨dvd_mul_left ..,by omega⟩
  refine ⟨nEq,mp,by norm_num at hn; omega,low,sigmaEq,?_⟩
  have ex : powerSum 3 a * divisorSum xs < 2*n+divisorSum xs := by
    have e : powerSum 3 a = 3*powerSum 3 (a-1)+1 := by
      rw [← powerSum_succ_mul,show a-1+1=a by omega]
    rw [e,nEq,powRel]
    nlinarith
  rw [sigmaEq]
  omega

theorem first_lift {C : Case} {a i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (a5 : 3≤a) (ip : 0 < i) (jp : 0 < j) : Scaled C (3^a*C.p^i*C.q^j) := by
  have bp : 0<C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have sf := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 3)
    (small_reserve hm (by decide) (by simp)) (a-3)
  have sp := lift_powers (dvd_mul_right C.base (3^(a-3))) (Nat.mul_pos bp (by positivity)) sf pp
    (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (3^(a-3))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by simp)) (j-1)
  have e3 : 3^a=27*3^(a-3) := by
    rw [show (27:ℕ)=3^3 by decide,←pow_add,show 3+(a-3)=a by omega]
  have ep : C.p^i=C.p*C.p^(i-1) := by rw [←pow_succ',show i-1+1=i by omega]
  have eq : C.q^j=C.q*C.q^(j-1) := by rw [←pow_succ',show j-1+1=j by omega]
  rw [e3,ep,eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {i j : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (ip : 0 < i) (jp : 0 < j)
    (lt : 3^3*C.p^i*C.q^j*C.q^2 < 10^21) :
    let m := 3^3*C.p^i*C.q^j
    let s := powerSum 3 3*powerSum C.p i*powerSum C.q j
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 2 (C.q+2) m s = true := by
  obtain ⟨pl,ql⟩ := hm.lower
  have qpow : 0<C.q^2 := by positivity
  have cap : (10^21-1)/C.q^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.q^2);omega
  have small : 3^3*C.p^i*C.q^j < (10^21-1)/C.q^2+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have qpos : 0<C.q^j := by positivity
  have ppos : 0<C.p^i := by positivity
  have b₁ := powers_sound pl ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) ok.1
  have b₂ := powers_sound (by omega) jp (by positivity) cap small b₁
  refine ⟨b₂,?_⟩
  intro z hz mod4 dvd
  have g₁ := powers_sound pl ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) (ok.2 z hz)
  have x := powers_sound (by omega) jp (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (ll : 2≤xs.length+1) (lu : xs.length+1 ≤ 12) (zp : 0<z) (odd : Odd (3^3*C.p^i*C.q^j*number ((t,e)::xs))) :
    let m := 3^3*C.p^i*C.q^j
    let s := powerSum 3 3*powerSum C.p i*powerSum C.q j
    let n := m*number ((t,e)::xs)
    n<10^21 → (∀ d∈n.properDivisors,d.Deficient) → s*divisorSum ((t,e)::xs)=2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl,ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m];positivity
  have inv : Prefix (C.q+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td
        have := Nat.eq_one_of_dvd_one td;omega
    have h₃ := h.extend (j:=3) le_rfl Nat.prime_three
    simpa only [one_mul] using
      ((h₃.extend (j:=i) pl pp).extend (j:=j) pq qp)
  have cap : m*C.q^2<10^21 := by
    have lb := fit.1
    have pc : C.q^2 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.q≤t) 2).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 2≤xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK ip jp cap
  have init := first_lift (a:=3) hm pp qp (by omega) ip jp
  have enough : 220000000000 ≤ m*11^8 := by
    have v : 27 ≤ 3^3 := by decide
    have h : 1485 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul v (pl.trans (Nat.le_self_pow ip.ne' _)))
      (ql.trans (Nat.le_self_pow jp.ne' _))
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u,uh,cov⟩ := scale_tail hm init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 2*u := uh;omega)
  intro gap
  have sz : z < s := by
    have p1 : 27≤powerSum 3 3 := (by decide : 27 ≤ 3^3).trans (pow_le_sum _ _)
    have p2 := Nat.mul_le_mul p1 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (powerSum 3 3*powerSum C.p i) (sPos qp.pos j)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [←mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z%4=2 := by
    intro h
    obtain ⟨v,hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u,hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) ll (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {n p q t i j e : ℕ} {xs : Coordinates} (aeq : n.factorization 3 = 3)
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,n.factorization 3)::(p,i)::(q,j)::(t,e)::xs)
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (hcond : p = 5) (hq_eq : q = 11) (rep : LastSingle ((t,e)::xs))
    (len : 2 ≤ xs.length+1) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  obtain ⟨ne,positive,cap,high,sv,half⟩ := cofactor_facts hn odd ha prim aeq coords
  have lu : xs.length+1 < 12 := by
    by_contra! bad
    have fit11 : TailFits 11 ((q,j)::(t,e)::xs) := ⟨by omega, fit.2.2.2.2.2.2⟩
    have hp5 : 5 ≤ p ^ i := fit.1.trans (Nat.le_self_pow fit.2.2.2.2.1.ne' p)
    have ub : 5 * pMin 11 ((q,j)::(t,e)::xs).length ≤ number ((p,i)::(q,j)::(t,e)::xs) :=
      Nat.mul_le_mul hp5 (pMin_le fit11)
    have ld : 13≤((q,j)::(t,e)::xs).length := by simp only [List.length_cons];omega
    have h := (Nat.mul_le_mul_left 5 (pMin_mono_length (by decide : 1≤11) ld)).trans (ub.trans cap)
    exact (by decide +kernel : ¬ 5 * pMin 11 13≤37037037037037037037) h
  obtain ⟨pl,_,pp,_,ip,pq,_,qp,_,jp,tl⟩ := fit
  have poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c := by
    intro d f g hd hf hg dp fq gt
    exact window (xs:=(t,e)::xs) pp qp ip jp len lu positive cap high hd hf hg dp fq
      ⟨gt.trans tl.1,tl.2⟩
  have _ := poss
  obtain ⟨C,mem,rfl,rfl⟩ := chooseCase hcond hq_eq
  obtain ⟨hm,hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors,d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0<z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors,d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n=3^3*C.p^i*C.q^j*number ((t,e)::xs) := by
    rw [aeq] at ne; simpa only [number_cons,mul_assoc] using ne
  have r := apply_case hm hc pp qp pq ip jp tl rep len (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv,aeq];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 3) (h5b : 5 ∣ b) (hn7b : ¬ 7 ∣ b) (h11b : 11 ∣ b)
    (bound : b*q<10^21) (odd : Odd (b*q))
    (abundant : (b*q).Abundant)
    (primitive : ∀ d∈(b*q).properDivisors,d.Deficient)
    (many : 4<(b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  let n := b*q
  change 4<n.primeFactors.card at many
  have np : 0<n := abundant.pos
  have bp : b≠0 := by omega
  have threeb : 3∣b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have three : 3∣n := dvd_mul_of_dvd_left threeb _
  have q3 : 3<q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeb,bp⟩)
  obtain ⟨xs,coords,hfive⟩ := primeCoordinates_three odd three
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q∣b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq,h,bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no,hq.factorization]
    simp
  have qmem : (q,n.factorization q)∈xs := by
    have h : (q,n.factorization q)∈primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr factorQ.ge,np.ne'⟩,rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h|h
    · have := congrArg Prod.fst h; change q=3 at this; linarith
    · exact h
  have xmax : ∀ x∈xs,x.1≤q := by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h|h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime,h,bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1<y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have single := lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1,primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4≤xs.length := by
    have h := primeCoordinates_length n
    rw [coords,List.length_cons] at h
    omega
  have aeq : n.factorization 3 = 3 := by
    dsimp [n]
    rw [Nat.factorization_mul bp hq.ne_zero,hq.factorization]
    simpa [q3.ne,q3.ne'] using exp3
  obtain _|⟨⟨p,i⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨v,l⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨t,e⟩,ys⟩ := xs
  · simp at len
  have hp_eq : p = 5 := by
    have h5n : 5 ∣ n := dvd_mul_of_dvd_left h5b _
    have h5mem : (5, n.factorization 5) ∈ (p, i) :: (v, l) :: (t, e) :: ys := by
      have h : (5, n.factorization 5) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h5n, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · exact h
    rcases List.mem_cons.mp h5mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hp5 : 5 ≤ p := tail.1
      have hlt : p < 5 := (List.pairwise_cons.mp sorted).1 _ h
      omega
  have hvpr : v.Prime := tail.2.2.2.2.2.2.2.1
  have hvp_lt : p < v := by have := tail.2.2.2.2.2.1; linarith
  have hvt_lt : v < t := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 (t, e) List.mem_cons_self
  have htq : t ≤ q := xmax (t, e) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hvb : v ∣ b := by
    have hvmem : (v, l) ∈ primeCoordinates n := by
      rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hvn : v ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hvmem).1
    rcases hvpr.dvd_mul.mp hvn with h | h
    · exact h
    · have := (Nat.prime_dvd_prime_iff_eq hvpr hq).mp h; linarith
  have hv_ne7 : v ≠ 7 := fun h => hn7b (h ▸ hvb)
  have hv_eq : v = 11 := by
    have hvn : 11 ∣ n := dvd_mul_of_dvd_left h11b _
    have hvmem : (11, n.factorization 11) ∈ (v, l) :: (t, e) :: ys := by
      have h : (11, n.factorization 11) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hvn, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change 11 = p at this; linarith
        · exact h
    rcases List.mem_cons.mp hvmem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : v < 11 := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ h
      have hvodd : Odd v := tail.2.2.2.2.2.2.2.2.1
      obtain ⟨k, hk⟩ := hvodd
      have : v ≠ 9 := fun h => by subst h; exact absurd hvpr (by decide)
      clear h5b h11b; omega
  exact select_case certificate aeq bound odd abundant primitive coords tail hp_eq hv_eq single (by simp only [List.length_cons] at len; omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed5_11_pl : PLift (Seeded case5_11) := ⟨
  start (g:=22) (k:=81) (n:=877) (last:=33)
    (L:=[1, 3, 5, 9, 11, 15, 27, 33]) (D:=[45, 55, 99, 135, 165, 297]) (by decide +kernel)⟩
theorem seed5_11 : Seeded case5_11 := seed5_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_6_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 12 13 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_6 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 12 13 = true := boot5_11_bo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_11_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 109 39 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_11 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 109 39 = true := boot5_11_bo_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_12_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 3 257 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_12 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 3 257 = true := boot5_11_bo_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_13_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 4 263 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_13 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 4 263 = true := boot5_11_bo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_14_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 5 271 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_14 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 5 271 = true := boot5_11_bo_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_15_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 13 281 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_15 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 13 281 = true := boot5_11_bo_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_16_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 15 307 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_16 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 15 307 = true := boot5_11_bo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_17_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 15 337 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_17 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 15 337 = true := boot5_11_bo_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_18_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 17 367 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_18 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 17 367 = true := boot5_11_bo_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_19_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 24 401 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_19 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 24 401 = true := boot5_11_bo_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_20_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 30 449 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_20 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 30 449 = true := boot5_11_bo_20_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_21_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 45 509 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_21 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 45 509 = true := boot5_11_bo_21_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_22_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 46 599 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_22 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 46 599 = true := boot5_11_bo_22_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_23_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 83 691 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_23 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 83 691 = true := boot5_11_bo_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_24_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 184 857 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_24 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 184 857 = true := boot5_11_bo_24_pl.down

theorem boot5_11_bc_25 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 112 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_11 boot5_11_bo_12

theorem boot5_11_bc_26 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 116 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_25 boot5_11_bo_13

theorem boot5_11_bc_27 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 121 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_26 boot5_11_bo_14

theorem boot5_11_bc_28 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 134 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_27 boot5_11_bo_15

theorem boot5_11_bc_29 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 149 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_28 boot5_11_bo_16

theorem boot5_11_bc_30 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 164 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_29 boot5_11_bo_17

theorem boot5_11_bc_31 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 181 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_30 boot5_11_bo_18

theorem boot5_11_bc_32 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 205 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_31 boot5_11_bo_19

theorem boot5_11_bc_33 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 235 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_32 boot5_11_bo_20

theorem boot5_11_bc_34 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 280 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_33 boot5_11_bo_21

theorem boot5_11_bc_35 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 326 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_34 boot5_11_bo_22

theorem boot5_11_bc_36 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 409 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_35 boot5_11_bo_23

theorem boot5_11_bc_37 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 54945 109440) 593 39 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_36 boot5_11_bo_24

theorem boot5_11_bt_10 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (37+2) 54945 109440 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_37

theorem boot5_11_bh1_9 : (Nat.ble 220000000000 54945 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (37+2) 54945 109440) = true := or_right_true boot5_11_bt_10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_38_pl : PLift (powLoop 37 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (37+2)) 29 54945 109440 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_38 : powLoop 37 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (37+2)) 29 54945 109440 2880 = true := boot5_11_bh2_38_pl.down

theorem boot5_11_bp37_8 : powLoop 37 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (37+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_9 boot5_11_bh2_38

theorem boot5_11_bo_7 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 37 = true := testOdd_one (or_right_true boot5_11_bp37_8)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_39_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 39 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_39 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 39 = true := boot5_11_bo_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_44_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 54 43 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_44 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 54 43 = true := boot5_11_bo_44_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_49_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 153 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_49 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 153 = true := boot5_11_bo_49_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_50_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 2553 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_50 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 2553 = true := boot5_11_bo_50_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_51_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 4953 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_51 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 4953 = true := boot5_11_bo_51_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_52_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 7353 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_52 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 7353 = true := boot5_11_bo_52_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_53_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 9753 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_53 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 9753 = true := boot5_11_bo_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_54_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 12153 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_54 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 12153 = true := boot5_11_bo_54_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_55_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 14553 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_55 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 14553 = true := boot5_11_bo_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_56_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 16953 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_56 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 16953 = true := boot5_11_bo_56_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_57_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 19353 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_57 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1200 19353 = true := boot5_11_bo_57_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_58_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1089 21753 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_58 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 1089 21753 = true := boot5_11_bo_58_pl.down

theorem boot5_11_bc_59 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 2400 153 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_49 boot5_11_bo_50

theorem boot5_11_bc_60 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 3600 153 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_59 boot5_11_bo_51

theorem boot5_11_bc_61 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 4800 153 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_60 boot5_11_bo_52

theorem boot5_11_bc_62 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 6000 153 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_61 boot5_11_bo_53

theorem boot5_11_bc_63 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 7200 153 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_62 boot5_11_bo_54

theorem boot5_11_bc_64 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 8400 153 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_63 boot5_11_bo_55

theorem boot5_11_bc_65 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 9600 153 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_64 boot5_11_bo_56

theorem boot5_11_bc_66 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 10800 153 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_65 boot5_11_bo_57

theorem boot5_11_bc_67 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 9193635 18385920) 11889 153 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_66 boot5_11_bo_58

theorem boot5_11_bt_48 : bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (151+2) 9193635 18385920 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_67

theorem boot5_11_bh1_47 : (Nat.ble 220000000000 9193635 || bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (151+2) 9193635 18385920) = true := or_right_true boot5_11_bt_48

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_68_pl : PLift (powLoop 151 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (151+2)) 29 9193635 18385920 120960 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_68 : powLoop 151 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (151+2)) 29 9193635 18385920 120960 = true := boot5_11_bh2_68_pl.down

theorem boot5_11_bp151_46 : powLoop 151 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (151+2)) 30 60885 120960 120960 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_47 boot5_11_bh2_68

theorem boot5_11_bo_45 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 1 151 = true := testOdd_one (or_right_true boot5_11_bp151_46)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_69_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 7 153 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_69 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 7 153 = true := boot5_11_bo_69_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_70_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 12 167 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_70 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 12 167 = true := boot5_11_bo_70_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_71_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 19 191 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_71 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 19 191 = true := boot5_11_bo_71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_72_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 32 229 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_72 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 32 229 = true := boot5_11_bo_72_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_73_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 64 293 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_73 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 64 293 = true := boot5_11_bo_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_74_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 167 421 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_74 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 167 421 = true := boot5_11_bo_74_pl.down

theorem boot5_11_bc_75 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 55 43 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_44 boot5_11_bo_45

theorem boot5_11_bc_76 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 62 43 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_75 boot5_11_bo_69

theorem boot5_11_bc_77 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 74 43 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_76 boot5_11_bo_70

theorem boot5_11_bc_78 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 93 43 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_77 boot5_11_bo_71

theorem boot5_11_bc_79 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 125 43 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_78 boot5_11_bo_72

theorem boot5_11_bc_80 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 189 43 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_79 boot5_11_bo_73

theorem boot5_11_bc_81 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 60885 120960) 356 43 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_80 boot5_11_bo_74

theorem boot5_11_bt_43 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (41+2) 60885 120960 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_81

theorem boot5_11_bh1_42 : (Nat.ble 220000000000 60885 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (41+2) 60885 120960) = true := or_right_true boot5_11_bt_43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_82_pl : PLift (powLoop 41 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (41+2)) 29 60885 120960 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_82 : powLoop 41 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (41+2)) 29 60885 120960 2880 = true := boot5_11_bh2_82_pl.down

theorem boot5_11_bp41_41 : powLoop 41 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (41+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_42 boot5_11_bh2_82

theorem boot5_11_bo_40 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 41 = true := testOdd_one (or_right_true boot5_11_bp41_41)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_87_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 46 45 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_87 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 46 45 = true := boot5_11_bo_87_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_88_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 7 137 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_88 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 7 137 = true := boot5_11_bo_88_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_89_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 20 151 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_89 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 20 151 = true := boot5_11_bo_89_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_90_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 39 191 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_90 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 39 191 = true := boot5_11_bo_90_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_91_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 85 269 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_91 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 85 269 = true := boot5_11_bo_91_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_92_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 106 439 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_92 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 106 439 = true := boot5_11_bo_92_pl.down

theorem boot5_11_bc_93 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 53 45 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_87 boot5_11_bo_88

theorem boot5_11_bc_94 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 73 45 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_93 boot5_11_bo_89

theorem boot5_11_bc_95 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 112 45 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_94 boot5_11_bo_90

theorem boot5_11_bc_96 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 197 45 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_95 boot5_11_bo_91

theorem boot5_11_bc_97 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 63855 126720) 303 45 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_96 boot5_11_bo_92

theorem boot5_11_bt_86 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (43+2) 63855 126720 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_97

theorem boot5_11_bh1_85 : (Nat.ble 220000000000 63855 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (43+2) 63855 126720) = true := or_right_true boot5_11_bt_86

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_98_pl : PLift (powLoop 43 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (43+2)) 29 63855 126720 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_98 : powLoop 43 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (43+2)) 29 63855 126720 2880 = true := boot5_11_bh2_98_pl.down

theorem boot5_11_bp43_84 : powLoop 43 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (43+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_85 boot5_11_bh2_98

theorem boot5_11_bo_83 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 43 = true := testOdd_one (or_right_true boot5_11_bp43_84)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_99_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 45 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_99 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 45 = true := boot5_11_bo_99_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_104_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 27 49 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_104 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 27 49 = true := boot5_11_bo_104_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_109_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 105 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_109 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 105 = true := boot5_11_bo_109_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_110_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 2505 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_110 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 2505 = true := boot5_11_bo_110_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_111_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 4905 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_111 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 4905 = true := boot5_11_bo_111_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_112_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 7305 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_112 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 7305 = true := boot5_11_bo_112_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_113_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 9705 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_113 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 9705 = true := boot5_11_bo_113_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_114_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 12105 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_114 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 12105 = true := boot5_11_bo_114_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_115_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 14505 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_115 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 14505 = true := boot5_11_bo_115_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_116_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 16905 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_116 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 16905 = true := boot5_11_bo_116_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_117_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 19305 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_117 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 19305 = true := boot5_11_bo_117_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_118_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 21705 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_118 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 21705 = true := boot5_11_bo_118_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_119_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 24105 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_119 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 24105 = true := boot5_11_bo_119_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_120_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 26505 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_120 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 1200 26505 = true := boot5_11_bo_120_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_121_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 849 28905 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_121 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 849 28905 = true := boot5_11_bo_121_pl.down

theorem boot5_11_bc_122 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 2400 105 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_109 boot5_11_bo_110

theorem boot5_11_bc_123 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 3600 105 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_122 boot5_11_bo_111

theorem boot5_11_bc_124 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 4800 105 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_123 boot5_11_bo_112

theorem boot5_11_bc_125 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 6000 105 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_124 boot5_11_bo_113

theorem boot5_11_bc_126 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 7200 105 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_125 boot5_11_bo_114

theorem boot5_11_bc_127 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 8400 105 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_126 boot5_11_bo_115

theorem boot5_11_bc_128 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 9600 105 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_127 boot5_11_bo_116

theorem boot5_11_bc_129 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 10800 105 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_128 boot5_11_bo_117

theorem boot5_11_bc_130 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 12000 105 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_129 boot5_11_bo_118

theorem boot5_11_bc_131 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 13200 105 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_130 boot5_11_bo_119

theorem boot5_11_bc_132 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 14400 105 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_131 boot5_11_bo_120

theorem boot5_11_bc_133 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 7188885 14376960) 15249 105 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_132 boot5_11_bo_121

theorem boot5_11_bt_108 : bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (103+2) 7188885 14376960 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_133

theorem boot5_11_bh1_107 : (Nat.ble 220000000000 7188885 || bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (103+2) 7188885 14376960) = true := or_right_true boot5_11_bt_108

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_134_pl : PLift (powLoop 103 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (103+2)) 29 7188885 14376960 138240 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_134 : powLoop 103 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (103+2)) 29 7188885 14376960 138240 = true := boot5_11_bh2_134_pl.down

theorem boot5_11_bp103_106 : powLoop 103 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (103+2)) 30 69795 138240 138240 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_107 boot5_11_bh2_134

theorem boot5_11_bo_105 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 1 103 = true := testOdd_one (or_right_true boot5_11_bp103_106)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_135_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 4 105 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_135 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 4 105 = true := boot5_11_bo_135_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_136_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 25 113 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_136 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 25 113 = true := boot5_11_bo_136_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_137_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 60 163 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_137 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 60 163 = true := boot5_11_bo_137_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_138_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 119 283 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_138 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 119 283 = true := boot5_11_bo_138_pl.down

theorem boot5_11_bc_139 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 28 49 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_104 boot5_11_bo_105

theorem boot5_11_bc_140 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 32 49 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_139 boot5_11_bo_135

theorem boot5_11_bc_141 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 57 49 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_140 boot5_11_bo_136

theorem boot5_11_bc_142 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 117 49 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_141 boot5_11_bo_137

theorem boot5_11_bc_143 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 69795 138240) 236 49 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_142 boot5_11_bo_138

theorem boot5_11_bt_103 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (47+2) 69795 138240 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_143

theorem boot5_11_bh1_102 : (Nat.ble 220000000000 69795 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (47+2) 69795 138240) = true := or_right_true boot5_11_bt_103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_144_pl : PLift (powLoop 47 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (47+2)) 29 69795 138240 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_144 : powLoop 47 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (47+2)) 29 69795 138240 2880 = true := boot5_11_bh2_144_pl.down

theorem boot5_11_bp47_101 : powLoop 47 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (47+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_102 boot5_11_bh2_144

theorem boot5_11_bo_100 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 47 = true := testOdd_one (or_right_true boot5_11_bp47_101)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_149_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 72765 144000) 26 51 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_149 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 72765 144000) 26 51 = true := boot5_11_bo_149_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_150_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 72765 144000) 14 103 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_150 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 72765 144000) 14 103 = true := boot5_11_bo_150_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_151_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 72765 144000) 51 131 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_151 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 72765 144000) 51 131 = true := boot5_11_bo_151_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_152_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 72765 144000) 172 233 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_152 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 72765 144000) 172 233 = true := boot5_11_bo_152_pl.down

theorem boot5_11_bc_153 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 72765 144000) 40 51 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_149 boot5_11_bo_150

theorem boot5_11_bc_154 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 72765 144000) 91 51 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_153 boot5_11_bo_151

theorem boot5_11_bc_155 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 72765 144000) 263 51 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_154 boot5_11_bo_152

theorem boot5_11_bt_148 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (49+2) 72765 144000 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_155

theorem boot5_11_bh1_147 : (Nat.ble 220000000000 72765 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (49+2) 72765 144000) = true := or_right_true boot5_11_bt_148

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_156_pl : PLift (powLoop 49 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (49+2)) 29 72765 144000 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_156 : powLoop 49 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (49+2)) 29 72765 144000 2880 = true := boot5_11_bh2_156_pl.down

theorem boot5_11_bp49_146 : powLoop 49 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (49+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_147 boot5_11_bh2_156

theorem boot5_11_bo_145 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 49 = true := testOdd_one (or_right_true boot5_11_bp49_146)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_157_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 51 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_157 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 51 = true := boot5_11_bo_157_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_162_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 14 55 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_162 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 14 55 = true := boot5_11_bo_162_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_167_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 85 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_167 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 85 = true := boot5_11_bo_167_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_168_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 2485 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_168 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 2485 = true := boot5_11_bo_168_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_169_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 4885 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_169 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 4885 = true := boot5_11_bo_169_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_170_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 7285 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_170 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 7285 = true := boot5_11_bo_170_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_171_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 9685 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_171 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 9685 = true := boot5_11_bo_171_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_172_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 12085 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_172 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 12085 = true := boot5_11_bo_172_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_173_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 14485 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_173 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 14485 = true := boot5_11_bo_173_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_174_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 16885 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_174 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 16885 = true := boot5_11_bo_174_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_175_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 19285 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_175 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 19285 = true := boot5_11_bo_175_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_176_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 21685 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_176 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 21685 = true := boot5_11_bo_176_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_177_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 24085 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_177 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 24085 = true := boot5_11_bo_177_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_178_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 26485 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_178 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 1200 26485 = true := boot5_11_bo_178_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_179_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 75 28885 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_179 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 75 28885 = true := boot5_11_bo_179_pl.down

theorem boot5_11_bc_180 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 2400 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_167 boot5_11_bo_168

theorem boot5_11_bc_181 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 3600 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_180 boot5_11_bo_169

theorem boot5_11_bc_182 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 4800 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_181 boot5_11_bo_170

theorem boot5_11_bc_183 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 6000 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_182 boot5_11_bo_171

theorem boot5_11_bc_184 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 7200 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_183 boot5_11_bo_172

theorem boot5_11_bc_185 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 8400 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_184 boot5_11_bo_173

theorem boot5_11_bc_186 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 9600 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_185 boot5_11_bo_174

theorem boot5_11_bc_187 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 10800 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_186 boot5_11_bo_175

theorem boot5_11_bc_188 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 12000 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_187 boot5_11_bo_176

theorem boot5_11_bc_189 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 13200 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_188 boot5_11_bo_177

theorem boot5_11_bc_190 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 14400 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_189 boot5_11_bo_178

theorem boot5_11_bc_191 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 5 6532515 13063680) 14475 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_190 boot5_11_bo_179

theorem boot5_11_bt_166 : bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (83+2) 6532515 13063680 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_191

theorem boot5_11_bh1_165 : (Nat.ble 220000000000 6532515 || bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (83+2) 6532515 13063680) = true := or_right_true boot5_11_bt_166

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_192_pl : PLift (powLoop 83 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (83+2)) 29 6532515 13063680 155520 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_192 : powLoop 83 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (83+2)) 29 6532515 13063680 155520 = true := boot5_11_bh2_192_pl.down

theorem boot5_11_bp83_164 : powLoop 83 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 6 (83+2)) 30 78705 155520 155520 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_165 boot5_11_bh2_192

theorem boot5_11_bo_163 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 1 83 = true := testOdd_one (or_right_true boot5_11_bp83_164)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_193_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 11 85 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_193 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 11 85 = true := boot5_11_bo_193_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_194_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 52 107 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_194 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 52 107 = true := boot5_11_bo_194_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_195_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 147 211 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_195 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 147 211 = true := boot5_11_bo_195_pl.down

theorem boot5_11_bc_196 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 15 55 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_162 boot5_11_bo_163

theorem boot5_11_bc_197 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 26 55 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_196 boot5_11_bo_193

theorem boot5_11_bc_198 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 78 55 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_197 boot5_11_bo_194

theorem boot5_11_bc_199 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 78705 155520) 225 55 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_198 boot5_11_bo_195

theorem boot5_11_bt_161 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (53+2) 78705 155520 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_199

theorem boot5_11_bh1_160 : (Nat.ble 220000000000 78705 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (53+2) 78705 155520) = true := or_right_true boot5_11_bt_161

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_200_pl : PLift (powLoop 53 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (53+2)) 29 78705 155520 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_200 : powLoop 53 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (53+2)) 29 78705 155520 2880 = true := boot5_11_bh2_200_pl.down

theorem boot5_11_bp53_159 : powLoop 53 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (53+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_160 boot5_11_bh2_200

theorem boot5_11_bo_158 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 53 = true := testOdd_one (or_right_true boot5_11_bp53_159)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_201_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 2 55 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_201 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 2 55 = true := boot5_11_bo_201_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_206_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 87615 172800) 9 61 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_206 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 87615 172800) 9 61 = true := boot5_11_bo_206_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_207_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 87615 172800) 17 79 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_207 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 87615 172800) 17 79 = true := boot5_11_bo_207_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_208_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 87615 172800) 99 113 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_208 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 87615 172800) 99 113 = true := boot5_11_bo_208_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_209_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 87615 172800) 64 311 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_209 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 87615 172800) 64 311 = true := boot5_11_bo_209_pl.down

theorem boot5_11_bc_210 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 87615 172800) 26 61 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_206 boot5_11_bo_207

theorem boot5_11_bc_211 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 87615 172800) 125 61 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_210 boot5_11_bo_208

theorem boot5_11_bc_212 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 87615 172800) 189 61 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_211 boot5_11_bo_209

theorem boot5_11_bt_205 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (59+2) 87615 172800 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_212

theorem boot5_11_bh1_204 : (Nat.ble 220000000000 87615 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (59+2) 87615 172800) = true := or_right_true boot5_11_bt_205

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_213_pl : PLift (powLoop 59 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (59+2)) 29 87615 172800 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_213 : powLoop 59 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (59+2)) 29 87615 172800 2880 = true := boot5_11_bh2_213_pl.down

theorem boot5_11_bp59_203 : powLoop 59 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (59+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_204 boot5_11_bh2_213

theorem boot5_11_bo_202 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 59 = true := testOdd_one (or_right_true boot5_11_bp59_203)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_218_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 90585 178560) 8 63 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_218 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 90585 178560) 8 63 = true := boot5_11_bo_218_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_219_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 90585 178560) 26 79 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_219 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 90585 178560) 26 79 = true := boot5_11_bo_219_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_220_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 90585 178560) 145 131 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_220 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 90585 178560) 145 131 = true := boot5_11_bo_220_pl.down

theorem boot5_11_bc_221 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 90585 178560) 34 63 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_218 boot5_11_bo_219

theorem boot5_11_bc_222 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 90585 178560) 179 63 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_221 boot5_11_bo_220

theorem boot5_11_bt_217 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (61+2) 90585 178560 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_222

theorem boot5_11_bh1_216 : (Nat.ble 220000000000 90585 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (61+2) 90585 178560) = true := or_right_true boot5_11_bt_217

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_223_pl : PLift (powLoop 61 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (61+2)) 29 90585 178560 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_223 : powLoop 61 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (61+2)) 29 90585 178560 2880 = true := boot5_11_bh2_223_pl.down

theorem boot5_11_bp61_215 : powLoop 61 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (61+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_216 boot5_11_bh2_223

theorem boot5_11_bo_214 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 61 = true := testOdd_one (or_right_true boot5_11_bp61_215)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_224_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 2 63 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_224 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 2 63 = true := boot5_11_bo_224_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_229_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 99495 195840) 19 69 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_229 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 99495 195840) 19 69 = true := boot5_11_bo_229_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_230_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 99495 195840) 139 107 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_230 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 99495 195840) 139 107 = true := boot5_11_bo_230_pl.down

theorem boot5_11_bc_231 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 99495 195840) 158 69 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_229 boot5_11_bo_230

theorem boot5_11_bt_228 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (67+2) 99495 195840 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_231

theorem boot5_11_bh1_227 : (Nat.ble 220000000000 99495 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (67+2) 99495 195840) = true := or_right_true boot5_11_bt_228

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_232_pl : PLift (powLoop 67 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (67+2)) 29 99495 195840 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_232 : powLoop 67 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (67+2)) 29 99495 195840 2880 = true := boot5_11_bh2_232_pl.down

theorem boot5_11_bp67_226 : powLoop 67 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (67+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_227 boot5_11_bh2_232

theorem boot5_11_bo_225 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 67 = true := testOdd_one (or_right_true boot5_11_bp67_226)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_233_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 69 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_233 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 69 = true := boot5_11_bo_233_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_238_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 105435 207360) 33 73 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_238 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 105435 207360) 33 73 = true := boot5_11_bo_238_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_239_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 105435 207360) 114 139 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_239 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 105435 207360) 114 139 = true := boot5_11_bo_239_pl.down

theorem boot5_11_bc_240 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 105435 207360) 147 73 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_238 boot5_11_bo_239

theorem boot5_11_bt_237 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (71+2) 105435 207360 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_240

theorem boot5_11_bh1_236 : (Nat.ble 220000000000 105435 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (71+2) 105435 207360) = true := or_right_true boot5_11_bt_237

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_241_pl : PLift (powLoop 71 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (71+2)) 29 105435 207360 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_241 : powLoop 71 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (71+2)) 29 105435 207360 2880 = true := boot5_11_bh2_241_pl.down

theorem boot5_11_bp71_235 : powLoop 71 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (71+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_236 boot5_11_bh2_241

theorem boot5_11_bo_234 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 71 = true := testOdd_one (or_right_true boot5_11_bp71_235)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_246_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 108405 213120) 52 75 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_246 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 108405 213120) 52 75 = true := boot5_11_bo_246_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_247_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 108405 213120) 88 179 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_247 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 108405 213120) 88 179 = true := boot5_11_bo_247_pl.down

theorem boot5_11_bc_248 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 108405 213120) 140 75 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_246 boot5_11_bo_247

theorem boot5_11_bt_245 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (73+2) 108405 213120 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_248

theorem boot5_11_bh1_244 : (Nat.ble 220000000000 108405 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (73+2) 108405 213120) = true := or_right_true boot5_11_bt_245

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_249_pl : PLift (powLoop 73 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (73+2)) 29 108405 213120 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_249 : powLoop 73 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (73+2)) 29 108405 213120 2880 = true := boot5_11_bh2_249_pl.down

theorem boot5_11_bp73_243 : powLoop 73 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (73+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_244 boot5_11_bh2_249

theorem boot5_11_bo_242 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 73 = true := testOdd_one (or_right_true boot5_11_bp73_243)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_250_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 75 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_250 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 75 = true := boot5_11_bo_250_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_255_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 114345 224640) 77 79 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_255 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 114345 224640) 77 79 = true := boot5_11_bo_255_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_256_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 114345 224640) 55 233 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_256 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 114345 224640) 55 233 = true := boot5_11_bo_256_pl.down

theorem boot5_11_bc_257 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 114345 224640) 132 79 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_255 boot5_11_bo_256

theorem boot5_11_bt_254 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (77+2) 114345 224640 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_257

theorem boot5_11_bh1_253 : (Nat.ble 220000000000 114345 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (77+2) 114345 224640) = true := or_right_true boot5_11_bt_254

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_258_pl : PLift (powLoop 77 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (77+2)) 29 114345 224640 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_258 : powLoop 77 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (77+2)) 29 114345 224640 2880 = true := boot5_11_bh2_258_pl.down

theorem boot5_11_bp77_252 : powLoop 77 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (77+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_253 boot5_11_bh2_258

theorem boot5_11_bo_251 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 77 = true := testOdd_one (or_right_true boot5_11_bp77_252)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh1_261_pl : PLift ((Nat.ble 220000000000 117315 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (79+2) 117315 230400) = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh1_261 : (Nat.ble 220000000000 117315 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (79+2) 117315 230400) = true := boot5_11_bh1_261_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_262_pl : PLift (powLoop 79 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (79+2)) 29 117315 230400 2880 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_262 : powLoop 79 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (79+2)) 29 117315 230400 2880 = true := boot5_11_bh2_262_pl.down

theorem boot5_11_bp79_260 : powLoop 79 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (79+2)) 30 1485 2880 2880 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_261 boot5_11_bh2_262

theorem boot5_11_bo_259 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 79 = true := testOdd_one (or_right_true boot5_11_bp79_260)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_263_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 4 81 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_263 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 4 81 = true := boot5_11_bo_263_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_264_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 89 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_264 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 1 89 = true := boot5_11_bo_264_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_265_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 3 91 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_265 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 3 91 = true := boot5_11_bo_265_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_266_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 3 97 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_266 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 3 97 = true := boot5_11_bo_266_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_267_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 3 103 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_267 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 3 103 = true := boot5_11_bo_267_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_268_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 11 109 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_268 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 11 109 = true := boot5_11_bo_268_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_269_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 18 131 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_269 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 18 131 = true := boot5_11_bo_269_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_270_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 36 167 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_270 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 36 167 = true := boot5_11_bo_270_pl.down

theorem boot5_11_bc_271 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 13 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_6 boot5_11_bo_7

theorem boot5_11_bc_272 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 14 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_271 boot5_11_bo_39

theorem boot5_11_bc_273 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 15 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_272 boot5_11_bo_40

theorem boot5_11_bc_274 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 16 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_273 boot5_11_bo_83

theorem boot5_11_bc_275 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 17 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_274 boot5_11_bo_99

theorem boot5_11_bc_276 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 18 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_275 boot5_11_bo_100

theorem boot5_11_bc_277 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 19 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_276 boot5_11_bo_145

theorem boot5_11_bc_278 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 20 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_277 boot5_11_bo_157

theorem boot5_11_bc_279 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 21 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_278 boot5_11_bo_158

theorem boot5_11_bc_280 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 23 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_279 boot5_11_bo_201

theorem boot5_11_bc_281 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 24 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_280 boot5_11_bo_202

theorem boot5_11_bc_282 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 25 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_281 boot5_11_bo_214

theorem boot5_11_bc_283 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 27 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_282 boot5_11_bo_224

theorem boot5_11_bc_284 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 28 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_283 boot5_11_bo_225

theorem boot5_11_bc_285 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 29 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_284 boot5_11_bo_233

theorem boot5_11_bc_286 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 30 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_285 boot5_11_bo_234

theorem boot5_11_bc_287 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 31 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_286 boot5_11_bo_242

theorem boot5_11_bc_288 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 32 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_287 boot5_11_bo_250

theorem boot5_11_bc_289 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 33 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_288 boot5_11_bo_251

theorem boot5_11_bc_290 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 34 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_289 boot5_11_bo_259

theorem boot5_11_bc_291 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 38 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_290 boot5_11_bo_263

theorem boot5_11_bc_292 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 39 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_291 boot5_11_bo_264

theorem boot5_11_bc_293 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 42 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_292 boot5_11_bo_265

theorem boot5_11_bc_294 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 45 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_293 boot5_11_bo_266

theorem boot5_11_bc_295 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 48 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_294 boot5_11_bo_267

theorem boot5_11_bc_296 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 59 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_295 boot5_11_bo_268

theorem boot5_11_bc_297 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 77 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_296 boot5_11_bo_269

theorem boot5_11_bc_298 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1485 2880) 113 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_297 boot5_11_bo_270

theorem boot5_11_b8_5 : bootstrap (caseMinM case5_11) (caseMult case5_11) 8 (case5_11.q+2) 1485 2880 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_298

theorem boot5_11_BL1h1_4 : (Nat.ble ((10^21-1)/(case5_11.q^2)+1) 1485 || (bootBody case5_11) 1485 2880) = true := or_right_true boot5_11_b8_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_302_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 17 13 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_302 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 17 13 = true := boot5_11_bo_302_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_303_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 47 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_303 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 47 = true := boot5_11_bo_303_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_304_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 49 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_304 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 49 = true := boot5_11_bo_304_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_309_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 865755 1723680) 135 55 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_309 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 865755 1723680) 135 55 = true := boot5_11_bo_309_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_310_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 865755 1723680) 393 325 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_310 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 865755 1723680) 393 325 = true := boot5_11_bo_310_pl.down

theorem boot5_11_bc_311 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 865755 1723680) 528 55 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_309 boot5_11_bo_310

theorem boot5_11_bt_308 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (53+2) 865755 1723680 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_311

theorem boot5_11_bh1_307 : (Nat.ble 220000000000 865755 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (53+2) 865755 1723680) = true := or_right_true boot5_11_bt_308

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_312_pl : PLift (powLoop 53 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (53+2)) 29 865755 1723680 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_312 : powLoop 53 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (53+2)) 29 865755 1723680 31920 = true := boot5_11_bh2_312_pl.down

theorem boot5_11_bp53_306 : powLoop 53 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (53+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_307 boot5_11_bh2_312

theorem boot5_11_bo_305 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 53 = true := testOdd_one (or_right_true boot5_11_bp53_306)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_313_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 55 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_313 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 55 = true := boot5_11_bo_313_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_318_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 963765 1915200) 84 61 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_318 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 963765 1915200) 84 61 = true := boot5_11_bo_318_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_319_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 963765 1915200) 96 229 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_319 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 963765 1915200) 96 229 = true := boot5_11_bo_319_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_320_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 963765 1915200) 182 421 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_320 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 963765 1915200) 182 421 = true := boot5_11_bo_320_pl.down

theorem boot5_11_bc_321 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 963765 1915200) 180 61 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_318 boot5_11_bo_319

theorem boot5_11_bc_322 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 963765 1915200) 362 61 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_321 boot5_11_bo_320

theorem boot5_11_bt_317 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (59+2) 963765 1915200 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_322

theorem boot5_11_bh1_316 : (Nat.ble 220000000000 963765 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (59+2) 963765 1915200) = true := or_right_true boot5_11_bt_317

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_323_pl : PLift (powLoop 59 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (59+2)) 29 963765 1915200 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_323 : powLoop 59 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (59+2)) 29 963765 1915200 31920 = true := boot5_11_bh2_323_pl.down

theorem boot5_11_bp59_315 : powLoop 59 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (59+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_316 boot5_11_bh2_323

theorem boot5_11_bo_314 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 59 = true := testOdd_one (or_right_true boot5_11_bp59_315)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_328_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 996435 1979040) 74 63 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_328 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 996435 1979040) 74 63 = true := boot5_11_bo_328_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_329_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 996435 1979040) 78 211 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_329 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 996435 1979040) 78 211 = true := boot5_11_bo_329_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_330_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 996435 1979040) 179 367 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_330 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 996435 1979040) 179 367 = true := boot5_11_bo_330_pl.down

theorem boot5_11_bc_331 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 996435 1979040) 152 63 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_328 boot5_11_bo_329

theorem boot5_11_bc_332 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 996435 1979040) 331 63 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_331 boot5_11_bo_330

theorem boot5_11_bt_327 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (61+2) 996435 1979040 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_332

theorem boot5_11_bh1_326 : (Nat.ble 220000000000 996435 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (61+2) 996435 1979040) = true := or_right_true boot5_11_bt_327

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_333_pl : PLift (powLoop 61 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (61+2)) 29 996435 1979040 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_333 : powLoop 61 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (61+2)) 29 996435 1979040 31920 = true := boot5_11_bh2_333_pl.down

theorem boot5_11_bp61_325 : powLoop 61 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (61+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_326 boot5_11_bh2_333

theorem boot5_11_bo_324 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 61 = true := testOdd_one (or_right_true boot5_11_bp61_325)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_334_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 63 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_334 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 63 = true := boot5_11_bo_334_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_339_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1094445 2170560) 58 69 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_339 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1094445 2170560) 58 69 = true := boot5_11_bo_339_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_340_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1094445 2170560) 73 185 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_340 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1094445 2170560) 73 185 = true := boot5_11_bo_340_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_341_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1094445 2170560) 135 331 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_341 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1094445 2170560) 135 331 = true := boot5_11_bo_341_pl.down

theorem boot5_11_bc_342 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1094445 2170560) 131 69 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_339 boot5_11_bo_340

theorem boot5_11_bc_343 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1094445 2170560) 266 69 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_342 boot5_11_bo_341

theorem boot5_11_bt_338 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (67+2) 1094445 2170560 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_343

theorem boot5_11_bh1_337 : (Nat.ble 220000000000 1094445 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (67+2) 1094445 2170560) = true := or_right_true boot5_11_bt_338

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_344_pl : PLift (powLoop 67 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (67+2)) 29 1094445 2170560 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_344 : powLoop 67 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (67+2)) 29 1094445 2170560 31920 = true := boot5_11_bh2_344_pl.down

theorem boot5_11_bp67_336 : powLoop 67 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (67+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_337 boot5_11_bh2_344

theorem boot5_11_bo_335 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 67 = true := testOdd_one (or_right_true boot5_11_bp67_336)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_345_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 69 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_345 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 69 = true := boot5_11_bo_345_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_350_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1159785 2298240) 50 73 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_350 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1159785 2298240) 50 73 = true := boot5_11_bo_350_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_351_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1159785 2298240) 60 173 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_351 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1159785 2298240) 60 173 = true := boot5_11_bo_351_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_352_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1159785 2298240) 126 293 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_352 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1159785 2298240) 126 293 = true := boot5_11_bo_352_pl.down

theorem boot5_11_bc_353 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1159785 2298240) 110 73 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_350 boot5_11_bo_351

theorem boot5_11_bc_354 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1159785 2298240) 236 73 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_353 boot5_11_bo_352

theorem boot5_11_bt_349 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (71+2) 1159785 2298240 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_354

theorem boot5_11_bh1_348 : (Nat.ble 220000000000 1159785 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (71+2) 1159785 2298240) = true := or_right_true boot5_11_bt_349

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_355_pl : PLift (powLoop 71 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (71+2)) 29 1159785 2298240 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_355 : powLoop 71 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (71+2)) 29 1159785 2298240 31920 = true := boot5_11_bh2_355_pl.down

theorem boot5_11_bp71_347 : powLoop 71 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (71+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_348 boot5_11_bh2_355

theorem boot5_11_bo_346 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 71 = true := testOdd_one (or_right_true boot5_11_bp71_347)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_360_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1192455 2362080) 46 75 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_360 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1192455 2362080) 46 75 = true := boot5_11_bo_360_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_361_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1192455 2362080) 63 167 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_361 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1192455 2362080) 63 167 = true := boot5_11_bo_361_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_362_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1192455 2362080) 116 293 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_362 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1192455 2362080) 116 293 = true := boot5_11_bo_362_pl.down

theorem boot5_11_bc_363 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1192455 2362080) 109 75 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_360 boot5_11_bo_361

theorem boot5_11_bc_364 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1192455 2362080) 225 75 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_363 boot5_11_bo_362

theorem boot5_11_bt_359 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (73+2) 1192455 2362080 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_364

theorem boot5_11_bh1_358 : (Nat.ble 220000000000 1192455 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (73+2) 1192455 2362080) = true := or_right_true boot5_11_bt_359

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_365_pl : PLift (powLoop 73 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (73+2)) 29 1192455 2362080 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_365 : powLoop 73 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (73+2)) 29 1192455 2362080 31920 = true := boot5_11_bh2_365_pl.down

theorem boot5_11_bp73_357 : powLoop 73 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (73+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_358 boot5_11_bh2_365

theorem boot5_11_bo_356 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 73 = true := testOdd_one (or_right_true boot5_11_bp73_357)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_366_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 75 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_366 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 75 = true := boot5_11_bo_366_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_371_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1257795 2489760) 35 79 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_371 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1257795 2489760) 35 79 = true := boot5_11_bo_371_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_372_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1257795 2489760) 61 149 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_372 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1257795 2489760) 61 149 = true := boot5_11_bo_372_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_373_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1257795 2489760) 110 271 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_373 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1257795 2489760) 110 271 = true := boot5_11_bo_373_pl.down

theorem boot5_11_bc_374 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1257795 2489760) 96 79 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_371 boot5_11_bo_372

theorem boot5_11_bc_375 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1257795 2489760) 206 79 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_374 boot5_11_bo_373

theorem boot5_11_bt_370 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (77+2) 1257795 2489760 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_375

theorem boot5_11_bh1_369 : (Nat.ble 220000000000 1257795 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (77+2) 1257795 2489760) = true := or_right_true boot5_11_bt_370

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_376_pl : PLift (powLoop 77 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (77+2)) 29 1257795 2489760 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_376 : powLoop 77 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (77+2)) 29 1257795 2489760 31920 = true := boot5_11_bh2_376_pl.down

theorem boot5_11_bp77_368 : powLoop 77 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (77+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_369 boot5_11_bh2_376

theorem boot5_11_bo_367 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 77 = true := testOdd_one (or_right_true boot5_11_bp77_368)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_381_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1290465 2553600) 34 81 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_381 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1290465 2553600) 34 81 = true := boot5_11_bo_381_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_382_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1290465 2553600) 72 149 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_382 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1290465 2553600) 72 149 = true := boot5_11_bo_382_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_383_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1290465 2553600) 91 293 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_383 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1290465 2553600) 91 293 = true := boot5_11_bo_383_pl.down

theorem boot5_11_bc_384 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1290465 2553600) 106 81 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_381 boot5_11_bo_382

theorem boot5_11_bc_385 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1290465 2553600) 197 81 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_384 boot5_11_bo_383

theorem boot5_11_bt_380 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (79+2) 1290465 2553600 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_385

theorem boot5_11_bh1_379 : (Nat.ble 220000000000 1290465 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (79+2) 1290465 2553600) = true := or_right_true boot5_11_bt_380

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_386_pl : PLift (powLoop 79 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (79+2)) 29 1290465 2553600 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_386 : powLoop 79 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (79+2)) 29 1290465 2553600 31920 = true := boot5_11_bh2_386_pl.down

theorem boot5_11_bp79_378 : powLoop 79 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (79+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_379 boot5_11_bh2_386

theorem boot5_11_bo_377 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 79 = true := testOdd_one (or_right_true boot5_11_bp79_378)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_387_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 81 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_387 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 81 = true := boot5_11_bo_387_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_392_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1355805 2681280) 26 85 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_392 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1355805 2681280) 26 85 = true := boot5_11_bo_392_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_393_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1355805 2681280) 78 137 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_393 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1355805 2681280) 78 137 = true := boot5_11_bo_393_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_394_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1355805 2681280) 79 293 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_394 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1355805 2681280) 79 293 = true := boot5_11_bo_394_pl.down

theorem boot5_11_bc_395 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1355805 2681280) 104 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_392 boot5_11_bo_393

theorem boot5_11_bc_396 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1355805 2681280) 183 85 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_395 boot5_11_bo_394

theorem boot5_11_bt_391 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (83+2) 1355805 2681280 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_396

theorem boot5_11_bh1_390 : (Nat.ble 220000000000 1355805 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (83+2) 1355805 2681280) = true := or_right_true boot5_11_bt_391

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_397_pl : PLift (powLoop 83 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (83+2)) 29 1355805 2681280 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_397 : powLoop 83 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (83+2)) 29 1355805 2681280 31920 = true := boot5_11_bh2_397_pl.down

theorem boot5_11_bp83_389 : powLoop 83 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (83+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_390 boot5_11_bh2_397

theorem boot5_11_bo_388 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 83 = true := testOdd_one (or_right_true boot5_11_bp83_389)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_398_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 85 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_398 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 85 = true := boot5_11_bo_398_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_403_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1453815 2872800) 33 91 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_403 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1453815 2872800) 33 91 = true := boot5_11_bo_403_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_404_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1453815 2872800) 132 157 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_404 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1453815 2872800) 132 157 = true := boot5_11_bo_404_pl.down

theorem boot5_11_bc_405 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1453815 2872800) 165 91 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_403 boot5_11_bo_404

theorem boot5_11_bt_402 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (89+2) 1453815 2872800 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_405

theorem boot5_11_bh1_401 : (Nat.ble 220000000000 1453815 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (89+2) 1453815 2872800) = true := or_right_true boot5_11_bt_402

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_406_pl : PLift (powLoop 89 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (89+2)) 29 1453815 2872800 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_406 : powLoop 89 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (89+2)) 29 1453815 2872800 31920 = true := boot5_11_bh2_406_pl.down

theorem boot5_11_bp89_400 : powLoop 89 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (89+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_401 boot5_11_bh2_406

theorem boot5_11_bo_399 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 89 = true := testOdd_one (or_right_true boot5_11_bp89_400)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_411_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1486485 2936640) 43 93 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_411 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1486485 2936640) 43 93 = true := boot5_11_bo_411_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_412_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1486485 2936640) 116 179 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_412 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1486485 2936640) 116 179 = true := boot5_11_bo_412_pl.down

theorem boot5_11_bc_413 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1486485 2936640) 159 93 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_411 boot5_11_bo_412

theorem boot5_11_bt_410 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (91+2) 1486485 2936640 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_413

theorem boot5_11_bh1_409 : (Nat.ble 220000000000 1486485 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (91+2) 1486485 2936640) = true := or_right_true boot5_11_bt_410

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_414_pl : PLift (powLoop 91 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (91+2)) 29 1486485 2936640 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_414 : powLoop 91 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (91+2)) 29 1486485 2936640 31920 = true := boot5_11_bh2_414_pl.down

theorem boot5_11_bp91_408 : powLoop 91 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (91+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_409 boot5_11_bh2_414

theorem boot5_11_bo_407 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 91 = true := testOdd_one (or_right_true boot5_11_bp91_408)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_415_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 93 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_415 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 93 = true := boot5_11_bo_415_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_420_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1584495 3128160) 67 99 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_420 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1584495 3128160) 67 99 = true := boot5_11_bo_420_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_421_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1584495 3128160) 79 233 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_421 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1584495 3128160) 79 233 = true := boot5_11_bo_421_pl.down

theorem boot5_11_bc_422 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1584495 3128160) 146 99 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_420 boot5_11_bo_421

theorem boot5_11_bt_419 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (97+2) 1584495 3128160 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_422

theorem boot5_11_bh1_418 : (Nat.ble 220000000000 1584495 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (97+2) 1584495 3128160) = true := or_right_true boot5_11_bt_419

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_423_pl : PLift (powLoop 97 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (97+2)) 29 1584495 3128160 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_423 : powLoop 97 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (97+2)) 29 1584495 3128160 31920 = true := boot5_11_bh2_423_pl.down

theorem boot5_11_bp97_417 : powLoop 97 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (97+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_418 boot5_11_bh2_423

theorem boot5_11_bo_416 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 97 = true := testOdd_one (or_right_true boot5_11_bp97_417)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_424_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 99 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_424 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 99 = true := boot5_11_bo_424_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_429_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1649835 3255840) 97 103 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_429 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1649835 3255840) 97 103 = true := boot5_11_bo_429_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_430_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1649835 3255840) 42 297 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_430 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1649835 3255840) 42 297 = true := boot5_11_bo_430_pl.down

theorem boot5_11_bc_431 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 6 1649835 3255840) 139 103 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_429 boot5_11_bo_430

theorem boot5_11_bt_428 : bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (101+2) 1649835 3255840 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_431

theorem boot5_11_bh1_427 : (Nat.ble 220000000000 1649835 || bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (101+2) 1649835 3255840) = true := or_right_true boot5_11_bt_428

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bh2_432_pl : PLift (powLoop 101 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (101+2)) 29 1649835 3255840 31920 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bh2_432 : powLoop 101 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (101+2)) 29 1649835 3255840 31920 = true := boot5_11_bh2_432_pl.down

theorem boot5_11_bp101_426 : powLoop 101 220000000000 (bootstrap (caseMinM case5_11) (caseMult case5_11) 7 (101+2)) 30 16335 31920 31920 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_bh1_427 boot5_11_bh2_432

theorem boot5_11_bo_425 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 101 = true := testOdd_one (or_right_true boot5_11_bp101_426)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_433_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 103 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_433 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 103 = true := boot5_11_bo_433_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_434_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 107 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_434 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 1 107 = true := boot5_11_bo_434_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_435_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 109 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_435 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 2 109 = true := boot5_11_bo_435_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_436_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 7 113 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_436 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 7 113 = true := boot5_11_bo_436_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_437_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 5 127 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_437 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 5 127 = true := boot5_11_bo_437_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_438_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 7 137 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_438 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 7 137 = true := boot5_11_bo_438_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_439_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 14 151 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_439 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 14 151 = true := boot5_11_bo_439_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_440_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 43 179 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_440 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 43 179 = true := boot5_11_bo_440_pl.down

theorem boot5_11_bc_441 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 18 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_302 boot5_11_bo_303

theorem boot5_11_bc_442 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 20 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_441 boot5_11_bo_304

theorem boot5_11_bc_443 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 21 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_442 boot5_11_bo_305

theorem boot5_11_bc_444 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 23 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_443 boot5_11_bo_313

theorem boot5_11_bc_445 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 24 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_444 boot5_11_bo_314

theorem boot5_11_bc_446 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 25 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_445 boot5_11_bo_324

theorem boot5_11_bc_447 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 27 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_446 boot5_11_bo_334

theorem boot5_11_bc_448 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 28 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_447 boot5_11_bo_335

theorem boot5_11_bc_449 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 29 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_448 boot5_11_bo_345

theorem boot5_11_bc_450 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 30 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_449 boot5_11_bo_346

theorem boot5_11_bc_451 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 31 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_450 boot5_11_bo_356

theorem boot5_11_bc_452 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 32 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_451 boot5_11_bo_366

theorem boot5_11_bc_453 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 33 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_452 boot5_11_bo_367

theorem boot5_11_bc_454 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 34 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_453 boot5_11_bo_377

theorem boot5_11_bc_455 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 35 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_454 boot5_11_bo_387

theorem boot5_11_bc_456 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 36 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_455 boot5_11_bo_388

theorem boot5_11_bc_457 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 38 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_456 boot5_11_bo_398

theorem boot5_11_bc_458 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 39 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_457 boot5_11_bo_399

theorem boot5_11_bc_459 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 40 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_458 boot5_11_bo_407

theorem boot5_11_bc_460 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 42 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_459 boot5_11_bo_415

theorem boot5_11_bc_461 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 43 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_460 boot5_11_bo_416

theorem boot5_11_bc_462 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 44 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_461 boot5_11_bo_424

theorem boot5_11_bc_463 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 45 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_462 boot5_11_bo_425

theorem boot5_11_bc_464 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 47 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_463 boot5_11_bo_433

theorem boot5_11_bc_465 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 48 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_464 boot5_11_bo_434

theorem boot5_11_bc_466 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 50 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_465 boot5_11_bo_435

theorem boot5_11_bc_467 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 57 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_466 boot5_11_bo_436

theorem boot5_11_bc_468 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 62 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_467 boot5_11_bo_437

theorem boot5_11_bc_469 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 69 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_468 boot5_11_bo_438

theorem boot5_11_bc_470 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 83 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_469 boot5_11_bo_439

theorem boot5_11_bc_471 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 16335 31920) 126 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bc_470 boot5_11_bo_440

theorem boot5_11_b8_301 : bootstrap (caseMinM case5_11) (caseMult case5_11) 8 (case5_11.q+2) 16335 31920 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_471

theorem boot5_11_BL1h1_300 : (Nat.ble ((10^21-1)/(case5_11.q^2)+1) 16335 || (bootBody case5_11) 16335 31920) = true := or_right_true boot5_11_b8_301

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_475_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 179685 351360) 33 13 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_475 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 179685 351360) 33 13 = true := boot5_11_bo_475_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_476_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 179685 351360) 96 79 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_476 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 179685 351360) 96 79 = true := boot5_11_bo_476_pl.down

theorem boot5_11_bc_477 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 179685 351360) 129 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_475 boot5_11_bo_476

theorem boot5_11_b8_474 : bootstrap (caseMinM case5_11) (caseMult case5_11) 8 (case5_11.q+2) 179685 351360 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_477

theorem boot5_11_BL1h1_473 : (Nat.ble ((10^21-1)/(case5_11.q^2)+1) 179685 || (bootBody case5_11) 179685 351360) = true := or_right_true boot5_11_b8_474

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_481_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1976535 3865200) 84 13 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_481 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1976535 3865200) 84 13 = true := boot5_11_bo_481_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_bo_482_pl : PLift (testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1976535 3865200) 45 181 = true) := ⟨by decide +kernel⟩
theorem boot5_11_bo_482 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1976535 3865200) 45 181 = true := boot5_11_bo_482_pl.down

theorem boot5_11_bc_483 : testOdd (bootStepPred (caseMinM case5_11) (caseMult case5_11) 7 1976535 3865200) 129 13 = true := testOdd_split_eq (by decide) (by decide) boot5_11_bo_481 boot5_11_bo_482

theorem boot5_11_b8_480 : bootstrap (caseMinM case5_11) (caseMult case5_11) 8 (case5_11.q+2) 1976535 3865200 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot5_11_bc_483

theorem boot5_11_BL1h1_479 : (Nat.ble ((10^21-1)/(case5_11.q^2)+1) 1976535 || (bootBody case5_11) 1976535 3865200) = true := or_right_true boot5_11_b8_480

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_BL1h2_484_pl : PLift (powLoop case5_11.q ((10^21-1)/(case5_11.q^2)+1) (bootBody case5_11) 26 1976535 3865200 240 = true) := ⟨by decide +kernel⟩
theorem boot5_11_BL1h2_484 : powLoop case5_11.q ((10^21-1)/(case5_11.q^2)+1) (bootBody case5_11) 26 1976535 3865200 240 = true := boot5_11_BL1h2_484_pl.down

theorem boot5_11_BL1h2_478 : powLoop case5_11.q ((10^21-1)/(case5_11.q^2)+1) (bootBody case5_11) 27 179685 351360 240 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_BL1h1_479 boot5_11_BL1h2_484

theorem boot5_11_BL1h2_472 : powLoop case5_11.q ((10^21-1)/(case5_11.q^2)+1) (bootBody case5_11) 28 16335 31920 240 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_BL1h1_473 boot5_11_BL1h2_478

theorem boot5_11_BL1h2_299 : powLoop case5_11.q ((10^21-1)/(case5_11.q^2)+1) (bootBody case5_11) 29 1485 2880 240 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_BL1h1_300 boot5_11_BL1h2_472

theorem boot5_11_BL1_3 : powLoop case5_11.q ((10^21-1)/(case5_11.q^2)+1) (bootBody case5_11) 30 135 240 240 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_BL1h1_4 boot5_11_BL1h2_299

theorem boot5_11_BL0h1_2 : (Nat.ble ((10^21-1)/(case5_11.q^2)+1) 135 || (bootQ case5_11) 135 240) = true := or_right_true boot5_11_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot5_11_BL0h2_485_pl : PLift (powLoop case5_11.p ((10^21-1)/(case5_11.q^2)+1) (bootQ case5_11) 29 135 240 40 = true) := ⟨by decide +kernel⟩
theorem boot5_11_BL0h2_485 : powLoop case5_11.p ((10^21-1)/(case5_11.q^2)+1) (bootQ case5_11) 29 135 240 40 = true := boot5_11_BL0h2_485_pl.down

theorem boot5_11_btop_1 : powLoop case5_11.p ((10^21-1)/(case5_11.q^2)+1) (bootQ case5_11) 30 27 40 40 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot5_11_BL0h1_2 boot5_11_BL0h2_485

theorem boot5_11 : scanBoot case5_11 = true := boot5_11_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_11_2_pl : PLift (scanGap case5_11 2 = true) := ⟨by decide +kernel⟩
theorem gap5_11_2 : scanGap case5_11 2 = true := gap5_11_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_11_7_pl : PLift (scanGap case5_11 7 = true) := ⟨by decide +kernel⟩
theorem gap5_11_7 : scanGap case5_11 7 = true := gap5_11_7_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap5_11_22_pl : PLift (scanGap case5_11 22 = true) := ⟨by decide +kernel⟩
theorem gap5_11_22 : scanGap case5_11 22 = true := gap5_11_22_pl.down

theorem scan5_11 : ScanOK case5_11 := ⟨boot5_11, fun z hz => by
  simp only [case5_11, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact gap5_11_2
  · exact gap5_11_7
  · exact gap5_11_22
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed5_11, scan5_11⟩, by simp⟩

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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro b q exp3 h5b hn7b h11b hb hq _hq3 _hcop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest exp3 h5b hn7b h11b bound odd abundant primitive card)
