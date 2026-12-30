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
open Finset ArithmeticFunction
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


def bootstrap50M : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 50000000 m || Nat.ble (2*m) s) ||
    (Nat.ble (6 * ceiling m (s/(2*m-s)+1+1) 12 + 59 + m) s &&
     testRange b (min (50000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 50000000 m s (bootstrap50M i (t+2)))

def scanBoot50M : Bool :=
  powLoop 5 50000000 (fun m s =>
    powers 11 50000000 m s (bootstrap50M 8 13)) 13 75 124 4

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


theorem bootstrap50M_bound {b m s i : ℕ} (ok : bootstrap50M i b m s = true)
    (df : s < 2*m) (h : m < 50000000) :
    6 * ceiling m (s/(2*m-s)+1+1) 12 + 59 + m ≤ s := by
  cases i with
  | zero => simp [bootstrap50M] at ok
  | succ i =>
    simp only [bootstrap50M, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap50M_extend {b m s i t e : ℕ} (ok : bootstrap50M i b m s = true) (df : s < 2*m)
    (h : m < 50000000) (mp : 0 < m) (tlo : b ≤ t) (prime : t.Prime) (ep : 0 < e) (tp : 7 < t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12) (le : m * t ^ e < 50000000) :
    bootstrap50M (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap50M] at ok
  | succ i =>
    simp only [bootstrap50M, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have ub : t ≤ 50000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp]; decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)

private theorem tailFits_left {a : ℕ} {l1 l2 : Coordinates} (h : TailFits a (l1 ++ l2)) : TailFits a l1 := by
  induction l1 generalizing a with
  | nil => trivial
  | cons u l1 ih => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ih h.2.2.2.2.2⟩

private theorem tailFits_primes {a : ℕ} {l : Coordinates} (h : TailFits a l) : ∀ w ∈ l, w.1.Prime := by
  induction l generalizing a with
  | nil => intro _ hw; simp at hw
  | cons u l ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h.2.2.1
    · exact ih h.2.2.2.2.2 w hw

theorem boot50M_walk {xs ys : Coordinates} {b m s i : ℕ}
    (mp : 0 < m) (pp : Prefix b m s) (bl : 7 < b)
    (fit : TailFits b (xs ++ ys)) (len : (xs ++ ys).length ≤ 12)
    (fuel : 50000000 ≤ m * 9 ^ i) (ok : m < 50000000 → bootstrap50M i b m s = true)
    (nlt : m * number (xs ++ ys) < 10^21)
    (ab : 2 * (m * number (xs ++ ys)) < s * divisorSum (xs ++ ys))
    (prim : ∀ d ∈ (m * number (xs ++ ys)).properDivisors, d.Deficient)
    (hms : m * number xs < 50000000) :
    ∃ i' b', TailFits b' ys ∧ bootstrap50M i' b' (m * number xs) (s * divisorSum xs) = true := by
  induction xs generalizing b m s i with
  | nil =>
    simp only [List.nil_append, number, divisorSum, List.map_nil, List.prod_nil, mul_one] at fit hms ⊢
    exact ⟨i, b, fit, ok hms⟩
  | cons x xs ih =>
    obtain ⟨t, e⟩ := x
    simp only [List.cons_append] at fit len nlt ab prim
    have ⟨bt, _, tp, hodd_t, ep, tl⟩ := fit
    obtain ⟨kt, hkt⟩ := hodd_t
    have powL : 9 ≤ t ^ e := (show 9 ≤ t by omega).trans (Nat.le_self_pow ep.ne' _)
    have hxs_pos : 0 < number xs := number_pos (tailFits_primes (tailFits_left tl))
    have hm_lt : m < 50000000 := by
      have : m ≤ m * number ((t, e) :: xs) := Nat.le_mul_of_pos_right m (by
        rw [number_cons]; exact Nat.mul_pos (pow_pos tp.pos e) hxs_pos)
      omega
    have hte_lt : m * t ^ e < 50000000 := by
      have : m * t ^ e ≤ m * number ((t, e) :: xs) := by
        rw [number_cons, ← mul_assoc]; exact Nat.le_mul_of_pos_right _ hxs_pos
      omega
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t, e) :: (xs ++ ys)) from
        (show 1 < t ^ e by omega).trans_le (Nat.le_mul_of_pos_right _ (number_pos (tailFits_primes tl)))))
    have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
    have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
    have next_ok := bootstrap50M_extend (ok hm_lt) df hm_lt mp bt tp ep (by omega) ceilingLim hte_lt
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 50000000 ≤ m * t ^ e * 9 ^ (i - 1) := by
      rcases i with _ | j
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (9^j) powL)
        have h2 : m * (9 * 9^j) = m * 9^(j+1) := by rw [pow_succ']
        have h3 : m * (t^e * 9^j) = m * t^e * 9^j := by ring
        simp only [Nat.add_sub_cancel]
        omega
    rw [number_cons, ← mul_assoc] at nlt prim hms ⊢
    rw [show divisorSum ((t, e) :: xs) = powerSum t e * divisorSum xs from rfl, ← mul_assoc]
    exact ih rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more (fun _ => next_ok) nlt
      (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab)
      prim hms

def CaseG := 4125
def gapsG : List ℕ := [2, 7, 10, 13, 22]

def CoversG (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ gapsG → ∃ T ⊆ A, ∑ x ∈ T, x = z

def ScaledG (m : ℕ) := ∃ n : ℕ, m ≤ 2 * n ∧ CoversG m.properDivisors n

private def choicesG : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choicesG L; bits ||| (bits <<< d)

private def possibleG (L : List ℕ) (z : ℕ) := (choicesG L).testBit z

private theorem possibleG_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possibleG L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possibleG, choicesG, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possibleG, choicesG, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def growG (g m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d + g ≤ n) && growG g m t (n + d) d L

private theorem enlargeG {g : ℕ} (gb : ∀ z ∈ gapsG, z ≤ g) {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : CoversG S n) (h : growG g m t n last L = true) : CoversG m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [growG, decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T, ht, e⟩ := cov z (hz.trans h) ok
    exact ⟨T, ht.trans sub, e⟩
  | cons a L ih =>
    simp only [growG, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨la, dv, lt, gap⟩, h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv, lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl | hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T, ht, e⟩ := cov z hz₀ ok
        exact ⟨T, ht.trans (subset_insert ..), e⟩
      obtain ⟨T, ht, e⟩ := cov (z - a) (by omega) (fun hz => by have := gb _ hz; omega)
      refine ⟨insert a T, insert_subset_insert _ ht, ?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))), e]; omega

private def bankG (B : List ℕ) (p : ℕ) := B.filter (fun d => decide (¬ p ∣ d))

private def bankOKG (B : List ℕ) (m p : ℕ) :=
  (bankG B p).Nodup ∧ (∀ d ∈ bankG B p, d ∣ m ∧ d < m ∧ ¬ p ∣ d) ∧
  ∀ r ∈ List.range p, ∃ j ∈ List.range 9, possibleG (bankG B p) (r + j * p) = true

private instance (B : List ℕ) (m p : ℕ) : Decidable (bankOKG B m p) := by
  unfold bankOKG; infer_instance

structure SeededG : Prop where
  small : ∀ z ∈ gapsG, z ≤ 29
  safe : ∀ z ∈ gapsG, ∀ p ∈ [5, 11], 2 * ((z + 9) * p) ≤ CaseG
  seed : ScaledG CaseG
  bank : ∃ B, ∀ p ∈ [5, 11], bankOKG B CaseG p

private def seedCheckG (g k n last : ℕ) (L D : List ℕ) : Prop :=
  g ≤ 29 ∧ (∀ z ∈ gapsG, z ≤ g) ∧
  (∀ z ∈ gapsG, ∀ p ∈ [5, 11], 2 * ((z + 9) * p) ≤ CaseG) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ CaseG ∧ d < CaseG ∧ d ≤ last) ∧
  (List.range (k + 1)).all (fun z => decide (z ∈ gapsG) || possibleG L z) = true ∧
  growG g CaseG n k last D = true ∧ CaseG ≤ 2 * n ∧
  ∀ p ∈ [5, 11], bankOKG ((L ++ D).take 14) CaseG p

private instance (g k n last : ℕ) (L D : List ℕ) : Decidable (seedCheckG g k n last L D) := by
  unfold seedCheckG; infer_instance

private theorem startG {g k n last : ℕ} {L D : List ℕ} (check : seedCheckG g k n last L D) : SeededG := by
  obtain ⟨gg, gb, safe, nd, h, ok, cert, le, bank⟩ := check
  have init : CoversG L.toFinset k := by
    intro z hz s
    have a := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at a
    exact possibleG_sound nd (a.resolve_left s)
  refine ⟨fun z hz => (gb z hz).trans gg, safe, ⟨n, le, enlargeG gb ?_ ?_ init cert⟩, ⟨_, bank⟩⟩
  · intro d hd
    obtain ⟨a, b, _⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a, b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

def ReserveG (B p : ℕ) : Prop :=
  ∀ z : ℕ, B ≤ 2 * z → ∃ v : ℕ, v ≤ z / p ∧ z / p - v ∉ gapsG ∧
    ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬ p ∣ d) ∧ ∑ d ∈ T, d = z % p + v * p

private theorem small_reserveG {p : ℕ} (hm : SeededG) (hp : p.Prime)
    (mem : p ∈ [5, 11]) : ReserveG CaseG p := by
  intro z le
  have low : 18 * p ≤ CaseG := by
    unfold CaseG
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> decide
  have ub : 9 ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨B, bb⟩ := hm.bank
  obtain ⟨nd, facts, sh⟩ := bb p mem
  obtain ⟨v, hv, c⟩ := sh (z % p) (List.mem_range.mpr (Nat.mod_lt _ hp.pos))
  obtain ⟨T, hT, eT⟩ := possibleG_sound nd c
  have := List.mem_range.mp hv
  refine ⟨v, by omega, ?_, T, ?_, ?_, eT⟩
  · intro h
    have w := hm.safe _ h p mem
    have x : z / p - v + 9 ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    omega
  · intro d hd
    obtain ⟨a, b, _⟩ := facts d (List.mem_toFinset.mp (hT hd))
    exact Nat.mem_properDivisors.mpr ⟨a, b⟩
  · exact fun d hd dv => (facts d (List.mem_toFinset.mp (hT hd))).2.2 dv

private theorem liftG {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : ScaledG A) (hp : p.Prime) (reserve : ReserveG B p) : ScaledG (A * p) := by
  obtain ⟨n, le, hc⟩ := sc
  have pp := hp.pos
  refine ⟨n * p, by rw [← mul_assoc 2]; exact Nat.mul_le_mul_right _ le, ?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A * p).properDivisors := by
    intro d hd
    obtain ⟨a, b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..), b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T, hT, eT⟩ := hc z hz ok
    exact ⟨T, hT.trans sub, eT⟩
  have lb := Nat.le_of_dvd np dv
  obtain ⟨v, vb, out, T, hT, rsv, eT⟩ := reserve z (by omega)
  have yu : z / p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z / p - v
  obtain ⟨U, hU, eU⟩ := hc y (by unfold y; omega) out
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x, _, rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p), union_subset ?_ ?_, ?_⟩
  · intro d hd
    obtain ⟨dd, dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv, dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dve, lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p, Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul, eU, add_assoc, ← add_mul, show v + y = z / p by unfold y; omega, mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem liftG_powers {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : ScaledG A) (hp : p.Prime) (reserve : ReserveG B p) (e : ℕ) : ScaledG (A * p ^ e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact liftG (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

private theorem first_liftG {v5 vp0 : ℕ} (hm : SeededG) (hv5 : 3 ≤ v5) (hvp0 : 1 ≤ vp0) :
    ScaledG (3 * 5 ^ v5 * 11 ^ vp0) := by
  have bp : 0 < CaseG := by decide
  have s5 := liftG_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 5)
    (small_reserveG hm (by decide) (by simp)) (v5 - 3)
  have sp := liftG_powers (dvd_mul_right CaseG (5 ^ (v5 - 3))) (Nat.mul_pos bp (by positivity)) s5
    (by decide : Nat.Prime 11) (small_reserveG hm (by decide) (by simp)) (vp0 - 1)
  have e5 : 5 ^ v5 = 125 * 5 ^ (v5 - 3) := by
    rw [show (125 : ℕ) = 5 ^ 3 by decide, ← pow_add, show 3 + (v5 - 3) = v5 by omega]
  have ep : 11 ^ vp0 = 11 * 11 ^ (vp0 - 1) := by
    rw [← pow_succ', show vp0 - 1 + 1 = vp0 by omega]
  rw [e5, ep]
  unfold CaseG at sp
  convert sp using 1
  ring

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seedG_pl : PLift SeededG := ⟨
  startG (g:=22) (k:=125) (n:=3340) (last:=55)
    (L:=[1, 3, 5, 11, 15, 25, 33, 55]) (D:=[75, 125, 165, 275, 375, 825, 1375]) (by decide +kernel)⟩

theorem seedG_ok : SeededG := seedG_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def scanBoot50M_pl : PLift (scanBoot50M = true) := ⟨by decide +kernel⟩

theorem scanBoot50M_ok : scanBoot50M = true := scanBoot50M_pl.down

private theorem sorted_split {l : Coordinates} (hs : l.Pairwise (fun x y => x.1 < y.1)) (p : ℕ) :
    l = l.filter (fun x => decide (x.1 < p)) ++ l.filter (fun x => decide (p ≤ x.1)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hxl, htl⟩ := List.pairwise_cons.mp hs
    by_cases hxp : x.1 < p
    · simp only [List.filter_cons, decide_eq_true hxp, decide_eq_false (by omega : ¬ p ≤ x.1)]
      exact congrArg (x :: ·) (ih htl)
    · have hall : ∀ y ∈ l, p ≤ y.1 := fun y hy => by have := hxl y hy; omega
      have hf1 : l.filter (fun y => decide (y.1 < p)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simp [show ¬ y.1 < p by have := hall y hy; omega]
      have hf2 : l.filter (fun y => decide (p ≤ y.1)) = l :=
        List.filter_eq_self.mpr fun y hy => by simp [hall y hy]
      simp [hxp, show p ≤ x.1 by omega, hf1, hf2]

private theorem number_append (l1 l2 : Coordinates) : number (l1 ++ l2) = number l1 * number l2 := by
  simp [number, List.map_append, List.prod_append]

private theorem divisorSum_append (l1 l2 : Coordinates) : divisorSum (l1 ++ l2) = divisorSum l1 * divisorSum l2 := by
  simp [divisorSum, List.map_append, List.prod_append]

private theorem prime_dvd_number {r : ℕ} (hr : r.Prime) {l : Coordinates} (hd : r ∣ number l) :
    ∃ z ∈ l, r ∣ z.1 := by
  induction l with
  | nil =>
    simp [number] at hd
    exact absurd hd hr.ne_one
  | cons z l ih =>
    rw [number_cons] at hd
    rcases hr.dvd_mul.mp hd with h1 | h2
    · exact ⟨z, List.mem_cons_self, hr.dvd_of_dvd_pow h1⟩
    · obtain ⟨w, hw, hrw⟩ := ih h2
      exact ⟨w, List.mem_cons_of_mem _ hw, hrw⟩

set_option maxHeartbeats 4000000 in
theorem solve_good_prefix
    (b q : ℕ) (h3 : b.factorization 3 ≤ 1) (h5b : 5 ∣ b)
    (hv5_lo : 3 ≤ b.factorization 5) (hv5_hi : b.factorization 5 < 16) (hn7b : ¬ 7 ∣ b) (hp0b : 11 ∣ b)
    (hb : 1 < b) (hq : q.Prime) (_hq3 : 3 ≤ q) (_hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (bound : b * q < 10^21) (odd : Odd (b * q))
    (abundant : (b * q).Abundant) (primitive : ∀ d ∈ (b * q).properDivisors, d.Deficient)
    (three_n : 3 ∣ b * q)
    (hno : ¬ (1508 ≤ ∑ d ∈ b.properDivisors, (d : ℤ) ∧ ∃ y : ℕ, y ∣ b ∧ 15 ∣ y ∧
      (∀ r ∈ y.primeFactors, ∀ s ∈ (b / y).primeFactors, r < s) ∧
      60 ≤ ∑ d ∈ y.properDivisors, (d : ℤ) ∧
      (∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ y.properDivisors, (d : ℤ)) - 30 →
        ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = t) ∧
      ∀ X p k : ℕ, p.Prime → y ∣ X → X * p ^ (k + 1) ∣ b →
        (∀ r ∈ X.primeFactors, r < p) → (∀ s ∈ (b / X).primeFactors, p ≤ s) →
        6 * (p : ℤ) ^ (k + 1) + 59 ≤ ∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ))) : False := by
  let n := b * q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have hb_pos : 0 < b := by omega
  have h3b : 3 ∣ b := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.three_dvd_b b q h5b hb hq largest three_n
  have hv3_eq : b.factorization 3 = 1 := by
    have hge := (Nat.prime_three.dvd_iff_one_le_factorization bp).mp h3b
    omega
  have hvp0_ge : 1 ≤ b.factorization 11 := ((by decide : Nat.Prime 11).dvd_iff_one_le_factorization bp).mp hp0b
  let v5 := b.factorization 5
  let vp0 := b.factorization 11
  let y := 3 * 5 ^ v5 * 11 ^ vp0
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hbase_dvd_y : 4125 ∣ y := by
    dsimp only [y]
    have h5d : 125 ∣ 5 ^ v5 := by rw [show (125 : ℕ) = 5 ^ 3 by decide]; exact Nat.pow_dvd_pow 5 hv5_lo
    have hpd : 11 ∣ 11 ^ vp0 := dvd_pow_self 11 (by omega)
    rcases h5d with ⟨a5, ha5⟩
    rcases hpd with ⟨ap, hap⟩
    refine ⟨a5 * ap, ?_⟩
    rw [ha5, hap]; ring
  have hy_dvd : y ∣ b := by
    dsimp only [y]
    have d3 : 3 ∣ b := h3b
    have d5 : 5 ^ v5 ∣ b := Nat.ordProj_dvd b 5
    have dp : 11 ^ vp0 ∣ b := Nat.ordProj_dvd b 11
    have c35 : Nat.Coprime 3 (5 ^ v5) := (by decide : Nat.Coprime 3 5).pow_right v5
    have d35 : 3 * 5 ^ v5 ∣ b := c35.mul_dvd_of_dvd_of_dvd d3 d5
    have c35p : Nat.Coprime (3 * 5 ^ v5) (11 ^ vp0) :=
      ((by decide : Nat.Coprime 3 11).mul_left ((by decide : Nat.Coprime 5 11).pow_left v5)).pow_right vp0
    exact c35p.mul_dvd_of_dvd_of_dvd d35 dp
  have hbase_psum : (1508 : ℤ) ≤ ∑ d ∈ (4125 : ℕ).properDivisors, (d : ℤ) := by
    have h := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.p35 4125 (by decide) (by decide)
    omega
  have hy_psum : (1508 : ℤ) ≤ ∑ d ∈ y.properDivisors, (d : ℤ) :=
    hbase_psum.trans (OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.psum_mono 4125 y hbase_dvd_y hy_pos)
  have hb_psum : (1508 : ℤ) ≤ ∑ d ∈ b.properDivisors, (d : ℤ) :=
    hy_psum.trans (OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.psum_mono y b hy_dvd hb_pos)
  have h15y : 15 ∣ y := dvd_trans (by decide : 15 ∣ 4125) hbase_dvd_y
  have hy_order : ∀ r ∈ y.primeFactors, ∀ s ∈ (b / y).primeFactors, r < s := by
    intro r hr s hs
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hs_pr : s.Prime := Nat.prime_of_mem_primeFactors hs
    have hr_dvd : r ∣ 3 * 5 ^ v5 * 11 ^ vp0 := Nat.dvd_of_mem_primeFactors hr
    have hs_dvd : s ∣ b / y := Nat.dvd_of_mem_primeFactors hs
    have hr_le : r ≤ 11 := by
      rcases hr_pr.dvd_mul.mp hr_dvd with h1 | h2
      · rcases hr_pr.dvd_mul.mp h1 with h3' | h5'
        · have := (Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_three).mp h3'; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_five).mp (hr_pr.dvd_of_dvd_pow h5'); omega
      · have := (Nat.prime_dvd_prime_iff_eq hr_pr (by decide : Nat.Prime 11)).mp (hr_pr.dvd_of_dvd_pow h2); omega
    have hby0 : b / y ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hy_dvd
      rw [h0, mul_zero] at this; omega
    have hfac_add : ∀ p', b.factorization p' = y.factorization p' + (b / y).factorization p' := by
      intro p'
      have hmul : y * (b / y) = b := Nat.mul_div_cancel' hy_dvd
      calc b.factorization p' = (y * (b / y)).factorization p' := by rw [hmul]
        _ = y.factorization p' + (b / y).factorization p' := by
            rw [Nat.factorization_mul hy_pos.ne' hby0, Finsupp.add_apply]
    have hs_ne3 : s ≠ 3 := by
      rintro rfl
      have h1 : 1 ≤ (b / y).factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization hby0).mp hs_dvd
      have h2 : 1 ≤ y.factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization hy_pos.ne').mp (dvd_trans (by decide : 3 ∣ 15) h15y)
      have := hfac_add 3; omega
    have hs_ne5 : s ≠ 5 := by
      rintro rfl
      have h1 : 1 ≤ (b / y).factorization 5 := (Nat.prime_five.dvd_iff_one_le_factorization hby0).mp hs_dvd
      have h2 : v5 ≤ y.factorization 5 := (Nat.prime_five.pow_dvd_iff_le_factorization hy_pos.ne').mp (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      have := hfac_add 5; omega
    have hs_nep0 : s ≠ 11 := by
      rintro rfl
      have h1 : 1 ≤ (b / y).factorization 11 := ((by decide : Nat.Prime 11).dvd_iff_one_le_factorization hby0).mp hs_dvd
      have h2 : vp0 ≤ y.factorization 11 := ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hy_pos.ne').mp (dvd_mul_left _ _)
      have := hfac_add 11; omega
    have hs_ne2 : s ≠ 2 := by
      rintro rfl
      have h2b : 2 ∣ b := hs_dvd.trans (Nat.div_dvd_of_dvd hy_dvd)
      obtain ⟨kb, hkb⟩ := (Nat.odd_mul.mp odd).1
      obtain ⟨j, hj⟩ := h2b
      omega
    have hs_gt : 11 < s := by
      have h7s : s ≠ 7 := fun h => hn7b ((h ▸ hs_dvd).trans (Nat.div_dvd_of_dvd hy_dvd))
      have : s ≠ 4 := fun h => by subst h; exact absurd hs_pr (by decide)
      have : s ≠ 6 := fun h => by subst h; exact absurd hs_pr (by decide)
      have : s ≠ 8 := fun h => by subst h; exact absurd hs_pr (by decide)
      have : s ≠ 9 := fun h => by subst h; exact absurd hs_pr (by decide)
      have : s ≠ 10 := fun h => by subst h; exact absurd hs_pr (by decide)
      have := hs_pr.two_le
      omega
    omega
  have hy_cov : ∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ y.properDivisors, (d : ℤ)) - 30 →
      ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
    obtain ⟨u, hu, hcov⟩ := first_liftG seedG_ok hv5_lo hvp0_ge
    have hy_le_2u : y ≤ 2 * u := hu
    have hy_lt_n : y < n := by
      have h1 : y ≤ b := Nat.le_of_dvd hb_pos hy_dvd
      have h2 : b < b * q := lt_mul_of_one_lt_right hb_pos hq.one_lt
      omega
    have hy_def : y.Deficient := primitive y (Nat.mem_properDivisors.mpr ⟨hy_dvd.trans (dvd_mul_right b q), hy_lt_n⟩)
    intro t ht_lo ht_hi
    set Py_nat : ℕ := ∑ d ∈ y.properDivisors, d
    have hPy_lt_y : Py_nat < y := by unfold Nat.Deficient at hy_def; exact hy_def
    have hPy_cast : (∑ d ∈ y.properDivisors, (d : ℤ)) = (Py_nat : ℤ) := by simp [Py_nat]
    rw [hPy_cast] at ht_hi
    by_cases htu : t ≤ (u : ℤ)
    · have ht_nat : t.toNat ≤ u := by omega
      have hng : t.toNat ∉ gapsG := fun hg => by have := seedG_ok.small _ hg; omega
      obtain ⟨T, hT, eT⟩ := hcov t.toNat ht_nat hng
      refine ⟨T, hT, ?_⟩
      have : (∑ d ∈ T, (d : ℤ)) = ((∑ d ∈ T, d : ℕ) : ℤ) := by simp
      rw [this, eT]; omega
    · have hrem : (Py_nat : ℤ) - t ≤ (u : ℤ) := by omega
      have hrem_nat : ((Py_nat : ℤ) - t).toNat ≤ u := by omega
      have hng : ((Py_nat : ℤ) - t).toNat ∉ gapsG := fun hg => by have := seedG_ok.small _ hg; omega
      obtain ⟨T, hT, eT⟩ := hcov ((Py_nat : ℤ) - t).toNat hrem_nat hng
      have hT_z : (∑ d ∈ T, (d : ℤ)) = (Py_nat : ℤ) - t := by
        have : (∑ d ∈ T, (d : ℤ)) = ((∑ d ∈ T, d : ℕ) : ℤ) := by simp
        rw [this, eT]; omega
      have hsym := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.symm_sum y.properDivisors ((Py_nat : ℤ) - t) ⟨T, hT, hT_z⟩
      rw [hPy_cast] at hsym
      simpa using hsym
  have hstep_all : ∀ X p k : ℕ, p.Prime → y ∣ X → X * p ^ (k + 1) ∣ b →
      (∀ r ∈ X.primeFactors, r < p) → (∀ s ∈ (b / X).primeFactors, p ≤ s) →
      6 * (p : ℤ) ^ (k + 1) + 59 ≤ ∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ) := by
    intro X p k hp hyX hXpX hXlt hXge
    have hX_dvd_b : X ∣ b := dvd_trans (dvd_mul_right X (p ^ (k + 1))) hXpX
    have hX_pos : 0 < X := Nat.pos_of_dvd_of_pos hX_dvd_b hb_pos
    have hnpX : ¬ p ∣ X := fun h => by
      have := hXlt p (Nat.mem_primeFactors.mpr ⟨hp, h, hX_pos.ne'⟩); omega
    have hPX_main : 6 * (p : ℤ) + 59 ≤ ∑ d ∈ X.properDivisors, (d : ℤ) := by
      have hp_dvd_b : p ∣ b := dvd_trans (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) (dvd_mul_left _ _)) hXpX
      have hp_lt_q : p < q := largest p (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_b, bp⟩)
      have hXp_dvd_b : X * p ∣ b := dvd_trans (Nat.mul_dvd_mul_left X (dvd_pow_self p (Nat.succ_ne_zero k))) hXpX
      have hXpp_lt : X * p * p < 10^21 := by
        have h1 : X * p ≤ b := Nat.le_of_dvd hb_pos hXp_dvd_b
        have h2 : X * p * p < X * p * q := Nat.mul_lt_mul_of_pos_left hp_lt_q (Nat.mul_pos hX_pos hp.pos)
        have h3 : X * p * q ≤ b * q := Nat.mul_le_mul_right q h1
        omega
      by_cases hXbig : 50000000 ≤ X
      · have hp35 := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.p35 X (dvd_trans h15y hyX) hX_pos
        by_contra! hbad
        have hXbig_z : (50000000 : ℤ) ≤ (X : ℤ) := by exact_mod_cast hXbig
        have h1z : (29 : ℤ) * (X : ℤ) ≤ 300 * (p : ℤ) := by omega
        have h1 : 29 * X ≤ 300 * p := by exact_mod_cast h1z
        have h2 : (29 * X) * (29 * X) ≤ (300 * p) * (300 * p) := Nat.mul_le_mul h1 h1
        have h3 : 841 * X * X * X ≤ 90000 * (X * p * p) := by
          have := Nat.mul_le_mul_left X h2
          linarith [show X * (29 * X * (29 * X)) = 841 * X * X * X by ring,
                    show X * (300 * p * (300 * p)) = 90000 * (X * p * p) by ring]
        have h4 : 841 * 50000000 * 50000000 * 50000000 ≤ 841 * X * X * X := by gcongr
        omega
      · have hXbig : X < 50000000 := by omega
        have hp0_lt_p : 11 < p := hXlt 11 (Nat.mem_primeFactors.mpr ⟨by decide, dvd_trans (dvd_trans (dvd_pow_self 11 (by omega)) (dvd_mul_left _ _)) hyX, hX_pos.ne'⟩)
        obtain ⟨xs_all, coords, hfive⟩ := primeCoordinates_three odd three_n
        have q3 : 3 < q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3b, bp⟩)
        have q5 : 5 < q := largest 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5b, bp⟩)
        have qp0 : 11 < q := largest 11 (Nat.mem_primeFactors.mpr ⟨by decide, hp0b, bp⟩)
        have hn3 : n.factorization 3 = 1 := by
          dsimp only [n]
          rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
          simpa [q3.ne, q3.ne'] using hv3_eq
        have hn5 : n.factorization 5 = v5 := by
          dsimp only [n]
          rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
          simp [q5.ne, v5]
        have hnp0 : n.factorization 11 = vp0 := by
          dsimp only [n]
          rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
          simp [qp0.ne, vp0]
        have sorted_all : xs_all.Pairwise (fun a c => a.1 < c.1) := by
          have h := primeCoordinates_pairwise n; rw [coords] at h
          exact (List.pairwise_cons.mp h).2
        have tail_all : TailFits 5 xs_all := tailFits_of_sorted (by decide) hfive (by
          intro z hz
          have mem : z ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hz
          exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem, (primeCoordinates_prime_pos mem).2⟩) sorted_all
        have h5mem : (5, v5) ∈ xs_all := by
          have h : (5, n.factorization 5) ∈ primeCoordinates n :=
            mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_five, dvd_mul_of_dvd_left h5b _, np.ne'⟩, rfl⟩
          rw [coords, hn5] at h
          rcases List.mem_cons.mp h with h | h
          · exact absurd (congrArg Prod.fst h) (by simp)
          · exact h
        cases xs_all with
        | nil => simp at h5mem
        | cons x5 xs1 =>
          rcases x5 with ⟨p5, e5⟩
          have hp5_eq : p5 = 5 ∧ e5 = v5 := by
            rcases List.mem_cons.mp h5mem with h | h
            · obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact ⟨h1.symm, h2.symm⟩
            · have hlt : p5 < 5 := (List.pairwise_cons.mp sorted_all).1 _ h
              have := tail_all.1; omega
          rcases hp5_eq with ⟨rfl, rfl⟩
          have sorted1 : xs1.Pairwise (fun a c => a.1 < c.1) := (List.pairwise_cons.mp sorted_all).2
          have tail1 : TailFits 7 xs1 := tail_all.2.2.2.2.2
          have hp0mem : (11, vp0) ∈ xs1 := by
            have h : (11, n.factorization 11) ∈ primeCoordinates n :=
              mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_of_dvd_left hp0b _, np.ne'⟩, rfl⟩
            rw [coords, hnp0] at h
            rcases List.mem_cons.mp h with h | h
            · exact absurd (congrArg Prod.fst h) (by simp)
            · rcases List.mem_cons.mp h with h | h
              · exact absurd (congrArg Prod.fst h) (by simp)
              · exact h
          cases xs1 with
          | nil => simp at hp0mem
          | cons xp0 rest =>
            rcases xp0 with ⟨pp0, ep0⟩
            have hpp0_eq : pp0 = 11 ∧ ep0 = vp0 := by
              rcases List.mem_cons.mp hp0mem with h | h
              · obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact ⟨h1.symm, h2.symm⟩
              · have hlt : pp0 < 11 := (List.pairwise_cons.mp sorted1).1 _ h
                have hpr : pp0.Prime := tail1.2.2.1
                have h7 : 7 ≤ pp0 := tail1.1
                have hpp0_dvd_b : pp0 ∣ b := by
                  have hm' : (pp0, ep0) ∈ primeCoordinates n := by
                    rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                  have hdvd : pp0 ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hm').1
                  rcases hpr.dvd_mul.mp hdvd with h | h
                  · exact h
                  · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h; omega
                have : pp0 ≠ 7 := fun h => hn7b (h ▸ hpp0_dvd_b)
                have : pp0 ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
                have hodd' : Odd pp0 := tail1.2.2.2.1
                obtain ⟨k', hk'⟩ := hodd'
                omega
            rcases hpp0_eq with ⟨rfl, rfl⟩
            have sorted_rest : rest.Pairwise (fun a c => a.1 < c.1) := (List.pairwise_cons.mp sorted1).2
            have tail_rest : TailFits (11 + 2) rest := tail1.2.2.2.2.2
            let mid := rest.filter (fun z => decide (z.1 < p))
            let tail := rest.filter (fun z => decide (p ≤ z.1))
            have hsplit : rest = mid ++ tail := sorted_split sorted_rest p
            have hvalid : PrimeCoordinates (primeCoordinates n) :=
              ⟨fun z hz => (primeCoordinates_prime_pos hz).1, primeCoordinates_pairwise n⟩
            have hn_eq : n = y * number rest := by
              have h := primeCoordinates_prod (n := n) np.ne'
              change number (primeCoordinates n) = n at h
              rw [coords, number_cons, number_cons, number_cons, hn3, pow_one] at h
              dsimp only [y]
              linarith [show 3 * (5 ^ v5 * (11 ^ vp0 * number rest)) = 3 * 5 ^ v5 * 11 ^ vp0 * number rest by ring]
            have hsig_eq : sigma 1 n = 4 * powerSum 5 v5 * powerSum 11 vp0 * divisorSum rest := by
              have h := divisorSum_eq hvalid
              rw [coords, hn3] at h
              have hn_num : number ((3, 1) :: (5, v5) :: (11, vp0) :: rest) = n := by
                rw [hn_eq, number_cons, number_cons, number_cons, pow_one]; dsimp only [y]; ring
              rw [hn_num] at h
              change powerSum 3 1 * (powerSum 5 v5 * (powerSum 11 vp0 * divisorSum rest)) = ∑ d ∈ n.divisors, d at h
              rw [← sigma_one_apply] at h
              have hps3 : powerSum 3 1 = 4 := by decide
              rw [hps3] at h
              linarith [show 4 * (powerSum 5 v5 * (powerSum 11 vp0 * divisorSum rest)) = 4 * powerSum 5 v5 * powerSum 11 vp0 * divisorSum rest by ring]
            have hmid_pos : 0 < number mid := number_pos fun z hz =>
              (primeCoordinates_prime_pos (by rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mp hz).1)))).1
            have htail_pos : 0 < number tail := number_pos fun z hz =>
              (primeCoordinates_prime_pos (by rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mp hz).1)))).1
            have hn_split : n = (y * number mid) * number tail := by
              rw [hn_eq, hsplit, number_append, ← mul_assoc]
            have hX_eq : X = y * number mid := by
              have hbX0 : b / X ≠ 0 := by
                intro h0; have := Nat.mul_div_cancel' hX_dvd_b; rw [h0, mul_zero] at this; omega
              have hn_X : n = X * (b / X * q) := by
                dsimp only [n]; rw [← mul_assoc, Nat.mul_div_cancel' hX_dvd_b]
              have h_all_eq : ∀ r : ℕ, X.factorization r = (y * number mid).factorization r := by
                intro r
                by_cases hrp : r.Prime
                · by_cases hr_lt : r < p
                  · have h1 : ¬ r ∣ b / X * q := by
                      intro hd
                      rcases hrp.dvd_mul.mp hd with h1' | h2'
                      · have := hXge r (Nat.mem_primeFactors.mpr ⟨hrp, h1', hbX0⟩); omega
                      · have := (Nat.prime_dvd_prime_iff_eq hrp hq).mp h2'; omega
                    have h2 : ¬ r ∣ number tail := by
                      intro hd
                      obtain ⟨z, hz, hrz⟩ := prime_dvd_number hrp hd
                      have hzf := List.mem_filter.mp hz
                      have hz_ge : p ≤ z.1 := of_decide_eq_true hzf.2
                      have hz_pr : z.1.Prime := (primeCoordinates_prime_pos (by rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hzf.1)))).1
                      have := (Nat.prime_dvd_prime_iff_eq hrp hz_pr).mp hrz; omega
                    have hfX : n.factorization r = X.factorization r := by
                      rw [hn_X, Nat.factorization_mul hX_pos.ne' (Nat.mul_pos (Nat.pos_of_ne_zero hbX0) hq.pos).ne', Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h1, add_zero]
                    have hfY : n.factorization r = (y * number mid).factorization r := by
                      rw [hn_split, Nat.factorization_mul (Nat.mul_pos hy_pos hmid_pos).ne' htail_pos.ne', Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2, add_zero]
                    omega
                  · have h1 : ¬ r ∣ X := fun hd => by
                      have := hXlt r (Nat.mem_primeFactors.mpr ⟨hrp, hd, hX_pos.ne'⟩); omega
                    have h2 : ¬ r ∣ y * number mid := by
                      intro hd
                      rcases hrp.dvd_mul.mp hd with h1' | h2'
                      · exact h1 (h1'.trans hyX)
                      · obtain ⟨z, hz, hrz⟩ := prime_dvd_number hrp h2'
                        have hzf := List.mem_filter.mp hz
                        have hz_lt : z.1 < p := of_decide_eq_true hzf.2
                        have hz_pr : z.1.Prime := (primeCoordinates_prime_pos (by rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hzf.1)))).1
                        have := (Nat.prime_dvd_prime_iff_eq hrp hz_pr).mp hrz; omega
                    rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2]
                · rw [Nat.factorization_eq_zero_of_not_prime _ hrp, Nat.factorization_eq_zero_of_not_prime _ hrp]
              exact Nat.eq_of_factorization_eq hX_pos.ne' (Nat.mul_pos hy_pos hmid_pos).ne' h_all_eq
            -- Compute sigma 1 X = 4 * powerSum 5 v5 * powerSum p0 vp0 * divisorSum mid!
            have hsigX : sigma 1 X = 4 * powerSum 5 v5 * powerSum 11 vp0 * divisorSum mid := by
              have hpc_X : PrimeCoordinates ((3, 1) :: (5, v5) :: (11, vp0) :: mid) := by
                have hsub : ((3, 1) :: (5, v5) :: (11, vp0) :: mid).Sublist (primeCoordinates n) := by
                  rw [coords, hn3]
                  exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.filter_sublist)))
                exact ⟨fun z hz => hvalid.1 z (hsub.subset hz), hvalid.2.sublist hsub⟩
              have hnum_X : number ((3, 1) :: (5, v5) :: (11, vp0) :: mid) = X := by
                rw [hX_eq, number_cons, number_cons, number_cons, pow_one]
                dsimp only [y]; ring
              have hde := divisorSum_eq hpc_X
              rw [hnum_X, ← sigma_one_apply] at hde
              change powerSum 3 1 * (powerSum 5 v5 * (powerSum 11 vp0 * divisorSum mid)) = sigma 1 X at hde
              have hps3 : powerSum 3 1 = 4 := by decide
              rw [hps3] at hde
              linarith [show 4 * (powerSum 5 v5 * (powerSum 11 vp0 * divisorSum mid)) = 4 * powerSum 5 v5 * powerSum 11 vp0 * divisorSum mid by ring]
            -- rest.length ≤ 12 via pMin (11 + 2) 13
            have hrest_len : rest.length ≤ 12 := by
              by_contra! bad
              have hy_ge : 4125 ≤ y := Nat.le_of_dvd hy_pos hbase_dvd_y
              have hcap_r : number rest ≤ 242424242424242424 := by
                have h1 : 4125 * number rest ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul_right _ hy_ge
                omega
              have h1 := (pMin_mono_length (by decide : 1 ≤ 11 + 2) bad).trans ((pMin_le tail_rest).trans hcap_r)
              exact (by decide +kernel : ¬ pMin (11 + 2) 13 ≤ 242424242424242424) h1
            -- Prefix invariant for y
            have hpref_y : Prefix (11 + 2) y (4 * powerSum 5 v5 * powerSum 11 vp0) := by
              have h0 : Prefix 3 1 1 := ⟨by decide, fun r _ hr => by have := Nat.eq_one_of_dvd_one hr; omega⟩
              have h3p := h0.extend (j := 1) le_rfl Nat.prime_three
              have h5p := h3p.extend (j := v5) (by decide : 3 + 2 ≤ 5) Nat.prime_five
              have hp0p := h5p.extend (j := vp0) (by decide : 5 + 2 ≤ 11) (by decide : Nat.Prime 11)
              simpa only [one_mul, pow_one, show powerSum 3 1 = 4 by decide] using hp0p
            -- Bootstrap certificate at y
            have hboot_y : y < 50000000 → bootstrap50M 8 (11 + 2) y (4 * powerSum 5 v5 * powerSum 11 vp0) = true := by
              intro hylt
              have h5lt : 3 * 5 ^ v5 < 50000000 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 11) vp0)) hylt
              have hok5 : powLoop 5 50000000 (fun m s => powers 11 50000000 m s (bootstrap50M 8 (11 + 2))) 13 (3 * 5 ^ 2) (4 * powerSum 5 2) 4 = true := by
                have h0 := scanBoot50M_ok; unfold scanBoot50M at h0
                simpa only [show (3 * 5 ^ 2 : ℕ) = 75 by decide, show 4 * powerSum 5 2 = 124 by decide] using h0
              have hb1 := powers3_sound (by decide : 5 ≤ 5) hv5_lo (by decide : 0 < 3) (by decide : 50000000 ≤ 10^21) h5lt hok5 rfl (by omega)
              exact powers_sound (by decide : 5 ≤ 11) hvp0_ge (by positivity) (by decide : 50000000 ≤ 10^21) hylt hb1
            have hfuel : 50000000 ≤ y * 9 ^ 8 := by
              have hy_ge : 4125 ≤ y := Nat.le_of_dvd hy_pos hbase_dvd_y
              omega
            have hab_n : 2 * (y * number (mid ++ tail)) < (4 * powerSum 5 v5 * powerSum 11 vp0) * divisorSum (mid ++ tail) := by
              rw [← hsplit, ← hn_eq, ← hsig_eq]
              have h := Nat.abundant_iff_sum_divisors.mp abundant
              rwa [← sigma_one_apply] at h
            have hlt_n : y * number (mid ++ tail) < 10^21 := by rw [← hsplit, ← hn_eq]; exact bound
            have hprim_n : ∀ d ∈ (y * number (mid ++ tail)).properDivisors, d.Deficient := by rw [← hsplit, ← hn_eq]; exact primitive
            have hlen_mt : (mid ++ tail).length ≤ 12 := by rw [← hsplit]; exact hrest_len
            have hfit_mt : TailFits (11 + 2) (mid ++ tail) := by rw [← hsplit]; exact tail_rest
            obtain ⟨i', b', hfit_tail, hboot_X⟩ := boot50M_walk hy_pos hpref_y (by decide) hfit_mt hlen_mt hfuel hboot_y hlt_n hab_n hprim_n (by rwa [← hX_eq])
            -- Show tail starts with (p, e_p)!
            have hpmem_tail : (p, n.factorization p) ∈ tail := by
              have hpmem_n : (p, n.factorization p) ∈ primeCoordinates n :=
                mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hp_dvd_b _, np.ne'⟩, rfl⟩
              rw [coords] at hpmem_n
              rcases List.mem_cons.mp hpmem_n with h | h
              · have := congrArg Prod.fst h; change p = 3 at this; omega
              · rcases List.mem_cons.mp h with h | h
                · have := congrArg Prod.fst h; change p = 5 at this; omega
                · rcases List.mem_cons.mp h with h | h
                  · have := congrArg Prod.fst h; change p = 11 at this; omega
                  · exact List.mem_filter.mpr ⟨h, decide_eq_true le_rfl⟩
            cases htail_eq : tail with
            | nil => rw [htail_eq] at hpmem_tail; simp at hpmem_tail
            | cons tp_hd tail_tl =>
              rcases tp_hd with ⟨p_hd, e_hd⟩
              have hp_hd_eq : p_hd = p := by
                have hmem_hd : (p_hd, e_hd) ∈ tail := by rw [htail_eq]; exact List.mem_cons_self
                have hge : p ≤ p_hd := of_decide_eq_true (List.mem_filter.mp hmem_hd).2
                rw [htail_eq] at hpmem_tail
                rcases List.mem_cons.mp hpmem_tail with h | h
                · exact (congrArg Prod.fst h).symm
                · have hsorted_tail : ((p_hd, e_hd) :: tail_tl).Pairwise (fun a c => a.1 < c.1) :=
                    htail_eq ▸ sorted_rest.filter _
                  have hlt := (List.pairwise_cons.mp hsorted_tail).1 _ h
                  omega
              subst p_hd
              rw [htail_eq] at hfit_tail
              rw [← hX_eq, ← hsigX] at hboot_X
              have hX_def : X.Deficient := primitive X (Nat.mem_properDivisors.mpr ⟨hX_dvd_b.trans (dvd_mul_right b q), by
                have h1 : X ≤ b := Nat.le_of_dvd hb_pos hX_dvd_b
                have h2 : b < b * q := lt_mul_of_one_lt_right hb_pos hq.one_lt
                omega⟩)
              have hdfX : sigma 1 X < 2 * X := by
                rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
                unfold Nat.Deficient at hX_def
                omega
              have hbd := bootstrap50M_bound hboot_X hdfX hXbig
              have hn_Xt : n = X * number ((p, e_hd) :: tail_tl) := by rw [hn_split, hX_eq, htail_eq]
              have hsig_Xt : sigma 1 n = sigma 1 X * divisorSum ((p, e_hd) :: tail_tl) := by
                rw [hsig_eq, hsplit, divisorSum_append, ← mul_assoc, ← hsigX, htail_eq]
              have hab_Xt : 2 * (X * number ((p, e_hd) :: tail_tl)) < sigma 1 X * divisorSum ((p, e_hd) :: tail_tl) := by
                rw [← hn_Xt, ← hsig_Xt]
                have h := Nat.abundant_iff_sum_divisors.mp abundant
                rwa [← sigma_one_apply] at h
              have hlt_Xt : X * number ((p, e_hd) :: tail_tl) < 10^21 := by rw [← hn_Xt]; exact bound
              have hlen_t : tail_tl.length + 1 ≤ 12 := by
                have h1 : tail.length ≤ rest.length := List.length_filter_le _ _
                rw [htail_eq, List.length_cons] at h1; omega
              have hpowLim := (Nat.mul_le_mul_left _ (power_min hfit_tail)).trans_lt hlt_Xt
              have hcup := ceiling_bound hlen_t hp.pos hpowLim (single_upper hfit_tail hab_Xt hdfX rfl).1
              rw [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.sum_prop]
              omega
    have hcop_Xk : Nat.Coprime X (p ^ k) :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnpX).symm.pow_right k
    have hpk_le : p ^ k ≤ sigma 1 (p ^ k) := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_refl _, (pow_pos hp.pos k).ne'⟩)
    have hsig_Xk : sigma 1 (X * p ^ k) = sigma 1 X * sigma 1 (p ^ k) :=
      isMultiplicative_sigma.map_mul_of_coprime hcop_Xk
    rw [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.sum_prop] at hPX_main ⊢
    rw [hsig_Xk]
    have hpk_pos : (1 : ℤ) ≤ (p : ℤ) ^ k := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    have hsig_ge : ((sigma 1 X : ℕ) : ℤ) * ((p : ℤ) ^ k) ≤ ((sigma 1 X * sigma 1 (p ^ k) : ℕ) : ℤ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpk_le) (Int.natCast_nonneg _)
    have hscale : (6 * (p : ℤ) + 59) * (p : ℤ) ^ k ≤ ((sigma 1 X : ℤ) - (X : ℤ)) * (p : ℤ) ^ k :=
      mul_le_mul_of_nonneg_right hPX_main (by linarith)
    have heq1 : (6 * (p : ℤ) + 59) * (p : ℤ) ^ k = 6 * (p : ℤ) ^ (k + 1) + 59 * (p : ℤ) ^ k := by ring
    push_cast at hsig_ge ⊢
    linarith
  exact hno ⟨hb_psum, y, hy_dvd, h15y, hy_order, by linarith, hy_cov, hstep_all⟩

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro b q h3 h5b hv5_lo hv5_hi hn7b hp0b hb hq hq3 hcop largest _n bound odd abundant primitive three_n _many _E _P _R _G _gap _dvd _pos _emod4 hno _cover
  exact False.elim (OMA.ThreeHighSingle.solve_good_prefix b q h3 h5b hv5_lo hv5_hi hn7b hp0b hb hq hq3 hcop largest bound odd abundant primitive three_n hno)
