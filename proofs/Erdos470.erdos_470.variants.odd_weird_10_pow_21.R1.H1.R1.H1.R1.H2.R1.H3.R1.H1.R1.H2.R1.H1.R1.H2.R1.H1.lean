import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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

def caseMult (_C : Case) : ℕ := 24

def caseMinM (_C : Case) : ℕ := 2457

def bootstrap (minM mult : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/C.q^2+1
  powers C.q cap 189 320 fun m s =>
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q^2+1
  powers C.q cap 189 320 fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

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
  lower : 7 ≤ C.p ∧ 13 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 18
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (7 ≤ C.p ∧ 13 ≤ C.q) ∧ g ≤ 18 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [3,C.p,C.q], bankOK ((L++D).take 14) C.base p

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
    (mem : p ∈ [3,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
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
    (hp : p.Prime) (size : 4*((a+3)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+3 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 3, z/p-(a+2)+i ∉ C.gaps := by
    by_cases h : z/p-(a+2) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+2-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+2-i≤a+2 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+3*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+2-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+2-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+2-i)=z/p-(a+2)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem tight_reserve {C : Case} {p B : ℕ} (sc : Scaled C B)
    (hp : p.Prime) (ht : isTight C = true) (pl : C.q+2≤p)
    (size : 16*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  have htg : ∀ z ∈ C.gaps, z < 2 * (C.q + 2) ∧ z + 1 ∉ C.gaps := by
    intro z hz
    have h := List.all_eq_true.mp ht z hz
    simpa [decide_eq_true_eq] using h
  intro z le
  have ub : 4 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i, hi, out⟩ : ∃ i ∈ List.range 2, z/p - 3 + i ∉ C.gaps := by
    by_cases h : z/p - 3 ∈ C.gaps
    · exact ⟨1, by decide, (htg _ h).2⟩
    · exact ⟨0, by decide, h⟩
  have hi' := List.mem_range.mp hi
  have vmin : 2 * p ≤ (3 - i) * p := Nat.mul_le_mul_right p (by omega)
  have vmax : (3 - i) * p ≤ 3 * p := Nat.mul_le_mul_right p (by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n, hbn, cov⟩ := sc
  have htiny : ∀ w ∈ C.gaps, w < 2 * p := fun w hw => by have := (htg w hw).1; omega
  obtain ⟨T, sub, eq⟩ := cov (z%p + (3 - i)*p) (by omega) (fun h => by have := htiny _ h; omega)
  refine ⟨3 - i, by omega, ?_, T, sub, ?_, eq⟩
  · rwa [show z/p - (3 - i) = z/p - 3 + i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : caseMinM C ≤ B ∧ caseMult C * p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  simp only [caseMinM, caseMult] at size
  exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz; have := hm.lower.2; omega)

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

def case7_13 : Case := ⟨7,13,[2, 5, 6, 15, 18]⟩
def casesList := [case7_13]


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

theorem chooseCase {p' q' : ℕ} (hcond : p' = 7) (hq_eq : q' = 13) :
    ∃ C ∈ casesList, p' = C.p ∧ q' = C.q :=
  ⟨case7_13, List.mem_cons_self, hcond, hq_eq⟩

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
    (hp7 : C.p = 7) (hi1 : i = 1) (jp : 0 < j)
    (lt : 3^3*C.p^i*C.q^j*C.q^2 < 10^21) :
    let m := 3^3*C.p^i*C.q^j
    let s := powerSum 3 3*powerSum C.p i*powerSum C.q j
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 2 (C.q+2) m s = true := by
  obtain ⟨pl,ql⟩ := hm.lower
  have hm_eq : 3^3*C.p^i = 189 := by rw [hp7, hi1]; decide
  have hs_eq : powerSum 3 3*powerSum C.p i = 320 := by rw [hp7, hi1]; decide
  have qpow : 0<C.q^2 := by positivity
  have cap : (10^21-1)/C.q^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.q^2);omega
  have small : 189*C.q^j < (10^21-1)/C.q^2+1 := by
    rw [hm_eq] at lt
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have b₂ := powers_sound (by omega) jp (by decide : 0 < 189) cap small ok.1
  dsimp only
  rw [hm_eq, hs_eq]
  refine ⟨b₂,?_⟩
  intro z hz mod4 dvd
  have x := powers_sound (by omega) jp (by decide : 0 < 189) cap small (ok.2 z hz)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (hp7 : C.p = 7) (hi1 : i = 1) (ip : 0 < i) (jp : 0 < j)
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
      ((h₃.extend (j:=i) (by omega) pp).extend (j:=j) pq qp)
  have cap : m*C.q^2<10^21 := by
    have lb := fit.1
    have pc : C.q^2 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.q≤t) 2).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 2≤xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK hp7 hi1 jp cap
  have init := first_lift (a:=3) hm pp qp (by omega) ip jp
  have enough : 220000000000 ≤ m*11^8 := by
    have v : 27 ≤ 3^3 := by decide
    have h : 2457 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul v (pl.trans (Nat.le_self_pow ip.ne' _)))
      (ql.trans (Nat.le_self_pow jp.ne' _))
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u,uh,cov⟩ := scale_tail hm init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh;omega)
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
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (hcond : p = 7) (hq_eq : q = 13) (hi1 : i = 1) (rep : LastSingle ((t,e)::xs))
    (len : 2 ≤ xs.length+1) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  obtain ⟨ne,positive,cap,high,sv,half⟩ := cofactor_facts hn odd ha prim aeq coords
  have lu : xs.length+1 < 12 := by
    by_contra! bad
    have fit7 : TailFits 7 ((p,i)::(q,j)::(t,e)::xs) := ⟨by omega, fit.2⟩
    have ub := pMin_le fit7
    have ld : 14≤((p,i)::(q,j)::(t,e)::xs).length := by simp only [List.length_cons];omega
    have h := (pMin_mono_length (by decide : 1≤7) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ pMin 7 14≤37037037037037037037) h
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
  have r := apply_case hm hc pp qp pq (by simp [casesList] at mem; rw [mem]; rfl) hi1 ip jp tl rep len (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv,aeq];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 3) (hn5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (hn11b : ¬ 11 ∣ b) (h13b : 13 ∣ b) (hn49b : ¬ 49 ∣ b)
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
  have hp_eq : p = 7 := by
    have h7n : 7 ∣ n := dvd_mul_of_dvd_left h7b _
    have hq7 : 7 < q := largest 7 (Nat.mem_primeFactors.mpr ⟨by decide, h7b, bp⟩)
    have h5n : ¬ 5 ∣ n := by
      intro h; rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h1 | h2
      · exact hn5b h1
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h2; linarith
    have h7mem : (7, n.factorization 7) ∈ (p, i) :: (v, l) :: (t, e) :: ys := by
      have h : (7, n.factorization 7) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h7n, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · exact h
    rcases List.mem_cons.mp h7mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hp5 : 5 ≤ p := tail.1
      have hpmem : (p, i) ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpmem).1
      have hlt : p < 7 := (List.pairwise_cons.mp sorted).1 _ h
      have hodd : Odd p := tail.2.2.2.1
      obtain ⟨k, hk⟩ := hodd
      have hne5 : p ≠ 5 := fun h => h5n (h ▸ hpdvd)
      clear h7b; omega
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
  have hv_ne11 : v ≠ 11 := fun h => hn11b (h ▸ hvb)
  have hv_eq : v = 13 := by
    have hvn : 13 ∣ n := dvd_mul_of_dvd_left h13b _
    have hvmem : (13, n.factorization 13) ∈ (v, l) :: (t, e) :: ys := by
      have h : (13, n.factorization 13) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hvn, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change 13 = p at this; linarith
        · exact h
    rcases List.mem_cons.mp hvmem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : v < 13 := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ h
      have hvodd : Odd v := tail.2.2.2.2.2.2.2.2.1
      obtain ⟨k, hk⟩ := hvodd
      have : v ≠ 9 := fun h => by subst h; exact absurd hvpr (by decide)
      clear h7b h13b; omega
  have hi1 : i = 1 := by
    have h7q : 7 < q := largest 7 (Nat.mem_primeFactors.mpr ⟨by decide, h7b, bp⟩)
    have hmem : (p, i) ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hfi : i = n.factorization p := (mem_primeCoordinates.mp hmem).2
    rw [hp_eq] at hfi
    have hn7 : n.factorization 7 = b.factorization 7 := by
      dsimp only [n]
      rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization, Finsupp.add_apply]
      simp [h7q.ne]
    have hge1 : 1 ≤ b.factorization 7 := ((by decide : Nat.Prime 7).dvd_iff_one_le_factorization bp).mp h7b
    have hlt2 : b.factorization 7 < 2 := by
      by_contra! bad
      have h49 : 7 ^ 2 ∣ b := (Nat.pow_dvd_pow 7 bad).trans (Nat.ordProj_dvd b 7)
      exact hn49b (by simpa using h49)
    omega
  exact select_case certificate aeq bound odd abundant primitive coords tail hp_eq hv_eq hi1 single (by simp only [List.length_cons] at len; omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed7_13_pl : PLift (Seeded case7_13) := ⟨
  start (g:=18) (k:=62) (n:=834) (last:=27)
    (L:=[1, 3, 7, 9, 13, 21, 27]) (D:=[39, 63, 91, 117, 189, 273]) (by decide +kernel)⟩
theorem seed7_13 : Seeded case7_13 := seed7_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_4_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 15 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_4 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 15 = true := boot7_13_bo_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_9_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 6 19 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_9 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 6 19 = true := boot7_13_bo_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_10_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_10 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 3 31 = true := boot7_13_bo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_15_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1545453 3064320) 95 39 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_15 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1545453 3064320) 95 39 = true := boot7_13_bo_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_16_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1545453 3064320) 178 229 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_16 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1545453 3064320) 178 229 = true := boot7_13_bo_16_pl.down

theorem boot7_13_bc_17 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1545453 3064320) 273 39 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_15 boot7_13_bo_16

theorem boot7_13_bt_14 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2) 1545453 3064320 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_17

theorem boot7_13_bh1_13 : (Nat.ble 220000000000 1545453 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2) 1545453 3064320) = true := or_right_true boot7_13_bt_14

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_18_pl : PLift (powLoop 37 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2)) 29 1545453 3064320 80640 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_18 : powLoop 37 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2)) 29 1545453 3064320 80640 = true := boot7_13_bh2_18_pl.down

theorem boot7_13_bp37_12 : powLoop 37 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2)) 30 41769 80640 80640 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_13 boot7_13_bh2_18

theorem boot7_13_bo_11 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 37 = true := testOdd_one (or_right_true boot7_13_bp37_12)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_19_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 39 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_19 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 39 = true := boot7_13_bo_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_24_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1712529 3386880) 54 43 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_24 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1712529 3386880) 54 43 = true := boot7_13_bo_24_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_25_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1712529 3386880) 150 151 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_25 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1712529 3386880) 150 151 = true := boot7_13_bo_25_pl.down

theorem boot7_13_bc_26 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1712529 3386880) 204 43 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_24 boot7_13_bo_25

theorem boot7_13_bt_23 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (41+2) 1712529 3386880 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_26

theorem boot7_13_bh1_22 : (Nat.ble 220000000000 1712529 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (41+2) 1712529 3386880) = true := or_right_true boot7_13_bt_23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_27_pl : PLift (powLoop 41 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (41+2)) 29 1712529 3386880 80640 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_27 : powLoop 41 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (41+2)) 29 1712529 3386880 80640 = true := boot7_13_bh2_27_pl.down

theorem boot7_13_bp41_21 : powLoop 41 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (41+2)) 30 41769 80640 80640 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_22 boot7_13_bh2_27

theorem boot7_13_bo_20 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 41 = true := testOdd_one (or_right_true boot7_13_bp41_21)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_32_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1796067 3548160) 52 45 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_32 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1796067 3548160) 52 45 = true := boot7_13_bo_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_33_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1796067 3548160) 131 149 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_33 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1796067 3548160) 131 149 = true := boot7_13_bo_33_pl.down

theorem boot7_13_bc_34 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1796067 3548160) 183 45 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_32 boot7_13_bo_33

theorem boot7_13_bt_31 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (43+2) 1796067 3548160 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_34

theorem boot7_13_bh1_30 : (Nat.ble 220000000000 1796067 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (43+2) 1796067 3548160) = true := or_right_true boot7_13_bt_31

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_35_pl : PLift (powLoop 43 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (43+2)) 29 1796067 3548160 80640 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_35 : powLoop 43 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (43+2)) 29 1796067 3548160 80640 = true := boot7_13_bh2_35_pl.down

theorem boot7_13_bp43_29 : powLoop 43 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (43+2)) 30 41769 80640 80640 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_30 boot7_13_bh2_35

theorem boot7_13_bo_28 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 43 = true := testOdd_one (or_right_true boot7_13_bp43_29)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_36_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 45 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_36 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 45 = true := boot7_13_bo_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_41_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1963143 3870720) 39 49 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_41 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1963143 3870720) 39 49 = true := boot7_13_bo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_42_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1963143 3870720) 114 127 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_42 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1963143 3870720) 114 127 = true := boot7_13_bo_42_pl.down

theorem boot7_13_bc_43 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1963143 3870720) 153 49 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_41 boot7_13_bo_42

theorem boot7_13_bt_40 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (47+2) 1963143 3870720 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_43

theorem boot7_13_bh1_39 : (Nat.ble 220000000000 1963143 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (47+2) 1963143 3870720) = true := or_right_true boot7_13_bt_40

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_44_pl : PLift (powLoop 47 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (47+2)) 29 1963143 3870720 80640 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_44 : powLoop 47 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (47+2)) 29 1963143 3870720 80640 = true := boot7_13_bh2_44_pl.down

theorem boot7_13_bp47_38 : powLoop 47 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (47+2)) 30 41769 80640 80640 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_39 boot7_13_bh2_44

theorem boot7_13_bo_37 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 47 = true := testOdd_one (or_right_true boot7_13_bp47_38)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_49_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2046681 4032000) 37 51 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_49 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2046681 4032000) 37 51 = true := boot7_13_bo_49_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_50_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2046681 4032000) 105 125 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_50 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2046681 4032000) 105 125 = true := boot7_13_bo_50_pl.down

theorem boot7_13_bc_51 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2046681 4032000) 142 51 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_49 boot7_13_bo_50

theorem boot7_13_bt_48 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (49+2) 2046681 4032000 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_51

theorem boot7_13_bh1_47 : (Nat.ble 220000000000 2046681 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (49+2) 2046681 4032000) = true := or_right_true boot7_13_bt_48

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_52_pl : PLift (powLoop 49 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (49+2)) 29 2046681 4032000 80640 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_52 : powLoop 49 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (49+2)) 29 2046681 4032000 80640 = true := boot7_13_bh2_52_pl.down

theorem boot7_13_bp49_46 : powLoop 49 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (49+2)) 30 41769 80640 80640 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_47 boot7_13_bh2_52

theorem boot7_13_bo_45 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 49 = true := testOdd_one (or_right_true boot7_13_bp49_46)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_53_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 51 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_53 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 51 = true := boot7_13_bo_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_58_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2213757 4354560) 42 55 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_58 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2213757 4354560) 42 55 = true := boot7_13_bo_58_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_59_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2213757 4354560) 83 139 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_59 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2213757 4354560) 83 139 = true := boot7_13_bo_59_pl.down

theorem boot7_13_bc_60 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2213757 4354560) 125 55 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_58 boot7_13_bo_59

theorem boot7_13_bt_57 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (53+2) 2213757 4354560 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_60

theorem boot7_13_bh1_56 : (Nat.ble 220000000000 2213757 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (53+2) 2213757 4354560) = true := or_right_true boot7_13_bt_57

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_61_pl : PLift (powLoop 53 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (53+2)) 29 2213757 4354560 80640 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_61 : powLoop 53 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (53+2)) 29 2213757 4354560 80640 = true := boot7_13_bh2_61_pl.down

theorem boot7_13_bp53_55 : powLoop 53 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (53+2)) 30 41769 80640 80640 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_56 boot7_13_bh2_61

theorem boot7_13_bo_54 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 53 = true := testOdd_one (or_right_true boot7_13_bp53_55)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_62_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 3 55 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_62 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 3 55 = true := boot7_13_bo_62_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_63_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 3 61 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_63 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 3 61 = true := boot7_13_bo_63_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_64_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 2 67 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_64 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 2 67 = true := boot7_13_bo_64_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_65_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 71 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_65 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 1 71 = true := boot7_13_bo_65_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_66_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 2 73 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_66 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 2 73 = true := boot7_13_bo_66_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_67_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 3 77 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_67 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 3 77 = true := boot7_13_bo_67_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_68_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 4 83 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_68 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 4 83 = true := boot7_13_bo_68_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_69_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 6 91 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_69 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 6 91 = true := boot7_13_bo_69_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_70_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 23 103 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_70 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 23 103 = true := boot7_13_bo_70_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_71_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 27 149 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_71 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 27 149 = true := boot7_13_bo_71_pl.down

theorem boot7_13_bc_72 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 9 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_9 boot7_13_bo_10

theorem boot7_13_bc_73 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 10 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_72 boot7_13_bo_11

theorem boot7_13_bc_74 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 11 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_73 boot7_13_bo_19

theorem boot7_13_bc_75 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 12 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_74 boot7_13_bo_20

theorem boot7_13_bc_76 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 13 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_75 boot7_13_bo_28

theorem boot7_13_bc_77 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 14 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_76 boot7_13_bo_36

theorem boot7_13_bc_78 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 15 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_77 boot7_13_bo_37

theorem boot7_13_bc_79 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 16 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_78 boot7_13_bo_45

theorem boot7_13_bc_80 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 17 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_79 boot7_13_bo_53

theorem boot7_13_bc_81 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 18 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_80 boot7_13_bo_54

theorem boot7_13_bc_82 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 21 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_81 boot7_13_bo_62

theorem boot7_13_bc_83 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 24 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_82 boot7_13_bo_63

theorem boot7_13_bc_84 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 26 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_83 boot7_13_bo_64

theorem boot7_13_bc_85 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 27 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_84 boot7_13_bo_65

theorem boot7_13_bc_86 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 29 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_85 boot7_13_bo_66

theorem boot7_13_bc_87 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 32 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_86 boot7_13_bo_67

theorem boot7_13_bc_88 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 36 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_87 boot7_13_bo_68

theorem boot7_13_bc_89 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 42 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_88 boot7_13_bo_69

theorem boot7_13_bc_90 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 65 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_89 boot7_13_bo_70

theorem boot7_13_bc_91 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 41769 80640) 92 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_90 boot7_13_bo_71

theorem boot7_13_bt_8 : bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2) 41769 80640 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_91

theorem boot7_13_bh1_7 : (Nat.ble 220000000000 41769 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2) 41769 80640) = true := or_right_true boot7_13_bt_8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_95_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 710073 1375360) 24 19 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_95 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 710073 1375360) 24 19 = true := boot7_13_bo_95_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_96_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 710073 1375360) 63 67 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_96 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 710073 1375360) 63 67 = true := boot7_13_bo_96_pl.down

theorem boot7_13_bc_97 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 710073 1375360) 87 19 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_95 boot7_13_bo_96

theorem boot7_13_bt_94 : bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2) 710073 1375360 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_97

theorem boot7_13_bh1_93 : (Nat.ble 220000000000 710073 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2) 710073 1375360) = true := or_right_true boot7_13_bt_94

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_98_pl : PLift (powLoop 17 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2)) 28 710073 1375360 4480 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_98 : powLoop 17 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2)) 28 710073 1375360 4480 = true := boot7_13_bh2_98_pl.down

theorem boot7_13_bh2_92 : powLoop 17 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2)) 29 41769 80640 4480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_93 boot7_13_bh2_98

theorem boot7_13_bp17_6 : powLoop 17 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2)) 30 2457 4480 4480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_7 boot7_13_bh2_92

theorem boot7_13_bo_5 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 17 = true := testOdd_one (or_right_true boot7_13_bp17_6)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_103_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 4 21 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_103 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 4 21 = true := boot7_13_bo_103_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_108_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1353807 2688000) 104 31 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_108 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1353807 2688000) 104 31 = true := boot7_13_bo_108_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_109_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1353807 2688000) 228 239 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_109 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1353807 2688000) 228 239 = true := boot7_13_bo_109_pl.down

theorem boot7_13_bc_110 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1353807 2688000) 332 31 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_108 boot7_13_bo_109

theorem boot7_13_bt_107 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (29+2) 1353807 2688000 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_110

theorem boot7_13_bh1_106 : (Nat.ble 220000000000 1353807 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (29+2) 1353807 2688000) = true := or_right_true boot7_13_bt_107

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_111_pl : PLift (powLoop 29 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (29+2)) 29 1353807 2688000 89600 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_111 : powLoop 29 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (29+2)) 29 1353807 2688000 89600 = true := boot7_13_bh2_111_pl.down

theorem boot7_13_bp29_105 : powLoop 29 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (29+2)) 30 46683 89600 89600 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_106 boot7_13_bh2_111

theorem boot7_13_bo_104 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 1 29 = true := testOdd_one (or_right_true boot7_13_bp29_105)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_116_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1447173 2867200) 74 33 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_116 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1447173 2867200) 74 33 = true := boot7_13_bo_116_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_117_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1447173 2867200) 177 181 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_117 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1447173 2867200) 177 181 = true := boot7_13_bo_117_pl.down

theorem boot7_13_bc_118 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1447173 2867200) 251 33 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_116 boot7_13_bo_117

theorem boot7_13_bt_115 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2) 1447173 2867200 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_118

theorem boot7_13_bh1_114 : (Nat.ble 220000000000 1447173 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2) 1447173 2867200) = true := or_right_true boot7_13_bt_115

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_119_pl : PLift (powLoop 31 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2)) 29 1447173 2867200 89600 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_119 : powLoop 31 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2)) 29 1447173 2867200 89600 = true := boot7_13_bh2_119_pl.down

theorem boot7_13_bp31_113 : powLoop 31 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2)) 30 46683 89600 89600 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_114 boot7_13_bh2_119

theorem boot7_13_bo_112 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 1 31 = true := testOdd_one (or_right_true boot7_13_bp31_113)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_120_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 2 33 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_120 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 2 33 = true := boot7_13_bo_120_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_125_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1727271 3404800) 37 39 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_125 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1727271 3404800) 37 39 = true := boot7_13_bo_125_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_126_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1727271 3404800) 119 113 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_126 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1727271 3404800) 119 113 = true := boot7_13_bo_126_pl.down

theorem boot7_13_bc_127 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1727271 3404800) 156 39 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_125 boot7_13_bo_126

theorem boot7_13_bt_124 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2) 1727271 3404800 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_127

theorem boot7_13_bh1_123 : (Nat.ble 220000000000 1727271 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2) 1727271 3404800) = true := or_right_true boot7_13_bt_124

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_128_pl : PLift (powLoop 37 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2)) 29 1727271 3404800 89600 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_128 : powLoop 37 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2)) 29 1727271 3404800 89600 = true := boot7_13_bh2_128_pl.down

theorem boot7_13_bp37_122 : powLoop 37 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2)) 30 46683 89600 89600 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_123 boot7_13_bh2_128

theorem boot7_13_bo_121 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 1 37 = true := testOdd_one (or_right_true boot7_13_bp37_122)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_129_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 1 39 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_129 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 1 39 = true := boot7_13_bo_129_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_134_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1914003 3763200) 35 43 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_134 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1914003 3763200) 35 43 = true := boot7_13_bo_134_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_135_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1914003 3763200) 94 113 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_135 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1914003 3763200) 94 113 = true := boot7_13_bo_135_pl.down

theorem boot7_13_bc_136 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1914003 3763200) 129 43 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_134 boot7_13_bo_135

theorem boot7_13_bt_133 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (41+2) 1914003 3763200 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_136

theorem boot7_13_bh1_132 : (Nat.ble 220000000000 1914003 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (41+2) 1914003 3763200) = true := or_right_true boot7_13_bt_133

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_137_pl : PLift (powLoop 41 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (41+2)) 29 1914003 3763200 89600 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_137 : powLoop 41 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (41+2)) 29 1914003 3763200 89600 = true := boot7_13_bh2_137_pl.down

theorem boot7_13_bp41_131 : powLoop 41 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (41+2)) 30 46683 89600 89600 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_132 boot7_13_bh2_137

theorem boot7_13_bo_130 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 1 41 = true := testOdd_one (or_right_true boot7_13_bp41_131)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_142_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2007369 3942400) 59 45 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_142 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2007369 3942400) 59 45 = true := boot7_13_bo_142_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_143_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2007369 3942400) 87 163 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_143 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2007369 3942400) 87 163 = true := boot7_13_bo_143_pl.down

theorem boot7_13_bc_144 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2007369 3942400) 146 45 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_142 boot7_13_bo_143

theorem boot7_13_bt_141 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (43+2) 2007369 3942400 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_144

theorem boot7_13_bh1_140 : (Nat.ble 220000000000 2007369 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (43+2) 2007369 3942400) = true := or_right_true boot7_13_bt_141

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_145_pl : PLift (powLoop 43 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (43+2)) 29 2007369 3942400 89600 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_145 : powLoop 43 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (43+2)) 29 2007369 3942400 89600 = true := boot7_13_bh2_145_pl.down

theorem boot7_13_bp43_139 : powLoop 43 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (43+2)) 30 46683 89600 89600 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_140 boot7_13_bh2_145

theorem boot7_13_bo_138 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 1 43 = true := testOdd_one (or_right_true boot7_13_bp43_139)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_146_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 1 45 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_146 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 1 45 = true := boot7_13_bo_146_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_151_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2194101 4300800) 81 49 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_151 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2194101 4300800) 81 49 = true := boot7_13_bo_151_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_152_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2194101 4300800) 48 211 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_152 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2194101 4300800) 48 211 = true := boot7_13_bo_152_pl.down

theorem boot7_13_bc_153 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2194101 4300800) 129 49 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_151 boot7_13_bo_152

theorem boot7_13_bt_150 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (47+2) 2194101 4300800 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_153

theorem boot7_13_bh1_149 : (Nat.ble 220000000000 2194101 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (47+2) 2194101 4300800) = true := or_right_true boot7_13_bt_150

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_154_pl : PLift (powLoop 47 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (47+2)) 29 2194101 4300800 89600 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_154 : powLoop 47 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (47+2)) 29 2194101 4300800 89600 = true := boot7_13_bh2_154_pl.down

theorem boot7_13_bp47_148 : powLoop 47 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (47+2)) 30 46683 89600 89600 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_149 boot7_13_bh2_154

theorem boot7_13_bo_147 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 1 47 = true := testOdd_one (or_right_true boot7_13_bp47_148)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_155_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 2 49 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_155 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 2 49 = true := boot7_13_bo_155_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_156_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 3 53 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_156 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 3 53 = true := boot7_13_bo_156_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_157_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 1 59 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_157 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 1 59 = true := boot7_13_bo_157_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_158_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 5 61 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_158 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 5 61 = true := boot7_13_bo_158_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_159_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 4 71 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_159 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 4 71 = true := boot7_13_bo_159_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_160_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 11 79 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_160 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 11 79 = true := boot7_13_bo_160_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_161_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 37 101 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_161 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 37 101 = true := boot7_13_bo_161_pl.down

theorem boot7_13_bc_162 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 5 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_103 boot7_13_bo_104

theorem boot7_13_bc_163 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 6 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_162 boot7_13_bo_112

theorem boot7_13_bc_164 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 8 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_163 boot7_13_bo_120

theorem boot7_13_bc_165 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 9 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_164 boot7_13_bo_121

theorem boot7_13_bc_166 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 10 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_165 boot7_13_bo_129

theorem boot7_13_bc_167 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 11 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_166 boot7_13_bo_130

theorem boot7_13_bc_168 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 12 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_167 boot7_13_bo_138

theorem boot7_13_bc_169 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 13 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_168 boot7_13_bo_146

theorem boot7_13_bc_170 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 14 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_169 boot7_13_bo_147

theorem boot7_13_bc_171 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 16 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_170 boot7_13_bo_155

theorem boot7_13_bc_172 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 19 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_171 boot7_13_bo_156

theorem boot7_13_bc_173 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 20 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_172 boot7_13_bo_157

theorem boot7_13_bc_174 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 25 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_173 boot7_13_bo_158

theorem boot7_13_bc_175 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 29 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_174 boot7_13_bo_159

theorem boot7_13_bc_176 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 40 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_175 boot7_13_bo_160

theorem boot7_13_bc_177 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 46683 89600) 77 21 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_176 boot7_13_bo_161

theorem boot7_13_bt_102 : bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (19+2) 46683 89600 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_177

theorem boot7_13_bh1_101 : (Nat.ble 220000000000 46683 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (19+2) 46683 89600) = true := or_right_true boot7_13_bt_102

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_178_pl : PLift (powLoop 19 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (19+2)) 29 46683 89600 4480 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_178 : powLoop 19 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (19+2)) 29 46683 89600 4480 = true := boot7_13_bh2_178_pl.down

theorem boot7_13_bp19_100 : powLoop 19 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (19+2)) 30 2457 4480 4480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_101 boot7_13_bh2_178

theorem boot7_13_bo_99 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 19 = true := testOdd_one (or_right_true boot7_13_bp19_100)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_179_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 21 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_179 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 21 = true := boot7_13_bo_179_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_184_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 2 25 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_184 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 2 25 = true := boot7_13_bo_184_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_189_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1638819 3225600) 49 31 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_189 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1638819 3225600) 49 31 = true := boot7_13_bo_189_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_190_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1638819 3225600) 93 129 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_190 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1638819 3225600) 93 129 = true := boot7_13_bo_190_pl.down

theorem boot7_13_bc_191 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1638819 3225600) 142 31 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_189 boot7_13_bo_190

theorem boot7_13_bt_188 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (29+2) 1638819 3225600 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_191

theorem boot7_13_bh1_187 : (Nat.ble 220000000000 1638819 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (29+2) 1638819 3225600) = true := or_right_true boot7_13_bt_188

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_192_pl : PLift (powLoop 29 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (29+2)) 29 1638819 3225600 107520 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_192 : powLoop 29 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (29+2)) 29 1638819 3225600 107520 = true := boot7_13_bh2_192_pl.down

theorem boot7_13_bp29_186 : powLoop 29 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (29+2)) 30 56511 107520 107520 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_187 boot7_13_bh2_192

theorem boot7_13_bo_185 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 1 29 = true := testOdd_one (or_right_true boot7_13_bp29_186)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_197_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1751841 3440640) 59 33 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_197 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1751841 3440640) 59 33 = true := boot7_13_bo_197_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_198_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1751841 3440640) 93 151 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_198 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1751841 3440640) 93 151 = true := boot7_13_bo_198_pl.down

theorem boot7_13_bc_199 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 1751841 3440640) 152 33 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_197 boot7_13_bo_198

theorem boot7_13_bt_196 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2) 1751841 3440640 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_199

theorem boot7_13_bh1_195 : (Nat.ble 220000000000 1751841 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2) 1751841 3440640) = true := or_right_true boot7_13_bt_196

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_200_pl : PLift (powLoop 31 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2)) 29 1751841 3440640 107520 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_200 : powLoop 31 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2)) 29 1751841 3440640 107520 = true := boot7_13_bh2_200_pl.down

theorem boot7_13_bp31_194 : powLoop 31 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2)) 30 56511 107520 107520 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_195 boot7_13_bh2_200

theorem boot7_13_bo_193 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 1 31 = true := testOdd_one (or_right_true boot7_13_bp31_194)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_201_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 2 33 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_201 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 2 33 = true := boot7_13_bo_201_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_206_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2090907 4085760) 59 39 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_206 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2090907 4085760) 59 39 = true := boot7_13_bo_206_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_207_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2090907 4085760) 54 157 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_207 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2090907 4085760) 54 157 = true := boot7_13_bo_207_pl.down

theorem boot7_13_bc_208 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 5 2090907 4085760) 113 39 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_206 boot7_13_bo_207

theorem boot7_13_bt_205 : bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2) 2090907 4085760 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_208

theorem boot7_13_bh1_204 : (Nat.ble 220000000000 2090907 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2) 2090907 4085760) = true := or_right_true boot7_13_bt_205

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_209_pl : PLift (powLoop 37 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2)) 29 2090907 4085760 107520 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_209 : powLoop 37 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2)) 29 2090907 4085760 107520 = true := boot7_13_bh2_209_pl.down

theorem boot7_13_bp37_203 : powLoop 37 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (37+2)) 30 56511 107520 107520 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_204 boot7_13_bh2_209

theorem boot7_13_bo_202 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 1 37 = true := testOdd_one (or_right_true boot7_13_bp37_203)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_210_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 2 39 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_210 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 2 39 = true := boot7_13_bo_210_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_211_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 2 43 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_211 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 2 43 = true := boot7_13_bo_211_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_212_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 3 47 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_212 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 3 47 = true := boot7_13_bo_212_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_213_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 7 53 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_213 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 7 53 = true := boot7_13_bo_213_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_214_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 15 67 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_214 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 15 67 = true := boot7_13_bo_214_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_215_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 25 97 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_215 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 25 97 = true := boot7_13_bo_215_pl.down

theorem boot7_13_bc_216 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 3 25 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_184 boot7_13_bo_185

theorem boot7_13_bc_217 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 4 25 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_216 boot7_13_bo_193

theorem boot7_13_bc_218 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 6 25 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_217 boot7_13_bo_201

theorem boot7_13_bc_219 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 7 25 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_218 boot7_13_bo_202

theorem boot7_13_bc_220 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 9 25 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_219 boot7_13_bo_210

theorem boot7_13_bc_221 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 11 25 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_220 boot7_13_bo_211

theorem boot7_13_bc_222 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 14 25 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_221 boot7_13_bo_212

theorem boot7_13_bc_223 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 21 25 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_222 boot7_13_bo_213

theorem boot7_13_bc_224 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 36 25 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_223 boot7_13_bo_214

theorem boot7_13_bc_225 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 56511 107520) 61 25 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_224 boot7_13_bo_215

theorem boot7_13_bt_183 : bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (23+2) 56511 107520 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_225

theorem boot7_13_bh1_182 : (Nat.ble 220000000000 56511 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (23+2) 56511 107520) = true := or_right_true boot7_13_bt_183

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_226_pl : PLift (powLoop 23 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (23+2)) 29 56511 107520 4480 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_226 : powLoop 23 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (23+2)) 29 56511 107520 4480 = true := boot7_13_bh2_226_pl.down

theorem boot7_13_bp23_181 : powLoop 23 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (23+2)) 30 2457 4480 4480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_182 boot7_13_bh2_226

theorem boot7_13_bo_180 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 23 = true := testOdd_one (or_right_true boot7_13_bp23_181)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_227_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 2 25 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_227 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 2 25 = true := boot7_13_bo_227_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh1_234_pl : PLift ((Nat.ble 220000000000 2208843 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2) 2208843 4300800) = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh1_234 : (Nat.ble 220000000000 2208843 || bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2) 2208843 4300800) = true := boot7_13_bh1_234_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_235_pl : PLift (powLoop 31 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2)) 29 2208843 4300800 134400 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_235 : powLoop 31 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2)) 29 2208843 4300800 134400 = true := boot7_13_bh2_235_pl.down

theorem boot7_13_bp31_233 : powLoop 31 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 6 (31+2)) 30 71253 134400 134400 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_234 boot7_13_bh2_235

theorem boot7_13_bo_232 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 71253 134400) 1 31 = true := testOdd_one (or_right_true boot7_13_bp31_233)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_236_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 71253 134400) 5 33 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_236 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 71253 134400) 5 33 = true := boot7_13_bo_236_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_237_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 71253 134400) 8 43 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_237 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 71253 134400) 8 43 = true := boot7_13_bo_237_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_238_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 71253 134400) 34 59 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_238 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 71253 134400) 34 59 = true := boot7_13_bo_238_pl.down

theorem boot7_13_bc_239 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 71253 134400) 6 31 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_232 boot7_13_bo_236

theorem boot7_13_bc_240 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 71253 134400) 14 31 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_239 boot7_13_bo_237

theorem boot7_13_bc_241 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 71253 134400) 48 31 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_240 boot7_13_bo_238

theorem boot7_13_bt_231 : bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (29+2) 71253 134400 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_241

theorem boot7_13_bh1_230 : (Nat.ble 220000000000 71253 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (29+2) 71253 134400) = true := or_right_true boot7_13_bt_231

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_242_pl : PLift (powLoop 29 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (29+2)) 29 71253 134400 4480 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_242 : powLoop 29 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (29+2)) 29 71253 134400 4480 = true := boot7_13_bh2_242_pl.down

theorem boot7_13_bp29_229 : powLoop 29 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (29+2)) 30 2457 4480 4480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_230 boot7_13_bh2_242

theorem boot7_13_bo_228 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 29 = true := testOdd_one (or_right_true boot7_13_bp29_229)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_247_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 76167 143360) 5 33 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_247 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 76167 143360) 5 33 = true := boot7_13_bo_247_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_248_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 76167 143360) 9 43 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_248 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 76167 143360) 9 43 = true := boot7_13_bo_248_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_249_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 76167 143360) 29 61 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_249 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 76167 143360) 29 61 = true := boot7_13_bo_249_pl.down

theorem boot7_13_bc_250 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 76167 143360) 14 33 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_247 boot7_13_bo_248

theorem boot7_13_bc_251 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 76167 143360) 43 33 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_250 boot7_13_bo_249

theorem boot7_13_bt_246 : bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (31+2) 76167 143360 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_251

theorem boot7_13_bh1_245 : (Nat.ble 220000000000 76167 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (31+2) 76167 143360) = true := or_right_true boot7_13_bt_246

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_252_pl : PLift (powLoop 31 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (31+2)) 29 76167 143360 4480 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_252 : powLoop 31 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (31+2)) 29 76167 143360 4480 = true := boot7_13_bh2_252_pl.down

theorem boot7_13_bp31_244 : powLoop 31 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (31+2)) 30 2457 4480 4480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_245 boot7_13_bh2_252

theorem boot7_13_bo_243 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 31 = true := testOdd_one (or_right_true boot7_13_bp31_244)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_253_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 2 33 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_253 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 2 33 = true := boot7_13_bo_253_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_258_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 90909 170240) 11 39 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_258 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 90909 170240) 11 39 = true := boot7_13_bo_258_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_259_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 90909 170240) 26 61 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_259 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 90909 170240) 26 61 = true := boot7_13_bo_259_pl.down

theorem boot7_13_bc_260 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 6 90909 170240) 37 39 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_258 boot7_13_bo_259

theorem boot7_13_bt_257 : bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (37+2) 90909 170240 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_260

theorem boot7_13_bh1_256 : (Nat.ble 220000000000 90909 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (37+2) 90909 170240) = true := or_right_true boot7_13_bt_257

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_261_pl : PLift (powLoop 37 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (37+2)) 29 90909 170240 4480 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_261 : powLoop 37 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (37+2)) 29 90909 170240 4480 = true := boot7_13_bh2_261_pl.down

theorem boot7_13_bp37_255 : powLoop 37 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (37+2)) 30 2457 4480 4480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_256 boot7_13_bh2_261

theorem boot7_13_bo_254 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 37 = true := testOdd_one (or_right_true boot7_13_bp37_255)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_262_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 39 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_262 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 39 = true := boot7_13_bo_262_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh1_265_pl : PLift ((Nat.ble 220000000000 100737 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (41+2) 100737 188160) = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh1_265 : (Nat.ble 220000000000 100737 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (41+2) 100737 188160) = true := boot7_13_bh1_265_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_266_pl : PLift (powLoop 41 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (41+2)) 29 100737 188160 4480 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_266 : powLoop 41 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (41+2)) 29 100737 188160 4480 = true := boot7_13_bh2_266_pl.down

theorem boot7_13_bp41_264 : powLoop 41 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (41+2)) 30 2457 4480 4480 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_265 boot7_13_bh2_266

theorem boot7_13_bo_263 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 41 = true := testOdd_one (or_right_true boot7_13_bp41_264)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_267_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 2 43 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_267 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 2 43 = true := boot7_13_bo_267_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_268_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 47 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_268 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 1 47 = true := boot7_13_bo_268_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_269_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 5 49 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_269 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 5 49 = true := boot7_13_bo_269_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_270_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 19 59 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_270 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 19 59 = true := boot7_13_bo_270_pl.down

theorem boot7_13_bc_271 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 2 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_4 boot7_13_bo_5

theorem boot7_13_bc_272 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 3 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_271 boot7_13_bo_99

theorem boot7_13_bc_273 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 4 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_272 boot7_13_bo_179

theorem boot7_13_bc_274 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 5 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_273 boot7_13_bo_180

theorem boot7_13_bc_275 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 7 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_274 boot7_13_bo_227

theorem boot7_13_bc_276 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 8 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_275 boot7_13_bo_228

theorem boot7_13_bc_277 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 9 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_276 boot7_13_bo_243

theorem boot7_13_bc_278 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 11 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_277 boot7_13_bo_253

theorem boot7_13_bc_279 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 12 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_278 boot7_13_bo_254

theorem boot7_13_bc_280 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 13 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_279 boot7_13_bo_262

theorem boot7_13_bc_281 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 14 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_280 boot7_13_bo_263

theorem boot7_13_bc_282 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 16 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_281 boot7_13_bo_267

theorem boot7_13_bc_283 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 17 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_282 boot7_13_bo_268

theorem boot7_13_bc_284 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 22 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_283 boot7_13_bo_269

theorem boot7_13_bc_285 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 2457 4480) 41 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_284 boot7_13_bo_270

theorem boot7_13_b8_3 : bootstrap (caseMinM case7_13) (caseMult case7_13) 8 (case7_13.q+2) 2457 4480 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_285

theorem boot7_13_BL1h1_2 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 2457 || (bootBody case7_13) 2457 4480) = true := or_right_true boot7_13_b8_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_289_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 1 15 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_289 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 1 15 = true := boot7_13_bo_289_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh1_292_pl : PLift ((Nat.ble 220000000000 542997 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2) 542997 1054080) = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh1_292 : (Nat.ble 220000000000 542997 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2) 542997 1054080) = true := boot7_13_bh1_292_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_293_pl : PLift (powLoop 17 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2)) 29 542997 1054080 58560 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_293 : powLoop 17 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2)) 29 542997 1054080 58560 = true := boot7_13_bh2_293_pl.down

theorem boot7_13_bp17_291 : powLoop 17 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (17+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_292 boot7_13_bh2_293

theorem boot7_13_bo_290 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 1 17 = true := testOdd_one (or_right_true boot7_13_bp17_291)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh1_296_pl : PLift ((Nat.ble 220000000000 606879 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (19+2) 606879 1171200) = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh1_296 : (Nat.ble 220000000000 606879 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (19+2) 606879 1171200) = true := boot7_13_bh1_296_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_297_pl : PLift (powLoop 19 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (19+2)) 29 606879 1171200 58560 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_297 : powLoop 19 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (19+2)) 29 606879 1171200 58560 = true := boot7_13_bh2_297_pl.down

theorem boot7_13_bp19_295 : powLoop 19 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (19+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_296 boot7_13_bh2_297

theorem boot7_13_bo_294 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 1 19 = true := testOdd_one (or_right_true boot7_13_bp19_295)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_298_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 1 21 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_298 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 1 21 = true := boot7_13_bo_298_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh1_301_pl : PLift ((Nat.ble 220000000000 734643 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (23+2) 734643 1405440) = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh1_301 : (Nat.ble 220000000000 734643 || bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (23+2) 734643 1405440) = true := boot7_13_bh1_301_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bh2_302_pl : PLift (powLoop 23 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (23+2)) 29 734643 1405440 58560 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bh2_302 : powLoop 23 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (23+2)) 29 734643 1405440 58560 = true := boot7_13_bh2_302_pl.down

theorem boot7_13_bp23_300 : powLoop 23 220000000000 (bootstrap (caseMinM case7_13) (caseMult case7_13) 7 (23+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_bh1_301 boot7_13_bh2_302

theorem boot7_13_bo_299 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 1 23 = true := testOdd_one (or_right_true boot7_13_bp23_300)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_303_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 3 25 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_303 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 3 25 = true := boot7_13_bo_303_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_304_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 5 31 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_304 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 5 31 = true := boot7_13_bo_304_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_305_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 32 41 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_305 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 32 41 = true := boot7_13_bo_305_pl.down

theorem boot7_13_bc_306 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 2 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_289 boot7_13_bo_290

theorem boot7_13_bc_307 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 3 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_306 boot7_13_bo_294

theorem boot7_13_bc_308 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 4 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_307 boot7_13_bo_298

theorem boot7_13_bc_309 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 5 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_308 boot7_13_bo_299

theorem boot7_13_bc_310 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 8 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_309 boot7_13_bo_303

theorem boot7_13_bc_311 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 13 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_310 boot7_13_bo_304

theorem boot7_13_bc_312 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 31941 58560) 45 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_311 boot7_13_bo_305

theorem boot7_13_b8_288 : bootstrap (caseMinM case7_13) (caseMult case7_13) 8 (case7_13.q+2) 31941 58560 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_312

theorem boot7_13_BL1h1_287 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 31941 || (bootBody case7_13) 31941 58560) = true := or_right_true boot7_13_b8_288

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_316_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 415233 761600) 2 15 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_316 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 415233 761600) 2 15 = true := boot7_13_bo_316_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_317_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 415233 761600) 5 19 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_317 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 415233 761600) 5 19 = true := boot7_13_bo_317_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_bo_318_pl : PLift (testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 415233 761600) 31 29 = true) := ⟨by decide +kernel⟩
theorem boot7_13_bo_318 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 415233 761600) 31 29 = true := boot7_13_bo_318_pl.down

theorem boot7_13_bc_319 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 415233 761600) 7 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bo_316 boot7_13_bo_317

theorem boot7_13_bc_320 : testOdd (bootStepPred (caseMinM case7_13) (caseMult case7_13) 7 415233 761600) 38 15 = true := testOdd_split_eq (by decide) (by decide) boot7_13_bc_319 boot7_13_bo_318

theorem boot7_13_b8_315 : bootstrap (caseMinM case7_13) (caseMult case7_13) 8 (case7_13.q+2) 415233 761600 = true := boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot7_13_bc_320

theorem boot7_13_BL1h1_314 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 415233 || (bootBody case7_13) 415233 761600) = true := or_right_true boot7_13_b8_315

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot7_13_BL1h2_321_pl : PLift (powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (bootBody case7_13) 27 415233 761600 320 = true) := ⟨by decide +kernel⟩
theorem boot7_13_BL1h2_321 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (bootBody case7_13) 27 415233 761600 320 = true := boot7_13_BL1h2_321_pl.down

theorem boot7_13_BL1h2_313 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (bootBody case7_13) 28 31941 58560 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_BL1h1_314 boot7_13_BL1h2_321

theorem boot7_13_BL1h2_286 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (bootBody case7_13) 29 2457 4480 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_BL1h1_287 boot7_13_BL1h2_313

theorem boot7_13_btop_1 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (bootBody case7_13) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) boot7_13_BL1h1_2 boot7_13_BL1h2_286

theorem boot7_13 : scanBoot case7_13 = true := boot7_13_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_2_GL1h1_2_pl : PLift ((Nat.ble ((10^21-1)/(case7_13.q^2)+1) 2457 || (gapBody case7_13 2) 2457 4480) = true) := ⟨by decide +kernel⟩
theorem gap7_13_2_GL1h1_2 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 2457 || (gapBody case7_13 2) 2457 4480) = true := gap7_13_2_GL1h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_2_GL1h1_4_pl : PLift ((Nat.ble ((10^21-1)/(case7_13.q^2)+1) 31941 || (gapBody case7_13 2) 31941 58560) = true) := ⟨by decide +kernel⟩
theorem gap7_13_2_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 31941 || (gapBody case7_13 2) 31941 58560) = true := gap7_13_2_GL1h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_2_GL1h1_6_pl : PLift ((Nat.ble ((10^21-1)/(case7_13.q^2)+1) 415233 || (gapBody case7_13 2) 415233 761600) = true) := ⟨by decide +kernel⟩
theorem gap7_13_2_GL1h1_6 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 415233 || (gapBody case7_13 2) 415233 761600) = true := gap7_13_2_GL1h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_2_wo_10_pl : PLift (testOdd (walkStepPred 2 11 2 5398029 9901120) 11 15 = true) := ⟨by decide +kernel⟩
theorem gap7_13_2_wo_10 : testOdd (walkStepPred 2 11 2 5398029 9901120) 11 15 = true := gap7_13_2_wo_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_2_wo_11_pl : PLift (testOdd (walkStepPred 2 11 2 5398029 9901120) 27 37 = true) := ⟨by decide +kernel⟩
theorem gap7_13_2_wo_11 : testOdd (walkStepPred 2 11 2 5398029 9901120) 27 37 = true := gap7_13_2_wo_11_pl.down

theorem gap7_13_2_wc_12 : testOdd (walkStepPred 2 11 2 5398029 9901120) 38 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_2_wo_10 gap7_13_2_wo_11

theorem gap7_13_2_w12_9 : walk 2 12 2 (case7_13.q+2) 5398029 9901120 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_2_wc_12

theorem gap7_13_2_GL1h1_8 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 5398029 || (gapBody case7_13 2) 5398029 9901120) = true := or_right_true (or_right_true gap7_13_2_w12_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_2_GL1h2_13_pl : PLift (powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 2) 26 5398029 9901120 320 = true) := ⟨by decide +kernel⟩
theorem gap7_13_2_GL1h2_13 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 2) 26 5398029 9901120 320 = true := gap7_13_2_GL1h2_13_pl.down

theorem gap7_13_2_GL1h2_7 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 2) 27 415233 761600 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_2_GL1h1_8 gap7_13_2_GL1h2_13

theorem gap7_13_2_GL1h2_5 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 2) 28 31941 58560 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_2_GL1h1_6 gap7_13_2_GL1h2_7

theorem gap7_13_2_GL1h2_3 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 2) 29 2457 4480 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_2_GL1h1_4 gap7_13_2_GL1h2_5

theorem gap7_13_2_gtop_1 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 2) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_2_GL1h1_2 gap7_13_2_GL1h2_3

theorem gap7_13_2 : scanGap case7_13 2 = true := gap7_13_2_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_5_gtop_1_pl : PLift (powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 5) 30 189 320 320 = true) := ⟨by decide +kernel⟩
theorem gap7_13_5_gtop_1 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 5) 30 189 320 320 = true := gap7_13_5_gtop_1_pl.down

theorem gap7_13_5 : scanGap case7_13 5 = true := gap7_13_5_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_GL1h1_2_pl : PLift ((Nat.ble ((10^21-1)/(case7_13.q^2)+1) 2457 || (gapBody case7_13 6) 2457 4480) = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_GL1h1_2 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 2457 || (gapBody case7_13 6) 2457 4480) = true := gap7_13_6_GL1h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_6_pl : PLift (testOdd (walkStepPred 6 11 2 31941 58560) 1 15 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_6 : testOdd (walkStepPred 6 11 2 31941 58560) 1 15 = true := gap7_13_6_wo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wh1_9_pl : PLift ((Nat.ble ((10^21-1)/17+1) 542997 || walk 6 11 1 (17+2) 542997 1054080) = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wh1_9 : (Nat.ble ((10^21-1)/17+1) 542997 || walk 6 11 1 (17+2) 542997 1054080) = true := gap7_13_6_wh1_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_13_pl : PLift (testOdd (walkStepPred 6 10 1 9230949 17977920) 26 39 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_13 : testOdd (walkStepPred 6 10 1 9230949 17977920) 26 39 = true := gap7_13_6_wo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_14_pl : PLift (testOdd (walkStepPred 6 10 1 9230949 17977920) 72 91 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_14 : testOdd (walkStepPred 6 10 1 9230949 17977920) 72 91 = true := gap7_13_6_wo_14_pl.down

theorem gap7_13_6_wc_15 : testOdd (walkStepPred 6 10 1 9230949 17977920) 98 39 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wo_13 gap7_13_6_wo_14

theorem gap7_13_6_wk_12 : walk 6 11 1 (17+2) 9230949 17977920 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_6_wc_15

theorem gap7_13_6_wh1_11 : (Nat.ble ((10^21-1)/17+1) 9230949 || walk 6 11 1 (17+2) 9230949 17977920) = true := or_right_true gap7_13_6_wk_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wh2_16_pl : PLift (powLoop 17 ((10^21-1)/17+1) (walk 6 11 1 (17+2)) 28 9230949 17977920 58560 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wh2_16 : powLoop 17 ((10^21-1)/17+1) (walk 6 11 1 (17+2)) 28 9230949 17977920 58560 = true := gap7_13_6_wh2_16_pl.down

theorem gap7_13_6_wh2_10 : powLoop 17 ((10^21-1)/17+1) (walk 6 11 1 (17+2)) 29 542997 1054080 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_wh1_11 gap7_13_6_wh2_16

theorem gap7_13_6_wp17_8 : powLoop 17 ((10^21-1)/17+1) (walk 6 11 1 (17+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_wh1_9 gap7_13_6_wh2_10

theorem gap7_13_6_wo_7 : testOdd (walkStepPred 6 11 2 31941 58560) 1 17 = true := testOdd_one (or_right_true gap7_13_6_wp17_8)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_21_pl : PLift (testOdd (walkStepPred 6 10 1 606879 1171200) 1 29 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_21 : testOdd (walkStepPred 6 10 1 606879 1171200) 1 29 = true := gap7_13_6_wo_21_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_26_pl : PLift (testOdd (walkStepPred 6 9 0 18813249 37478400) 14 255 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_26 : testOdd (walkStepPred 6 9 0 18813249 37478400) 14 255 = true := gap7_13_6_wo_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_27_pl : PLift (testOdd (walkStepPred 6 9 0 18813249 37478400) 24 283 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_27 : testOdd (walkStepPred 6 9 0 18813249 37478400) 24 283 = true := gap7_13_6_wo_27_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_28_pl : PLift (testOdd (walkStepPred 6 9 0 18813249 37478400) 39 331 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_28 : testOdd (walkStepPred 6 9 0 18813249 37478400) 39 331 = true := gap7_13_6_wo_28_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_29_pl : PLift (testOdd (walkStepPred 6 9 0 18813249 37478400) 45 409 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_29 : testOdd (walkStepPred 6 9 0 18813249 37478400) 45 409 = true := gap7_13_6_wo_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_30_pl : PLift (testOdd (walkStepPred 6 9 0 18813249 37478400) 96 499 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_30 : testOdd (walkStepPred 6 9 0 18813249 37478400) 96 499 = true := gap7_13_6_wo_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_31_pl : PLift (testOdd (walkStepPred 6 9 0 18813249 37478400) 165 691 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_31 : testOdd (walkStepPred 6 9 0 18813249 37478400) 165 691 = true := gap7_13_6_wo_31_pl.down

theorem gap7_13_6_wc_32 : testOdd (walkStepPred 6 9 0 18813249 37478400) 38 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wo_26 gap7_13_6_wo_27

theorem gap7_13_6_wc_33 : testOdd (walkStepPred 6 9 0 18813249 37478400) 77 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_32 gap7_13_6_wo_28

theorem gap7_13_6_wc_34 : testOdd (walkStepPred 6 9 0 18813249 37478400) 122 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_33 gap7_13_6_wo_29

theorem gap7_13_6_wc_35 : testOdd (walkStepPred 6 9 0 18813249 37478400) 218 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_34 gap7_13_6_wo_30

theorem gap7_13_6_wc_36 : testOdd (walkStepPred 6 9 0 18813249 37478400) 383 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_35 gap7_13_6_wo_31

theorem gap7_13_6_wk_25 : walk 6 10 0 (31+2) 18813249 37478400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_6_wc_36

theorem gap7_13_6_wh1_24 : (Nat.ble ((10^21-1)/31+1) 18813249 || walk 6 10 0 (31+2) 18813249 37478400) = true := or_right_true gap7_13_6_wk_25

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wh2_37_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 29 18813249 37478400 1171200 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wh2_37 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 29 18813249 37478400 1171200 = true := gap7_13_6_wh2_37_pl.down

theorem gap7_13_6_wp31_23 : powLoop 31 ((10^21-1)/31+1) (walk 6 10 0 (31+2)) 30 606879 1171200 1171200 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_wh1_24 gap7_13_6_wh2_37

theorem gap7_13_6_wo_22 : testOdd (walkStepPred 6 10 1 606879 1171200) 1 31 = true := testOdd_one (or_right_true gap7_13_6_wp31_23)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_38_pl : PLift (testOdd (walkStepPred 6 10 1 606879 1171200) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_38 : testOdd (walkStepPred 6 10 1 606879 1171200) 5 33 = true := gap7_13_6_wo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_43_pl : PLift (testOdd (walkStepPred 6 9 0 26095797 51532800) 42 79 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_43 : testOdd (walkStepPred 6 9 0 26095797 51532800) 42 79 = true := gap7_13_6_wo_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_44_pl : PLift (testOdd (walkStepPred 6 9 0 26095797 51532800) 119 163 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_44 : testOdd (walkStepPred 6 9 0 26095797 51532800) 119 163 = true := gap7_13_6_wo_44_pl.down

theorem gap7_13_6_wc_45 : testOdd (walkStepPred 6 9 0 26095797 51532800) 161 79 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wo_43 gap7_13_6_wo_44

theorem gap7_13_6_wk_42 : walk 6 10 0 (43+2) 26095797 51532800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_6_wc_45

theorem gap7_13_6_wh1_41 : (Nat.ble ((10^21-1)/43+1) 26095797 || walk 6 10 0 (43+2) 26095797 51532800) = true := or_right_true gap7_13_6_wk_42

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wh2_46_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 6 10 0 (43+2)) 29 26095797 51532800 1171200 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wh2_46 : powLoop 43 ((10^21-1)/43+1) (walk 6 10 0 (43+2)) 29 26095797 51532800 1171200 = true := gap7_13_6_wh2_46_pl.down

theorem gap7_13_6_wp43_40 : powLoop 43 ((10^21-1)/43+1) (walk 6 10 0 (43+2)) 30 606879 1171200 1171200 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_wh1_41 gap7_13_6_wh2_46

theorem gap7_13_6_wo_39 : testOdd (walkStepPred 6 10 1 606879 1171200) 1 43 = true := testOdd_one (or_right_true gap7_13_6_wp43_40)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_47_pl : PLift (testOdd (walkStepPred 6 10 1 606879 1171200) 2 45 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_47 : testOdd (walkStepPred 6 10 1 606879 1171200) 2 45 = true := gap7_13_6_wo_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_52_pl : PLift (testOdd (walkStepPred 6 9 0 29737071 58560000) 31 65 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_52 : testOdd (walkStepPred 6 9 0 29737071 58560000) 31 65 = true := gap7_13_6_wo_52_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_53_pl : PLift (testOdd (walkStepPred 6 9 0 29737071 58560000) 102 127 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_53 : testOdd (walkStepPred 6 9 0 29737071 58560000) 102 127 = true := gap7_13_6_wo_53_pl.down

theorem gap7_13_6_wc_54 : testOdd (walkStepPred 6 9 0 29737071 58560000) 133 65 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wo_52 gap7_13_6_wo_53

theorem gap7_13_6_wk_51 : walk 6 10 0 (49+2) 29737071 58560000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_6_wc_54

theorem gap7_13_6_wh1_50 : (Nat.ble ((10^21-1)/49+1) 29737071 || walk 6 10 0 (49+2) 29737071 58560000) = true := or_right_true gap7_13_6_wk_51

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wh2_55_pl : PLift (powLoop 49 ((10^21-1)/49+1) (walk 6 10 0 (49+2)) 29 29737071 58560000 1171200 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wh2_55 : powLoop 49 ((10^21-1)/49+1) (walk 6 10 0 (49+2)) 29 29737071 58560000 1171200 = true := gap7_13_6_wh2_55_pl.down

theorem gap7_13_6_wp49_49 : powLoop 49 ((10^21-1)/49+1) (walk 6 10 0 (49+2)) 30 606879 1171200 1171200 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_wh1_50 gap7_13_6_wh2_55

theorem gap7_13_6_wo_48 : testOdd (walkStepPred 6 10 1 606879 1171200) 1 49 = true := testOdd_one (or_right_true gap7_13_6_wp49_49)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_56_pl : PLift (testOdd (walkStepPred 6 10 1 606879 1171200) 11 51 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_56 : testOdd (walkStepPred 6 10 1 606879 1171200) 11 51 = true := gap7_13_6_wo_56_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_57_pl : PLift (testOdd (walkStepPred 6 10 1 606879 1171200) 18 73 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_57 : testOdd (walkStepPred 6 10 1 606879 1171200) 18 73 = true := gap7_13_6_wo_57_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_58_pl : PLift (testOdd (walkStepPred 6 10 1 606879 1171200) 33 109 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_58 : testOdd (walkStepPred 6 10 1 606879 1171200) 33 109 = true := gap7_13_6_wo_58_pl.down

theorem gap7_13_6_wc_59 : testOdd (walkStepPred 6 10 1 606879 1171200) 2 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wo_21 gap7_13_6_wo_22

theorem gap7_13_6_wc_60 : testOdd (walkStepPred 6 10 1 606879 1171200) 7 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_59 gap7_13_6_wo_38

theorem gap7_13_6_wc_61 : testOdd (walkStepPred 6 10 1 606879 1171200) 8 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_60 gap7_13_6_wo_39

theorem gap7_13_6_wc_62 : testOdd (walkStepPred 6 10 1 606879 1171200) 10 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_61 gap7_13_6_wo_47

theorem gap7_13_6_wc_63 : testOdd (walkStepPred 6 10 1 606879 1171200) 11 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_62 gap7_13_6_wo_48

theorem gap7_13_6_wc_64 : testOdd (walkStepPred 6 10 1 606879 1171200) 22 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_63 gap7_13_6_wo_56

theorem gap7_13_6_wc_65 : testOdd (walkStepPred 6 10 1 606879 1171200) 40 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_64 gap7_13_6_wo_57

theorem gap7_13_6_wc_66 : testOdd (walkStepPred 6 10 1 606879 1171200) 73 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_65 gap7_13_6_wo_58

theorem gap7_13_6_wk_20 : walk 6 11 1 (19+2) 606879 1171200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_6_wc_66

theorem gap7_13_6_wh1_19 : (Nat.ble ((10^21-1)/19+1) 606879 || walk 6 11 1 (19+2) 606879 1171200) = true := or_right_true gap7_13_6_wk_20

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wh2_67_pl : PLift (powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 29 606879 1171200 58560 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wh2_67 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 29 606879 1171200 58560 = true := gap7_13_6_wh2_67_pl.down

theorem gap7_13_6_wp19_18 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_wh1_19 gap7_13_6_wh2_67

theorem gap7_13_6_wo_17 : testOdd (walkStepPred 6 11 2 31941 58560) 1 19 = true := testOdd_one (or_right_true gap7_13_6_wp19_18)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_68_pl : PLift (testOdd (walkStepPred 6 11 2 31941 58560) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_68 : testOdd (walkStepPred 6 11 2 31941 58560) 5 21 = true := gap7_13_6_wo_68_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_73_pl : PLift (testOdd (walkStepPred 6 10 1 990171 1873920) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_73 : testOdd (walkStepPred 6 10 1 990171 1873920) 5 33 = true := gap7_13_6_wo_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_74_pl : PLift (testOdd (walkStepPred 6 10 1 990171 1873920) 12 43 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_74 : testOdd (walkStepPred 6 10 1 990171 1873920) 12 43 = true := gap7_13_6_wo_74_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_75_pl : PLift (testOdd (walkStepPred 6 10 1 990171 1873920) 33 67 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_75 : testOdd (walkStepPred 6 10 1 990171 1873920) 33 67 = true := gap7_13_6_wo_75_pl.down

theorem gap7_13_6_wc_76 : testOdd (walkStepPred 6 10 1 990171 1873920) 17 33 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wo_73 gap7_13_6_wo_74

theorem gap7_13_6_wc_77 : testOdd (walkStepPred 6 10 1 990171 1873920) 50 33 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_76 gap7_13_6_wo_75

theorem gap7_13_6_wk_72 : walk 6 11 1 (31+2) 990171 1873920 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_6_wc_77

theorem gap7_13_6_wh1_71 : (Nat.ble ((10^21-1)/31+1) 990171 || walk 6 11 1 (31+2) 990171 1873920) = true := or_right_true gap7_13_6_wk_72

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wh2_78_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 29 990171 1873920 58560 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wh2_78 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 29 990171 1873920 58560 = true := gap7_13_6_wh2_78_pl.down

theorem gap7_13_6_wp31_70 : powLoop 31 ((10^21-1)/31+1) (walk 6 11 1 (31+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_wh1_71 gap7_13_6_wh2_78

theorem gap7_13_6_wo_69 : testOdd (walkStepPred 6 11 2 31941 58560) 1 31 = true := testOdd_one (or_right_true gap7_13_6_wp31_70)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_79_pl : PLift (testOdd (walkStepPred 6 11 2 31941 58560) 2 33 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_79 : testOdd (walkStepPred 6 11 2 31941 58560) 2 33 = true := gap7_13_6_wo_79_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wh1_82_pl : PLift ((Nat.ble ((10^21-1)/37+1) 1181817 || walk 6 11 1 (37+2) 1181817 2225280) = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wh1_82 : (Nat.ble ((10^21-1)/37+1) 1181817 || walk 6 11 1 (37+2) 1181817 2225280) = true := gap7_13_6_wh1_82_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wh2_83_pl : PLift (powLoop 37 ((10^21-1)/37+1) (walk 6 11 1 (37+2)) 29 1181817 2225280 58560 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wh2_83 : powLoop 37 ((10^21-1)/37+1) (walk 6 11 1 (37+2)) 29 1181817 2225280 58560 = true := gap7_13_6_wh2_83_pl.down

theorem gap7_13_6_wp37_81 : powLoop 37 ((10^21-1)/37+1) (walk 6 11 1 (37+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_wh1_82 gap7_13_6_wh2_83

theorem gap7_13_6_wo_80 : testOdd (walkStepPred 6 11 2 31941 58560) 1 37 = true := testOdd_one (or_right_true gap7_13_6_wp37_81)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_84_pl : PLift (testOdd (walkStepPred 6 11 2 31941 58560) 5 39 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_84 : testOdd (walkStepPred 6 11 2 31941 58560) 5 39 = true := gap7_13_6_wo_84_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_85_pl : PLift (testOdd (walkStepPred 6 11 2 31941 58560) 28 49 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_85 : testOdd (walkStepPred 6 11 2 31941 58560) 28 49 = true := gap7_13_6_wo_85_pl.down

theorem gap7_13_6_wc_86 : testOdd (walkStepPred 6 11 2 31941 58560) 2 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wo_6 gap7_13_6_wo_7

theorem gap7_13_6_wc_87 : testOdd (walkStepPred 6 11 2 31941 58560) 3 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_86 gap7_13_6_wo_17

theorem gap7_13_6_wc_88 : testOdd (walkStepPred 6 11 2 31941 58560) 8 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_87 gap7_13_6_wo_68

theorem gap7_13_6_wc_89 : testOdd (walkStepPred 6 11 2 31941 58560) 9 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_88 gap7_13_6_wo_69

theorem gap7_13_6_wc_90 : testOdd (walkStepPred 6 11 2 31941 58560) 11 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_89 gap7_13_6_wo_79

theorem gap7_13_6_wc_91 : testOdd (walkStepPred 6 11 2 31941 58560) 12 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_90 gap7_13_6_wo_80

theorem gap7_13_6_wc_92 : testOdd (walkStepPred 6 11 2 31941 58560) 17 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_91 gap7_13_6_wo_84

theorem gap7_13_6_wc_93 : testOdd (walkStepPred 6 11 2 31941 58560) 45 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_92 gap7_13_6_wo_85

theorem gap7_13_6_w12_5 : walk 6 12 2 (case7_13.q+2) 31941 58560 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_6_wc_93

theorem gap7_13_6_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 31941 || (gapBody case7_13 6) 31941 58560) = true := or_right_true (or_right_true gap7_13_6_w12_5)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_GL1h1_95_pl : PLift ((Nat.ble ((10^21-1)/(case7_13.q^2)+1) 415233 || (gapBody case7_13 6) 415233 761600) = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_GL1h1_95 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 415233 || (gapBody case7_13 6) 415233 761600) = true := gap7_13_6_GL1h1_95_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_99_pl : PLift (testOdd (walkStepPred 6 11 2 5398029 9901120) 2 15 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_99 : testOdd (walkStepPred 6 11 2 5398029 9901120) 2 15 = true := gap7_13_6_wo_99_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wh1_102_pl : PLift ((Nat.ble ((10^21-1)/19+1) 102562551 || walk 6 11 1 (19+2) 102562551 198022400) = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wh1_102 : (Nat.ble ((10^21-1)/19+1) 102562551 || walk 6 11 1 (19+2) 102562551 198022400) = true := gap7_13_6_wh1_102_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wh2_103_pl : PLift (powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 29 102562551 198022400 9901120 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wh2_103 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 29 102562551 198022400 9901120 = true := gap7_13_6_wh2_103_pl.down

theorem gap7_13_6_wp19_101 : powLoop 19 ((10^21-1)/19+1) (walk 6 11 1 (19+2)) 30 5398029 9901120 9901120 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_wh1_102 gap7_13_6_wh2_103

theorem gap7_13_6_wo_100 : testOdd (walkStepPred 6 11 2 5398029 9901120) 1 19 = true := testOdd_one (or_right_true gap7_13_6_wp19_101)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_104_pl : PLift (testOdd (walkStepPred 6 11 2 5398029 9901120) 5 21 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_104 : testOdd (walkStepPred 6 11 2 5398029 9901120) 5 21 = true := gap7_13_6_wo_104_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_105_pl : PLift (testOdd (walkStepPred 6 11 2 5398029 9901120) 8 31 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_105 : testOdd (walkStepPred 6 11 2 5398029 9901120) 8 31 = true := gap7_13_6_wo_105_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_wo_106_pl : PLift (testOdd (walkStepPred 6 11 2 5398029 9901120) 22 47 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_wo_106 : testOdd (walkStepPred 6 11 2 5398029 9901120) 22 47 = true := gap7_13_6_wo_106_pl.down

theorem gap7_13_6_wc_107 : testOdd (walkStepPred 6 11 2 5398029 9901120) 3 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wo_99 gap7_13_6_wo_100

theorem gap7_13_6_wc_108 : testOdd (walkStepPred 6 11 2 5398029 9901120) 8 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_107 gap7_13_6_wo_104

theorem gap7_13_6_wc_109 : testOdd (walkStepPred 6 11 2 5398029 9901120) 16 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_108 gap7_13_6_wo_105

theorem gap7_13_6_wc_110 : testOdd (walkStepPred 6 11 2 5398029 9901120) 38 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_6_wc_109 gap7_13_6_wo_106

theorem gap7_13_6_w12_98 : walk 6 12 2 (case7_13.q+2) 5398029 9901120 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_6_wc_110

theorem gap7_13_6_GL1h1_97 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 5398029 || (gapBody case7_13 6) 5398029 9901120) = true := or_right_true (or_right_true gap7_13_6_w12_98)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_6_GL1h2_111_pl : PLift (powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 6) 26 5398029 9901120 320 = true) := ⟨by decide +kernel⟩
theorem gap7_13_6_GL1h2_111 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 6) 26 5398029 9901120 320 = true := gap7_13_6_GL1h2_111_pl.down

theorem gap7_13_6_GL1h2_96 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 6) 27 415233 761600 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_GL1h1_97 gap7_13_6_GL1h2_111

theorem gap7_13_6_GL1h2_94 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 6) 28 31941 58560 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_GL1h1_95 gap7_13_6_GL1h2_96

theorem gap7_13_6_GL1h2_3 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 6) 29 2457 4480 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_GL1h1_4 gap7_13_6_GL1h2_94

theorem gap7_13_6_gtop_1 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 6) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_6_GL1h1_2 gap7_13_6_GL1h2_3

theorem gap7_13_6 : scanGap case7_13 6 = true := gap7_13_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_15_gtop_1_pl : PLift (powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 15) 30 189 320 320 = true) := ⟨by decide +kernel⟩
theorem gap7_13_15_gtop_1 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 15) 30 189 320 320 = true := gap7_13_15_gtop_1_pl.down

theorem gap7_13_15 : scanGap case7_13 15 = true := gap7_13_15_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_GL1h1_2_pl : PLift ((Nat.ble ((10^21-1)/(case7_13.q^2)+1) 2457 || (gapBody case7_13 18) 2457 4480) = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_GL1h1_2 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 2457 || (gapBody case7_13 18) 2457 4480) = true := gap7_13_18_GL1h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_6_pl : PLift (testOdd (walkStepPred 18 11 2 31941 58560) 1 15 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_6 : testOdd (walkStepPred 18 11 2 31941 58560) 1 15 = true := gap7_13_18_wo_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh1_9_pl : PLift ((Nat.ble ((10^21-1)/17+1) 542997 || walk 18 11 1 (17+2) 542997 1054080) = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh1_9 : (Nat.ble ((10^21-1)/17+1) 542997 || walk 18 11 1 (17+2) 542997 1054080) = true := gap7_13_18_wh1_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_13_pl : PLift (testOdd (walkStepPred 18 10 1 9230949 17977920) 4 39 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_13 : testOdd (walkStepPred 18 10 1 9230949 17977920) 4 39 = true := gap7_13_18_wo_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_14_pl : PLift (testOdd (walkStepPred 18 10 1 9230949 17977920) 1 47 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_14 : testOdd (walkStepPred 18 10 1 9230949 17977920) 1 47 = true := gap7_13_18_wo_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_15_pl : PLift (testOdd (walkStepPred 18 10 1 9230949 17977920) 15 49 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_15 : testOdd (walkStepPred 18 10 1 9230949 17977920) 15 49 = true := gap7_13_18_wo_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_16_pl : PLift (testOdd (walkStepPred 18 10 1 9230949 17977920) 17 79 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_16 : testOdd (walkStepPred 18 10 1 9230949 17977920) 17 79 = true := gap7_13_18_wo_16_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_17_pl : PLift (testOdd (walkStepPred 18 10 1 9230949 17977920) 61 113 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_17 : testOdd (walkStepPred 18 10 1 9230949 17977920) 61 113 = true := gap7_13_18_wo_17_pl.down

theorem gap7_13_18_wc_18 : testOdd (walkStepPred 18 10 1 9230949 17977920) 5 39 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_13 gap7_13_18_wo_14

theorem gap7_13_18_wc_19 : testOdd (walkStepPred 18 10 1 9230949 17977920) 20 39 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_18 gap7_13_18_wo_15

theorem gap7_13_18_wc_20 : testOdd (walkStepPred 18 10 1 9230949 17977920) 37 39 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_19 gap7_13_18_wo_16

theorem gap7_13_18_wc_21 : testOdd (walkStepPred 18 10 1 9230949 17977920) 98 39 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_20 gap7_13_18_wo_17

theorem gap7_13_18_wk_12 : walk 18 11 1 (17+2) 9230949 17977920 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_21

theorem gap7_13_18_wh1_11 : (Nat.ble ((10^21-1)/17+1) 9230949 || walk 18 11 1 (17+2) 9230949 17977920) = true := or_right_true gap7_13_18_wk_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_22_pl : PLift (powLoop 17 ((10^21-1)/17+1) (walk 18 11 1 (17+2)) 28 9230949 17977920 58560 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_22 : powLoop 17 ((10^21-1)/17+1) (walk 18 11 1 (17+2)) 28 9230949 17977920 58560 = true := gap7_13_18_wh2_22_pl.down

theorem gap7_13_18_wh2_10 : powLoop 17 ((10^21-1)/17+1) (walk 18 11 1 (17+2)) 29 542997 1054080 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_11 gap7_13_18_wh2_22

theorem gap7_13_18_wp17_8 : powLoop 17 ((10^21-1)/17+1) (walk 18 11 1 (17+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_9 gap7_13_18_wh2_10

theorem gap7_13_18_wo_7 : testOdd (walkStepPred 18 11 2 31941 58560) 1 17 = true := testOdd_one (or_right_true gap7_13_18_wp17_8)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_31_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 27 559 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_31 : testOdd (walkStepPred 18 9 0 17599491 35136000) 27 559 = true := gap7_13_18_wo_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_32_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 24 613 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_32 : testOdd (walkStepPred 18 9 0 17599491 35136000) 24 613 = true := gap7_13_18_wo_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_33_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 36 661 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_33 : testOdd (walkStepPred 18 9 0 17599491 35136000) 36 661 = true := gap7_13_18_wo_33_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_34_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 27 733 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_34 : testOdd (walkStepPred 18 9 0 17599491 35136000) 27 733 = true := gap7_13_18_wo_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_35_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 21 787 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_35 : testOdd (walkStepPred 18 9 0 17599491 35136000) 21 787 = true := gap7_13_18_wo_35_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_36_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 39 829 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_36 : testOdd (walkStepPred 18 9 0 17599491 35136000) 39 829 = true := gap7_13_18_wo_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_37_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 42 907 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_37 : testOdd (walkStepPred 18 9 0 17599491 35136000) 42 907 = true := gap7_13_18_wo_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_38_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 21 991 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_38 : testOdd (walkStepPred 18 9 0 17599491 35136000) 21 991 = true := gap7_13_18_wo_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_39_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 27 1033 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_39 : testOdd (walkStepPred 18 9 0 17599491 35136000) 27 1033 = true := gap7_13_18_wo_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_40_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 21 1087 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_40 : testOdd (walkStepPred 18 9 0 17599491 35136000) 21 1087 = true := gap7_13_18_wo_40_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_41_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 42 1129 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_41 : testOdd (walkStepPred 18 9 0 17599491 35136000) 42 1129 = true := gap7_13_18_wo_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_42_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 42 1213 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_42 : testOdd (walkStepPred 18 9 0 17599491 35136000) 42 1213 = true := gap7_13_18_wo_42_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_43_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 63 1297 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_43 : testOdd (walkStepPred 18 9 0 17599491 35136000) 63 1297 = true := gap7_13_18_wo_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_44_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 54 1423 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_44 : testOdd (walkStepPred 18 9 0 17599491 35136000) 54 1423 = true := gap7_13_18_wo_44_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_45_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 69 1531 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_45 : testOdd (walkStepPred 18 9 0 17599491 35136000) 69 1531 = true := gap7_13_18_wo_45_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_46_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 116 1669 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_46 : testOdd (walkStepPred 18 9 0 17599491 35136000) 116 1669 = true := gap7_13_18_wo_46_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_47_pl : PLift (testOdd (walkStepPred 18 9 0 17599491 35136000) 168 1901 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_47 : testOdd (walkStepPred 18 9 0 17599491 35136000) 168 1901 = true := gap7_13_18_wo_47_pl.down

theorem gap7_13_18_wc_48 : testOdd (walkStepPred 18 9 0 17599491 35136000) 51 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_31 gap7_13_18_wo_32

theorem gap7_13_18_wc_49 : testOdd (walkStepPred 18 9 0 17599491 35136000) 87 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_48 gap7_13_18_wo_33

theorem gap7_13_18_wc_50 : testOdd (walkStepPred 18 9 0 17599491 35136000) 114 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_49 gap7_13_18_wo_34

theorem gap7_13_18_wc_51 : testOdd (walkStepPred 18 9 0 17599491 35136000) 135 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_50 gap7_13_18_wo_35

theorem gap7_13_18_wc_52 : testOdd (walkStepPred 18 9 0 17599491 35136000) 174 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_51 gap7_13_18_wo_36

theorem gap7_13_18_wc_53 : testOdd (walkStepPred 18 9 0 17599491 35136000) 216 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_52 gap7_13_18_wo_37

theorem gap7_13_18_wc_54 : testOdd (walkStepPred 18 9 0 17599491 35136000) 237 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_53 gap7_13_18_wo_38

theorem gap7_13_18_wc_55 : testOdd (walkStepPred 18 9 0 17599491 35136000) 264 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_54 gap7_13_18_wo_39

theorem gap7_13_18_wc_56 : testOdd (walkStepPred 18 9 0 17599491 35136000) 285 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_55 gap7_13_18_wo_40

theorem gap7_13_18_wc_57 : testOdd (walkStepPred 18 9 0 17599491 35136000) 327 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_56 gap7_13_18_wo_41

theorem gap7_13_18_wc_58 : testOdd (walkStepPred 18 9 0 17599491 35136000) 369 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_57 gap7_13_18_wo_42

theorem gap7_13_18_wc_59 : testOdd (walkStepPred 18 9 0 17599491 35136000) 432 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_58 gap7_13_18_wo_43

theorem gap7_13_18_wc_60 : testOdd (walkStepPred 18 9 0 17599491 35136000) 486 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_59 gap7_13_18_wo_44

theorem gap7_13_18_wc_61 : testOdd (walkStepPred 18 9 0 17599491 35136000) 555 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_60 gap7_13_18_wo_45

theorem gap7_13_18_wc_62 : testOdd (walkStepPred 18 9 0 17599491 35136000) 671 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_61 gap7_13_18_wo_46

theorem gap7_13_18_wc_63 : testOdd (walkStepPred 18 9 0 17599491 35136000) 839 559 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_62 gap7_13_18_wo_47

theorem gap7_13_18_wk_30 : walk 18 10 0 (29+2) 17599491 35136000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_63

theorem gap7_13_18_wh1_29 : (Nat.ble ((10^21-1)/29+1) 17599491 || walk 18 10 0 (29+2) 17599491 35136000) = true := or_right_true gap7_13_18_wk_30

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_64_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 18 10 0 (29+2)) 29 17599491 35136000 1171200 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_64 : powLoop 29 ((10^21-1)/29+1) (walk 18 10 0 (29+2)) 29 17599491 35136000 1171200 = true := gap7_13_18_wh2_64_pl.down

theorem gap7_13_18_wp29_28 : powLoop 29 ((10^21-1)/29+1) (walk 18 10 0 (29+2)) 30 606879 1171200 1171200 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_29 gap7_13_18_wh2_64

theorem gap7_13_18_wo_27 : testOdd (walkStepPred 18 10 1 606879 1171200) 1 29 = true := testOdd_one (or_right_true gap7_13_18_wp29_28)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_69_pl : PLift (testOdd (walkStepPred 18 9 0 18813249 37478400) 4 255 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_69 : testOdd (walkStepPred 18 9 0 18813249 37478400) 4 255 = true := gap7_13_18_wo_69_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_70_pl : PLift (testOdd (walkStepPred 18 9 0 18813249 37478400) 9 263 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_70 : testOdd (walkStepPred 18 9 0 18813249 37478400) 9 263 = true := gap7_13_18_wo_70_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_71_pl : PLift (testOdd (walkStepPred 18 9 0 18813249 37478400) 16 281 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_71 : testOdd (walkStepPred 18 9 0 18813249 37478400) 16 281 = true := gap7_13_18_wo_71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_72_pl : PLift (testOdd (walkStepPred 18 9 0 18813249 37478400) 17 313 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_72 : testOdd (walkStepPred 18 9 0 18813249 37478400) 17 313 = true := gap7_13_18_wo_72_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_73_pl : PLift (testOdd (walkStepPred 18 9 0 18813249 37478400) 18 347 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_73 : testOdd (walkStepPred 18 9 0 18813249 37478400) 18 347 = true := gap7_13_18_wo_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_74_pl : PLift (testOdd (walkStepPred 18 9 0 18813249 37478400) 28 383 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_74 : testOdd (walkStepPred 18 9 0 18813249 37478400) 28 383 = true := gap7_13_18_wo_74_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_75_pl : PLift (testOdd (walkStepPred 18 9 0 18813249 37478400) 26 439 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_75 : testOdd (walkStepPred 18 9 0 18813249 37478400) 26 439 = true := gap7_13_18_wo_75_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_76_pl : PLift (testOdd (walkStepPred 18 9 0 18813249 37478400) 43 491 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_76 : testOdd (walkStepPred 18 9 0 18813249 37478400) 43 491 = true := gap7_13_18_wo_76_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_77_pl : PLift (testOdd (walkStepPred 18 9 0 18813249 37478400) 57 577 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_77 : testOdd (walkStepPred 18 9 0 18813249 37478400) 57 577 = true := gap7_13_18_wo_77_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_78_pl : PLift (testOdd (walkStepPred 18 9 0 18813249 37478400) 165 691 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_78 : testOdd (walkStepPred 18 9 0 18813249 37478400) 165 691 = true := gap7_13_18_wo_78_pl.down

theorem gap7_13_18_wc_79 : testOdd (walkStepPred 18 9 0 18813249 37478400) 13 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_69 gap7_13_18_wo_70

theorem gap7_13_18_wc_80 : testOdd (walkStepPred 18 9 0 18813249 37478400) 29 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_79 gap7_13_18_wo_71

theorem gap7_13_18_wc_81 : testOdd (walkStepPred 18 9 0 18813249 37478400) 46 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_80 gap7_13_18_wo_72

theorem gap7_13_18_wc_82 : testOdd (walkStepPred 18 9 0 18813249 37478400) 64 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_81 gap7_13_18_wo_73

theorem gap7_13_18_wc_83 : testOdd (walkStepPred 18 9 0 18813249 37478400) 92 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_82 gap7_13_18_wo_74

theorem gap7_13_18_wc_84 : testOdd (walkStepPred 18 9 0 18813249 37478400) 118 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_83 gap7_13_18_wo_75

theorem gap7_13_18_wc_85 : testOdd (walkStepPred 18 9 0 18813249 37478400) 161 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_84 gap7_13_18_wo_76

theorem gap7_13_18_wc_86 : testOdd (walkStepPred 18 9 0 18813249 37478400) 218 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_85 gap7_13_18_wo_77

theorem gap7_13_18_wc_87 : testOdd (walkStepPred 18 9 0 18813249 37478400) 383 255 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_86 gap7_13_18_wo_78

theorem gap7_13_18_wk_68 : walk 18 10 0 (31+2) 18813249 37478400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_87

theorem gap7_13_18_wh1_67 : (Nat.ble ((10^21-1)/31+1) 18813249 || walk 18 10 0 (31+2) 18813249 37478400) = true := or_right_true gap7_13_18_wk_68

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_88_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 18813249 37478400 1171200 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_88 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 18813249 37478400 1171200 = true := gap7_13_18_wh2_88_pl.down

theorem gap7_13_18_wp31_66 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 30 606879 1171200 1171200 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_67 gap7_13_18_wh2_88

theorem gap7_13_18_wo_65 : testOdd (walkStepPred 18 10 1 606879 1171200) 1 31 = true := testOdd_one (or_right_true gap7_13_18_wp31_66)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_89_pl : PLift (testOdd (walkStepPred 18 10 1 606879 1171200) 5 33 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_89 : testOdd (walkStepPred 18 10 1 606879 1171200) 5 33 = true := gap7_13_18_wo_89_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_94_pl : PLift (testOdd (walkStepPred 18 9 0 26095797 51532800) 24 79 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_94 : testOdd (walkStepPred 18 9 0 26095797 51532800) 24 79 = true := gap7_13_18_wo_94_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_95_pl : PLift (testOdd (walkStepPred 18 9 0 26095797 51532800) 36 127 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_95 : testOdd (walkStepPred 18 9 0 26095797 51532800) 36 127 = true := gap7_13_18_wo_95_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_96_pl : PLift (testOdd (walkStepPred 18 9 0 26095797 51532800) 101 199 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_96 : testOdd (walkStepPred 18 9 0 26095797 51532800) 101 199 = true := gap7_13_18_wo_96_pl.down

theorem gap7_13_18_wc_97 : testOdd (walkStepPred 18 9 0 26095797 51532800) 60 79 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_94 gap7_13_18_wo_95

theorem gap7_13_18_wc_98 : testOdd (walkStepPred 18 9 0 26095797 51532800) 161 79 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_97 gap7_13_18_wo_96

theorem gap7_13_18_wk_93 : walk 18 10 0 (43+2) 26095797 51532800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_98

theorem gap7_13_18_wh1_92 : (Nat.ble ((10^21-1)/43+1) 26095797 || walk 18 10 0 (43+2) 26095797 51532800) = true := or_right_true gap7_13_18_wk_93

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_99_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 29 26095797 51532800 1171200 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_99 : powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 29 26095797 51532800 1171200 = true := gap7_13_18_wh2_99_pl.down

theorem gap7_13_18_wp43_91 : powLoop 43 ((10^21-1)/43+1) (walk 18 10 0 (43+2)) 30 606879 1171200 1171200 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_92 gap7_13_18_wh2_99

theorem gap7_13_18_wo_90 : testOdd (walkStepPred 18 10 1 606879 1171200) 1 43 = true := testOdd_one (or_right_true gap7_13_18_wp43_91)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_100_pl : PLift (testOdd (walkStepPred 18 10 1 606879 1171200) 1 45 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_100 : testOdd (walkStepPred 18 10 1 606879 1171200) 1 45 = true := gap7_13_18_wo_100_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_105_pl : PLift (testOdd (walkStepPred 18 9 0 28523313 56217600) 62 69 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_105 : testOdd (walkStepPred 18 9 0 28523313 56217600) 62 69 = true := gap7_13_18_wo_105_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_106_pl : PLift (testOdd (walkStepPred 18 9 0 28523313 56217600) 76 193 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_106 : testOdd (walkStepPred 18 9 0 28523313 56217600) 76 193 = true := gap7_13_18_wo_106_pl.down

theorem gap7_13_18_wc_107 : testOdd (walkStepPred 18 9 0 28523313 56217600) 138 69 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_105 gap7_13_18_wo_106

theorem gap7_13_18_wk_104 : walk 18 10 0 (47+2) 28523313 56217600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_107

theorem gap7_13_18_wh1_103 : (Nat.ble ((10^21-1)/47+1) 28523313 || walk 18 10 0 (47+2) 28523313 56217600) = true := or_right_true gap7_13_18_wk_104

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_108_pl : PLift (powLoop 47 ((10^21-1)/47+1) (walk 18 10 0 (47+2)) 29 28523313 56217600 1171200 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_108 : powLoop 47 ((10^21-1)/47+1) (walk 18 10 0 (47+2)) 29 28523313 56217600 1171200 = true := gap7_13_18_wh2_108_pl.down

theorem gap7_13_18_wp47_102 : powLoop 47 ((10^21-1)/47+1) (walk 18 10 0 (47+2)) 30 606879 1171200 1171200 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_103 gap7_13_18_wh2_108

theorem gap7_13_18_wo_101 : testOdd (walkStepPred 18 10 1 606879 1171200) 1 47 = true := testOdd_one (or_right_true gap7_13_18_wp47_102)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_113_pl : PLift (testOdd (walkStepPred 18 9 0 29737071 58560000) 22 65 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_113 : testOdd (walkStepPred 18 9 0 29737071 58560000) 22 65 = true := gap7_13_18_wo_113_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_114_pl : PLift (testOdd (walkStepPred 18 9 0 29737071 58560000) 60 109 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_114 : testOdd (walkStepPred 18 9 0 29737071 58560000) 60 109 = true := gap7_13_18_wo_114_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_115_pl : PLift (testOdd (walkStepPred 18 9 0 29737071 58560000) 51 229 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_115 : testOdd (walkStepPred 18 9 0 29737071 58560000) 51 229 = true := gap7_13_18_wo_115_pl.down

theorem gap7_13_18_wc_116 : testOdd (walkStepPred 18 9 0 29737071 58560000) 82 65 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_113 gap7_13_18_wo_114

theorem gap7_13_18_wc_117 : testOdd (walkStepPred 18 9 0 29737071 58560000) 133 65 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_116 gap7_13_18_wo_115

theorem gap7_13_18_wk_112 : walk 18 10 0 (49+2) 29737071 58560000 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_117

theorem gap7_13_18_wh1_111 : (Nat.ble ((10^21-1)/49+1) 29737071 || walk 18 10 0 (49+2) 29737071 58560000) = true := or_right_true gap7_13_18_wk_112

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_118_pl : PLift (powLoop 49 ((10^21-1)/49+1) (walk 18 10 0 (49+2)) 29 29737071 58560000 1171200 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_118 : powLoop 49 ((10^21-1)/49+1) (walk 18 10 0 (49+2)) 29 29737071 58560000 1171200 = true := gap7_13_18_wh2_118_pl.down

theorem gap7_13_18_wp49_110 : powLoop 49 ((10^21-1)/49+1) (walk 18 10 0 (49+2)) 30 606879 1171200 1171200 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_111 gap7_13_18_wh2_118

theorem gap7_13_18_wo_109 : testOdd (walkStepPred 18 10 1 606879 1171200) 1 49 = true := testOdd_one (or_right_true gap7_13_18_wp49_110)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_119_pl : PLift (testOdd (walkStepPred 18 10 1 606879 1171200) 4 51 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_119 : testOdd (walkStepPred 18 10 1 606879 1171200) 4 51 = true := gap7_13_18_wo_119_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh1_122_pl : PLift ((Nat.ble ((10^21-1)/59+1) 35805861 || walk 18 10 0 (59+2) 35805861 70272000) = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh1_122 : (Nat.ble ((10^21-1)/59+1) 35805861 || walk 18 10 0 (59+2) 35805861 70272000) = true := gap7_13_18_wh1_122_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_123_pl : PLift (powLoop 59 ((10^21-1)/59+1) (walk 18 10 0 (59+2)) 29 35805861 70272000 1171200 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_123 : powLoop 59 ((10^21-1)/59+1) (walk 18 10 0 (59+2)) 29 35805861 70272000 1171200 = true := gap7_13_18_wh2_123_pl.down

theorem gap7_13_18_wp59_121 : powLoop 59 ((10^21-1)/59+1) (walk 18 10 0 (59+2)) 30 606879 1171200 1171200 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_122 gap7_13_18_wh2_123

theorem gap7_13_18_wo_120 : testOdd (walkStepPred 18 10 1 606879 1171200) 1 59 = true := testOdd_one (or_right_true gap7_13_18_wp59_121)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_124_pl : PLift (testOdd (walkStepPred 18 10 1 606879 1171200) 6 61 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_124 : testOdd (walkStepPred 18 10 1 606879 1171200) 6 61 = true := gap7_13_18_wo_124_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_125_pl : PLift (testOdd (walkStepPred 18 10 1 606879 1171200) 3 73 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_125 : testOdd (walkStepPred 18 10 1 606879 1171200) 3 73 = true := gap7_13_18_wo_125_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_126_pl : PLift (testOdd (walkStepPred 18 10 1 606879 1171200) 12 79 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_126 : testOdd (walkStepPred 18 10 1 606879 1171200) 12 79 = true := gap7_13_18_wo_126_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_127_pl : PLift (testOdd (walkStepPred 18 10 1 606879 1171200) 36 103 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_127 : testOdd (walkStepPred 18 10 1 606879 1171200) 36 103 = true := gap7_13_18_wo_127_pl.down

theorem gap7_13_18_wc_128 : testOdd (walkStepPred 18 10 1 606879 1171200) 2 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_27 gap7_13_18_wo_65

theorem gap7_13_18_wc_129 : testOdd (walkStepPred 18 10 1 606879 1171200) 7 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_128 gap7_13_18_wo_89

theorem gap7_13_18_wc_130 : testOdd (walkStepPred 18 10 1 606879 1171200) 8 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_129 gap7_13_18_wo_90

theorem gap7_13_18_wc_131 : testOdd (walkStepPred 18 10 1 606879 1171200) 9 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_130 gap7_13_18_wo_100

theorem gap7_13_18_wc_132 : testOdd (walkStepPred 18 10 1 606879 1171200) 10 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_131 gap7_13_18_wo_101

theorem gap7_13_18_wc_133 : testOdd (walkStepPred 18 10 1 606879 1171200) 11 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_132 gap7_13_18_wo_109

theorem gap7_13_18_wc_134 : testOdd (walkStepPred 18 10 1 606879 1171200) 15 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_133 gap7_13_18_wo_119

theorem gap7_13_18_wc_135 : testOdd (walkStepPred 18 10 1 606879 1171200) 16 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_134 gap7_13_18_wo_120

theorem gap7_13_18_wc_136 : testOdd (walkStepPred 18 10 1 606879 1171200) 22 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_135 gap7_13_18_wo_124

theorem gap7_13_18_wc_137 : testOdd (walkStepPred 18 10 1 606879 1171200) 25 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_136 gap7_13_18_wo_125

theorem gap7_13_18_wc_138 : testOdd (walkStepPred 18 10 1 606879 1171200) 37 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_137 gap7_13_18_wo_126

theorem gap7_13_18_wc_139 : testOdd (walkStepPred 18 10 1 606879 1171200) 73 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_138 gap7_13_18_wo_127

theorem gap7_13_18_wk_26 : walk 18 11 1 (19+2) 606879 1171200 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_139

theorem gap7_13_18_wh1_25 : (Nat.ble ((10^21-1)/19+1) 606879 || walk 18 11 1 (19+2) 606879 1171200) = true := or_right_true gap7_13_18_wk_26

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_143_pl : PLift (testOdd (walkStepPred 18 10 1 11530701 22311360) 9 31 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_143 : testOdd (walkStepPred 18 10 1 11530701 22311360) 9 31 = true := gap7_13_18_wo_143_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_144_pl : PLift (testOdd (walkStepPred 18 10 1 11530701 22311360) 12 49 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_144 : testOdd (walkStepPred 18 10 1 11530701 22311360) 12 49 = true := gap7_13_18_wo_144_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_145_pl : PLift (testOdd (walkStepPred 18 10 1 11530701 22311360) 57 73 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_145 : testOdd (walkStepPred 18 10 1 11530701 22311360) 57 73 = true := gap7_13_18_wo_145_pl.down

theorem gap7_13_18_wc_146 : testOdd (walkStepPred 18 10 1 11530701 22311360) 21 31 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_143 gap7_13_18_wo_144

theorem gap7_13_18_wc_147 : testOdd (walkStepPred 18 10 1 11530701 22311360) 78 31 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_146 gap7_13_18_wo_145

theorem gap7_13_18_wk_142 : walk 18 11 1 (19+2) 11530701 22311360 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_147

theorem gap7_13_18_wh1_141 : (Nat.ble ((10^21-1)/19+1) 11530701 || walk 18 11 1 (19+2) 11530701 22311360) = true := or_right_true gap7_13_18_wk_142

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_148_pl : PLift (powLoop 19 ((10^21-1)/19+1) (walk 18 11 1 (19+2)) 28 11530701 22311360 58560 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_148 : powLoop 19 ((10^21-1)/19+1) (walk 18 11 1 (19+2)) 28 11530701 22311360 58560 = true := gap7_13_18_wh2_148_pl.down

theorem gap7_13_18_wh2_140 : powLoop 19 ((10^21-1)/19+1) (walk 18 11 1 (19+2)) 29 606879 1171200 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_141 gap7_13_18_wh2_148

theorem gap7_13_18_wp19_24 : powLoop 19 ((10^21-1)/19+1) (walk 18 11 1 (19+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_25 gap7_13_18_wh2_140

theorem gap7_13_18_wo_23 : testOdd (walkStepPred 18 11 2 31941 58560) 1 19 = true := testOdd_one (or_right_true gap7_13_18_wp19_24)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_149_pl : PLift (testOdd (walkStepPred 18 11 2 31941 58560) 1 21 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_149 : testOdd (walkStepPred 18 11 2 31941 58560) 1 21 = true := gap7_13_18_wo_149_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_154_pl : PLift (testOdd (walkStepPred 18 10 1 734643 1405440) 3 25 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_154 : testOdd (walkStepPred 18 10 1 734643 1405440) 3 25 = true := gap7_13_18_wo_154_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_159_pl : PLift (testOdd (walkStepPred 18 9 0 22773933 44974080) 39 79 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_159 : testOdd (walkStepPred 18 9 0 22773933 44974080) 39 79 = true := gap7_13_18_wo_159_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_160_pl : PLift (testOdd (walkStepPred 18 9 0 22773933 44974080) 122 157 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_160 : testOdd (walkStepPred 18 9 0 22773933 44974080) 122 157 = true := gap7_13_18_wo_160_pl.down

theorem gap7_13_18_wc_161 : testOdd (walkStepPred 18 9 0 22773933 44974080) 161 79 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_159 gap7_13_18_wo_160

theorem gap7_13_18_wk_158 : walk 18 10 0 (31+2) 22773933 44974080 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_161

theorem gap7_13_18_wh1_157 : (Nat.ble ((10^21-1)/31+1) 22773933 || walk 18 10 0 (31+2) 22773933 44974080) = true := or_right_true gap7_13_18_wk_158

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_162_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 22773933 44974080 1405440 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_162 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 22773933 44974080 1405440 = true := gap7_13_18_wh2_162_pl.down

theorem gap7_13_18_wp31_156 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 30 734643 1405440 1405440 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_157 gap7_13_18_wh2_162

theorem gap7_13_18_wo_155 : testOdd (walkStepPred 18 10 1 734643 1405440) 1 31 = true := testOdd_one (or_right_true gap7_13_18_wp31_156)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_163_pl : PLift (testOdd (walkStepPred 18 10 1 734643 1405440) 4 33 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_163 : testOdd (walkStepPred 18 10 1 734643 1405440) 4 33 = true := gap7_13_18_wo_163_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_164_pl : PLift (testOdd (walkStepPred 18 10 1 734643 1405440) 1 41 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_164 : testOdd (walkStepPred 18 10 1 734643 1405440) 1 41 = true := gap7_13_18_wo_164_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_165_pl : PLift (testOdd (walkStepPred 18 10 1 734643 1405440) 2 43 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_165 : testOdd (walkStepPred 18 10 1 734643 1405440) 2 43 = true := gap7_13_18_wo_165_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_166_pl : PLift (testOdd (walkStepPred 18 10 1 734643 1405440) 10 47 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_166 : testOdd (walkStepPred 18 10 1 734643 1405440) 10 47 = true := gap7_13_18_wo_166_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_167_pl : PLift (testOdd (walkStepPred 18 10 1 734643 1405440) 51 67 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_167 : testOdd (walkStepPred 18 10 1 734643 1405440) 51 67 = true := gap7_13_18_wo_167_pl.down

theorem gap7_13_18_wc_168 : testOdd (walkStepPred 18 10 1 734643 1405440) 4 25 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_154 gap7_13_18_wo_155

theorem gap7_13_18_wc_169 : testOdd (walkStepPred 18 10 1 734643 1405440) 8 25 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_168 gap7_13_18_wo_163

theorem gap7_13_18_wc_170 : testOdd (walkStepPred 18 10 1 734643 1405440) 9 25 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_169 gap7_13_18_wo_164

theorem gap7_13_18_wc_171 : testOdd (walkStepPred 18 10 1 734643 1405440) 11 25 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_170 gap7_13_18_wo_165

theorem gap7_13_18_wc_172 : testOdd (walkStepPred 18 10 1 734643 1405440) 21 25 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_171 gap7_13_18_wo_166

theorem gap7_13_18_wc_173 : testOdd (walkStepPred 18 10 1 734643 1405440) 72 25 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_172 gap7_13_18_wo_167

theorem gap7_13_18_wk_153 : walk 18 11 1 (23+2) 734643 1405440 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_173

theorem gap7_13_18_wh1_152 : (Nat.ble ((10^21-1)/23+1) 734643 || walk 18 11 1 (23+2) 734643 1405440) = true := or_right_true gap7_13_18_wk_153

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_174_pl : PLift (powLoop 23 ((10^21-1)/23+1) (walk 18 11 1 (23+2)) 29 734643 1405440 58560 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_174 : powLoop 23 ((10^21-1)/23+1) (walk 18 11 1 (23+2)) 29 734643 1405440 58560 = true := gap7_13_18_wh2_174_pl.down

theorem gap7_13_18_wp23_151 : powLoop 23 ((10^21-1)/23+1) (walk 18 11 1 (23+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_152 gap7_13_18_wh2_174

theorem gap7_13_18_wo_150 : testOdd (walkStepPred 18 11 2 31941 58560) 1 23 = true := testOdd_one (or_right_true gap7_13_18_wp23_151)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_175_pl : PLift (testOdd (walkStepPred 18 11 2 31941 58560) 2 25 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_175 : testOdd (walkStepPred 18 11 2 31941 58560) 2 25 = true := gap7_13_18_wo_175_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_184_pl : PLift (testOdd (walkStepPred 18 9 0 28714959 56217600) 55 47 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_184 : testOdd (walkStepPred 18 9 0 28714959 56217600) 55 47 = true := gap7_13_18_wo_184_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_185_pl : PLift (testOdd (walkStepPred 18 9 0 28714959 56217600) 42 157 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_185 : testOdd (walkStepPred 18 9 0 28714959 56217600) 42 157 = true := gap7_13_18_wo_185_pl.down

theorem gap7_13_18_wc_186 : testOdd (walkStepPred 18 9 0 28714959 56217600) 97 47 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_184 gap7_13_18_wo_185

theorem gap7_13_18_wk_183 : walk 18 10 0 (31+2) 28714959 56217600 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_186

theorem gap7_13_18_wh1_182 : (Nat.ble ((10^21-1)/31+1) 28714959 || walk 18 10 0 (31+2) 28714959 56217600) = true := or_right_true gap7_13_18_wk_183

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_187_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 28714959 56217600 1756800 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_187 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 29 28714959 56217600 1756800 = true := gap7_13_18_wh2_187_pl.down

theorem gap7_13_18_wp31_181 : powLoop 31 ((10^21-1)/31+1) (walk 18 10 0 (31+2)) 30 926289 1756800 1756800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_182 gap7_13_18_wh2_187

theorem gap7_13_18_wo_180 : testOdd (walkStepPred 18 10 1 926289 1756800) 1 31 = true := testOdd_one (or_right_true gap7_13_18_wp31_181)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_188_pl : PLift (testOdd (walkStepPred 18 10 1 926289 1756800) 2 33 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_188 : testOdd (walkStepPred 18 10 1 926289 1756800) 2 33 = true := gap7_13_18_wo_188_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_193_pl : PLift (testOdd (walkStepPred 18 9 0 34272693 66758400) 57 39 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_193 : testOdd (walkStepPred 18 9 0 34272693 66758400) 57 39 = true := gap7_13_18_wo_193_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_194_pl : PLift (testOdd (walkStepPred 18 9 0 34272693 66758400) 21 153 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_194 : testOdd (walkStepPred 18 9 0 34272693 66758400) 21 153 = true := gap7_13_18_wo_194_pl.down

theorem gap7_13_18_wc_195 : testOdd (walkStepPred 18 9 0 34272693 66758400) 78 39 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_193 gap7_13_18_wo_194

theorem gap7_13_18_wk_192 : walk 18 10 0 (37+2) 34272693 66758400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_195

theorem gap7_13_18_wh1_191 : (Nat.ble ((10^21-1)/37+1) 34272693 || walk 18 10 0 (37+2) 34272693 66758400) = true := or_right_true gap7_13_18_wk_192

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_196_pl : PLift (powLoop 37 ((10^21-1)/37+1) (walk 18 10 0 (37+2)) 29 34272693 66758400 1756800 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_196 : powLoop 37 ((10^21-1)/37+1) (walk 18 10 0 (37+2)) 29 34272693 66758400 1756800 = true := gap7_13_18_wh2_196_pl.down

theorem gap7_13_18_wp37_190 : powLoop 37 ((10^21-1)/37+1) (walk 18 10 0 (37+2)) 30 926289 1756800 1756800 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_191 gap7_13_18_wh2_196

theorem gap7_13_18_wo_189 : testOdd (walkStepPred 18 10 1 926289 1756800) 1 37 = true := testOdd_one (or_right_true gap7_13_18_wp37_190)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_197_pl : PLift (testOdd (walkStepPred 18 10 1 926289 1756800) 2 39 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_197 : testOdd (walkStepPred 18 10 1 926289 1756800) 2 39 = true := gap7_13_18_wo_197_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_198_pl : PLift (testOdd (walkStepPred 18 10 1 926289 1756800) 3 43 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_198 : testOdd (walkStepPred 18 10 1 926289 1756800) 3 43 = true := gap7_13_18_wo_198_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_199_pl : PLift (testOdd (walkStepPred 18 10 1 926289 1756800) 29 49 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_199 : testOdd (walkStepPred 18 10 1 926289 1756800) 29 49 = true := gap7_13_18_wo_199_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_200_pl : PLift (testOdd (walkStepPred 18 10 1 926289 1756800) 17 107 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_200 : testOdd (walkStepPred 18 10 1 926289 1756800) 17 107 = true := gap7_13_18_wo_200_pl.down

theorem gap7_13_18_wc_201 : testOdd (walkStepPred 18 10 1 926289 1756800) 3 31 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_180 gap7_13_18_wo_188

theorem gap7_13_18_wc_202 : testOdd (walkStepPred 18 10 1 926289 1756800) 4 31 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_201 gap7_13_18_wo_189

theorem gap7_13_18_wc_203 : testOdd (walkStepPred 18 10 1 926289 1756800) 6 31 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_202 gap7_13_18_wo_197

theorem gap7_13_18_wc_204 : testOdd (walkStepPred 18 10 1 926289 1756800) 9 31 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_203 gap7_13_18_wo_198

theorem gap7_13_18_wc_205 : testOdd (walkStepPred 18 10 1 926289 1756800) 38 31 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_204 gap7_13_18_wo_199

theorem gap7_13_18_wc_206 : testOdd (walkStepPred 18 10 1 926289 1756800) 55 31 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_205 gap7_13_18_wo_200

theorem gap7_13_18_wk_179 : walk 18 11 1 (29+2) 926289 1756800 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_206

theorem gap7_13_18_wh1_178 : (Nat.ble ((10^21-1)/29+1) 926289 || walk 18 11 1 (29+2) 926289 1756800) = true := or_right_true gap7_13_18_wk_179

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_207_pl : PLift (powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 29 926289 1756800 58560 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_207 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 29 926289 1756800 58560 = true := gap7_13_18_wh2_207_pl.down

theorem gap7_13_18_wp29_177 : powLoop 29 ((10^21-1)/29+1) (walk 18 11 1 (29+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_178 gap7_13_18_wh2_207

theorem gap7_13_18_wo_176 : testOdd (walkStepPred 18 11 2 31941 58560) 1 29 = true := testOdd_one (or_right_true gap7_13_18_wp29_177)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_212_pl : PLift (testOdd (walkStepPred 18 10 1 990171 1873920) 2 33 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_212 : testOdd (walkStepPred 18 10 1 990171 1873920) 2 33 = true := gap7_13_18_wo_212_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_217_pl : PLift (testOdd (walkStepPred 18 9 0 36636327 71208960) 59 39 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_217 : testOdd (walkStepPred 18 9 0 36636327 71208960) 59 39 = true := gap7_13_18_wo_217_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_218_pl : PLift (testOdd (walkStepPred 18 9 0 36636327 71208960) 12 157 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_218 : testOdd (walkStepPred 18 9 0 36636327 71208960) 12 157 = true := gap7_13_18_wo_218_pl.down

theorem gap7_13_18_wc_219 : testOdd (walkStepPred 18 9 0 36636327 71208960) 71 39 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_217 gap7_13_18_wo_218

theorem gap7_13_18_wk_216 : walk 18 10 0 (37+2) 36636327 71208960 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_219

theorem gap7_13_18_wh1_215 : (Nat.ble ((10^21-1)/37+1) 36636327 || walk 18 10 0 (37+2) 36636327 71208960) = true := or_right_true gap7_13_18_wk_216

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_220_pl : PLift (powLoop 37 ((10^21-1)/37+1) (walk 18 10 0 (37+2)) 29 36636327 71208960 1873920 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_220 : powLoop 37 ((10^21-1)/37+1) (walk 18 10 0 (37+2)) 29 36636327 71208960 1873920 = true := gap7_13_18_wh2_220_pl.down

theorem gap7_13_18_wp37_214 : powLoop 37 ((10^21-1)/37+1) (walk 18 10 0 (37+2)) 30 990171 1873920 1873920 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_215 gap7_13_18_wh2_220

theorem gap7_13_18_wo_213 : testOdd (walkStepPred 18 10 1 990171 1873920) 1 37 = true := testOdd_one (or_right_true gap7_13_18_wp37_214)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_221_pl : PLift (testOdd (walkStepPred 18 10 1 990171 1873920) 2 39 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_221 : testOdd (walkStepPred 18 10 1 990171 1873920) 2 39 = true := gap7_13_18_wo_221_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_222_pl : PLift (testOdd (walkStepPred 18 10 1 990171 1873920) 2 43 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_222 : testOdd (walkStepPred 18 10 1 990171 1873920) 2 43 = true := gap7_13_18_wo_222_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_223_pl : PLift (testOdd (walkStepPred 18 10 1 990171 1873920) 1 47 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_223 : testOdd (walkStepPred 18 10 1 990171 1873920) 1 47 = true := gap7_13_18_wo_223_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_224_pl : PLift (testOdd (walkStepPred 18 10 1 990171 1873920) 9 49 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_224 : testOdd (walkStepPred 18 10 1 990171 1873920) 9 49 = true := gap7_13_18_wo_224_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_225_pl : PLift (testOdd (walkStepPred 18 10 1 990171 1873920) 33 67 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_225 : testOdd (walkStepPred 18 10 1 990171 1873920) 33 67 = true := gap7_13_18_wo_225_pl.down

theorem gap7_13_18_wc_226 : testOdd (walkStepPred 18 10 1 990171 1873920) 3 33 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_212 gap7_13_18_wo_213

theorem gap7_13_18_wc_227 : testOdd (walkStepPred 18 10 1 990171 1873920) 5 33 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_226 gap7_13_18_wo_221

theorem gap7_13_18_wc_228 : testOdd (walkStepPred 18 10 1 990171 1873920) 7 33 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_227 gap7_13_18_wo_222

theorem gap7_13_18_wc_229 : testOdd (walkStepPred 18 10 1 990171 1873920) 8 33 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_228 gap7_13_18_wo_223

theorem gap7_13_18_wc_230 : testOdd (walkStepPred 18 10 1 990171 1873920) 17 33 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_229 gap7_13_18_wo_224

theorem gap7_13_18_wc_231 : testOdd (walkStepPred 18 10 1 990171 1873920) 50 33 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_230 gap7_13_18_wo_225

theorem gap7_13_18_wk_211 : walk 18 11 1 (31+2) 990171 1873920 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_231

theorem gap7_13_18_wh1_210 : (Nat.ble ((10^21-1)/31+1) 990171 || walk 18 11 1 (31+2) 990171 1873920) = true := or_right_true gap7_13_18_wk_211

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_232_pl : PLift (powLoop 31 ((10^21-1)/31+1) (walk 18 11 1 (31+2)) 29 990171 1873920 58560 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_232 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 1 (31+2)) 29 990171 1873920 58560 = true := gap7_13_18_wh2_232_pl.down

theorem gap7_13_18_wp31_209 : powLoop 31 ((10^21-1)/31+1) (walk 18 11 1 (31+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_210 gap7_13_18_wh2_232

theorem gap7_13_18_wo_208 : testOdd (walkStepPred 18 11 2 31941 58560) 1 31 = true := testOdd_one (or_right_true gap7_13_18_wp31_209)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_233_pl : PLift (testOdd (walkStepPred 18 11 2 31941 58560) 2 33 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_233 : testOdd (walkStepPred 18 11 2 31941 58560) 2 33 = true := gap7_13_18_wo_233_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_238_pl : PLift (testOdd (walkStepPred 18 10 1 1181817 2225280) 4 39 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_238 : testOdd (walkStepPred 18 10 1 1181817 2225280) 4 39 = true := gap7_13_18_wo_238_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_239_pl : PLift (testOdd (walkStepPred 18 10 1 1181817 2225280) 10 47 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_239 : testOdd (walkStepPred 18 10 1 1181817 2225280) 10 47 = true := gap7_13_18_wo_239_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_240_pl : PLift (testOdd (walkStepPred 18 10 1 1181817 2225280) 30 67 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_240 : testOdd (walkStepPred 18 10 1 1181817 2225280) 30 67 = true := gap7_13_18_wo_240_pl.down

theorem gap7_13_18_wc_241 : testOdd (walkStepPred 18 10 1 1181817 2225280) 14 39 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_238 gap7_13_18_wo_239

theorem gap7_13_18_wc_242 : testOdd (walkStepPred 18 10 1 1181817 2225280) 44 39 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_241 gap7_13_18_wo_240

theorem gap7_13_18_wk_237 : walk 18 11 1 (37+2) 1181817 2225280 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_242

theorem gap7_13_18_wh1_236 : (Nat.ble ((10^21-1)/37+1) 1181817 || walk 18 11 1 (37+2) 1181817 2225280) = true := or_right_true gap7_13_18_wk_237

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_243_pl : PLift (powLoop 37 ((10^21-1)/37+1) (walk 18 11 1 (37+2)) 29 1181817 2225280 58560 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_243 : powLoop 37 ((10^21-1)/37+1) (walk 18 11 1 (37+2)) 29 1181817 2225280 58560 = true := gap7_13_18_wh2_243_pl.down

theorem gap7_13_18_wp37_235 : powLoop 37 ((10^21-1)/37+1) (walk 18 11 1 (37+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_236 gap7_13_18_wh2_243

theorem gap7_13_18_wo_234 : testOdd (walkStepPred 18 11 2 31941 58560) 1 37 = true := testOdd_one (or_right_true gap7_13_18_wp37_235)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_244_pl : PLift (testOdd (walkStepPred 18 11 2 31941 58560) 2 39 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_244 : testOdd (walkStepPred 18 11 2 31941 58560) 2 39 = true := gap7_13_18_wo_244_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_249_pl : PLift (testOdd (walkStepPred 18 10 1 1373463 2576640) 14 45 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_249 : testOdd (walkStepPred 18 10 1 1373463 2576640) 14 45 = true := gap7_13_18_wo_249_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_250_pl : PLift (testOdd (walkStepPred 18 10 1 1373463 2576640) 23 73 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_250 : testOdd (walkStepPred 18 10 1 1373463 2576640) 23 73 = true := gap7_13_18_wo_250_pl.down

theorem gap7_13_18_wc_251 : testOdd (walkStepPred 18 10 1 1373463 2576640) 37 45 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_249 gap7_13_18_wo_250

theorem gap7_13_18_wk_248 : walk 18 11 1 (43+2) 1373463 2576640 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_251

theorem gap7_13_18_wh1_247 : (Nat.ble ((10^21-1)/43+1) 1373463 || walk 18 11 1 (43+2) 1373463 2576640) = true := or_right_true gap7_13_18_wk_248

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_252_pl : PLift (powLoop 43 ((10^21-1)/43+1) (walk 18 11 1 (43+2)) 29 1373463 2576640 58560 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_252 : powLoop 43 ((10^21-1)/43+1) (walk 18 11 1 (43+2)) 29 1373463 2576640 58560 = true := gap7_13_18_wh2_252_pl.down

theorem gap7_13_18_wp43_246 : powLoop 43 ((10^21-1)/43+1) (walk 18 11 1 (43+2)) 30 31941 58560 58560 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_247 gap7_13_18_wh2_252

theorem gap7_13_18_wo_245 : testOdd (walkStepPred 18 11 2 31941 58560) 1 43 = true := testOdd_one (or_right_true gap7_13_18_wp43_246)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_253_pl : PLift (testOdd (walkStepPred 18 11 2 31941 58560) 2 45 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_253 : testOdd (walkStepPred 18 11 2 31941 58560) 2 45 = true := gap7_13_18_wo_253_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_254_pl : PLift (testOdd (walkStepPred 18 11 2 31941 58560) 11 49 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_254 : testOdd (walkStepPred 18 11 2 31941 58560) 11 49 = true := gap7_13_18_wo_254_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_255_pl : PLift (testOdd (walkStepPred 18 11 2 31941 58560) 17 71 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_255 : testOdd (walkStepPred 18 11 2 31941 58560) 17 71 = true := gap7_13_18_wo_255_pl.down

theorem gap7_13_18_wc_256 : testOdd (walkStepPred 18 11 2 31941 58560) 2 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_6 gap7_13_18_wo_7

theorem gap7_13_18_wc_257 : testOdd (walkStepPred 18 11 2 31941 58560) 3 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_256 gap7_13_18_wo_23

theorem gap7_13_18_wc_258 : testOdd (walkStepPred 18 11 2 31941 58560) 4 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_257 gap7_13_18_wo_149

theorem gap7_13_18_wc_259 : testOdd (walkStepPred 18 11 2 31941 58560) 5 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_258 gap7_13_18_wo_150

theorem gap7_13_18_wc_260 : testOdd (walkStepPred 18 11 2 31941 58560) 7 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_259 gap7_13_18_wo_175

theorem gap7_13_18_wc_261 : testOdd (walkStepPred 18 11 2 31941 58560) 8 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_260 gap7_13_18_wo_176

theorem gap7_13_18_wc_262 : testOdd (walkStepPred 18 11 2 31941 58560) 9 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_261 gap7_13_18_wo_208

theorem gap7_13_18_wc_263 : testOdd (walkStepPred 18 11 2 31941 58560) 11 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_262 gap7_13_18_wo_233

theorem gap7_13_18_wc_264 : testOdd (walkStepPred 18 11 2 31941 58560) 12 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_263 gap7_13_18_wo_234

theorem gap7_13_18_wc_265 : testOdd (walkStepPred 18 11 2 31941 58560) 14 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_264 gap7_13_18_wo_244

theorem gap7_13_18_wc_266 : testOdd (walkStepPred 18 11 2 31941 58560) 15 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_265 gap7_13_18_wo_245

theorem gap7_13_18_wc_267 : testOdd (walkStepPred 18 11 2 31941 58560) 17 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_266 gap7_13_18_wo_253

theorem gap7_13_18_wc_268 : testOdd (walkStepPred 18 11 2 31941 58560) 28 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_267 gap7_13_18_wo_254

theorem gap7_13_18_wc_269 : testOdd (walkStepPred 18 11 2 31941 58560) 45 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_268 gap7_13_18_wo_255

theorem gap7_13_18_w12_5 : walk 18 12 2 (case7_13.q+2) 31941 58560 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_269

theorem gap7_13_18_GL1h1_4 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 31941 || (gapBody case7_13 18) 31941 58560) = true := or_right_true (or_right_true gap7_13_18_w12_5)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_GL1h1_271_pl : PLift ((Nat.ble ((10^21-1)/(case7_13.q^2)+1) 415233 || (gapBody case7_13 18) 415233 761600) = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_GL1h1_271 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 415233 || (gapBody case7_13 18) 415233 761600) = true := gap7_13_18_GL1h1_271_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_275_pl : PLift (testOdd (walkStepPred 18 11 2 5398029 9901120) 2 15 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_275 : testOdd (walkStepPred 18 11 2 5398029 9901120) 2 15 = true := gap7_13_18_wo_275_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_280_pl : PLift (testOdd (walkStepPred 18 10 1 102562551 198022400) 56 29 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_280 : testOdd (walkStepPred 18 10 1 102562551 198022400) 56 29 = true := gap7_13_18_wo_280_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_281_pl : PLift (testOdd (walkStepPred 18 10 1 102562551 198022400) 17 141 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_281 : testOdd (walkStepPred 18 10 1 102562551 198022400) 17 141 = true := gap7_13_18_wo_281_pl.down

theorem gap7_13_18_wc_282 : testOdd (walkStepPred 18 10 1 102562551 198022400) 73 29 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_280 gap7_13_18_wo_281

theorem gap7_13_18_wk_279 : walk 18 11 1 (19+2) 102562551 198022400 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_282

theorem gap7_13_18_wh1_278 : (Nat.ble ((10^21-1)/19+1) 102562551 || walk 18 11 1 (19+2) 102562551 198022400) = true := or_right_true gap7_13_18_wk_279

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wh2_283_pl : PLift (powLoop 19 ((10^21-1)/19+1) (walk 18 11 1 (19+2)) 29 102562551 198022400 9901120 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wh2_283 : powLoop 19 ((10^21-1)/19+1) (walk 18 11 1 (19+2)) 29 102562551 198022400 9901120 = true := gap7_13_18_wh2_283_pl.down

theorem gap7_13_18_wp19_277 : powLoop 19 ((10^21-1)/19+1) (walk 18 11 1 (19+2)) 30 5398029 9901120 9901120 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_wh1_278 gap7_13_18_wh2_283

theorem gap7_13_18_wo_276 : testOdd (walkStepPred 18 11 2 5398029 9901120) 1 19 = true := testOdd_one (or_right_true gap7_13_18_wp19_277)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_284_pl : PLift (testOdd (walkStepPred 18 11 2 5398029 9901120) 4 21 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_284 : testOdd (walkStepPred 18 11 2 5398029 9901120) 4 21 = true := gap7_13_18_wo_284_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_285_pl : PLift (testOdd (walkStepPred 18 11 2 5398029 9901120) 1 29 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_285 : testOdd (walkStepPred 18 11 2 5398029 9901120) 1 29 = true := gap7_13_18_wo_285_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_286_pl : PLift (testOdd (walkStepPred 18 11 2 5398029 9901120) 6 31 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_286 : testOdd (walkStepPred 18 11 2 5398029 9901120) 6 31 = true := gap7_13_18_wo_286_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_wo_287_pl : PLift (testOdd (walkStepPred 18 11 2 5398029 9901120) 24 43 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_wo_287 : testOdd (walkStepPred 18 11 2 5398029 9901120) 24 43 = true := gap7_13_18_wo_287_pl.down

theorem gap7_13_18_wc_288 : testOdd (walkStepPred 18 11 2 5398029 9901120) 3 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wo_275 gap7_13_18_wo_276

theorem gap7_13_18_wc_289 : testOdd (walkStepPred 18 11 2 5398029 9901120) 7 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_288 gap7_13_18_wo_284

theorem gap7_13_18_wc_290 : testOdd (walkStepPred 18 11 2 5398029 9901120) 8 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_289 gap7_13_18_wo_285

theorem gap7_13_18_wc_291 : testOdd (walkStepPred 18 11 2 5398029 9901120) 14 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_290 gap7_13_18_wo_286

theorem gap7_13_18_wc_292 : testOdd (walkStepPred 18 11 2 5398029 9901120) 38 15 = true := testOdd_split_eq (by decide) (by decide) gap7_13_18_wc_291 gap7_13_18_wo_287

theorem gap7_13_18_w12_274 : walk 18 12 2 (case7_13.q+2) 5398029 9901120 = true := walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7_13_18_wc_292

theorem gap7_13_18_GL1h1_273 : (Nat.ble ((10^21-1)/(case7_13.q^2)+1) 5398029 || (gapBody case7_13 18) 5398029 9901120) = true := or_right_true (or_right_true gap7_13_18_w12_274)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap7_13_18_GL1h2_293_pl : PLift (powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 18) 26 5398029 9901120 320 = true) := ⟨by decide +kernel⟩
theorem gap7_13_18_GL1h2_293 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 18) 26 5398029 9901120 320 = true := gap7_13_18_GL1h2_293_pl.down

theorem gap7_13_18_GL1h2_272 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 18) 27 415233 761600 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_GL1h1_273 gap7_13_18_GL1h2_293

theorem gap7_13_18_GL1h2_270 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 18) 28 31941 58560 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_GL1h1_271 gap7_13_18_GL1h2_272

theorem gap7_13_18_GL1h2_3 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 18) 29 2457 4480 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_GL1h1_4 gap7_13_18_GL1h2_270

theorem gap7_13_18_gtop_1 : powLoop case7_13.q ((10^21-1)/(case7_13.q^2)+1) (gapBody case7_13 18) 30 189 320 320 = true := powLoop_split_eq (by decide) (by decide) (by decide) gap7_13_18_GL1h1_2 gap7_13_18_GL1h2_3

theorem gap7_13_18 : scanGap case7_13 18 = true := gap7_13_18_gtop_1

theorem scan7_13 : ScanOK case7_13 := ⟨boot7_13, fun z hz => by
  simp only [case7_13, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap7_13_2
  · exact gap7_13_5
  · exact gap7_13_6
  · exact gap7_13_15
  · exact gap7_13_18
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed7_13, scan7_13⟩, by simp⟩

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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro b q exp3 hn5b h7b hn11b h13b hn49b hb hq _hq3 _hcop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest exp3 hn5b h7b hn11b h13b hn49b bound odd abundant primitive card)
